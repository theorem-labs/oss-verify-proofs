(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvDec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvArms5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Cl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvCov.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvTbl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Match2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Dist3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflMem2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Ll () := KReplay.lz_vm "#&-%I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C!wTr7is_mode!s~tLENLENS!s~f:!s~&Inv4RINV!syV4D17b3J6U8InflCtx65cv_NI!sqmO!v_s6ir_ret!{`>Z01!y>9or00!s^@2!sD@3!uAf;!wz,C5pinvc!w1lWN!sqh7cv_TOT0K!w~r2iw01!x{s9iset!}^x!t$%hav!t$t8CODE!~aj!u%2rset_retI!xwg4LMEM!#6WW!sr6RETC!sph2LXC=!snbA_Ll>!s/&enlens33FXG4SegT4BREG!#3E73and00C8!w{UPropExec4getrK!#;lC!#=%,!tM-4True01C9!tNT2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!#4>ksp!sqh9INF_FRAME!zHicv_S!uZlZP!sqlR!|xi5LVARS!#A^9x00I!z~U6CatSim6msteps!~p^D6U6Segs6u8s6u_segs!|]`mkstC!|]@7Z_to_bv!u%f7s6u_rom!wlh8arm_postC;!#4zt7llB_res!txicv_flush!#:Lr7ir!#<M$!#4;;add!|llP!#J?s6ir_put!v5xold!s~wbits!vplI!#N1ur_next!tqh6ic_ret!#3fU5Hoare6ret_ok!#3e@4BvWf!vpiic_sp!{r<2le!~+iIMG6_TO!#:Uh;INF_SCRATCH!u1>t!~A=po!#?s<6modulo!v}l!#=Bi4ic!#?#jic!|TY!sq9P!sqmWB!#3,k!sqj8ic!#9}[!st57ic_TOT0!tilhook!#6Ylfa!sqm!#4Mh6cv_opq!srh9ic_nofastI!#LV<!wai6ic_o_Z!srioffimg!tfnS!srnI!srnP!srnW!}fld_fZ!#R[X6SymAux3sep!t\oS!ssoI!ssoP!sso!x0oZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbelow!suh6lm_ro!#StdRod6:rod6_clear!tjh5lm_s!#p4_3IS6;is6_scalarsK!#9<T3J6S8ISLayout7is_ptrs!#o5zhea!#UUs3w_!#Evlh!#Z6h7lm_lens!#=lYMemRel5cellsK!$#>:3nat!#w}-!sE7!x5g6ZIface7arr_ge!#[\us!vI%!w>kwork!tsw!s~Z!ts58lm_cod!#cLW!#v}@is!t#\!#688winC!#s77not!#3$u_wind!#8Gi5lm_in!w%uc_in!#dKu3w_c!w}lo!tnxr!x`uc_outbuf!x`lz!{bi4izs6!tclf!#>mh7iframe6!#6$koutc!#:@_4cell!y+s6ir!{#Z!#6i8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpW!y8us_wrap!s~s8is_w!#uEY!t#@4HEAD!s{s3B!szX!wn59live!$:mw8is_flags!#r&<op!x5t5ir!#@,u6ic_msg!s}s;is_havedic!#5Hh5bk_o!#Htwbac!s~t5FLAGS!#G/78eq_ind_r!#NF;4list01I4!ys&9micromega:ZM!s1';!z0%!tz$!$Oq=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!$A272eq!$O:3!t\-bool!$O@-!sF81!tZA=!tZ0C!yu<4fi!ts4!zz32K!{nM2!wRD5Psatz06!sOK4!xo>3Pol!xmF!sp&!u>O1!}f@2!{JF8!zwE2!zwI1!wf<!$\U&2!#;M;=pow_lt_mono_r!t>I5!st<>pow_pos_nonneg!sN<:pow!sJ&!vf@3!vBE7!zz+5Lists4List2In!|M=prod!|M?!sF$1!#;Yg;saved_slots!$6Y@;bv_unsigned!#:376!#:3$!$#j75False!$b'>!$c=+0!t+89!sh$_!~J$!w8C3!yc=mod!xm$bound!$Nyc6zw_mod!$60<eq_dec!v126Specif7sum!#6#$!$i/r4ares!vf4!yW-negb!#EN<eqbK!t`x!#lMucset!#ERi!#h@%LMSG_invalid_code_lengths_s!#hUg!$bO&Arms<arm_!$\lz7ivar_16!#3N+!#4-$7ListDef6Forall02I!$+3[Ex28sidecond00C!snac_denot!slY9!sl%Tac3mkE!{`<3app!t/c6NoVals!smc2F0!uadF0'K!x'i1K!$u;?5Instr;branch_!sX&!#6<b4e!#?%$!sni1!v$j5!$`_ded!#_9_<cell_read_a!$Hy=mul!#9o<of_n!sc>9mod_small!#H#5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#R]8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#C[;3nat!$h{`3rdn!#GnC1!%$;:?!s<26BvBase=bytes_le_to_Z!#8yB1!#81_9scs!#82h=!t^%_o!zV$!#QX73a!#4Rm3!u#c7pins_okI!t^i!#XO69SatDivModCZ_mod!#L+%!#L3<!#OU2!#L9E4!}E,7!{]&?Relation!#37+flexivity!sTEBPreOrder_R!s]&!$b]<;le_preorder!|u<:comparison!#MX=!sL/2!#8>dvv!y6c8vb_go!#?<e8f!soj7rg!so$!#DK_6regi!wP$!slg1!#\?A2!#4L_7fla!$b?$!#7h:s!#P@Z!u>'sok!t/@fst!#7eJ>Riscv!sE+8store_ok!xec>symex_!su'!#T{2Peano2le00!}]34Znat5Nat2Z6inj_le!#;vA7!#?@%!#@R<to_na!#8zc8!{/&!{xd;!v9&oun!#{5_;InflArmLib63ilS!tfc4RVal!|o`9sym!%B;%1!~Nasentry!~Nc!sl&!tZa!uK-!#QP`3run!yRd!uH$!t]%!~^<6!#Vg$!#4t`regs!~f\!wG+_reg!|?d6reg_i!vZd7chang!#MjZ!sn-sr_pi!$F\[!sn%5sr_i!#8Uainv!whc4s_pc!sh`9mem!#H[^!v-+_log!#LEU7CatExec6wbytes!#K}RZ_to_le_!sc$!%K%=N00!#iM@5bv_eq!#7vjCLMEM!#<+%fscratch!t&k9!t&$!}O$!#csk3ar!$AVs:ic_next!$,?u;ic_avail!t&z!u,$!$E]u<!u-+!t'v;ic_tota!v3w<!t&+!u/v8ic_adler!u+wdata_type!$$N8or!#v?`!}O/A!~S-!$]h$!#StE!$G6_4IS6h>is6_upd_mode_!#3m_3IS68is6_SIZ!#j[<2i!$^Df4Prog3blk!#uLr7codeptr0!%RHs!%b_11!x%mhav!x%b!zG/:RETC_other!syq!{B$!syk8LX_step!$7{F7!~ys4SYN!%Qnh8fl_guar!$#vE6!u<s6LENEXT!v;tDIST!$>o;tra!#Gca6s!$ebZ!wE1Dec65LFIXc!%H<v5HREGc!$:U9x01C!%N/[<!%N/$!vh&!|]j?!%K@&_rebas!}]`<!s~-b>!t#+cha!#?AW!$357me_block!$Ops;is_self_bl!$Grs=!$fd'!t+Z!x%8<MFRAME!#6]p;!s{&refl!#A2;2!x<h6!t9%!$7t;sym!$kN8iff!#m249Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subr!#n5&!#7R&4Bool!s'$=negb_true!#bl?7eqb_neq!$#Li3C<!#4ht3FXG4ilCB!ybk9le8_mod64!sxk>!#GR,!$6uX!#5[8!$7o'_fact!#6[k6disp6u!#>ohpc6_di!%dteRod67arm6_p!%stiENTRY!u\iLREG_ar!%_=h4LFIX!#:pk@!#9t,_mode".
Module InflA_Lenlens1.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import InflA_Cl1.InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import InflA_ClS.InflA_LenlensS.
Import InflA_Cl1.InflA_Codelens3.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma order6_read : forall mem (a : Z) i e,
  rod6_clear mem -> 0 <= i < 19 -> a = A6_ORDER + 2 * i -> e = arr_get order_a i ->
  exists bs, rdn s6u_segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a i e HM Hi -> ->. pose proof (order6_cells mem HM i Hi) as Ci. unfold cell in Ci.
  pose proof (order_range i Hi) as Hr.
  eexists. split; [exact Ci|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 2) with 16. lia.
Qed.
End FXG.
Ltac order_read :=
  lazymatch goal with
  | H : rod6_clear ?m |- exists bs, rdn s6u_segs ?m' (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (order6_read m a i _ H); [lia | unfold A6_ORDER; lia | reflexivity]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma ll1_s_alt : forall s h, 0 <= is_have s + 1 < 2 ^ 32 ->
  ll1_s s h = iset_lens (iset_have s (is_have s + 1)) (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv h 3))).
Proof. intros s h H. unfold ll1_s. rewrite wrap32_id by exact H. destruct s; reflexivity. Qed.

Lemma BITSv3 : forall h, 0 <= h -> BITSv h 3 = h mod 2 ^ 3.
Proof. intros h Hh. apply BITSv_mod; lia. Qed.

(* [comment removed for export] *)
Lemma lxor_m1_mod64 : forall a, 0 <= a < 2 ^ 64 -> Z.lxor a (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - a.
Proof.
  intros a Ha. rewrite Z.lxor_m1_r. unfold Z.lnot. rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Lemma bnd19_side : forall h, 0 <= h <= 18 -> szwrap 32 (h + -18) mod 2 ^ 64 <> 1.
Proof.
  intros h Hh. rewrite szwrap32_small by (change (2 ^ 31) with 2147483648; lia). change (2 ^ 64) with 18446744073709551616. lia.
Qed.
(* [comment removed for export] *)
Lemma ne1_side : forall x, - 100 <= x <= 0 -> szwrap 32 x mod 2 ^ 64 <> 1.
Proof.
  intros x Hx. rewrite szwrap32_small by (change (2 ^ 31) with 2147483648; lia). change (2 ^ 64) with 18446744073709551616. lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilL1 : cfg := ilSx [(addr! (AddrU.f_inflate + 0x878)); (addr! (AddrU.f_inflate + 0x8b0)); (addr! (AddrU.f_inflate + 0x918))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section L1.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis LL1C : ll1_stepc_stmt.   (* E9p (      ): the LENLENS step over pinvc, named (       ) *)

  (* [comment removed for export] *)
  Definition LFIXa (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 1 = zw 16209 /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
  Lemma LFIX_LFIXa : forall R, LFIX v R -> LFIXa R.
  Proof. intros R HF. unfold LFIX in HF. destruct HF as (G2 & G27 & G13 & G8 & G11 & G1 & G3 & G4). unfold LFIXa. repeat split; assumption. Qed.
  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac lfixa_close Hfr HR :=
    unfold LFIXa, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "LFIXa LEFT" G end ]
    end.

  (* [comment removed for export] *)
  Definition L1REG (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXa R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 10 = zw A6_ORDER /\ getr R 11 = zw (is_ncode s) /\ getr R 12 = zw (ir_have r) /\ getr R 13 = zw (-19)
    /\ getr R 14 = zw (cv_I0 v + ir_next r) /\ getr R 15 = zw (is_have s + 1) /\ getr R 16 = zw (- is_ncode s)
    /\ getr R 17 = zw (2 * is_have s).
  (* [comment removed for export] *)
  Definition FREG (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXa R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 10 = zw A6_ORDER /\ getr R 12 = zw (ir_have r) /\ getr R 14 = zw (cv_I0 v + ir_next r) /\ getr R 17 = zw (is_have s).

  Ltac open_l1 HJ :=
    let X := fresh in pose proof HJ as X; unfold L1REG in X;
    destruct X as (HF & G9 & G22 & G18 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17); open_fixa HF.

  (* [comment removed for export] *)
  Definition l1pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (25, EVar 40%nat); (19, EVar 41%nat); (10, ELit AddrU.d_inflate__order); (11, EVar 47%nat); (12, EVar 36%nat); (13, ELit (-19));
     (14, EAdd (EVar 43%nat) (EVar 44%nat)); (15, EAdd (EVar 46%nat) (ELit 1)); (16, ESub (ELit 0) (EVar 47%nat)); (17, EVar 45%nat)].
  Definition l1vb : list (nat * Z) := [(45%nat, 64); (46%nat, 32); (47%nat, 32)].
(* [comment removed for export] *)
  Ltac l1_close Hfr HR k :=
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with |- LFIXa _ => lfixa_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); first [assumption | unfold A6_ORDER; assumption] end
          | k
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR n as G; rewrite G; first [reflexivity | unfold A6_ORDER; reflexivity | apply zw_neg_mod | f_equal; lia] end
          | match goal with |- ?G => idtac "L1 LEFT" G end ].

  (* [comment removed for export] *)
  Lemma ll1_go : forall s (c : icall) r R M,
    L1REG s r R -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> 3 <= ir_bits r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x8b0))) M s6u_rom) /\ L1REG s r R1.
  Proof.
    intros s c r R M HJ RI Hh Hn Hb. open_l1 HJ. open_ictx C. open_rinv RI. unfold A6_ORDER in G10.
    arm_symexP (@nil (Z * expr)) ilL1 6%nat [true] (@nil (option expr)) l1pins l1vb v r [2 * is_have s; is_have s; is_ncode s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTL1GO" G end.
    exists R1. split; [by_run Hms|].
    unfold L1REG. l1_close Hfr HR1 fail.
  Qed.

  (* [comment removed for export] *)
  Lemma ll1_pull : forall s c r R M,
    LMEM v (mkW s c r) M -> L1REG s r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> ir_bits r < 3 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x8b0))) M s6u_rom) /\ L1REG s (pull1 c r) R1.
  Proof.
    intros s c r R M HM HJ RI CI Hh Hn Hb Hhv. open_l1 HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *. unfold A6_ORDER in G10.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hhv Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    arm_symexP (@nil (Z * expr)) ilL1 16%nat [false; true; true] (@nil (option expr)) l1pins l1vb v r [2 * is_have s; is_have s; is_ncode s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTL1PULL" G end.
    exists R1. split; [by_run Hms|].
    assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hhv Rnx0 Rhv0 Rnh CI0; lia).
    symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (14%bv : reg) as Q14.
    cbn [famA] in Q22. rewrite bmod_get in Q22 by exact Hby.
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby); assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
    unfold L1REG, pull1; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
    l1_close Hfr HR1 ltac:(first [ rewrite Q12; rewrite szwrap32_small by (clear - Hh32 CI0 Rnh Rnx0; lia); reflexivity
                                   | rewrite Q22; f_equal; lia
                                   | rewrite Q18; rewrite lor8_small by (clear - Rbits Hb; lia); reflexivity
                                   | rewrite Q14; f_equal; lia ]).
  Qed.

  (* [comment removed for export] *)
  Lemma ll1_dry : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> L1REG s r R -> RINV (cv_NI v) (cv_NO v) r ->
    0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> ir_bits r < 3 -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom) /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros s c r R M HM HRC HJ RI Hh Hn Hb Hhv. open_l1 HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. unfold mapped in *. unfold A6_ORDER in G10.
    arm_symexP (@nil (Z * expr)) ilL1 12%nat [false; false] [RVal (EVar 48%nat); RVal (EVar 35%nat)] l1pins (l1vb ++ [(48%nat, 2 ^ 64)]) v r
      [2 * is_have s; is_have s; is_ncode s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTL1DRY" G end.
    exists R1. split; [by_run Hms|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. rewrite Hhv.
    repeat match goal with |- _ /\ _ => split end;
      first [ assumption
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | apply zw_neg_mod | f_equal; lia] end
            | match goal with |- ?G => idtac "L1DRY LEFT" G end ].
  Qed.

  Ltac open_freg HJ :=
    let X := fresh in pose proof HJ as X; unfold FREG in X;
    destruct X as (HF & G9 & G22 & G18 & G10 & G12 & G14 & G17); open_fixa HF.

  (* [comment removed for export] *)
  Lemma ll1_body : forall s c r1 R M,
    is_mode s = LENLENS -> LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> L1REG s r1 R -> RINV (cv_NI v) (cv_NO v) r1 ->
    0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> arr_len (is_lens s) = 320 -> 3 <= ir_bits r1 ->
    let s' := ll1_s s (ir_hold r1) in let r2 := cdrop r1 3 in
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x8b0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ LMEM v (mkW s' c r2) M' /\ RETC v (mkW s' c r2) M' /\ MFRAME v (ir_put r1) (ir_put r1) M M'
      /\ (if is_have s + 1 =? is_ncode s then pc' = (addr! (AddrU.f_inflate + 0x918)) /\ FREG s' r2 R' else pc' = (addr! (AddrU.f_inflate + 0x878)) /\ L1REG s' r2 R').
  Proof.
    intros s c r1 R M Hmode HM HRC HJ RI Hh Hn Halen Hb. cbv zeta. open_l1 HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. unfold mapped in *.
    unfold A6_ORDER in G10.
    pose proof (cell_nlens _ _ _ Fnlens) as Fnl. clear Fnlens.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (order_range (is_have s) ltac:(lia)) as Hor.
    pose proof (is6_have_h _ _ _ _ Msc) as C140.
    assert (Es' : ll1_s s (ir_hold r1) = iset_lens (iset_have s (is_have s + 1)) (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r1) 3))))
      by (apply ll1_s_alt; clear - Hh Hn; lia).
    assert (Hh32 : 0 <= is_have s + 1 < 2 ^ 32) by (clear - Hh Hn; lia).
    pose proof (BITSv3 (ir_hold r1) (proj1 Rhold)) as EB3.
    assert (Hb3 : 0 <= ir_hold r1 mod 2 ^ 3 < 8) by (apply Z.mod_pos_bound; lia).
    (* [comment removed for export] *)
    assert (POST : forall R' (pc : Z),
      (forall rg, reg_in rg [5%bv; 6%bv; 7%bv; 15%bv; 17%bv; 19%bv; 25%bv] = false -> getr R' rg = getr R rg) ->
      getr R' 19 = zw (szwrap 32 (ir_bits r1 + -3)) -> getr R' 25 = zw (ir_hold r1 / 2 ^ 3) ->
      let M' := wbytes (wbytes M (zw (cv_S v + 156)) (Z_to_le_bytes 4 (is_have s + 1)))
                       (zw (cv_S v + arr_get order_a (is_have s) * 2 ^ 1 + 168)) (Z_to_le_bytes 2 (ir_hold r1 mod 2 ^ 3)) in
      LMEM v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M' /\ RETC v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M'
      /\ MFRAME v (ir_put r1) (ir_put r1) M M' /\ LFIXa R'
      /\ getr R' 9 = zw (cv_P0 v + ir_put (cdrop r1 3)) /\ getr R' 25 = zw (ir_hold (cdrop r1 3)) /\ getr R' 19 = zw (ir_bits (cdrop r1 3))
      /\ getr R' 10 = zw A6_ORDER /\ getr R' 12 = zw (ir_have (cdrop r1 3)) /\ getr R' 14 = zw (cv_I0 v + ir_next (cdrop r1 3))).
    { intros R' pc Hfr Q18 Q22. cbv zeta.
      set (M1 := wbytes M (zw (cv_S v + 156)) (Z_to_le_bytes 4 (is_have s + 1))).
      set (s1 := iset_have s (is_have s + 1)).
      assert (HM1 : LMEM v (mkW s1 c r1) M1).
      { apply (LMEM_store_scalar v C s c r1 _ M 156 _ HM); [lia | cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_have_h M (cv_S v) _ s (is_have s + 1) Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM2 : LMEM v (mkW (iset_lens s1 (arr_set (is_lens s1) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r1) 3)))) c r1)
                           (wbytes M1 (zw (cv_S v + 168 + 2 * arr_get order_a (is_have s))) (Z_to_le_bytes 2 (ir_hold r1 mod 2 ^ 3)))).
      { apply (LMEM_store_lens v C s1 c r1 M1 _ _ (BITSv (ir_hold r1) 3) HM1 Hput); [clear - Hor; lia | subst s1; destruct s; exact Halen | rewrite EB3; apply le2_wrap16]. }
      replace (iset_lens s1 (arr_set (is_lens s1) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r1) 3)))) with (ll1_s s (ir_hold r1)) in HM2
        by (rewrite Es'; subst s1; destruct s; reflexivity).
      replace (zw (cv_S v + 168 + 2 * arr_get order_a (is_have s))) with (zw (cv_S v + arr_get order_a (is_have s) * 2 ^ 1 + 168)) in HM2 by (f_equal; lia).
      split; [apply (LMEM_regs v _ c r1 c (cdrop r1 3) _ HM2); reflexivity|].
      split.
      { apply (RETC_regs v (mkW s c r1)); [| reflexivity].
        apply (RETC_other v C); [| clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | unfold sep in CfS; clear - CfS CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
        apply (RETC_other v C); [exact HRC | clear - CS; lia | clear - CS; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | unfold sep in CfS; clear - CfS CS; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
      split.
      { apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | right; left; clear - Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | right; left; clear; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
      unfold LFIXa, INF_FRAME, cdrop; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
      repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); first [assumption | unfold A6_ORDER; assumption] end
              | rewrite Q22; rewrite Z.shiftr_div_pow2 by lia; reflexivity
              | rewrite Q18; rewrite szwrap32_small by (clear - Rbits Hb; lia); rewrite wrap32_id by (clear - Rbits Hb; lia); f_equal; lia
              | match goal with |- ?G => idtac "L1POST LEFT" G end ]. }
    destruct (Z.eqb_spec (is_have s + 1) (is_ncode s)) as [Elast|Nlast].
    - arm_symexP (@nil (Z * expr)) ilL1 30%nat [true; true; true; false]
        [RVal (EVar 48%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
        l1pins (l1vb ++ [(48%nat, 19)]) v r1 [2 * is_have s; is_have s; is_ncode s; arr_get order_a (is_have s)] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x8b0))) M s6u_rom) R' HR' Hfr Hms.
      all: try arm_side.
      all: try order_read.
      all: try (rewrite lxor_m1_mod64 by lia; lia).
      all: try (apply bnd19_side; lia).
      all: try (apply ne1_side; lia).
      all: try (unfold A6_ORDER in *; off_side).
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTL1B1" G end.
      symex_reg HR' (19%bv : reg) as Q18. symex_reg HR' (25%bv : reg) as Q22. symex_reg HR' (17%bv : reg) as Q17.
      assert (HfrW : forall rg, reg_in rg [5%bv; 6%bv; 7%bv; 15%bv; 17%bv; 19%bv; 25%bv] = false -> getr R' rg = getr R rg) by (fr_weak Hfr).
      destruct (POST R' 0 HfrW Q18 Q22) as (HM' & HRC' & MF' & HF' & P9 & P22 & P18 & P10 & P12 & P14).
      eexists R', _, (addr! (AddrU.f_inflate + 0x918)). split; [by_run Hms|]. split; [exact HM'|]. split; [exact HRC'|]. split; [exact MF'|]. split; [reflexivity|].
      unfold FREG. split; [exact HF'|]. split; [exact P9|]. split; [exact P22|]. split; [exact P18|]. split; [exact P10|]. split; [exact P12|]. split; [exact P14|].
      rewrite Q17. unfold ll1_s. destruct s; cbn; rewrite wrap32_id by exact Hh32. f_equal. cbn in Elast. lia.
    - arm_symexP (@nil (Z * expr)) ilL1 30%nat [true; true; true; true]
        [RVal (EVar 48%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
        l1pins (l1vb ++ [(48%nat, 19)]) v r1 [2 * is_have s; is_have s; is_ncode s; arr_get order_a (is_have s)] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x8b0))) M s6u_rom) R' HR' Hfr Hms.
      all: try arm_side.
      all: try order_read.
      all: try (rewrite lxor_m1_mod64 by lia; lia).
      all: try (apply bnd19_side; lia).
      all: try (apply ne1_side; lia).
      all: try (unfold A6_ORDER in *; off_side).
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTL1B2" G end.
      symex_reg HR' (19%bv : reg) as Q18. symex_reg HR' (25%bv : reg) as Q22. symex_reg HR' (15%bv : reg) as Q15. symex_reg HR' (17%bv : reg) as Q17.
      assert (HfrW : forall rg, reg_in rg [5%bv; 6%bv; 7%bv; 15%bv; 17%bv; 19%bv; 25%bv] = false -> getr R' rg = getr R rg) by (fr_weak Hfr).
      destruct (POST R' 0 HfrW Q18 Q22) as (HM' & HRC' & MF' & HF' & P9 & P22 & P18 & P10 & P12 & P14).
      eexists R', _, (addr! (AddrU.f_inflate + 0x878)). split; [by_run Hms|]. split; [exact HM'|]. split; [exact HRC'|]. split; [exact MF'|]. split; [reflexivity|].
      unfold L1REG. split; [exact HF'|]. split; [exact P9|]. split; [exact P22|]. split; [exact P18|]. split; [exact P10|].
      split; [rewrite (Hfr (11%bv : reg) eq_refl), G11; unfold ll1_s; destruct s; reflexivity|].
      split; [exact P12|]. split; [rewrite (Hfr (13%bv : reg) eq_refl); exact G13|]. split; [exact P14|].
      rewrite Q15, Q17, (Hfr (16%bv : reg) eq_refl), G16.
      unfold ll1_s; destruct s; cbn; rewrite wrap32_id by exact Hh32. cbn in Nlast, Hh32.
      repeat split; f_equal; lia.
  Qed.

  (* [comment removed for export] *)
  Definition l1post (w : iw) (M : word -> option byte) (res : ares unit) (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | ARun _ w' => pc' = (addr! (AddrU.f_inflate + 0x918)) /\ is_mode (w_s w') = LENLENS /\ is_have (w_s w') = is_ncode (w_s w')
                   /\ FREG (w_s w') (w_r w') R' /\ LMEM v w' M' /\ RETC v w' M' /\ LX v w'
                   /\ pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w'
                   /\ same_blocks (w_s w) (w_s w') /\ MFRAME v (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ALeave w' => arm_post v w M (ALeave w') R' M' pc'
    | ARet _ _ => False
    end.

  Lemma l1post_chain : forall w0 w1 M0 M1 res R' M' pc',
    same_blocks (w_s w0) (w_s w1) -> MFRAME v (ir_put (w_r w0)) (ir_put (w_r w1)) M0 M1 ->
    l1post w1 M1 res R' M' pc' -> l1post w0 M0 res R' M' pc'.
  Proof.
    intros w0 w1 M0 M1 res R' M' pc' HS HF H. destruct res as [u w'|w'|rc w']; cbn [l1post] in *; [| | exact H].
    - destruct H as (A & B & B' & G & HM & HRC & HX & HP & SB & MF).
      split; [exact A|]. split; [exact B|]. split; [exact B'|]. split; [exact G|]. split; [exact HM|]. split; [exact HRC|].
      split; [exact HX|]. split; [exact HP|]. split; [exact (same_blocks_trans _ _ _ HS SB) | exact (MFRAME_trans v _ _ _ _ _ _ HF MF)].
    - exact (arm_post_chain v w0 w1 M0 M1 _ _ _ _ HS HF H).
  Qed.

  Lemma lenlens_facts : forall s c r,
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_mode s = LENLENS ->
    4 <= is_ncode s <= 19 /\ 0 <= is_have s <= 19 /\ arr_len (is_lens s) = 320
    /\ RINV (cv_NI v) (cv_NO v) r /\ CINV (cv_NI v) (cv_NO v) c.
  Proof.
    intros s c r HP Hmode. open_pinv HP.
    destruct PS as (_ & _ & (Alens & _ & _) & _ & QL & _). destruct (QL Hmode) as (QN & QD & QC & QH & _).
    split; [exact QC|]. split; [exact QH|]. split; [exact Alens|]. split; [exact RI | exact CI].
  Qed.
  (* [comment removed for export] *)
  Lemma ll1_trip : forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_have s < is_ncode s ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> L1REG s r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ ((exists r1, NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)
             /\ LMEM v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M' /\ RETC v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M'
             /\ LX v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) /\ pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3))
             /\ is_mode (ll1_s s (ir_hold r1)) = LENLENS /\ is_have (ll1_s s (ir_hold r1)) = is_have s + 1 /\ is_ncode (ll1_s s (ir_hold r1)) = is_ncode s
             /\ same_blocks s (ll1_s s (ir_hold r1)) /\ MFRAME v (ir_put r) (ir_put (cdrop r1 3)) M M'
             /\ (if is_have s + 1 =? is_ncode s then pc' = (addr! (AddrU.f_inflate + 0x918)) /\ FREG (ll1_s s (ir_hold r1)) (cdrop r1 3) R'
                 else pc' = (addr! (AddrU.f_inflate + 0x878)) /\ L1REG (ll1_s s (ir_hold r1)) (cdrop r1 3) R'))
          \/ (NEEDBITS 3 (mkW s c r) = ALeave (mkW s c r) /\ M' = M /\ pc' = pc6_leave /\ LREG_leave v (mkW s c r) R')).
  Proof.
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    intros s c r R M Hmode HP Hlt HM HRC HX HJ.
    destruct (lenlens_facts s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    pose proof RI as RI0. open_rinv RI0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    (* [comment removed for export] *)
    assert (HEAD : exists R1 res, NEEDBITS 3 (mkW s c r) = res /\
              match res with
              | ARun _ w1 => exists r1, w1 = mkW s c r1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ 3 <= ir_bits r1 /\ same5 r r1
                  /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x8b0))) M s6u_rom) /\ L1REG s r1 R1
              | ALeave w1 => w1 = mkW s c r /\ ir_bits r < 3
                  /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom) /\ LREG_leave v (mkW s c r) R1
              | ARet _ _ => False
              end).
    { destruct (Z_lt_le_dec (ir_bits r) 3) as [LT|GE].
      - unfold NEEDBITS. rewrite NEEDBITS_k_S. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; exact LT).
        destruct (Z.eqb_spec (ir_have r) 0) as [Hz|Hz].
        + destruct (ll1_dry s c r R M HM HRC HJ RI ltac:(lia) ltac:(lia) LT Hz) as (R1 & Hms1 & HL1).
          exists R1, (ALeave (mkW s c r)). split; [reflexivity|]. split; [reflexivity|]. split; [exact LT|]. split; [exact Hms1 | exact HL1].
        + destruct (pull1_RINV (cv_NI v) (cv_NO v) s c r ltac:(lia) ltac:(lia) RI CI ltac:(lia) ltac:(lia)) as [Ep HR1].
          rewrite Ep. rewrite NEEDBITS_k_done by (cbn; lia).
          destruct (ll1_pull s c r R M HM HJ RI CI ltac:(lia) ltac:(lia) LT ltac:(lia)) as (R1 & Hms1 & HJ1).
          exists R1, (ARun tt (mkW s c (pull1 c r))). split; [reflexivity|]. exists (pull1 c r).
          split; [reflexivity|]. split; [exact HR1|]. split; [cbn; lia|]. split; [repeat split; reflexivity|]. split; [exact Hms1 | exact HJ1].
      - unfold NEEDBITS. rewrite NEEDBITS_k_done by exact GE.
        destruct (ll1_go s c r R M HJ RI ltac:(lia) ltac:(lia) GE) as (R1 & Hms1 & HJ1).
        exists R1, (ARun tt (mkW s c r)). split; [reflexivity|]. exists r.
        split; [reflexivity|]. split; [exact RI|]. split; [exact GE|]. split; [repeat split; reflexivity|]. split; [exact Hms1 | exact HJ1]. }
    destruct HEAD as (R1 & res & HN & HRES). destruct res as [u w1 | w1 | rc w1]; [| | destruct HRES].
    - (* [comment removed for export] *)
      destruct u. destruct HRES as (r1 & -> & RI1 & Hb1 & S5 & Hms1 & HJ1). destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      destruct (LL1C (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(lia) ltac:(lia) s c r r1 HP Hmode Hlt HN) as [HP2 _].
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | cbn; exact Q5]).
      pose proof (ll1_s_fields s (ir_hold r1)) as (Fm & Fn & Fh & Fl & Fsb).
      destruct (ll1_body s c r1 R1 M Hmode HM1 HRC1 HJ1 RI1 ltac:(lia) ltac:(lia) Halen Hb1) as (R2 & M2 & pc2 & Hms2 & HM2 & HRC2 & MF2 & HK).
      assert (HX2 : LX v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3))).
      { open_lx HX. apply (LX_step0 v s c r _ c _ HX NH NB); try (destruct s; reflexivity).
        - rewrite Fm. exact Xlive.
        - unfold cdrop; cbn [ir_in irset_bits irset_hold]. exact Q3.
        - unfold cdrop; cbn [ir_ret irset_bits irset_hold]. rewrite Q5. exact Xret.
        - exact Xmsg.
        - rewrite Fm. replace (is_back (ll1_s s (ir_hold r1))) with (is_back s) by (unfold ll1_s; destruct s; reflexivity). exact Xbk. }
      exists R2, M2, pc2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      left. exists r1. split; [exact HN|]. split; [exact HM2|]. split; [exact HRC2|]. split; [exact HX2|]. split; [exact HP2|].
      split; [rewrite Fm; exact Hmode|]. split; [rewrite Fh; apply wrap32_id; lia|]. split; [exact Fn|]. split; [exact Fsb|].
      split; [rewrite <- Q1; unfold cdrop; cbn [ir_put irset_bits irset_hold]; exact MF2 | exact HK].
    - (* [comment removed for export] *)
      destruct HRES as (-> & Hb0 & Hms1 & HL1).
      exists R1, M, pc6_leave. split; [exact Hms1|]. right. split; [exact HN|]. split; [reflexivity|]. split; [reflexivity | exact HL1].
  Qed.

  Lemma ll1_loop : forall k s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    is_have s < is_ncode s -> is_ncode s - is_have s <= Z.of_nat (S k) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> L1REG s r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x878))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ l1post (mkW s c r) M (lenlens_while1 (S k) (mkW s c r)) R' M' pc'.
  Proof.
    induction k as [|k IH]; intros s c r R M Hmode HP Hlt Hk HM HRC HX HJ.
    - destruct (ll1_trip s c r R M Hmode HP Hlt HM HRC HX HJ) as (R2 & M2 & pc2 & Hms & [(r1 & HN & HM2 & HRC2 & HX2 & HP2 & Fm & Fh & Fn & Fsb & MF2 & HK) | (HN & -> & -> & HL)]).
      + rewrite (ll1_step_run 0 s c r r1 Hlt HN).
        destruct (Z.eqb_spec (is_have s + 1) (is_ncode s)) as [EL|EL]; [| exfalso; cbn in Hk; lia].
        destruct HK as [-> HF2]. rewrite (ll1_done 0) by (rewrite Fn, Fh; lia).
        exists R2, M2, (addr! (AddrU.f_inflate + 0x918)). split; [exact Hms|].
        cbn [l1post w_s w_r]. split; [reflexivity|]. split; [exact Fm|]. split; [rewrite Fh, Fn; exact EL|].
        split; [exact HF2|]. split; [exact HM2|]. split; [exact HRC2|]. split; [exact HX2|]. split; [exact HP2|]. split; [exact Fsb | exact MF2].
      + rewrite (ll1_step_leave 0 s c r _ Hlt HN).
        exists R2, M, pc6_leave. split; [exact Hms|].
        cbn [l1post arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL].
    - destruct (ll1_trip s c r R M Hmode HP Hlt HM HRC HX HJ) as (R2 & M2 & pc2 & Hms & [(r1 & HN & HM2 & HRC2 & HX2 & HP2 & Fm & Fh & Fn & Fsb & MF2 & HK) | (HN & -> & -> & HL)]).
      + rewrite (ll1_step_run (S k) s c r r1 Hlt HN).
        destruct (Z.eqb_spec (is_have s + 1) (is_ncode s)) as [EL|EL].
        * destruct HK as [-> HF2]. rewrite (ll1_done (S k)) by (rewrite Fn, Fh; lia).
          exists R2, M2, (addr! (AddrU.f_inflate + 0x918)). split; [exact Hms|].
          cbn [l1post w_s w_r]. split; [reflexivity|]. split; [exact Fm|]. split; [rewrite Fh, Fn; exact EL|].
          split; [exact HF2|]. split; [exact HM2|]. split; [exact HRC2|]. split; [exact HX2|]. split; [exact HP2|]. split; [exact Fsb | exact MF2].
        * destruct HK as [-> HJ2].
          destruct (IH (ll1_s s (ir_hold r1)) c (cdrop r1 3) R2 M2 Fm HP2 ltac:(rewrite Fh, Fn; lia) ltac:(rewrite Fh, Fn; cbn in Hk |- *; lia) HM2 HRC2 HX2 HJ2)
            as (R' & M' & pc' & Hms3 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
          exact (l1post_chain (mkW s c r) (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M M2 _ _ _ _ Fsb MF2 HPOST).
      + rewrite (ll1_step_leave (S k) s c r _ Hlt HN).
        exists R2, M, pc6_leave. split; [exact Hms|].
        cbn [l1post arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL].
  Qed.
End L1.
End FXG.
End InflA_Lenlens1.
Export InflA_Lenlens1.

Module InflA_Lenlens2.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import InflA_Cl1.InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import InflA_ClS.InflA_LenlensS.
Import InflA_Cl1.InflA_Codelens3.
Import InflA_Lenlens1.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)


Definition ilL2 : cfg := ilSx [(addr! (AddrU.f_inflate + 0x934)); (addr! (AddrU.f_inflate + 0x97c))] [].

Section L2.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Definition TREG (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ LVR v r R /\ getr R 26 = zw (cv_I0 v + ir_next r).

  (* [comment removed for export] *)
  Lemma ll2_fill : forall k s c r R M i,
    Z.of_nat k = 19 - i -> 0 <= i <= 18 -> arr_len (is_lens s) = 320 ->
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    getr R 2 = zw (cv_sp v - 256) -> getr R 8 = zw (cv_S v) -> getr R 10 = zw A6_ORDER -> getr R 11 = zw (2 * i) -> getr R 12 = zw (A6_ORDER + 2 * i) ->
    exists R' M',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x934))) M s6u_rom) (mkst R' (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x97c))) M' s6u_rom)
      /\ LMEM v (mkW (iset_have (iset_lens s (fillo (is_lens s) i k)) 19) c r) M'
      /\ (forall rg, reg_in rg [10; 11; 12; 13; 14; 16]%bv = false -> getr R' rg = getr R rg)
      /\ MFRAME v (ir_put r) (ir_put r) M M'
      /\ (forall w0, RETC v w0 M -> RETC v w0 M').
  Proof.
    induction k as [|k IH]; intros s c r R M i Hk Hi Halen HM Hput G2 G27 G10 G11 G12; [lia|].
    open_ictx C. open_lmem HM. open_frame Mfr. unfold mapped in *. unfold A6_ORDER in G10, G12.
    pose proof (cell_nlens _ _ _ Fnlens) as Fnl. clear Fnlens.
    pose proof (order_range i ltac:(lia)) as Hor.
    destruct (Z.eq_dec i 18) as [Elast|Nlast].
    - (* [comment removed for export] *)
      assert (K0 : k = 0%nat) by lia. subst k.
      symex s6u_segs ilL2 20%nat [true; true; false] [RVal (EVar 35%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
        [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit AddrU.d_inflate__order); (11, EVar 34%nat); (12, EAdd (ELit AddrU.d_inflate__order) (EVar 34%nat))]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 38); (35%nat, 19)]
        NoRegions [cv_sp v - 256; cv_S v; 2 * i; arr_get order_a i] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x934))) M s6u_rom) R' HR' Hfr Hms.
      all: try arm_side.
      all: try order_read.
      all: try (rewrite lxor_m1_mod64 by lia; lia).
      all: try (unfold A6_ORDER in *; off_side).
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2A" G end.
      set (M1 := wbytes M (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 156)) (Z_to_le_bytes 4 19)) in *.
      set (s1 := iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)).
      assert (HM1 : LMEM v (mkW s1 c r) M1).
      { subst M1 s1. replace (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) with (zw (cv_S v + 168 + 2 * arr_get order_a i)) by (f_equal; lia).
        replace (arr_set (is_lens s) (arr_get order_a i) 0) with (arr_set (is_lens s) (arr_get order_a i) (wrap16 0)) by reflexivity.
        apply (LMEM_store_lens v C s c r M (arr_get order_a i) 0 0 HM Hput); [clear - Hor; lia | exact Halen | reflexivity]. }
      assert (HM2 : LMEM v (mkW (iset_have s1 19) c r) M2).
      { apply (LMEM_store_scalar v C s1 c r _ M1 156 _ HM1); [lia | cbn; lia | exact Hput | | subst s1; destruct s; reflexivity | subst s1; destruct s; reflexivity | subst s1; destruct s; reflexivity | subst s1; destruct s; reflexivity].
        apply (is6_upd_have_h M1 (cv_S v) _ s1 19 (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      exists R', M2. split; [subst M2 M1; by_run Hms|].
      split; [subst i; cbn [fillo]; subst s1; exact HM2|].
      split; [fr_weak Hfr|].
      subst M2 M1. split.
      { apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | right; left; clear - Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
      intros w0 H0.
      apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS CS; cbn; lia].
      apply (RETC_other v C); [exact H0 | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | unfold sep in CfS; clear - CfS CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    - (* [comment removed for export] *)
      symex s6u_segs ilL2 20%nat [true; true; true] [RVal (EVar 35%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
        [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit AddrU.d_inflate__order); (11, EVar 34%nat); (12, EAdd (ELit AddrU.d_inflate__order) (EVar 34%nat))]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 38); (35%nat, 19)]
        NoRegions [cv_sp v - 256; cv_S v; 2 * i; arr_get order_a i] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x934))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try order_read.
      all: try (rewrite lxor_m1_mod64 by lia; lia).
      all: try (unfold A6_ORDER in *; off_side).
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2B" G end.
      set (M1 := wbytes M (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)) in *.
      set (s1 := iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)).
      assert (HM1 : LMEM v (mkW s1 c r) M1).
      { subst M1 s1. replace (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) with (zw (cv_S v + 168 + 2 * arr_get order_a i)) by (f_equal; lia).
        replace (arr_set (is_lens s) (arr_get order_a i) 0) with (arr_set (is_lens s) (arr_get order_a i) (wrap16 0)) by reflexivity.
        apply (LMEM_store_lens v C s c r M (arr_get order_a i) 0 0 HM Hput); [clear - Hor; lia | exact Halen | reflexivity]. }
      symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (12%bv : reg) as Q12.
      destruct (IH s1 c r R1 M1 (i + 1) ltac:(lia) ltac:(lia) ltac:(subst s1; destruct s; cbn; rewrite arr_len_set; exact Halen) HM1 Hput
                  ltac:(rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2) ltac:(rewrite (Hfr1 (8%bv : reg) eq_refl); exact G27)
                  ltac:(rewrite (Hfr1 (10%bv : reg) eq_refl); unfold A6_ORDER; exact G10)
                  ltac:(rewrite Q11; f_equal; lia) ltac:(rewrite Q12; unfold A6_ORDER; f_equal; lia))
        as (R' & M' & Hms2 & HM' & Hfr' & MF' & RC').
      exists R', M'. split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      split.
      { replace (fillo (is_lens s) i (S k)) with (fillo (is_lens s1) (i + 1) k) by (subst s1; destruct s; reflexivity).
        replace (iset_lens s (fillo (is_lens s1) (i + 1) k)) with (iset_lens s1 (fillo (is_lens s1) (i + 1) k)) by (subst s1; destruct s; reflexivity).
        exact HM'. }
      split; [intros rg Hrg; rewrite (Hfr' rg Hrg); apply Hfr1; eapply reg_in_sub; [| exact Hrg]; reflexivity|].
      subst M1. split.
      { apply (MFRAME_trans v (ir_put r) (ir_put r) (ir_put r) M (wbytes M (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)) M'); [| exact MF'].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | right; left; clear - Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
      intros w0 H0. apply RC'.
      apply (RETC_other v C); [exact H0 | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | unfold sep in CfS; clear - CfS CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma ll2_seg : forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_ncode s <= is_have s ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> FREG v s r R ->
    let s2 := iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19 in
    exists R' M',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x918))) M s6u_rom) (mkst R' (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x97c))) M' s6u_rom)
      /\ LMEM v (mkW s2 c r) M' /\ RETC v (mkW s2 c r) M' /\ TREG r R' /\ MFRAME v (ir_put r) (ir_put r) M M'.
  Proof.
    intros s c r R M Hmode HP Hge HM HRC HR. cbv zeta.
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    pose proof HR as HR0. unfold FREG, LFIXa, INF_FRAME in HR. destruct HR as ((G2 & G27 & G8 & G1 & G3 & G4) & G9 & G22 & G18 & G10 & G12 & G14 & G17). unfold A6_ORDER in G10.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z_lt_le_dec 18 (is_have s)) as [H19|H18].
    - (* [comment removed for export] *)
      arm_symexP (@nil (Z * expr)) ilL2 8%nat [true] (@nil (option expr))
        [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
         (10, ELit AddrU.d_inflate__order); (12, EVar 36%nat); (14, EAdd (EVar 43%nat) (EVar 44%nat)); (17, EVar 45%nat)]
        [(45%nat, 32)] v r [is_have s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x918))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2S1" G end.
      assert (E19 : is_have s = 19) by lia.
      replace (iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19) with s
        by (rewrite E19; change (Z.to_nat (19 - 19)) with 0%nat; cbn [fillo]; rewrite <- E19; destruct s; reflexivity).
      exists R1, M. split; [by_run Hms1|]. split; [exact HM0|]. split; [exact HRC|]. split; [| apply MFRAME_refl].
      unfold TREG, LVR, INF_FRAME.
      repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
              | match goal with |- ?G => idtac "TREG1 LEFT" G end ].
    - (* [comment removed for export] *)
      arm_symexP (@nil (Z * expr)) ilL2 12%nat [false] (@nil (option expr))
        [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
         (10, ELit AddrU.d_inflate__order); (12, EVar 36%nat); (14, EAdd (EVar 43%nat) (EVar 44%nat)); (17, EVar 45%nat)]
        [(45%nat, 32)] v r [is_have s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x918))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2S2" G end.
      symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (12%bv : reg) as Q12.
      destruct (ll2_fill (Z.to_nat (19 - is_have s)) s c r R1 M (is_have s) ltac:(lia) ltac:(lia) Halen HM0 Hput
                  ltac:(rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2) ltac:(rewrite (Hfr1 (8%bv : reg) eq_refl); exact G27)
                  ltac:(rewrite (Hfr1 (10%bv : reg) eq_refl); unfold A6_ORDER; exact G10)
                  ltac:(rewrite Q11; f_equal; lia) ltac:(rewrite Q12; unfold A6_ORDER; f_equal; lia))
        as (R' & M' & Hms2 & HM' & Hfr' & MF' & RC').
      exists R', M'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
      split; [exact HM'|]. split; [apply RC'; exact HRC|]. split; [| exact MF'].
      unfold TREG, LVR, INF_FRAME.
      repeat match goal with |- _ /\ _ => split end;
        (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr' n eq_refl) end;
         first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
               | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
               | match goal with |- ?G => idtac "TREG2 LEFT" G end ]).
  Qed.
End L2.
End FXG.
End InflA_Lenlens2.
Export InflA_Lenlens2.
Module InflA_Lenlens3.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvTab.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InftreesCoverage.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ItCovIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCov.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvTbl.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Match2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflDec6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist3.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.Callee6i.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflMem2.
Import InflA_Cl1.InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import InflA_Cl1.InflA_Codelens3.
Import InflA_ClS.InflA_LenlensS.
Import InflA_Lenlens1.
Import InflA_Lenlens2.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma llt_facts_of_pinv : forall v s c r,
  is_mode s = LENLENS -> is_have s = 19 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
  arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 65536)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 65536)
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32)
  /\ (forall i, 0 <= i < 19 -> 0 <= arr_get (is_lens s) (0 + i) <= 7)
  /\ RINV (cv_NI v) (cv_NO v) r /\ CINV (cv_NI v) (cv_NO v) c /\ ir_ret r = 0.
Proof.
  intros v s c r Hmode H19 HP. open_pinv HP.
  destruct PS as (_ & _ & (Alens & Awork & Acodes) & _ & QLc & _). destruct (QLc Hmode) as (QN & QD & QC & QH & QL).
  pose proof SR as X. unfold SRNGq in X. do 26 (destruct X as [_ X]). destruct X as ((BL & BW & BC) & _).
  pose proof PX as XI'. unfold xinv in XI'. cbn [w_s w_c w_r] in XI'. destruct XI' as (XR & _).
  split; [exact Alens|]. split; [exact Awork|]. split; [exact Acodes|].
  split; [intros i Hi; pose proof (BL i Hi); lia|]. split; [intros i Hi; pose proof (BW i Hi); lia|]. split; [exact BC|].
  split; [intros i Hi; rewrite Z.add_0_l; destruct (order_cover i Hi) as (j & Hj & <-); apply QL; rewrite H19; exact Hj|].
  split; [exact RI|]. split; [exact CI|].
  destruct XR as [XR|XR]; [exact XR | rewrite Hmode in XR; cbv in XR; discriminate].
Qed.

(* [comment removed for export] *)
Definition llB_res (flush : Z) (s1 : inflate_state) (c : icall) (r : iregs) (ret : Z) : ares unit :=
  if negb (ret =? 0) then ARun tt (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_code_lengths_set) (irset_ret r ret))
  else arm_CODELENS ivar_16 flush (mkW (iset_mode (iset_have s1 0) CODELENS) c (irset_ret r ret)).

(* [comment removed for export] *)
Definition HREGc (v : icv) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
  LFIXc v R /\ LVARS v (mkW s c r) R.
(* [comment removed for export] *)
Definition codelens_core_stmt (v : icv) : Prop :=
  forall s c r R M,
    is_mode s = CODELENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> HREGc v s c r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x9dc))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_CODELENS ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.

(* [comment removed for export] *)
End FXG.
Strategy expand [ll_call].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma ll_S1_alt : forall s (t : Z * arr * Z * Z * arr),
  iset_work (iset_codes (iset_next (if 136 =? 136 then iset_lenbits (iset_next (iset_lenbits (iset_distcode (iset_lencode s (CDyn 0)) (CDyn 0)) 7) 0) (it_bits t)
                                     else iset_distbits (iset_next (iset_lenbits (iset_distcode (iset_lencode s (CDyn 0)) (CDyn 0)) 7) 0) (it_bits t)) (it_table t)) (it_tbl t)) (it_work t)
  = ll_S1 s t.
Proof. intros s t. cbn [Z.eqb]. unfold ll_S1. destruct s; reflexivity. Qed.

Lemma MFRAME_itable : forall v p M M' pbo,
  ictx v -> 0 <= p -> (pbo = 136 \/ pbo = 140) -> (forall x, M x <> None -> M' x <> None) -> agree_out (ITF v pbo) M M' -> MFRAME v p p M M'.
Proof.
  intros v p M M' pbo C Hp Hpb Hg Hag. split; [lia|]. split; [exact Hg|].
  intros x N1 N2 N3 N4. apply Hag. unfold ITF, in_franges, INF_FRAME, INF_SCRATCH in *. clear - N1 N2 Hpb. lia.
Qed.

(* [comment removed for export] *)
Definition ilCB : cfg := ilS.

Section SegT.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis ITABLE : itable_run6.
  Hypothesis CCORE : codelens_core_stmt v.

  (* [comment removed for export] *)
  Definition BREG (s : inflate_state) (c : icall) (r : iregs) (ret : Z) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ LVARS v (mkW s c r) R /\ getr R 10 = zw ret.
  Definition bpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (25, EVar 40%nat); (19, EVar 41%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat)); (10, EVar 45%nat)].

  (* [comment removed for export] *)
  Lemma llt_segB : forall s c r R M ret,
    is_mode s = LENLENS -> RINV (cv_NI v) (cv_NO v) r -> ir_ret r = 0 -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
    (ret = 0 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (iset_mode (iset_have s 0) CODELENS) c (irset_ret r 0))) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> BREG s c r ret R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x9b0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (llB_res (cv_flush v) s c r ret) R' M' pc'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Ll ()) [] "#BWyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5g0000S10g001PS11g002hS12g004@g004lS13g005JS14g005oS15g006TS16O1O1S17O1S18g0079S19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g007\S1BQ!sv&;!sd%CO1pB1!u#$Dg008>S1Eg008\S1FQ!s1$96S1Gf5O1g00:NS1HO3g00;fS1Ig00=9S1Jp,1v!sF$>DS1K!s4%f4O3Q!sj'?OS1L!sj&@fS1M!sj$ADS1N!sJ%f3Q1MO3S1OQ!s9,g00A^S1P!ua%3!s=-B<S1Q!s=&O2O2!sA&4!sk&Rg00BZS1SQ!tj'Q!te'g00CoS1T!s4+E:S1U!s4+FGS1Vg00G\S1Wg00I6S1Xf:Q1MO2g00JPS1YO2f9g00KiS1Zf8!sA$O3O5!ve%g00MCS1[p,1vQ1Vf:f9f8O3f6!uh$NOS1\!sA';f:f9O3f7!sA$OYS1]!sA'<f;f:O3!tB$Paf=!s7$8f:O5g00RCS1^!uh$@g00R^S1_f;g00S_S1`Q18Q1P!y6/ag00TBS1bO3S1c!sy$T^S1dg00UbS1eg00V?S1f!uz+WJS1gO2S1hO1S1iO3Q!t='Q1_f;Q!t3,!z4$jQ!t%%kO2Q!s|$XYS1l!st%O1S1m!sg>5Q14Q!{$%nO1S1oO1S1p!sw&q!sw'YcS1r!sw,s!sw>4!um+t!sl&uO2Q1_g00ZnS1v!x|'uO2S1w!so>!tb$x!sj&y!sj$Q!se,yO2S1z!se$g00\9S1{!x%'>f=f<O3f;!zo&!uj7!~=$|O1S1}!t0&~!ub$f9!{7'!s$%g00]DS20Q1AQ1AQ20Q1DQ1D!s/$E!s%$^g00]^S21g00^aS22g00_mS23p,2fxf?g00`nS24Q1?!tK'!w:%5!s%=4!s%$;O1S25O1!vl$2!vs$!s1%7!s1'!s7'8O2S29f>g00aTS2:O5Q!tN'2Q!tI$f0O2S2;f1Q2:O5S2<!{X$b_S2=!vU'BfAf@O3S2>!so$cmS2?g00eIS2@!#3W%!sI$f=O5f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f0!wU,=Q1cO2Q!{B4>Q!{+%m!s>5!zK$s!s>5!yu$w!s>5!yI$!y8%Q!y3,Af@f?O3f>!y3/>Q!xm'<!xm1!sz0?!tj:?!tj:?!tj:?!tj82>f?!tb/?!tb+=!tb/Q!zJ@Q21Q22!xk+CQ29fB!xa$Q2<O3Q!x\,FfEfDO3S2AfBQ2?Q!xR+!s?$fA!xR/!xK'!xE'!x?7A!v;:B!v;:B!v;:B!x#;EfDfCO3fB!vC/B!vC+@!vC0!sx/C!tP:C!tP:C!we9AfC!tH/C!tH+A!tH,!wcPGQ29fF!wc8JfIfHO3S2BfF!wc0!s?$fE!wcSE!uy:F!uy:F!wK;IfHfGO3fF!v%/F!v%+D!v%-!sv/G!t6:G!w19BfG!t-/G!t-+E!#?T'!w/OKQ29fJ!w/8NfMfLO3S2CfJ!w/0!s?$fI!w/SI!u_:J!vo;MfLfKO3fJ!ug/J!ug+H!#B=+!st-K!vU9CfK!sl/K!sl+I!sl%!vSPOQ29fN!vS8RfQfPO3S2DfN!vS0!s?$fM!vSSM!#=d$2E!uH$S2F!vA1QfPfOO3fN!uS/N!uS+L!uS&!v#-DfO!sR/O!sR+MO1O3!u}PSQ29fR!u}8VfUfTO3S2GfR!u}0!s?$fQ!u}K!u_+TfSfRO3fQ!u3/R!u3+PO1O3f1!u\+GfS!y|2T!#Be04!#@u$2HO1S2IO1S2J!#@z$2KO!#C^%fWS2LfUO1!#IT$!sr:nO1S2M!sb&N!sb'goS2Og00hLS2Pp!#F9&iWS2Q!sx$2!sz@4!#@z,!#D^$2RO1S2SO1S2TO1S2U!t?&V!t?'jnS2W!t{D4!t~&XO1S2Y!sj&Z!sj'lFS2[!sj,!sg7!tb$!t[%\O1S2]O1S2^!so&_!so$Q!uo$m^S2`!uo+niS2a!uo,!#8_UXQ29fW!z&8[fZfYO3fW!z#0!s<$fV!|~SVQ!xo&Q2LfW!vm6WQ!xT&Q2OQ!xJ'Q2QfX!xE8WQ!wj&Q2W!sI$!sG6!wG%Q2[!sG,!sD-!vt+Q!vo'Q2a!t<,!#9H5X!tq;Y!tq8X!tq/Y!tq6X!tq/Y!tq3X!tq;Y!tq/!x[P\Q29f[!x[8_f^f]O3f[!x[0!s<$fZ!x[SZ!vG;[!vG8[!vG/\!vG6[!vG/\!vG3[!vG;\!vG0!sw/\!t@/]!t@6\!t@/]!t@3\!t@;]!t@,!w_P`Q29f_!w_8cfbfaO3f_!w_0!s<$f^!w_S^!un/_!un6_!un/`!un3_!un;`!un-!su/`!su/a!su3`!su;a!y=+!vcOdQ29fc!vc8gfffeO3fc!vc0!s<$fb!vcSb!uK/c!uK3c!uK;d!uK'g010Ap,1vp,1CO2g011M!#Vf0!#8e'6O1Q1bg012MS2b!s<-O2dO3S2cO2O1g0130!sv,Q1^g014;S2!tQ%Og014WQ1g!t9$5eS2eO2Q!#[?&!sV'76S2f!s<+g017RS2gQ1a!#=o,!s%+!#<&%hO1S2iO1S2jO1S2kO1S2lO2S2mO!#`%%g017oS2n!t#+!st$<O1S2oO2S2p!#`H$2qO2S2r!to$8O!uA0Q2fQ1MQ!#[O'2S2s!s=&2O!s=+!#X3,!s%$!ti%tO1S2uO1S2vO1S2wO1S2xO2S2yQ!tq,Q2n!sm-jO2S2z!td&{O2S2|O2S2}g019Z!tg8l!tg,~!tg-l!tg7!#?f&2w!v_$30!yS$!s$$S31O2S32!th3!sn'!vN$3!#d]%34O2S35O2S36g01:d!th7!z:'O2S37!th,!zQ+!#dR&O!tB%S38!sK$dQ1x!sB-S39!sv$!#e#&!y&+!xb$3:O2S3;O2S3<O2O2S3=O2S3>g01;o!tc8P!t#,?!tc-!#8r&!#f-&!tc+@!tc'M!sB-S3A!sv$!s7&Q!tP%BO2S3CO2S3DO2S3Eg01=:!tS2dQ1Mg01>ES3F!st,G!tX,!s='Q!#gR&!tX&Q1N!#50&E!sB+!wT&H!s=&!sb,M!#5`'!y>+!su-d!sg,!vm%2JO2S3I!#:E&!sX%!to,!x},!t0+!x}%J!t8&!s$%S3KO2S3Lg01?P!un6!#5O'O2S3MQ2d!s7+!x>$RO1S3NO2S3OO2S3Pg01@^!sm7!#jV&O2!tx$U!uA01PQ1>O1S3QO2S3R!tf%Sg01Ak!sr1!wT-C9S3!v=-fQ!s4'Q!sg%!sU2DDS3!tQ0!s4'!sU-!sR'EOS3V!sR0V!sR0O2O2g01F[p!#76-GjS3Wg01HF!s=0IRS3X!#33+2x!s<$J!vC/3X!}i,31!sF$Kj!sF-!x{&!|m-YQ3X!}K7!#mn&1M6!sf5!{p-Z!sf$!|N5!sf+NB!tn1!{H6g01ON!ua0P[S3[Q1eQ1hQ2eO2S3\Q2OQ1g!s4&]!u}04g01Q\!t5/[Q3\Q3]!v'04g01Ri!sL/Y!sO,!ux54!u8+T!ux/3Z!s[-!um4!s[,UC!t^7!us54g01VP!sR1!uR-!u84W]!sR=!u;6g01Xj!sX>!u85g01Z7!sX=!u89[Dp!vv3!u/-!v|@\Qp!v|3!sa0!w&>]^!tv2!s^-!tv9^k!sX1!tg4!v0:`8p!uV3!sa5!tA6!ty+aEp!u\3!t84!sg@bR!sg-2d!#@`+!#A\-2I!#=b$^O2S3_!|X$c_!s^132Q3\!s@$dnp!#Eu$p+01Ip+01Hp+01GO3p+01Ef}!up$f:!s4$O1g01gJS3`!s[-J!s`,O3S3ap+01Ff~!s^$hUS3b!s7$!w]+g01ia!yc,!#;H-cg01jkS3dg01lES3eQ3a!sW$mYS3!#DY'!t#$nd!tP-K!tU,O3S3g!u7$p+01@O4g0201S3hQ22!s=$!#AN?|O1S3i!v\%j!s,%kO2S3lQ1ag0214S3mQ3mg021SS3n!sH%o!#C~215!sp$O1S3pO1S3qO1S3r!s7%sg0222S3tQ1Eg023DS3uQ3eQ3gO1!uS$7g024\!uS-L!uX,O3S3vp!wi'AO4Q!uN+H!#CvA2T!#Cl+!w3%wQ1aQ!u36oO1S3xO1S3yO1S3z!u-%{Q!u%'5iS3|!u%$v!u%-7A!u%-M!u-,O3S3}p!y7'B!u%/I!#EyB4Q!wR%!u-1~Q1xQ!wM$Q3oO1S40O1S4!sg/4!up1HO1S42!so1S43!uG+8OS44!uG$}!uG-9h!uG-N!uL,!{~%!z'$C!yt$;4S45Q3!t4$6!uT,K!}~-!#MZ%3mQ3n!~6-!tP+;MS47Q3e!t<&O!tA,O3S48!td'!~d'2<g!tj$48p!y1'D!vw/K!#4D,!tI3J!tI2>2S49g02?KS4:Q!t:,g02@_!ux-P!tg,O3S4;p!xP'E!tH/L!#4},!tH22Qg02AkS4<Q4;O1!tQ-C?S4=Q4:!s>&!tL&DY!tL-Q!tQ,O3S4>p!wU'F!wI$E!#KA$+01M!sn$>!#R?$2F!#52-R!so,!x2%!w$$G!sg$H9S4?!sj'NO2g02IF!sb-S!sg,O3S4@p!v''H!se$JSS4A!uy&O!{<$h!zM,!z9'S4BO2!zw'!s%$4!s<$CO1S4DO1S4EO1S4Fg02KUS4GQ4<Q4@!sb$5g02Ll!t^-T!tc,O3S4!~m$!v=$IO4Q!tY+P!tY&2xO2Q!t#$N:S4I!t#$H!t#+OR!t#-U!t+,!vC%!vO$J!u\$P`S4!{^$Q!#@U$!w%$Q!#7--!si-!sd%!vQ$KO4Q!s_%R!#C6/3g02S2!se-W!sj,!se%!uX$L!se+S!#A=/3g02T@!se-X!sj,!se%!u>$M!se+T!#=l53g02UN!sk-Y!sp,!sk%!uE$NO4Q46!sn&V!#=853!}R%!sR$Q1!#7e-Z!s|,!sw%!tk&NQ!$60'p+01[!sR,!#Nt'N!s%'!#Wk$2V\S4!~L$\!|n&7O1S4L!#[>%EQ!sC16!#^H0!sE0MO3S4MQ2dQ1jg02X4S4N!sC&O2S4O!#L/$N!s_5aO3!s>8t!s>93N!tk92hO1S4P!#PD&S4Q!#Mv'!#R@-!tc+!u$$!t/,!#=s$\O1g02YMS4R!t4+!s@/ZbS4SO3O2S4T!t,%4OQ2d!s|-2J!tN%Q1NQ3H!#Np&!#4g%!v0-!#Sw2!#BK$!sG-!#ko,g02\6S4U!tY,O1!uN'!x6&]ES4V!uP4!uk+!sA,!$>d&S4W!u5$T!sI'!t%$ZO1Q4I!s0&!#h,&!so$4WQ4M!ui&Q!uM%g02^^S4XQ3;O1S4Y!t5,!#O6$!tD,3;!#QI&O!#i#,Eg02_;S4Z!tH'!#I:'!#f9$!vY$4YQ!#8c$Z!s}'!s5+!s}&!sR,!uS&g02`QS4!{e$[!s\%dQ!s5+!#FO&\O1S4!s'$]!sl+!vn,ahS4^!vn1!vE%!s;,!{v0g02cDS4_!yD0dOS4`p!x`3!sG-egS4!{e6]!{}:]!{}:]!{}7]O1Q!{u,!#3R$!wL/O!#prQ!sz$Q29!u4$!#hZ6p+01!ud$_p+01^!#4A$\!#hf-!sH2p!wW$!#hrI!#4g/!uY&^O1Q!#4Z3^!#4Z@^!x>'2dQ1j!}#&^!}#$!#4O5^!wP:^!wP:^!wP7^!wP0!#4D=_!#4D9_O1Q!#4?3!s;$!#4:%bO!#[b'j!sr,!{_&!t%+!#4IE_!#4IB_!#4I1Q!#4D'_!#4D2!~^&_!#4?<_!#4?0c!sv$b!sI'!s|$]!#4?']!#4?2c!w'0!t5'!~$1!sC/!x56_!x5:_!x57_!x50Q!#4M'!uB+!#5L-_!#5L<Q!#5G$!~'$!#5G>]!#5G0]!#5G<!#53%^!#5B0!z5$!#523!#4p%_!#5,6_!|I5!#5$'!ut$`p!y:3!sB,!v}6`!w=:`!w=:`!w=7`!w=0S4d!#4y9!|c;`!|c:`!|c7`!|c-e!|c5`!|c1`!|cI`!|cC`!|c<`!|c:`!|c=`!|c1f!sv$e!sI'!s|$^!|c+^!|c3f!wo5!|c+4dQ!{[2`!{[1`!{[D^!{[C^!{[1^!{[D_!{[1_!{[?`!{[7`!{[>`!{[+`!{[4`!{[:a!{[:a!{[:a!{[7aO!#=SB!#=QRa!#=Q%`!#=Q:dp+01cp+01b!#=Q$`!#=Q2!sH-p!w1$!#=QI!}L7b!}L:b!}L7b!}L+!}I5b!}I1b!}IIb!}ICb!}I<c!}I:c!}I=c!}I1g!sd0!s|+!un5c!un+!su'!s=$a!}u+a!}u3g!y\0cO!#;Z=c!zf:c!zf:c!zf7cO!#;Z>c!~}1c!~}Da!~}Ca!~}1a!~}Db!~}1b!~}?c!~}7c!~}>c!~}+c!~}4c!~}:d!w=:d!w=:d!w=7d!w=0S4h!#3$7!zt/d!zt:d!zt=d!zt1i!zt6d!zt7d!zt9b!zt+b!zt3i!v$5!#9k+h!yl3d!yl1d!ylDb!ylCb!yl1b!ylDc!yl1c!yl?d!yl7d!yl>d!yl+d!yl4d!yl:e!yl:e!yl:e!yl7eO!#9k@!#9iRe!#9i%d!#9i:hp+01gp+01f!#9i$d!#9i2!sH-p!w/$!#9iH!{]+f!{]:g!{]=g!{]1j!{]6g!{]7g!{]9e!{]+e!{]3j!wD0gO!#7S=g!xN:g!xN:g!xN7gO!#7S>g!|e1g!|eDe!|eCe!|e1e!|eDf!|e1f!|e?g!|e7g!|e>g!|e+g!|e4g!|e:h!w=:h!w=:h!w=7h!w=0S4k!|h6!z`5h!z`=h!z`1l!z`6h!z`7h!z`9f!z`+f!z`3l!ul5!#7?+k!yX3h!yX1h!yXDf!yXCf!yX1f!yXDg!yX1g!yX?h!yX7h!yX>h!yX+h!yX4h!yX:i!yX:i!yX:i!yX7iO!#7?>!#7=Ri!#7=%h!#7=:lp+01kp+01j!#7=$h!#7=2!sH-p!w,$!#`SL!{--j!{I=j!{I1m!{I6j!{I7j!{I9h!{I+h!{I3m!w00jO!#7'=j!x::j!x::j!x:7jO!#7'>j!|Q1j!|QDi!|QCi!|Q1i!|QDj!|Q1j!|Q?k!|Q7k!|Q>k!|Q+k!|Q4k!|Q:l!w=:l!w=:l!w=7l!|QA!vt2j!vtCj!vt1j!vtDk!vt1k!vt?l!vt7l!vt>l!vt+l!vt4l!vt:m!vt:m!vt:m!vt7m!vt>!#4ERm!#4E%l!#4E920p+01op+01n!#4E$l!#4E1!sH/p!w'$!$WfL!xh'l!xhCm!xh1m!xhDn!xh1n!xh?o!xh7o!xh>o!xh+o!xh4o!xh920!xh9!s>%t!s>9!xh3!s;$!xh<!vT5n!vT1n!vTDo!vT1o!vT>!u/%!vT2!s;%!vT9!u3%`!s0&!vT1!sB%!v<61!vT:1!vT:1!vT71!vT<!|<R21!|<%20!|<;4p+023p+022!|<$20!|<3!sH-!w%%!#`]K!xH-!v`&!xH'!yC%!xH?22!xH022!xH?3!xH73!xH>3!xH+3!xH43!xH:4!xH:4!xH:4!xH74!xH=!u~:3!u~13!u~?4!u~74!u~>4!u~+4!u~44!u~:5!u~:5!u~:5!u~75!u~:!{FS5!{F&4!{F;8p+027p+026!{F%4!{F3!sH-p!w#$!{FO!wr15!wr15!wr?7!wr77!wr>7!wr+7!wr47!wr:8!wr:8!wr:8!wr78!wr;!uK58!uK78!uK>8!uK+8!uK48!uK:9!uK:9!uK:9!uK79!uK8!z=S9!z=&8!z=;<p+02;p+02:!z=%8!z=3!sH-p!x8$!#M:R!w&$:!w?7:!w?>;!w?+;!w?4;!w?:<!w?:<!w?:<!w?7<!w?9!tj/<!tj+<!tj4<!tj:=!tj:=!tj:=!tj7=!tj6!y%S=!y%&<!y%;@p+02?p+02>!y%%<!y%3!sH-p!wU$!#cTI!v^'>!v^+>!v^4?!v^:@!v^:@!v^:@!v^7@!v^0S4n!va&1!$6T5!sS%L!sh6!zq2!sE4M!$6T02@O!$6T&4n!#7=&M!sW&A!#78'!s5'Q4PO2O2fQ!ta6A!ta7A!taAA!ta7!tE$S4o!#5}$!t64B!t67B!t6AB!t67B!uq%!ul3C!ul1C!ul+S4p!#3B/!sE,!t\3C!t\3!sZ1D!sZ7D!sZ/!tb3E!tb1E!tb-q!#Ms+!sB,LO3g02g=S4r!s@$LQ!}#&dQ1Mf0O2S4sQ2df0!sm&i231z!{t$3S4tg02g[S4ug02h;S4vO1g02hgS4wQ!s3&iGS4xQ!$aN$2ieS4y!s3'jCS4zg02jgS4{!s;'kRS4|g02l1S4}Q4}g02lQS4~g02m1S50Q!sQ&Q4|Q!sG$Q!sB%US51!$Cq$n@S52!u;$MO2S53g02ncS54Q!s<%4LO2S55O4g02oJS56O7Q!s}9Q!sx$Q55Q!sc,PO2S57O4Q56O7O7g02oj!sb,~O2S58g030Lf0f2g031>S59g031XS5:g0328S5;O2S5<Q1FQ!s9%Xf0f2O2Q5;O3dg033D!u4%f1O3O4S5=i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!y$-L!xy&L!}D'0i277__arith!sT$7!xz&FO1f0O6i283Xw1!xN$8f0O1!yG4!z7,!yG%!s6&Q4tQ4u!xc$Q!xk&Q!xf&Q!xa&Q4z!w,9!wD@3!wD,!tI'2S5>!wI&!scB>!sc$!wv,Q58Q5=!vf%!vZ%!vQ3!t2+!s6$!uR'!v[&!vP7!vI,n20010!s#$211000!s'$i291H!sK$9!vn%^!~^5!#3u2C!u[%?!#4L4D!sU7D!sU%@Q!~@4F!sU7G!uU$!x+&M!x#~54Q53!woI3!wo0S5A!wrH!~?$B!{S'!}R$C!wn4HO1f1O6i2:2_!wO%:!wz&1f0O2!w|-12!s/&!wu,!xB9!x=/!#:x4!#=u6!s>$t!s>9!#=u3!#<+%!#hb'!#:s4!t17B!t1:B!t17B!t1-Q!#:K$!zS3a!~A,a!~<~!~<,aO2S5D!yFID!~7U!t,$E!s4$a!~09D!~03!#=X6!w%7C!w%7C!w%/!#=m5!so7D!so7D!so+Q!#=Y7!so$!wp&t!wp~!wp,tO2S5F!wpIF!wpUt!#6|%t!#6wI!vd3E!vd7E!vd,!sU2F!sU7F!sU&!#B=2G!#B=0GO!#8l+!sf0G!s{'!w_%3N!w_~!w_+3NO2S5G!w_IG!w_T3N!uq%3N!w_9H!w_5!v02!vp$!#E?%P!v0_A!uSB7!uSN5C!x>$P!uKJ!#8aB!sFy!zF3@!zF1@!zF+Q!#[t%!#>v'!#M?&!#W^%!{b'!#Q]$AO!#}L4!s;%!$Hn,4o!t7$!so+2JO2S5H!#5/&!$Hb8!#Oy%!s~&!$Hb5!sG%!t4,!uT&!#N-+!tC,B!$I|'fN!uS6C!uS:C!uS7C!uS25?!t6,C!$K41!t62D!t6:D!t67D!t63@!t6,D!t6+!v^>E!v^CE!v^=F!v^1F!t>+!#V#$!$O+%!uQ-E!uQ:E!uQ7E!uQ2!so/F!so:F!so7F!so+!u~>G!u~CG!u~=H!u~1H!u~6!u2-H!u2:I!u27I!u2GJ!u2CJ!u2/Eg033cS5IQ4vg034CS5Jg034oS5K!sD%5X!s-%6A!sx$!$0`%2g036bS5LQ1E!%&'&O2O3Q!s8&nO2S5MO3g037KS5NO2S5O!#6y&O3S5P!#6~&g0387S5QQ1Ef1O2S5R!#70&g038US5S!#:?Sg0399S5T!u#$6O2S5Ug039\S5V!#J<+S5Wg03:CS5XQ4}O!#;P_U!sz+Y!sVBU!#<$+!y+$!s^'ZO7S5[O8!#9':i2;4__x!#S+$;!uO$FQ1Ef0!yT$S5\!zE+!vc%]Q2df!z8'S5^!z;%pB112;f0!xx&LO1f3O2!#9r$i2<3_H!#8c$<!#Kz$i2=1E!s1$=!#L#F!tQ'j!#3T/!{p+E!#40FF!z|CF!z|0!#=c3!yT,Q!yO:!xUX!#EZ$jO2S5_!x`0Q5ZO7Q!yY'!x0?!x$-!vE&f0!v=$f0!v5'!wm:HO1f2!wm'!w`%!w[&!#=qB!w{<!#4c2!#<#$5HO2p+02;Q1I!%6R+!%,l&p+02@!#iM&!sG;A!#F=-2ap!#<G'!s;,L!s;0!xY%2O!sS,!sH1!$0W/!sh&Q!s}64I!s}:!sS'!sH1K!s}/!#77%Z!sP'!$1t7!sd'!$>N$!#>m,!s5'!%P-,!tg,e!sF-!tO/!u:2!uR,[!sJ-f!s5,Q3Q!#9c02W!sO1!s5'!%XD&!sn,!s$9!#obRE!#ob%D!#ob:Hp+02!#<Q%3!sP&!#ob0!sH-p+02C!#obI!yb/D!yb7E!yb:E!yb+E!ybBE!yb7E!yb:E!x9+E!ybBE!yb@E!yb+E!yb1E!ybB!tO3!u:2!yb2E!yb1E!yb<E!yb1E!yb2E!yb>!wW2F!wW:F!wW+F!wWBF!wW7F!wW:F!v-+F!wWBF!wW@F!wW+F!wW1F!wWB!tO3!u:2!wW2F!wW1F!wW<F!wW1F!wW2F!wW;!~9SI!~9&H!~9;!wy$Kp+02J!~9%H!~93!sH-p+02G!~9Q!sd$H!yK:I!yK+I!yKBI!yK7I!yK:I!wz+I!yKBI!yK@I!yK+I!yK1I!yKB!tO3!u:2!yK2I!yK1I!yK<I!yK1I!yK2I!yK<!w@5J!w@+J!w@BJ!w@7J!w@:J!uo+J!w@BJ!w@@J!w@+J!w@1J!w@B!tO3!u:2!w@2J!w@1J!w@<J!w@1J!w@2J!w@9!}cSM!}c&L!}c;Pp+02Op+02N!}c%L!}c3!sH-p+02K!$LRO!y4+L!y4+L!y4BM!y47M!y4:M!wc+M!y4BM!y4@M!y4+M!y41M!y4B!tO3!u:2!y42M!y41M!y4<M!y41M!y42M!y4:!vi2N!vi7N!vi:N!u@+N!viBN!vi@N!vi+N!vi1N!viB!tO3!u:2!vi2N!vi1N!vi<N!vi1N!vi2N!vi7!|uSQ!|u&P!|u;Tp+02Sp+02R!|u%P!|u3!sH-p+02O!#;ZP!vI$P!x]7Q!x]:Q!w4+Q!x]BQ!x]@Q!x]+Q!x]1Q!x]B!tO3!te+!x]8Q!x]1Q!x]<Q!x]1Q!x]2Q!x]8!vR2R!vR:R!u%+R!vRBR!vR@R!vR+R!vR1R!vRB!tO3!te+!vR8R!vR1R!vR<R!vR1R!vR2R!vR5!|/SU!|/&T!|/;Xp+0!tL%!%[a$2T!|/3!sH-p+02S!|/P!vS%T!xF:U!vu+U!xFBU!xF@U!xF+U!xF1U!xFB!tO3!te+!xF8U!xF1U!xF<U!xF1U!xF2U!xF6!v;5V!tj+V!v;BV!v;@V!v;+V!v;1V!v;B!tO3!te+!v;8V!v;1V!v;<V!v;1V!v;2V!v;3!{YSY!{Y&X!{Y;\p+0!t:%Z!{Y%X!{Y3!sH-p+02W!#BYS!vH$X!v^+X!x/BY!x/@Y!x/+Y!x/1Y!x/BY!tO+Y!x/-Y!x/:Y!x/1Y!x/<Y!x/1Y!x/2Y!x/4!ud2Z!ud@Z!ud+Z!ud1Z!udB!%bp'!s_'Q!s2,!ud5Z!ud1Z!ud<Z!ud1Z!ud2Z!ud1!zkS!%^f%2!%^f:2`p+02_p+02!%^f$2!%^f2!sH/p+02[!$orT2\!wX@]!wX+]!wX1]!wXB!%Z1'!s_'Q!s2,!wX5]!wX1]!wX<]!wX1]!wX2]!wX2!uD2^!uD+^!uD1^!uDB!%Rj'!s_'Q!s2,!uD5^!uD1^!uD<^!uD1^!uD2^!uD/!ytS!%O1%2!%O1:2dp+02cp+02!%O1$2!%O12!sH/p+02_!$mRP!vM$`!w8+`!w81`!w8B!%L,'2a!w8-a!w8:a!w81a!w8<a!w81a!w82a!w80!ta2!%Er'2b!ta-b!ta:b!ta1b!ta<b!ta1b!ta2b!ta,!xqS!%B9%2!%B9:2hp+02gp+02!%B9$2!%B92!sH/p+02c!#D/M!vU'd!vU+d!vU-d!vU:e!vU1e!vU<e!vU1e!vU2e!vU-!t45f!t41f!t4<f!t41f!t42f!t4'!waS!%6]%2!%6]:2lp+02kp+02!%6]$2!%6]2!sH/p+02g!$o`P!v$'h!v$1h!v$<i!v$1i!v$2i!v$'g03:e!s>,j!sw$!$=$C!$SwAg03;LS5`Q!$I@,!$<i92f!$$>'1a!$<f-!tP`!$AE-QO2S5a!tVD!vZ$!sS%b!tT'O5!w1,!v8%!vr&!vh-!%2c$3RO!$3U%g03<3S5c!sH3!&L:%aO2S5d!xB0l!sF-!t$/m!wj%!$$P'000Q5EQ3Wg03<[S5!w}-nO1f1O3pB0000i2>2Ha!yZ$>!sW%!t='g!sX0!t'0!sR$!u'$!uz%fQ5dQ5b!te&3RO2S5g!tY/S5h!t'&!tW%3Q!tP,!tJ%S5i!tM0!sk%j!tA/S5k!}+'EQ5IQ4vQ5JQ5K!s5$LQ1EQ4CO2S5l!s:10O2S5mQ5MO3O3Q5NO2!$4w+!$4t,=?S5n!s]$QQ1Ef2O2S5of1!s5&3O2S5pO4S5q!$-`B!$5HUQ!$5C%5!$]D'rQ5`Q!zG+S5s!$-c+!snF4!sn+tQ5`g03=]S5u!sG$DQ1?O3S5v!$Fg&8!t$,!$1$P!$6&E`Q5t!$Gw,!t6Y!}rFr!}g+s!t6-!u/a!v?'S5wO7S5xO8O8!$2}Bi2?4__x!#79$?i2@4__x3!s4$@!zy,2ff!~|%S5yQ2ff3!{S&z!$qJ&^Q5]!sL$f!$@10!zD%{!sZ&!#7p'5{Q5z!~Y1!$47-!s+$?!s+$@f0!~6/3!%1q%!s2'!#8M$30O1f5f6f7O6!$9R&A6__sat!#5@$Ai2B!s6%1!s6$Bi2C!s6%!$5;$Ci2D!s6%3!s6$D!s+$9!#9k2j!#9k0jO!&\g&p+01KQ!&A1'2i!#=}%E!$>Z$>@g03>WS5|!s9%O2g03?7S5}!s6%f1f0O4g03?WO3S5~!&?a'2mQ2OQ1e!&k80!&Hc$>O1S60O1S61O1S62O2S63f1O2S64Q4Fg03@hS65Q1?!&nM/24Q18f!#?r%S66!'Kz&i2E1o!w9$Ei2F1r!s1$FQ1^!t[,jQ2OQ63!tR-5Q!'DL$S67O1S68O1S69O2S6:Q4F!#>]'O5!sm;!u6%;O2S6<Q4FQ3l!sR=!tA,iO1S6=O!&L8&6>Q4FQ4XQ!&Lu24Q!&Q3$O2O1S6?!t%C2]!uA%@!s|%AQ4FQ1QQ!&Ma1!&le+kO1S6BO!&L~06CO1S6D!u=GSO1S6EO1S6F!u@'G!tB$!&N?-!'Ht4!s;$3x!tF1!tP/H!tK=3qO1S6IO2S6J!t9'4!t&1!s+$!uM%S6K!sz'L!s/'M!t'>yO1S6NO2S6O!t'$e!#Tx'Q1xO2S6P!sc=2vO1S6QO2S6R!yR$!&R1=!s%-4\!ux7SO2S6T!z5>FO1S6UO2S6V!tx&!zj'!$v9$6W!u]>p!wr%X!tu63rO1S6YO2S6Z!xq>=!sh%[!{Y$w!tv>E!sO%\!sO$~!sO:2oO2S6]!t]3!}?%^O5!t%6jO2S6_!u762!#<s$6`O5!#Kv&!s$5!#J|Ro!#J|%n!#J|932p+031!#7o$3!sP&!#J|/!sH/p+02m!#J|J!#BW$!#6O,oQ64Q4FQ!#5O+!#5J$!#5E5mQ!#4u?mQ!#4b9mQ!#4@$!#3x3mQ!#3[$!~}4mQ!~X%!}q4mQ!}^%!},4mQ!|r%!|a4mQ!|N%!{e4mQ!{R%!{A4mQ!{1%!zp4mQ!z`:mQ!zP:mQ!zE%!z41mQ!z%%!ykB!so/n!wAAn!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA8n!wAF!~+R33!~+%32!~+;6p+035p+034!~+$32!~+3!sH-!~6$!%9JJ!uM&30!y5@31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5731!y5G!sm/2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx82!vxD!},S7!},&6!},;:p+03!sI$8!},%6!},3!sH-p+035!},S4!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl85!xlE!sk/6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v]86!v]B!|IS;!|I&:!|I;>p+03=p+03<!|I%:!|I3!sH-p+039!|IS8!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ89!xQC!si/:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB8:!vB@!{kS?!{k&>!{k;Bp+03Ap+03!$k:$3>!{k3!sH-p+03=!{kS<!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x68=!x6A!sg/>!v#;>!v#;>!v#;>!v#;>!v#;>!v#;>!v#;>!v#;>!v#8>!v#>!{5SC!{5&B!{5;Fp+03Ep+03D!{5%B!{53!sH-p+03A!{5S@!ws;A!ws;A!ws;A!ws;A!ws;A!ws;A!ws;A!ws;A!ws8A!ws?!se/B!ud;B!ud;B!ud;B!ud;B!ud;B!ud;B!ud;B!ud8B!ud<!zWSG!zW&F!zW;Jp+03Ip+03H!zW%F!zW3!sH-p+03E!zWSD!wX;E!wX;E!wX;E!wX;E!wX;E!wX;E!wX;E!wX8E!wX=!sc/F!uI;F!uI;F!uI;F!uI;F!uI;F!uI;F!uI8F!uI:!yySK!yy&J!yy;Np+03Mp+03!';m$3J!yy3!sH-p+03I!yySH!w=;I!w=;I!w=;I!w=;I!w=;I!w=;I!w=8I!w=;!sa/J!u-;J!u-;J!u-;J!u-;J!u-;J!u-8J!u-8!yCSO!yC&N!yC;Rp+03Qp+03!'<~$3N!yC3!sH-p+03M!yCSL!vz;M!vz;M!vz;M!vz;M!vz;M!vz8M!vz9!s_/N!tk;N!tk;N!tk;N!tk;N!tk8N!tk6!xeSS!xe&R!xe;!s'$Up+03!'>b$3R!xe3!sH-p+03Q!xeSP!v_;Q!v_;Q!v_;Q!v_;Q!v_8Q!v_7!s]/R!tP;R!tP;R!tP;R!tP8R!tP4!x/SW!x/&V!x/;Zp+03Yp+03!'@_$3V!x/3!sH-p+03U!x/ST!vD;U!vD;U!vD;U!vD8U!vD5!s[/V!t5;V!t5;V!t58V!t52!wQS[!wQ&Z!wQ;^p+03]p+03\!wQ%Z!wQ3!sH-p+03Y!wQSX!v%;Y!v%;Y!v%8Y!v%3!sY/Z!sr;Z!sr8Z!sr0!vsS_!vs&^!vs;bp+03ap+03`!vs%^!vs3!sH-p+03]!vsS\!uf;]!uf8]!uf1!sW/^!sW8^!sW-!v=Sc!v=&b!v=;fp+03ep+03d!v=%b!v=3!sH-p+03a!v=S`!uK8a!uK/!%jo%HQ1EQ45!$_o$f0Q4RO3O!%O`$!%Uf'P!$5Y,5Q15Q6KO1S6a!$1$$b!$11&cQ1PQ!$5[$dO3g03ARS6eQ1EQ6c!vM%p-0f0g03AnS6fg03BKS6g!s;$Q3WQ6fQ6fi2G1pn0112G0003100!%Jo'S6hQ6f!sB$30003001012G!s'$i2H1e!u+$HQ1bQ6df0O6Q!t3$C0S6iQ6ff0O2S6ji2I2H!$>Y$I!sW$9!uu+Q1H!uv&e!%XS$3f!wU%`O6!sK-!s@'!sR&!vh<S!vh46cQ6MO3Q!v46!ut$!v&&!s-+fQ!ui,!v,&!ug'0!sE%!sB=!vF9!vA-M!vA&Q6j!v+=S!v+/g!v+%a!v+5!&sS'1!{~'!$Lb4m!$LW/3oO2!$LT@Q!$L'E!%Z6@COS6kQ!$GK%tO3Q5V!$HL-!$IW@!$I@Ft!srKY!$I]f!$JY,S6lO7!$IZF!s+$?!s+$!$IJ,!$s%&!&0g$f1O3Q5{!$I+%2!$Hu'2df3f4O!$TV1!$H{=4I!xz'!$d~&!$_I$3gO1f~p+01Cp+01G!$Hx&Q!$H2+Q!|b&O2Q2d!s5,!$eo/g03D2p+03dQ3RQ5fQ5hQ5iQ5k!$YHd!$MX,!$Y=;5g!$Y2&!$Jv$!$Jl$!$ng$!u<&n!tl'O2S6m!$JN$6m!+$\&4rQ1@Q1dp+03eO1!s3$!+8{%p+03hQ1~O2f0O3i2J1b!wz$Jp+03DQ1d!t&&e!sr%1S6ng03DY!sq&O6!sp0g!+Nt$6nO3g03Ea!vk$Q!+o%$3FAS6o!xp%!s>+3S6pQ45Q6p!wH$!sF/g!sF&q!sF$qO1!#;TR!&dV%3!&dV:40p+03op+03!&dV$3l!&8F$FaS6r!|C$g03H8S6sg03HVS6tp+03k!uF$!sB$I3S6uQ4}Q56Q1VQ1W!s|$Q4S!uf$JJS6v!t1$g03KdS6wO2Q1Z!t>$!so$O2S6xO3!vJ$MKS6yg03NgS6z!#=$'!s|%Q1X!t#%1MO2Q1YO2S6{!t#$Q!sf%n!%^Z'0000!$@3H!w,'h!w,&|!&3~+1EQ1NQ5\!%kt'f0Q1!&@d+!s8'!&s|&O2O2S6}!s?&!%lW&!+uX5!%cq+!+1h'!uV/1!uV,!ue&!vJ$oQ!+u>0!z/0n!+U}&Q2nf!$ah$S6~!$wl&!|''!$V9&70!|$%70!|$'!yiQ4!$9}%4!$9}:46p+045p+04!$9}$42Q5:Q!yd&Q6sQ6tf7!yW&Q!yR56!yR$Q!yM$45Q!yH,44f7O2S71O3O3Q6yQ!y;;6!y;-7!vf$5Q!s\%!y;Si2K3HrmpB112Ki2L3G1!#6{$Li2M3HPI!s3$Mi2N4Hret!s4$Ni2O3!s3$012!+|?+!yk$MO3S73!s:1!yk1!s9$!yl/Q7!y_O!{z'!|q&!yM?m!yM-!$dt'74O1S75!yQ/74O2S76!yJ$4!yJ&S77f2Q59!u#%O2S78O1!{VW2!{V11!xX&0!u/+g03P?S79g03P`S7:g03QhS7;!#G{%og03RnS7<!s\$g03T2S7=Q!#A7$1EQ63!s/&!$N&'!s5&r!s50!y]+!s5&L!t[$!s6,P!sE1Q!sE14I!sU2W!s62[!sV2G!sF2`!t,1a!sE11MQ4uQ1EO1O3S7>O3!s$;g03TOS7?!s0$UVS7@g03VYS7AO4S7BO3S7Cg03W]S7DQ5;g03XeS7Eg03YWS7F!'x%/!s%~!s%'4FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lg03Z_S7mQ1MO1O4S7nQ5IQ!za$[gS7oQ7FQ!t:%pQ6IQ4FQ7mQ6!uH$qO4S7rQ4uQ7:!xE%sQ78!~`%g03\oS7tQ7BQ7lO2Q!s1&!t6&2O3eQ!{f,!sA$nO4eQ79Q7:Q7CQ!t#,g03^3S7u!sS+!#u5&Q6MfZ!#;3%6!#;3$!#M9$Mf0O!$hS$3!#C^a2!sv%O2S7vQ5VQ7!#CiC!tQ'Q6MO3!$wV'2nQ6!$sh%g03_=S7wQ1jg03_ZS7x!y[&yO2S7zO2S7{O2g03`:S7|Q6MQ7{g03`]S7}!#5#+!tc%~Q2f!sH%O2S8!&b[%!s<+!$ip$!t9$!$ZS$81O2S82O2S83!t1$aHS84Q7~Q80!s+$3g03b1S85Q7~Q7~Q59p-0Q7~O2!}E$bWS86!w/$EQ2fQ1Ef0i2P1x!w2$P!s9%!xk%c<S87!$lA$0O2O1i2Q1y!sM$Q!sS%S88!vD%!#7#%6MO2Q7{Q82g03cZS8!#7=$!s%12g!tB$!t=&!s19!sJ$!x'$9!tY%d@S8:!tg+dcS8;Q2g!tg&4O2i2R1m!sc$Ri2S1n!s1$SQ1aQ1a!#8l&aO2Q7zQ81Q!tf87w!tfE!sJ$!tf+Q!ta'Q8;Q7w!t\,!tW%!tR'jQ1j!tR'!x/$<Q7y!yP%eGS8=g03elS8>!tY-xQ7x!tQ:8>!sr&7xf0O!#>`&PS8?Q4FQ1jQ8<O<S8@OBOBS8AO<O6!${<%!yO%BQ!$}2'8!$}'+8!#OD1S8C!${A/81!${A38D!${A/8!$|Y1S8E!&CN}!}z-!sS?7v!#O:/!&@n@!}%+!#?@$!#OL74O3O6S8FO8Q20Q4wQ1CO1S8GQ8GQ!%DG%BQ8GO1S8Hg03fKS8I!#5J$40!+a9%7tQ!#>c$1Q!#>^j2!#>^@2!#>^12!#>^12!#>^12!#>^12!#>^@2O1Q!#>K>Q7?O3Q7@Q7AO4S8JQ7pO2Q6IO2O1Q4FO4g03gKQ8Gf0O2S8!+~}&Eg03gmS8Lf0O1Q7tQ8JQ7q!&0V$i2T2bs!zG$TO2!#9|3rO4eg03hjS8M!#:%$O2O6O6g03iKS8N!sS/5I!sH$nQ7sO3O4S8OeQ8Og03jRS8P!sB$;!x0+8JO3!sX'r!sa,!#<+'O3S8Qf0O4Q!t3'!s[$Q8QO4S8ReQ8Rg03k`S8S!#G$-42Q1cO2S8TQ1dQ63O1S8U!%Mo+!sL-kO2S8VQ1mO3S8W!sG6qO2S8XQ1sO3S8Y!sG52KO2S8Z!zJ$!yR$3O1O1O3S8[!sS6NO2S8\!+i2&!+qn+!s_'2!sa%]!sa6VO2S8^!+mp$!t60_!sS6ZO2S8`!+j`$!sS0a!sS6_O2S8b!+jo4!tc2c!v<6~O2S8dQ1d!#@P$3S8eQ3WO2S8fO2S8gO2S8hO2S8iO2S8jO2S8!w8$lO!#\_%8SQ8WQ8lp+03`!s4$YQ8kp+03\!s4$[Q8jp+03K!s4$]Q8ip+03G!s4$_Q8hp+03C!s4$aQ8gp+03?!s4$cQ8fp+03>!s4$eQ3Wf4Q1bO4!s$3!uK,!yC%!#3T'2!#3Tk3!#3T@3!#3T13!#3T13!#3T13!#3T13!#3T@3!#3TPmQ7p!+y828V!v8&8mQ7FQ7_O1S8n!sL4X!sL1`O1S8o!sL4Z!sL1bO1S8!t@5\!sL+g03l;S8q!sT$cO1!s-$dO1O2S8r!s^4^!t+1fO1S8s!sL4`!sL1gO1S8t!sL4b!sL,!tM&i!tM&j!tM%u!sY4d!t#-l!sD&3WO2!s$3S8veQ8veg03mCS8wQ8m!z2%5IQ5|!#7R$nKS8xO2S8yQ!%-S$8xQ1aQ7pO4Q5IQ!s=0jQ8n!s=6pQ8o!s=52JQ8!sk62MQ8r!s=6UQ8s!s=6YQ8t!s=6^Q8u!tX6}Q7lO4Q4uQ8y!#8#$!s$1S8zO3S8{eQ8{Q8SQ!#II+3O2S8|Q2f!%'s2!s%~!s%d6!%%x3!s$AS8}!sKE!s$AS8~O1S90O2S91O2S9!%5E$!vf'!#4f&O2S93Q2f!#4w+!sY%4O2S95!sY1!+xa+9!%G\$r!sY07O2S98!sY&3MQ2f!#5V+4PO2S99O2S9:!s{0!#5i$4!s|%;!sZ$!s8'Q1PQ8}O1S9<O2S9=O2S9>!sc1!+u3+9?!sb$P!t`0@O2S9A!sY1Q!t>-B!sZ$!s8'Q!t6%CO2S9D!s[0!#7/$!s[&EQ2f!s8,!s[&FO2S9G!t81W!s[-HQ!%:1&!uP'15Q8~!wo$9IO2S9JO2S9K!sh1[!sh-LQ!%I~&!sh$3QO2S9MO2S9N!tz1G!s[-O!tz$G!tz1!wQ$Q!t81!+zY+9R!t7$`!vg0SO2S9T!sY1a!t6-U!sZ$a!t61VO2S9!#Az$^Q5B!#Lx%!#d4&2S9XO2S9Y!#>_$9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2Q8SQ8|Q91g03oSS9f!+w\19gQ3G!u+'!s7$h!s4&3J!#NT19i!#O2%4Np+047!tv%j!#O9+!s>%!'?b$!%ME-!s>%9!sV%k!s|3l!#OR/!sR%:O!#OY49m!%MC5!sU+O!#Oh29nQ9!,+q+!uR&o!}d'!,,F+!uf+2p!th3p!uf&2lO2S9q!u_,2l!uX,m!s\3r!uF02l!u?5s!u?1m!u03t!%OP&!xQ$u!tF,3^!tF+3_!tF3v!%OU0^!tF5w!%OU0_!tF3xQ!%Ru,4<!wv%yQ!%Rm04=O!%Rm74>!sV%!%G=1S9{!v-1!sR$?!xN7|!%Rk:4?!xN7}!t|'!~{$~!tu-J!vD,I!t\2:0!t\1J!tU4:1!vD1I!tF2:2!#~4/!wp&:O2S:3!wp-:!tR,;O2S:4!tU15!ws1:!tU56!tU1;!tU37!{E$l!{E/:8Q93!{7,33!us39!sZ$!#oJ%::Q5BQ5jQ76!sL1;!sL$!,3K/:<Q9!%Yz&!s7%=!w3'!x^3:>p-0Q1!&\W~!&\W-!$0&$!$00%!'3G'!#?V?!,4W-!#>S/:?O2!#f0&2O2S:@O3!s{06@!sN%AO2S:BO3S:C!&cT0:Dg040DS:E!u%7f3O6S:FO7S:G!%V[I3Q54g040hS:H!s7$UQ:@O3S:IO!%VK+!%R~@U4__p!$7i$US:J!wd&!#:I$2OQ2OQ:?!uf$Q!uN%Kf0O2S:Lf1O2S:M!xd'ef1!v4&N!zI0!$0N$US:Of0Q2r!#6Y'p+03QO!%QE$7i2V:!%Qu$62!tn&Vi2W!s:,!$0[$Wi2X!s:,!#^;$Xi2Y!s:,8!s:$Yi2Z!s:,9!s:$Zi2[!s:+3!#^}$[i2\!s:,!%SA$\i2]!s:,!%SE$]i2^!s:,!u&%^i2_!s:,!vx%_i2`!s:,!u>%`i2a!s:,!u>%ai2b!s:,!u>%bi2c!s:,!u>%ci2d!s:,!u>%di2e!s:+4!u>%ei2f!s:,!u>%fi2g!s:,!u>%gi2h!s:,!u>%hQ9gQ9iQ9jQ9lQ9mQ9nQ9oQ9pQ9qQ9rQ9sQ9tQ9uQ9vQ9wQ9xQ9yQ9{Q9|Q9}Q9~Q:0Q:1Q!#5M1:3Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:<Q!~_$!~bs:F!#f-X!%\G$!%_n'3Q2kO1O3S:P!}i+QQ!}d:4O6S:RO7O7S:S!}fI:I!t>$2Q1E!#DK$:T!}^J!}V%i2i4__p!#ju$iS:U!vi,1^f!&mF$ff0!,?4$:V!%XU$S:WQ2fQ:N!tA$!}Q5!s+$iS:Xf0Q2qQ2dQ:K!#A8,S:Y!}k2!tm%!zu%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'Fn$g!s+$hO4Q8SQ95Q9e!s/$3Q94!z}~!z}=!#:^~!#:^0!$=O%!#98+ZQ!#8p$[!z0,Y!ySIS:\!#8',f!'O@&:]!#7p$^Q5]!#7^6_f0Q35!#?1'p+03O!#7^&!s+$!xq~!xq5!#4\~!#4\~!#4\f!$I^+!%up$!w}$`O3S:aQ5`Q!#4b,bQ!#4G&c!#?/IU!sh$!#4<&S:d!yjI!#47&e!#476Q2Of0!tu&f!#4B%g!#4B&h!%k;$!#5\$i!#4D<jf0Q34Q2~!z@2!#43~!#43F8Q9d!s/$6Q97!zT~!zT:Q:\Q!}Q$2|!#HZ'p!$p2%B!}Q~!}Q~!}Q~!}Q~!}Q82xO2S:kO3S:l!}Q2m!}Q+n!}Q+!||So!||=!tH%p!||&q!||'rQ!|r?sf0Q2{Q2s!ya2!|r~!|rH:Q9cQ8SQ3MQ99!#>#~!#>#~!#>#,YQ:F!$Y?-!#=OKt!#=O+4sf1O2!#=B9uf0Q3O!$e</K!~o~!~o~!~o\!~ls!$]HF!'N'&S:v!xM/!#K@E7!#IuOS:w!~U/2df0!'OU$:xO2!#<>$4P!#T+8yf0Q3M!y0~!y0P!~>&>Q9b!s/$;Q9=p+01\!#9:~!#9:>!s%8Q1E!s%<!&4[8FO2S:z!s:1EO2S:{!s:11!$g>%S:|O3S:}O3S:~!$gI1S;0!{#,!&4u$!s+;QQ1Ef9O2S;1f9!$:#&O4!s2/S;2f9!sV&!s;&f5!s`&8O2S;3O4S;4!s[1f1!t664O2S;5f2!t&/6!t&+!t019!sZ&7O2S;7O4f3!s7&6O2S;8O4O4S;9O4S;:!#MSz4!&6@&=O2S;;!}`';<!#U,:;O6S;=O7S;>!$j]_!#>Q%!tK$2uO2S;?Q5U!$kg%!s<%SO2S;@!ta&!$kre;?!uU+A!&7B}!u3$4\!'GS+;B!vk;<O6S;CO7S;D!t_~!t_$2iO2S;E!tb+F!tb;=O6S;GO7S;H!tbZ!t#:>O6S;I!s[R?O6S;J!s[R@O6S;K!v:A;@!#]r3j!#3^$L!#9k&7!&=[~`!}/'n!y?-M!uH;AO6S;NO7S;O!t_~!t_$2h!t_-P!t_;BO6S;QO7S;R!t_w!#m0%!v@%7O2S;S!tb+T!tb;CO6S;UO7S;V!#?LO!#bN$<!um-W!$vV$S;X!s/%O8S;Y!$vhPi2j4__x4!s4$ji2k4__x5!s4$ki2l4__x!s\%li2m4__x!'M@$mi2n4__x8!s4$ni2o4__x9!s4$o!#LU-i2p4__p!$Xu$pi2q4__p!t<%qi2r4__p!t<%ri2s4__p!t<%si2t4__p!t<%ti2u4__p!t<%ui2v4__p!t<%v!#>9Y!$'L&!#;~$Z!#<g$[Q1!$yf&8f1O2f5O!'|_$M!sF%\Q1^Q;\f=!$XP$;\f!'}o$fAQ1^fBQ1^fCQ2ff9!+aR,!#`6+!si$]fEO2S;^!sf$]fGO2S;_!t\&:Kf9O2fIO2S;`!sn%9<!#vx0!s+AS;a!s;2!${A1!s+$j!s+$k!s+$l!s+$!$k{$n!s+$o!#Pd-!s+$p!s+$q!s+$!&Ah$s!s+$!$l1$u!s+$v!#rv$2|Q35Q39Q38Q37Q3KQ2!'WN%4JO!'h=%;b!$1>+H!$1>&;c!s8-!$/m$HO1!sa-!,Y<+!$jT'!&7x'!#zd'!$+6'L!sg&p!,^%&lp!+S^&9p!%P^&Np+03Op!%JP&QOK!|4$!#Gp~!#Gp@AQ9a!s/$?Q9@!#\|~!#\|A3D!$8U'p+03M!#\|~!#\|~!#\|\!#3RQ!#Jh97!~<$dQ:~!%2Y=!#J3E:O2S;ef:!#IJ,!s2-S;f!s51gf:!#I>7:Q;7O4S;h!sF+!s@'6Q;3!$N{$!#JK1;5f2!tS&5O2S;i!tI$!sc13!t551!$Or'!#J-X;<Q;C!#@cyTQ1EQ6=O2S;j!#EN,jO2S;k!#I<'!#Br?k!s^-\O2S;l!#Bj'!#Ivfj!#=w'm!#H=~!u5$]!#?5,nQ;G!&[U~!tA&tO2S;o!tD+pQ;I!tD\!#HB<!#O<FUQ;lO3!#fY/Q;K!x5G!#F^D!#EGD!#D,,:d!#CG&!s$,!#CJL!s+$j!s+$k!s+$l!s+$!$n'$!$m~$oi2w5__x1!$90$w!s+$!#C%%!s+$p!s+$q!s+$r!s+$!$cB$!%&x$u!#5lY!#AZ$:!#A;%df8f9O2Q2df9f!%O?$!#B0'>!#B0'@!#B0$B!#j-+5!s\%mO2fC!s\%^Q;_Q!#AY'0!#AYN!#AViw!s+$!#A\M!#AV/CQ3?Q3KQ;bQ!#A//!$K-$!s0$I!#A9>K!#A9E!#=W+!#A8$Xp+!,OO$!#A8,M!#A8~!#A8VDQ9`!s/$BQ9Cp+01T!#b&~!#b&o!#`w?;2!#`a1!#_H2;!#<l&;9!#;|D!#]jhUQ;j!#]_$!#74'!#4aC!#:/C!#[hD!#ZN[!#Z3<!#8T<!#YUCoQ5`Q!#YB'S;q!#YE1!#Sa&S;r!#7=v!s+$!#7-NB!#RQ]!#R=-1f8!#R=%!#PA~!#PA@S;s!#5l/AQ3@!#5o:!#5ecQ!#Ox2`!#5f~!#5fjGQ9_!s/$EQ9F!u1$!#5f~!#5fS!#M-ZIO2S;tQ:}!#M-H!#L@,!#K',!#Kv0;6!sJ+;h!#KZ36Q;1O4S;u!#K]`m!#K]^;<!#H-|UQ54Q!#L,O!#8B'!#Kza!#9C$;j!#o|'!#9CK!vE;BQ;IO7S;v!sg[FQ;JO7S;w!sg[K!s@<N!s@<QQ!#923!tDRMQ;U!sd]!#iy;DO6S;x!t#]!#i>;EO6S;y!#;r-W!#L44!#;ww!#L,TB012vi2x5__p!#Lr%x!#5-_!#ge'7O2S;z!#ZA${!s=,!s6$|f<!#Li'2f:!#Li$:f6!#g=$!#<y&:f3O2f7!${<$;|!#Lo%Q;|fB!#Ly$DQ1^fEQ1^fFQ2ff:!#h'7!t?$}fH!sc&}fJ!tI'Q:Kf:O2fL!$,4$:!#gzQ!#MM~!#MMD!s+$v!s+$x!#>kAd!#={+!%d{,!#Mt7!sO,!#?5Y!#?v'fQ!#Mw0`!#?7AN!{c$!#?7~!#?7@KQ9^!s/$HQ9J!#h1~!#h1:tQ:uf0Q!$wr'H!'Ej04H!$l4$!sD,p!-NF$!u<$!$:]~!$:]~!$:]~!$:]Gw!#8N-!#ybKI!#aS'!$:8I;~!$:8/ff!%c~+ff1!sw$!#3I3US<0!'wF+!xd'!xp3N!$:E~!$:EGNQ9]!s/$LQ9M!|H~!|HC!#M--p!-V^%B!$Ca~!$Ca~!$Ca~!$Caj!'H~-<1!|W-<1!{}J<2!{}5!'Cl$5y!{v73!{v,!#5j+!xd~!xdQ!{v&QQ9\!s/$OQ9!#QL~!#QLN!#C5;!#Q=1!$Bh2D!$Bh&<4!#wPZ;3f8!#`p,!s2:S<5!sA0!#Qt,8!su0!#Qo&8Q;8!$Ah$!s=05Q;7!#vbd!#IO9:O!{Q$6!#Q`v!#v:%!+ZF';=O!#v2g!#RY&S<!#cKD!#c%}M!#t{_PQ;J!#Ng^;K!sd/Y!#NH~!#N<I!#MpP^Q;zf8O2S<!/6V%f7f1O!#MP$;Z!sF$Z!$6:'Z!$6:%!#Ln%!s]$9fA!s:%<9fC!#Ln-!sD$:fE!so$!#L^~!#L^'!#LRG!#L@/KQ;bQ!'pz&!#L42!#d<M!#K|=G!#98-!#rs:!#Ku-G!y8$!$1o~!$1o~!$1og!#9PJ:}!#9/F<5!#87'!#81,i!#cQ2!#8[;7O4S<;f3Q!$S>$!#8LD!#7m[;=!#bRG!#a}5!#p9$!#3t~!#3t9B!#p1,B!#[%]<8Q1^f:Q2df1f!&PP';Z!#Zm&;Z!$$>%f@!$CC,2ff8!#Z91<9fD!s0+F!s0&:fH!#M#$8!#Z$Z!#4<y!s+$!#YhJ!'~l&!#YP0!#4X3!#YUY!#4W7!#YN>J!ys$!#G4~!#G4@TQ9[!s/$RQ9S!$BY~!$BYB=!%PG'p+03N!$BY~!$BY~!$BY~!$BY'!#tK2lQ:|!#Iv%S<<!$e[,<=!#7sB<;!#Hy%!#7n8;if3!#Im+!#7^~Q;n!#G{G!sd;p!#u9_G!#J3W!${~+!$=x$HO2S<>!$<H2!t$W!%G~%xO2S<?Q54Q<!,UE';I!#qecJ!#Ia_K!#Ia_N!sd-!$>=2!#<i~!#<i?!#<WU!#pC$;z!#<J%f>Q!$=N'3f7!$=N%!#I?%1xf7O2f?!#ob27O2S<@!#Ir'@!#Ir07O2fE!#<`$7!$>'T!#<Z~!$=k0<!$X@%!$-z3!$WjY!#8U+1P!$W_A!#I]~!#I]?!#<+%WQ9Z!s/$UQ9Vp+01`!$=M~!$=Mz!$tmD!$<gk?!$&J%!$s=3!$f>R!~_F!$9[YQ!$7D1!$`b,!{H3!$_U'!{R\a!#D^2lp!->4%!$`>~!$`>bYQ3WQ8SQ5BQ9Xg041KQ1EQ2dg0429!s1,nO3Q1MO4Q59g043Sg0449O2O!&%u8!s$,Q!%mC,g044_S<A!&&%%3!&&%k4O!&&%?!sE,!%qf+!&&%-!s6-[!sV2G!sF2!&&%64!&&%O<BQ7^O2S<C!%df$<CQ9!-/>+!%pe&<AQ<BQ7_O2S<D!sO&D!sO>`O2S<!#9W$Q<E!sO>aO2S<F!sO&F!,Sk-!sO2bO2S<G!sO&G!$qj$!sO8cO2S<!#P\$Q<H!tI>dO2S<I!sO&I!sx>eO2S<!%iQ%<J!sO>fO2S<K!sO&K!#xz$!sO8gO2S<!$,R$Q<L!+4M,!sO3hO2S<M!sO&M!tI>iO2S<N!sO&N!ul>jO2S<O!sO&O!sx>kO2S<P!sO&P!%uw+O2!&+Z7!s$,S<QeQ<Qeg045cS<RQ<BQ!&+_$8>Q1EO2S<SQ5}!s4%Q7^Q90O4S<TQ5IQ!s@0_!s@&U!s@4`!s@&V!s@4aQ4PO4S<W!s@4bQ9<O4S<X!s@4c!st&Y!s@4d!sZ&Z!s@4e!s@&[!s@4fQ9IO4S<\!s@4gQ3QO4S<]!s@4h!st&^!s@4i!tj&_!s@4j!sZ&`!s@4k!ws+4S<aQ4uQ<SO1S<b!~r=O3S<!|G$deQ<dQ1bQ3WeQ3WeS<eg046lS<f!#5}%4!#5}k5!#5}@5!#5}15!#5}15!#5}15!#5}15!#5}@5!#5}NQ<bO2S<geQ<gQ8Sg0485S<!/Y'%44!v9&5!v9l6!v9A6!v926!v926!v926!v926!v9A6!#98PiQ5}g049=S<jQ5:g04:CS<kQ7pQ3QQ4BO3S<lg04;IS<mO4S<nO4S<oQ1^Q!va-!sm$Q!sh$Q<kQ8nQ1jQ6YO3S<pQ!s^%qO4S<r!s^A!tC%6NO3S<sQ5;O4S<tO4S<u!t>G1P!+;d$<vO3S<w!sf&xO4S<y!sfE!+<,,2XO1S<z!%u6%<{!u@&|!sx&}O4S<~!&,:$=0O2S=1O2S=2!&+e$!$$v%OQ6!+F9$S=3O2S=4Q!%s?$63Q!/\x$RO2!#J2%!&+M-!&'u$=5!&+M2:O!&+M8;O!+Rl3S=6!&+J5<!%~z5=7!&+J;<!%~z5=8!#KyA!&%>-!&$f$=9!&%>2?!&%>9@!u?7:!&%;5A!u?7;!&%;;A!u?7<!$0{~!$0{5!%zWO!#M+%:IQ5aO3S==!#~H&=>!$0mI=?!tx&!%y~'2OQ:N!zM&@O2S=A!#Uf3US=Bf!%z&3S!#eF~!#eF@S=C!|/&=5Q=6Q=7Q!z@D=9Q=:Q=;Q!xQ^!xT]!%uEI!xN,!,aQ$B!,h_$4Q!+WR/!%^6J!u$,:W!#3j%:N!#3j+!xV5!#Zl$!%u+$!%ts1SO4S=!+Q|$!#PS~!#PS<!#FF'!&^s$<iQ7pO2S=!+c7%=FO2S=G!u]&=E!u],O2eg04;iS=HQ<iQ<lO2eQ5:p-0g04<nS=I!#8<&nO3g04=KS=J!#8],g04>OS=K!sL-S=LO4Q!sv%=LO2!&}U,101eQ<oeQ8SQ<rQ=!#8G0!#U-+jO2S=MO2S=NQ2dQ6Z!&2b$=O!{?~!{?=!{<Z[!#4jT5UQ5_O3S=!%f_'=Q!#4jJR!{4'!xy,f!vi'SO2S=T!#4i6U!%w54QO3S=!{#%!#4l~!#4l;W!#4l~!#4luc!#4lN!%lB'6YO2S=X!#4o1S=Y!#4rYh!~;%f1!t$$!|>&Z!#4t=!%u\4QO4S=!x=%!#4t~!#4tN8nO2S=\!{,&]O2S=^!#4t&\!u`/_O2e!#3z%<p!#4r'Q!#4m+qO3Q!#4h/Q!#4c+qO3S=`!#4c+`!#4c5r!#4c$uQ=1Q!&Wk$!#Eq$6O!'0+&=a!u7&!#HY$2S=bQ!-Mg%4>lS=c!tK+1dQ=3O1S=dQ4FO4Q5;O3S=e!#FW'!#55~!#55j!$Lv:D!s@<QQ:F!#vf/!sO:=>!#>EO!w1%fO3S=g!#>K0!$VkJ=h!#lI&^Q:L!s+$Vf!#[;$1^Q=A!#>\+!t:%i!x`&!#6N6j!#>^$!#D9~!#D9MQ8SQ=bQ=e!xO4!$#i%!xT,!#:A?aQ54Q=f!#mz'!vs9Q=!+{1'S=kg04?lS=l!{\+=3Q4FQ!#Es~!#Es~!#EsH==!#=W%m!#En[S=n!#Eq5=@Q1j!#EqAS=oQ!#E\~!#E\@Q7}g04A;S=pQ3!05T%4FO2Q2!-+2+!#7m$qQ86!#`E%=pQ7x!#oD$AUS=r!s`+!sX'!'+:%!&\W'=s!''A,!{<b!-Z$$_!{<Dq!,'G'4S=tQ1!0Xe&=3Q65!16%&=u!#TM$=u!wu$3Q7yO2S=v!#8i$wp+02Uf1g04B7S=x!sh3!uQ$!sW$z!sk$yQ=vO2S={!#42%!s<'!t%%1j!#hC%=|Q84Q=zQ={!sJ4!'/8,jO1S=}O2S=~O2Q87Q=zO1Q!'4H2!sT&2fQ88!tP$y!wD&!tg$>0Q=vQ=~!'2/82O!'2/D!sJ$!w?$!'2/32O!'2/8S>1Q=3Q=3!tX'3O2Q7yQ=}Q8@OBO<O6f0O4S>2Q=|!#[\5!&[[$>3!#[\2!+m$$>4!#[_5>!#YF5>5!#[_5!&[[6>6!#[_;!&[[6>7!#[_M!-mn$>8!#[_2B!#[_9C!u?79!#[_5D!u?7:!#[_;D!u?7;!$?TY!xp%!#7<3!$;a$of1!$^/,><!#?yY!~c@==!~c$!'c$+!#38?rQ5`Q=m!#?G'S>=!#@\B!sw@!&Xt$:IQ:BO3S>>!tZT!#9l$>>!#AK&@!sp$O3S>?!ts-@!$+7H!wT&1!#H0&1ef0!&Y;$>A!#VF$>Bf!z'%f1Q2OQ>B!#7x$>CO!sL$D!#I8&eQ:N!&Z>$>Ef2!sX%2!sX$EQ2OQ6!&Z[%>F!#4v$!#:o3?f0!#5o%FO2S>G!#B-'fD!#B'~!#B'@i2y3Hx!#8Y$yO2i2z2H!'CP$!-t&$PO8!$&K,!#Yd-6N!#Yd'!sA$!#J6%Q!#J11FO1g04B^S>HQ1eQ6!#bW$O1S>I!#JC%O2O2e!#L51<sO4!#L]4tO3S>J!#L`;!sE$K!#L`'>K!#L`5u!#L`$yQ=0!#L`&N!y0'!#ZH&<v!#N@&>LO2S>M!xp'j!sA$S>N!ua9MO1S>OQ41!#Ll&>P!#Ll~!#Ll~!#Ll/Z!s@<b!#Ll%S>Q!#LoCQ!#VHO!w/%R!#VH2>S!#LoK>T!#Lo,]!s+$g!#Lo$S>U!xg$TQ!#V\&!x`-V!#Lq7>W!#V[$!#\A2>!}W%!#Lt~!#Lt=>NQ>P!#D^a_Q54Q>R!#D^B>N!#Lt'>YQ!#Lo-MQ41Q!#]v~!#]v~!#]vH=PQ<?O3S>Z!#Lo\>[!#]n4Q=SQ1x!#LoB>\Q!#]W~!#]W@Q7}Q!#Lj-1!#Lj1xO2S>]!#Lj4Q!#Le5=sQ41Q1x!#Ln&!sb$^!#L`h<?!{$D]!#L`,>_!#L`,MQ!#LV1MQ7x!0Zp$>`O2S>a!#3<$bp+02Sf1Q!#LY+M!#Jf%c!#Km%>aO2S>d!#;Y$!s<+!sz%1x!#LO%>eQ84Q>cQ>d!sJ4!#K',xO1S>fO2S>g!#LO$>c!#LOH>0Q>aQ>g!#LD_>1!uT$!'Z8&=MO2Q>`Q>fQ8=!xZ&!s%%!'Vj??!x`&>^O<S>h!#LL-iQ>e!#3;%>3Q>5Q>6Q!#JZC>8Q>9Q>:Q!#Hkq!#HVyP!#FzS>Z!#Fa,j!#<CB6l!szG:a!sz-k!#G]Wf0!#G;%l!#GR0l!}|&m!{?%!/?U%f1!#GF-f!1$G$S>o!sK%p!#G@7>G!#<K'fDO3S>q!}c%!s+$!#5I~!#5I3!s+$y!#Tb%!#G+7!#kt,!#>x'!~Q&!#DI9]O1Q!#G#$<v!#X8$1S>r!#G#>w!#G#6xO3S>s!#G#;!sE$t!#G#+t!#G#5y!#G#$~!$Ms%!#n\-!#G#+{O2S>uO2Q=O!uN%2dQ!$4h$2S>v!uY8>uO1S>w!#F|-x!#F|~!#F|s!#FAD!|yA!#{81!#FD$!vg$yO3S>z!#FA'{Q=Y!#>{K!uD%!#F/$!#{H,!t#%|O2S>}Q=Z!#>|6Q!#Er~!#ErEvQ>x!#=p`>yQ54Q=X!#=pCv!#=p&!#Eo->uQ41!$&9~!$&9|>{!#LRJ!%J0&:^Q>}!#K~5?0Q!$%+~!$%+@!#J1~!#J1~!#J1F>z!#J1$?1!#J1\?2!#J15>|!#J1E?3!#J1~!#J1B!#Gc->u!#Gc1>uQ>`O2S?!+C7$!#GX2>u!#GX$?5!#Fv%?4O2S?6!#9]$!s<+!so%!#GX'?7Q84Q?5Q?6!sJ3>fO2S?8!#GH$?5!#GHK?4Q?8!#GHb>uQ>u!#GH%>u!#GH'!#Fg-Q?7!#Fd~!#Fd~!#FdI>z!#FdS?1!#Eh'!#5K+!#Ep[<{O2S?9!#Ep/?9!#Ep$?:O2O2Q!#EK6Q!#E9~!#E9a!#Br'=\!uU&;O2Q=_!#E<%!#Ba8?;!#E<'6Y!s]$O1!#E9>|!#E96}!$2q=}O3S?<!#E6'?<!#E65~e!$k>/g04C>S?=!sw/!$a9$!sz$O2S?>Q<nQ5IQ?>Q<q!s/'t!s/'x!s/'}Q4uQ?>O1S??!$W#+S?@O4S?AeQ?Ag04DGS?Bp,2fxQ22g04ESS?CQ7N!tB$:Q5;Q4uQ5!+3o$?DQ5IQ1BQ8xO1g04F_S?EQ7qO1S?FQ4u!sA'O1S?GO3S?HQ8zQ<cQ?@p+046Q!$Z{d7O!$Z{?!sE,!$Z{$!sU-W!s62[!sV2G!sF2!$Z{67!$Z{AS?IQ7?!$Z|$Q28!+Fk%5Q2:g04GdS?JQ7m!'Nj34Q14Q!26[3?KO1S?LQ5IQ8xQ7F!#[`$!s4&q!s/'p!sF,40O1S?M!s7-!sm$N!s7-CO1S?O!s7-DO1S?P!s7-EO1S?Q!s7&8n!s/'r!sI'm!,pk&6!tu'R!sd,7I!tp,FQ7JO1S?S!s7-K!sE0L!s40M!s40N!s40O!s4+8o!s/'t!sF-R!sT0S!s40T!sb,!vJ-7V!s=,s!s/'u!sF-Y!sk0Z!s40[!s40\!s40]O1Q4u!{l%3!s$ES?T!sEAUQ5Ig04HmS?Vg04J3S?WQ8nQ<{Q41!+=n'4Q5IQ?VQ!sB%1j!sB'!z#%4Q!+fh'?X!sT1!$bE%F!sp-4uQ?V!u4'S?YQ3mQ7kO1S?!$l8&!$n,'!$mt'!$mc'!$mR'!$mA'!$m0'!$lw'!$lf'!$lU'!$lD'!$l3'!$kz'!$ki'<aQ!$kr13nQ9I!uC%!s=0!#dr%!sB8o!s=840!s=9!sk94C!s=9D!s=9E!s=9F!s=87G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!$sp@!s$GS?[!sE?!tG$jQ<l!s/'p!s/'s!s/'w!s/'|Q4uQ<j!~l,\!sh$4u!#?u%<jO2S?]O1S?^Q?!~,$5|!s%&8xQ1EO2S?_Q8>O2S?`Q8xO2S?aQ5}Q!s4$!s/$_Q8>!u}$x!u}$pQ6IO4!$L?$7q!#4>%a!#?e$bO9S?cQ8QQ59Q5|g04K9S?dQ4w!+7s$2S?e!sz$!s9+Q!sU$O4S?fO2Q1FQ?eg04LBS?gQ22Q!#@x%;Q?DQ?Hg04MCS?hQ28!#@F$g04NOS?iQ1EQ?IO2Q?@O5Q!+91&8Q?fO3dQ5<Q59Q1@Q1dQ28O1S?!v4$kf4f3!+[l%L!+^f+1^g04NoS?l!$uO%7!$uOk8!s6,!#AR6!sE,!#AR$!sU-W!s62[!sV2G!sF2!#AR68!$uOO?mg04P4S?nQ?cO1S?of0!+/N%9Q1!vd$p!$RU'Q8S?qf0g04R?S?rg04SGQ8zg04TOO2S?sQ?!0%^$<mO3S?t!+0:%1_f2f!y+$u!+9F%9f1O2O3S?v!#LK,F!wZ%URS?w!#HC%6Q?mQ?cO4!+cH4!,l@%4!,l@$S?x!sC'f0!+1P%!uQ$VVS?y!uQ&zO2O1g04WXS?{Q?m!se$g04X_S?|!sJ&}O3!sw$!#K?$O2i2{1!$@L${O!+e<,1^Q!yO+8!yOl9!yOA9!yO29!yO29!yO29!yO29!yOA9!yOQ~Q!yB,?pQ!x\+!xS+:!xb$@0O3!xS2Q!xN+7Q?~!xN:!#I'&7!xN%@1!xN5~Q!xA%Q?{Q?~!sv&!x/3!x&%!+j>R!,ik%4!,ik$S@2!+jA5>p+04=p+04!,in$4:!+iF>>!+dS0=!+dS%<!+dS&3!+oTH!z91:!z9l;!z9A;!z92;!z92;!z92;!z92;!z9A;!z9P@3!z9C<!#3f$!z6<9Q@3!z6::!xh&9!+p$%!z32@3!z3-@!xe$9!z35!wk0;!wkl<!wkA<!wk2<!wk2<!wk2<!wk2<!wkA<!wkQ4Q?of1!wk51_f!-GO$@5!wt&=!s5%6!ww>:Q@4!ww/@!wz+f1!w`'4!w`/4!s\%!w`2!~eS!,le%4!,le$S@7!~e6Bp+04Ap+04!,lh$4>!~e?B!~e1A!~e&@!~eQ!yr+=!yrl>!yrA>!yr2>!yr2>!yr2>!yr2>!yrA>!%:#O?of3!yo86!y`%8!yo&@!s5%9!yo>=!vg&>!vgl?!vgA?!vg2?!vg2?!vg2?!vg2?!vgA?!}[Q:!#5\9>!{_&=!#5\04!|z':!|z/:!sP%!|z3!we57!wV%;!we&A!#7LA>!wb&?!wbl@!wbA@!wb2@!wb2@!wb2@!wb2@!wbA@!wbQ<!#5G/7!wK+5!wK'<!wK/!{+&!wK0!#5ER!,ru%4!,ru$S@=!#5E5Fp+04Ep+04!,rx$4B!#5E>F!#5E0E!#5E%D!#5EQ!y]19!y]%>!y]&C!y]B!%X&&B!y]lC!y]AC!y]2C!y]2C!y]2C!y]2C!y]AC!y]Q?!~A:B!x[&A!~A18!yt'?!yt/?!sP%!yt1!w'/B!w'&C!w'lD!w'AD!w'2D!w'2D!w'2D!w'2D!w'AD!w'Q@!}b0=!vl+9!vl'@!vl/@!vP%!vl-!}`S!,u~%4!,u~$S@A!}`6Jp+0!&&i&!}`$F!}`?J!}`1I!}`&H!}`R!x~'D!x~&E!x~lF!x~AF!x~2F!x~2F!x~2F!x~2F!x~AF!#@/P!}$8F!w{&E!w{&B!y=+<!y=&!vR%F!vRlG!vRAG!vR2G!vR2G!vR2G!vR2G!vRAG!|RQC!|1/C!vG%!|10!|k%A!vT+=Q1dQ?KO1S@Dg04YbS@EQ!s%$!vd%=dg04ZdS@FQ!#:#%S@GO3Q>OQ@FQ41Q?XO2S@HO3Q>w!s9&!sL%I!tD+S@J!$/`+!tO8!w}+G!w}lH!w}AH!w}2H!w}2H!w}2H!w}2H!w}AH!w}QKQ?L!w}+K!w@%?Y!w}3!{m-H!{m&G!{m&L!vn+>Q@DQ!x2/GQ=dQ!wz+!wo'!wd,!#>2$ef0O1Q@Jg04[aS@MQ1!0,v%9f!1NJ&FQ19f2O1f1!#V6$!,3l$5f3f2O2!s/%!#bp$@N!sz%!sI,2f1!sI%2f0O2!sc&9f3O1!sA$!tR&S@OQ@!,CX$9f4O1!t$$!sB&g04\?!#6=%3f0!0'#/!s-%0i2|2b!#6G$|i2}2b!+La$}!s+$SS@PQ!uM4@OpB112|!s+$}!s+$SS@Qf0Q1?Q1`Q1?Q?K!2td$@RQ@D!$7S%?KO!&s&&!-tM$@R!uU$!s1$DO2O3d!+&x%9S@!+|Y'!su,Q2b!s2%O2dO3Q@DO3S@T!,S`%@DQ1@!x`5J!x`&I!#?Q0@f0!x\0I!x\'S@U!x_<012Jf1Q@Rf0O6!t95!/u3%4H!t91?Q@R!t:0H!ypBQ@UQ1DQ@Ef0!sH+!s6+!sP&1D!#;k%N!#<&%2!,L+%QQ1YO2Q10!#<M+R!#<M+Q10fZQ!$5A+Qf!1-_'!s2%!,Yi14\cS@Vp!2L$%p+04Tp+04Sf3p+04PQ3QQ@Gg04^?S@W!sM$!sI+!tH$!sS/!vA%!xx%2Qf!1,$$!s5%4G!s51I!s5+g04_QS@XQ4!vy$S!sL'@XQ!#d-$!s8+1Eg04`_S@Y!s=5b:S@Z!s=5cVS@[!s=5e2S@\!s=5fOS@]!s=5gkS@^!s=2!1&X$!sO2iHS@_!s=5jaS@`!s=+OFf!$uy$!,N`&3QQ3QO3S@a!s7,1PQ3zO1S@!|o$cO2S@dQ1FQ8>Q?iQ1CQ@GO2S@eQ4FO3g04l>S@fQ@aQ@c!tn&3Q!#3x$gQ59Q8>!'}v$@hO4O;Q!3KD'p!x]-!3KJ&4lXS@i!y#/U!sM$f4f3f7Q1jQ@Hf0!$h&a3!%5dH:=!$p+'@j!tACg04n2S@k!$BHT!$V\%_!$KA$@l!tk$!+E>$kO2S@!%'J&!&=c]6SO2S@n!um2!s^?!tU%:`!sS&O!,;'?!$|Z'j!$B}$@o!u1$!~f&6S!$bD$@pQ2dQ@oQ3!~[$!,;Q+S@q!sj07x!y}'HO2O1S@rO2S@s!sz+!so&s!so+ef!wE$VS@tf7!#?{+3c!yV$Q!2VW&Q1YQ!2W~-!yq+O3f7f0O4!$I1/!$HM%!&JB&!%V70^O3S@u!u5%!s+$!,=`%!s+$C!sn0!$IU/8Q:9!$R,~!$R,&:a!$Qw\@v!$Qw2>o!$Qo@@w!%Sk7`O4S@x!vC;!s+$Di2~!/55$!td%~Q!%'<0g04of!$}\&@yeO9!#7C%3u!x/$!#7U,3|!s8344!s847!s8+OB!#47+!#97$!xw%6O3Q1!#AY&1G!#?|$HO3S@z!,[FRf!,cs,S@{p+04Wf7O3O5!tI-2p+04X!sB$!#R$$UO3!2J~+!th%Y!sJ$!sE%VO3!2Jv+f!uX$Z!sJ$!#W]$!3;w'5p+0!#8t$!/f?$4YO3Q3b!s0$!|1/Q3df6!|1+O2S@|!2UF,4ZQ3lQ!2\5$3s!2U#$Q3uf!+yY$@}O7!sQ,[Q!2\`'!2\;&Q3|f8!sQ%~!sQ/\Q!2['$41Q!2ZE&Q44f!%u0$A0O7Q!2Y_,4^!2Y_JQ47f;!sj%1!2YC+50oSA!&yD$!10o2f;O!1'g1!s8$!%HR&!1,v1!sB%!0wv-!t<%!#g8$!s|2!0s&2!s;%t!s;6!0is/!t`%!0t+'O2O2SA3Q!u6&!0b:2f<O!0Y&4!s;$!0Y#/!s8%!2'y5f!%Dd$A4Q2d!su'!2'vAf!19c/!0QM2!sD%!u4,SA5!1sE$f=O1O1SA6Q!wQ,!u;%Vf>!u;&SA7!uV1!sA&!1c@'A8!uy'!uO'>!ua4>!ua+SA9!so'Gp+04cO!&lt&cO!,hJ&!t=%A8!wF,!t['!xi&N!s@2!xD3>!xD7>!xD4>!xD0!vs&4Y!uY&!$_P$!ue&!&d<+SA:O!ys3^f?!xa+!s80!zq,SA;!1;'$f@O1Q4`f!/>u$A<!wA'!vI'AO!1;'4f!0z~6f!0z{6f!0zx3f!0zu-!#8}&O2SA=!#J0+!sL%!#J0$!sX,!uc$>!sL-Nf!17C+!s2$!0Z]&A?!-+K-f!0fz&O1SA@!s@0E!xv'1SAA!#6n,Fp+04lfLO3!3Lw$!s?'Q1WfG!#aY'mfM!sG'FQ10Q1XQ1WfH!#7q$A!#{/&WQ1XfH!#83+O3i303HM2pB1130i313HM1!s3$1i322NB!s2$2i332NH!s2$3i34:Xwbits_rng!s:$4i359Xwrap!s9+5i363Xf!s3%6i373Xbk!s3$7i383Xhd!s3$8i396Xflags!s6$9i3:5Xlive!s5$:i3;6!t;%!s6$;i3<5!t7$!s5$<i3=4Mwin!s4$=i3>6Mcode!sS%>i3?5Mwor!tF%?i3@5Mlen!sD%@i3A3Msc!s3$Ai3B2HV!s2$Bi3C2HX!s2$Ci3D3HRC!s3$Di3E2HM!s2$!/;'$Mi3F5Hmod!t|%!wp$V!x=$!s%F@XQ1Bg051KSACO1!sE2g052WSADQAD!se<!s%%!s8+AC!s2'!yi&g0541SAEfU!3QD$!3T'$!3X\%K!3\m%G!3aZ%C!3g6%?!3k8$!3p\$f8f7f6f5!$BT,VO!#?E%AF!#?ERQAE!3SU%!t[hOV!#@<,AGp+05bp+01C!#@?0QAEfW!tFmOVSAHp+05c!t?$O3p+05`O!#A9,QAEfX!tAmOVSAIp+05d!tD$!t?%aO!#B3,QAEfY!tAmOVSAJp+05e!tD$!#C,0QAEfZ!t<mOVSAKp+05f!t?$!uS%d!#D#&5d!#D#1QAE!3S-%!tNhOVSAL!#Dy-AM!#Dy,5e!#Dy7QAEf\!tTmOVSAN!tK%O!#EH,5f!#Es7QAEf]!tMmOVSAP!tK%Q!tK/g!#Fm7QAEf^!tMmOVSAR!tK%S!#Gg05i!#GgMQAEf`!3SW%!thfOVSAT!td%U!#Ha&Q!#H\9QATO1SAV!#H`-AV!#H\8AV!#HX0!sb$!#Ad2AV!#@Y1AV!#@U1AV!#@Q-AV!#HI3W!#HI:QAEfa!vHmOVSAXO1SAY!#IF3Q!s?%Z!#Fg-AZ!#IF5AYO2SA[Q2dQAY!#I>@AY!#I::AY!#I60\!#I6$QAEfb!ugmOVSA]O1SA^O1SA_!#J34QAE!3V;%!t@hOVSA`O1SAa!#K0%b!x=0Aa!#K+-c!#K+1Q!sa%d!wG0d!#K+'!2Zl/5n!#K+&5n!#K+2!2dQ+!sx&f!#K06Af!zs3f!zs3f!zs0f!#Jx7Aa!#Jt$Aa!#Jp/gO!#Jp3QAEfd!w3mOVSAhO1SAi!#Km-Ai!#Ki0j!#Ki$QAEfe!tLmOVSA!2/;$QAk!#3|$l!#Ld1QAEff!tBmOVSAmO1SAn!#Ma3QAE!3ZY%!t:hOVSAoO1SAp!y63p!y63p!y60p!#NR7q!#N++Ap!#N$$!sP%!y=$r!#NJ-QAEfh!uAmOVSAsO1SA!1DW%At!#OC'u!#O%-QAEfi!tGmOVSAv!#P=,w!t:3j!t<mOVO1SAx!#Q7'y!#Gf0k!t:mOVSAzp+067p!3,W+[O!#R70QAEfl!tDmOVSA{!#S1&68p!3-Q$!tG'59!#xk'QAEfm!tHmOVSA|!#St,2pB0130!s+$1!s+$!s8%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$!122$M!s2$Fi3G:is_req!#Si$013Gi3H!s:&!#Sn$013Hi3I;is_self_blk!s;$Ii3J6is_wa!s_%Ji3K7is_bac!sG%Ki3L7is_sane!s7$Li3M8is_!#TQ%013Mi3N7is_!#TS$013Ni3O7is_!#TU$013Oi3P7is_next!s7$Pi3Q7is_hav!s|%Qi3R8is_ndis!sI%Ri3S!sZ$len!s7$Si3T!sI$cod!s[%Ti3U;is_dist!uq+Ui3V:!tK%!s:+Vi3W!sO'!sd+Wi3X!sO&!s:+Xi3Y8is_extra!s8$Yi3Z9is_offs!-J[$3Zi3[9!s_%gth!s9$[i3\!vU$!t@'\i3]!uW$old!s7$]i3^=is_window!wF+^i3_9!s=+!s9$_i3`8is_w!vL+`i3a!s8$!vM+ai3b!s8$siz!s8%bi3c!s8$!tQ+ci3d!tQ$ea!tQ%di3e8is_total!s8$ei3f!x:$he!x]&fi3g7is_dmax!s7$gi3h8is_!#Z|%013hi3i;!x&&dic!tq%ii3j!xr$!z+'ji3k!xr$a!x>&ki3l7is_m!w2'l!#Lb^!#Wx4i3m1in0113m0101V113l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X13W13V13U13T13S13R13Q13P13O13N13M13L13K13J13I13H13Gp+04PfSp+04Kp!$Cu/1p!/S0&;p!/\g3!0Bd$dp!0OW&\p!0}f&!10~1Ef_f^!ud$!3e&$0Q1X!4N]$2f3!-j`%!s:$5!s:$SA}!s6$!#bc'0p!#rj&f8O3i3n2s'!wQ$nQ!$%3+!#qy$Vf6QA}f8Q<{Q@If1!$%1f>y!$%1B!#>9$<{O!0=nL!$%1\>y!$%1$A~Q54Q!$$~`!$$s$!uW-!sS?!t?%!$$sQ<{!$$s$B0!$$s1<{O2SB1Q2dQB0!$$s3!sg0!$$p+IO2O1SB2O2SB3!sw+!sl&3!$$p,3g055Qf8!#Za-f5!$$j,M!$$j+!yP+O3f8f1!$$gN`O3SB4!#}J:!$$g@Q@vQ!#~I9bO4SB5!s};!s+$!&Bl$~Q!#}|$10Q@zQ@{!|F$!#dFJ!|f%Yf9O3O5SB6!#}x2!#{o&!}4$O3SB7!#|X,4p!#{w1XO3SB8!#|[,!vt$\!sM$O3O2SB9!#|^,6p+04]!sH$!se%[O3SB:!#|a%[!#|a27!#^f,O4SB;!#{c/!#|a68!sQ$7SB<!sQ,]!#|a89!sQ'=!#|3/!#|a6:!sQ'>!#|a/`!#|aN!#xB$!#Z{%SB?!#Z~:!#y}$!#|\/<O!#|\<!#zz'A4!#Qi1!sB&!#tT2!s;$t!s;6!#tT0!tT$!#[,0B@!#|P;=O!#|P5=O!#ym2!s8$!#|P6=!#tv,=!#|ME!sV%!s~&!#|M3!sD$!#Z=,BA!#|M%>O1O1SBB!#|M5?!u8/^!s>2!#XD'BC!#XD1!sF$!u[1?O!2`^64!2pc'4e!sq%D!wv+^QBC!w@,!tX'O!#|J3?!x>7?!x>7?!x>4?O!#|J;!&xX'!ue&!2`L0O2SBE!t'-^f!25O'!s81!#W_,BF!#|J%AO1Q4`f!&EA$BG!#|J2BO!#|J5C!u\7C!u\7C!u\4CO!#|J7BH!#TX,K!#{|,!sX+!u]$I!#T~-fD!zR-!1cS+SBJ!#|04!#S3$BK!s@0!1a/'1SBL!#6c,!x|$nfN!4H6$SBM!#RU-Bp+04ofO!sC'!ud$@XQ3u!#|L%I!#t%$BO!#Aj$BPO1Q3uQBOO!$PX$130!s+$!#|?$!#|R$!s>%4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!#}A$!#zI%!s+$!#zC%pB213!#{i$Fp+04W!v3$!s%F@XQ1BQ!#z;5Q!#z6XAFQAG!#;fT5dp+01E!#;i$Q!wh/I!#tT-p!#w5$SBR!#w1-J!#sc2cO3SBS!#v;-Kp+05g!sN$!|@%T!#uE-Lp+05h!sI$!sg%fO3SBU!#tO%f!#tO3N!#;n1V!#pd/!#sV7P!#:q&W!sR,h!#r]9R!sR'X!#p</!#qd9!#o|kf:OV!tH'Y!#qa/k!#qaOX!#<h0Z!#ph<XO1SB[!#<l-B[!#<h8B[!#<d%[O!#<d/B[!#4j1B[!#4f1B[!#4b-B[!#<T3\!#p[<]O1SB]!#<X1A^!#k9/^!#<P5B]!#4x$B]!#<H@!sN$!#4o%!#<D0B]!#<@0^Q4UQAdO1SB!#nV7hO1SB`!#<@4B`!#<<-a!#<<1!s^&b!uG/Bb!#<<560!#<<&60!sq%cO!#<<,a!xB-!sx$d!#<@6Bd!wr3d!wr3d!wr0d!#<07B`!#<+$B`!#<$5e!v5-^QAkO1SBf!#<+-Bf!#<$0gQ4_QAnQ4`QAm!#;}$h!#kc3!2jE6QAsO1SBi!uJ3i!uJ3i!uJ0i!#;v7j!#;P+Bi!yR&i!#;n'k!#;n-QAvO1SBl!sL&l!#;n'm!#;T+Ax!#;j'n!#gw0z!#;k,o!#6e-{p+069p+01!#K/$1]O3SBp!#f01|!#e7':!#e0%!sQ+q!$L2'!#fZ%n!#e<lOVSBr!#<w%sO1!#e:~!#e:T!#<g$013F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!#ep$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#c:$b!s+$c!s+$!#a1$!#_X$f!s+$g!s+$!#c>$i!s+$j!s+$!#a7$!#_|q!#_w~!#_wHQfTp+04Lp!#_|/2p!04-/!#_|02ip+02ep+02ap+02]p+02Mp+02I!#_|1!{N$2f1OH!#V9/B6QB7QB8QB9QB:QB;QB<QB=QB>QB?QB@QBAQBBQBEQBFQBGQBHQBIQBJQBKQBLQBMQ!#E~+|Q!#Ei$|!#Ei~!#Ei~!#Ei~!#Ei1BQQBRQBSQBTQBUQBVQBWQBXQBYQBZQB\QB^QB_QBeQBgQBhQBjQBkQBmQBnQBoQBpQ!#5<+|Q!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48Q44!#48$44!#48~!#48~!#48~!#48|44!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48S7!#48%7!#48~!#48~!#48~!#48}7!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48VOBf4!2YG$!13M$!#}70Uf5!%1?&56aSBtp!$/2%!#}7'Vf6O3SBuQ@Ef9!%9V+uQ@IQ!sU-Buf9Q=MQ@Hg0584SBvp!%21,W!sp&p+04SO6!$%T5=RQ=UQ!$%?[>[Q>\Q!$%#I!&ft%MQ@rO2SBw!%$;$Bxe!tf6!#3Y$!&N@T!$0kV>?!&N@/SBy!%3NGrQ:`!'&?$>!+I-&SBzO7SB{!%,R'!t]W!'Q%$!t3+5_O3SB|!$1^G!s[%B|Q<?!th%!'no'!%-YI?SB!1:/%Q!%3/+eQ>A!'6[$B~Q>FO!&&f$C0Q!%-p$B~O2SC!s9$2!s\&=iQ2Of2!%4=$C3!%?~%OQC3!&Z<$=@O!'7I7SC4f0!#p%+!'RP-RO3SC!y~<!tF&6OQ=MO2SC6Q2dQBwQ=3O2O2eO:!yy6>~Q?0!{a]?2Q?3!{aQ>uQB2O2SC7!{a%C8!{ao!z5q>yO3SC9!z5NC9!z5]!uk&!yW4<{O2SC:!yW,:!yWAQ!y9G>u!sv%C7!y6-!#xJ%Bu!5e^$59GSC;p!%G/%X!#6K,5!s2$f7p+04Kfaf`!#EJ%!$tCL!%4P$Y!%In%X!#~D$C<O3O5SC=!%4a2!$722C>!%4d2!$722C?!%4g2!$72,C@!%4j2!$722CA!$727@|O4SCB!$6}:@}O7SCC!$6q:@~O7SCD!$6e:A0O7SCE!$6YS!%4,+SCFQA3QA5Q!%/a-!%/O'!%/8$A9Q!$1&%!%+`&SCGQA;QA<QA=QA>QA?QA@QAAQ1WfF!#m5$CH!$Ej0Gp+04!/p#%4!/p#&fRO3SCI!sM-1p+05!/vu%4o!sM0J!#oi01XfIQ!$yI+CKp+05!/o#%50!s`0L!$$2,!s`%!%eI,SCMp+05!/u;%51!s`'SO3SC!#sl,!s_%K!s_/OO1Q4KfKO1O3i3o4HRC!#L9$oi3p3HM!s3%!%%4$!#Ld%i3q2s!#G4$q!s8$!#Lp~!#LpA!#Lj&!#K],!s%A!#Lju!~^M!$~r$d!wm&c!wm&O5SCP!#v=-Hp!$,|5CQ!$,|-Ip!$,|5CR!$,|-Jp!$,|0CS!$,|-!z%$!$,|2CT!$,|7AMO4SCU!$,n:AOO7SCV!$,a:AQO7SCW!$,T:ASO7SCX!$+QS!$v'+SCYQAWQA\Q!$p5-!$n~'!$nk$AeQ!$#M%!$lO&SCZQAjQAlQAqQArQAuQAwQAyQ1WQAz!|,&[!~`0!#zx%:!x/%69!x/&p+01^O3SC\!~d26;!sP&:!sP3]!~g3QBr!}M/^p+06<!sd&;!sd3_!~k3QAEfo!#{klOVSC`!t]/ap+06!&>s%6<!t]-_O3SCb!%Y%&KQAEfp!tXmOVSCc!#U['o!s+$!$ZQ$!#Ug'!#43$!$c_~!$c_H!s+$!#Ug~!#Ug~!#Ug~!#Ug~!#UgaRfUp+04Mp!#Ul/3p!12R4!#Ul'!1u7$fp!2#o&^p+!2R7%J!#Ul1!{P$!uc'J!#DY%C=QC>QC?QC@QCAQCBQCCQCDQCEQ!#@T-!#@%:!#?w$CIQCJQCLQ!#=q+NQ!#=_$N!#=_$pB1!|=$!#=P2!#=J~!#=J~!#=JtCPQCQQCRQCSQCTQCUQCVQCWQCXQ!#9D-!#8q:!#8f$C\QC]QC_Q!#5X+NQ!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_hV!#4_%V!#4_~!#4_~!#4_~!#4_~!#4_2V!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_g!%y4C5:XSCd!#dNT!%x/$?XO2SCeQ5V!/W},4Q14Q!1uw'CfO2SCg!#d0&6!$v$<F!sx%QCfO3Q6f!#Q~$!$y>+!$M;'Yg05;<SCh!0e\$4UQ1Y!s/'G!&+M+X!#Nj-iO1SCjO1e!#7i~Eg05<QSCkQ1GfKO1Q1GQCOO1SClO2QCkQClQClO2!#8%~!#8%~!#8%~!#8%~!#8%,!wb$!#Uu%Cc!y8/mO1SCnQCnO2!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$dZ!#f+%!0[m$O1!2\Z$52!#F5~!#F5~!#F5~!#F5~!#F50Zp+06=!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7d!'\@-!%>AB!%=GUg05=_Q1EQ;LO2SCoQ5!4#\O!-[N,O!3oiB4Y!#?M$:4!0SL8!sM-L!#{f%!%ui$O1SCp!$pX$Cp!$pX%ep+02R!#8+~EQ4^!#W-%^!#W-~!#W-~!#W-~!#W-~!#W-2^!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-g!+[?4!3#P$!+[<1!5`,+!+Z90!6LG$!$:@+!2c`'!+[6/\!+Xu4!+[3;\!sx212>!+[0M^!u31!s;%_!u34!s>%`!u3B!sL%a!u3H!sR+!u35!'zA]!#<OZS!#[~T!#[s5!'f$&!1Fy%Cq!#\$&rO2SCs!#=''!$Bl%!-:$92O6SCtO8!tdh!t^$!tW,uO2SCv!tW4FO8!#><<!x1$!+~C1^!#]{,rO3f!7+S%!s<-uO3f!%,L'!xH$!+~M+!%,9+`p+04lO1O2SCwQ2d!s8,Q6!4k='!s@3!,T<$O2!#?h,!'}@~!'}@4!uu+1Yg05>BSCxO3!uL3!~u$SCy!u2,!33s+!vL0!sk$?YSC!6jP%!sY3!v#%!vi'eQ4_Q1Y!sF&XO1!s9&CjQ4`QCi!s7$OD!%S|2!&RV$2g05@nSC{!'-k%LQ2cQ?peSC|O2SC}!&sy/V!&sykWO!&sy?!sE,!%Ls$!sU-W!s62[!sV2G!sF2!&sy6W!&syNg05ALSC~Q?UQC|!y~$1Q1d!1&4$D0fHQC|O!+s1$@QD0O2SD!1B=+C}QD0O3Q8Sg05B!ua$fMO2SD!&Un-7p!%YY&SD3fMO3SD4Q!0mN,fM!0mK$D5Q!0mC2fM!0m@$D6!0m@$D7!sD3qO2SD8!0m=$D9!sD3!6V,1O3SD:O2!u&$SD;!sT3uO2SD<Q1wO3SD=Q2FO2SD>O2SD?O2SD@!1F1+_!w,$!7%k%!1F4%f0!u5$pB012JSDAp+04IQD5fEQ1cQ59Q5:Q?q!s2$IQ?pQD:!s/&1~Q4uQ?pO1SD!+h-$DC!~N%O6Q8SQD7QD@!tH3k!tH11m!tH,Dp+04EQD6fEQ1k!tH-kQ!t#29QD?!t#3q!t#2s!t#,Ep+04AQD8fEQ1q!t#-q!t#3;QD>!&ld$!vf$!t23u!t22w!t2,Fp+04=QD<fEQ1u!t2-u!t2/!sv2y!sv2z!sv,!|>$9Q2EfEQ1y!sv-y!sv-!,kS,D2e!zZ22KO2SDHQ!0so'!6jr6M!0si$DIQ!0si7!6jZ'SDJ!s^3VO2SDKQ!0sf'!t,&SDL!sP3ZO2SDMQ!0sc'!sP+N!sM0_O2SDOQ!0s]7!tW-PO2SDQO2SDR!{?4!6nP$!vp-!ur'!6kR%!v|%p+040QDHfEQ2K!vy,2K!x}3JQDR!t03N!t05!vU4!6l>'!t>+3lQDIfEQ2N!t>-N!t>3LQDQ!t>3V!t>5W!uH73hQDKfEQ2V!t0-V!t03NQDP!t03Z!t05[!t08dQDMfEQ2Z!t0-Z!{E=!6dd$!vI4!xG1!vI6cQDOfEQ2_!t5-_!{\6!y},!{L'QC<!{J3!{@7!sM%!0qA1!{1'!sj7!zz&!sA-!s>%!zk6!t&-!t~&2e!tw64<QD3O1SDS!u#H!sM$!u#;!sj6!u#'!sA,!u#=!t&,!u#,D4eO4g05C[SDTp,1v!#;S'fMO5SDUeQDUp,5CCOREf8p+04Zf:fNf;Q!$_2X\f<!&l\6!$]p-ZO!&l\3^!sJ$!$^7'!$^s2!zF$^O!&l\5`!sE$!s_%^!&l\'^!$^m3!$]b+_!$^j3!$]~/!$^g1!sB,a!$^d3!$^a/c!$^aO!$^^G1F!#BO+!5J^'4!5J^+!&dY'!#`0=!$^j052fRO3fUO3!$^\23fS!s?3Q!$^<$4fT!s@'!$RA'!$]t$5fUO3f!&qS/QCOp+056fV!ws$!z1%!$]|%L!#{x,DVp+057fWfkO!%Q7,!sO%M!sO/WO1Q1YO3i3r2H!&av$ri3s3HX!#ah$!&_q$!#b@~!#b@g[Q!#aQ71!#ac6!$^M~!$^MFgp!6W\$!&^A0Hp!$]61e!y%0!$^?$i!sK$!$]V'!$^<3j!sK$!~#1!$^9%k!sF$!sa%i!&Z]'i!$^63!$]'+j!$^33!$]G/!$^01!sB,l!$^,3!$^&/n!$^&O!$^#G!~$-63!~$'63!~$,!&Ki&!#fa=!$^22=!$\k%p+0!%\R$!$^#0>!$[S%!sE4Q!$]a$?p+01`!sF-!~;,ap+06@!s?&p!5|}$!~A/mp+06A!s?&!~D2QAEfq!$\`lOVSD!$6J-DYp+06Bp+!5~E$27O5!#if%1Y!#ia%r!s+$!&8|$!#im~!#im~!#im~!#im~!#im~!#im~!#imKUfXp!'An&Op+0!#g6$6p!2_q/?!#i|/2mp!%3}4Qp!%3}&Lp!4;A'!|,$!ui,0OLfX!s2+;!'[YNfQ!7ZD$Q?KO2SDZf!2bF7f;p+04]f=O3SD[f!'tV3D[!'[+F!tfPRQDZf?!t[8<p+04^f>O3SD\f?!t[4\!t[E!'^tR!3jC%4!3jC:!#E4%!tg$!#E9$\!'^q4f=!sK$f?O!+';M!vIFTQDZfA!vI8>!tj$f@O3SD]fA!vI4]!tW?!tJGUQDZ!7[-'!s:&3Q!7`}'!t[0?p+04afAO3SD^f!'ll3D^O3f3!t[9!wvS!3hE%4!3hE:4dp+04cp+04!&vT$4`!wv6A!sK$fCO3SD_O3SD`!w|I!vO?WQDZfD!vO15!vO7D_fDQD`f5!t@3!t'>XQDZfE!t'16Q2;f2!wT5B!u}$fDO3SDafE!wT4aO3f6f2!tJ/!wLS!3fx%4!3fx:4hp+04gp+04!3fx$4d!wL6E!sK$fGO3SDbO3SDc!wLI!v>6ZQDZfG!v>18Q2;f4!v>5D!te$fFO3SDdfG!v>4dO3f8f4!tV%!t95[QDZf!'VJ19!7j0%1O2f5!x]3bfHQDcf9f5f1O7!w1S!3fH%4!3fH$SDe!w46lp+04kp+04jO3SDf!sV%!w75I!sN$fKO3SDgO3SDh!w7H!uv1]QDZ!7^9'!s:&;!uv&3O2f7!w85H!ti$fJO3SDifK!w84iO3f<f8f4O7g05E5SDj!vBPl!vB&k!zM,SDk!vB1op+04np+04mO3SD!vQ%!vB6Lp!&7s&!#7qDf=QDj!toGk!to&j!vU1?!#6N8!tx,!uS$!|O%j!tz6Kp!'6r&O3f?!tz9f9!tr$!ti<j!ti&i!ti1>Q2;f:!ti8!td%!uM$!ti%i!ti6Jp!'8~&O3f>f:!ti/f5Q8S!tX&De!tA+=!y[&5O2f!+;q$SDm!|V-!{=&Dhf=f9f5!yB%OSDn!sn2_QDZf!4LK%DmQ@PQ!'d1028!#q<%oQ?!1ly&28O!'d10Do!'d1'?jO!'d1/Dp!#_h%!su-!'d1%28!'d1$?!}>$qQ6eQ1@QDoQ!'d16k!&Nv$!y&2a!'ig2j!'igC012JQ@SQ@T!t?&@R!t?8lQD!{l$!|5%SDr!tC+b!'eM1k!tB;SDs!tE1DpQDq!#gR%?j!tE8m!u^%l!u^1c!'eU2l!u^HfRQDo!'ff,!u;/Q@RQ!tn+f0i3t4Hms!#OU$!5JD$9Q@D!%Tu,?j!s3,f1O6g05F!'e+$!#6S0!wt%K!z>1!yP'Q!$Ak%j!$Ak&DtO2g05Gn!#7H3!#6x$uQDg!sq$fL!ss,!#e@X!~Z%!#e@3!#5=&!tC$!#e@4!#5a$!sE%l!#e@35!wt$o!#e@55!%A;$!s_%o!#e@'o!#e@<50!#e@<51!#e@<52!#e@?54!#e@~059!#Z>&59!#e@^CfcO3ff!#e@4Dfd!s?3!#e@%Efe!s@'!#e@1FffO3fg!#e@5Gfg!#Yz-!#e-$Hfhf|O5!#7`+QDWp+05IfiO3SDvf!#9F3DvO3f[fWfSO7g05IFSDw!70I$fNp+05JfjO3O1!s9%!#e}%N!#Z6+!sI-O2i3u5HPOSTpB113u!s+$r!s+$!#f&~!#f&ml!#;x&!s%C!#f&~!#f&H!&z$'!#f&469!sF$!}g$66!#f&46:!sK$!sF%7!#f&46;!sK$!#f&66<!sF$!sa%:!~j'6:!#f&<6;!#f&<6<!#f&<6=!#f&?6?!#f&~06D!#f&'D!#f&_Np+01o!vN$22!#f&4Op+020!sE6!#f&%Pp+021!sF-!#f&1Qp!6&C+3!#f&5R!s?&!#3-,Yp+06Sp!0V'&H!#34/!#fH'r!#fJl!'MA-p+06Tp+025O3SDxp+026!#4@3x!#hJ$g!#fj&1_O7!$/?%ACg05JWSDy!#4?-QAEfs!u%mOVSDz!u&1U!tx$O3O1SD{O1Q!tN+Dz!sE3|O1SD}O!#}a'!#3,$g05L3SD~Q!se%~Q!sN$E0O3SE!5JY&7wQ4N!s?&2!s1${O1O2Q7wQE2QE2O2SE3O3SE4!'ki$ACQD}!-]z$E1QE4Q59!#4D'E0!'{D'E3O2O4O!#i^$u!s+$!#jH~!#jH~!#jH~!#jH~!#jH~!#jH~!#jHWffip+04ap!#du/Gp!3-@4Op!/%j&>!$UA&!3gz$2p!$UA/]p!4XP'fuft!v3-Af0OMg05MQSE5p,1v!$6|%j!$7-'!s00p+04h!#KB+h!+3,'E6!%wD1!stME6!%wa$!sYM!tI&3Q@Gg05NfSE7!s`1!sG$O3!$We5!6CH$!$We1!6@/+!$Vk0oO!$WeE50!$WeL50O!$We]52O!$We453O!$We754O!$WeE55!$WeL55O!$WeiQ1!+#s@!$l5?!16H$U!',iA!uA$;SE8Q1EQ2df0f!$TG&;SE9f0!yB%5>O1O1!sX$!$S`~!$S`9SE:!xk6=?Q!-i,547O!-0m-!%wI1!sk4!wQ/=nQ=o!-dK649O!%xE;!s+$!&$A13Q7xQ@eO1O2SE;Q3RO2eQ@fQ!$Ua$3\Q=3O2SE<Q2dQE;!t8+O2SE=O2SE>!#D^%2!'aO,!sY%?!sY&3!#DM$!sM,r!sM0@!sM&2yO!&bW+!$Dh4!22G$EA!-?{$!sY%EA!#EQ$O2!z;B!,Q3W>!%x=/!%yXAm!{#0!{%CQ1!#b^$dQB~Q>B!uG%>Cf0!}A&!5K5$!w2+!{3&SE!$tN&1eQ63!&$F$EC!vf&DQE=O2eQE>eO3O=QE:!&/::!'1h345O3SEE!zI=!&/OD!'1h647O4SEF!zLHBxeg05P:SEG!z9-MO2SEH!vF$w!z9-!yd0!z3+!sS$I!sS&!z3%SEJ!z67!sP$K!sP&!z60EA!,z-$!sA%!yv'SELO2Q@fQEJQEL!z&v!#5V$!-hU'!zWBZQ54!,vy-!z&Jf0Q>!&i>%>mQ:f!z&1!ve&O1SEM!z,'NQEJeO3!ye=!&,>$!yP\!&,>$!y8JC8eQ!y3/!&$y,!y0B!sP-!y,'O!y,6!sM-!y&3!sA-!y&,P!y&&OQEP!y&|!,r<'!sSA!,gS$!y&X?!0ka$Q?:!y&0Q!xu'QEO!xr&g05PTSEQp,1vQDtQDtp!#f8$O5eQ!s=&2QQ4<QDuO1!$N^$4<QDgO1!#CD%!sQ$f0O<O=!$Qb&pB013ui3v4Hms!#Mn$vf1!5Xw$1!+Tv$10!5]t1!s+$0!sL'!5YY$!sL%12P!sL11!sLH2!sL?212HpB213ri3w2Q!#On$w!s+$s!s+$o!s+$p!s+$!sV$31i3x5Hput'!s5$x!s+$n!s+$qi3y2r!s>%yi3z2M3!s2$zi3{2M2!s2${i3|2M!t7%|!s+$!#kx%i3}4__rc!s:$}!vK$ti3~4Hinv!s4$~!vY+1!vY9i404Hfr1pB0140!sTE13HR!sS%1!sSE22!sR&!vnDi434HsokpB2143i443Hfb!s3$4i453Hv!s3%5i465Hpin!w/$46i474Hsc!sk$47i483Hs!v'$4!1{y$M!$#7R2!#x?%1!#{s+!#x-0!2|Q$p+043!#lY$1Q!2|V2Q!63N%!2|W75!2|W-4!2|W-3!s[$SERO3!2|X@5!#Yk/44QERO3SES!2|XTe!s/$K!s+$L!s+$M!s+$Np+03if0p!3B1'f3f4O:i492R!xL$4!+^Y$45Q6|O1g05Q`!u~$sQ!3-&$i!uC&TO1SEUQ5;g05R<SEVQ!,gu$!s:$O3!s4'TQ<m!$r&%RUp-0QEV!$w=$g05S7f0f!u''!2kT%g05SU!sc&!tB+!#sj$SEWO1SEX!t-0W!t-$f0O7i4:5lemma!u<$:g05TKQET!#hp+^!s}'t!zr%!s`$!3@3+2f1O3O1SEY!#N+%!s@+1f0!3=d$!se'!+cO$<mO3!sQ%SEZQEY!sF,!+d:$!sF,g05Tl!tC%!+c;8!ux/!t}&EZpB1!s;$112P!wx%j!6Co%!#3%$!/V^$!tB$5;QEU!'VH$!s4%5:!|-S0!|-%3o!|-;!{z$!zV$!#ef$3o!|--f3!{x63!{x/2!{x/1p+03nO2SE[!{zC3!$L2,E\!sp%!s\%!{zS!s-$J!#bJ%!399$jQ3RO2Q1MO3SE]f!'4n+p!36T&3!s93!'-b&!s;0!3,8+!s=,l!s}&^p+03gQE^!34|/5\!3'fV4!#3#03!vm&!%O6%!3,o741!34>-!4`7%1SE_O!$~C,6~!#W&$6~!-9>&45Q1OO!#ep&2nf4!vI,!{}&5!s3$!z^$=pB1149!s2$KSE`!s/$L!#sd&012O!30FP!xW'!yD&!uU?0!uU%75O3Q77Q45Q73!u-+7!9/'$Q7!1J6$=!#57$p!#5r4+03!$'6$3hf7f8f4f2O!&Hd$!6C@0!xG&!xs5l!xs1!sU-m!sU7m!sU,!s;,n!t{$f0!s80!sb+4!6MX/!yYS!36w&!vp%4!vp?3!vp%!y8$!x97SE!'9M&!t[+!{O$b!t]KESO5SEc!tI0!2`T$2!ug+!&P&$Ed!$lC&!zf%Ed!zf%Ed!zf-Eb!x^+E!':~$!3Pb%Ed!#5F$!3PO'3W!3Or3!3SX&!uQ$HSEeQ1b!2/X$!3Ou$iQEb!#\j$2!#Dq&!y\@o!#7P%f9f:f6f4!y\1!xF-Q!xF2!6nr%!vz,Q!vz/fQ!vN<Q!vN/g!vN2g!vN&g!vN/f!vN,g!vN0gQ!uv7f!uvk!5{x=I!sF=!3V5%=!u1$]O1SEheQEh!30o&!2v3&!,HV%3m!%2#j!,yS&!%2#9!sE-4I!sU2W!s62[!sV2G!sF2!%2#5!sE/!3Hi$!#6~$!39q'O!%2AHSEiO3SEjQ7DQ<mQ7EQ7l!,u1+SEkQ!35{%5UMSEl!/WZ+@bO3SEmQ<kQ8oQ6UQ6QO3SEnO2SEoQ!2y51ElQEmQ<wO2SEp!sC'oQ7pQ69Q4FQ7FQ7aO1SEqO4SE!36h-EsO3SEtO3SEuO3SEvf!#BW+Q7tQEi!36t'Ei!36t-O1!2{x,lQEiQEk!36v+EjQEoQEu!{q'!6x`-3!7,v03!7,v02!0;<%!s=%G!sV1!s5'!+yN/!t{&2!5ev%40O!/v-&!7,x%!#5i%!#89&Q!5Jm&41O!$tI&1!sP%!s|'!1\A%!sw&!+zs'1!2fI&!#mK$9!6Wt'!sj$!6{/$1^Q:YQ2rO2Q3LQ3PQ3!-Mw,!%JJ$<!uF+!s5'Q!/oP+>!+`+%p!-}d$!62W'!si'!%%N$!+`X$EwQ!1ZF'<O!53i9!2[/+!s5+!%G</!-~q$Ex!sa7>!sa1>O!8Wt3!vh&!'`I%d!s5,!wi2!sU+n!tB$!#6,%y!#5u%y!s}'2}Q36Q3>Q3EQ3[QECQ>F!#33+2xO!2Dv'!#kz4!%K/,!5nP$!%K/1KO!#rH74LO!#rHE4M!%K/MMO!#rH@!#r<-!#`:49fp!,%D$R!z4'!s6$O2Q5j!vd0R!vT&!u00!->:`!&f29!&nKLk!&nK1O7SEz!&g9_!/@d1@bO2O3SE{!&n^0!+{?$UO2SE|O3SE}!&gZM!sf,QO2SE~!&ge`1NQ!&nT$2Of!8_u$QB~O2O2SF0Q!&o6':N!u@$SF1!&h2$!u1$F2!|S&!s8$Q!&h1=f0!{|,!/#%'@!#u:&i4;7__sat6!tu$4;i4<!s7&6!s7$<i4=!s7&7!s7$=i4>!s7&8!s7$>i4?!s7&9!s7$?i4@!s7%7!#[[$@i4A!s7&1!s7$Ai4B!s7&2!s7$Bi4C!s7&!tg$4Ci4D!s7&!vd$4Di4E!s7&!tx%Ei4F!s7&!tx%Fi4G!s7&!tx%Gi4H!s7&!tx%Hi4I!s7&!tx%I!w+,63!w+&3Q2!8qN,!w3%4!w3'!s?-QO2SF5!&kX%SF6eQF6ei4J3CfZpB014Ji4K3CP!#ZI$Ki4L3CI!s3%Li4M2CS!s2$Mi4N3CZP!s3$N!#C0$i4O4Hput!s:$Oi4P7Rhold64!s7$Pi4Q5R!+4e&4Qi4R5R!+3Z&4!$2^$!$4n%i4S5CTOT!tE%Si4T6Cflush!s6$Ti4U3CWB!s3$Ui4V3Csp!s3$Vi4W4Rl!,CK$4Wi4X4Rpt!s4%Xi4Y4Rhv!s4%Yi4Z4Rnx!s4%Zi4[3Rpl!s3$[i4\3Rn!t:%\i4]4Ro!uJ&]i4^4Xmsg!s4$^p+01jf}p!8Im&Fp!8FP&Vp!8N+&Jp+037p+!4|G2!89`%fuftfsf7f6p!4qd43p+02hOH!x\,!#@2%pO2SF7!xg&8!s?,8oO2SF9!xl$!xi+F9!|w%2OQF7!/2&$F:O2!3=f/!#@l$o!#@l/7rQEtQ!3PZ'l!3PZ/WQ!3B{&!3Bs-8HQ!3Bf&3m!%:c%!%R^&3n!#G]ko!#G]@o!#G]1o!#G]1o!#G]1o!#G]1o!#G]@o!#G]1l!#G]YF;!x7&<!3C'-Q!3Bw+Q!3Br+F;!3Br'pB!3Bl3!x+$7r!#Er0pQEs!$4M51O1O2SF=!$4P22!#>y3!s>%3!#>y4SF>!%e:54!/?15F?!%e=;4!#?#4SF@!%e@M6!u?%A!#A:27!#A:98!u?7B!#A=59!u?7C!#A@;9!u?7D!$4eM!#AC$<!#D^$FE!#AF+<!#AF4>!sL&F!u?3G!-em/!#AOWB!#@SC:R!#?RI!/4@&!#?GS!s+$U!u<,C1Q1Nf3!#>p'<v!#>p=!s+$U!1%,$F3!$&Z$!'-b62l!2P]~!2P]@!#7q%!#7[/nO2SFH!/O@%!#7[&H!ub%!#7P9p!~J1!#RM'!#7U/!5'?/!s/+fk!#[V%!#j&+!4$0'!sI'!3aI+!#3G$F=QF>QF?Q!}XDFAQFBQFCQ!{iPFEQ!{$'Q!$=PaV!$=PJ!um+f0!uf%!$-;%!u{'!$=L~!$=L@Q2n!wc,7{O2Q7|!s7/Q!3cb$!3<I17{O2SFI!#Q@$!sB282O2SFJO2Q84Q3MQFI!s+$JQ85Q3MQ3M!3cC%3MO2O3!-h%@!yg4!$k5&!vV'!3by%Q!3^S%!yX~!yX48BQ8CQ8DQ8E!ydI!-gEPYQ!2S\0x!#5'B!ve$^Q4sQ:x!w_%!5T&%!#R52!z91p+03GO!%qF~!%qF?i4!3#5+4!#L4$_i4!3#5+4!#L7$`!3`4$!#D4HF<Q69!#@sDE!#@sAErO4eQ!3\\$Ej!3\\$!s$%!3[P'!sO%!#ak%kQEvO3O4SFKeQFKQ!3\X03mQF;!-Ms$7:QE!#bI'!#b>'!s8+o!sw,!3\s,!s$%SFL!3\y/!s|$QFLO4SFMeQFMQ!3\t03o!%nO$FNQ!3\l53o!%nR$FO!%nR$FP!sG6qO2SFQ!%nU$FR!sG52KO2SFS!%]\$p!#a]%1O3SFT!sS6NO2SFU!%]f4!s_'!%fP$FV!sa6VO2SFW!%]x$!t60X!sS6ZO2SFY!%^2$!sS0Z!sS6_O2SF[!%^G4!tc2\!v<6~O2SF]!#n{$!wV%!#Ak$^!sY%_!0?+$F`O2SFaO2SFbO2SF!wY$dO2SFeO2SFf!3\y$aQ8SQFPQFfp+03]!s4$RQFep+03Y!s4$TQFdp+03H!s4$VQFcp+03D!s4$XQFbp+03@!s4$ZQFap+03<!s4$\QF`p+03;!s4$_Q3Wf7!3\yAFNQ!%yG,3o!%yGk0O!#Mg>!sE-!#g,$!sU-W!s62[!sV2G!sF2!%yG6!sE,F^!#M]Ug!3]15FO!vH&FgQ!3]%4FQ!sD-!3\y3!|F%!sD&!t$5U!sD-!3\W3!{r%!sD&!3\O3!{c%!sD&!3\G3!{T%!sD&!3\23!{7%!sD%!3\2@FheQFheQ8wQFg!y>%8zO3SFieQFiQ8SQ!3UZ$!3U,$!3TX$!3T<7!#P9%jQ2f!s8,!3O;$FkO2SFl!sa$!3S_6!sa&m!sa$Q!sa1nO2SFo!s[0!#n`,SFpQ!3S_'!s[,qO2SFr!t81W!s[-s!#l1+!s[$IO2SFtO2SFu!s[1[!s[-v!#mr+1!#mr%SFwO2SFx!tm1G!s[-yQ!3SR'!tm,zO2SF{!v,$!3R}6!sa&|Q!3R}'!sa,}O2SF~!s[1np+03n!#4e$G0O2SG1Q2fQG0!uO%G2O2SG!xm%SG4O2SG5O2SG6O2SG7O2SG8O2SG9O2SG:O2SG;O2SG<O2SG=O2SG>O2SG?!3S8,!#U~5!3U$$G@!#U~25O!#U~86!#Se5GA!#U~57!#Se5GB!#U~;7!#Se5GC!#U~M!,Y:$GD!#U~2!0OD4!s>%!0OD6GE!#U~5!0OD6GF!#U~;!0OD6GG!#U~S?!y+&HQ!#U~'?!#U~4A!sL&!3O{2GJ!#G>%:JQ!3FE6!11a~!11aHG@QGAQGBQ!xSDGDQGEQGFQ!vdPGHQ!u{,UQ!3>i&!0Hc1N!3>X~!3>XIG?!s/$!3>X,!v:~!v:5!+jm8L!y7~!y7~!y7[eQ!37\9L!37\~!37\IG>!s/$!37\,!y7~!y7<!37\1M!y7~!y7~!y7[oQ!33y9M!33y~!33yIG=Q!33y1!v:~!v:5!1mB%!31|1H!y7~!y7~!y7[wQ!3-o6!u{~!u{C!y4%FlQG!#Q>$jQFkp+01Y!v<~!v<:!$Y]$!s%;Q1E!s%B!1Ga1;d!1jx&!3-v'l!4nr%SGK!1Gz&GL!s^&!s/8!#ac%!#Py&SGM!#an+!1HC,!s+/;7f4!03r,GNf;!1Y%1;!2bx%!s?+;i!1jk'!s+&QQ1Ef;O2SGOf;!st,!s2/O4O4SGPf!tX>e!sb;SGQf2Q;u!sx3SG!#d;C!'7&W!6>p&!6bc$SGSQ!7M5-O6SGT!#du+!tFm;!t61SGUO6SGV!t9C!/cO\G!2{q'GWQ;GO7SGX!t<}!6Aw+!#Jk$!tI'Y!2?S$GZ!tIC!#wdF!t2'2t!x%%[!2AK+!2gH&!t5`!vW&[!srJ!vL:;A!2AV$G\!w5~!w5%!3$;,G]Q;KO7SG^!u,[!2BZ>!s@;U!{[Bl!&y,1O!3/q~!3/q&|!v4-_Q;xO7SG`!tD~!tD%;!tD-aQ;yO7SGb!tDw!3/;-2RO2SGc!tG+d!&gP:FO6SGeO7SGf!tbC!$&@9GU!$D/W!#5N%!8+tH!sS&!&ha$!7_Y&SGg!yV-SGh!u7+;WO8SGi!1U'$SGj!1U6&SGk!1UCy!2GF%i4a5__x1!$wl$!6U\$!&im&B!1kI~!1kI'!s%,FQ1E!:m,$!'Iw+SG!8t-%f2!s?3m!#`Z'f<O2SGnf=O2SGoQ1^QGnf?O2SG!%n&$EQ2Of<f4O2f9!$SZ&!sS%q!sS$q!1VE&GqfE!s0$fGQ1^fHQ1^fIQ2ff=!2Gp7!si$rfKO2SGs!sf$rfMO2SGt!ti&:Kf=O2fOO2SGu!$g4'f=Q!$mh/f=!$gA2f=!4zb1Gv!tT%!1m]VSGw!sMD!$1U0!2HtQ4a!$23$!s+$!1n8`!32,6G!$V|%SGx!#gq+E!#gq&Gy!s;$np+04B!#_w%z!s-&{QGz!sV-!#g;$!}f$!t#+!1Q3N!t1%!#kk$EO1fGfIfMp!9la&ip+021p!8Vi%!5c6$Kp!1o,/!tD$>OR!}m$!#Qj~!#Qj@AQG;!s/$!32[,!#^4~!#^4;!32[0J!#Qj~!#Qj~!#QjV!#6$`!#NT4t!2de0HO2!#Nn+<4!#wy%!#NY$|!#NG&!s/7!#NY1!#NVC!#M&'<!#M&,!#Nh,!s>0<!#NX@<O2!sU/SG}f6!#NX0!#NU=GO!t92!s2,!3Vy-G~!tT+!s+%!#PM&<Q;3O4SH0!sF+!s@'7!33lM!#N0D!#M?[GW!#KG$H1!sg[Y!1o-^!#@|@!2gO$;!#AQH;Q!2g|P<!#L-[B!1q2_F!1q20!sdRQ!vhX!06s';oO!1ulH;pQ;U!#KVH!#JZD!#I^D!#HDD!#FU,!33t6!#FL~pB014ai4b5__x12!s5$!5C{$!#FRT!#7Ga!#CN$;!#F31H2Q!#F6$Gqf>O2SH3!s3&!2fI%2df<f=O2Q2df=f9O2O2Q!#E{'D!#E{'!23#$f!,?U$fQ2Of8!s\%m!sI+I!#F'%GsQGtQGuQ!#Dq'0!#DqT!#Dn~!#Dn&4b!s8$!3Ou`B!23}%GxQGyQ!#D/2!$,#$!s0$I!#D9>K!#D9J!#@L%!#D81Up+01a!#D80J!#D8~!#D8ZFoQG:!s/$mQFnp+01Q!#hn~!#hnx!#gc3!#f<3GQ!#>A-!#g_6u!#=t~!#=t0!#cAD!#b@hUQ;k!#b0%E!#a<I!#<VD!#a?D!#`C~!#`CTE!36r0H4!#;n1!#Y_&SH5!#:9~!#:9+!s2$!#YV~!#YV=GlQGmQGoQ!#Xd-4f<!#Xd%!#U|~!#U|dSH6f!2E99!#8:9!#80hQ!#UC8]!#81~!#81orQG9!s/$pQFq!u6$!#81~!#81V!#RQY!#RH%JO2Q!#yn+H7!sM&!s/8!#R;[7!#R;;H0!#R68G}!#Q9-!#Qr/!#Q9,!#Q3,!#9y~!#9y1!#PP[<7!#PP^GY!#NL^!#n}@U!#Q6TE!#Q6K!#<]E;k!#wg+E!#vsd!#Q,\G]Q;Q!tJ]U!s@<x!s@<yQ!#<F3!u&R_QGe!sd]a!#s0:GO!wL]!#t-<H!s|0!#qj&O!#R@~!#R@3p!#R7^B012xi4c5__p!#rV%c!#7Hh!#R<$H!%PG+f;O2SH8f@O2SH!7=U+!#RY$:!39l%Q2df5f>!#RS$>f!0RC$!#@/'>f6O2!;ZW$^QH:!2^Z&H!2^Z$1^fJQ1^fKQ1^fLQ2ff>!#q`7!t?$;fN!sc&;fP!tI'Q:Kf>O2fRO!%Ye+f>!#qW1>!#qW3>!5fM1!tH$!3;5e!#BY}!#SgZ!s+$x!sh$c!#Bb@!%G^'E!%G^/!#T6=!sU,!#C+^!#Cr'!#C+$fN!#T90]!#C-FU!}R$!#C-~!#C-@uQG8!s/$sQFt!$D7~!$D7A!$`0'E!%Mv1E!$Xi$!sD,p!:g]%B!$DV~!$DV~!$DVS;~Q!3983!v5$!v31!4LW~!4LWGFxQG7!s/$vQFw!yc~!ycCGy!yS,!}J$!yE~!yE~!yEZ<2Q!36_3!yE&!v3~!v3O!yE&{QG6!s/$yQFz!#P,~!#P,P!#?TA!36h2z!36q,!6:b+SH<!#Og&!s/7!#OyY3!#z8-!#Oy/:Q;h!4-9,;if3Q;fO4SH=!#z^?;1!40D:!#z^/H>!sA/!#z/~!#z/GCO7SH?!#Ow]GO7SH@!#Ozv!#OM$!38N,!36,E;<!vLD!#d0|G_!#O__a!#O_^Gd!3aIG!#x%,!38C4!#Le~!s+$!#LYN!#L5YFQ1Ef9!#w[2A!#w[%H8f<O2SHB!s3&>O2SHC!#L1%;f4O2f@O2QGnQ!$?%$!$>T&n!$>T%!#KS%!sj$DfG!#KS%DfI!#KS-!sD$EfK!#KV-<!#KV1<!#KV3<!$>/1HFQGn!#KF~!#KFN2!2oOZKQGxQ!%p?&!#Jt3!#fsR!#JdBG!#Jd/!#wu?!#J]3!3_T~!3_T?!#fL~!#fLx!#=N'GK!#=8%G!#<~&!s/7!#=8LGN!3wc63O4SHHO4f:Q!#<q/H>!sT78!#e]~!#e]1!#;~C!#;_[;I!#d^G!#d15!#u_-!#7o~!#7oKB!#uW,!#]Ag!#7t$HBQHC!3<F$2df4!$09%!#7S$B!s0+!$0@$fF!$O8,2ff<!#\Q1HD!3oi&HDfL!s0&EfNO2QHF!sW%!#[`q!#74~!#74/!s+$!#[HJ!&%%&!#[&0!#7P9!#[5^!#7O=!#[-CQ!{&$!$MS~!$MS@TQG5Q!3=U1!$MS~!$MS;!3=U0K!$MS~!$MS~!$MS~!$MS4!#:4$<<Q<=!#:%?;5!#9C%!#9l=HH!4X6%!#9g~!#9gr!4/RD!4/3u!$4^I@O!3=^e!3=S$!3/U+;N!#u2b!#NU^a!40x^GdQ!40]/!$Gt8!#=|~!#=|Q!#=jg!#sn$H8!4-R-!$Fc%6f;O!3=}2;!3=J$!#s50;O2SHI!#N`'I!#N`0;O2f!3$^$f:!$G5f!#=d~!#=d5f!3>I6!$5[9!$cn^!#9T%!#=;0!$cc=O!&lm%!s+$!#d5~!#d5:~QG!s/%|QF}p+01]!$FL~!$FL~4vO1Q!%+dD!$Ef~!$EftG[!%$p:!$u;~!$BZhQ!$?e1!$nf,!}09!$m<'!}:aa!#GP8ip+01m!$n&~!$n&iG3Q!1qR$G1QG2!#tx~!#txB{QGzfM!#{5~!#{5~!#{5eGzO2!uz~!uzG!3E^OQ!3EY'0!%jak!6kc,!%ja6!6l:,I!sU2W!s62[!sV2G!sF2!%ja6!sE,G0!%jaTHJ!3Ei$H!3B%%HK!3@^9HJ!3Ei$H!3B%%HL!sO>`O2SHM!sO&M!sO>aO2SH!3B%%HNQ!3Ei8HJ!3Ei$H!3B%%H!3B%:HJ!3Ei$H!3B%%HP!tI>dO2SH!8^I%HQ!sx>eO2SHR!sO&R!sO>fO2SHS!sO&SQ!3Ei8HJ!3Ei$HT!sO&T!3Ei9HJ!3Ei$HU!sO&U!tI>iO2SHV!sO&V!ul>jO2SHW!sO&W!sx>kO2SHX!sO&X!uC'!3EdAHYeQHYeQ<RQHJQ!1L`$!1V<~!1V<;!1M}+kQ9IO4SHZ!1N$ASH[O2SH\eQH\Q<eQ!3Bb'!6a:~!6a:~!6a:6!s6&np+03o!&ERX!3B|$H]eQH]Q8S!3=<+1!vN&!6X4~!6X4~!6X46!vN-40!&HzYH^Q!3@J'Em!3B<$H_O4SH`Q!3@t-1Q!sP0n!sP&aO4SHb!sP><w!sP&cO4SHd!sP5<tO4SHe!t;A5;O4SHfO4SHg!si6xO4SHh!%s|$HiO2SHjO2SHkO2SHl!%sT$!2zv$F!72X$!#?~%!%s\-!%?R$Hm!%s\2!&HC4!s>%!&HC6Hn!%s\5!&HC6Ho!%qC/!6Gv/!sF$p!#A^A!%sM-!0Lu$HqQ5dQ!&g{$1MQEx!tj3r!%s/5>!tj7!6FX0!6D:/!sF$t!#BxM!%rx$!%rR%Hu!sz%!s9$!%rx4C!sL&v!u03w!#Ca%!'U48!5w4~!5w4BSHx!ya&HmQHnQHoQ!x%DHqQHrQHsQ!vgPHuQ!u~'!#S\+!&>>T!2xFJ!&ex$!3?$gF!&>Q$!#\#3!3>x>PO4SHy!t0$!#I$~!#I$=!#?U&!&L:$H^!&Ww$Hz!%Av$H{O2SH|Q!&L@$HzQ@b!3>x+Q=HQH^QEm!31#5H_!1}4-1QH^!1}4+H_O3SH}!1}4$H^QH}!1}44H`eQ8SQHbQHlQ!3>d'F4O2SH~!w4$5!|T%I0!zW~!zW=!zTZ!3>SXE|O3SI!2,`&SI2!zeISI3!z_'!xT,f!&h#%I4O2SI5!zl5SI6!%sY4!4dg~!4dgASI7!#4%~!#4%un!xSI!xM,!&r&%!2f{+I8!#47YrQ!&r1&6Q!0h1&I9!#4A>!%v43OO4SI:!t:$!#4A~!#4AN8oO2SI;!zw&<O!&YX&I;!u],O2SI=!#4A'n!#4A6a!#4A=aO3SI>!#4A'I>!#4A5b!#4A$dQHkQ8SQ=NQ>L!zY~!zY:!'eJ9!&2V~!&2VBSI?!}Y~!}Yw!0sy+>S!|yZhQ>V!|g>!&--4NO4SI@!t$$!|g~!|gQnO2SIA!-mS$IB!|g,A!2[5-SIC!|g'<w!|g7c!|g>cO3SID!|g,D!|g6d!|g%eQHj!|g$aQ!2|U71Q!3GX/IE!#LN'!}5~!}55hQ!3Cm6!4pM~!4pMB!3Cm$IEQ=k!2Un+1!3BP%!#I0~!#I0:!'yE$Q!#FX~!#FX@Q!3=?$!3<g$Rf1Q!38q-!2TU~!#Or+D!#<l%F!#Or+D!#Or4F!|r&!#Oo/I!&ri3!s%%!#5?3!$4B,!$Fd&2Q5p!$4@,!s='4!s6:!$5#'4!$^08!s$%SIH!#6QB!35a,!sH:!&$T\<zO2SII!&$O2IJ!tAwGc!t64K!$1YY!#IZEII!#{u&!%#w96O6O7SIL!#:O+@!#|;_U!yk3>DQ1R!$X]+IMQI!31}'Mf6O2f7O2SI!'u5'eQ1ef4!6kJ,IOf5O2Q2ff5Q2OQIOQ!38#3!$/|NU!$tU%!|,$G!|S&!'>f$SIQQIP!s>%!38d/fLfNfRO!6hb$!#3u~!#3u9!s+$!2RD>!#SI-!38]C1Q1dQH{O1Q!38H:!#aC$!38H,!38:-!sC$!38+&!s1%!#<a4e!#<a$gQHiQ!2p'$H~QI0!$5_'!'NI$2SIR!tl8F4O1SIS!#<|-T!#<|~!#<|:!#D0[!}h:!37h=m!3]VII2QI8!2o\Q!36w+qf!'Ji'I5QI9!#\>6!#Nu$!#TM~!#TMMQ8SQIRQIT!wK4!#9:%!&~6HE|Q54QE~!$2['!vZ9QIR!2oh41QF4Q4FQ!#V#~!#V#~!#V#HI1!/9V$IU!#c8[SIV!#V&4QI4!3\JEIWQ!#Uk~!#Uk@Q!3Ym-F4!2kN1F4!3Yc$IXO2!2kN$Q!2kN-F4!2kN$IY!sY$yQIXO2SIZ!|s&!s<'!so%!3YQ'I[Q84QIYQIZ!sJ3=}O2SI\!2kN$IY!2kNKIXQI\!2kNbF4QF!+VA$EQF4!3X]7QI[!#Fg~!#Fg,IFQ!#F%J!#DoD!#AzVI!2tB$!2kWNIUO!%IPJ!#E6D!#DHD!#C?,!uW:!34HI!6'a+!#D,p!|3%2Of0!#_E%]f!#xV$!2mt$I]!#Us%^O2O2Q!#DL$!#D;&f4f5O2SI_!#D'&f4Q2x!#D&a!#Cj1r!#Cj~!#CjlI=!s+$!#Ad8I<!2nm+Q!'NX$1!#C_=En!2nm5Hf!#Y[=fO3SI`!#Y[+!3z`5Hg!#Cx$h!$BQ%!3TZ$!37+41Q!3TG/Ia!#Y[~!#Y[;>TQ!3PW6N!#@v~!#@vD>NQIaQ!3O<-1!3O<%!#d/~!#d/:!/U$%!#b1~!#b1@!3%U%!3Id$Pf1Q!3F$-!#9r~!#9rs!3Dn,!#8Z~!#8Z+>k!#Tsqn!#7A/!#78/!0_V&!#78jl!#78~!#78mC!#57:1dQIBO1Q!3E,:!#Sd$!3E,,!3Dw-!#Sd$t!#Sd+!3Di5Hh!2~Y0O4Q!2~V'!$7X$IQ?>QH_!s/'a!s/'!-'A$!2~T,Hf!s8'xQ!2~L-O3SIbO4SIceQIcQ!2~I-5VUSIdQ7RQ!2~I$<mQ!2~I+IeQ5!2~I'Q?F!s40EQEqO1Q?G!t-%fQ8zQH[QIbp+04!$>?&!$>H^!4lS~!4lSH!$>H-1!$>HKSIg!2~^52Q2:Q!2~Y2!9kg1!s%-6!2~h1!s$,SIhO1SIiQ!2z-'!+&w&8!2~r6!2~j'!2~b'!2~Z'!2~R'!2~J=!2~8'E!t$'!2~''8oQ!2zwAIjQ!2zQ5qO4!s=-oQ6U!2z:&P!v31!9p/068!v+9kO!2{39l!2{-3IlQ!2z~~!2z~DHZQ!2qnGEm!s/'n!s/&!2qe+s!sA6!2qw0Im!ss,?]!$Cx%!s|%<w!vJ&!s=1EnO4Q?^!s[$I!tJ$!2qwD9!2qw&EqO4Q?bO3O9SInQFLQ59Q!2qZ3!s@$O4SIoO!2qZ%Q!2qU$!#4+%;QIeQIfQ!2qP'H[Q!2qK$IgO2QIb!2qK/Io!2qK%!2q8<!2Wn+!4jo~!4jo~!4jo6!#4A-2!#4AK!$Kc0IpQ?nQInO1SIq!2cq,!#;B$?qf0Q?rQ?sQIqO2!2q#&IrQ1FQ!2d6-6!2M1A3QIpQIn!2@;64!#5k%3!,J$0!2d6&IpQ?y!to&sO!28M%Ip!sX%?|!s@&tO!2kS6O!2pW9!4mQ~!4mQ~!4mQ6!xs/3!xs[uQ!xk0!xN57!xNB4QIu!xN:!<5E%44!xN:uQ!xF-u!ss&!x>9!+UKG@1!+U45;p+04:p+04!,@f$47!+U#5;!+U#-:!+U#-!u7$6O!2pM[!2~1~!2~1~!2~16!z//5!z/[v!z/4!2}83!ys,6QIv!ys/!2|q5Iv!y\/v!s\&!y\3!wZ0!2|<~!2|<~!2|<6!wZ/6!wZ[wQIq!2pV,!~c+@5Q!2|JAIw!we/!2|0,!2pA&Iw!we/w!s\&!we1!+``R<!#3^%;!,]N$Ix!~U6?p+!2|,&!~U%;!~U6?!~U/>!~U/=p+04:O!2p=U!2{v~!2{v~!2{v6!ys/8!ysYQIq!2pW,!yp,8Q!2w3A!vl%!2zw~!2zw~!2zw6!vl/9!}a[y!|~0!,q<+!2pE&Iy!|~/y!vj%!|~3!wS3!2p<&>!#>&A;!w\&<!w\l=!w\A=!w\2=!w\2=!w\2=!w\2=!w\A=!w\2:!w\[z!w\/I!#:C+!2pV&Iz!w\/z!vj%!w\0!#5ZR@!#5Z%!-/_$SI{!#5Z5Cp+!2~z&!#5Z$?!#5Z5C!#5Z-B!#5Z-Ap+04>!#5ZN!yj/>Q!2{[?!2vw~!2vw~!2vw>!s6%Ey!yWV|!~50!2w/+!2p9&I|!yW/|!v`%!yW1!v|/?!v|&@!v|lA!v|AA!v|2A!v|2A!v|2A!v|2A!v|A!sE,FF!v|V}!}U0{!v|+!2pI&I}!v|/}!v`%!v|-!}SSD!}S&C!}S&~!}S6!um$Fp+04E!}S%C!}S6G!}S/F!}S/Ep+0!5,e$!2pER!2zJ~!2zJ~!2zJ>!s6&np!{Z$!#@7Yn!2v\6!2pE0!2yq~!2yq~!2yq6!s6%GI!|^UJ0!|=-J0p!yc$!|=0!|w%~!vd+=Q1dQIhO1SJ1!,}{/CQ=dQ!2pK$GzO2O3QIS!s6&IkO2SJ2!2p[-6MO2SJ3!t7+SJ4!2pH1!tB3!x$+D!x$lE!x$AE!x$2E!x$2E!x$2E!x$2E!x$A!sE,Gz!x$V5QIi!x$+5!wH%Il!x$3!#4y,!;k'%4!-?o1>Q!x72D!x7,Hv!x7'!x+'!wy-!#>O$!2p]$J4!-0[4Ih!-0[$J6QJ!+=z&IhO!-0[0J6!-0['J1O!-0[/J7!#?g%!su-!-0[%Ih!-0[$J1O3SJ8!-,{%J1Q!-,{'!2vv,!2mO2F!uV,!#3m$E!$c0&J9!uc>!2ma%J6!-,y,!2}',?QJ6!t50E!t53!$Zq$!vo>Q6eQ8GQJ9Q8G!t/'!2uE+A!t/3GQ=df0!st<i4d1!+\~$df0!tW%!z4%2SJ:g05X2!zC&!uD,!vR-!t;3!vS$J:!u2=!#:j$!|6$FO2Q1!#;1&K!#;1%1!#;N%M!#;N$10!t#&J!vE+!sf$!v=$!2pI&!t9'!2pi,!tA$1DfXQ!$h^+Qf!<of'!s2%!+pf0!2ot0Rp+04Q!0^h$NQ3Q!tJ,MO2SJ;Q!2o|+!sQ%p!-U$&!s['p!wB$!-2A&f6!tJ$!/G=%G!s51I!s5,!2ow'Q!s8/=!s801EQ!2or$!s80Z!s84[!s84\!s84]!s84^!s834!sn5_!s84`!s8+!2oO&!2nx1J;O2Q4FO3Q@gQ!2nO6!w8'O3f3O3g05YD!wW/!2s}$f7f4Q6wf0f1O9!sf1Sf6f7!sc%Q!2o/0Tf7f8f6f4Q1jQJ3f0Q@jQ!2iq:J3O2O1SJ<O2SJ=!2iq1J=!1h#,2Q@tf!$91+!2il%T!1h$+4S!2il0!tV$O3f4!2iiP]!$:-/!1g}h_!,d^I!2fx4T!zV-!2fx$!s8/!,JT$!s807!s8+!2fx/6!v'&3O3Q!0ie07f8f9O3SJ>Q@Ef6!~=+=MQJ!sR0J>f6QF4QJ2Q!0i]0!2mu%!|V&!0i]1<Q:>QI3Q!%,X6_!w1W!sw%VQIW!%$y7a!,hiOF4!zI-2O2O1O2SJ!+1C%J@e!uB61!$:-7!+_nD!+yCa!0aV$!+xlOE}Q5_!+xa`!+xG'=iQ!+x2+QF!0h&$!+x3Op!8SU-!x_6!0aV'!+u5&J?!0gf?!0pI$!2tKZ!$BG%!2qmB!s+$!0pI,!#4V$!%CY%JB!0gf6B}Q!0je<P!uwA!0jW$JA!0dG4J>f4O3g05Z[!}%$!#=V%!+Du$EQ@Y!#=o%!s?%SJCO1!#:T%UO!+EG,EQ@ZQ!sC%Z!sC7[!sC&[!sC7\!sC&\!sC3@XQ49!sC%!#<<$!sC3=!sC&=!s}7]!s}&]!sC7^!sC&^!sC7_!sC&_!sC7`!sC&`!sC-!s@$4!u[&6w!#tk&!s$1!vt6V!vt&D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt5D!vt+V!vt2D!vt<!#[#RX!#M+%!?/07p!0k;'p!0kb,!#Z|-f=f>!-lKN!x\1X!x\$!xY+X!xY4!sM%Y!y'&E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf5E!xf+Y!xf2E!xf=!vU5Z!vU&F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU5F!vU+Z!vU2F!vU:!|;S\!|;&[!|;;!ti$!/<]/!|;0AfBfC!|;S!x='\!|;+!x:$\!x:4!sM%]!xd&G!xG+]!xG5G!xG+]!xG5G!xG+]!xG5G!xG+]!xG5G!xG+]!xG5G!xG+]!xG5G!xG+]!xG5G!xG+]!xG2G!xG;!v65^!v6&H!v6+^!v65H!v6+^!v65H!v6+^!v65H!v6+^!v65H!v6+^!v65H!v6+^!v65H!v6+^!v65H!v6+^!v62H!v68!{US`!{U&_!{U;!-yC$p+04!/4z$4_!{U0EfFfG!{US!wv'`!{U+!ws$`!ws4!sM%a!xE&I!x$+a!x$5I!x$+a!x$5I!x$+a!x$5I!x$+a!x$5I!x$+a!x$5I!x$+a!x$5I!x$+a!x$2I!x$9!uo5b!uo&J!uo+b!uo5J!uo+b!uo5J!uo+b!uo5J!uo+b!uo5J!uo+b!uo5J!uo+b!uo5J!uo+b!uo2J!uo6!zoSd!zo&c!zo;!-|f$p+04!0y>$4c!zo0IfJfK!zoS!wW'd!zo+!wT$d!wT4!sM%e!w~&K!wa+e!wa5K!wa+e!wa5K!wa+e!wa5K!wa+e!wa5K!wa+e!wa5K!wa+e!wa2K!wa7!uP5f!uP&L!uP+f!uP5L!uP+f!uP5L!uP+f!uP5L!uP+f!uP5L!uP+f!uP5L!uP+f!uP2L!uP4!z1Sh!z1&g!z1;!-p6+i!z1%g!z10MfNfO!z1O!w8/h!z1'!w5%h!w54!sM%i!w_&M!wB+i!wB5M!wB+i!wB5M!wB+i!wB5M!wB+i!wB5M!wB+i!wB2M!wB5!u15j!u1&N!u1+j!u15N!u1+j!u15N!u1+j!u15N!u1+j!u15N!u1+j!u12N!u12!yKB!/&O+!/&;'!xp-QfRfS!xpS!v>'l!xp+!v;$l!v;4!sM%m!ve&O!vH+m!vH5O!vH+m!vH5O!vH+m!vH5O!vH+m!vH2O!vH3!tj5n!tj&P!tj+n!tj5P!tj+n!tj5P!tj+n!tj5P!tj+n!tj2P!tj0!~WR5!-&'%4!-&':53p+052p+05!-&'$4o!xe0UfVfW!#9bR!vR&50!#9b']!-Vr&!vO1!sM%1!vy&Q!v\'51!v\5Q!v\'!sC4`!sC&`!sC-!v\+Q!v\1!tK5!-+<$SJR!tK+2!tK5R!tK+2!tK5R!tK+2!tK2R!tK-!x#S!$_R%53!x#;7p+056p+055!x#$5!--w/fYfZf[!x#S!v3'4!x#+!v0$4!v04!sM%!:6C$SJS!v=+5!v=5S!v=+5!v=2S!v=/!t+56!t+&T!t++6!t+5T!t++6!t+2T!t++!wAS!$rZ%57!wA;;p+05:p+05!$]9$5!$]9/f]f^f_!wAS!ul'8!wA+!ui$8!ui4!sM%9!v;&U!uv+9!uv2U!uv,!se5!$^q$SJV!se+:!se2V!se&!v[S!$UB%5;!v[;?p+05>p+05!$U?$5!$U?/fafbfcO3SJW!v^Q!uP'<!v^+!uM$<!uM1!sJ%=!sJ'!uW$!1O~'!ti/!tV%p!#5r%!?<s%!#}$&K!sS$!#}:-N!s84V!s8,!%LcB!%\pV!:/b$!0o=L6M!0o=B4SQ!0o8,4S!0o8-!uB$Q4SO2SJXO1SJYO1e!u`&CkQJYQJY!}|$!us&Z!xM%1O!,r@01!&pM&5O!s/-PO3!&pX-!%M%C!#v+:W!#vFW!,Os%!=YPI!sS$!+SJ/!%CAB!sv@!0UN%U!tKL!+[G0!#w`A!xf$!:4N&4Y!%C:+3!0:9,!#wM$!2S$$=p+059O2!#tA4!sk+!0Uz'!sS%:!$'4$Z!t$$QJZ!0U|&!,V:%6!:0o$!$1z$!'9T$f!=-0'!-$x$!ty$!:8bD!v|WG!67S$!+XP$pO2SJ[!w/HJ[!s^,4!8JS+O!0Y_B!-5?'!32v%1p!uZ&!2or+!sN06w!sN%6w!sN&e!#4Q+!$cc$!=HS$!|d'^!#3Y+!&BQ35!=G@$!&BN05!=n^%!&BN25!='[%!%80-!&BK45C!-sVM!6#12!-sVPE!u31!s;%F!u34!s>%G!u3B!sL%H!-sVMH!u37!%r%P5K!$L4$!%q~&5KO!%q~25!:49&!u00!%[h-!{k[S!#96[!0LK3!0L0[!sw&!0Kkm6M!0Kk66M!0KkN5S!$18$\Q!0Hj&5SO!0Kk-!s@3!0Kk~!0KkP4SQ!0Kf5!~F%SJ]!u,,@O!0Kf74SQ!0Ka&!sT3!0Ka54S!sF&?O!0Ka&JYQ4`QJ!0Kr$!0Ka+JWO2g05\!#Cy%,1vfbfcfdfvf_p,1Cf[!08H-5!@G{%!0Dx$oQ1_fv!s8$fn!0E#D!s/&!0F~&!=Kp$bO3SJ^!sB4\!sB+_Q!0EW$O3O3SJ`O2O2SJa!0:125=!0EU$!0E?$k!tg&k!tg%!0EF0!sj'b!sj%!#:Hu!-0C%dO2SJcQ!:AGP!&CJ&Jc!0V>+6=O1SJdO2O3!#:[J6d!:If$2dQ6!6p2$dQ!sh$!#:^44R!$IT$2dQ4SQ2OQ4R!sQ$SJeO!0;$&!sM%!#Dk'@!sX$O1SJf!s_%JfQ!sT&O<!#K%+!#Jo2fw!/[Y$g05]BO2SJgf`!$R600!sG+^PSJhQ1G!?}I%2!sP&!#MT+@Q1_f0!yI&4]!$Pv&8Q4]!?|]$JiO2Q1!#=6$!?{L&O1SJjO3!%5~1!z;/<v!sp,<v!$Qh$!z[3tO1SJk!sN,Jk!sN/Ji!zp,!-`Z%1!%1J+fy!$rC-i4e2rgpB114!v]$i4f2R2pB014fO2!vh>xQJgfa!v[8Q!vV%d!vV&a!vVDO3SJlO2QJjO3SJm!v;C!v/2!v#$!us,l!us+SJn!%9m&Jo!uy0z!$u>2!us%!um%!#QXR!4];%5A!#QX:Ep+05Dp+05C!#QX$A!#QX/gfhfiO!%2}P!wR1zQJg!@-H'!wR8f!wR&c!wR-!w/%!v82|!v89!tB5{QJgfd!tB11!tB0!?dV%!sK&!xn21Q!x`+!tT0@5Q1_f}!tT7!w^S!4Wq%5E!w^;Ip+05Hp+05!?jb$5E!w^0kflfm!w^L!v<1}QJgff!v<13!v<0!?d^$2!sK&!v<24!v<;!4s<%1A!v?8!si/5!si;!$~&%1B!si5!w$S!4MJ%5!4MJ$SJp!w'6Mp+05Lp+05KO3SJq!sV%!w-/ofpfq!}f%r!#Z@K!uZ$7!uZ:1_f:f1O2!u`&E!u`6!/roP5!=:A%5!=:A:5Pp+05Op+05!=:A$5L!uZ0rfsft!ybG!/pl%!t`EL!t`&K!y{1;!/r`;!tl&!uD$O3SJs!sd%!tt/qfrfs!wP%tf;!tw9fl!/r]?5!;Vy%5!/ww1:Q2;fm!tf8!ta%!uJ$O3SJu!sd%!tf/pfqfrO3SJvO3SJwf:fm!ti/!|`&o!#<L$xQ!/rj'Jp!tN+!/|?%QJxO2f!/mP$SJy!tY,!zW'Jrf9flQJxO7Q!/rg$!sk,p+01DQJg!sf&QJy!/nl%!/qL>5L!#XZ$!wn1p+01F!$ja15K!$c[-5J!$jc?012JQJ7QJ8!tL&J6!tL8M!/qY$!zw&SJz!tP/G!$iZ05L!tO0K!tO7SJ{!tR1!/qfD5N!ux%M!ux4H!$gV15M!tO0L!uxDfu!/qs0!uU2QJ6Q!t~+!#EK$!/qn'J1!/qn:5O6!/pL&F!-hd$5!@5O$!4DfS!:y'05O!#^$%N!-mz3!/p|/!#3M0O!/p|2!#3q%!sE%!td$!/p|0Q!sJ$O!/p|5R!sE$!s_%P!0L<'P!$c9-!/p|1Q!/p|=R!/p|=S!/p|@U!/p|~05!=%S'5ZO1!#rm%!/p|@!wG,!z7$cp!@$/$!}\$O3!/q=1!#l'$J!sE6!49R$4S!x]$!?yp$K!sM-!2&l,fI!sM+Kp!?zK+G!x=/Q1WfJ!sM+Lp!+0g$O2!|o41`QJg!tg$!#6r0U!#?W-Q1WfK!#ML%O1!sz%I!#76&!#U8'!sN%L!sN'3pB113v!s+$!/pw=!/pq~!/pqK5M!#:4&!s%C!/pqv!#30%6U!#30WQAH!#31/6!1P^%6Y!#31;!/qG%!sL%!yT$6WO!/qG4[!sK$!sF%XO!/qG4\!sK$O!/qG6]!sF$!sa%[!/qG'!2C<0!/qG0\!/qG=]!/qG=^!/qG@`!/qG~06!3MM'6!??2+!/qG@!wK-zp+06np+02!;dS$2Q!~o0A{p!=MM&U!sF7!33h$!~B&2Up!=E1+Q!#381QBr!sN+Vp+02!4Ve$2R!#391QC`!sN+Wp+02X!#3:72k!#3:$!=Fk'!#3T+a!#3=1QCc!#3>0!sZ&O!6oI&!sL%DX!sL'2pB013!/B'$!/lx=!/lr~!/lr~!/lr~!/lr~!/lr~!/lr~!/lr/5!s'$Cp+05Bp+05Ap+05@p!/is&3p+!/<9&p+!;Ik-_p+03[p+03Wp+03Sp+03Cp!0Xg33<p!@,q'!/x5'=f5OL!#;j-foO1!/+J'4SQ1E!#Je'!#Ml%Jtf;fnQJhf0O1O!9Y@$3Q!-B/%EQJhQ4SO1!|q&3eQJvO1SJ|O1SJ}O1SJ~O3Q1^g05_!#jC%vf:fmO4SK0Q1^Q!0/o$JuO1QJ|O2SK1!/PJ0J!/PJ-!t&$K2O1SK3p+05JfmO5SK4O2SK5!$&B'J~!'<9$K0QK5!tx$[!tH'!A-m&\!s7-SK6!s:$!tm'O2SK7g05`h!t~+O3SK8O2SK9O2fi!t&$6QK9fh!s1$7QK8f>!15:$b6p,1vf:O2SK!-7x${!sl0;!vU'}Q4SO3SK<!#U?+;!#UZ+!#8N$SK=!u@%!#Ub+!-F7$K>!15`4:!-F4$K?!-F4$K@!sD2J_O2SKA!-F1$KB!sb3qO2SKC!sD&D!sb3^O2SKEQ1!@XG+O1SKFO3SKG!sR2D!ur$H!16B$KI!t63uO2SKJ!16B$KK!sA0yO2SKL!A#<$KMO2SKNO2SKOO2SKPO2SKQO2SKRO!1-K/1E!v1&SQDA!#o+/K!#pm,5=QKSf|Q1cQ!#oV%K>f1!#pu+<mO2SKT!1+,&K@QKR!t43!v|$UQDD!t43!#p:'59QKUf|Q1kQ!#ox%K?f1Q1kQ!t%-BQKQ!t%2!wa%VQDEQ!1?o$KV!%C7-5K!%C7j5L!%C7?!sE-!#K;$L!%C70!s6/[!sV2G!sF2!%C75!sE/np+05I!%\RYKWQC~QIj!vW$O2O1Q1sp+01AQJ_O!1?q&1sO2SKX!1?q'KV!A5g$!wA&sQDEQKX!wJ&F!sq$f0O6i4g1GpB214gQKAf1QJ_!x+/DQKP!y/3!|I$YQDE!y/3qO2QDEp+055QKYf|!1;[2!#v<$!y?%Cf1Q1q!t9/GQKO!y?3!}>$Z!s9$F!12K$KF!#V@&SK[!yU'!:}a&!vG,^!vG&KF!vG&^!vG+KFO2SK\!vG,Z!s{$!tI&KFQK[QK\!vG,^!vG%!vB'Ef1QJ^!u//IQKN!u/2!~s%]!u//D0!u/,^!u/']!u/3D!#RK$1QD0!u/%D:O1Q!1E8,K]!1E8$!t>%D0QK^QD1!t|+D:!t|1Hf1QD:!t|/KQKM!x@3uO2SK_QDF!x@3uO2QDFp+051QK_f|!1?i2!x@/Jf1Q1u!t9'!t02yO2SK`QDG!t03yO2Q!1?{$mQK`f|!1?{2!t0/Lf1Q1y!t0&O!'f'0K:e!uU$;QK=!#9912KO2SKaQ!-WB&5!21F$!#9E22NO2SK!;3E'!#36&!#30'O2SKcO1O3SKd!sa3VO2SKeQ!-W<&!t0'SKf!sP3ZO2SKgQ!-W9&!sP,h!sM0_O2SKiQ!-W36!tZ%!s[%jO2SKkO2SKl!#8u3!um%m!zB/!ux+M!tD%!zN'n!w\22KO2QKnp+04dQKmf|!1@^2!w\/af1!sE4n!sE+8SQKdQKl!tk3!w3$o!tk3!w>4M!ub'!ty'p!ty3NO2QKpp+04`QKof|!1AA2!ty/bf1!sE4!ty1fQKk!ty3!xK$q!ty3W!vf6r!tk3VO2QKrp+04\QKqf|!1A|2!tk/ef1!sE4!tk1hQKj!tk3!yf$s!tk3[!tk6t!tk3ZO2QKtp+04XQKsf|!1B_2!tk/gf1!sE4!tk,!tb2!z{$u!xJ6!{-1!xJ4v!tp3_O2QKvp+04WQKuf|!1CB2!tp/if1!sE4!tp+O!'r2-!#6F$!~n&!#fW%!{|$IO2SKw!~{3!~q7QKwO1SKxO!-Y&1!~b'Q!sm6!~S&!sA-!s>%!~D6!sJ%!t&$!u8&!1Cs-!u1+K2!tzEK3!tr=2!tr=2!trF2!tr5K;eQK<f!x@%:!#7?$8e!wB&8SQK1QK4g05c@p+05N!$2[$!0;&-5L!#6q-!s0,p+05J!#n++!%U[/!w~%yO3SKz!%JB1!t%MKz!%J_%!sYL!tV&3QKyQ!0<[-!sG+!0<[65OO!$H'5!>&8$!$H'4!>#4%!#{E'!$H'8R!$H'MRO!$H'^TO!$H'5UO!$H'8VO!$H'FW!$H'MWO!$H'dZ!$H'1Z!$H'4\!$H';QE8Q!0;p,`O!0;p~!0;pBK{!x$6!0;p9YO!%R,=!sk4!vf/!0;p<[!0;pU!%R,$Ky!#bK$SK|!w1$!0;x&!0;m$K|!t5+O2SK}O2SK~!#g+%!0;\$K|!0;\0!0;K$K|!0-70Kc!0;3'K|QKc!#4T&Q!08V$EDQK}O2eQK~!08@$K{!%UuK4XO!%Uus4Z!vnJJ@!02$0!%QK,!vV,O!02$6!sP-!02$%L0Q!02$4!sM-!vo%SL1!vr,!sD-!vr%SL!s'$3O2QEGQL0QL3Q@fQL1QL!0??v!+ae$!'b='!sSA!'-<$!&zl,!$]}D!u_$f0QI!4%M%I^Q:p!~m&!08;%!vG&!~Z'QL1!02A$!y\7!%Ug+!0>v4WO!%`^Z!0>s<Y!y\KB!y\'!0>`$JA!yT7!0>O$JA!yF+4!s?'K!s?&!}%4!$Ip%JA!}%+SL5!08:$L4QL5QENQL4!0;^'Q!#<\1K!$9U$fmO5eQK4!#>z&!#e{&!$3%%!$2h$!#ec&O7eQ1GfpO!$+G,!#Cx&i4h4Hfr2pB014hi4i4G26'!s4$if1!00u4!&jx$!x}$!#nw$v!sLG4f!sL7!05Y3si4j3K!,E~%ji4k3K!9YM$4k!sf+!07[9i4l2K!t:%l!sREm2K8!sR$m!sREn2K7!sR$n!sREo2K!|9$4o!v4Ci4p2K5!sR$p!sREq2K!/Sy$q!sREr2K3!sR$r!sREs2K!xh%s!sREt2K!w_%t!sR?!/rP$!0:U8p!0:L+z!s+${p!09z+ni4u2c'pB214u!s8$yp!$4D'!$4J&p!0:8,!s+$!0:0C!u$$0!sLH1!sLH2!{0G!;4n$!/6i%5!s+$!#\a$7!s+$8i4v4Hrm!/]'$vQEX!}O,!t3$9f0O1i4w1s!z+$14w01021112H1112Si4x2s!sd%x!$EqQ3!157%3!1/3&!$C72!<=+$mp+03!14~$3j!<R|2!sH-p+03i!<R|F!#C%$L!s+$K!u0$O!x<$!0?z$!${CR3f!u<&e!u<;ip+03hp+03!1^?$3e!u<3!sH-p+03d!u<Hi4y6Fdistb!wo$yi4z5Flen!s5%z!yYCi4{6F!4ou'4{!sVE|5F!4p;&4|!sUE}5F!4lz&4}!sUE~4Ffl!#45$!0CcD505F!4r:&5!0CdD513Fin!sS$!0CdD524Fb!4n;$52!sTE35Fjta!w;$53!sUE47Fm16224!sW$4!sWE56Fn!4tA&55!sVE6!xs$!sU%6!sUE76F!/d+'57!sVE83Fsv!sS$8!sS?!#5y&4!/fC$Q!s+$R!sX'0!#:U:595Routp!t/$9!sUC!s{$]!sL+!u&<:3R!xl&:!sSC!sy$[!sLHW!sLHX!sLH\!sLHY!sLHZ!sL?2!v/$;3RI!s3$5;pB2134!s+$!$25/!wBG38!t_H^!whE<4X!<E{%5<!sTE=3X!x>&=!tOG39!zh?!sL+!y2H3;!srH<!sL?!wJ%>4M!ui$215>i5?6Mmap_W!s6$?i5@!s6%P!s6$@i5A!s6%S!s6$Ai5B!s6%Z!s6$Bi5C!s6%f!s6$Ci5D6Mleftc!s6$Di5E5Mou!s5&Ei5F3Mfr!s3$Fi5G3Mzs!s3$Gi5H4Mou!te%Hi5I4Minp!s4$I!y:$=!s+$>!s+$?!s+$@!s+$Ai5J4Mrod!sR$Ji5K3CSb!s3$Ki5L5Csp!#?X$5Li5M3CP!u`%Mi5N3CI!s3%Ni5O3CI!uj%Oi5P3CS!s@%Pi5Q3CS!s@%Qi5R3CS!t^$5Ri5S3CZ!sM%Si5T3CZO!s3$Ti5U3CZ!sM%Ui5V3CZ!v]%Vi5W3Cf!sZ%Wi5X3Cf!t%%Xi5Y3Cf!sZ%Yi5Z3Cf!sZ%!w/$4Ji5[3Co!s`%[i5\3Co!s`%\i5]3Co!s`%]i5^3Co!s`%^i5_3Co!wp%_i5`7Cnofas!w&%`i5a6Chook!wH%a!t6$!s`$4T!s+$U!s+$!#@6$L!s+$M!s+$N!s+$Vi5b4C!y_'bi5c3G2!~#$5ci5d3G18!s3$d!~-Ci5e3G22!sS$e!}9Ef2G!{P$5f!sREg3G!#;5%g!sS=i5h1X!u;$h!s^$!$=j$B!u,Ei2G!t'%i!sREj2G3!sR$j!u+Ek2G!vY%k!sREl3G27!sS$l!sSEm2G!w,%m!v+?n2HR!sL$!4#M$!$AU92Ni5o5Hre!/z#$5oi5p2RI!s2$!$CP$F!sM$Oi5q1!sX$5!+n7${!s+$Fi5r1c!s=$rpB014wo").
Qed.

  (* [comment removed for export] *)
  Definition tpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (25, EVar 40%nat); (19, EVar 41%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))].

  (* [comment removed for export] *)
  Lemma llt_segA : forall s c r R M,
    is_mode s = LENLENS -> is_have s = 19 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> TREG v r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x97c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (ll_after (cv_flush v) s c r) R' M' pc'.
  Proof.
    intros s c r R M Hmode H19 HP HM HRC HX HR.
    destruct (llt_facts_of_pinv v s c r Hmode H19 HP) as (Alens & Awork & Acodes & Blens & Bwork & Bcodes & L7 & RI & CI & Hret0).
    destruct HR as (G2 & G27 & G8 & G3 & G4 & HV & G25). unfold INF_FRAME in G2. pose proof HV as HV0. unfold LVR in HV. destruct HV as (G24 & G9 & G22 & G18).
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI. open_frame Mfr.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    arm_symexP (@nil (Z * expr)) ilS 20%nat (@nil bool)
      [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (EAdd (EVar 33%nat) (ELit 160)); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
      tpins (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x97c))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTA" G end.
    replace (Z_to_le_bytes 8 (cv_S v + 1384)) with (Z_to_le_bytes 8 (codeptr_addr AddrU.d_inflate__fixedtables__lenfix AddrU.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0))) in Hms1 by (cbn [codeptr_addr]; f_equal; lia).
    set (sA := iset_lencode s (CDyn 0)). set (sA2 := iset_distcode sA (CDyn 0)). set (sB := iset_lenbits sA2 7). set (sC := iset_next sB 0).
    set (M1 := wbytes M (zw (cv_S v + 120)) (Z_to_le_bytes 8 (codeptr_addr AddrU.d_inflate__fixedtables__lenfix AddrU.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)))) in *.
    set (M1b := wbytes M1 (zw (cv_S v + 128)) (Z_to_le_bytes 8 (codeptr_addr AddrU.d_inflate__fixedtables__lenfix AddrU.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)))) in *.
    set (M2 := wbytes M1b (zw (cv_S v + 136)) (Z_to_le_bytes 4 7)) in *.
    set (M3 := wbytes M2 (zw (cv_S v + 160)) (Z_to_le_bytes 8 (codeptr_addr AddrU.d_inflate__fixedtables__lenfix AddrU.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)))) in *.
    assert (HM1 : LMEM v (mkW sA c r) M1).
    { apply (LMEM_store_scalar v C s c r _ M 120 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      exact (is6_upd_lencode_h M (cv_S v) _ s (CDyn 0) Msc ltac:(clear - CS; lia) ltac:(clear - CS; unfold is6_SIZE; lia)). }
    assert (HM1b : LMEM v (mkW sA2 c r) M1b).
    { apply (LMEM_store_scalar v C sA c r _ M1 128 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      exact (is6_upd_distcode_h M1 (cv_S v) _ sA (CDyn 0) (lm_sc _ _ _ HM1) ltac:(clear - CS; lia) ltac:(clear - CS; unfold is6_SIZE; lia)). }
    assert (HM2 : LMEM v (mkW sB c r) M2).
    { apply (LMEM_store_scalar v C sA2 c r _ M1b 136 _ HM1b); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_lenbits_h M1b (cv_S v) _ sA2 7 (lm_sc _ _ _ HM1b)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW sC c r) M3).
    { apply (LMEM_store_scalar v C sB c r _ M2 160 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      replace (codeptr_addr AddrU.d_inflate__fixedtables__lenfix AddrU.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)) with (cv_S v + 1384 + 4 * 0) by (cbn [codeptr_addr]; lia).
      apply (is6_upd_next_h M2 (cv_S v) _ sB 0 (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof HM3 as HM3'. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb.
    open_lmem HM3'. unfold mapped in *.
    pose proof (is6_next_h _ _ _ _ Msc) as C144. pose proof (is6_lenbits_h _ _ _ _ Msc) as C120. cbn [w_s] in C144, C120.
    replace (is_next sC) with 0 in C144 by (subst sC sB sA2 sA; destruct s; reflexivity).
    replace (is_lenbits sC) with 7 in C120 by (subst sC sB sA2 sA; destruct s; reflexivity).
    replace (is_lens sC) with (is_lens s) in Mlens by (subst sC sB sA2 sA; destruct s; reflexivity).
    replace (is_work sC) with (is_work s) in Mwork by (subst sC sB sA2 sA; destruct s; reflexivity).
    replace (is_codes sC) with (is_codes s) in Mcodes by (subst sC sB sA2 sA; destruct s; reflexivity).
    symex_reg HR1 (10%bv : reg) as Q10. symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (13%bv : reg) as Q13.
    symex_reg HR1 (14%bv : reg) as Q14. symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (1%bv : reg) as Q1.
    destruct (ITABLE M3 R1 CODES (cv_S v) 0 19 0 7 (cv_S v + 136) (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x9b0))) (is_lens s) (is_codes s) (is_work s)
                Q10 ltac:(rewrite Q11; f_equal; lia) Q12 Q13 Q14 Q15 ltac:(rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2) Q1
                ltac:(apply ret_ok_lit; [lia | reflexivity]) ltac:(left; reflexivity)
                ltac:(clear - CS; lia) ltac:(clear - CS; lia) ltac:(clear - CS; lia) CoS
                ltac:(unfold ITFR6, IMG6_TOP in *; clear - Csp; lia) ltac:(clear - Csp; lia) ltac:(clear - Csp47; lia)
                ltac:(clear - Csp; replace (cv_sp v - 256) with (cv_sp v + (-16) * 16) by lia; rewrite Z.mod_add by lia; destruct Csp as (_ & _ & E); exact E)
                ltac:(unfold ITFR6; clear - CSb; lia))
      as (R3 & M4 & HmsT & T10 & Tret & T2 & Tfr & Tlens & Tcodes & Twork & Tnext & Tbits & TLt & TLw & TRt & TRw & Tsh & Tg & Tag).
    { intros x Hx. apply Mmap_f. unfold ITFR6 in Hx. clear - Hx. lia. }
    { exact Mmap_S. }
    { exact Mrod. }
    { exact Alens. } { exact Acodes. } { exact Awork. }
    { exact Mlens. } { exact Mcodes. } { exact Mwork. }
    { replace (cv_S v + 1384 + 4 * 0) with (codeptr_addr AddrU.d_inflate__fixedtables__lenfix AddrU.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)) by (cbn [codeptr_addr]; lia). exact C144. } { exact C120. }
    { exact Blens. } { exact Bcodes. } { exact Bwork. }
    { lia. } { lia. } { lia. }
    { intros i Hi. pose proof (L7 i Hi). lia. }
    { intros _. split; [lia|]. split; [reflexivity|]. intros i Hi. pose proof (L7 i Hi). lia. }
    { intros X; discriminate X. }
    { lia. } { lia. } { cbn [it_room]; lia. }
    change (inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)) with (ll_call s) in *.
    assert (Et0 : exists t, t = ll_call s) by (exists (ll_call s); reflexivity).
    destruct Et0 as [t Et]. rewrite <- Et in *.
    assert (IT : inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) = (it_ret t, it_tbl t, it_table t, it_bits t, it_work t))
      by (exact (eq_trans (eq_sym Et) (it_eta t))).
    pose proof (LMEM_itable v C sC c r M3 M4 136 (it_table t) (it_bits t) (it_tbl t) (it_work t) HM3 Hput ltac:(left; reflexivity)
                  (ITF_agree v 136 M3 M4 Tag) Tg Tcodes Twork Tnext Tbits) as HM4.
    subst sC sB sA2 sA. rewrite (ll_S1_alt s t) in HM4.
    assert (HRC4 : RETC v (mkW (ll_S1 s t) c r) M4).
    { apply (RETC_itable v C (mkW s c r) 136 M3 M4); [subst M3 M2 M1b M1; retc_tower C HRC | left; reflexivity | exact (ITF_agree v 136 M3 M4 Tag)]. }
    assert (HX4 : LX v (mkW (ll_S1 s t) c r)).
    { apply (LX_step0 v s c r _ c r HX NH NB); unfold ll_S1; try (destruct s; reflexivity); [destruct s; cbn; cbn in Xlive; exact Xlive | exact Xret | exact Xmsg | destruct s; cbn; cbn in Xbk; bk_side]. }
    assert (HB4 : BREG (ll_S1 s t) c r (it_ret t) R3).
    { unfold BREG, INF_FRAME, LVARS. cbn [w_r].
      repeat match goal with |- _ /\ _ => split end;
        first [ exact T2 | exact T10
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Tfr n eq_refl), (Hfr1 n eq_refl); assumption end
              | match goal with |- ?G => idtac "BREGT LEFT" G end ]. }
    assert (HPI : it_ret t = 0 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (iset_mode (iset_have (ll_S1 s t) 0) CODELENS) c (irset_ret r 0))).
    { intros R0. unfold ll_S1.
      exact (lenlens_codelens_pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(clear - CI0; lia) ltac:(clear - CP0; lia) s c r
               (it_ret t) (it_tbl t) (it_table t) (it_bits t) (it_work t) HP Hmode H19 IT R0). }
    destruct (llt_segB (ll_S1 s t) c r R3 M4 (it_ret t) ltac:(unfold ll_S1; destruct s; exact Hmode) RI0 Hret0 Tret
                HPI HM4 HRC4 HX4 HB4)
      as (R' & M' & pc' & Hms3 & HPOST).
    exists R', M', pc'. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 (addr! AddrU.f_inflate_table)) M3 s6u_rom)); [subst M3 M2 M1b M1; by_run Hms1 | eapply msteps_trans; [exact HmsT | exact Hms3]]. }
    unfold ll_after. cbv zeta. rewrite <- Et. fold (llB_res (cv_flush v) (ll_S1 s t) c r (it_ret t)).
    apply (arm_post_chain v (mkW s c r) (mkW (ll_S1 s t) c r) M M4); [unfold ll_S1; destruct s; split; [reflexivity | split; reflexivity] | | exact HPOST].
    cbn [w_r]. apply (MFRAME_trans v (ir_put r) (ir_put r) (ir_put r) M M3 M4); [| exact (MFRAME_itable v (ir_put r) M3 M4 136 C (proj1 Hput) ltac:(left; reflexivity) Tg (ITF_agree v 136 M3 M4 Tag))].
    subst M3 M2 M1b M1. do 4 (apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    apply MFRAME_refl.
  Qed.
End SegT.
End FXG.
End InflA_Lenlens3.
Export InflA_Lenlens3.
Module InflA_Table1.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import InflA_Cl1.InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import InflA_ClS.InflA_LenlensS.
Import InflA_Lenlens1.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition EREGt (v : icv) (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
  LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
  /\ getr R 14 = zw (cv_I0 v + ir_next r) /\ getr R 12 = zw (ir_have r) /\ getr R 17 = zw (is_have s).
Definition lenlens_core_stmt (v : icv) : Prop :=
  forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> EREGt v s r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x844))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_LENLENS ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.

(* [comment removed for export] *)
Definition ilTB : cfg := ilSx [(addr! (AddrU.f_inflate + 0x488)); (addr! (AddrU.f_inflate + 0x7ec)); (addr! (AddrU.f_inflate + 0x844))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section ArmTABLE.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Definition JS (h0 n0 b0 : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 13 = zw (cv_ZP v) /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 12 = zw (ir_have r) /\ getr R 5 = zw (cv_I0 v + ir_next r) /\ getr R 15 = zw (cv_I0 v + ir_next r)
    /\ getr R 11 = zw (ir_bits r) /\ getr R 17 = zw (ir_bits r)
    /\ getr R 23 = zw h0 /\ getr R 26 = zw (cv_I0 v + n0) /\ getr R 19 = zw b0
    /\ ir_have r + ir_next r = h0 + n0 /\ ir_bits r = b0 + 8 * (ir_next r - n0) /\ 0 <= h0 < 2 ^ 31 /\ 0 <= b0 /\ 0 <= n0.
  (* [comment removed for export] *)
  Definition JE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 13 = zw (cv_ZP v) /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 14 = zw (cv_I0 v + ir_next r) /\ getr R 12 = zw (ir_have r) /\ getr R 11 = zw (ir_bits r).

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac lfixc_close Hfr HR :=
    unfold LFIXc, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "LFIXc LEFT" G end ]
    end.
  Ltac open_js HJ :=
    let X := fresh in pose proof HJ as X; unfold JS in X;
    destruct X as (HF & G13 & G9 & G22 & G12 & G5 & G15 & G11 & G17 & G24 & G25 & G18 & E1 & E2 & Hh0 & Hb0 & Hn00); open_fixc HF.

  (* [comment removed for export] *)
  Definition js_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (12, EVar 36%nat); (5, EAdd (EVar 43%nat) (EVar 44%nat)); (15, EAdd (EVar 43%nat) (EVar 44%nat)); (11, EVar 41%nat); (17, EVar 41%nat);
     (23, EVar 45%nat); (26, EAdd (EVar 43%nat) (EVar 46%nat)); (19, EVar 47%nat)].

  Ltac js_close HR Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00 :=
    let Q12 := fresh in let Q22 := fresh in let Q5 := fresh in let Q15 := fresh in let Q11 := fresh in let Q17 := fresh in let Q14 := fresh in
    symex_reg HR (12%bv : reg) as Q12; symex_reg HR (25%bv : reg) as Q22; symex_reg HR (5%bv : reg) as Q5; symex_reg HR (15%bv : reg) as Q15;
    symex_reg HR (11%bv : reg) as Q11; symex_reg HR (17%bv : reg) as Q17; symex_reg HR (14%bv : reg) as Q14;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold JS, JE, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- LFIXc _ _ => lfixc_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q12; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q22; f_equal; lia
          | rewrite Q5; f_equal; lia
          | rewrite Q15; f_equal; lia
          | rewrite Q11; f_equal; lia
          | rewrite Q17; f_equal; lia
          | rewrite Q14; f_equal; lia
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
          | clear - E1 E2 Hh0 Hb0 Hn00; lia
          | match goal with |- ?G => idtac "JS LEFT" G end ].

  (* [comment removed for export] *)
  Lemma table_step_H : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> JS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 14 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom)
               /\ JS h0 n0 b0 c (pull1 c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HJ RI CI Hb Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP js_pins ilTB 24%nat [true; true; true] (@nil (option expr)) (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTH" G end.
    exists R1. split; [by_run Hms|].
    js_close HR1 Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  (* [comment removed for export] *)
  Lemma table_step_E : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> JS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 14 -> 14 <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom)
               /\ JE c (pull1 c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HJ RI CI Hb Hb8 Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP js_pins ilTB 24%nat [true; true; false] (@nil (option expr)) (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    js_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  (* [comment removed for export] *)
  Lemma table_dry : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> JS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 14 -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HRC HJ RI CI Hb Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP js_pins ilTB 14%nat [false] [RVal (EVar 48%nat); RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64)] v r
      [h0; n0; b0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTD" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (23%bv : reg) as Q24.
    symex_reg HR1 (11%bv : reg) as Q11.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | rewrite Q26; apply zw_neg_mod
            | rewrite Q11; reflexivity
            | rewrite Q24; f_equal; clear - Hh; lia
            | rewrite Q18; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.
End ArmTABLE.
End FXG.
End InflA_Table1.
Export InflA_Table1.
Module InflA_Table2.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import InflA_Cl1.InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import InflA_ClS.InflA_LenlensS.
Import InflA_Lenlens1.
Import InflA_Table1.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma cdrop14_eq : forall r, 14 <= ir_bits r < 64 -> 0 <= ir_hold r ->
  cdrop (cdrop (cdrop r 5) 5) 4
  = mkIR (ir_next r) (ir_have r) (ir_put r) (ir_left r) (ir_hold r / 2 ^ 14) (ir_bits r - 14) (ir_in r) (ir_out r) (ir_ret r).
Proof.
  intros r Hb Hh. unfold cdrop. destruct r as [nx hv pt lf ho bi i o rt]; cbv beta iota delta [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_bits irset_hold] in *.
  rewrite !Z.shiftr_div_pow2 by lia. rewrite !Zdiv_Zdiv by lia. change (2 ^ 5 * 2 ^ 5 * 2 ^ 4) with (2 ^ 14).
  rewrite (wrap32_id (bi - 5)) by lia. rewrite (wrap32_id (bi - 5 - 5)) by lia. rewrite (wrap32_id (bi - 5 - 5 - 4)) by lia.
  f_equal. lia.
Qed.

(* [comment removed for export] *)
Lemma mod_div_field : forall h a b, 0 <= h -> 0 <= a -> 0 <= b -> h mod 2 ^ (a + b) / 2 ^ a = (h / 2 ^ a) mod 2 ^ b.
Proof.
  intros h a b Hh Ha Hb. apply Z.bits_inj'. intros n Hn.
  rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec n b).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Section Body.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis LCORE : lenlens_core_stmt v.

  Ltac open_je HJ :=
    let X := fresh in pose proof HJ as X; unfold JE, LFIXc, INF_FRAME in X;
    destruct X as ((G2 & G27 & G8 & G1 & G3 & G4) & G13 & G9 & G22 & G14 & G12 & G11).
  (* [comment removed for export] *)
  Definition je_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (14, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat); (11, EVar 41%nat)].

  Lemma table_body : forall s c r r1 R M,
    is_mode s = TABLE -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    NEEDBITS 14 (mkW s c r) = ARun tt (mkW s c r1) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> JE v c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 14 <= ir_bits r1 ->
    let s3 := tb_s s (ir_hold r1) in
    let r4 := cdrop (cdrop (cdrop r1 5) 5) 4 in
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (if (286 <? is_nlen s3) || (30 <? is_ndist s3)
            then ARun tt (mkW (iset_mode s3 BAD) (icset_msg c MSG_too_many_length_or_distance_symbols) r4)
            else arm_LENLENS ivar_16 (cv_flush v) (mkW (iset_mode (iset_have s3 0) LENLENS) c r4)) R' M' pc'.
  Proof.
    intros s c r r1 R M Hmode HP HN HM HRC HX HJ RI CI Hb14. cbv zeta. open_je HJ.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_frame Mfr. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (tb_s_fields s (ir_hold r1)) as (Fnl & Fnd & Fnc & Fm & Fh & Fsb).
    set (s3 := tb_s s (ir_hold r1)) in *.
    pose proof (cdrop14_eq r1 ltac:(clear - Hb14 Rbits; lia) (proj1 Rhold)) as Er4.
    set (r4 := cdrop (cdrop (cdrop r1 5) 5) 4) in *.
    set (nl := BITSv (ir_hold r1) 5) in *. set (nd := BITSv (Z.shiftr (ir_hold r1) 5) 5) in *. set (nc := BITSv (Z.shiftr (Z.shiftr (ir_hold r1) 5) 5) 4) in *.
    assert (Hnl : 0 <= nl < 32) by (subst nl; apply BITSv_bound; lia).
    assert (Hnd : 0 <= nd < 32) by (subst nd; apply BITSv_bound; lia).
    assert (Hnc : 0 <= nc < 16) by (subst nc; apply BITSv_bound; lia).
    assert (E1 : ir_hold r1 mod 2 ^ 5 = nl) by (subst nl; symmetry; apply BITSv_mod; lia).
    assert (E2 : ir_hold r1 mod 2 ^ 10 / 2 ^ 5 = nd).
    { subst nd. change (2 ^ 10) with (2 ^ (5 + 5)). rewrite mod_div_field by lia. rewrite Z.shiftr_div_pow2 by lia. symmetry. apply BITSv_mod; [apply Z.div_pos; lia | lia]. }
    assert (E3 : ir_hold r1 mod 2 ^ 14 / 2 ^ 10 = nc).
    { subst nc. change (2 ^ 14) with (2 ^ (10 + 4)). rewrite mod_div_field by lia. rewrite !Z.shiftr_div_pow2 by lia. rewrite Zdiv_Zdiv by lia.
      change (2 ^ 5 * 2 ^ 5) with (2 ^ 10). symmetry. apply BITSv_mod; [apply Z.div_pos; lia | lia]. }
    (* [comment removed for export] *)
    set (sA := iset_ncode s (nc + 4)). set (sB := iset_nlen sA (nl + 257)).
    set (M1 := wbytes M (zw (cv_S v + 144)) (Z_to_le_bytes 4 (nc + 4))).
    set (M2 := wbytes M1 (zw (cv_S v + 148)) (Z_to_le_bytes 4 (nl + 257))).
    set (M3 := wbytes M2 (zw (cv_S v + 152)) (Z_to_le_bytes 4 (nd + 1))).
    assert (HM1 : LMEM v (mkW sA c r1) M1).
    { apply (LMEM_store_scalar v C s c r1 _ M 144 _ HM0); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_ncode_h M (cv_S v) _ s (nc + 4) Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW sB c r1) M2).
    { apply (LMEM_store_scalar v C sA c r1 _ M1 148 _ HM1); [lia | cbn; lia | exact Hput | | subst sA; destruct s; reflexivity | subst sA; destruct s; reflexivity | subst sA; destruct s; reflexivity | subst sA; destruct s; reflexivity].
      apply (is6_upd_nlen_h M1 (cv_S v) _ sA (nl + 257) (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW s3 c r1) M3).
    { replace s3 with (iset_ndist sB (nd + 1)) by (subst s3 sB sA; unfold tb_s; destruct s; reflexivity).
      apply (LMEM_store_scalar v C sB c r1 _ M2 152 _ HM2); [lia | cbn; lia | exact Hput | | subst sB sA; destruct s; reflexivity | subst sB sA; destruct s; reflexivity | subst sB sA; destruct s; reflexivity | subst sB sA; destruct s; reflexivity].
      apply (is6_upd_ndist_h M2 (cv_S v) _ sB (nd + 1) (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (MF3 : MFRAME v (ir_put r1) (ir_put r1) M M3).
    { subst M3 M2 M1. do 3 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
      apply MFRAME_refl. }
    (* [comment removed for export] *)
    assert (BADPOST : forall R1 (HR1 : Prop),
      (forall rg, reg_in rg [5%bv; 6%bv; 7%bv; 10%bv; 11%bv; 14%bv; 15%bv; 16%bv; 17%bv; 19%bv; 25%bv; 23%bv; 26%bv] = false -> getr R1 rg = getr R rg) ->
      getr R1 25 = zw (ir_hold r1 / 2 ^ 14) -> getr R1 19 = zw (szwrap 32 (ir_bits r1 + -14)) -> getr R1 26 = zw (cv_I0 v + ir_next r1) -> getr R1 23 = zw (ir_have r1) ->
      getr R1 11 = zw (cv_flush v) -> getr R1 2 = zw (cv_sp v - 256) -> getr R1 8 = zw (cv_S v) ->
      let M' := wbytes (wbytes M3 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_7)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209) in
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_disp) M' s6u_rom) ->
      exists R' M'' pc', msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M'' s6u_rom)
        /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s3 BAD) (icset_msg c MSG_too_many_length_or_distance_symbols) r4)) R' M'' pc').
    { intros R1 _ Hfr Q22 Q18 Q25 Q24 Q11 Q2 Q27. cbv zeta. intros Hms1.
      set (c' := icset_msg c MSG_too_many_length_or_distance_symbols). set (s' := iset_mode s3 BAD).
      set (M4 := wbytes M3 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_7)) in *.
      assert (HM4 : LMEM v (mkW s3 c' r1) M4) by (exact (LMEM_store_msg v C s3 c r1 M3 MSG_too_many_length_or_distance_symbols HM3 Hput)).
      assert (HM5 : LMEM v (mkW s' c' r4) (wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209))).
      { apply (LMEM_regs v s' c' r1 c' r4); try reflexivity; try (rewrite Er4; reflexivity).
        apply (LMEM_store_scalar v C s3 c' r1 _ M4 8 _ HM4); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M4 (cv_S v) _ s3 BAD (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_too_many_length_or_distance_symbols) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
      arm_disp C HM5 Hfr R2 Hms2 G26' Hfr2.
      exists R2, (wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)), (arm6_pc (is_mode s')). split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      replace (is_mode s') with BAD by (subst s' s3; unfold tb_s; destruct s; reflexivity).
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s' s3; apply (same_blocks_trans _ _ _ Fsb); apply same_blocks_mode |]].
      - split; [exact HM5|]. split.
        { apply (RETC_regs v (mkW s c r1)); [| rewrite Er4; reflexivity]. subst M4 M3 M2 M1. retc_tower C HRC. }
        split.
        { apply (LX_step0 v s c r1 s' c' r4 HX NH NB); subst s' c'; rewrite ?Er4; cbn [ir_in ir_ret];
            first [ subst s3; unfold tb_s; destruct s; reflexivity | exact Xret | exact Xmsg
                  | rewrite K11; unfold MSG_too_many_length_or_distance_symbols; clear; lia
                  | subst s3; unfold tb_s; destruct s; live_mode_tac
                  | bk_side ]. }
        unfold LREG_arm. split; [| split; [| intros _; exact G26']].
        { unfold LFIX, INF_FRAME. repeat match goal with |- _ /\ _ => split end;
            (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
             first [ assumption | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                   | match goal with |- ?G => idtac "LFIXB LEFT" G end ]). }
        unfold LVARS; cbn [w_r]. rewrite Er4; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
        repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ assumption | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                 | rewrite Q18; rewrite szwrap32_small by (clear - Hb14 Rbits; lia); f_equal; lia
                 | match goal with |- ?G => idtac "LVARSB LEFT" G end ]).
      - cbn [w_r]. subst M4 M3 M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [exact MF3 | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    rewrite Fnl, Fnd.
    destruct (Z.ltb_spec 286 (nl + 257)) as [B1|B1]; [| destruct (Z.ltb_spec 30 (nd + 1)) as [B2|B2]]; cbn [orb].
    - (* [comment removed for export] *)
      assert (Hc1 : 29 < ir_hold r1 mod 2 ^ 5) by (rewrite E1; lia).
      arm_symexP je_pins ilTB 40%nat [true] [RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTB_A" G end.
      rewrite E1, E2, E3 in Hms.
      symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (23%bv : reg) as Q24.
      symex_reg HR1 (11%bv : reg) as Q11.
      apply (BADPOST R1 True ltac:(fr_weak Hfr) Q22 Q18 Q25 Q24 Q11 ltac:(rewrite (Hfr (2%bv : reg) eq_refl); exact G2) ltac:(rewrite (Hfr (8%bv : reg) eq_refl); exact G27)).
      subst M3 M2 M1; by_run Hms.
    - (* [comment removed for export] *)
      assert (Hc1 : ~ 29 < ir_hold r1 mod 2 ^ 5) by (rewrite E1; lia).
      assert (Hc2 : 30 <= ir_hold r1 mod 2 ^ 10 / 2 ^ 5) by (rewrite E2; lia).
      arm_symexP je_pins ilTB 40%nat [false; true] [RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTB_B" G end.
      rewrite E1, E2, E3 in Hms.
      symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (23%bv : reg) as Q24.
      symex_reg HR1 (11%bv : reg) as Q11.
      apply (BADPOST R1 True ltac:(fr_weak Hfr) Q22 Q18 Q25 Q24 Q11 ltac:(rewrite (Hfr (2%bv : reg) eq_refl); exact G2) ltac:(rewrite (Hfr (8%bv : reg) eq_refl); exact G27)).
      subst M3 M2 M1; by_run Hms.
    - (* [comment removed for export] *)
      assert (Hc1 : ~ 29 < ir_hold r1 mod 2 ^ 5) by (rewrite E1; lia).
      assert (Hc2 : ~ 30 <= ir_hold r1 mod 2 ^ 10 / 2 ^ 5) by (rewrite E2; lia).
      arm_symexP je_pins ilTB 30%nat [false; false] [RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) R' HR' Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTB_C" G end.
      rewrite E1, E2, E3 in Hms.
      set (s4 := iset_mode (iset_have s3 0) LENLENS) in *.
      set (M4 := wbytes M3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16197)).
      set (M5 := wbytes M4 (zw (cv_S v + 156)) (Z_to_le_bytes 4 0)).
      assert (HM4 : LMEM v (mkW (iset_mode s3 LENLENS) c r1) M4).
      { apply (LMEM_store_scalar v C s3 c r1 _ M3 8 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M3 (cv_S v) _ s3 LENLENS (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM5 : LMEM v (mkW s4 c r4) M5).
      { apply (LMEM_regs v s4 c r1 c r4); try reflexivity; try (rewrite Er4; reflexivity).
        replace s4 with (iset_have (iset_mode s3 LENLENS) 0) by (subst s4 s3; unfold tb_s; destruct s; reflexivity).
        apply (LMEM_store_scalar v C _ c r1 _ M4 156 _ HM4); [lia | cbn; lia | exact Hput | | subst s3; destruct s; reflexivity | subst s3; destruct s; reflexivity | subst s3; destruct s; reflexivity | subst s3; destruct s; reflexivity].
        apply (is6_upd_have_h M4 (cv_S v) _ _ 0 (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HRC5 : RETC v (mkW s4 c r4) M5).
      { apply (RETC_regs v (mkW s c r1)); [| rewrite Er4; reflexivity]. subst M5 M4 M3 M2 M1. retc_tower C HRC. }
      assert (HX5 : LX v (mkW s4 c r4)).
      { apply (LX_step0 v s c r1 s4 c r4 HX NH NB); subst s4; rewrite ?Er4; cbn [ir_in ir_ret];
          first [ subst s3; unfold tb_s; destruct s; reflexivity | exact Xret | exact Xmsg
                | subst s3; unfold tb_s; destruct s; live_mode_tac | bk_side ]. }
      assert (HP5 : pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s4 c r4)).
      { subst s4 s3 r4. apply (table_lenlens_pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(clear - CI0; lia) ltac:(clear - CP0; lia) s c r r1 HP Hmode HN).
        rewrite Fnl, Fnd. apply Bool.orb_false_intro; apply Z.ltb_ge; lia. }
      symex_reg HR' (25%bv : reg) as Q22. symex_reg HR' (19%bv : reg) as Q18. symex_reg HR' (17%bv : reg) as Q17.
      assert (HE : EREGt v s4 r4 R').
      { unfold EREGt, LFIXc, INF_FRAME. rewrite Er4; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                | exact Q22
                | rewrite Q18; rewrite szwrap32_small by (clear - Hb14 Rbits; lia); f_equal; lia
                | rewrite Q17; subst s4 s3; unfold tb_s; destruct s; reflexivity
                | match goal with |- ?G => idtac "EREG LEFT" G end ]. }
      destruct (LCORE s4 c r4 R' M5 ltac:(subst s4; destruct s3; reflexivity) HP5 HM5 HRC5 HX5 HE)
        as (R'' & M'' & pc'' & Hms2 & HPOST).
      exists R'', M'', pc''. split; [eapply msteps_trans; [| exact Hms2]; subst M5 M4 M3 M2 M1; by_run Hms|].
      apply (arm_post_rebase v s c r1 c r4); [rewrite Er4; reflexivity|].
      apply (arm_post_chain v (mkW s c r4) (mkW s4 c r4) M M5); [| | exact HPOST].
      { subst s4 s3. apply (same_blocks_trans _ _ _ Fsb). unfold tb_s; destruct s; split; [reflexivity | split; reflexivity]. }
      cbn [w_r]. rewrite Er4; cbn [ir_put]. subst M5 M4.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [exact MF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End Body.

(* [comment removed for export] *)
Section ArmT.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis LCORE : lenlens_core_stmt v.

  Lemma table_A : forall s c r R M,
    LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      if 14 <=? ir_bits r
      then msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x46c))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7ec))) M s6u_rom) /\ JE v c r R1
      else msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x46c))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x488))) M s6u_rom) /\ JS v (ir_have r) (ir_next r) (ir_bits r) c r R1.
  Proof.
    intros s c r R M HF HV RI. cbv zeta.
    open_ictx C. open_fix HF. open_vars HV. open_rinv RI.
    destruct (Z.leb_spec 14 (ir_bits r)) as [GE|LT].
    - arm_symex ilTB 8%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x46c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTA1" G end.
      exists R1. split; [by_run Hms|].
      unfold JE, LFIXc, INF_FRAME; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
              | match goal with |- ?G => idtac "JE_A LEFT" G end ].
    - arm_symex ilTB 10%nat [false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x46c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTA2" G end.
      exists R1. split; [by_run Hms|].
      unfold JS, LFIXc, INF_FRAME; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
              | clear - Rhv0 Rnh Rnx0 Rbits CI0; lia
              | match goal with |- ?G => idtac "JS_A LEFT" G end ].
  Qed.

  Theorem arm_TABLE_sim0 : forall w R M,
    is_mode (w_s w) = TABLE -> ENTRY v w R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc TABLE)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.
  Proof.
    intros w R M Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) TABLE) with (arm_TABLE ivar_16 (cv_flush v)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (table_A s c r R M HF HV RI) as (R1 & HA).
    change (arm6_pc TABLE) with (addr! (AddrU.f_inflate + 0x46c)).
    destruct (Z.leb_spec 14 (ir_bits r)) as [GE|LT].
    - (* [comment removed for export] *)
      destruct HA as (Hms1 & HJE).
      assert (HN : NEEDBITS 14 (mkW s c r) = ARun tt (mkW s c r)) by (unfold NEEDBITS; apply NEEDBITS_k_done; cbn; exact GE).
      rewrite (arm_TABLE_run (cv_flush v) s c r r HN).
      destruct (table_body v C LCORE s c r r R1 M Hmode HP HN HM HRC HX HJE RI CI GE) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HPOST].
    - (* [comment removed for export] *)
      destruct HA as (Hms1 & HJS).
      pose proof (need_loop v 14 (addr! (AddrU.f_inflate + 0x488)) (addr! (AddrU.f_inflate + 0x7ec)) (JS v (ir_have r) (ir_next r) (ir_bits r)) (JE v) C ltac:(lia)
                    (table_step_H v C _ _ _) (table_step_E v C _ _ _) (table_dry v C _ _ _)
                    8%nat s c r R1 M HM HRC HJS RI CI LT ltac:(cbn; clear - LT Rbits; lia)) as NL.
      change (NEEDBITS_k 8 14) with (NEEDBITS 14) in NL.
      destruct (NEEDBITS 14 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:HN; [| | destruct NL].
      + destruct NL as (r1 & R2 & -> & Hms2 & HJE & RI1 & S5 & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite (arm_TABLE_run (cv_flush v) s c r r1 HN).
        assert (HX1 : LX v (mkW s c r1)) by (apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]).
        destruct (table_body v C LCORE s c r r1 R2 M Hmode HP HN HM1 HRC1 HX1 HJE RI1 CI ltac:(clear - Hb1; lia)) as (R' & M' & pc' & Hms3 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + destruct NL as (r1 & R2 & -> & Hms2 & HL1 & RI1 & S5 & Hz & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite (arm_TABLE_leave (cv_flush v) s c r _ HN).
        exists R2, M, pc6_leave. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [exact HM1|]. split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.
End ArmT.

Section ArmT2.
  Hypothesis LCORE : forall v, ictx v -> lenlens_core_stmt v.
  Theorem arm_TABLE_sim : arm_stmt TABLE.
  Proof. intros v w R M C Hmode HE HP. exact (arm_TABLE_sim0 v C (LCORE v C) w R M Hmode HE HP). Qed.
End ArmT2.
End FXG.
End InflA_Table2.
Export InflA_Table2.
Module InflA_Lenlens4.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Match2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflDec6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist3.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.Callee6i.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflMem2.
Import InflA_Cl1.InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import InflA_Cl1.InflA_Codelens3.
Import InflA_Lenlens1.
Import InflA_Lenlens2.
Import InflA_Lenlens3.
Import InflA_Table1.
Import InflA_ClS.InflA_LenlensS.
(* [comment removed for export] *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Definition ilL4 : cfg := ilSx [(addr! (AddrU.f_inflate + 0x878)); (addr! (AddrU.f_inflate + 0x844)); (addr! (AddrU.f_inflate + 0x918))] [].

Section Core.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis LL1C : ll1_stepc_stmt.   (* E9p (      ): the LENLENS step over pinvc, named (       ) *)
  Hypothesis LL2C : ll2c_stmt.   (* E9p (      ): the LENLENS fill over pinvc, named (       ) *)
  Hypothesis ITABLE : itable_run6.
  Hypothesis CCORE : codelens_core_stmt v.   (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma lenlens_tail : forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_ncode s <= is_have s ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> FREG v s r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x918))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M
           (ll_after (cv_flush v) (iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19) c r) R' M' pc'.
  Proof.
    intros s c r R M Hmode HP Hge HM HRC HX HR.
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (ll2_seg v C s c r R M Hmode HP Hge HM HRC HR) as (R2 & M2 & Hms2 & HM2 & HRC2 & HT2 & MF2).
    set (s2 := iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19) in *.
    pose proof (LL2C (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(lia) ltac:(lia) s c r HP Hmode ltac:(lia)) as HP2. change (iset_have _ 19) with s2 in HP2.
    assert (Em : is_mode s2 = LENLENS) by (subst s2; destruct s; exact Hmode).
    assert (HX2 : LX v (mkW s2 c r)).
    { open_lx HX. apply (LX_step0 v s c r s2 c r HX NH NB); subst s2; try (destruct s; reflexivity); [rewrite Em, <- Hmode; exact Xlive | exact Xret | exact Xmsg | rewrite Em; destruct s; cbn; cbn in Xbk; rewrite <- Hmode; exact Xbk]. }
    destruct (llt_segA v C ITABLE CCORE s2 c r R2 M2 Em ltac:(subst s2; destruct s; reflexivity) HP2 HM2 HRC2 HX2 HT2) as (R' & M' & pc' & Hms3 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    apply (arm_post_chain v (mkW s c r) (mkW s2 c r) M M2); [subst s2; destruct s; split; [reflexivity | split; reflexivity] | exact MF2 | exact HPOST].
  Qed.

  (* [comment removed for export] *)
  Lemma lenlens_core : forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> EREGt v s r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x844))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_LENLENS ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HP HM HRC HX HR.
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    pose proof HR as X; unfold EREGt, LFIXc, INF_FRAME in X; destruct X as ((G2 & G27 & G8 & G1 & G3 & G4) & G9 & G22 & G18 & G14 & G12 & G17).
    open_ictx C. pose proof HM as HM0. open_lmem HM. pose proof RI as RI0. open_rinv RI. unfold mapped in *.
    pose proof (is6_ncode_h _ _ _ _ Msc) as C128.
    destruct (Z_lt_le_dec (is_have s) (is_ncode s)) as [Hlt|Hge].
    - (* [comment removed for export] *)
      arm_symexP (@nil (Z * expr)) ilL4 16%nat [false; false] [RVal (EVar 46%nat)]
        [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
         (14, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat); (17, EVar 45%nat)]
        [(45%nat, 32); (46%nat, 32)] v r [is_have s; is_ncode s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x844))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTE1" G end.
      assert (HL1 : L1REG v s r R1).
      { unfold L1REG, InflA_Lenlens1.LFIXa, INF_FRAME.
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
                    first [ reflexivity | unfold A6_ORDER; reflexivity | apply zw_neg_mod | f_equal; lia
                          | rewrite ?Z.mod_small by (clear - Hhv; lia); rewrite ?szwrap32_small by (clear - Hnc Hhv; lia); first [reflexivity | apply zw_neg_mod | f_equal; clear - Hhv Hnc; lia] ] end
                | match goal with |- ?G => idtac "L1REG LEFT" G end ]. }
      destruct (ll1_loop v C LL1C 18 s c r R1 M Hmode HP Hlt ltac:(clear - Hnc Hhv Hlt; cbn; lia) HM0 HRC HX HL1) as (R2 & M2 & pc2 & Hms2 & HL).
      destruct (lenlens_while1 19 (mkW s c r)) as [u w1 | w1 | rc w1] eqn:E1.
      + destruct u. destruct w1 as [s1 c1 r1]. cbn [l1post w_s w_r w_c] in HL.
        destruct HL as (-> & Hm1 & Hhn & HF1 & HM1 & HRC1 & HX1 & HP1 & SB1 & MF1).
        destruct (lenlens_facts v s1 c1 r1 HP1 Hm1) as (Hnc1 & Hhv1 & _).
        destruct (lenlens_tail s1 c1 r1 R2 M2 Hm1 HP1 ltac:(rewrite Hhn; apply Z.le_refl) HM1 HRC1 HX1 HF1) as (R' & M' & pc' & Hms3 & HPOST).
        rewrite (arm_LENLENS_run (cv_flush v) (mkW s c r) (mkW s1 c1 r1) _ c1 r1 E1 (ll2_fill 19 s1 c1 r1 ltac:(clear - Hhv1; lia) ltac:(clear - Hhv1; cbn; lia))).
        exists R', M', pc'. split; [eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | exact Hms3]]; by_run Hms1|].
        exact (arm_post_chain v (mkW s c r) (mkW s1 c1 r1) M M2 _ _ _ _ SB1 MF1 HPOST).
      + cbn [l1post] in HL. rewrite (arm_LENLENS_leave (cv_flush v) _ _ E1).
        exists R2, M2, pc2. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HL].
      + cbn [l1post] in HL. destruct HL.
    - (* [comment removed for export] *)
      arm_symexP (@nil (Z * expr)) ilL4 8%nat [true] [RVal (EVar 46%nat)]
        [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
         (14, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat); (17, EVar 45%nat)]
        [(45%nat, 32); (46%nat, 32)] v r [is_have s; is_ncode s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x844))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTE2" G end.
      assert (HF1 : FREG v s r R1).
      { unfold FREG, InflA_Lenlens1.LFIXa, INF_FRAME.
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | unfold A6_ORDER; reflexivity | f_equal; lia] end
                | match goal with |- ?G => idtac "FREG LEFT" G end ]. }
      destruct (lenlens_tail s c r R1 M Hmode HP Hge HM0 HRC HX HF1) as (R' & M' & pc' & Hms2 & HPOST).
      rewrite (arm_LENLENS_run (cv_flush v) (mkW s c r) (mkW s c r) _ c r (ll1_done 19 s c r Hge) (ll2_fill 19 s c r ltac:(clear - Hhv; lia) ltac:(clear - Hhv; cbn; lia))).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
  Qed.

  (* [comment removed for export] *)
  Theorem arm_LENLENS_sim0 : forall w R M,
    is_mode (w_s w) = LENLENS -> ENTRY v w R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc LENLENS)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.
  Proof.
    intros w R M Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) LENLENS) with (arm_LENLENS ivar_16 (cv_flush v)).
    change (arm6_pc LENLENS) with (addr! (AddrU.f_inflate + 0x2d4)).
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    destruct HE as (HM & HRC & HX & HR). destruct HR as (HF & HV & _). pose proof HF as HF0. open_fix HF. pose proof HV as HV0. open_vars HV.
    open_ictx C. pose proof HM as HM0. open_lmem HM. pose proof RI as RI0. open_rinv RI.
    unfold mapped in *.
    pose proof (is6_have_h _ _ _ _ Msc) as C140.
    arm_symex ilL4 8%nat (@nil bool) [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 32)] v r
      [is_have s] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2d4))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTLA1" G end.
    assert (HE1 : EREGt v s r R1).
    { unfold EREGt, LFIXc, INF_FRAME.
      repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
              | match goal with |- ?G => idtac "EREG1 LEFT" G end ]. }
    destruct (lenlens_core s c r R1 M Hmode HP HM0 HRC HX HE1) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
  Qed.
End Core.

Section Arm.
  Hypothesis LL1C : ll1_stepc_stmt.
  Hypothesis LL2C : ll2c_stmt.
  Hypothesis ITABLE : itable_run6.
  Hypothesis CCORE : forall v, ictx v -> codelens_core_stmt v.   (* [comment removed for export] *)
  Theorem arm_LENLENS_sim : arm_stmt LENLENS.
  Proof. intros v w R M C Hmode HE HP. exact (arm_LENLENS_sim0 v C LL1C LL2C ITABLE (CCORE v C) w R M Hmode HE HP). Qed.
  (* [comment removed for export] *)
  Theorem lenlens_core_ok : forall v, ictx v -> lenlens_core_stmt v.
  Proof. intros v C. unfold lenlens_core_stmt. exact (lenlens_core v C LL1C LL2C ITABLE (CCORE v C)). Qed.
End Arm.
End FXG.
End InflA_Lenlens4.
Export InflA_Lenlens4.

