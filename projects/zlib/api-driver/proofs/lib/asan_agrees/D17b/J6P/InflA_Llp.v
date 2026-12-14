(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_Ll carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require InflA_Cl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require InflA_ClSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvCov.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvTbl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflA_Match2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflDec6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflA_Dist3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflMem2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require InflA_Cl2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require InflA_Cl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import IfSpec6p InflA_LenFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Llp () := KReplay.lz_vm "#&4lI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C!wTr7is_mode!s~tLENLENS!s~f:!s~&Inv4RINV!syV4D17b3J6P9InflCtx6p5cv_NI!srnO!vas6ir_ret!{b>Z01!y@9or00!s^@2!sD@3!uAf;!w|,C5pinvc!w2mWN!sri7cv_TOT0K!x$r2iw01!x}s9iset!}bx!t$%hav!t$t8CODE!~ej!u%2rset_retI!xxh4LMEM!#6\W!ss7RETC!sqi2LXC;!so]:InflA_Cl2p?!s1&odelens64BREG!#3D73and00C8!wxUPropExec4getrK!#;mC!#=&,!tM-4True01C9!tNT2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!#4=lsp!sri9INF_FRAME!zFjcv_S!uz=add!t6dRod6p8A6P_JTAB!vqmR!}AeMem2p5LVARK!#B,9x00I!{LU6CatSim6msteps!#3:\2DP5DPImg5psegs!|~`mkstC!|~@7Z_to_bv!vu\D6P6Segs6p7s6p_rom!x\i8arm_post!#5>^!su$A_Llp>!s0&enlens37llB_res!tzjcv_flush!#:mr7ir!#<nZ!|O:P!#JHs6ir_put!uqwlef!s~xhold!s~wbits!wqmI!#O;ur_next!tri6ic_ret!#4OU5Hoare6ret_ok!#4N@4BvWf!vrjic_sp!#;>;2l!|uj9IMG6P_TOP!svi;INF_SCRATCH!u4>t!#=h<po!#A%<6modulo!w%mZP!{im!srk4ic_S!uYmI0!srmP!srnW!#BHm!srk8ic!#;b[!su67ic_TOT0!tkmhook!#7\mfa!srn!#5Pi6cv_opq!#55iic_nofastI!#Ne<!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!}rmd_fZ!#TqX6SymAux3sep!t]pS!stpI!stpP!stp!x5pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbelow!svi6lm_ro!#`\i;rod6p_clear!tmi5lm_sc!#Z~Z2DP2Zi4IS6P;is6_scalarsK!#9ST3J6S8ISLayout7is_ptrs!#q_zhea!#Vzs3w_!#F@mhd!|&jlm_lens!#>,YMemRel5cellsK!$%n:3nat!#zS-!sE7!x7g6ZIface7arr_ge!#]'us!vI%!w?lwork!ttw!s~Z!tt68lm_cod!#eZW!#yS@is!t#\!#6C9winC!#ui7not!#3,u_wind!#8Sj5lm_in!w'uc_in!#fvu3w_c!x#mo!toxr!xbuc_outbuf!xbmz!#8ajizs6p!tfmf!#>|i8iframe!tik7!yD%c!#:L_4cell!y3s6ir!{-Z!#6t9map_f!u^`6mapped!taqZ!suqS!suqP!suqW!y<s7is_wrap!s~s8is_w!#u/Y!t#@4HEAD!#7CsB!szX!wo69live!$;]w8is_flags!#qg<op!x6t5ir!#>Eu6ic_msg!s}s;is_havedic!#5Ni5bk_o!#G8wbac!s~t5FLAGS!#EI78eq_ind_r!#Lc;4list01I4!yt&9micromega:ZM!s1';!z1%!tz$!$Pf=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!$A~72eq!$P,3!t\-bool!$P3-!sF81!tZA=!tZ0C!yu<4fi!ts4!zz32K!{nM2!wRD5Psatz06!sOK4!xo>3Pol!xmF!sp&!u>O1!}f@2!{JF8!zwE2!zwI1!wf<!$]J&2!#;N;=pow_lt_mono_r!t>I5!st<>pow_pos_nonneg!sN<:pow!sJ&!vf@3!vBE7!zz+5Lists4List2In!|M=prod!|M?!sF$1!#;Zh;saved_slots!$6D@;bv_unsigned!#:476!#:4$!vr<7add_0_r!#~q75False!$cB>!$dT+0!tM89!sh$_!~l$!wZC3!z,=mod!y7$bound!$P7c6zw_mo!v2=6eq_dec!v126Specif7sum!#6I$!$jFr4ares!vf4!yy-negb!#Eq<eqbK!t`x!#k6ucset!#Eui!#g#%LMSG_invalid_code_lengths_s!#g<g!$cd&Arms<arm_!$^#z7ivar_16!#3p+!#4P$7ListDef6Forall02I!$'3[Ex28sidecond00C!snac_denot!slY9!sl%Tac3mkE!{`<3app!t/c6NoVals!smc2F0!uadF0'K!x'i1K!$vR?5Instr;branch_!sX&!#6<b4e!#?K$!sni1!v$j3!sn`6region!t\l5!$cSded!#H,59SatDivModCZ_mod!#AD%!#AK<!#<Q14!#E8E6!sJF3!#c'_<cell_read_a!$LK=mul!#=9<of_n!sc>9mod_small!vd6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#VI8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#GG;3nat!$m[`3rdn!#KZC1!%+t:?!s<26BvBase=bytes_le_to_Z!#<CB1!#;S_9scs!#;Th=!t^%_o!zV$!#UD73a!#7tm3!u#c7pins_okI!t^i!#G',7!z=&?Relation!}o,flexivity!sTEBPreOrder_R!s]&e!#3B;;le_preorder!{U<:comparison!#O|=!sL/2!#8bdvv!wnc8vb_go!#A>e8f!soj7rg!so$I!#=Vf!#]uB2!~>`7fla!$c_$!#5Z:s!#QTZ!u>'sok!t/@fst!#5WJ>Riscv!sE+8store_ok!wwc>symex_!su'!#V72Peano2le00!|o34Znat5Nat2Z6inj_le!#9hA7!#=2%!#>D<to_na!#6lc8!zA&!{2d;!v9&oun!#|q_<InflArmLib6p3ilS!tgc4RVal!#FZ_9sym!%Dg%1!}aasentry00K!slg!tZa!uK-!#Re`3run!ySd!uH$!t]%!~_<6!#W|$!#4u`regs!~g\!wG+_reg!|@d6reg_i!vZd7changed!sndsr_pi!$FX[!sn%5sr_i!#8Vainv!whc4s_pc!sh`9mem!#FN^!v-+_log!#J8U7CatExec6wbytes!#IpRZ_to_le_!sc$!%MU=N00!#k'@5bv_eq!#7wkCLMEM!#<-%fscratch!t'l9!t'$!}Q$!#e2k3ar!$AOs:ic_next!$-yu;ic_avail!t&z!u,$!$EVu<!u-+!t'v;ic_tota!v3w<!t&+!u/v8ic_adler!u+wdata_type!$&/8or!#wx`!}P0A!~U-!$]i$!t%_5IS6hp?is6p_upd_mode_h!$_Ye8is6_SIZ!#kT<2i!$]~f4Prog3blk!#vEr7codeptr0!%TTs!%do11!x-ohave_!#8Ul:RETC_other!szr!{#$!szl8LX_step!$9CF7!~`s4SYN!%S}i8fl_guar!$$uE6!u=s6LENEXT!v<tDIST!$@8;tra!#GMa6s!$eH$!sj\Aux:zw_neg_mo!$Qii4LFIX!sqi5LVAR!#~]u!$Gg$!%Lkw5HREGc!$>[9x01C!%R[[<!%R[$!yM&!#3Dj?!%Oq&_rebas!#4E_=!t#-bp>!t$+cha!#AhW!y$6;same_block!$S{s;is_self_bl!$K{s=!$i/'!t+Z!x+9<MFRAME!#9Hq;!s|&refl!#C\;2!x?i6!t:%!$<#;sym!$mt8iff!#nr49Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subr!#ou&!#:=&4Bool!s'$=negb_true!#eB?7eqb_neq!%h+zilCB!xsl9le8_mod64!syl>!#I5,!$9pX!#4r9!$:k'_fac!%U}`!#E'$;is6p!#J/%!$2>S6!uOl=jt6p!$'l$li!$[3d!%g_$!sz$o!%F}`!tt02JT!~ji9pc6p_di!%lJe!ua%arm6p_p!%{LjENTRY!sri8LREG_ar!%fO_!#<^0@!#;a,!zy$".

Module InflA_Lenlens1.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflNeed6p.
Import InflA_Cl1p.InflArmLib6e.
Import InflA_ClSp.InflA_CodelensS.
Import InflA_ClSp.InflA_LenlensS.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_inflallp (P : Prop) : Prop := P.
Ltac hide_disj_inflallp := repeat match goal with H : ?A \/ ?B |- _ => change (lia_hid_inflallp (A \/ B)) in H end.
Ltac unhide_disj_inflallp := unfold lia_hid_inflallp in *.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma order6p_read : forall mem (a : Z) i e,
  rod6p_clear mem -> 0 <= i < 19 -> a = A6P_ORDER + 2 * i -> e = arr_get order_a i ->
  exists bs, rdn DPImg.psegs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a i e HM Hi -> ->. pose proof (order6p_cells mem HM i Hi) as Ci. unfold cell in Ci.
  pose proof (order_range i Hi) as Hr.
  eexists. split; [exact Ci|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 2) with 16. lia.
Qed.
End FXG.
Ltac order_read :=
  lazymatch goal with
  | H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m' (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (order6p_read m a i _ H); [lia | unfold A6P_ORDER; lia | reflexivity]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma ll1_s_alt : forall s h, 0 <= is_have s + 1 < 2 ^ 32 ->
  ll1_s s h = iset_lens (iset_have s (is_have s + 1)) (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv h 3))).
Proof. intros s h H. unfold ll1_s. rewrite wrap32_id by exact H. destruct s; reflexivity. Qed.

Lemma BITSv3 : forall h, 0 <= h -> BITSv h 3 = h mod 2 ^ 3.
Proof. intros h Hh. apply BITSv_mod; lia. Qed.

(* [comment removed for export] *)
Definition ilL1 : cfg := ilSx [(addr! (AddrP.f_inflate + 0x6d8)); (addr! (AddrP.f_inflate + 0x6a8)); (addr! (AddrP.f_inflate + 0x70c))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section L1.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis LL1C : InflA_ClSp.InflA_LenlensS.ll1_stepc_stmt.   (* P2-A (J6U's E9p): the LENLENS step over pinvc, named *)

  (* [comment removed for export] *)
  Definition L1REG (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 27 = zw (cv_I0 v + ir_next r)
    /\ getr R 13 = zw (A6P_ORDER + 2 * is_have s) /\ getr R 14 = zw (is_ncode s - is_have s)
    /\ getr R 15 = zw (is_have s + 1) /\ getr R 12 = zw (is_ncode s).
  (* [comment removed for export] *)
  Definition FREG (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 15 = zw (is_have s)
    /\ getr R 9 = zw (ir_left r).   (* [comment removed for export] *)

  Ltac open_l1 HJ :=
    let X := fresh in pose proof HJ as X; unfold L1REG, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G26 & G13 & G14 & G15 & G12); open_fix HF.

  Definition l1pins : list (Z * expr) := [(13, EVar 45%nat); (14, EVar 46%nat); (15, EAdd (EVar 47%nat) (ELit 1)); (12, EVar 48%nat)].
  Definition l1vb : list (nat * Z) := [(45%nat, 2 ^ 62); (46%nat, 2 ^ 31); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)].
(* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma ll1_go : forall s (c : icall) r R M,
    L1REG s r R -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> 3 <= ir_bits r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6a8))) M s6p_rom) /\ L1REG s r R1.
  Proof.
    intros s c r R M HJ RI Hh Hn Hb. open_l1 HJ. open_ictx C. open_rinv RI.
    hide_disj_inflallp. arm_symex ilL1 6%nat [true] (@nil (option expr)) l1pins l1vb v r [A6P_ORDER + 2 * is_have s; is_ncode s - is_have s; is_have s; is_ncode s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: try (unfold A6P_ORDER; lia).
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTL1GO" G end.
    exists R1. split; [by_run Hms|].
    unfold L1REG, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. regs_via Hfr; match goal with |- ?G => idtac "L1GO LEFT" G end.
  Qed.

  (* [comment removed for export] *)
  Lemma ll1_pull : forall s c r R M,
    LMEM v (mkW s c r) M -> L1REG s r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> ir_bits r < 3 -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6a8))) M s6p_rom) /\ L1REG s (pull1 c r) R1.
  Proof.
    intros s c r R M HM HJ RI CI Hh Hn Hb Hhv. open_l1 HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hhv Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    hide_disj_inflallp. arm_symex ilL1 12%nat [false; true] (@nil (option expr)) l1pins l1vb v r [A6P_ORDER + 2 * is_have s; is_ncode s - is_have s; is_have s; is_ncode s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: try (unfold A6P_ORDER; lia).
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTL1PULL" G end.
    exists R1. split; [by_run Hms|].
    assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hhv Rnx0 Rhv0 Rnh CI0; lia).
    symex_reg HR1 (23%bv : reg) as Q23. symex_reg HR1 (18%bv : reg) as Q24. symex_reg HR1 (24%bv : reg) as Q8. symex_reg HR1 (27%bv : reg) as Q26.
    cbn [famA] in Q23. rewrite bmod_get in Q23 by exact Hby.
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q23;
      [| clear - Hby; lia | clear - Rbits Hb; lia | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby); assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
    unfold L1REG, LVR, pull1; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
    split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
    regs_via Hfr; first [ rewrite Q24; rewrite szwrap32_small by (clear - Hh32 CI0 Rnh Rnx0; lia); reflexivity
                        | rewrite Q23; f_equal; lia
                        | rewrite Q8; rewrite lor8_small by (clear - Rbits Hb; lia); reflexivity
                        | rewrite Q26; f_equal; lia
                        | match goal with |- ?G => idtac "L1PULL LEFT" G end ].
  Qed.

  (* [comment removed for export] *)
  Lemma ll1_dry : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> L1REG s r R -> RINV (cv_NI v) (cv_NO v) r ->
    0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> ir_bits r < 3 -> ir_have r = 0 ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom) /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros s c r R M HM HRC HJ RI Hh Hn Hb Hhv. open_l1 HJ. open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. unfold mapped in *.
    hide_disj_inflallp. arm_symex ilL1 8%nat [false; false] [RVal (EVar 49%nat)] l1pins (l1vb ++ [(49%nat, 2 ^ 64)]) v r [A6P_ORDER + 2 * is_have s; is_ncode s - is_have s; is_have s; is_ncode s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: try (unfold A6P_ORDER; lia).
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTL1DRY" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (9%bv : reg) as G8'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr. rewrite G8'. apply zw_neg_mod.
  Qed.

  (* [comment removed for export] *)
  Lemma ll1_body : forall s c r1 R M,
    is_mode s = LENLENS -> LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> L1REG s r1 R -> RINV (cv_NI v) (cv_NO v) r1 ->
    0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> arr_len (is_lens s) = 320 -> 3 <= ir_bits r1 ->
    let s' := ll1_s s (ir_hold r1) in let r2 := cdrop r1 3 in
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6a8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ LMEM v (mkW s' c r2) M' /\ RETC v (mkW s' c r2) M' /\ MFRAME v (ir_put r1) (ir_put r1) M M'
      /\ (if is_have s + 1 =? is_ncode s then pc' = (addr! (AddrP.f_inflate + 0x70c)) /\ FREG s' r2 R' else pc' = (addr! (AddrP.f_inflate + 0x6d8)) /\ L1REG s' r2 R').
  Proof.
    intros s c r1 R M Hmode HM HRC HJ RI Hh Hn Halen Hb. cbv zeta. open_l1 HJ. open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (order_range (is_have s) ltac:(lia)) as Hor.
    pose proof (is6p_have_h _ _ _ _ Msc) as C140.
    assert (Es' : ll1_s s (ir_hold r1) = iset_lens (iset_have s (is_have s + 1)) (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r1) 3))))
      by (apply ll1_s_alt; clear - Hh Hn; lia).
    assert (Hh32 : 0 <= is_have s + 1 < 2 ^ 32) by (clear - Hh Hn; lia).
    pose proof (BITSv3 (ir_hold r1) (proj1 Rhold)) as EB3.
    assert (Hb3 : 0 <= ir_hold r1 mod 2 ^ 3 < 8) by (apply Z.mod_pos_bound; lia).
    (* [comment removed for export] *)
    assert (POST : forall R' (pc : Z),
      (forall rg, reg_in rg [9%bv; 13%bv; 14%bv; 15%bv; 16%bv; 17%bv; 23%bv; 24%bv] = false -> getr R' rg = getr R rg) ->
      getr R' 24 = zw (szwrap 32 (ir_bits r1 + -3)) -> getr R' 23 = zw (ir_hold r1 / 2 ^ 3) ->
      let M' := wbytes (wbytes M (zw (cv_S v + 156)) (Z_to_le_bytes 4 (is_have s + 1)))
                       (zw (cv_S v + arr_get order_a (is_have s) * 2 ^ 1 + 168)) (Z_to_le_bytes 2 (ir_hold r1 mod 2 ^ 3)) in
      LMEM v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M' /\ RETC v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M'
      /\ MFRAME v (ir_put r1) (ir_put r1) M M' /\ LFIX v R' /\ LVR v (cdrop r1 3) R' /\ getr R' 27 = zw (cv_I0 v + ir_next (cdrop r1 3))).
    { intros R' pc Hfr Q8 Q23. cbv zeta.
      set (M1 := wbytes M (zw (cv_S v + 156)) (Z_to_le_bytes 4 (is_have s + 1))).
      set (s1 := iset_have s (is_have s + 1)).
      assert (HM1 : LMEM v (mkW s1 c r1) M1).
      { apply (LMEM_store_scalar v C s c r1 _ M 156 _ HM); [lia | cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_have_h M (cv_S v) _ s (is_have s + 1) Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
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
      split; [apply (LFIX_frame v R R' _ HF Hfr); reflexivity|].
      unfold LVR, cdrop; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
      regs_via Hfr; first [ rewrite Q23; rewrite Z.shiftr_div_pow2 by lia; reflexivity
                          | rewrite Q8; rewrite szwrap32_small by (clear - Rbits Hb; lia); rewrite wrap32_id by (clear - Rbits Hb; lia); f_equal; lia
                          | match goal with |- ?G => idtac "L1POST LEFT" G end ]. }
    destruct (Z.eqb_spec (is_have s + 1) (is_ncode s)) as [Elast|Nlast].
    - hide_disj_inflallp. arm_symex ilL1 16%nat [true] [RVal (EVar 49%nat)] l1pins (l1vb ++ [(49%nat, 19)]) v r1 [A6P_ORDER + 2 * is_have s; is_ncode s - is_have s; is_have s; is_ncode s; arr_get order_a (is_have s)] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6a8))) M s6p_rom) R' HR' Hfr Hms.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: try (unfold A6P_ORDER; lia).
      all: try order_read.
      all: try (unfold A6P_ORDER in *; off_side).
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTL1B1" G end.
      symex_reg HR' (24%bv : reg) as Q8. symex_reg HR' (23%bv : reg) as Q23. symex_reg HR' (15%bv : reg) as Q15. symex_reg HR' (9%bv : reg) as Qs0.
      destruct (POST R' 0 Hfr Q8 Q23) as (HM' & HRC' & MF' & HF' & HV' & Q26).
      eexists R', _, (addr! (AddrP.f_inflate + 0x70c)). split; [by_run Hms|]. split; [exact HM'|]. split; [exact HRC'|]. split; [exact MF'|]. split; [reflexivity|].
      unfold FREG. split; [exact HF'|]. split; [exact HV'|]. split; [exact Q26|]. split; [| cbn; exact Qs0].
      rewrite Q15. unfold ll1_s. destruct s; cbn; rewrite wrap32_id by exact Hh32. f_equal. cbn in Elast. lia.
    - hide_disj_inflallp. arm_symex ilL1 16%nat [false] [RVal (EVar 49%nat)] l1pins (l1vb ++ [(49%nat, 19)]) v r1 [A6P_ORDER + 2 * is_have s; is_ncode s - is_have s; is_have s; is_ncode s; arr_get order_a (is_have s)] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6a8))) M s6p_rom) R' HR' Hfr Hms.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: try (unfold A6P_ORDER; lia).
      all: try order_read.
      all: try (unfold A6P_ORDER in *; off_side).
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTL1B2" G end.
      symex_reg HR' (24%bv : reg) as Q8. symex_reg HR' (23%bv : reg) as Q23.
      symex_reg HR' (13%bv : reg) as Q13. symex_reg HR' (14%bv : reg) as Q14. symex_reg HR' (15%bv : reg) as Q15.
      assert (HfrW : forall rg, reg_in rg [9%bv; 13%bv; 14%bv; 15%bv; 16%bv; 17%bv; 23%bv; 24%bv] = false -> getr R' rg = getr R rg) by (fr_weak Hfr).
      destruct (POST R' 0 HfrW Q8 Q23) as (HM' & HRC' & MF' & HF' & HV' & Q26).
      eexists R', _, (addr! (AddrP.f_inflate + 0x6d8)). split; [by_run Hms|]. split; [exact HM'|]. split; [exact HRC'|]. split; [exact MF'|]. split; [reflexivity|].
      unfold L1REG. split; [exact HF'|]. split; [exact HV'|]. split; [exact Q26|].
      rewrite Q13, Q14, Q15, (Hfr (12%bv : reg) eq_refl), G12.
      unfold ll1_s; destruct s; cbn; rewrite wrap32_id by exact Hh32. cbn in Nlast, Hh32.
      repeat split; f_equal; lia.
  Qed.

  (* [comment removed for export] *)
  Definition l1post (w : iw) (M : word -> option byte) (res : ares unit) (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | ARun _ w' => pc' = (addr! (AddrP.f_inflate + 0x70c)) /\ is_mode (w_s w') = LENLENS /\ is_have (w_s w') = is_ncode (w_s w')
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
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ ((exists r1, NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)
             /\ LMEM v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M' /\ RETC v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M'
             /\ LX v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) /\ pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3))
             /\ is_mode (ll1_s s (ir_hold r1)) = LENLENS /\ is_have (ll1_s s (ir_hold r1)) = is_have s + 1 /\ is_ncode (ll1_s s (ir_hold r1)) = is_ncode s
             /\ same_blocks s (ll1_s s (ir_hold r1)) /\ MFRAME v (ir_put r) (ir_put (cdrop r1 3)) M M'
             /\ (if is_have s + 1 =? is_ncode s then pc' = (addr! (AddrP.f_inflate + 0x70c)) /\ FREG (ll1_s s (ir_hold r1)) (cdrop r1 3) R'
                 else pc' = (addr! (AddrP.f_inflate + 0x6d8)) /\ L1REG (ll1_s s (ir_hold r1)) (cdrop r1 3) R'))
          \/ (NEEDBITS 3 (mkW s c r) = ALeave (mkW s c r) /\ M' = M /\ pc' = pc6p_leave /\ LREG_leave v (mkW s c r) R')).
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
                  /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6a8))) M s6p_rom) /\ L1REG s r1 R1
              | ALeave w1 => w1 = mkW s c r /\ ir_bits r < 3
                  /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom) /\ LREG_leave v (mkW s c r) R1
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
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | cbn; exact Q5]).
      pose proof (ll1_s_fields s (ir_hold r1)) as (Fm & Fn & Fh & Fl & Fsb).
      destruct (ll1_body s c r1 R1 M Hmode HM1 HRC1 HJ1 RI1 ltac:(lia) ltac:(lia) Halen Hb1) as (R2 & M2 & pc2 & Hms2 & HM2 & HRC2 & MF2 & HK).
      assert (HX2 : LX v (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3))).
      { open_lx HX. apply (LX_step0 v s c r _ c _ HX NH NB); try (destruct s; reflexivity).
        - rewrite Fm. exact Xlive.
        - unfold cdrop; cbn [ir_in irset_bits irset_hold]. exact Q3.
        - unfold cdrop; cbn [ir_ret irset_bits irset_hold]. rewrite Q5. exact Xret.
        - exact Xmsg.
        - bk_side. }
      exists R2, M2, pc2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      left. exists r1. split; [exact HN|]. split; [exact HM2|]. split; [exact HRC2|]. split; [exact HX2|]. split; [exact HP2|].
      split; [rewrite Fm; exact Hmode|]. split; [rewrite Fh; apply wrap32_id; lia|]. split; [exact Fn|]. split; [exact Fsb|].
      split; [rewrite <- Q1; unfold cdrop; cbn [ir_put irset_bits irset_hold]; exact MF2 | exact HK].
    - (* [comment removed for export] *)
      destruct HRES as (-> & Hb0 & Hms1 & HL1).
      exists R1, M, pc6p_leave. split; [exact Hms1|]. right. split; [exact HN|]. split; [reflexivity|]. split; [reflexivity | exact HL1].
  Qed.

  Lemma ll1_loop : forall k s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    is_have s < is_ncode s -> is_ncode s - is_have s <= Z.of_nat (S k) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> L1REG s r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x6d8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ l1post (mkW s c r) M (lenlens_while1 (S k) (mkW s c r)) R' M' pc'.
  Proof.
    induction k as [|k IH]; intros s c r R M Hmode HP Hlt Hk HM HRC HX HJ.
    - destruct (ll1_trip s c r R M Hmode HP Hlt HM HRC HX HJ) as (R2 & M2 & pc2 & Hms & [(r1 & HN & HM2 & HRC2 & HX2 & HP2 & Fm & Fh & Fn & Fsb & MF2 & HK) | (HN & -> & -> & HL)]).
      + rewrite (ll1_step_run 0 s c r r1 Hlt HN).
        destruct (Z.eqb_spec (is_have s + 1) (is_ncode s)) as [EL|EL]; [| exfalso; cbn in Hk; lia].
        destruct HK as [-> HF2]. rewrite (ll1_done 0) by (rewrite Fn, Fh; lia).
        exists R2, M2, (addr! (AddrP.f_inflate + 0x70c)). split; [exact Hms|].
        cbn [l1post w_s w_r]. split; [reflexivity|]. split; [exact Fm|]. split; [rewrite Fh, Fn; exact EL|].
        split; [exact HF2|]. split; [exact HM2|]. split; [exact HRC2|]. split; [exact HX2|]. split; [exact HP2|]. split; [exact Fsb | exact MF2].
      + rewrite (ll1_step_leave 0 s c r _ Hlt HN).
        exists R2, M, pc6p_leave. split; [exact Hms|].
        cbn [l1post arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL].
    - destruct (ll1_trip s c r R M Hmode HP Hlt HM HRC HX HJ) as (R2 & M2 & pc2 & Hms & [(r1 & HN & HM2 & HRC2 & HX2 & HP2 & Fm & Fh & Fn & Fsb & MF2 & HK) | (HN & -> & -> & HL)]).
      + rewrite (ll1_step_run (S k) s c r r1 Hlt HN).
        destruct (Z.eqb_spec (is_have s + 1) (is_ncode s)) as [EL|EL].
        * destruct HK as [-> HF2]. rewrite (ll1_done (S k)) by (rewrite Fn, Fh; lia).
          exists R2, M2, (addr! (AddrP.f_inflate + 0x70c)). split; [exact Hms|].
          cbn [l1post w_s w_r]. split; [reflexivity|]. split; [exact Fm|]. split; [rewrite Fh, Fn; exact EL|].
          split; [exact HF2|]. split; [exact HM2|]. split; [exact HRC2|]. split; [exact HX2|]. split; [exact HP2|]. split; [exact Fsb | exact MF2].
        * destruct HK as [-> HJ2].
          destruct (IH (ll1_s s (ir_hold r1)) c (cdrop r1 3) R2 M2 Fm HP2 ltac:(rewrite Fh, Fn; lia) ltac:(rewrite Fh, Fn; cbn in Hk |- *; lia) HM2 HRC2 HX2 HJ2)
            as (R' & M' & pc' & Hms3 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
          exact (l1post_chain (mkW s c r) (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) M M2 _ _ _ _ Fsb MF2 HPOST).
      + rewrite (ll1_step_leave (S k) s c r _ Hlt HN).
        exists R2, M, pc6p_leave. split; [exact Hms|].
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflNeed6p.
Import InflA_Cl1p.InflArmLib6e.
Import InflA_ClSp.InflA_CodelensS.
Import InflA_ClSp.InflA_LenlensS.
Import InflA_Lenlens1.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Definition ilL2 : cfg := ilSx [(addr! (AddrP.f_inflate + 0x730)); (addr! (AddrP.f_inflate + 0x758))] [].

Section L2.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Definition TREG (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 22 = zw (cv_S v + 168) /\ getr R 20 = zw 16209
    /\ getr R 25 = zw A6P_JTAB
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ LVR v r R /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 9 = zw (ir_left r).   (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma ll2_fill : forall k s c r R M i,
    Z.of_nat k = 19 - i -> 0 <= i <= 18 -> arr_len (is_lens s) = 320 ->
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    getr R 8 = zw (cv_S v) -> getr R 22 = zw (cv_S v + 168) -> getr R 11 = zw (A6P_ORDER + 2 * i) -> getr R 15 = zw (i + 1) -> getr R 10 = zw 4294967295 ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x730))) M s6p_rom) (mkst R' (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x758))) M' s6p_rom)
      /\ LMEM v (mkW (iset_have (iset_lens s (fillo (is_lens s) i k)) 19) c r) M'
      /\ (forall rg, reg_in rg [11; 12; 13; 15]%bv = false -> getr R' rg = getr R rg)
      /\ MFRAME v (ir_put r) (ir_put r) M M'
      /\ (forall w0, RETC v w0 M -> RETC v w0 M').
  Proof.
    induction k as [|k IH]; intros s c r R M i Hk Hi Halen HM Hput G25 G21 G11 G15 G10; [lia|].
    open_ictx C. open_lmem HM. unfold mapped in *.
    pose proof (order_range i ltac:(lia)) as Hor.
    destruct (Z.eq_dec i 18) as [Elast|Nlast].
    - (* [comment removed for export] *)
      assert (K0 : k = 0%nat) by lia. subst k.
      symex DPImg.psegs ilL2 14%nat [false] [RVal (EVar 35%nat)]
        [(8, EVar 32%nat); (22, EAdd (EVar 32%nat) (ELit 168)); (11, EVar 33%nat); (15, EAdd (EVar 34%nat) (ELit 1)); (10, ELit 4294967295)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 62); (34%nat, 19); (35%nat, 19)]
        NoRegions [cv_S v; A6P_ORDER + 2 * i; i; arr_get order_a i] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x730))) M s6p_rom) R' HR' Hfr Hms.
      all: try arm_side.
      all: try (unfold A6P_ORDER; lia).
      all: try order_read.
      all: try (unfold A6P_ORDER in *; off_side).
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
        apply (is6p_upd_have_h M1 (cv_S v) _ s1 19 (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      exists R', M2. split; [subst M2 M1; by_run Hms|].
      split; [subst i; cbn [fillo]; subst s1; exact HM2|].
      split; [exact Hfr|].
      subst M2 M1. split.
      { apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | right; left; clear - Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
      intros w0 H0.
      apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS CS; cbn; lia].
      apply (RETC_other v C); [exact H0 | clear - CS Hor; lia | clear - CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia | unfold sep in CfS; clear - CfS CS Hor; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    - (* [comment removed for export] *)
      symex DPImg.psegs ilL2 14%nat [true] [RVal (EVar 35%nat)]
        [(8, EVar 32%nat); (22, EAdd (EVar 32%nat) (ELit 168)); (11, EVar 33%nat); (15, EAdd (EVar 34%nat) (ELit 1)); (10, ELit 4294967295)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 62); (34%nat, 19); (35%nat, 19)]
        NoRegions [cv_S v; A6P_ORDER + 2 * i; i; arr_get order_a i] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x730))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try (unfold A6P_ORDER; lia).
      all: try order_read.
      all: try (unfold A6P_ORDER in *; off_side).
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2B" G end.
      set (M1 := wbytes M (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)) in *.
      set (s1 := iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)).
      assert (HM1 : LMEM v (mkW s1 c r) M1).
      { subst M1 s1. replace (zw (cv_S v + arr_get order_a i * 2 ^ 1 + 168)) with (zw (cv_S v + 168 + 2 * arr_get order_a i)) by (f_equal; lia).
        replace (arr_set (is_lens s) (arr_get order_a i) 0) with (arr_set (is_lens s) (arr_get order_a i) (wrap16 0)) by reflexivity.
        apply (LMEM_store_lens v C s c r M (arr_get order_a i) 0 0 HM Hput); [clear - Hor; lia | exact Halen | reflexivity]. }
      symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (15%bv : reg) as Q15.
      destruct (IH s1 c r R1 M1 (i + 1) ltac:(lia) ltac:(lia) ltac:(subst s1; destruct s; cbn; rewrite arr_len_set; exact Halen) HM1 Hput
                  ltac:(rewrite (Hfr1 (8%bv : reg) eq_refl); exact G25) ltac:(rewrite (Hfr1 (22%bv : reg) eq_refl); exact G21)
                  ltac:(rewrite Q11; f_equal; lia) ltac:(rewrite Q15; f_equal; lia) ltac:(rewrite (Hfr1 (10%bv : reg) eq_refl); exact G10))
        as (R' & M' & Hms2 & HM' & Hfr' & MF' & RC').
      exists R', M'. split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      split.
      { replace (fillo (is_lens s) i (S k)) with (fillo (is_lens s1) (i + 1) k) by (subst s1; destruct s; reflexivity).
        replace (iset_lens s (fillo (is_lens s1) (i + 1) k)) with (iset_lens s1 (fillo (is_lens s1) (i + 1) k)) by (subst s1; destruct s; reflexivity).
        exact HM'. }
      split; [intros rg Hrg; rewrite (Hfr' rg Hrg); apply Hfr1; exact Hrg|].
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
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x70c))) M s6p_rom) (mkst R' (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x758))) M' s6p_rom)
      /\ LMEM v (mkW s2 c r) M' /\ RETC v (mkW s2 c r) M' /\ TREG r R' /\ MFRAME v (ir_put r) (ir_put r) M M'.
  Proof.
    intros s c r R M Hmode HP Hge HM HRC HR. cbv zeta.
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    destruct HR as (HF & HV & G26 & G15 & G8). pose proof HV as HV0. unfold LVR in HV. destruct HV as (G9 & G18 & G1 & G22 & G23). open_fix HF.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z_lt_le_dec 18 (is_have s)) as [H19|H18].
    - (* [comment removed for export] *)
      hide_disj_inflallp. arm_symex ilL2 6%nat [true] (@nil (option expr)) [(15, EVar 45%nat)] [(45%nat, 32)] v r [is_have s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x70c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2S1" G end.
      assert (E19 : is_have s = 19) by lia.
      replace (iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19) with s
        by (rewrite E19; change (Z.to_nat (19 - 19)) with 0%nat; cbn [fillo]; rewrite <- E19; destruct s; reflexivity).
      exists R1, M. split; [by_run Hms1|]. split; [exact HM0|]. split; [exact HRC|]. split; [| apply MFRAME_refl].
      unfold TREG, LVR, INF_FRAME, A6P_JTAB. unfold A6P_JTAB in G24. regs_via Hfr1; match goal with |- ?G => idtac "TREG1 LEFT" G end.
    - (* [comment removed for export] *)
      hide_disj_inflallp. arm_symex ilL2 14%nat [false] (@nil (option expr)) [(15, EVar 45%nat)] [(45%nat, 32)] v r [is_have s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x70c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTL2S2" G end.
      symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (10%bv : reg) as Q10.
      destruct (ll2_fill (Z.to_nat (19 - is_have s)) s c r R1 M (is_have s) ltac:(lia) ltac:(lia) Halen HM0 Hput
                  ltac:(rewrite (Hfr1 (8%bv : reg) eq_refl); exact G25) ltac:(rewrite (Hfr1 (22%bv : reg) eq_refl); exact G21)
                  ltac:(rewrite Q11; unfold A6P_ORDER; f_equal; lia) ltac:(exact Q15) ltac:(rewrite Q10; reflexivity))
        as (R' & M' & Hms2 & HM' & Hfr' & MF' & RC').
      exists R', M'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
      split; [exact HM'|]. split; [apply RC'; exact HRC|]. split; [| exact MF'].
      unfold TREG, LVR, INF_FRAME, A6P_JTAB. unfold A6P_JTAB in G24.
      repeat match goal with |- _ /\ _ => split end;
        lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr' n eq_refl), (Hfr1 n eq_refl); assumption end.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Callee6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflNeed6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflA_Match2p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflDec6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflA_Dist3p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.Callee6ip.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflMem2p.
Import InflA_Cl1p.InflArmLib6e.
Import InflA_ClSp.InflA_CodelensS.
Import InflA_Cl1p.InflA_Codelens5.
Import InflA_Cl2p.InflA_Codelens6.
Import InflA_ClSp.InflA_LenlensS.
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
  LFIX v R /\ LVARS v (mkW s c r) R /\ getr R 13 = zw (is_have s).
(* [comment removed for export] *)
Definition codelens_core_stmt (v : icv) : Prop :=
  forall s c r R M,
    is_mode s = CODELENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> HREGc v s c r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x7c8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_CODELENS ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.

(* [comment removed for export] *)
End FXG.
Strategy expand [ll_call].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma cd_S1_alt : forall s (t : Z * arr * Z * Z * arr),
  iset_work (iset_codes (iset_next (if 120 =? 120 then iset_lenbits (iset_next (iset_lenbits (iset_lencode s (CDyn 0)) 7) 0) (it_bits t)
                                     else iset_distbits (iset_next (iset_lenbits (iset_lencode s (CDyn 0)) 7) 0) (it_bits t)) (it_table t)) (it_tbl t)) (it_work t)
  = cd_S1 s t.
Proof. intros s t. cbn [Z.eqb]. unfold cd_S1. destruct s; reflexivity. Qed.

Lemma ll_S1_alt : forall s (t : Z * arr * Z * Z * arr),
  iset_work (iset_codes (iset_next (if 136 =? 136 then iset_lenbits (iset_next (iset_lenbits (iset_distcode (iset_lencode s (CDyn 0)) (CDyn 0)) 7) 0) (it_bits t)
                                     else iset_distbits (iset_next (iset_lenbits (iset_distcode (iset_lencode s (CDyn 0)) (CDyn 0)) 7) 0) (it_bits t)) (it_table t)) (it_tbl t)) (it_work t)
  = ll_S1 s t.
Proof. intros s t. cbn [Z.eqb]. unfold ll_S1. destruct s; reflexivity. Qed.
Section SegT.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis ITABLE : itable_run6p.
  Hypothesis CCORE : codelens_core_stmt v.

  (* [comment removed for export] *)
  Lemma llt_segB : forall s c r R M ret,
    is_mode s = LENLENS -> RINV (cv_NI v) (cv_NO v) r -> ir_ret r = 0 -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
    (ret = 0 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (iset_mode (iset_have s 0) CODELENS) c (irset_ret r 0))) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> BREG v s c r ret R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x78c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (llB_res (cv_flush v) s c r ret) R' M' pc'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Llp ()) [] "#FyQp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp'2p'3p'4p'5p'6g0000S10g001PS11g002hS12g004@g004lS13g005JS14g005oS15g006TS16O1O1S17O1S18g0079S19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g007\S1BQ!sv&;!sd%CO1pB1!u#$Dg008>S1Eg008\S1FQ!s1$96S1Gf5O1g00:NS1HO3g00;fS1Ig00=9S1Jp,1v!sF$>ES1K!s4%f4O3Q!sj'?QS1L!sj&@hS1M!sj$AFS1N!sJ%f3Q1MO3S1OQ!s9,g00A`S1P!ua%3!s=-B>S1Q!s=&O2O2!sA&4Q!t$&B\S1RQ!tg'Q!tb'g00D1S1S!s4+E=S1T!s4+FKS1Ug00G`S1Vg00I:S1Wf:Q1MO2g00JTS1XO2f9g00KmS1Yf8!sA$O3O5!vb%g00MGS1Zp,1vQ1Uf:f9f8O3f6!tc$NTS1[!sA';f:f9O3f7!sA$O_S1\!sA'<f;f:O3!tB$Php,1vf=!s;$8f:O6g00RDS1]!ui$@g00R_S1^f;g00S`S1_Q18Q1P!y7/`g00TCS1aO3S1b!s}$T_S1cg00UcS1dg00V@S1e!u~+WLS1fO2S1gO1S1hO3Q!t='Q1^f;Q!t3,!z5$iQ!t%%jO2Q!s|$X\S1k!st%O1S1l!sg>!{0%!{U$mO1S1nO1S1o!sw&p!sw$!sN$4!{^-4!s+1!s%/!uh&qO1S1rO1S1sO1S1tO1S1u!sA%!tb$O1S1w!s/'xO1S1y!trA4!tr&zO1S1{O1S1|!tr&}!uk'YgS1~Q!un'!uS-!se%mO1S20!tB%O1S21O2S22O1S23!tI>4!sh-!uR%24O1S25O1S26O1S27!tV%28!tV'ZDS29!|=%!s{=!sr&:!sc&;O2Q1^g00[SS2<!u8&2;O2S2=!so>:O1S2>!sj&?!sj$Q!se,?O2S2@!se$g00\_S2A!{H'>f=f<O3f;!~3&!t$4!vL$B!t$&C!uQ$f9!~K'!s$,g00]kS2DQ1AQ1AQ2DQ1!s%$2DQ1E!s%$]g00^ES2Eg00_HS2Fg00`OS2Gp,2fxf?g00aPS2HQ1?!wy-4!yu15!s57;O1S2IO1S2J!xD,K!s1'!s$,S2LO2S2Mf>g00b6S2NO5Q!tN'2Q!tI$f0O2S2Of1Q2NO5S2P!~s$cAS2Q!vQ'BfAf@O3S2R!so$dPS2Sg00emS2!#4o%!sI%f=O5f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f0!wQ,=Q1bO2Q!~Y4>Q!~C%l!s>5!}b$y!s>5}O2Q!{I4>Q!zn&Q!zi6>!z8$Q!z84>!yi$Q!yi&Q!yd,Af@f?O3f>!yd/>Q!yN'<!yN5!s~0?!uK:?!uK:?!uK:?!uK??!uK:?!uK82Rf?!uC/?!uC+=!uC3Q!{d@Q2EQ2F!z,+CQ2MfB!y{$Q2PO3Q!yv,FfEfDO3S2UfBQ2SQ!yl+!s?$fA!yl/!ye'!y_'!yY7A!vt$S2V!vw$S2W!um0B!vz:B!vz:B!vz?B!vz:B!yG;EfDfCO3fB!w&/B!w&+@!w&4!s|/C!u1:C!u1:C!u1?C!u1:C!y,9UfC!u%/C!u%+A!u%1!y'PGQ2MfF!y'8JfIfHO3S2XfF!y'0!s?$fE!y'SE!vZ:F!vZ:F!vZ?F!vZ:F!xe;IfHfGO3fF!vb/F!vb+D!vb2!sz/G!to:G!to?G!to:G!xK9XfG!tg/G!tg+E!tg/!xIPKQ2MfJ!xI8NfMfLO3S2YfJ!xI0!s?$fI!xISI!v@:J!v@?J!v@:J!x1;MfLfKO3fJ!vH/J!vH+H!vH0!sx/K!tU?K!tU:K!wo9YfK!tM/K!tM+I!tM,!wmPOQ2MfN!wm8RfQfPO3S2ZfN!wm0!s?$fM!wmSM!u~?N!u~:N!wU;QfPfOO3fN!v-/N!v-+L!v--!sv/O!t6:O!w69ZfO!t-/O!t-+M!t-'!w4PSQ2MfR!w48VfUfTO3S2[fR!w40!s?$fQ!w4SQ!u_:R!vo;UfTfSO3fR!ug/R!ug+P!ug+!st/S!#H:%\!sw$S2]!v[/[fS!sr/S!sr$S2^Q1cfQ!su%!v\PWQ2MfV!v\8ZfYfXO3S2_fV!v\0!s?$fU!v\SU!vD;YfXfWO3fV!uP/V!vD+T!uM&!u|-_fW!sR/W!sR+U!{k$!uwO[Q2MfZ!uw8^f]f\O3S2`fZ!uw0!s?$fY!uwJ!u_,\f[fZO3fY!u3/Z!u3+XO1O3f1!u\+`f[!z#2\!#Q}3:O1S2aO1S2bO1S2c!#Mz%d!sx$g00g<S2ef]O1!~|4!sr/4Q!sj%fO1S2g!sj&h!#3_$1~g00hTS2ip!#VO&i`S2j!s{$2!s}?!sz%k!su&l!ta'k7S2m!taF1zO1S2nO1S2!#V@%2p!sj'lOS2q!sjD5Q!#S`$rO1S2s!sj&t!sj'mgS2u!sj,!tS:4Q!#TQ$vO1S2wO1S2x!so&y!v>-o?S2z!v>'10KS2{!v>,!#>&W`Q2Mf_!zV8cfbfaO3f_!zS0!s<$f^!}LS^Q!yC&Q2ef_!vo6_Q!xx,Q!xs'Q2jf`!xn8_Q!xX&Q2m!sI$!sG6!#[O%2q!sG;!wj%Q2u!sG,!sD-!w?+Q!w:'Q2{!t],!#>o7`!u<;a!u<8`!u</a!ts6`!u</!sG:!u<,a!u<3`!u<;a!u<1!yIPdQ2Mfc!yI8gfffeO3fc!yI0!s<$fb!yISb!vj;c!vj8c!vj/d!vI6c!vj/!sG:!vj,d!vj3c!vj;d!vj2!sy/d!tc/e!tB6d!tc/!sG:!tc,e!tc3d!tc;e!tc/!xMPhQ2Mfg!xM8kfjfiO3fg!xM0!s<$ff!xMSf!v9/g!up6g!v9/h!sG9!v9,h!v93g!v9;h!v90!sw/h!t@/i!t@6h!t@/i!t@3h!t@;i!t@,!wQPlQ2Mfk!wQ8ofnfmO3fk!wQ0!s<$fj!wQSj!un/k!un6k!un/l!un3k!un;l!un-!su/l!su/m!su3l!su;m!~V+!vcOpQ2Mfo!vc8sfrfqO3fo!vc0!s<$fn!vcSn!uK/o!uK3o!uK;p!uK'g011cp,1vp,1CO2g0130!#j9/!#>n+6O1Q1ag0140S2|!s<-O2dO3S2}O2O1g014S!sv,Q1]g015_S2~Q1~Q1~g016;Q1f!t9$7KS30O2Q!#r,&!sV'8]S31!s<+g0199S32Q1`!t@$tO1S33O2S34O!#vK%g019VS35!sZ+!sO$<O1S36O2S37!#wW$38O2S39!tJ$:6!tt0Q31Q1Mg01;BS3:!t]'S3;!sB'~Q!s='!#p=05Q1qO1S3!t;$=O1S3>O1S3?O1S3@O2S3AQ!tv,Q35!sm-iO2S3B!ti&CO2S3DO2S3Eg01<N!tl6!#qg'O2S3F!tg,!#q~;!s/$!tY%G!y1$!s$&S3HO2S3I!th2!sn+!vS%J!th&KO2S3LO2S3Mg01=Y!th7!yr'O2S3N!th,!z1+!#z|&O2!tB$S3O!|A$~Q2>!sB-S3P!s_$!#{Q&!xb,sO1S3QO2S3RO2S3SO2O2S3TO2S3Ug01>e!tc8i!t#,V!tc-!#=k&!#|X&!tc+W!tc&1M!sB-S3X!s_$!s7&Q!tP%YO2S3ZO2S3[O2S3\g01@1!tS1!so$g01A=S3]!st,^!yh-!s=&Q!#}|&!tX&Q1N!#4h&E!sB+!wT&_!wv']!s=-!t?%!y>,!su,2~!sg,!vm%2oO2S3`!#9}&!sX%!to,!zg-!t0'!x}%a!t8&!s$%S3bO2S3cg01BI!un6!#5/'O2S3d!xX$!s7&Q1P!#K<$3eO2S3fO2S3gg01CX!sm7!$%$&O2!tx$T!uA01PQ1!||$hO2S3i!tf%jg01Df!sr1!wT-F5S3k!sz/!s4'Q!sg%!sU2GAS3l!sU0l!sU4!sR'HMS3m!sR0m!sR0O2O2g01IZp!#6n-JjS3ng01KF!s=0LSS3o!#33+3@!s<$M`!uO-3o!}i-H!sF$Nm!sF/!x{%!|m-pQ3o!}K7!$+@&1P:!sf5!{p-q!sf$!|N5!sf+QG!tn1!{H6g01RT!ua0SbS3rQ1dQ1gQ30O2S3sQ1~Q1f!s4&t!u}04g01T!#:Q,Q3rQ3sQ3t!v'04g01V!}G/3p!sO,!ux54!u8+W?!s[/q!s[-!um4!s[,XM!t^7!us54g01Y[!sR2!uR,!u84Zi!sR=!u;6g01\7!sX>!u85g01]E!sX=!u89^!#=w-!vv%!u/-!v|@_ap!v|3!sa0!w&>`o!tv1!s^/!tv9b=!sX1!tg4!v0:cKp!uV3!sa5!tA6!ty+d!#;j-!u\%!t84!sg@eg!sg-2~!#@e+!#5N+4Q2n!#=b$uO2S3v!|X$g5!s^13IQ3s!s@$hES3wp!#EX$p+0!s'%Tp+01SO3p+01Qp+01J!uv$iRS3x!s:$O1g01jdS3y!sa-V!sf,O3S3zp+01Rp+01K!sd$l0S3{!s:$!wi+g01m?!yo-!#;T,|g01nIS3}g01ocS3~Q3zO1g0217S40!sN'O4g022C!tS-W!tX,O3S41!u@$p+01L!sR$3QS42Q2F!s=$Q22Q1`g024TS43Q43g0253S44!v^$45!#CW3nO1S46O1S47O1S48!sN%9g025RS4:Q1Eg026dS4;Q3~Q4!#B4$2O7g028<!ts-X!tx,O3S4<p!w:'MO4Q!tn+T!#CJA26!#CB-O2S4=Q1`Q!u-52bO1S4>O1S4?!u%%@O1S4AQ!u%'9JS4B!u%$<!u%-:b!u%-Y!u-,O3S4Cp!xZ'N!u%/U!#EMB4Q!$8N+!u-,DQ2>Q!wH$Q45O1S4EO1S4F!sg-!$8R-{!sg1S4G!u?+<1S4H!u?$C!u?-=J!u?-Z!uD,!{G%!yC$O!y4$>WS4IQ3_O1S4J!uL,W!}J-!#L^%43Q44!}Z-!tP+?0S4KQ3~!t<&[!tA,O3S4L!td'!~0'2@!tj%4Lp!y%'P!vo/W!#3h,!tI3J!tI2AVS4Mg02BoS4NQ!t:,g02D!|1/\!tg,O3S4Op!xH'Q!tH/X!#4I,!tH22jg02EPS4PQ4OO1!tQ-FdS4QQ4N!s>&!tL&H>!tL-]!tQ,O3S4Rp!wU'R!wI$I!uL$!s;$!sn$R!#QC$2JV!sj-^!so,!x2%!w$$S!sg$KbS!#Pw%!uW$2g02M1!sb-_!sg,O3S4!},$!v'$T!se$N?S4U!uy&[!{4$gQ1PQ47O1O2!zb'!s%%FO1S4VO1S4WO1S4XO1S4Yg02OAS4ZQ4PQ4T!u{$5g02PX!tQ-`!tV,!u5%!v,$U!tN$QgS4!t]$\!#>k$!us$Rk!sd-a!si,!sd%!v#$VO4Q!s_%]!#AL/3g02T:!se-b!sj,!se%!v&$W!se+^!#?S/3g02UI!se-c!sj,!se%!u>$X!se+_!#<&53g02V!uw/d!sp,!sk%!uE$YO4Q4J!sn&a!#;N53!|D%!sR$Q!$Jd'p+01e!s|,!sw%!tk&YQ!$Jp'p+01f!sR,!#M2'N!s%'!#V-$2WgS4!wV$g!{`&7O1S4]!#Y4%EQ!sC16!#\>0!sE0MO3S4^Q2~Q1ig02Y?S4_!sC&O2S4!#N$%N!s_5`O3!s>72:!s>93e!tk:qO1S4a!#NZ&S4b!#L4'!#PV-!tc+!u$$!t/,1G!s>&g02ZXS4c!t4+!s@/[mS4!vk$S4e!t,%4`Q2~!s|-2o!tN%Q1NQ3_!#M-&!#3Y&!v0,!#R52!#@a$!sG-!#iI,g02]AS4f!tY,O1!uN'!x6&^QS4g!uP4!uk+!sA,!$SI&S4h!u5$e!sI'Zp+01eO1Q2m!s0&!#e{&!so$4hQ4^!ui&b!uM%g02_jQ3RO1S4i!t2,!#MI$!tA,3R!#O\&O!#fr,Eg02`GS4j!tE'!#GM'!#d+$!vV$4iQ1L!t\'!#NH$!s5'!s}&!sR,!uP&g02a]S4kp+01fO!#UR%!s5+Q2x!s\+!v[,c4S4l!v[1!v2%!s;,!{c0g02dPS4m!y10e\S4np!xM3!sG-g4S4o!{:5h!{j:h!{j:h!{j7hO1Q!{b,!#3?$!w</O!#nGQ!sz$Q2M!u4$!#f=6p+01!vs$!x-$i!#4-$!#nY/!sH2p!wG$!#fUI!#4T/!uY&iO1Q!#4G3i!#4G@i!x>'2~Q1i!|l&!#m#$!#4<5i!wP:i!wP:i!wP7i!wP0!#41=j!#419jO1Q!#4+3!s;$!#4#%pO!#Ye'i!sr,!{O&!t%+!#46Ej!#46Bj!#461Q!#41'j!#412!~N&j!#4+<j!#4+0q!sv$p!sI'Zp!{Y'm!s0&!#4+0q!w'0!t5'!~$1!sC/!x56j!x5:j!x57j!x50Q!#4='!uB+!#5<-j!#5<<Q!#57$h!#57Bh!#570h!#57<!#4{%i!#520i!#527!#4p%j!#5,6j!|I5!#5$'!ut$np!y:3!sB,!#4v5k!w=:k!w=:k!w=7k!w=0S4r!#4y9!|c;k!|c:k!|c7k!|c-s!|c5k!|c1k!|cIk!|cCk!|c<k!|c:k!|c=k!|c1t!sv$s!sI'!|c$i!|c+i!|c3t!x/5!|c+4rQ!{[2k!{[1k!{[Di!{[Ci!{[1i!{[Dj!{[1j!{[?k!{[7k!{[>k!{[+k!{[4k!{[:l!{[:l!{[:l!{[7lO!#=SB!#=QRl!#=Q%k!#=Q:op+01!ub$m!#=Q$k!#=Q2!sH-p!w1$!#=QI!}L7m!}L:m!}L7m!}L+!}I5m!}I1m!}IIm!}ICm!}I<n!}I:n!}I=n!}I1u!sd0!s|+!un5n!un+!su'!}u$l!}u+l!}u3u!y\0nO!#;Z=n!zf:n!zf:n!zf7nO!#;Z>n!~}1n!~}Dl!~}Cl!~}1l!~}Dm!~}1m!~}?n!~}7n!~}>n!~}+n!~}4n!~}:o!w=:o!w=:o!w=7o!w=0S4v!#3$7!zt/o!zt:o!zt=o!zt1w!zt6o!zt7o!zt9m!zt+m!zt3w!v@5!#9k+v!yl3o!yl1o!ylDm!ylCm!yl1m!ylDn!yl1n!yl?o!yl7o!yl>o!yl+o!yl4o!yl920!yl9!s>$!yl6!s>$!yl3!s;$!#9k>!#9iQ20!#9i%o!#9i923p+022p+021!#9i$o!#9i1!sH/!w/%!#9iH!{]'21!{]922!{]<!sA%!{],x!{]5!sI$!{]3!s;%!{]4!wH%m!s0&!{]1x!wD02O!#7S<!sC%!xN62!xN:2!xN72!#7S>22!|e0!sh%!|e?!z2%!|e>!ug$!|e,!z2%!|e?!wt$!|e,21!|e>!x0-!s;3!|e9!ut%n!u`,!x&4!|e63!w=:3!w=:3!w=73!#7S1y!|h6!z`53!z`=3!z`1z!z`63!z`73!z`91!z`+1!z`3z!v+5!#7?+y!yX33!yX13!yXD1!yXC1!yX11!yXD2!yX12!yX?3!yX73!yX>3!yX+3!yX43!yX:4!yX:4!yX:4!yX74!#7??!#7=R4!#7=$23!#7=:7p+026p+025O3!sP&!#7=0!sH-p!w,$!#`SL!{--5!{I=5!{I1{!{I65!{I75!{I93!{I+3!{I3{!w005!#7'>5!x::5!x::5!x:75!#7'?5!|Q15!|QD4!|QC4!|Q14!|QD5!|Q15!|Q?6!|Q76!|Q>6!|Q+6!|Q46!|Q:7!w=:7!w=:7!w=77!|QA!vt25!vtC5!vt15!vtD6!vt16!vt?7!vt77!vt>7!vt+7!vt47!vt:8!vt:8!vt:8!vt78!vt>!#4ER8!#4E%7!#4E:;p+02:p+029!#4E$7!#4E2!sH-p!w'$!$UIL!xh'7!xhC8!xh18!xhD9!xh19!xh?:!xh7:!xh>:!xh+:!xh4:!xh:;!xh:;!xh:;!xh7;!xh?!vT59!vT19!vTD:!vT1:!vT?;!vT7;!vT>;!vT+;!vT4;!vT:<!vT:<!vT:<!vT7<!vT<!|<S<!|<&;!|<;?p+02>p+02=!|<%;!|<3!sH-p!w%$!#`]K!xH/;!xH1;!xHD=!xH1=!xH?>!xH7>!xH>>!xH+>!xH4>!xH:?!xH:?!xH:?!xH7?!xH=!u~:>!u~1>!u~??!u~7?!u~>?!u~+?!u~4?!u~:@!u~:@!u~:@!u~7@!u~:!{FS@!{F&?!{F;Cp+02Bp+02A!{F%?!{F3!sH-p!w#$!{FO!wr1@!wr1@!wr?B!wr7B!wr>B!wr+B!wr4B!wr:C!wr:C!wr:C!wr7C!wr;!uK5C!uK7C!uK>C!uK+C!uK4C!uK:D!uK:D!uK:D!uK7D!uK8!z=SD!z=&C!z=;!u?$Fp+02E!z=%C!z=3!sH-p!x8$!#M:R!w&$E!w?7E!w?>F!w?+F!w?4F!w?:G!w?:G!w?:G!w?7G!w?9!tj/G!tj+G!tj4G!tj:H!tj:H!tj:H!tj7H!tj6!y%SH!y%&G!y%;Kp+02Jp+02I!y%%G!y%3!sH-p!wU$!#cTI!v^'I!v^+I!v^4J!v^:K!v^:K!v^:K!v^7K!v^0S4|!va&1!$6T5!sS%]!sh6!zq2!sE4M!$6T02KO!$6T&4|!#7=&M!sW&L!#78'!s5'Q4aO2O2fQ!ta6L!ta7L!taAL!ta7!tE$S4}!#5}$!t64M!t67M!t6AM!t67M!uq%!ul3N!ul1N!ul+S4~!#3B/!sE,!t\3N!t\3!sZ1O!sZ7O!sZ/!tb3P!tb1P!tb,50!#Ms+!sB,]O3g02hJS51!s@$]Q!}#&~Q1Mf0O2S52Q2~f0!sm&i231z!{t$3S5!sa$hS54g02iHS55O1g02j4S56Q!s3'TS57Q1E!s3$k2S58!s3+PS59g02l4S5:!s;'l_S5;g02m>S5<Q5<g02m^S5=g02n>S5>Q!sQ&Q5;Q!sG$Q!sB%bS5?!$Cq$oMS5@!u;$MO2S5Ag0300S5BQ!s<%4]O2S5CO4g030WS5DO7Q!s}9Q!sx$Q5CQ!sc,aO2S5EO4Q5DO7O7g0317!sb,=O2S5Fg031Yf0f2g032KS5Gg032eS5Hg033ES5IO2S5JQ1FQ!s9%ef0f2O2Q5IO3dg034Q!u4%f1O3O4S5Ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!y$-]!xy&]!}D'0i277__arith!sT$7!xz&QO1f0O6i283Xw1!xN$8f0O1!yG4!z7,!yG%!s6&Q53Q54!xc$Q!xk&Q!xf&Q!xa&Q59!w,9!wD@A!wD,!tI'2S5L!wI&!scBL!sc$!wv,Q5FQ5K!vf%!vZ%!vQ3!t2+!s6$!uR&!v['!vP7!vI,n20010!s#$211000!s'$i291H!sK$9!vn%]!~^5!#3u2N!u[%M!#4L4O!sU7O!sU%NQ!~@4Q!sU7R!uU$!x+&M!x#~5BQ5A!woIA!wo0S5O!wrH!~?$P!{S'!}R$Q!wn4SO1f1O6i2:2_!wO%:!wz&1f0O2!w|-12!s/&!wu,!xB9!x=/!#:x4!#=u6L!#=u9L!#=u6L!#=u/!#:s6!t17M!t1:M!t17M!t1-Q!#:K$!zS3`!~A,`!~<~!~<,`O2S5R!yFIR!~7U!t,$S!s4$`!~09O!~03!#=X6!w%7N!w%7N!w%/!#=m5!so7O!so7O!so+Q!#=Y7!so$!wp%2:!wp~!wp+2:O2S5T!wpIT!wpT2:!#6|$2:!#6wI!vd3P!vd7P!vd,!sU2Q!sU7Q!sU&!#B=2R!#B=0R!#8l,!sf0R!s{'!w_%3e!w_~!w_+3eO2S5U!w_IU!w_T3e!uq%3e!w_9S!w_5!v02!vp$!#E?%a!v0_O!uSBE!uSN5Q!x>$a!uKJ!#8aB!sFy!zF3K!zF1K!zF+Q!#[t%!#>v'!#M?&!#W^%!{b'!#Q]$LO!#}L5!s;$!$Hn,4}!t7$!so+2oO2S5V!#5/&!$Hb8!#Oy%!s~&!$Hb5!sG%!t4,!uT&!#N-+!tC,M!tC&O2fN!uS6N!uS:N!uS7N!uS25M!t6,NO!$K40!t62O!t6:O!t67O!t63N!t6,O!t6+!v^>P!v^CP!v^=Q!v^1Q!t>+!#V#$!$O+%!uQ-P!uQ:P!uQ7P!uQ2!so/Q!so:Q!so7Q!so+!u~>R!u~CR!u~=S!u~1S!u~6!u2-S!u2:T!u27T!u2GU!u2CU!u2/Eg0350S5WQ55g035PS5Xg036<S5Y!sD%6e!s-%7N!sx$!$0`%2g037oS5Z!uA$!%$b$O2O3Q!s8&4O2S5[O3g038XS5\O2S5]!#6y&O3S5^!#6~&g039DS5_Q1Ef1O2S5`!#70&g039bS5a!#:?Sg03:FS5b!u#$6O2S5cg03:iS5d!#J<+S5eg03;PS5fQ5<!#;P`c!sz+g!sVBc!#@a,oO2!s^+hO7S5iO8!#9':i2;4__x!#S+$;!uO$FQ1Ef0!yT$S5j!zE+!vc%kQ2~f!z8'S5l!z;%pB112;f0!xx&WO1f3O2!#9r$i2<3_H!#8c$<!#Kz$i2=1E!s1$=!#L#F!tQ'i!#3T/!{p+P!#40FQ!z|CQ!z|0!#=c4!yT+Q!yO;!xUW!#JL$iO2S5m!x`0Q5hO7Q!yY+!x0>!x$-!vE&f0O!#]}%!v5&!wm:SO1f2!wm'!w`%!w[&!#=qB!w{<!#4c2!#<#$5VO2p+02FQ1I!%51+!%,Y&p+02K!#iM&!sG;L!#F=-2{p!#<G'!s;,e!s;0!xY&~!sS,!sH1!$0W/!sh&j!s}7m!s}:!sS'!sH1K!s}/!#77%!sP+!$1t6!sd+!$>N%!#>m+!s5'!%N1,!tg,d!sF-!tO/!u:2!u=,u!s>,31!s5,Q3h!#9c02q!sO1!s5'!%VG&!sn,!s$9!#obRP!#ob%O!#ob:Sp+02Rp!}Y$3!sP&!#ob0!sH-p+02N!&$TJ!yb-O!yb7P!yb:P!yb+P!ybBP!yb7P!yb:P!x9+P!ybBP!yb@P!yb+P!yb1P!ybB!tO3!u:2!yb2P!yb1P!yb<P!yb1P!yb2P!yb>!wW2Q!wW:Q!wW+Q!wWBQ!wW7Q!wW:Q!v-+Q!wWBQ!wW@Q!wW+Q!wW1Q!wWB!tO3!u:2!wW2Q!wW1Q!wW<Q!wW1Q!wW2Q!wW;!~9ST!~9&S!~9;Wp+02Vp+02U!~9%S!~93!sH-p+02R!~9Q!y%$S!yK:T!yK+T!yKBT!yK7T!yK:T!wz+T!yKBT!yK@T!yK+T!yK1T!yKB!tO3!u:2!yK2T!yK1T!yK<T!yK1T!yK2T!yK<!w@5U!w@+U!w@BU!w@7U!w@:U!uo+U!w@BU!w@@U!w@+U!w@1U!w@B!tO3!u:2!w@2U!w@1U!w@<U!w@1U!w@2U!w@9!}cSX!}c&W!}c;[p+02!u^$Y!}c%W!}c3!sH-p+02V!$LRO!y4+W!y4+W!y4BX!y47X!y4:X!wc+X!y4BX!y4@X!y4+X!y41X!y4B!tO3!u:2!y42X!y41X!y4<X!y41X!y42X!y4:!vi2Y!vi7Y!vi:Y!u@+Y!viBY!vi@Y!vi+Y!vi1Y!viB!tO3!u:2!vi2Y!vi1Y!vi<Y!vi1Y!vi2Y!vi7!|uS\!|u&[!|u;_p+02^p+02]!|u%[!|u3!sH-p+02Z!#;ZP!vI$[!x]7\!x]:\!w4+\!x]B\!x]@\!x]+\!x]1\!x]B!tO3!te+!x]8\!x]1\!x]<\!x]1\!x]2\!x]8!vR2]!vR:]!u%+]!vRB]!vR@]!vR+]!vR1]!vRB!tO3!te+!vR8]!vR1]!vR<]!vR1]!vR2]!vR5!|/S`!|/&_!|/;cp+02bp+02!%[N$2_!|/3!sH-p+02^!|/Q!vS$_!xF:`!vu+`!xFB`!xF@`!xF+`!xF1`!xFB!tO3!te+!xF8`!xF1`!xF<`!xF1`!xF2`!xF6!v;5a!tj+a!v;Ba!v;@a!v;+a!v;1a!v;B!tO3!te+!v;8a!v;1a!v;<a!v;1a!v;2a!v;3!{YSd!{Y&c!{Y;gp+02fp+02e!{Y%c!{Y3!sH-p+02b!#BYS!vH$c!v^+c!x/Bd!x/@d!x/+d!x/1d!x/Bd!tO+d!x/-d!x/:d!x/1d!x/<d!x/1d!x/2d!x/4!ud2e!ud@e!ud+e!ud1e!udB!%b]'!s_'j!s2,!ud5e!ud1e!ud<e!ud1e!ud2e!ud1!zkS!%^f%2!%^f:2kp+0!u@%!%^f$2!%^f2!sH/p+02f!$orUg!wX@h!wX+h!wX1h!wXB!%Z1'!s_'j!s2,!wX5h!wX1h!wX<h!wX1h!wX2h!wX2!uD2i!uD+i!uD1i!uDB!%Rj'!s_'j!s2,!uD5i!uD1i!uD<i!uD1i!uD2i!uD/!ytS!%O1%2!%O1:2op+02np+02!%O1$2!%O12!sH/p+02j!$e2O!sZ%k!w8+k!w81k!w8B!%L,'2l!w8-l!w8:l!w81l!w8<l!w81l!w82l!w80!ta2!%Er'2m!ta-m!ta:m!ta1m!ta<m!ta1m!ta2m!ta,!xqR3!%B9%2!%B9:33p+032p+03!%B9$2!%B92!sH/p+02n!#D/M!vU'o!vU+o!vU-o!vU930!vU030!vU;!sO-!s5'!vU/!sE%O!~d2!t4+1!t411!t4<1!t411!t421!t4'!waS!%6]%3!%6]:37p+036p+03!%6]$3!%6]2!sH/p+032!$o`P!v$'3!v$13!v$<4!v$14!v$24!v$'g03<!s>-5!sw$!$=$D!$Sw@g03<YS5nQ!$I@,!$<i93!$VK'Q1`!$<f,!tPa!$AE-hO2S5o!tVC!vZ%!sS%p!tT'O5!w1,!v8%!vr%!vh/!$U~$3iO!$3U%g03=@S5q!sH41Q!$KG'r!xB07!sF-!t$/8!wj%!$$P'000Q5SQ3ng03=hS5s!sQ,9O1f1O3pB0000i2>2Ha!yZ$>!sW%!uT'2!sX0!t'0!sR$!u'$!uz%tQ5rQ5p!te'iO2S5u!tY/S5v!t'&!tW%3h!tP,!tJ%S5w!tM1!sk$x!tA/S5y!}+'EQ5WQ55Q5XQ5Y!s5$!$4f$VO2S5z!s:1EO2S5{Q5[O3O3Q5\O2!$4w+!$4t,>LS5|!s]$_Q1Ef2O2S5}f1!s5&3O2S5~O4S60!$-`C!$5HTQ!$5C%!'Sr%2S61Q5nQ!zG+S62!$-c+!snF4!sn+3Q5ng03>jS64!sG$RQ1?O3S65!$Fg&8!t$,!$1$P!$6&EnQ63!$Gw,!t6Y!}rE61!}g'62!t6/!u/`!v?'S66O7S67O8O8!$2}Bi2?4__x!#79$?i2@4__x3!s4$@!zy,31f!~|%S68Q31f3!{S%69!$qJ&]Q5k!sL$f!$@10!zD$6:!sZ&!#7p'6:Q69!~Y1!$47-!s+$?!s+$@f0!~60!%1q$!s2+!#8M%;O1f5f6f7O6!$9R&A6__sat!#5@$Ai2B!s6%1!s6$Bi2C!s6%!$5;$Ci2D!s6%3!s6$D!s+$9!#9k25!#9k05O!&Zj&p+01JQ!&?h'!&`D$!$m{$Eg03?Mg03?dS6!$74$EO2g03@DS6<!s6%f1f0O4g03@dO3S6=Q!&?s&38Q1~Q1d!&i@/3GO1S6>O2S6?f!|A$@Q4Yg03B6S6AQ1?!'W30HQ18f!#?b%S6B!'`?&i2E1o!w%$Ei2F1r!s1$FQ1]!tK,5Q1~Q6!'Ut-5Q2vO1S6!&H6$1S6DO2S6EQ4Y!#>J'O5!sjA2rO1S6FO1S6!u>$HO2S6IQ4Y!&@O'!shC!&J%&S6JO2S6KQ4YQ1Q!&K82!s/&u!sR%!s$'S6LO1S6M!t2=4?O1S6NO2S6O!t$$x!sR=3>O1S6PO2S6Q!sR$d!#Qr'Q2!wg$R!sc=!uz%SO2S6T!sc$!&MZ=!s%-2w!uH1!uL%UO2S6V!uL>!#6[%W!tu&!wt'!$s0$6X!w:>=!s`%Y!tr648O1S6ZO2S6[!sh:2sO2S6\Q4YQ4=!sJ:36O2S6]!sJ$D!tX;iO2S6^!vG<2JO1S6_O1S6`!u#%aO5!sm6MO2S6b!w6=4Q2I!vq%c!vz$2S6dO5!#I2&!s$1!#H4R:!#H4%9!#H4:=p+03<p+03;!#H4$9!#H42!sH-p+038!#H4J!tb$!#3_-:Q6@Q4YQ!~o,!~j%!~e68Q!~@@8Q!}u@8Q!}X%!}&48Q!|o:8Q!|\%!|K48Q!|8%!{O48Q!{?%!{-48Q!zv%!z]48Q!zR:8Q!zG:8Q!z<%!yn18Q!yc%!y;>!sk/9!viA9!viA9!vi;9!vi;9!vi;9!vi;9!vi;9!vi;9!vi;9!vi;9!vi89!viB!||S>!||&=!||;Ap+03@p+03?!||%=!||3!sH-p+03<!%5RJ!uI';!x]A<!x]A<!x];<!x];<!x];<!x];<!x];<!x];<!x];<!x];<!x]8<!x]C!si/=!vHA=!vH;=!vH;=!vH;=!vH;=!vH;=!vH;=!vH;=!vH;=!vH8=!vH@!{}SB!{}&A!{};Ep+03Dp+03C!{}%A!{}3!sH-p+03@!{}S?!x<A@!x<;@!x<;@!x<;@!x<;@!x<;@!x<;@!x<;@!x<;@!x<8@!x<A!sg/A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#8A!v#>!{;SF!{;&E!{;;Ip+03Hp+03G!{;%E!{;3!sH-p+03D!{;SC!ws;D!ws;D!ws;D!ws;D!ws;D!ws;D!ws;D!ws;D!ws8D!ws?!se/E!ud;E!ud;E!ud;E!ud;E!ud;E!ud;E!ud;E!ud8E!ud<!zWSJ!zW&I!zW;!sD$Lp+03!$cp$3I!zW3!sH-p+03H!zWSG!wX;H!wX;H!wX;H!wX;H!wX;H!wX;H!wX;H!wX8H!wX=!sc/I!uI;I!uI;I!uI;I!uI;I!uI;I!uI;I!uI8I!uI:!yySN!yy&M!yy;Qp+03Pp+03O!yy%M!yy3!sH-p+03L!yySK!w=;L!w=;L!w=;L!w=;L!w=;L!w=;L!w=8L!w=;!sa/M!u-;M!u-;M!u-;M!u-;M!u-;M!u-8M!u-8!yCSR!yC&Q!yC;!s'$Tp+03!'2$$3Q!yC3!sH-p+03P!yCSO!vz;P!vz;P!vz;P!vz;P!vz;P!vz8P!vz9!s_/Q!tk;Q!tk;Q!tk;Q!tk;Q!tk8Q!tk6!xeSV!xe&U!xe;Yp+03Xp+03W!xe%U!xe3!sH-p+03T!xeSS!v_;T!v_;T!v_;T!v_;T!v_8T!v_7!s]/U!tP;U!tP;U!tP;U!tP8U!tP4!x/SZ!x/&Y!x/;]p+03\p+03[!x/%Y!x/3!sH-p+03X!x/SW!vD;X!vD;X!vD;X!vD8X!vD5!s[/Y!t5;Y!t5;Y!t58Y!t52!wQS^!wQ&]!wQ;ap+03`p+03!'0y$3]!wQ3!sH-p+03\!wQS[!v%;\!v%;\!v%8\!v%3!sY/]!sr;]!sr8]!sr0!vsSb!vs&a!vs;ep+03dp+03!'1b$3a!vs3!sH-p+03`!vsS_!uf;`!uf8`!uf1!sW/a!sW8a!sW-!v=Sf!v=&e!v=;ip+03hp+03g!v=%e!v=3!sH-p+03d!v=Sc!uK8d!uK-g03B`S6eQ1EQ6bQ1E!sM,ff0!sL'!t&$3f0Q6?g03C<Q6?O1O6!sR,eQ6?!vF+!%YR%H!st$I!$I`$f0Q4cO3O!%9Q$!%?W'P!#xJ,!#r&$vO1S6f!#r+$g!#v$&hQ1PQ!#xT$iO3Q!t}&h!wC%p-0f0g03C]S6jg03D:S6k!s;$Q3nQ6jQ6ji2G1pn0112G0003100!%4['S6lQ6j!sB$30003001012G!s'$i2H1e!u#$HQ1aQ6if0O6Q!t3%_S6mQ6jf0O2S6ni2I2H!$$E$I!sW$9!up+Q1H!uq&e!%B?$3j!xK%dO6!sK-!s@'!sR&!vc<d!vc46hQ1x!v49!ut$!v&&!s-+jQ!ui,!v,&!ug'0!sE%!sB=!vF9!vA,1x!vA&Q6n!v+=d!v+/k!~h&!v+5!&{&'!v%%!s%$!$6N2{!$6C05O2!$6@@Q!$5oE!%Cz@E>S6o!tA$cQ6!t7$d!$28,!$3CB!$3+E3!srKg!$3If!$4E,S6pO!$3FG!s+$?!s+$!$36,!$\m&!%rS$f1O3Q6:!$2p%2!$2a'2~f3f4O2S6qO!$2jJ2m!x}'!$Nm&!$I8$3kO1fwf{p+01@!$2d&Q!$1v+j!|b&O2Q2~!s5,!$O[/g03Eap+03hQ3iQ5tQ5vQ5wQ5y!$C4d!$7D,!$C%;5u!$Bv&!$4b$!$4X$!$XS$!$?H%5!tl'O2S6r!$4:$6r!'hK&51Q1@Q1cp+03iO!s3%!'xJ%p+03lQ2CO2f0O3i2J1b!wz$Jp+03@Q1c!t&&i!sr%1S6sg03FH!sq&O6!sp0k!+<v$6sO3g03GP!vk$Q!+mB$3H0S6!'&p%!s>+3S6uQ4IQ6u!wH$!sF/k!sF&v!sF$!x>$!#<JO41!#<J$40!#<J944p+043p+042O!s,$0!%z2$HPS6w!|C$g03IgS6xg03JES6yp+03o!uF$!sB$JbS6z!xA$DQ1UQ1V!s|$Q4d!uf$L9S6{!t1$g03MSS6|O2Q1Y!t>$!so$O2S6}O3!vJ$O:S6~g03PVS70!$1<+!s|$Q1W!t#%1MO2Q1XO2S71!t#$Q!sf%n!%HF'0000!$_AL!xk%!w,$7!%uj,1EQ1NQ5j!%U`'f0!$Kr&O3!s8,!&]h&O2O2S7!s?'!%VC&!+sq5!%M]+1!uV75!uV,!ue&!vJ$3Q!+sW0!z//42!+D#&Q35f!$KT$S74!$aX&!|''!$?}&75!|$%75!|$'!yiR7!yi&6!yi;:p+049p+048!yi%6Q5HQ!yd&Q6xQ6yf7!yW&Q!yR5:!yR$Q!yM%9Q!yH-8f7O2S76O3O3Q6~Q!y;;:!y;/7!sm%!s\%!y;Si2K3HrmpB112Ki2L3G1!#6x$Li2M3HPI!s3$Mi2N4Hret!s4$Ni2O3!s3$012!+zU+!yk$!y|$8!s:1!yk1!s9$!yl/Q78!y_N!{z'!|q&!yM?1!yM-!$N`'79O1S7:!yQ/79O2S7;!yJ$9!yJ&S7<f2Q5G!u#%O2S7=O1!{VW6!{V15!u/&4!u/+g03QnS7>g03ROS7?g03SWS7@!#Gv$43g03T]S7A!s\$g03UaS7BQ!#A7$1EQ6?!s/&!$:l'!s5%!'[V'!s5%!y]+!s5&e!t[$!s6,i!sE1j!sE2m!s62q!s62u!s614Z!sF2z!t,1{!sE11MQ54Q1EO1O3S7CO3!s$;g03V>S7D!s0$WES7Eg03XHS7FO4S7GO3S7Hg03YLS7IQ5Ig03ZTS7Jg03[FS7K!'`Y0!s%~!s%'YO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7!sl$ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qg03\NS7rQ1MO1O4S7sQ5WQ!za$]VS7tg03^^S7uQ7KQ!tB%vQ3hQ3@O3S7wQ!s?&!tV$xQ1iQ6ZO3S7yO2S7z!sp+_dS7{Q7vQ6HQ4Y!sX$!u'$|O4S7}!sM%Q!sH&D!sH'!uH$~O4S80!sH1J!sH$r!$CY/!'m_/4!$H%,!$H29!s%~!s%>t!$IO4!s$~!s$+S8!s'$2O4S83Q54Q7?!}=$84O3S85O3S86O3S87Q7=!#7g$g03`lS88Q7GQ7qO2Q!s1&!y=&2O3eQ!#4m+!sA$sO4eQ7>!wn$HQ7zQ86!$_u%4_p+0!'k/$S89Q!$ar'!s>%8!$ar3!s>%9!$ar4S8:!$`?/!sO%:!$ap-pB012>S8;!$am5!sU+O!$am1S8<g03b0S8=!+:r18>!sh&!s='O2S8?!s|'!sH$@!s4'J!t{3A!$bm&3O2S8B!uo,33!uh,4!s\3C!$br03!uR5D!uR14!uC3E!tF'uO2S8F!tF-u!tF,v!tF3G!tF1u!tF5H!tF1v!tF3IQ8=!+@<18J!sT':!v^,K!vr'!sH$L!sH'B!t`3MQ!$hR,4!$Q[$8NQ!$hJ04>O!$hJ74?!yV7O!u[0!sO%@!yV7P!$hE:4@!yV7Q!ty'oO2S8R!tr-o!tk,`!t\3S!t\1o!tU5T!tU1`!tF3U!w9$!+<f/8VQ3^Q!zU,a!tD3W!#RV0!yA%QO2S8X!yA-Q!u-,RO2S8Y!sk1Z!yD1Q!u15[!u11R!u13\Q8=!+-f,!u1$!#C4&!+IV,!u?,7!u?3^!sh$!#Cz%8_Q5PQ5xQ7;!sL1`p-!$R|&!#U:3!$jy$}f!#UE'O4S8a!#[y^Q!#[t$61!$qr&HO2S8bO3Q5Bg03baS8cQ1EQ!s+%5c!sM&6>O2S8dO3S8e!&I\,5Q6G!#7g$fO2S8gO3S8h!#Z^&8i!#[X&g03cDS8j!te7g03chS8k!sB7f4O6S8l!uGP6ZO2S8m!uG$!sB&8eQ5oO3S8n!$ju'!#\BHi2P4__p!#cg$P!wn,2~Q1~f!+@2$S8oQ1dQ1df0!vD&pQ!v+%qO2S8rQ1Nf!&IN$~f2!tl$Q1~Q1df1!sU&s!$iL$8t!}l2!#\e-P!%#$%!$]B$@O2S8u!$\+0!yy$vO2S8w!s<-!ze&p+02gO!u]%7i2Q8!$hV$0!ui%Qi2R!s8'!#]L$Ri2S!s8'!#[P$Si2T!s8'8!s8$Ti2U!s8'9!s8$Ui2V!s8&1!#\4$Vi2W!s8'!$il$Wi2X!s8'!$in$Xi2Y!s8'!$ip$Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8&2!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c!s8'!u&%cQ1N!wh&!#?p%!wR$x!ws$!s<-xO2S8y!wu$!#a=$1~Q8y!y,+8x!$n`%O2!#@N3z!#@N0}Q85g03dLS8z!sN+!$LC0!s/+fc!&@m&!#;C'!#dO&!sI+0O!$q%$3S8{Q89Q8:Q8;Q8<Q8>Q8AQ8BQ8CQ8DQ8EQ8FQ8GQ8HQ8IQ8JQ8MQ8NQ8OQ8PQ8QQ8RQ8SQ8TQ8UQ8VQ!#7u18XQ8ZQ8[Q8\Q8]Q8^Q8_Q8`Q1!&$e@!#g^Bd!&$+-!~7?S8|!us+f0!ul%1!s>$}f0!#>D+1S8~!s]$7S9!y-%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!+YM/32Q1`g03eVS91Q1ig03f3S92!#OA$93O2S94O2S95O2S96g03fSS97!sg,95g03g6S98Q1]Q8KQ31!sC/O2S99O2S9:!sE6!#?@$!tF$!#3k$9;O2S9<O2S9=O2S9>g03gaS9?Q8KQ99!s+$=g03hJS9@Q8KQ8KQ5Gp-0Q8KO2O3g03i0S9A!#6I%31!wO$i2d1x!wh$d!s9%!#IZ$iUS9B!$w{$0O2O1i2e1y!sM$!#u_$dS9C!{U5!#Y%%!#CY+Q95Q9<g03j3S9!#_\'!s%-32!tT$!tO&!s19!sJ$!z-$G!tk%jYS9E!ty+k<S9FQ3!#^'$2O4O2i2f1m!sc$fi2g1n!s1$gQ1`Q1`!#Zt&`O2Q94Q9;Q!tf891!tfE91!tf/Q!ta'Q9FQ91!t\,!tW%!tR'iQ1i!tR'!xD$GQ93!yr%k`S9Hg03lES9I!tY-2Q9!vD;9I!tK'2f0O!#`h&dS9JQ4YQ1iQ9GO<S9KOBOBS9LO<O6S9M!#3l~!#3l9!#D{$!{%%!#Hw,9;!#D{'9<!#CL19!#Ha09;!#Dx39!#HZ0!sh0!sF$Q!#>x%!&6v~!&6v,AQ5n!&<M,9R!smX!#yL'!#DV%@O2S9SO3S9TQ5nQ!%/?+3!#V5$3S9!&R/&S9VQ!#CW93O6S9WO7O7S9X!#y#'6!#BnHPS9Y!#Bc&!+`v%f0O2S9Z!s6'~f0!tx&[!+d0$9\f1O2O2S9]Q!%+P+!#e6&9^!#BN3PS9_f0Q3!#3]+p!$ZP$S9!#7N$!#?B$!#8\~!#8\3i2h!#?T&!v9%hi2i!s8'!vE%iO4O3O6O8Q2DQ56Q1CO1S9aQ9aQ!%V-%BQ9aO1S9bg03ldS9c!#>s%4!+p[%88Q!#f^$5Q!#fYj6O!#fY?!sE-m!s62q!s62u!s61!#fY$!sF-!#fY66O1Q!#fF>Q7DO3Q7EQ7FO4S9d!#C9$9eQ6HO2O1Q4YO4g03mdQ9a!y}%f!#mU&g03nFS9gf0O1Q88Q9dQ7|!&B@$i2j2bs!zm$j!#CK5}!#CK/80Q84Q!#CF-!$qb/!s/+fg!&an&!#lL'!#CF&!sI+!#CF+9h!#6X~!#6X98|Q8}f!#s1+O!#Gb$7S9i!s/$!#Au~!#Au7!vI+!#@o$jQ97!s:/Q!#AC$3dQ31!sR3kO2S9l!sE7<O2S9mO2S9nQ9?Q3dQ9k!s+$mQ9@!sT$d!#@{%3dO2O3Q!#@v2!#?2&1Q9C!xV5!#<4%!vb+!#@G%Q!#;y&o!xG~!xG;9NQ9OQ9PQ9QQ!#:bo!&O\H!#9J+p!$3J,!#9#DS9q!w@$]Q!'%M&3eO2S9rO2Q!#8E0S9s!zv-p+0!#`w$!#89~!#89<!s+$!&~0$!#7y/!#7q-9bQ!#7d39eQ6D!#4e'Q!#4Y+Q!#4T0~!#4T$!#4N:80!#4N0!#kS'!#4S/!$m{%Q81f_!#H:&5Q6M!|M$O2S9t!u'MJ!u'E82!u'B3O4eg03oCS9u!u0%O2O6!s$'g03odS9v!sY/!#qe%sQ87O3O4S9weQ9wg040kS9x!sB$!t1'4Q9dO3!sX&8!s/+!#rQ'!#r|'z!s|,!#o$'!s$'S9yf0O4Q!tT+4Q9dQ9yO4S9zeQ9zg0429S9{!#~z/6Q1bO2S9|Q1cQ6?O1S9}!%oU+!sL-jO2S9~!,f&$:0!sG6pO2S:1Q1yO3S:2!sG6}O2S:3Q23O3S:4!sG528O2S:5!x#$P!#tf6!s514>!#r7%:6!#rL5:7O1S:8O3S:9!t96dO2S::Q1c!#?,%7!s]$3S:;!sS6hO2S:<Q!,@+3!s_'2!sa%=!sa6lO2S:>!t6$m!t60?!sS6!v`$@!sS$q!sS0A!sS6tO2S:B!,42$!sS0C!sS6yO2S:D!,4A4!u82E!sa6CO2S:F!sa$M!sL%GQ3nO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO2S:PO2S:QO2!$='$9{Q:0Q:Qp+03d!s4$2Q:Pp+03`!s4$4Q:Op+03\!s4$9Q:Np+03X!s4$;Q:Mp+03G!s4$=Q:Lp+03C!s4$?Q:Kp+03?!s4$AQ:Jp+03;!s4$CQ:Ip+037!s4$EQ:Hp+036!s4$GQ3nf4Q1aO4!s$9!v2,!|3%!#FC'6!#FCk7O!#FC?!sE-m!s62q!s62u!s61!#FC$!sF-!#FC67!#FCO:RQ7vO!,Hb19~!v8&:RQ7x!sD3:1!sD-rQ1xO1S:S!sL43!sL+g042TS:TQ7xQ7rQ!'xz$S:U!sY45!t#0!~R%V!sL4:!sL-KQ7gO1S:W!sL4<!sL,:T!sO$hO1!s-$i!tM%X!sY4>!t#1jO1S:Y!sL4@!sL1kO1S:Z!sL4B!sL1lO1S:[!sL4D!ts4n!ts&o!ts%\!sY4F!t#-q!sD&3nO2!s$9S:]eQ:]eg043\S:^Q:R!{R%5WQ6;Q1Eg044dS:_O2S:`Q!%TI$:_Q1`Q7vO4S:aQ5WQ!s@0iQ7xO4S:b!s@4oQ:SO4S:c!s@4|Q:UO4S:d!s@327Q:VO4S:e!s@4cQ:WO4S:f!s@4gQ:XO4S:g!s@4kQ:YO4!s=4oQ:ZO4S:h!s@4sQ:[O4S:i!s@4xQ:\O4S:j!s@4BQ7qO4Q54Q:`O1S:k!|x;S:lO3S:meQ:mQ9{Q!$<h'6?O2S:nQ31!%U90!s%~!s%m>O1S:o!#=:4!s$AS:p!sKE!s$AS:qO1S:rO2S:sO2S:t!{}$]Q8?Q31!#7O+!sH%uO2S:v!sH'!#hp0!sH%wO2S:!+8C$!#Nu34aO2S:yO2S:!+1'$!$SY'ep!$1W&S:{!sZ$!s8'Q1PQ:pO1S:|O2S:}O2S:~!sc1!,B'+;0!sb$i!t`/;!s?$2!sY1j!t>,;3!sZ$!s8'Q!t6$;4O2S;5!s[1m!s[-6!s[$m!s[17O2S;8!s[1q!s[-9Q!%`~&!uP'15Q:q!wM$;:O2S;;O2S;<!sh1u!sh-=Q!%ps&!sh$3hO2S;>O2S;?!s[0!#:r$!s[&@Q31!s8,!tz&AO2S;B!t81!,GQ+;C!t7$z!vg0DO2S;E!sY1{!t6-F!sZ${!t61GO2S;H!s[&5!,Gl$!'Il,S;IO2S;J!#Ae$;KO2S;LO2S;MO2S;NO2S;OO2S;PO2S;QO2S;RO2S;SO2S;TO2S;UO2S;VO2Q9{Q:nQ:s!$8Z/:!t2%W!$8Z2!'ql+!$7Z0<!sV%X!#hJ1;Y!$8]5=!$2,5;Z!$8];=O!$2,4;[!#V;G!$4L-@!tp%\!$4L2AO!$4L8B!sV%]!uH3^!$4O5C!uH7_!$4O;C!uH7`!#X,X!#k`~!#k`3!$-$%!#jw$!$/j,!s%E!,5M$w!#6QA;aO2Q8dO3Q8gO3S;b!'&F0;cQ9WO7S;d!%u,IAQ5BQ8eO!%tb+!#kiE;e!#ki+2!,X2%Q;aQ6>O2!$/?$;ff0O2S;gf!y9$h!xQ&8s!$-}5PS;if0Q39!$-J-3IO!$&T$!#Z?~!#Z?9Q;WQ;YQ;ZQ!|SJ;\Q;^Q;_Q!za^!zds9W!#s`XcQ5nQ!#rE+;jQ8lO7O7S;k!yiI8eQ5n!{b&!#8'$l!ytPi2k4__p!#[Q$kS;m!v;,1]f1Q1]Q31f0!#rZ$;n!%s:$S;oQ31Q8s!tA$!yy5!s+$kS;pf0Q38Q2~Q;f!$=8,S;q!z;2!$5_%!s+$!z;~!z;5O4Q9{Q:vQ;VQ9{Q8?Q:u!zO~!zO=!zLqR!#4F%r!y[,g!#3tJs!#3t+9Z!#3W$tQ5k!#3O6uf0Q3L!#E1'!#w~%!s{$!#3O~!#3O~!#3O~!#3O}!$#B'8bO3S;v!#3]1w!#3]'x!#:HIcQ5nQ!#3R'S;y!yUI!#3M&z!#3M6!$#4%HO2S;{!#3X%|!#3X&}!$#-$!#4r$~!#3Z;<0f0Q3KQ3F!z52!#3I~!#3IFxQ;UQ9{Q8KQ:w!zI~!zI:Q;sQ!}F%D!$&F/H!}F~!}F~!}F~!}Fk9V!|c'<1!|c+!|6R<2!|659\!{y&<3Q!{o?4!$/{%;!x^2!{o~!{oHzQ;TQ9{Q3dQ:y!#<:~!#<:~!#<:+5gQ9W!%0;-!#<7J<5!#<7+52f1O2!#<48<6f0Q3f!#{v/C!}l~!}l~!}l\!}is!$$i/!#;/E!'cv+!xJJ7!}k/9!%0C$f!#^V$!xQ78f0Q3d!xQ~!xQP!}_&~Q;S!s/${Q:}p+01U!#7X~!#7X>!s%8Q1E!s%<!&Ld8YO2S<9!s:1XO2S<:!s:1F!%=[%S<;O3S<<O3S<=Q5\O2S<>!zF'O3S<?!$a-2!s+/!$a5$f9!&M0%5O2S<@O4f9!sM@7O2S<AO4S<Bf9!$az+O4f!t32!sT$4O2S<Cf2!$bK,<D!t0B8O2S<EO4S<Ff3!sJ26!sJ&9O2S<GO4S<H!#xE$S<I!$FxzB!&NL&sO2S<J!#E$&<K!$Eh:;O6S<LO7S<M!%@}_!#G:%!tK$2wO2S<NQ5c!%B/$!s<&!w{$O!$WM'!%B:c<N!uU+P!suD!vnb6C!'__+<Q!vk;<O6S<RO7S<S!t_~!t_$1rO2S<!'z{&S<U!tb;=O6S<VO7S<W!tbZ!t#:>O6S<X!s[R?O6S<Y!s[R@O6S<Z!v:A<O!$NU3s!#3^$[!#9d&7!&Ug~n!{L'a!y?-\!uH;AO6S<]O7S<^!t_~!t_$1q!t_-_!t_;BO6S<`O7S<a!t_w!#fJ%!t_%7O2S<b!tb+c!tb;CO6S<dO7S<e!#?EO!#`,$|!um-f!%Lv$S<g!s/%O8S<h!%M0Pi2l4__x4!s4$li2m4__x!%YA$mi2n4__x!s\%ni2o4__x!'eL$oi2p4__x8!s4$pi2q4__x9!s4$q!#Kd-i2r4__p!$L3$ri2s4__p!t<%si2t4__p!t<%ti2u4__p!t<%ui2v4__p!t<%vi2w4__p!t<%wi2x4__p!t<%x!#><Y!#tc&!#;1$i!#:l$jQ1!%>F$~f8f1O2f5O!$rC$M!sF%kQ1]Q<kf=!%P8$<kf?!s0$fAQ1]fBQ1]fCQ31f9!+y^,!#W]&!si&lfEO2S<m!sf$lfGO2S<n!t\&;ff9O2fIO2S<o!sn%:|!#qa0!s+AS<p!s;2!#Dn&!%Q^%!s+$l!s+$!%B7$n!s+$!&Ye$p!s+$q!#P0-!s+$!&Yx$s!s+$!%BE$u!s+$v!s+$w!s+$x!#l}$3DQ3LQ3PQ3OQ3NQ3bQ2!'oZ%4!'}t&S<q!#zU+L!#zU&<r!s8-!#y+$LO1!sa-!,q5+!%@t'!%/Y'!$oe'!$}m&!#~n$LO1p+01Ip!,pt&mp+!,:^$!&>b$Fp!&6R&H!#gh$!|@%!#Gs~!#Gs?;2Q;R!s/$0Q;1!#[E~!#[EB[!$%l'p+03E!#[E~!#[E~!#[E\!#3RQ!#Jk97LO2S<sQ<=!%`y<!#HT6:!s64!#H1$f!#Jb>4Q!#J1$tf2!s@25Q!#IA$uO4!t%43!tI5_Q1Ef:O2S<v!$Bo'!#IMX<KQ<R!#@&y!&qS&3<O1S<wO2S<x!#<{,5Q1rO1S<yO2S<z!#Hk'!#BI?z!sf,2vO2S<{!#BA'!#IMfx!#=N'|!#Gl~!u5$6!#>d,}Q<V!&s8~!tA%3<O2S<~!tD'=0Q<X!tD\!#Gq<!#NkFcQ<{O3!#n|/Q<Z!x5G!#F5D!#DvD!#C\,;y!#Bv&!s$,!#ByL!s+$l!s+$!$yf$!$ya$o!s+$p!s+$qi2y5__x1!$0n$!$|2$!#BX%!s+$r!s+$!$i/$!%Xc$u!s+$v!s+$w!#5CY!#A1$:!#@j$2~f8f9O2Q2~f9f!%~+$!#A_'>!#A_'@!#A_$B!#q|+5!s\$34O2fC!s\%mQ<nQ!#A0'r!#A0N!#A,iy!s+$!#A3M!#A,/ZQ3VQ3bQ<qQ!#@^/!$;t$L!'7F&!#@h;K!#@hE!#=-+!#@g$Qp!-61%!#@g,E!#@g~!#@gV5Q;Q!s/$3Q;4p+01M!#a\~!#a\o!#`N:!#^o+!s6$<Bf9Q<@!#=<5<Cf2Q<F!#`c-!#<j'!#^x&!#<NB!#][hcQ<x!#]P$!#7N'!#4{C!#:IC!#[YD!#Z?[!#Y|<!#8n<!#YFC~Q5nQ!#Y3'S=1!#Y61!#SR&S=2!#7Wv!s+$!#7HNB!#RB]!#R--1f8!#R-%!#P2~!#P2@S=3!#6-/XQ3W!#619!#6#dj!#Oi2Y!#6$~!#6$j8Q;P!s/$6Q;7!u1$!#6$~!#6$S!#LwZNO2S=4Q<<!#LwY!#L}2AO4S=5!#L<35Q<G!#6P$!#7'6!sl4EO4S=6!#M+E6Q<vO4S=7!#L}`|!#L}^<K!#I>|cQ5BQ!#M=O!#98'!#M2a!#:9$<x!#pc'!#:9K!vE;QQ<XO7S=!'B&Z<UQ<YO7S=9!sg[Z!s@<]!s@<`Q!#:$3!tDR\Q<d!sd]!#j`;DO6S=:!t#]!#i};EO6S=;!#<h-f!#MD4!#<mw!#M=TB012xi2z5__p!#N&%z!#5|_!#hL'7O2S=<f:O2S==!s=,!s6$>f<!#My'2f!+pe$f:f6!#g|$!#=o&:f3O2f7!$n?$=>!#N#%Q=>fB!#N1$DQ1]fEQ1]fFQ31f:!#hj7!t?$?fH!sc&?fJ!tI'Q;ff:O2fL!$,v$:!#haQ!#N]~!#N]D!s+$x!s+$z!#?aA~!#>q+!&<&,!#O+8j!#@'b!#@l&fQ!#O/0Y!#@,AN!{c$!#@,~!#@,@<Q;O!s/$9Q;;!#hp~!#hp9<5Q!$:I$!$ip&LO!'Zs/4!+nT$2!sD,p+01H!$:h~!$:h~!$:h~!$:hM66!#8N-!#zIJ;:!#bc'!$:pI=@!$:p-!$[9$!%dA$31f1!sw$!#3I3PS=A!+/0+!xd'!xp3G!$;/~!$;/F;?Q;N!s/$=Q;>!|H~!|HC!#M|-p+01I!|&~!|&~!|&~!|&Q!{uG!'aq'=B!|W-=B!{}KC!{}5!'\_$68!{v7D!{v,!#5j+!xd~!xdQ!{v&BQ;M!s/$@Q;A!#RB~!#RBM!#C5;!#R31!$CR2W!&Z/0S=E!$CG,=F!#RA?8!s<;_Q1Ef6O2S=GO4S=H!sP,!sJ+!#Re$I!#RN/<D!sO43Q<u!#wnb!#I;9:O6O7S=J!#QLv!#w6%!%qw'<LO!#w-g!#RE&S=K!suC!#cc~\!#uw__Q<Y!#NS^<Z!sd/g!#N4~!#N$I!#M\P]Q=<f8O2S=L!#M8%7f1O!#M<$<iQ1]Q<i!$6e'i!$6e%!#LZ%!s]$MfA!#LZ%MfC!#LZ-!sD$NfE!so$!#LJ~!#LJ'!#L>G!#L+/bQ<qQ!+1Y&!#Kx2!#dvM!#Kh<!t$+!#so?!#Ka-G!y8$!$2B~!$2B~!$2Bg!#9<J<<!#8v%O!#8v-P!#8vG=If8!#so2!#8B7!#cH3E!$1DJ!#7u[<L!#bFG!#aq5!#p{$!#3|~!#3|9B!#ps,B!#Zu]=LQ1]f:Q2~f1f!'$A'<i!#Za&<i!$%B%f@!$Cv,31f8!#Z,1=MfD!s0+F!s0&NfH!#Ls$8!#YtZ!#4Dy!s+$!#Y\J!+?S&!#YD0!#4`2!#YIY!#4_8!#YB>J!ys$!#G$~!#G$@EQ;L!s/$CQ;D!$C4~!$C4BT!%B9'p+03F!$C4~!$C4~!$C4~!$C4'!#u52zQ<;!#Im'Q!#7u-R!#7uA=H!#tT4t!$e<-!#7z'<@!#7u38!#7u~!#7u'}!#HBH!sd9=0!#uD_V!#JRW!&,u+!$CM$zO2S=S!$=c2!t$W!,DW%>O2S=TQ5BQ=S!#K_'X!#qpcY!#J$_Z!#J$_]!sd-!$?X2!#=$~!#=$?!#<nU!#pN$=<!#<a%f>!#Ih&~f3f7!$>i%!#I^%2>f7O2f?!#om27O2S=U!#J9'U!#J907O2fE!#<w$7!$?FT!#<q~!$?-0S!$Y2%!$?-3!$X\Y!#8l+1I!$XQA!#I|~!#I|?!#<C%HQ;K!s/$FQ;Gp+01Y!$>h~!$>hz!$u_D!$=hkN!$&U%!$t/3!$g0R!~_F!$:\YQ!$8E1!$aT,!$8E3e!{Rc{!#Du2ep!/Et%!$a0~!$a0bJQ3nQ9{Q5PQ;Ig045lQ1EQ2~g046Z!s1+7OO3Q1MO4Q5Gg0484g048ZO2O!%vK>O!%vO&!$$&%g049@S=V!%vQ%7!%vQk8O!%vQ?!sE-m!s62q!s62u!s61!%bK+!%vQ=8!%vQO=WQ7cO2S=X!%]}$=XQ:r!#9A&!%bn'=VQ=WQ7dO2S=Y!sO&Y!sO>eO2S=Z!sO&Z!sO>fO2S=[!sO&[!,li-!sO2gO2S=\!sO&\!$r\$!sO8hO2S=]!sO&]!tI>iO2S=^!sO&^!sx>jO2S=_!sO&_!sO>kO2S=`!sO&`!#y,$!sO8lO2S=a!sO&a!+MK,!sO3mO2S=b!sO&b!tI>nO2S=c!sO&c!ul>oO2S=d!sO&d!sx>pO2S=e!sO&e!%h$+O2!%wh=O2O2S=feQ=feg04:DS=gQ=WQ!%wg$9IQ1EO2S=hQ6<!s4%Q7!t{$4S=iQ5WQ!s@0d!s@&j!s@4e!s@&k!s@4fQ4aO4S=l!s@4gQ:|O4S=m!s@4h!st&n!s@4i!sZ&o!s@4j!s@&p!s@4kQ;:O4S=q!s@4lQ3hO4S=r!s@4m!st&s!s@4n!tj&t!s@4o!sZ&u!s@4p!ws+4S=vQ54Q=hO1S=w!~r=O3S=xO2S=yeQ=yQ1aQ3neQ3neS=zg04;MS={!#5}%8!#5}k9!#5}@9!#5}19!#5}19!#5}19!#5}19!#5}@9!#5}NQ=wO2S=|eQ=|Q9{g04<VS=}!&:K%!&0c&9!v9l:!v9A:!v92:!v92:!v92:!v92:!v9A:!#98P~Q6<g04=^S>0Q5HQ7wg04>dS>1O4S>2O4S>!$=%$!vN,!sZ$Q!sU&yQ!sP%4O4S>5!sP?uQ!'4'$6NO3S>6Q5IO4S>7O4S>8!s^BxQ1iQ1P!0^A$>9O3S>:!sf&;O4S><!sfE!+PO-f!%nS'>=!'5I$>>!su&?O4S>@!%vw$>AO2S>BO2S>C!%vJ$!#6b$!&tW%hO2S>DO2S>EQ2~Q8u!&{Q$>F!%vk/!%v;$>G!%vk2=!%vk9>O!'%o4>H!%vh5?!%tF5>I!%vh;?!%tF5>J!#KPG!%vh-!%v8$>K!%vh2C!%vh9D!uE7L!%ve5E!uE7M!%ve;E!uE7N!$0]~!$0]5!%tZQ!&}7&S>O!$0AI>!&},&!%t6+tO2S>Q!#T|3PS>Rf!%t93K!#ds~!#ds@S>SQ>GQ>HQ>IQ!z#J>KQ>LQ>MQ!x8^!x;]!%s+I!'&T'9SO3S>TQ5BQ!+oa/!%]HK>U!t~,;o!xO$~Q8s!&fb$>VQ3i!%ro=>Wf0Q38Q!%r^1KO4S>!x,%!#Om~!#Om<!#E`'!&eL$=~!&bX$>Y!#6/%ZO2S>[!uc&>Y!'#%$!$AU$eg04?DS>\!s\$wO2eQ5Hp-0g04@IS>]!#7w%>2O3S>^g04@fS>_!#8C,g04AjS>`!sO0aO4Q!sy%>aO2!'T+,101eQ>3eQ9{Q>5Q>C!#80+8!u%$bQ2~Q6[!#7}%c!{5~!{5=!{2Zr!#4GN!#h|+mO3S>d!#4U'e!#4UJf!{+'t!xk+f!'1,%>gO2S>h!#4_6if!%uI3IO3S>j!t1$!#4b~!#4b;k!#4b~!#4bux!#4bN5cQ!'8I'!+z%'>l!#4bN!#4_,}!}z%f1!'1V$!|3%m!#4^:f!%sp6IO4S>!'t&$!#4[~!#4[OxO2S>o!zz&pO2S>q!#4[&o!u`/rO2e!#3^%7y!#4Y'Q!#4T+4O3Q!#4L/Q!#4G+4O3S>s!#4G+s!#4G55!#4G$8Q>BQ!&H`$!#E>$6O!&x/&>t!u7&!#G{$2S>uQ!-ef%4BGS>!&_u&8Q1cQ>DO1S>w!&bk$5!|v$xO2!#5&~!#5&q!#sA9;c!s@<jQ!&|{$!|2,!sO9>O!#>0I!'Az%!w1$yO3S>z!#>;0!$UwJ>{!#kJ&]Q;g!s+$n!&}`$!xU$Q!#>I+!t:%|!x`&!#6C6}!#>E$!#C|~!#C|M!zq$uQ>x!xO5!#~q$!xT,!#:6?oQ5BQ>y!#l{'!vs9Q>!'w8'S>~g04CGS?0!{\+>DQ4YQ!#E^~!#E^~!#E^In!#=L$?1!#E^\?2!#E^6tQ1iO2!#E[@?3Q!#EC~!#EC@Q98g04DVS?4Q4!0L2%4Y!'Dg%!,Bq&iO2S?5Q9A!#_F%?4Q92!#nE$E0S?6!s`+!sX'!'8E%!&Ma'?7!'7L,!{<b!-r#$m!{<C?5!,CF'4S?8Q1@!#86%>DQ6A!1_:&?9!#Sw$?9Q1!sA$93O2S?:O2O2S?;p+02Nf1g04ERS?<!sh3!uQ$=O2S?>!sk$=Q?:O2S?!$K$%!s<+!t%%!'H`$O2S?@Q9?Q?>Q??!sJ4!';C,iO1S?AO2S?BO2Q9BQ?>O1!&~m@?=Q?=!wD&!tg%CQ?:Q?B!'>:81~!'>:D!sJ$!w?$!'>:31~!'>:8S?DQ>!s%$!sZ%>DO2Q93Q?AQ9KOBO<O6f0O4S?EQ?@!#[-/?!yD%F!#[-2@!#[-9A!#Xg5?G!#[-5B!#Xg5?H!#[-;B!#Xg5?I!#[-SE!uE%J!#[-2F!#[-9G!uE7K!#[-5H!uE7L!#[-;H!uE7M!$>iY!x|&!}z2!'[yE!$6gU8nQ!,D5/!#7r@1Q5nQ?!sS'O7S?N!#@DB!tLAh!tLT!#9F%h!s/'dQ8gO3O3S?O!te-P!$&jH!}\']!#9D&p!#UU$?Qf!yV%f1Q1~Q?Q!#7H%R!#3d$S!sX'dQ8s!&SV$?Tf2!sX%2!sX$TQ1~Q6>!sC&U!#4F$!#:?3?f0!#5?%FO2S?V!#AV'fD!#AS~!#AS@i2{3Hx!#8%${O2i2|2H!$Nm$|!#4`$O8!$$t,!#Xs-6N!#Xs'!sA$!#I^%Q!#IY1ZO1g04F9S?WQ1dQ6N!#z;$1S?X!#Ik%O2O2e!#K]26O4!#L,47O3S?Y!#L0;!sE$Z!#L0'?Z!#L058!#L0$<Q>A!#L0&b!uJ&!#pd'>9!#Mh&?[O2S?\!xp'i!sA$S?]!ua88vO1S?^Q4F!#L<&?_!#L<~!#L<~!#L<-!'KU<;w!#L<%S?`!#L?Ce!$E5J@Q1E!w/&a!#Up2?b!#L?K?c!#L?+!'K6$;|!'Jy%?d!xg$!#i6$~f!x`0e!#LA7?f!#V'$!#[^2?g!tH$!#LD~!#LD=?]Q?_!#D-amQ5BQ?a!#D-C]!#LD'?hQ!#L?,8vQ4FQ!#];~!#];~!#];H>dQ=TO3S?i!#L?]j!#]>4Q>gQ2>!#L?CkQ!#]#~!#]#@Q98Q!#L:-F!#L:02>O2S?l!#L:4Q!#L55?7Q4FQ2>!'G[&!sb$m!#L0h=T!{$Dl!#L0-n!#L0+8vQ!#K~08vQ92!0q'$?oO2S?p!#3<$qp+02Lf1Q!#L%'8v!#J6%r!#Kw&pO2S?!0R/%!s<+!sz%2>!#Kw&tQ9?Q?rQ?s!sJ3!#JH,2>O1S?uO2S?v!#Kw%r!#KwH?CQ?pQ?v!#Kl_?DQ8vQ8v!ws&8vO2Q?oQ?uQ9H!xZ&!#L$%!'bE>J!x`&?mO<S?w!#Kt-xQ?tQ?FQ?GQ?HQ!#J,I?JQ?KQ?LQ!#H>~!#H>k>d!#H>Ti!#FW,y!#<CB6p!szG;v!sz-z!#GSWf0!#G;%{!#GR0{!}|&|!{?%}!sW%f1!#GF+8!-wB$?~!#G67?V!#<A'fDO3S@!+W3-!#5?~!#5?3!s+${!#T$%!#Fz7!#k:,!#>n'!~G&!#D?8>pO1Q!#Fu$>9!#WV$1S@1!#Fu>:!#Fu6;O3S@2!#Fu;!sE$3!#Fu'@3!#Fu5<!#Fu$@!$L:%!#mz-!#Fu+=O2S@4O2Q>c!uN%2~Q!$3S$2S@5!uY8@4O1S@6!#Fr,@7!#Fr~!#Frs!#F7D!#9s@!#zK1!#F:$!vg$8O3S@9!#F7&@:Q>l!#>qK!uD%!#E}$2!#z[+!t#%;O2S@<Q>m!#>r6Q!#Eh~!#EhD@5Q@!-#Na@8Q5BQ8!#bpC@!#bp'!#Ee-@4Q4F!$%L~!$%L|@:!#LHI@=!#Dv&tQ@<!#Kt5@>Q!$$?~!$$?@!#J#~!#J#~!#J#F@9!#J#$@?!#J#\@@!#J#5@;!#J#E@A!#J#~!#J#B!#GY-@4!#GY1@4Q?oO2S@BO2!/0+$!#GN/@4!#GN$@C!#Fl%@BO2S@!%&l%!s<+!so%!#GN'@EQ9?Q@CQ@D!sJ3?uO2S@F!#G>$@C!#G>K@BQ@F!#G>b@4Q@4!#G>%@4!#G>'!#F]-Q@E!#FZ~!#FZ~!#FZI@9!#FZS@?!#E^'!}'+!#Ef\!#;S$G!#Ef/@G!#Ef$@HO2O2Q!#EK6Q!#E9~!#E9a!#Br'>o!uU&IO2Q>r!|5&!#Ba9I!#E<'6Z!s]$O!#E9?>!#E96?!$27=?O3S@J!#E6+J!#E65@e!$i]/g04FYS@K!sw/!$_X$!sz$O2S@LQ>2Q5WQ@LQ>4!s/'7!s/';!s/'?Q54Q@LO1S@M!$UF+S@NO4S@OeQ@Og04GbS@Pp,2fxQ2Fg04HnS@QQ7[Q5WQ5HQ5I!{z$HO1O3S@RQ5WQ1BQ:_O1g04J;S@SQ7|O1!s>-Q@SQ7~!s9482O1Q54!s9'O1S@T!t_'UQ:lQ=xQ@Np+04:Q!$Yid;O!$Yi?!sE-m!s62q!s62u!s61!$Yi$!sF-!$Yi6;!$YiAS@VQ7D!$Yj$Q2L!+tk%9Q2Ng04K@S@W!+d?0!-/L-!$WX$!2_c6@XO1S@YQ5WQ:_Q7K!#\/$!s4%:!s=+v!sF-EO1S@Z!s7-FO1S@[!s7-VO1S@\!s7-WO1S@]!s7-!tC$^!s7'x!t>4|!s/'~!s[,7OO1S@_!s7'!+be$!sE-QO1S@`!s7-RO1S@a!s7-SO1S@b!s7-TO1S@c!tL'W!s/'X!s/'S!sR-!u%$d!s@'U!s/'!v#':!uw':V!s[-]!vj,!v--7_O1S@e!u@-PQ<yO1S@fO1S@g!sP-aO1S@!'`U$_Q82Q54!{o%!y+-i!yI=!s$?S@jQ5Wg04LIS@kg04MOS@lQ7xQ>=Q4F!+ff'!#31$kQ!sB%1i!sB'!y~%4Q!,<b'@m!sT2vQ3h!+km&!sp&4Q@k!u4'S@nQ43Q7pO1S@!$j}&!$lr'!$la'!$lP'!$l?'!$l-'!$ku'!$kd'!$kS'!$kB'!$k1'!$jx'!$jg'!$jV'=vQ!$j_144Q;:!uC%!s=0!#e6%!sB85!s=9E!s=9F!s=9V!s=9W!s=9X!s=9Y!s=87L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9!v`97!v`97!v`97!v`:Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!$r]@!s$GS@p!sE?Q5WQ>0Q7w!s/'y!s/&>6!s/':!s/'>Q54Q>0!~l,q!sh'!#@C$>0O2S@rQ!$kI$!s|%7yO!#3K$rO1S@sO3Q@q!sX&!s%%:_Q1EO2S@tQ9IO2S@uQ:_O2S@vQ6<Q!s4$!s/$tQ9IQ6<!sV%!+yG$O4!$LD$82!v_%!sYED!sY'7~!sYKH!sY+|!u@&vO1S@!w^&S@xO9S@yQ9yQ5GQ6;g04NUS@zQ56!+/T$2S@{!t%$!s9+Q!sU$O4S@|O2Q1FQ@{g04O^S@}Q2FQ!#Bt%IQ@RQ@Ug04P_S@~Q2L!#As$g04QkSA0Q1EQ@VO2Q@NO5Q!+0j&8Q@|O3dQ5JQ5GQ1!+'a$LO1SA1O2SA2f4f3!,3A%L!,6;+1]g04RKSA3!$uj%;!$ujk<!#C#@<!#C#1<!#C#1<!#C#1<!#C#1<!#C#@<!$ujOA4g04SPSA5Q@yO1SA6f0!'zw%9Q18O1SA7!$So'TTSA8f0g04U[SA9g04VcSA:Q:lg04WkSA;O2SA<QA!&4^$>1O3SA!+}>$@Q1^f2f!wX$>!+-v%=f1O2O3SA?!#NM,F!w`%XnSA!+6w&:QA4Q@yO4!,:{4;!#E6%:Q2NO5SAA!sC'f0!'}#%!uW$Z2SAB!uW&CO2O1g04[4SADQA4!se$g04\;SAE!sJ&FO!-gc$!#MA$O2i2}1RpB012}!,<o-1]Q!yU+<!yUl=!yUA=!yU2=!yU2=!yU2=!yU2=!yUA=!yUQGQ!yH,A7Q!x\+!xS+>!xb%HO3!xS2Q!xN+;QAG!xN:!0e<%4!0e<$SAI!xN5GQ!xA%QADQAG!sv&!x/3!x&%!,AqR?!tL&>!tL&J!,At5Bp+04!xp$@!,At$>!,@y>B!,<-0A!,<-%@!,<-&3!,G/H!z91>!z9l?!z9A?!z92?!z92?!z92?!z92?!z9A?!z9QK!z9C@!#3f$!z6<=QAK!z6:!-H>%4!-H>&!z33K!z3/K!ss&!z33!wk0?!wkl@!wkA@!wk2@!wk2@!wk2@!wk2@!wkA@!wkQLQA6f1!wk51^f3!~x%M!wt&A!s5%N!ww>>QAL!ww/AJ!w`+!+:[&AL!w`/L!s\&!w`1!~eSC!x{&!30@$SAO!~e6!tn$Ep+04D!~e%B!~e?F!~e1E!~e&D!~eQ!yr+A!yrlB!yrAB!yr2B!yr2B!yr2B!yr2B!yrAB!%:HOA6f3!yo86!y`%P!yo&D!s5%Q!yo>A!vg&B!vglC!vgAC!vg2C!vg2C!vg2C!vg2C!vgAC!}[QR!#5\9!-Mu%4A!#5\04!|z'R!|z/R!sP%!|z3!we57!wV%S!we&E!#7LAB!wb&C!wblD!wbAD!wb2D!wb2D!wb2D!wb2D!wbAD!wbQT!#5G/O!wK+!+G{&AT!wK/T!vP%!wK0!#5ERG!xd&!38Z$SAU!#5E5Jp+04Ip+04H!#5E$F!#5E>J!#5E0I!#5E%H!#5EQ!y]19!y]%V!y]&G!y]BE!y]&F!y]lG!y]AG!y]2G!y]2G!y]2G!y]2G!y]AG!y]QW!~A:!-P{%4E!~A18!yt'W!yt/!x;$E!yt2!w'/F!w'&G!w'lH!w'AH!w'2H!w'2H!w'2H!w'2H!w'AH!w'QX!}b0U!vl+9!vl'X!vl/X!vP%!vl-!}`SK!x'&!3=q$SAY!}`6Np+04!sL$L!}`%J!}`?N!}`1M!}`&L!}`R!x~'H!x~&I!x~lJ!x~AJ!x~2J!x~2J!x~2J!x~2J!x~AJ!#@/O!}$9!-SL%4!-SL$SAZ!y=+!+X&&!vR%J!vRlK!vRAK!vR2K!vR2K!vR2K!vR2K!vRAK!|RQ[!|1/[!vG%!|10!|k%Y!vT+=Q1cQ@XO1SA\g04]>SA]Q!s%$!vd%>wg04^@SA^Q4Y!{-$SA_O3Q?^QA^Q4FQ@mO2SA`O3Q@6!s9&!sL%a!tD+SAb!$SF+!tO8!w}+K!w}lL!w}AL!w}2L!w}2L!w}2L!w}2L!w}AL!w}QcQ@Y!w}+c!w@%@n!w}3!{m-!#~X&K!{m&d!vn+>QA\Q!x2/KQ>wQ!wz+!wo'!wd,!#>2$ef0O1QAbg04_=SAeQ1!0G=%9f!1gi&FQ19f2O!,:j$!-3,'Af3f2O2!s/%!#bp%f!sz%!sI,!'|7$!s/$0O2!sc&9f3O1!sA$!tR&SAgQAf!sB&4O1!t$$!sB&g04_[!#6=%3f0!0DF/!s-%0i2~2b!#6G$~i302b1pB013!z8%gSAhQ!uM4AgpB112~pB1!sO$1!sO$if0Q1?Q1_Q1?Q@X!39o$AjQA\!$9U&XO!&sV&!/5|$Aj!uU$!s1$\O2O3d!+'W%9SAk!#BS&!su,Q2|!s2%O2dO3QA\O3SAl!-';%A\Q1@!x`5!-Zz%4!-Zz$SAm!x`+@f0!x_0M!x_'SAn!xb<012Jf1QAjf0O6!t<5M!t<&L!#@g0?QAj!t:0L!ysBQAnQ1DQA]f0!sH+!s6'!sP'1D!#;n%R!#3@%oQ12!,{e%UQ1!w2$0!#<S+V!#<S+Q10fZQ!$7I'2jf!1d/'!s2%!-1J14`?SApp!2cP%p+04Xp+04Wf3p+04TQ3hQA_g04a\SAq!sM$!sI+!tH$!sS/!vD%!$db%j!sE$!tJ$!s8%!#3'$!s8'g04boSArQ!#?1$W!sO'ArQ4Q!s801Eg04d=SAs!s=5eXSAt!s=5g4SAu!s=5hPSAv!s=5imSAw!s=5kISAx!s=2!1Ct$!sO2lfSAy!s=5n?SAz!s=+OEf0Q9{!,~8+3hQ3hO3SA{!s7-@O3SA|O2SA}Q1FQ9IQA0Q1CQA_O2SA~Q4YO3g04o\SB0QA{QA|!tf&3hO2O3SB1Q5GQ9I!+#%$B2O4O;Q!3y,'p!xL-!3y3&506SB3!xn/!z6$Xf4f3f7Q1iQA`f0!$ioaA!%6yH8L!$qq'B4!tAD!,`B8!$wbGm!$M3$B5Q!0Z\+1O2SB6!tq+!&=t[6UO2SB7!uh2!s^?!tU%8!'ql&O!0n&?!,Zi&1i!$Do$B8!u1$!~P&6U!$d+$B9Q2~QB8Q3H!#g`$!vw,:!sj092!yx'`O2O1SB;O2SB<!sz+!so&<!so+ef1g051QSB=f7!#?k+3|!yQ$Q!2m]&Q1XQ!2o/-!yl+O3f7f0O4!$K/5!&Jj'!%W<0VO3SB>!u5%!s+$!-=Q%!s+$C!sn6!$KG,!$Sw~!$Sw&;v!$Si\B?!$Si28o!$Sa@B@!%T{7XO4SBA!vC;!s+$Di31!/ND$!td$31Q!%+|0g052c!%#D&BBeO9!#76&;!x/$!#7H-B!s84H!s84K!s8+OB!#42+!#8y$!xw%6O3Q1!/|<'G!#?l$HO3SBC!-2iR!-;x$!-7Y%BDp+04[f7O3O5!tI-2p+04\!sB$!#Qp$YO3!2cz+!th%]!sJ$!sE%ZO3!2cr+f4p+04^!sJ$!#^C$!3YD'5p+0!%>>$!2hJ$4]O3Q3{!s0$!|1/Q3}f6!|1+O2SBE!2m4,4^!2v:$Q45Q49!2lm$Q4;f!,~;$BFO7!sQ,_Q!2tF'!2sy&Q4Bf!+nt$BG!sQ/`Q!2ri%FQ!2r3&Q4Hf9!sQ%HO7Q!2qM,4b!2qMJQ4Kf;!sj%I!2q1+53oSBJ!{7$!1I~2f;O!1Dv1f!1eg5!sB1!19,-!t<%!#g$$!s|2!1492!s;$!1/B2!s;$!1'&/!t`%!15;'O2O2SBKQ!u6&!0{I2f<!t`'!0r9,!s;$!0r6/!s8%!2E05f!%z&$BLQ2~!su'!2E,A!sY%!t%'!0j\2!sD%!u4,SBM!24T$f=O1O1SBNQ!wQ,!u;%gf!1dm&SBO!uV1!sA&!1|O'BP!uy'!uO'>!ua4>!ua+SBQ!so'Zp+04g!&mL'gO!-?m&!t=%BP!wF,!t['!xi&N!s@2!xD3>!xD7>!xD4>!xD0!vs&4i!uY&!$aB$!ue&!&dd+SBRO!ys3lf!1e;3f!1e81SBS!1T:$f@O1Q4nf!+tz$BT!wA'!vI'AO!1T:4fB!u\7B!u\7B!u\4B!u\0!}6%O2SBU!#Ir+!sL%!#Ir$!sX,!uc$V!sL-_fC!sL+!s2$!0sl&BW!-[n-fD!xn&O1SBX!s@0E!xv'1SBY!#6n,Fp+050fLO3!3pw$!s?'Q1VfG!#aI&51fM!sG'FQ10Q1WQ1VfH!#7q%Z!#7~%VQ1WfH!#83+O3i323HM2pB1132i333HM1!s3$3i342NB!s2$4i352NH!s2$5i36:Xwbits_rng!s:$6i379Xwrap!s9+7i383Xf!s3%8i393Xbk!s3$9i3:3Xhd!s3$:i3;6Xflags!s6$;i3<5Xlive!s5$<i3=6!t;%!s6$=i3>5!t7$!s5$>i3?4Mwin!s4$?i3@6Mcode!sS%@i3A5Mwor!tF%Ai3B5Mlen!sD%Bi3C3Msc!s3$Ci3D2HV!s2$Di3E2HX!s2$Ei3F3HRC!s3$Fi3G2HM!s2$GpB112Mi3H5Hmod!t|%Hp+04ZQ1E!s%HArQ1Bg054KSB[O1!sE2g055WSB\QB\!se<!s%%!s8+B[!s2'!yi&g0571SB]!3tf$!3z2%O!4#%%K!4+T%G!42a%C!49W%?!4=U$!4F@$f8f7f6f5!$BJ,VO!#?E&^!#?ERQB]!3wQ%!t[hO!#T_,SB_p+05fp+01C!#@?0QB]fW!tFmOVSB`p+05g!t?$O3p+05dO!#A9,QB]fX!tAmOVSBap+05h!tD$!t?%eO!#B3,QB]!3vs$!tAiOVSBbp+05i!tD$!#C,0QB]!3y#%!t<hOVSBcp+05j!t?$!uS%h!#D#&5h!#D#1QB]f[!tNmOVSBd!#Dy/e!#Dy,5i!#Dy7QB]!3xH$!tTiOVSBf!tK%g!#EH,5j!#Es7QB]f!tMnOVSBh!tK%i!tK/k!#Fm7QB]!3{r%!tMhOVSBj!tK%k!#Gg05m!#GgMQB]f`f_!thkOVSBl!td%m!#Ha&Q!#H\9QBlO1SBn!#H`-Bn!#H\8Bn!#HX0!sb$!#Ad2Bn!#@Y1Bn!#@U1Bn!#@Q-Bn!#HI3o!#HI:QB]fa!vHmOVSBpO1SBq!#IF3Q!s?%r!#Fg-Br!#IF5BqO2SBsQ2~QBq!#I>@Bq!#I::Bq!#I60t!#I6$QB]fb!ugmOVSBuO1SBvO1SBw!#J34QB]!3}J%!t@hOVSBxO1SBy!#K0%z!x=0By!#K+-!2HU2Q!sa%|!wG0|!#K+'}!u''Zp+062!#K+&62!#K+2!2HR+!sx&~!#K06B~!zs3~!zs3~!zs0~!#Jx7By!#Jt$By!#Jp-C!21d'!#Jp+QB]fd!w3mOVSC1O1SC2!#Km-C2!#Ki/C3!#Ki$QB]fe!tLmOVSC4O1Q4nQC4O1O2SC5!#Ld1QB]ff!tBmOVSC6O1SC7!#Ma3QB]!4#&%!t:hOVSC8O1SC9!y62C9!y62C9!y6/C9!#NR6C:!#N++C!+9[$!sP&!y=$;!#NJ-QB]fh!uAmOVSC<O1SC=!tE&=!#OC&C>!#O%-QB]fi!tGmOVSC?!#P=+C@!t:3j!t<mOVO1SCA!#Q7&CB!#Gf0k!t:mOVSCCp+06;p!3Q`+[O!#R70QB]fl!tDmOVSCD!#S1&6<p!3Qk$!tG'5G!#xU'QB]fm!tHmOVSCE!#St,2pB013!s+%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!/4l$M!s2$Hi3I:is_req!#Si$013Ii3J!s:&!#Sn$013Ji3K;is_self_blk!s;$Ki3L6is_wa!s_%Li3M7is_bac!sG%Mi3N7is_sane!s7$Ni3O8is_!#TQ%013Oi3P7is_!#TS$013Pi3Q7is_!#TU$013Qi3R7is_next!s7$Ri3S7is_hav!s|%Si3T8is_ndis!sI%Ti3U!sZ$len!s7$Ui3V!sI$cod!s[%Vi3W;is_dist!uq+Wi3X:!tK%!s:+Xi3Y!sO'!sd+Yi3Z!sO&!s:+Zi3[8is_extra!s8$[i3\9is_offs!-y~$3\i3]9!s_%gth!s9$]i3^!vU$!t@'^i3_!uW$old!s7$_i3`=is_window!wF+`i3a9!s=+!s9$ai3b8is_w!vL+bi3c!s8$!vM+ci3d!s8$siz!s8%di3e!s8$!tQ+ei3f!tQ$ea!tQ%fi3g8is_total!s8$gi3h!x:$he!x]&hi3i7is_dmax!s7$ii3j8is_!#Z|%013ji3k;!x&&dic!tq%ki3l!xr$!z+'li3m!xr$a!x>&mi3n7is_m!w2'n!#Lb^!#Wx4i3o1in0113o0101V113n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X13W13V13U13T13S13R13Q13P13O13N13M13L13K13J13Ip+04TfSp+04Op!$Ce-3mp+034p!0[_330p!0xr&]p+!13|%Up!2@e&Ap+02@p!2P]'f_f^!ud$HQ1!#aW%!4|>$2f3!/B'%!s:$!/-x$SC!sJ%!#bc'0p!#rj&f8O3i3p2s'!wQ$pQ!$%-+!#qy$Zf6QCFf8Q>=QAaf1!$%+f@8!$%+B!#>9$>=O!0V}L!$%1\@8!$%1$CGQ5BQ!$$~`!$$s$!uW-!sS?!t?%!$$sQ>=!$$s$CH!$$s1>=O2SCIQ2~QCH!$$s3!sg0!$$p+aO2O1SCJO2SCK!sw+!sl&K!$$p,3g058Qf8!#Za-f5!$$j,M!$$j+!yP+O3f8f1!$$gNXO3SCL!#}J:!$$g@QB?Q!#~I9ZO4SCM!s};!s+$Dp!#~?$!#}|$10QBCQBD!|F$!#dFJ!|f%]f9O3O5SCN!#}x2!#{o&!}4$O3SCO!#|X,4p!#{w1\O3SCP!#|[,!vt$`!sM$!#L3$Q!#|^,6p+04a!sH$!se%_O3SCR!#|a%_!#|a27!#^f,O4SCS!#{c-!#|a7!0^:$7SCT!sQ,a!#|a89!sQ'U!#|3-!#|a7:!sQ'V!#|a/d!#|aN!#xB$!#Z{%SCW!#Z~:!#y}$!#|\/<O!#|\<!#zz'BL!#Qi1!sB&!#tT2<!#tT6<!#tT3<O!#|P3CX!#|P;=O!#|P5=O!#ym2=O!#|P9!2a>+!sr%!#|MB!sV%!s~&!#|M3!,n\$!#Z=+CY!#|M%>O1O1SCZ!#|M5?!u8/]!s>2!#XD'C[!#XD1f?!u[4?O!2ym64!0yR'4i!sq%\!wv+]QC[!w@,!tX'O!#|J3?!x>7?!x>7?!x>4?O!#|J;!2aL$!#|J$?O!2y[2O2SC!2[I/f@O!#|J2@!z_1SC^!#|J%AO1Q4nfA!#Vd$_!#|J2!2]h6fC!u\7C!u\7C!u\4CO!#|J7C`!#TX,\!#{|,!sX+!u]$a!#T~-fD!zR-D!#|J+Cb!#|04!#S3%c!s@0F!xv'1SCd!#6c,Gp+052fNO3fQO3SCe!#RU-Zp+053fO!sC'fQ1F!$70$!#|L%I!#t%$Cg!#Aj%hO1Q4;QCgO!$PH$13!#|F$!s2%4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!#}5$!#z=$D!s+$E!s+$F!s+$!#zC%pB213!#{w$Hp+04!#xu'!s%CArQ1BQ!#z;5Q!#z6XB^QB_!#;fT5hp+01E!#;i$i!wh/a!#tT-p!#w5$SCj!#w1-b!#sc2gO3SCk!#v;-cp+05k!sN$!|@%l!#uE-dp+05l!sI$!sg%jO3SCm!#tO%j!#tO3f!#;n1n!#pd-!#sV8h!#:q&o!sR,l!#r]9j!sR'p!#p<-!#qd:!#o|kf:OV!tH'q!#qa/o!#qaOp!#<h0r!#ph<pO1SCs!#<l-Cs!#<h8Cs!#<d%sO!#<d/Cs!#bV2s!#bV2s!#bV/s!#<T3t!#p[<uO1SCu!#<X1Bv!#k9/v!#<P5Cu!#a{%u!#<H@!sN$!#4o%!#<D0Cu!#<@0vQ4fQB|O1SC!#nV6!#iR$x!#<@4Cx!#<<-y!#<<1!s^&z!uG/Cz!#<<564!#mW'4!sq%{O!#<<,y!xB,!sx%|!#<@6C|!wr3|!wr3|!wr0|!#<07Cx!#<+$Cx!#<$5}!v5-lQC4O1SC~!#la/~!#<$/D0Q4mQC7Q4nQC!&d8$D1!#kc2C8!#;~5QC<O1SD2!uJ2D2!uJ2D2!uJ/D2!#;v6D3!#;P+D2!yR%!sP%2O2SD!&wg,4_QC?O1SD5!sL&5!#;n&D!/n&,CA!#;j&D7!#gw/CC!#;k+D8!#6e,CDp+06=p!45m$p!42~%D9!#f00CE!#e7'>!#e0%!sQ+:!$L2'!#fZ%n!#e<lOVSD;!#<w$D<O1!#e:~!#e:T!#<g$013H!s+$I!s+$J!s+$K!s+$L!s+$!#ed$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#c-$b!s+$c!s+$!#`}$!#_L$f!s+$g!s+$!#c2$i!s+$j!s+$!#a'$!#aC$m!s+$!#_|q!#_w~!#_wHUfTp+04Pp!#_|-3np+!17f%!#_|5!1Yp$^p!1lz&Vp!2yc&B!#_|1!{N$2f1OH!#V9/CNQCOQCPQCQQCRQCSQCTQCUQCVQCWQCXQCYQCZQC]QC^QC_QC`QCaQCbQCcQCdQCeQ!#E~+BQ!#Ei$B!#Ei~!#Ei~!#Ei~!#Ei1CiQCjQCkQClQCmQCnQCoQCpQCqQCrQCtQCvQCwQC}QD0QD1QD3QD4QD6QD7QD8QD9Q!#5<+BQ!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48RH!#48%H!#48~!#48~!#48~!#48}H!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48SK!#48%K!#48~!#48~!#48~!#48}K!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48VOBf4!2rV$!1L\$!#}70Yf5!%1:'9cSD!4v>'!#}7'Zf6O3SD>QA]f9!%9C+4QAaQ!sU-D>f9Q8vQA`g05;7SD!4|C'!~j$!sp&p+04WO6!$$d5>fQ>iQ!$%?[?jQ?kQ!$%#I!$+D$8vQB;O2SD@!%$;$DAe!t36!#3Y$!&P2T!$0kV?O!&P2/SDBQ8iO7SDC!%+r'!s}W!'QY%oQ1!&Ph$mO3SDD!$0~G!s[%DDQ=T!',1$!/m8SSD!#7['!/f~'qQ?UO!&%k$DFQ8rO2SDG!sF&>|!/lv$1!wY$H!#a@$1~QDH!&[8$!/lt:SDIf0!#o3+!'Rj-JO3SDJ!yo<!tF%6O!'fp$DKQ2~QD@Q>DO2O2eO:!y'6@=Q@>!zk]@@Q@A!zkQ@4QCJO2SDL!zk&M!zko!ywq@8O3SDN!ywON!yw]!uk&!yW4>=O2SDO!yW,O!yWAQ!y9G@4!#hi%L!y6-!#wT%D>!6:L$5<KSDPp!%E{%\!#5U,5!s2$f7p+04Ofaf`!#DT%!$sML!%3Z$]!%He%\Q!%]U%5SDQ!%3h2!$692DR!%3k2!$692DS!%3n2!$69,DT!%3q2!$692DU!$697BEO4SDV!$6+:BFO7SDW!$5x:BGO7SDX!$5l:BHO7SDY!$5`S!%34+SDZQBKQBMQ!%-h-!%-V'!%-?$BQQ!$01%!%'g&SD[QBSQBTQBUQBVQBWQBXQBYQ1VfF!#l<%\!$Dq0Gp+05!0FQ%5!0FQ&fRO3SD]!sM-1p+05!0MG%53!sM0^!#np01WfIQ!$xP+D_p+05!0EQ%5!$FZ$SD`!sc'a!$#<,!sc%!%n},SDbp+056!sc&5!tE'SO3SDc!#rv+!s_%K!s_/dO1Q4\fKO1O3i3q4HRC!#KO$qi3r3HM!s3%r!s+$!#Kn%i3s2s!#F>$!%#r$!#Kz~!#KzA!#Kt&!#K,9!s%5!#Ktu!~^N!xR$h!wm&g!~^-!$1p/`p!$,-5Df!$,--ap!$,-5Dg!$,--!y%$!$,-,Dh!$,--cp!$,-5Di!$,-7BeO4SDj!$+x:BgO7SDk!$+k:BiO7SDl!$+^:BkO7SDm!$'[S!$u5+SDnQBoQBtQ!$o?-!$n0'!$mu$B}Q!#~W%!$kY&SDoQC3QC5QC:QC;QC>QC@QCBQ1VQCC!|,&p!~c0!#z&%>!x/%6=!x/&p!5+_$SDq!~g26?!sP&>!sP3r!~j3QD;!}M/sp+06@!sd&?!sd3t!~k3QB]!5_{%!#zugOVSDu!t]/vp+06!&=m%6@!t]-_O3SDw!%W~&\QB]fp!tXmOVSDx!#Te'q!s+$r!s+$!#Tq'!#43$!$bi~!$biH!s+$!#Tq~!#Tq~!#Tq~!#Tq~!#TqaVfUp+0!%a`$!#Tv'3op!25</!#Tv0!2WF$_p!2jP&Wp!3w9&!3~U1@!{P$!uc'J!#DY%DQQDRQDSQDTQDUQDVQDWQDXQDYQ!#@W-!#@+:!#?z$D]QD^QDaQ!#=q+_Q!#=_$_!#=_$pB1!|=$!#=P2!#=J~!#=J~!#=JtDeQDfQDgQDhQDiQDjQDkQDlQDmQ!#9D-!#8q:!#8f$DqQDrQDtQ!#5X+_Q!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_hg!#4_%g!#4_~!#4_~!#4_~!#4_~!#4_2g!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_g!$v-Ag05=]SDy!#dNT!%w9$@mO2SDzQ5d!/R:,!/xj$!6p{&D{O2SD|!#d0&6!$u2<F!sx%QD{O3Q6j!#Q~$!$th'!$LE+Xg05>ASD}!1<1$4fQ1X!s/'G!&'A+\!#Nj-~O1SE0O1e!#7i~Eg05?VSE1Q1GfKO1Q1GQDdO1SE2O2QE1QE2QE2O2!#8%~!#8%~!#8%~!#8%~!#8%,!wb$!#V[&x!y8-E3O1SE4QE4O2!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$dj!#f+%!12B$O1!2ts$56!#F5~!#F5~!#F5~!#F5~!#F50jp+06A!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7d!']6-!%>kC!%<QTg05@eQ1EQ<[O2SE!&?U$!4?uL!-[j,O!40&B4i!#?M$8Y!%<6+p!$&n,!sM-L!$%;%!%}1$O1SE6!$ob$E6!$ob%ep+02K!#8+~EQ4l!#W-%l!#W-~!#W-~!#W-~!#W-~!#W-2l!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-h!+[Y,!3Pu$!+[V1!3M^'!+ZV1^O1O!+Y71!+[S5_!+Y44!+[P;_!sx212>!'pjG!+[M-b!u91!s;%c!u94!s>%d!u9B!sL%e!u9H!sR+!u95!'{=]!#<OZa!#[~T!#[s5!'fX&!1uI%E!0RW$1SE8O2SE!+-}&!$Bl+!-9b82O6SE:O8!tdh!t^$!tW,;O2SE<!tW39WO8O!1+h@!+~]1]!#]{+E8O3f!7Y>%!s<-;O3f!%+V'!xH$!+~g+!%+C+np+050O1O2SE=Q2~!s8,Q1PQ:oO1SE>O!%/l%!sH3!12J&!#?p,!'~D~!'~D4!u}+1Xg05AHSE?O3!uT2!~n%SE@!u2+4!3Yz+!vT0!sk$B_SEA!sk%!sY3!v#%!vq'eQ4mQ1X!sF&\O1!s9&E0Q4nQD~!s7$OD!%S62!&Qh$2g05D4SEB!',m%L!6fU%3Q!&jE&8Q3Q!&jE%7eSECO2SED!&s:/Z!&s:k[O!&s:?!sE-m!s62q!s62u!s61!%L~$!sF-!&s:6[!&s:Ng05DRSEEQ@jQEC!z=$!'Bc$!|l$FfHQECO!+sj$@QEFO2SEG!1q1'EDQEF!%bm%!1qh%Q6!1F^$O1SEH!s<$!'2H&N!wY/O3SEI!1rX$!}>$J!'Hc$6MO1SEJg05EV!s3&K!1rG,fMQEIO2QEJO3Q!xZ+NQ2}!xC%LO2SEM!xC0\!xCl]!xCA]!xC2]!xC2]!xC2]!xC2]!xCA]!'%&O!x>&L!x>,!tc+O1SENfJQEL!xE,NO2!xB,MQEN!v}/O!w~&2B!|Y,2B!|Y-OO2SEP!w<0]!w<l^!w<A^!w<2^!w<2^!w<2^!w<2^!w<A^!w<WO!w<,!uX'O1SEQfKQEO!w;,QO2SER!w>,PQEQ!w>/P!6tH,zO1SES!wF,ES!wF-TO2SEU!wF0^!wFl_!wFA_!wF2_!wF2_!wF2_!wF2_!wFA_!wFWT!{\-T!wF,VfLQET!wF,VO2SEW!wF,UQEV!wF/Q!wF,<wO1SEX!wF-X!wF-YO2SEZ!wF0_!wFl`!wFA`!wF2`!wF2`!wF2`!wF2`!wFA`!wFWY!wF,@fO1SE[fMQEY!w@,[O2SE\!w@,ZQE[!w@/R!7?',vO1SE]!w@-]!w@-^O2SE_!w@0`!w@la!w@Aa!w@2a!w@2a!w@2a!w@2a!w@Aa!w@W^!w@,1MO1fNQE^!w=+!0s\&!#89,_!s;+3Q9{g05F^SE`p,1vfSO2SEaQ1]g05GiSE!6_%&f=p+04cf?O3SEcfSO3SEd!#=7+S!x%&!wy$O3SEeO2SEfQ1cg05I5SEg!&e?$O3SEh!,b@$!sb/bO2SEiQ!0{]2fS!0{Z$Ej!0{Z$Ek!sD,2^QEQO3SEl!sX3!tW%S!tW&mO2!~?$SEn!sO3}O2SEo!0{s$Ep!sD2!#?W'SEq!t09!'1O%ErO2!{/$SEs!sO228O2SEtQ:8O3SEu!sm3pO2SEv!0}d$Ew!sb3;O2SExQ2=O3SEyQ2]O2SEzO2SE{O2SE|O2SE!u8$~O2SF0O2SF1O2SF2O!26='^!yh$!7lu%!#Bq%f0!w,$!#B\$SF3p+04SQEifKQ1bQ5GQ5HQA8!s2$WQA7!7/M3O3SF4!sB&2C!s/&Em!s/'e!s/'r!s/'IQ54QA7O1SF5O3O3SF6!{3'SF7!#Lg$O6Q9{QEkQF!u24j!u211l!u2,8p+04OQEjfKQ1j!u2-jQ!t#2lQF1f3!s1$nQF0f!z?$EpQE~!t=3}!t=123!t=,9p+04GQEofKQ1}!t=-}!t=3qQE}f5!s1$sQE|f1!s1$uQE{!t=2!7Ze$!t=,:8!t=,:p+04CQEtfKQ28!t=,28!t=3wQEz!u>3p!vU2y!t#,;p+04KQEvfKQ1p!u>-p!t#3yQ2]!u$3;!v?2=!t#,<p+04?QExfKQ2;!u$-;!t#/!sv2?!sv2@!sv,=p!'sB$\fKQ2?!sv-?!sv-!-/d7Eae!u7$dQEh!#3r12dO2SF!1+]$ep!#\#%1!#3~32hO2SF?Q!1,g7bO1O!1'U$F@!s^2F4O2SFA!#HI+!t,&SFB!t03pO2SFCQ!1,a'!sP+D!sP3tO2SFEQ!1,^'!sP+F!sM0yO2SFGQ!1,X7!u%-HO2SFIO2SFJO2SFK!#363!7P%$!yS-!vI'!3Dv$!wf&p+042QF>fKQ2d!wc-d!y\2F@QFK!t03h!t04!w+5!7Jv'!t>+3nQF?fKQ2h!t>-h!t>3BQFJf4!s1$DQFI!tI3p!uS5q!uS73fQFCfKQ2!|1-2!|13FFQFH!t03t!t05u!t08bQFEfKQ2t!t0-t!|:>y!vT8!xW1!vT6aQFGfKQ2y!t5-y!|Q8!z7,!|0'!#uU%bQ1MO2SFL!|;3!|17Q!sM$!1%Z1!{z'Q!sj6!{k&!sA7!{\&!sA-!s>%!{M6!tE-!uP&2O2e!uI64PQEcO1SFM!uDIM!uD?M!uD=M!uD=M!uDFM!uD7Ede!y+'!#CI$!y#2E!&}O$!xn+Q!$}RXefA!'2-6f!sB$!$|;$cO!'2-3g!sJ$!sE%dO!'2-3h!sJ$O!'2-5i!sE$!s_%g!'2-'g!$}83!$|,+h!$}53!sB,i!$}23!sB,j!$}/3!$}+/l!$}+O!$}%G1F!#Is'5!61b'51!xG'!$}B'!#~P>!$}51;fWO3fZO3!$}#2<fX!s?3Q!$|_$=fY!s@'!$pa'!$|<$>fZO3!7hB$!$vS'Ddp+05?f[!%sL'!z--cQEg!$|Q%L!$BM,FN!z6%i3t3HX!$$1$t!s+$!$$7~!$$7gdQ1E!s%H!$|D~!$|DH60p+01M!&{B2`p+061!sF$!${,$n!xX0Bap+062!sK$!sF%o!x^0Bbp+063!sK$!}V1!$|0$64!sF$O!sH'!}W%62!$|,3!|X+63!$|&3!sB,4!$|#3!sB,5!${|3!}W/67!${yO!${vG!}W-6<!%{k'!89#'!$|7'!$+X>!$|%2Fp!6}a+f!}^46Gp!6}Y$!sE4Q!${X$Hp+01e!sF-!}j,vp+06I!s?&p+01g!x80E!wi$J!s?&!'S$%@!}k/QB]fq!$z\lOVSFO!~e/P!~e$!$/5$!&U/$!$/M~!$/M~!$/M~!$/M~!$/M~!$/M~!$/MK^f]p!'RE'p!'^]&7p+03>p!3h%4:p!4Bo&g!$/W0Op!5m+4H!{s$!''>+KQEff0!#GK$g05JMSFQp,1v!#^O'fSO5SFReQFRp,5CCOREf>p+04df@fTfA!#B`YffB!#B`6!#BA3!#B`0!#BA&p!#C-$!#B`2!#BF&!#B`4j!sE$!s_%!'0g'4h!#B`=i!#B`=j!#B`=k!#B`@m!#B`~05!&{M'52!#B`^!#BG$[!#B`4!#BF$[!#B`5!#BF,!#B`1?f[O3f\!#B`5@f\!ws$!z1%QFNp+05Af]fqO5!uM&!$^:&fM!#7'-SO1Q1XO3i3u2H!'Bp$u!s+$!#Bp~!#Bpme!#B%8!#B;7!#Bp~!#BpF1p+01N!#Bp7!#BP3!#Bp1!#B-&p!#C?$!#Bp3!#BU&!#Bp55!sF$!sa%3!#Bp'3!#Bp=4!#Bp=5!#Bp=6!#Bp@8!#Bp~06=!#Bp'=!#Bp_!#BQ-g!#Bp4!#BP-g!#Bp5!#BP3!#Bp1!#BP&p+0!8Y#$!#Bp1K!s?&!~'-Pp+06Lp!-nk&=O5Q!$JC$1X!#Au%u!s+$!#A{~!#A{~!#A{~!#A{~!#A{~!#A{~!#A{Q_f^p+0!#z3$!#B$+8p!3xq&!#B$52lp+02hp+02dp+02`p+02Pp+02L!#B$1fjfi!uu-0OLf^!s2+;!+;0NfW!8dL$Q@XO2SFTfD!'~Q%!+;2/fAp+04gfCO3SFUfD!+;+2FU!+:[F!tfPXQFTf!3kl7fBp+04hfDO3SFVfE!t[4V!t[E!+>KRg!+%g%f!t_7p!#Cg'p!#_N+f!+>H4fC!sK$fEO!+bjM!vIFZQFTf!66w7fD!tj$fFO3SFWfG!vI4W!tW?!tJG[QFTfH!++u03Q!8k,'!t[0Ep+04kfGO3SFXfH!t[4XO3f3!t[9!wvSk!wv&j!wv;np+04mp+04l!wv%j!wv6G!sK$fIO3SFYO3SFZ!w|I!vO?]QFT!8[u'!s:&5!vO7FYfJQFZf5!t@3!t'>^QFTfK!t'16Q2Of2!wT5H!u}$fJO3SF[fK!wT4[O3f6f2!tJ/!wLSo!wL&n!wL:52p+051p+05!#_>$4n!wL6Kp!'e0&SF\O3SF]!wLI!v>6`QFTfM!v>18Q2Of4!v>5Jp!'fp&SF^fM!v>4^O3f8f4!tV%!t95aQFT!8\^'!s:&9!8t8%1O2f5!x]3\fNQF]f9f5f1O7!w1R53!w1%5!xW%SF_!w466p+055p+054O3SF`!sV%!w75O!sN$fQO3SFaO3SFb!w7H!uv1cQFTfP!uv1;!uv&3O2f7!w85N!ti$fPO3SFcfQ!w84cO3f<f8f4O7g05KhSFd!vBP6!vB&5!zM;9p+058p+057!#Js$5!v<6R!sK$fT!#7kFf=QFd!tiG5!ti&4!vO1?!#6H8!tu,!uM$!tz%4!tz6Q!sK$fS!tz$?!tz9f9!tr$!ti<!4f0%5!+=J$SFe!tl+>Q2Of:!tl8!tg%!uP$O3SFf!sg%!to5P!sN$fR!to$>f:!to/!$1Y$!t^%F_!tD+=!y[&5O2f!4F^$SFg!|V-!{=&Fbf=f9f5!yB$LBSFh!sn2eQFT!8c%&FgQAhQ!+C`02L!$6M%iQA!2Cy'LO!+C`0Fi!+C`+1O!+C`/Fj!#r8&!su,!+C`%2L!$Ad%1O3SFk!$TW%FiQ!+C`555!&qu$!y02g!+I>154!+I>C012JQAkQAl!t?&Aj!t?86QFip!|5+SFl!tC+h!+Dy055!tB;SFm!tE1FjQFk!+F@&1!tE87!u^%6!u^1i!+E%156!u^HfXQFi!+F:,!u;/QAjQ!tn+f0i3v4Hms1pB213v!x'%QA\!&4\,A1!s3,f1O6g05M!892$!#6S0!wt%Q!z>1!yP'jQD`O1SFnO2g05Nb!#7>3!#6n$oQFa!sg$fR!si,!#ciW!~V&!#ci2!#560!#ci3!#5Z%!sE%6!#ci35:!sJ$!#ci55;!sE$!s_%9!'mR'9!#ci<5:!#ci<5;!#ci<5<!#ci?5>!#ci~05C!#ci'C!#ci^MfiO3fl!#ci4Nfj!s?3!#ci%Ofk!s@'!#ci1PflO3fm!#ci5Qfm!#ci4Rfnp+01CO5!#7\+QFSp+05SfoO3SFpfp!#<m3pO3f[fWfSO7g05P;SFq!8#o$!#=O$TfpO3O1!s9%!#dc%!+cx0!sI'O2i3w5HPOSTpB113w!s+$!#do~!#dor56!#;w&!s%C!#do~!#doIBp!%ux$!#do5C!sF$!#cl$@!#do5D!sK$!sF%A!#do5E!sK$!#do7F!sF$!sa%D!#do'D!#do=E!#do=F!#do=G!#do@I!#do~06N!#do'N!#do_Xp+0!78`&8!#do4Yp+026!sE6!#do%Zp+027!sF-!#do1[!s?&p!7+O$!#do3\!s?&!#do2]p!7+c&N!#34/!$$z'r!$$|l!++y-p+06^p+02;O3SFrp+02<!#4@3r!#g7$gp!8'u&_O7!$Jn%B[g05QMSFs!#4?-QB]!8]G%!u%hOVSFt!u&1_!tx$O3O1SFuO1Q!tN+Ft!sE3vO1SFwO!$?g'!#3,$g05RiSFxQ!se%xQ!sN%yO3SF!7D_&91Q4_!s?&{!s1$!3ct$91QF{QF{O2SF|O3SF}!$,x$B[QFw!$Zu$FzQF}Q5G!#4D'Fy!+Zo'F|O2O4O!#ic$!']b$!#jA~!#jA~!#jA~!#jA~!#jA~!#jA~!#jAV50fop+0!+a}$!#dn+Ip!4DQ/Np!4K`/=p+039p!%6'&1p!'_e/\p!5lr'f{fz!v?-Af0OMg05TGSF~p,1v!$Q|$54!$R-&!s01p+052!#K;+2!+jR'G0!&V|1!stMG0!&WA$!sYM!tI&DQA_g05U]SG1!s`1!sG$O3!%8;-56O!%8;45!5504!s>%!550;!%8;-59!%8;L5!54}6!%8;Q5<O!%8;45!/K-4!s>%>O!%8;E5?!%8;L5!/K$5!-'b\!+_S>!%Lc?!2pg$c!'eIA!uA$;SG2Q1EQ2~f0f!%4u&;SG3f0!yB&HO!2x9'!s+$!/:+~!/:+4G4!xk1!v@$>PQ!/I`545O3!s\$!&Ww7!&Wq9!sw%?2Q?3!/Dz647!1{F/!&X4B>DQ92QA~O1O2SG!3r8$eQB!%8]&3sQ>DO2SG6Q2~QG!8qr+O2SG7O2SG!3nR$!%6\$!#Fl&!sY%9!sY&3IO2O2!sM,!$uO'!sM%:!sM'A!sM%!sq%!$_h25!+-%$G;!-xk$!sY%G;!#EQ$O!6D1C!-r'[!&Xk'!&a~A1!{#0!{%CQ1!#b]$!&`$$Q!uG%?Rf0!}A&!6C|$!w2+!3$F&G!-9d&1dQ6?!-qC$G=!vf&>QG7O2eQG8eO3O=QG4!&fr:!'iH343O3SG?!zI=!&g/D!'iH645O4SG@!zLHDAeg05W2SGA!z9,8vO2SGBQ!&aU$!z9,!yd/!z3+!sS%C!sS&!z3%SGD!z66!sP%E!sP'!z6/G;!-[N$!sA%!yv'SGFO2QB0QGDQGF!z&v!#5V$!/I:'!z&BiQ5B!-XA-!z&Jf0Q?{!z%&|Q;{!z&1!ve&O1SG!0&e%SGHQGDeO3!ye=!&el$!yP\!&el$!y8KMeQ!y3/!&aO,!y0B!sP-!y,'I!y,6!sM/!y&2!sA-!y&,J!y&&IQGJ!y&|!-Sf'!sSA!-H}$!y&X@G!uR%@H!y&0Q!xu'QGI!xr&g05WLSGKp,1vQFnQFnp!#f;$O5eQ!s=&2jQ4PQF!7~b$!s3&aO1!#CD%!sQ$f0O<O=!$lU&pB013wi3x4Hms!#N$$xf1!6Qf$1!,4F$10!6Vc1!s+$0!sL'!6RH$!sL%12d!sL11!sLH2!sL?212H!zB$ui3y3Q!3Zp$3yi3z3Q29!s3$zi3{3Q!3[V$3{i3|3Q!3[u$3|i3}2Q!s?%}i3~3Q3!s3%~!s+-t!s+$q!s+$r!s+$2!s+$3i405Hput'pB214!sx%p!s+$si412r!s>%1i422M!te$42i432M!se$43i442M!t=$44!$$]RQ!$$]%P!#y69!,1l$Sp+04R!$$]$P!#uI4!&/U+T!#V8/4SQAo!$27He!ue$!#ni%i454__rc!uI$!#T,$vi464HinvpB0146!yQ+1!yQ9i474Hfr1!sT$7!sTE83HR!sS%8!sSE92!sR&9!yfCi4:4Hsok!u?$:i4;3Hfb!s3$;i4<3Hv!s3%<i4=5Hpins!s5$=i4>4Hsc!sk$4>i4?3Hs!v'%!#7%$M!xTS!#~d%4!#~d:!46L%!#E-$!xT$5Q!46Q2Q!43f$2!46R79!46R-8!46R-!47/$SGLO3!46S@9!yQ18QGLO3SGM!46STe!s/$K!s+$L!s+$M!s+$Np+03mf0p!4U#'f3f4O:i4@2R!xL$4@f0O1Q4IQ72O1g05XY!u~$xQ!4?}$m!uC&NO1SGOQ5Ig05Y5SGPQ!-L?$!s:$O3!s4'NQ>1O!%UH$YNp-0QGP!%Zc$g05Z0f0f!u''!u$%dg05ZN!sc&!tB+n!tB&QO1SGR!t-0Q!t-$f0O7i4A5lemma!u<$Ag05[DQGN!#kh+]!s}'y!zr%!s`$!4R-+2f1O3O1SGS!#P|%!s@+1f0!4O_$!se'!,Eo$>!%r1$000SGTQGS!sF,!,FZ$!sF,g05[e!tC%!,E[8!ux/!t}&GTpB1!s;$112d!wx%n!7?V%!#3%$!09G$!tB$5IQGO!%U1$!-M:%H!|-S!$+>%43!|-;7!|T$p!#O2%!sP$!|-,f3!{x67!{x/6!{x/5p+042O2SGU!{zC7!$YW,G!s}$6Q!s\%!{zS!s-$J!#eB%!#\V$nQ3iO!+VX$SGWf!'oF+p!4HO&3!s93!'i:&!s;0!4?3+!s=+4!6nf%GXp+03kQGX!3Ol%!4Fw$5j!4=aV8!#3#07!vm&!&2\%!4?j85!4F9-!3Y3%1SGYO!%aa,74!#Yz$74!-u`&4IQ1OO!7,2&35f4!vI,!{}&5!s3$!z^$=pB114!0N&$KSGZ!s/$L!#v\&012O!4BAP!xW'!yD&!uU?4!uU%7:O3Q7<Q4IQ78!u-+79!u#%7=!tT$!s+$4!0Gi$!#5r0+041!|r%lf7f8f4f2O!'+2$!7?#0!xG&!xs44!4Kn/!sU01!sU7!+0:,!s;,!v|%f0!s80!sb+!yT&!%CY&!yYR!4Hr&!vp%8!vp?7!vp%!y8$!x97SG!+1;&!t[+!{O$\!t]KGMO5SG]!tI0!36K$35!sz+3iO2SG^!v@%!zf'G!0AH%G^!zf-G\!x^+G^!x^%!4b]$G^!#5F$!4bJ'3n!4am3!4eS&!uQ$HSG_Q1a!3bx$!4ap$mQG\!#_b$2!#Gi&!y\@3!#7P%f9f:f6f4!y\1!xF-Q!xF2!7jY%!vz,Q!vz/`Q!vN<Q!vN/a!vN2!0CM%Ga!vN/`!vN,a!vN0aQ!uv7`!uvk!6w_=I!sF=!4h0%=!u1$WO1SGbeQGb!3RF&!,im&0!%VQ%1!%VQk2O!%VQ?!sE-m!s62q!s62u!s61!$[D$!sF-!%VQ6!sE,!#:I$!,Fs$Q!4Kl'!s$=!,a\0GcO3SGdQ7IQ>1Q7JQ7q!-Y,+SGeQ!3Rh2tQ7wQ>:O2SGf!s:07uQ7|Q6SQ6PO3SGgO2SGhQ85O3SGiO3SGjO3SGkf!#Ap+Q88QGc!4C%'Gc!4C%-O1!3Ua,0QGcQGe!3Wf+GdQ7}QGj!3Wa+0!4%V;`!|R&!#^5+{!&%^/!#e#%l!&%a25!#pL8!5hy$O!#n9/SGm!&%d57!/[r5Gn!&%g;7!#n?4SGo!&%jS!34M$Gp!&%m2;!#pX8!0=8$!uE3q!&%p5!34J6Gr!&%s;!34J6Gs!#paT=p+04A!#4o%!0'#%!s9$O2Q5x!tG'5p+04C!#4u%!uB1uQ!4'l~!4'l;96Q!4'-0Q98Q9:Q9>Q9MQGlQGmQGnQ!xPJGpQGqQGrQ!vaVGtQGu!3fj/9YQ!3u`6!/\K~!/\KA!s+$!3dJM!%dF$!3u0,2!#8#k3!#8#@3!#8#13!#8#13!#8#13!#8#13!#8#@3!#8#040!#8#Zv!09p$Gw!3uJ-!3e^8Gv!3u9'!~6$!3e^00QGc!3u3/GdQGfQGi!{'~!{':p-!$`0$!'W|Wi!'P7B!4D{K!/\[&!'OWS!s+$!4DZ,!4D02>9!'OL=!s+$Pf0Q!4CL:d!2wW~!2wW@Q!4@p-Gc!z9&!4@p$SGy!s?-xO2SGz!4@s0Gz!up%1~QG!4@s$SG{O2!zD5Gf!zD1hQ85!#FM&!82{-4!6BF$2~!s5,!82{,!14p'3O1!}K,!sV&!}Z+!#Kh&!s\%!#HC$!6x9%44O!0oK&!6C-$!#LE&!|j+!6]0&45!$Co&!#?5%!s|+!2VP%!sw&6!tN'1!3Qo&!$12$;!sM+!sj$!8C9$1]Q;qQ39O2Q3cQ3gQ3!7F'+!7VI$4!85s+!s5'Q!0hm+!#@s-A!sO+!s5'!7E%'!sO'!#4u$!,TF$G|Q!2Td'@O!6F;9!3JV+!s5+!#>X/!+Wm$G}!sa7B!sa1BO!9hI3!vw&!+V{'!s5+!wx2!sU'!#6E$!#?#&~!#L`%~!s}'3EQ3MQ3UQ3\Q3rQG=Q?U!#Ds,@!+iF7!#BT4!8#+$!#BQ1OO!#BQ8!78H%!#@5-!#BN5Q!&E@MQO!$4'F!&ZK/!$/p3!#BH$U!#9f$2!#BE&U!#BE4W!#BE5!#7=\!#728DB!#72I9S!#72%!4VY&O7SH0!'aJ`T!'hC0!,tD$SO2SH1O3SH2!'aUM!sf,PO2SH3!'a``1NQDF!wR$~f!9p4$Q8qO2O2SH4!#7%%>V!#9A$!t~%!+Jm%!s8%P!#9S=f!4LN+!/yc+@!#D>&i4B7__sat6!tj$4Bi4C!s7&6!s7$Ci4D!s7&7!s7$Di4E!s7&8!s7$Ei4F!s7&9!s7$Fi4G!s7%7!#q}$Gi4H!s7&!#wQ$Hi4I!s7&!#wn$Ii4J!s7&!#x3$Ji4K!s7&!vY$4Ki4L!s7&!tx%Li4M!s7&!tx%Mi4N!s7&!tx%Ni4O!s7&!tx%Oi4P!s7&!tx%P!vy&!4YM$!vE+!w$%6!#:d'!s?,!xY$7!'e=%SH8eQH8ei4Q3CfZpB014Qi4R3CP!#p`$Ri4S3CI!s3%Si4T2CS!s2$Ti4U3CZP!s3$U!xw$Ki4V4Hput!s:$Vi4W7Rhold64!s7$Wi4X5R!,,T&4Xi4Y5R!,+I&4!$KO$!$M}%i4Z5CTOT!tE%Zi4[6Cflush!s6$[i4\3CWB!s3$\i4]3Csp!s3$]i4^4Rl!-<&$4^i4_4Rpt!s4%_i4`4Rhv!s4%`i4a4Rnx!s4%ai4b3Rpl!s3$bi4c3Rn!t:%ci4d4Ro!uJ&di4e4Xmsg!s4$ep+01cfvp+01Kf~p!9in&Op+01Gp+01Cp!6di&jp!6k_&hp!9d<'!$T]%7f6p!6e4/lp!%PM&`OHQH8e!xR&!#@:/|O2SH9!xW$!xT+H9!|W%!#@/9h!#@//!4=Z10!4=Z;d!#WJ%!s@+9h!#P1~!#P1:!4<}~!4<}:!4<l79lQ9nQ9o!#S-~!#S-FqQ!48O3?O!48O~!48Oo!#S'&Gw!48ODGv!48O>!{C$!48O-Gd!48O70!48O/\Q!48<B!tp/J!tpE!48<=!tp%3O4eQ!487$Gd!487-O6!46^+!sQ$!#cA$GeQGkO3O4SH:eQH:Q!48/11QGvO!48/<Gh!s/'!#d:'}!t$,!4883O3SH;!48:01QGvQH;O4SH<eQH<Q!48513!&;N$H=Q!48,63!&;Q$H>!&;Q$H?!sG6pO2SH@!&9G$HA!sG6}O2SHB!&;8$H!44333!&:O$HD!&:O$HE!sG6dO2SHFQ!&,%'4!%s;$SHG!sS6hO2SHHQ!&+L7!6iM$!sa$I!sa6lO2SHJQ!&0U'!t6+K!sS6!un$LQ!&+9'!sS+M!sS6tO2SHNQ!&'\'!sS+O!sS6yO2SHPQ!&'07!u8-Q!sa6CO2SHRQ!5KV&4!#qO%HS!sY%T!0|h$HUO2SHVO2SHWO2SHXO2SHYO2SHZO2SH[O2SH\O2SH]O2SH^!47H$eQ9{QH?QH^p+03a!s4$AQH]p+03]!s4$CQH\p+03Y!s4$EQH[p+03U!s4$GQHZp+03D!s4$IQHYp+03@!s4$KQHXp+03!z[$HMQHWp+038!s4$OQHVp+034!s4$QQHUp+033!s4$TQ3nf7!47HGH!-Sx03!#`[k4O!#`[?!sE-m!s62q!s62u!s61!#V#$!sF-!#`[6!sE,HS!#`QTH_!47X5H!44j&H_!47X5H@!sD,!47P4HB!sD-!47;3HD!sD-!4733HF!sD-!47'3!~/%!sD&!46n3!}j%!sD&!46f3!}[%!sD&!46^3!}L%!sD&!46V3HP!sD-!46A3!|x%!vJ&!46AEH`eQH`eQ:^QH_!zF%:lO3SHaeQH!|`$!4-H$!4-+$!4,h$!4,L75O1O2SHbQ31!s8,!4$K$HcO2SHdQ1]Q!4+o7!sa&eQ!4+o'!sa,fO2SHg!s[1!#\J+SHhQ3!#\\,!s[&iO2SHj!s[1q!s[-k!#Yd+5!/P0$2SHlO2SHm!s[1u!s[-n!#[M+5!#[M%SHoO2SHp!s[0!|4%!s[&qQ!4+b'!tm,rO2SHs!v,$E!t>1{!sa-tQ!4+5'!sa,uO2SHv!s[0!#6T$!-Ay%HwO2SHxQ31QHw!uO&yO2SHz!#6e%{O2SH!sq$}O2SH~O2SI0O2SI1O2SI2O2SI3O2SI4O2SI5O2SI6O2SI7!4+H-!4Yk~!4Yk3=p+04D!uT%I8Q!#ZC'D!#ZC4F!sL&9O2SI:!#uh/I;Q;eQ!3|j6!1mL~!1mLB!vg~!vg4I8QI;Q;mQ!3xf&!1+u1F!3xU~!3xUII7Q!3xU'!v:~!v:;!,N08D!y7~!y7~!y7[zQ!3rC9D!3rC~!3rCII6Q!3rC'!y7~!y7C!3rC0E!y7~!y7~!y7Z<2Q!3oc9E!3oc~!3ocII5Q!3oc'!v:~!v:;!2ZC&!3mf0@!y7~!y7~!y7[7Q!3k86!u{~!u{C!y4%HdQI!s/%bQHcp+01R!v<~!v<:!$ZH$!s%;Q1E!s%B!2'L$<>Q<?O3SI<!$mG+!2'1-!s+4<vf7!2&~,4!s2,SI=f;!2'&1;Q<GO4SI>O4!sB+!2'Q$!s\,?!3G{4!sd&2!s<1_Q1Ef;O2SI@f;!sh/Af6!s5,!t8-!tZ4EO4SIB!sc/O4O4SIC!+X6C!'r[V!3GE&2bO1O2SIDQ!8I#-O6SIE!-ey+!tFm<b!t64F!t6C!0Gy\I!+aF&SIGQ<VO7SIH!t<}!vr&=!3H%+II!2zJ$I!21XD!#yfD!3Gm%=O2SIK!2|=+{!'@c2!t0W!vM&K!srK!vB9<P!2|H$IL!w'~!w'%<!w'-MQ<ZO7SIN!u,[!2}L>!s@;d!{NB{!'\Q1O!3kJ~!3kJ%1m!v4-OQ!2}l]!tAM;!tA-PQ!2~-/!tAn!3jf-24!tA-!3tA;FO6SI!2:=-!3j''IS!25S&SIT!25`y!3#n%i4f5__x1!$uH$!10X$!'Jo&B!2K}PSIU!#<Cb1FQ1E!;zx$!+&|+SIV!s?&2!s?3!:~D+f<O2SIXf=O2SIYQ1]QIXf?O2SIZ!sc%Q1~f<f4O2f9!$:]&!sS%[!sS$[!26e&I[fE!s0$fGQ1]fHQ1]fIQ31f=!5ee$I\!#`>$Q!27W'!sl$]fK!sf&]fM!$7h';f!sD%^fOO2Q31f<!#\+$I_!#Xb-!s+ASI`!sMD!$BE0!27~F!3$[,4f!$B{$!s+$!2N'SSIaf!3jVBK!$=/%SIb!#`I+I!#`I&IcQ31QI!6+J$SIdQI9!sI-!#_^$IO1!sr-!20]N!#\}$!#d6$IO1fGfIfMp+01Fp!:^u&jp+!:9B$!73Z$Cp!2Nn/FO!#GI$!#GU~!#GU?;2QI3!s/$0Q;1!#St~!#StB!3jr0B!#Mc~!#Mc~!#McV!#50c!s%$!2Ny1=4!3E90MO2!2r=&!46}'z!2r5%O3O!2OJ%Ie!sn&Ie!$@A&!sC%!#KGG!#I}$<O2f=!#Iz-f!#KQ-!sA/f=!#K>&uf3Q!3Dm$!#K6M=!t73gf=!3F`%!t$+!sf'!s637QI@!#wT'!#K$A!#J&D!#I<[IG!#Db%h!#CDZ|!#D,%i!tP[IQ<]O7SIj!#@Hv!3G4%J!$DGG<JQ!3Gav<zO!3Ga0SIk!t$C!2v:D!wV;QQ<`O7SIl!sg[UQ<dO7SIm!sgZ=:!wpX!0q6'<~O!2VN0SIn!t:<0Q=;!#IT_IOQI!2Y=\IP!#G#:GO6SIo!t#]!#H$;HO!38<-!2VO&SIpO8!s$7!#G~vpB014fi4g5__x12!s5$gi4h!s5$3!s5$h!sP$!#H;Y!#:-h!#G}$<!#G}2qQ!#H$->O2SIr!2z^&!s:%;O2SIs!2WK&!s:%?O2SIt!2WU+f>!sZ$2~f?f!2B/%!#HW&!s@$f;O3SIu!sd&@O2SIvQ1]QItfHO2SIw!s3&JO2SIxQ1]fL!#HC&~f:!t&$34O2SIy!sO&M!#Hh2!t`$zfO!#Hh%zfQ!#Hh-?O2fS!#He$>!2YA9SI{!#HwL!#Hn~114g!s+$h!s>$!2p#fY!2o|%IbQIcQ!$\z'I!$\z/SI|Q!#H`2!$%{$I!$aR'I!$;H'!#Ht:K!#HtJ!#E4%!#Hs$fN!#Hu'!s0$Vp!;,,&!#Hz+B!#Hz2!#EE$!#iQ~!#iQ@gQI2!s/$eQHfp+01J!#F&~!#F&x!#iC?!#ht$!#DL'!#hd/I>!#DLEIA!#gg0!si+IBf;Q=!3d'%SI}!#Cy~!#Cy&!#eCD!#dGhc!#@p+T!#cHI!#@mD!#cKD!#bO~!#bOTT!3tf0I~!#?|1!#^5&SJ0!#=5~!#=5+!s2$!#^+ZJ1!|vdVQIWQIYQ!#]:-4f<!#]:%!#[>~!#[>eJ2f!3&F9!#9H$!#Zg3m!#8qgj!#Zg8!#8kG!#Zg~!#ZgEHjQI1!s/$hQHi!u1$!#8k~!#8kV!#{AM!3Ji+s!3uk+SJ3!sE&J3!#WC7!#7}~!#7}N!#MC:K!3FQ^II!2|5H!#RqEz!#v=+T!#uId!2}4\IM!2}40!tJR!#8{?!#Rz;!#8h3!u&RO!#rD^IP!#RL_QQ!#R1/!3rp8!#:u~!#:u`i4i5__p!#rn%iSJ4!#37e!#;/'1]QIs!#PX&I[!#PN$!#;@&=f5O2f!6rZ%I[!3?&&I[!3?&%!#qB&1]fJQ!#q=-I]fL!s0+N!s0&^fPO2Q!#pwN!#<\~!#<\b!sh$iSJ5!#<bA!#Nl4!#NXim!#<e/!#NY,V!#<bA!#<P$!#<b~!#<b@mQI0!s/$kQHl!$?0~!$?0B!$WN&I!%2o1I!%1j%!sD+p!-[{$!u<$!$?O~!$?O~!$?OP=@Q!3oh3!:9G$!v30D!$?_~!$?_GpQH~!s/$nQHo!yc~!ycCIc!yS,!}@$!yE~!yE~!yE[CQ!3m73!yE&!v3~!v3O!yE&sQH}!s/$qQHr!#Ia~!#IaP!#=DA!#I6$=EQ=F!#yLK<G!$D2-!#yB/:!s20!$EEK<v!s`2!#[y,SJ6!4@>'=5f:Q=6!#xt~!#xtKRO7SJ!#J[^VO7SJ!8XP[!#w^D!3nH,!#LTE<!#\p~!#\pBIO!#K?^IPQ<`!#I;^!4?/0g!#I9~!#I94!#I3NSJ9!#HgZFQ1Ef9!#r[1J:!#r[%Isf<O2SJ;!s3&>O2SJ!&JY%f;f4O2f@O2QIX!sF$X!$;F'X!$;F%!#q:%!sj$=fG!s:%J=fI!#q:-!sD$>fKO2QIs!#Hs~!#HsH!#HmNSJ?!#H[/bQI!$:Q$!#p,'!#pU+!#^NT!#H^A!t3+!#^E1N!#^E5!#H\-!--9-!$6p~!$6p~!$6pg!#;MKOQ=P!#;MN7!#;MT!#:l-6f:!#oj'!#:l~!#:l&!#:MD!#:-[<X!$M{A!3pY$T!$2i4!#ln-!#6b~!#6bJ!s+$!$&W&!#Xf%@!yvc!#6g$J;QJ<!3pb$2~f4f9!#W{'XfBO2SJA!s3&!#X\$fF!$Jx,31f<!3q11J=!4K|&J=!#Xc&J>fN!$$u$;Q!4L#e!#6e~!#6e5!s+$!#XT1B!#XT=!%cf'!$$9/!#7%8!#X`^!#7$?!#X^=P!z}$!$J'~!$J'@EQH|Q!3qi'!$J'~!$J'A!3qi0C!$J'~!$J'~!$J'q!#3;A!#:3%QQ=R!#:3N:!#:3;=G!4fz,<u!$m1-!#:@2=5!#:3~!#:3r!4d'D!4cdu!$+9IOO!3r+e!3qy$!3c{+<]!#pCb!#MH^P!4eQ^IQ!$fH0!52S6!#>H~!#>HRSJC!#>6jQIs!4c5&Is!4c5-!$@6%6f;O!3rU2;!3qz$!$@:0;O2SJD!#M~'D!#M~0;O2fK!#>C$:!52u`!#>=~!#>=;SJEf!3r|6!$,@8!$`w_!#:2%!#=l1!$`l=!#Mi~!#Mi?!#bC%vQH{!s/$tQHup+01V!$>p~!$>p~!$+O$C!$=N~!$=N~!$=N8IK!$zd:!$qQ~!$:BjFQ!$7M1!$ke,!$7M9e!}=h{!#H+8bp!<I&&!$k6~!$k6`Hz!2Od%HxQH!%9s~!%9sB!wa$fM!#yA~!#yA~!#yA_I:!ur~!urG!3z/OQ!3z&'4!%a3k5O!%a3?!sE-m!s62q!s62u!s61!%Wk+!%a3=!sE,Hw!%a3TJG!3z:$J!4Ij$QJH!3u/9JG!3z:$JI!sO&I!sO>eO2SJJ!sO&J!sO>fO2SJ!#Ae$QJKQ!3z:8JG!3z:$J!4~T$QJL!3vR9JG!3z:$JM!sO&M!tI>iO2SJ!#ZM$QJN!sx>jO2SJ!$~T$QJO!sO>kO2SJP!sO&PQ!3z:8JG!3z:$J!7f{%JQ!3z:9JG!3z:$JR!sO&R!tI>nO2SJ!$^a$QJS!ul>oO2SJT!sO&T!sx>pO2SJU!sO&U!uC'!3z5AJVeQJVeQ=gQJGQ!2&D$!23x~!23x;!2'a+pQ;:O4SJW!2'dASJXO2SJYeQJYQ=zQ!3w3'!7Dz~!7Dz~!7Dz6!tz&5p+043!&NpX!3wM$JZeQJZQ9{!3r-+5!vN&!7%,~!7%,~!7%,6!vN/4!&R@YJ[Q>2O4SJ\Q!3uU-5QJ[Q!3uU'Gg!3wG$J]O4SJ^!sP>>:!sP&_O4SJ`!sP5>7O4SJa!t;A5IO4SJbO4SJc!si6;O4SJd!%i5$JeO2SJfO2SJgO2SJ!,;I%>EQ!3vB1!1#P$Ji!&c#2!;ef$!&c#4!0}~%!#RN-SJj!&c#5<!&``5Jk!&E;/!6nu/!sF$l!#A=G!&GB-!22^$JmQ5rQ!&J_$1MQG}!tp3n!&G&5!3D+6Jo!tp1]!tp3p!#BWS!%k_$!%k9%J!2qt$M!s9$!%k_4H!sL&!#W$1SJs!'QS9!6RW~!6RWBSJtQJiQJjQJkQ!x%JJmQJnQJoQ!vgVJqQJsQ>UQ!3qV9HO4SJu!tj$!#FO~!#FO=!#<|&!&=|$J[!&WQ$Jv!%<7$JwO2SJ!x_%~QJv!3qV/Q>\!sW$!3qQ+Q>^!2XZ+!~@%!3p~%!s1%!2XL3J\eQ9{QJ^QJhQ!3p~'H6O2SJyQ2~QH7!yu&z!w~~!w~:!#X6%!1=?U!3p~XH1O3SJ!#VS&SJ|!1=PHSJ}!tx&!3p~06SO2SJ~O2SK!#`t4PSK1f!%id3!58_~!58_ASK2!xP~!xP=!xS\!6\I,!#[}H!&RK&!3B1+K3!1BzN!t{,<!&dP&!&Mr$!|0%K4!xS5!#ek$f!%l?6GO4SK!t:%!#4$~!#4$O|O2SK6!zw%K7!&K%'K6!u],O2SK8!#4$&GgO!3px4J]!2eg-!#43$`!sB-SK9!#4A'K9!#4A5^!#4A$`QJgQ9{Q>bQ?[!#9'~!#9':!'_87!&$a~!&$aBSK:!}Y~!}Yv!1MG,?b!1LuOK;!tF,;}Q?e!|j;SK<f!%|?6FO4SK=!t-$!|m~!|mQxO2SK>!/Gu$K?!|m,>!36S-SK@!|m'>:!|m7_O3SKA!|p<!sE$B!|p,B!|p6`!|p%aQJf!|p$tQ!3Wl75Q!3z?/KCO!#8q~!#8q9Q>{Q!3vT6!5SD~!5SDB!3vT$KCQ>~!317+5!3u7%!#F`~!#F`;?2Q?3Q!#FH~!#FH@Q!3o~$!3oN$Kf1Q!3kX$!3/v~!3/v3=p+04I!#<{%D!#MJ+I!#MJ4K!sL&E!#MJ1KF!#vZ/!#5H3!$2#-!$Xq2!s6&3!sL1~!$1u-!$2%0!$2'$!s6'SKG!#6MB?!$TgC!%w;]5!4M^$2SKH!%v'2KI!$,[Y!#HKEKH!#Bk'J!%Ir:5O6O7SK!$XI+?P!#x1WP!xK0?SQ1O!$Sk+KL!#7Y'f4O2f5O2SKM!s:'dQ1df3!7>V,KNf!'PS$f4Q1~QKNQ!3is3!$'cBP!$nA$KE!zK&OQKEQ!3j:/fLfRO!~+%!~2~!~2;!s+$!3'z>!#QN-!3j1C5Q1cQJwO1Q!3it:!#:g$!3it,!3if-!sC$!3iX&!s1%!#:v4!,e#$JcQJ!s/$1]QJyQJz!$1+'!'CS$2SKP!tl8H6O1SKQ!#;9-RO2!#RV~!#RVq!83l,!}H:J|QK3!3HZQ!83T$K0QK4!&wP5PQ!832~!832@Q9{QKPQKRQ!-DxC!#48>H1Q5BQH!91s+!v99QKP!3HE45QH6Q4YQ!#SD~!#SD~!#SDHJ{!/hy$KSQ!1o@[KT!#SG4QJ~!44EEKUQ!#S0~!#S0@Q!41h-H6!3D'1H6!41^$KVO2!3D'$J!3D'-H6!3D'$KW!sY$=QKVO2SKX!#4@$!s<+!so%!41L'KYQ9?QKWQKX!sJ3?AO2SKZ!3D'$KW!3D'KKVQKZ!3D'bH6QH6!+M<%H6!40X7QKY!#C{~!#C{3KDQ!#C:A!#B5D!#@KVJ{Q!3D1RKS!$_<4!t`:!#BOD!#AC,!u5:!3dNH9!$`y+!#B1e!#Ac%~f0!#\2%[f!#rp$!3Ey$K[!#RZ%!/f>$KLQ!#B?$6q!#A~&f3Q3@!#A}U!#Ar'!#_H&!#Ar~!#ArdK8!s+$!#?l8K7!3FS+P!''r$1!#Ag=Gg!3FS5Jb!#_j=bO3SK]!#Ux+]!#B$5c!#B$$d!$;}%!4+6$!3fj45Q!4'{/K^!#Ux~!#Ux;?cQ!4$36F!#Ux~!#UxD?]QK^Q!3~p-5!3~p%!#`U~!#`U:!0&t%!#^Q~!#^Q@!3Y;%!3y@$If1Q!3u\$!#8{~!#8{v!3tG-!#7ce?z!#R$f}!#6J:H!#6J^!|Z'!#6J~!#6Je@!#4I:1cQK?O1Q@!#6=>!3s}-!3so-!sC$!3sa&!s1%!#5|4d!3UQ0O4Q!3UN'!sf$!3Tw%!3UC&J]!s/'_Q!3UL1Jb!s8';Q!3UD-O3SK_O4SK`eQK`Q!3UA-5\FSKaQ7WQ!3UA$>!1@+$!3UA$KbQ!3TE$JXQK_p+047Q!$6fd!5AB~!5ABH!$6f-5!$6fKSKc!3T_56Q2NQ!3TZ2!8Cg-!:]1-4Q6!>ax$!s$6SKdO1SK!3PU'!3TiA!3Ta'!3TY'!3TQ'!3TI'!3TAO!3T9+KQ7PO1SKf!s@'!3T4&!3T+'!3S|'!3StF!3SlO:\Q!3R`[KgQ!3R:4:SO4!s=-|Q6S!9>j0!wo2!s%'6`!wk9hO!3Rt9!85j%!3Ro,KiQ!3Rg~!3RgDJWQ!3IWPGgQ!3IN26!sA7!3I`/Kj!ss,!3IW1Gg!vJ&!s=1>:O4Q@s!s[$KjQ@xO9SKkQH;Q5GQ!3G83!s@$O4SKlO!3G8%Q!3G3$!#4f%IQ!#4V$!3G-'JXQ!3G%$KcO2QK_!3G%/Kl!3G%%!3Fn<!3,F+!5@h~!5@h~!5@h6!#5K-6!$E3YKmQA5QKkO1SKn!39I,!#;|$A8f0QA9QA<QKnO2!3FW&KoQ!'4#$!39f':!2zaA7QKmQKk!2mk6!=0J%47!,@%0!39f&KmQAB!to&pO2!2e}$K!$H~$QAE!s@&qO!39v0pB!3F/>!5CJ~!5CJ~!5CJ6!xs/7!xs[rQ!xk0!xN5;!xNB8QKr!xN:9!xN&8!xN:rQ!xF-r!ss&!x>9!+H[GAI!+HD5?p+04>p+04!=,h$4;!+H75?!+H7->!+H7-=!w4%!2y=L!z/2!3Sg~!3Sg~!3Sg6!z//9!z/[s!z/4!3Rh3!ys,:QKs!ys/!3RI5Ks!y\/s!s\&!y\3!wZ0!3Ql~!3Ql~!3Ql6!wZ/:!wZ[tQKn!3F-,!~c,MQ!3QzAKt!we0!3Q`+!3Eq&Kt!we/t!s\&!we1!+SpR!=0t%4!=0t$SKu!~U6Cp+!3Q]&!~U%?!~U6C!~U/B!~U/!y>$>!~UN!3QN~!3QN~!3QN?!ys/<!ysYQKn!3F/,!yp,PQ!3LcA!vl%!3PO~!3PO~!3PO6!vl/=!}a[v!|~0!3Oq+!3Eu&Kv!|~/v!vj%!|~3!wS3!3El&B!#>&A?!w\&@!w\lA!w\AA!w\2A!w\2A!w\2A!w\2A!w\AA!w\2>!w\[w!w\/Ku!w\+!3F-&Kw!w\/w!vj%!w\0!#5ZR!=89%4!=89$SKx!#5Z5Gp+!3TR&!#5Z$C!#5Z5G!#5Z-F!#5Z-Ep+04B!#5ZN!yj/VQ!3Q3?!3LO~!3LO~!3LO>!s6%G~!yWVy!~50!3L_+!3Ei&Ky!yW/y!v`%!yW1!v|/C!v|&D!v|lE!v|AE!v|2E!v|2E!v|2E!v|2E!v|A!sE,!}_%B!}_[z!}_0x!w-+!3F'&Kz!w-/z!vj%!w--!}]S!=<m%4!-+t$SK{!}]6Kp!3Pj'!}]%G!}]6K!}]/J!}]/Ip!$l4$O!3F#S!3P+~!3P+~!3P+>!y</D!#@AZk!3L>6!3F#0!3OS~!3OS~!3OS6!vR/E!|h[|!|G/|p!ym$!|G0!}%%{!vn+=Q1cQ!#jF$}!3:;/GQ>wQ!3F7$I9O2O3QKQ!s6&KhO2SK~!3FG-1xO2SL0!t7+SL1!3F41!tB3!x2+H!x2lI!x2AI!x22I!x22I!x22I!x22I!x2A!sE,I9!x$UL2QKe!x$'L2!wH%Ki!x$3!#5',I!#5'%!-9U1>Q!x72H!x7,!ys%G!$IF%!xA%!x6'!x'-!#>m$!3FS$L1!,~z4Kd!,~z$L3QK!,_T$EQKdO!,~z0L3!,~z'K}O!,~z/L4!#@,%!su-!,~z%Kd!,~z$K}O3SL!:W^$@QK}Q!,|B'!3Ll,!3CB2J!u`3!$V3$O2SL6!uc>0!3CT$L3!,|@,!3Ry,?QL3!t50I!t5,Jr!ve>Q6eQ9aQL6Q9a!s}'!3K1+A!s}3KQ>wf0!st<i4j1!+:3$jf0!tM%!z4%2SL7g05]b!zC&!u:,!vH-!t;3!vI$L7!u2=!#:t$!yw$JO2Q1!#;;&O!#;;%1!#;X%QQ4dO2SL8Q10!t&&N!v>+!si$!v@$!3F5&!t<'!3FU,!tD$1DfXQ!$e1'2jf!+Q<$!3Eb$5O!+MJ1!3E]0!tV$!232%RQ3h!tJ,QO2SL9Q!3Ee+!sQ%p!,:k&!s['p!wE$!-$Y&!sE$!tM$!/v5%Z!s80!3E`'U!s8/Q!s801EQ!3E[$!s80t!s84u!s84v!s84w!s84x!s83!+V;$!sJ0y!s84z!s8+!3E8&!3Di1L9O2Q4YO3QB1Q!3D@6!w/'O3f3O3g05_5!wN/!3I]$f7f4Q6|f0f1O9!sf1Wf6f7!sc%Q!3Dx0Xf7f8f6f4Q1iQL0f0QB4Q!3?g:L0O2O1SL:O2SL;!3?g1L;!2=u,2QB=f4!#9A+!3?b$X!2=v+4d!3?b0!tV$O3f4!3?_PU!$:0/!2=shW!,ZtI!3<n4X!zV/B!s84H!s84K!s8+!3<n/6!v'&3O3Q!1?[07f8f9O3SL<QA]f6!~4+8vQL0!sR/L<f6QH6QK~Q!1?S0!}U$Xf9!zR%6!$8k0!$;`$}Q!%&$6W!w1?!sk4!w1/KTQKU!$}I7Y!,_#OH6!zI,K~O2O1O2SL!#\9$SL>e!tU61!$:37!+VrD!+UvbzQ5BQ!+U]OH2Q5!5t&%!+URZ!+U8+|Q!+U-+QH5!$Uh$!+U/Np!8|U3!18B9!+R<&L=!1>R?!1F?$!3JAZ!$BI%!3GcBpB!1F?0!#4V$?!y6&@!1>R6DEQ!1AQ<H!uwA!1AC$L?!1;34L<f4O3g05`M!}%$!#=P%!+3{$EQAs!#=i%!s?%SLAO1!#:T%YO!+4M,EQAtQ!sC%t!sC7u!sC&u!sC7v!sC&v!sC3ArQ4M!sC%!#<<$!sC3Q!sC&Q!s}7w!s}&w!sC7x!sC&x!sC7y!sC&y!sC7z!sC&z!sC-!s@$4k!s@%6|O!/@_,!s$,!vt6Z!vt&B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt5B!vt+Z!vt2B!vt<!#['R!<`G%4!<`G:!%Ji$^p!1BQ,!#[$-f=f>f?O!$#GK!x\1\!x\$!xY+\!xY4!sM%]!y'&C!xf+]!xf5C!xf+]!xf5C!xf+]!xf5C!xf+]!xf5C!xf+]!xf5C!xf+]!xf5C!xf+]!xf5C!xf+]!xf5C!xf+]!xf2C!xf=!vU5^!vU&D!vU+^!vU5D!vU+^!vU5D!vU+^!vU5D!vU+^!vU5D!vU+^!vU5D!vU+^!vU5D!vU+^!vU5D!vU+^!vU5D!vU+^!vU2D!vU:!|;S!<`S%4!<`S:4cp+04bp+04!<`S$4_!|;0AfBfC!|;S!x='`!|;+!x:$`!x:4!sM%a!xd&E!xG+a!xG5E!xG+a!xG5E!xG+a!xG5E!xG+a!xG5E!xG+a!xG5E!xG+a!xG5E!xG+a!xG5E!xG+a!xG2E!xG;!v65b!v6&F!v6+b!v65F!v6+b!v65F!v6+b!v65F!v6+b!v65F!v6+b!v65F!v6+b!v65F!v6+b!v65F!v6+b!v62F!v68!{US!<`O%4!<`O:!/:8%p!/Uw,!{U0EfFfG!{US!wv'd!{U+!ws$d!ws4!sM%e!xE&G!x$+e!x$5G!x$+e!x$5G!x$+e!x$5G!x$+e!x$5G!x$+e!x$5G!x$+e!x$5G!x$+e!x$2G!x$9!uo5f!uo&H!uo+f!uo5H!uo+f!uo5H!uo+f!uo5H!uo+f!uo5H!uo+f!uo5H!uo+f!uo5H!uo+f!uo2H!uo6!zoS!<`S%4!<`S:!->U-!zo%g!zo0IfJfK!zoS!wW'h!zo+!wT$h!wT4!sM%i!w~&I!wa+i!wa5I!wa+i!wa5I!wa+i!wa5I!wa+i!wa5I!wa+i!wa5I!wa+i!wa2I!wa7!uP5j!uP&J!uP+j!uP5J!uP+j!uP5J!uP+j!uP5J!uP+j!uP5J!uP+j!uP5J!uP+j!uP2J!uP4!z1S!<`h%4!<`h:4op!-~X'!z1%k!z10MfNfO!z1O!w8/l!z1'!w5%l!w54!sM%m!w_&K!wB+m!wB5K!wB+m!wB5K!wB+m!wB5K!wB+m!wB5K!wB+m!wB2K!wB5!u15n!u1&L!u1+n!u15L!u1+n!u15L!u1+n!u15L!u1+n!u15L!u1+n!u12L!u12!yKR5!<aB%4!<aB:53p!/$W'!yK%o!yK0QfR!-v~%!yKN!vq&50!yK+Qp!0Q7%!vn1!sM%1!w@&M!v{'!/i6$!v{1M!v{'!sC4y!sC&y!sC7z!sC&z!sC-!v{+M!v{3!tj52!tj&N!tj+2!tj5N!tj+2!tj5N!tj+2!tj5N!tj+2!tj2N!tj0!xeHFe!xN0!-zU'!x=-UfVfW!#9mR!v&'4!#9m'!v#$4!v#4!sM%5!vQ&O!v4+5!v45O!v4+5!v45O!v4+5!v42O!v41!tK5!,we$SLP!tK+6!tK5P!tK+6!tK5P!tK+6!tK2P!tK-!}>S!$_k%5!>i7:!-t-%p!-t+$!sP%!x#/YfZf[!x#S!v3'8!x#+!tZ%!v04!sM%!;;g$SLQ!v=+9!v=5Q!v=+9!v=2Q!v=/!t+5:!t+&R!t++:!t+5R!t++:!t+2R!t++!wAS!4}~%5!>d<:5?p+05>p+05!$]R$5!$]R/f]f^f_!wAS!ul'<!wA+!ui$<!ui4!sM%=!v;&S!uv+=!uv2S!uv,!se5!$_2$SLT!se+>!se2T!se&!v[S!$U[%5!>_Q:5Cp+05Bp+05!$UX$5!$UX/fafbfcO3SLU!v^Q!uP'@!v^+!uM$@!uM1!sJ%A!sJ'!uW$!1~u'!ti/!tV%p!/$<%!7Bh$H!#}3&\p!-{T%!#}E'_!s84g!s8-!%KyA!1F\\!$6c$VQ5dQ!1F?L1x!1F?B4dQ!1F:,4d!1F:-!uM$!$+Q%WO1SLXO1e!uk&E1QLXQLX!~/$!u~&j!xX%1O2!%1^/1!&jm&5]!s/-^O3!&jx-!%LJC!#vB:e!#v\W5!:q$$!>HkIc!0l?,!={P&SLY!#va+7!%C?B!t-@!1+`%c!t[L!+O50!#x-AQ1EQ73!}w$~Q4i!%CC+!&zp$!#ws-!/3m$Ap+05=O2!#tg4!sk+!1,4'!sS%>!$'Z$!7D}%LZ!1,6&!,D^%6|Q1!%Dv'!v^%f!=u[+xO!$my&!>9mxLYQ!4I5+cO2SL[!w/HL[!s^-x!8>^+!10qB!,`r&2c!$4r%c!uZ&!3F6+!sN06|!sN%6|!sN&e!#4l+!$d?$!>7~$!|t'l!#3t,!-j:,!s8&!-j:0!34E$!-j:4EO!,Zz@!sL%F!-j:MFO!,Zz5!%>9E!-j:-I!u91!s;%J!u94!s>%KO!,]5E5L!-j:MLO!,]5F!%nnE5P!$I8$2!%nk%5PO!%nk25R!$@+%!u6/!%YA%!{k[a!|&VVQ5dQ!0{]4!0{B[!sw&!0z}m1x!0z}61x!0z}OW!#7X$\Q!0z['W!0wt'Q1]Q!s@3!0zu~!0zuP4dQ!0zp5!~7%SL]!u,,DO!0zp74dQ!0zk&!sT3!0zk54d!sF&CO!0zk&LXQ4nQL!v`$!0zk,LUO2g05aff!3NG1~Q1UfbfcfdO3SL^O1SL_!$<b+!$<_%L^f_f[O4!;zQ&f_!%M\%1GQL_!<W3$!/C_$F!-8|$5!@_:$!4OVS!2=]$!/<T'G!#:T%F!->:3!/D70G!sK$!#F2$DO!/D73H!sJ$!sE%EO!/D73I!sJ$O!/D75J!sE$!s_%H!/D7'H!v`0!/D70I!/D7=J!/D7=K!/D7@M!/D7~05R!'G^&5RO1!#O\%!/D7@!wG,!tn$[f|O3fyO!/8;-Gf|f}!s<3!4D3$4dO2f}f~!sD'!26:,fI!sD%~p+01@O3fz!ww/Q1VfJ!sG$!sE$p+01A!x#$!zU%|!zU,1Vf!$a7$!z\%!|k'!s@%L!s@'3i4k3C8'pB114!4Bu$!/C==!/C7~!/C7L!#OF$!s%F!/C7v!~>&6M!~>XQB`!~?06R!2:`%Q!~?<!/Ce%R!sL$!}@$6OO!/Ce4S!sK$!sF%PO!/Ce4T!sK$O!/Ce6U!sF$!sa%S!/Ce'S!~C1!/Ce/T!/Ce=U!/Ce=V!/Ce@X!/Ce~06!=i;'6]!~C+!/Ce@!/C_,Cp+06fp+02!5<w$2E!~40CD!sA$p!?%J+!sF1!3=f$!}n&!0;E$J!sN-!~^-QD;!sN+Jp!>?s+F!~e2QDu!sN+Kp!>?z$!~f'!tZ$!~i/QDx!~j,!#Hf$!s>%FO!s>'2pB0!~a$!/>c@!/>]~!/>]~!/>]~!/>]~!/>]~!/>]~!/>]0?p!#g<0p!/]S%4Xp!<FN&^p!<K54Lp!7y=&Dp!<|C&0p!,so/jp!,tN%1Kp+01J!/I`'1f0OL!#;>-fcO1O!-Ti'Gfd!#8e$!#<#$b!|<%f0!<?R'1Q4df0!#Cw'a!|]&4dO5Q!@cM'fefffgO3fbf^O4Q3xfbO1!1&E+zQECO2SL`!$mZ-5E!$mZj5FO!$mZ>!sE/m!s62q!s62u!s61!#AL$!sF-!$mZ5!sE-!#P1$C!$v:YEEQKg!1@i+EFfv!1@a$!1@V,L`!1@V-!1@F1|Q!1@83EJQ!1?~0{!1?~6|QELO2SLa!wf0!$wNk5!$wN@5!$wN15!$wN15!$wN15!$wN15!$wN@5!$wN15E!wfa!1@92!/?o$SLbfx!1@9-Lb!1-~,LaQLb!w8/}QEOO2SLc!w80!$vTk5!$vT@5!$vT15!$vT15!$vT15!$vT15!$vT@!sE-!w8%F!w8a!1@5&EQfy!1@#$!1?t,Lc!1?t1~QETO2SLd!vy0!5J0k5!5J0@5!5J015!5J015!5J015!5J015!5J0@!sE-!vy%G!vya!1?h&EVfz!1?Z$!1?O,Ld!1?O0p+01@QEYO2SLe!v|0!5JZk5K!v|AK!v|2K!v|2K!v|2K!v|2K!v|AK!v|2H!v|a!1?F&E[f{!1?>$!1?3,Le!1?30p+01A!14k+6CO1SLf!1?6+Lf!1?6+LgO2SLh!wJ0!5J#k5!5J#@5!5J#15!5J#15!5J#15!5J#15!5J#@!sE-!wJ%I!wJ`Lg!#7U+!,|?3!#ga%1SLif|QLgO!#7c'i!#7c-hQLiO3!-k{-fj!w;%1!5l/k5M!w;AM!w;2M!w;2M!w;2M!w;2M!w;A!sE$!w$C!%-{1jO3SLkQ7{!%s+0SLlQ!--,%!<8T$5c4Q@gQ7rQEXO1SLmO4SLn!sJ'{!6K:'!%xF/!%xC0!;<{+SL!:~r,SLpQ!6G^/!:nx3!s/&4Q!=P`%!s$4SLqO1SLrO4SL!;A5,SLtO3SLu!-3C$fj!#Ft'Q1xf8!#PI%35Q4!;e4$!;h6&?!3q/%O2!-3`<fkQ!-aT01!%HWk5N!y[AN!y[2N!y[2N!y[2N!y[2N!y[AN!y[VvQ7xO!33\$O1!&9t$!-6^7Lv!-#Y$!-6^4fjQLjQLl!-8M+LkQLnQLtQ!&PW_!#y8$EXO2SLw!#yI+@f!#yI'!#yG;2~QEX!sP$!#y2'2!x^$LjQLm!-sW$LjQ@gO2!u=3n!u=1!zQ+g05cffjQ1~Q1MQLpO2SLxQEXQLqf7!#|nw!&`a$Lw!#|cHwQ!9<C'3Q!#|cMM!w$$Q31QEX!s`%!4GN,!#Z?$~Q29Q91Q2>!sR$O!$-8+L!4kB+Lqg05e=QEXO1O3d!}5CLx!z+=Lq!y|1!}~FLv!-xl+!wc$!{2CLr!{2?s!->g+Lk!->g&!-=,$!sH%!#6:$LlQLuO3O4SLyeQLy!->^-fkQL!->[+L!<Di%Q!#6v'LlQ!->@/SLz!->:+!sc$QLzO4SL{eQL{Q!->701D!->7$L|Q9}O3SL}!#uO&!sG-jO2SL!;OA%M0!sG52CO2SM1!1Rr$M2!sG5EmO2SM3!1Rj$M4!t16}O2SM5!->[$M6!sh6IO2SM7!1Rs$M8!sG6rO2SM9!1Rk$M:!ts68O2SM;!-?E$M<!tR6pO2SM=!-@P$M>!sh6dO2SM?Q!-?f&5!A0u$3SM@!sS6hO2SMAQ!-?f6!s_$2!sa%B!sa5F4O2SMC!#QM+!t6+D!t66!u+$!1=r$q!sS0F!sS6tO2SMGQ!-?f&!sS,H!sS6yO2SMI!#BM8!u8&SM!wV$K!vl6_!#Fh$!%EA$MLO2SMMQ!sU%N!'Eo$MOO2SMPO2SMQO2SMRO2SMSO2SMTO2SMUO2SMVO2SMWO2SMXO2SMYO2SMZO2SM[O2SM\O!1J]/5N!1Vm$F3p+05@QL|f{!1VW8!1VD=MLQ!1U{,M]O2O2SM^O2O6QL}eQ9{QM0QM\!tG3jO2QF8p+05<QL~f{!1Ul2!sp'_!sp$M0!sp%2QM[!0J%$M4QMZ!1JY$M6QMY!t-3}O2QF9p+054QM5f{!1U]2!t-'`!t-%6!t-%8QMXf7!s1$:QMW!1W-$M<QMV!t-228O2QF:p+050QM;f{!1UN2!t-'a!t-%!76}$M>QMU!tx3pO2QF;p+058QM=f{!1U?2!sp'!#YM$M>!sp%@QMT!tb3!1Or95!12E$!#^Z%p+04_QM?f{!1Or2!t7'c!t7%@!t7%BQMS!t73!1OyE!tC$2!tE1[QMAf{!1Oy2!tE'd!tE%B!tE%DQMRf6!s1$FQMQ!tP3!1P$9!ua5SQMEf{!1P$2!tB'e!tB%F!tB%HQMP!t73!1P/9!t75OQMGf{!1P/2!t7'f!t7%H!t7%KQMO!t73!1P?E!vr7NQMIf{!1P?2!tE'g!tE%K!tE%NQ3nf2!'gdAO!-Ix/L!;ZB/1!%fZk5OO!#I#?!sE-m!s62q!s62u!s61!#I#$!sF-!#I#6!sE$!#I#PMh!-Im5L!;ZG&Mh!-Im5M1!sD-|!sD43!sD-~!sD45!sD,!-J34M7!sb-r!2&e$Mi!sL49!sL,@g!sD4;!t0-!-Jw3M=!sD-!-Ky3!#=m$!sD&!-K=3!#=^$!sD&!-K=3!#=A$!sD&!-K=3!#=2$!sD&!-K=3!#<{$!sD&!-K=3!#<l$!sD&\O2O1SMj!sG0MQ!s7$!'fU@!|I%keQMkeQ:^QMh!{a%5WQ:`Q!;Z0'!;Yw42B!6e^%!s=1ES!6fP':`Q!;Yz43QQMi!s]6XQ@g!s],!;Z?&!;Z|'!;Z7'!;Y~4!$%s&!;Z',!;Yr'!;Ya'!;YP4LfQ:\O4Q!;YH<!s$'SMlO3SMmeQMmQ!-N?K!#4n$SM!-Km$!s8'!,mO$MoO2SMpQ!-N?9!sa'!:V]$j!sa1rO2SMs!s[1m!s[-!-Km$m!s[1uO2SM!-Km0!#99+2SMwQ!+uo&!s[$;:O2SMxO2SMy!s[1u!s[-zQ!,lt&5!?97&SM{O2SM|!s[0!#4S$!s[&}Q!-N?&!tm-~O2SN0Q!-N?9!sa&N1Q3!#8j,!sa%N2O2SN!{K%SN4O2SN5O2SN6O2SN7O2SN8O2SN9O2SN:O2SN;O2SN<O2SN=O2SN>!;S$95R!tB%?!$N22!?4@$!$N24!?0R%!$Ig-SN@!$N55U!'b,5NA!$N8;UO!$K}3SNB!$N;SX!uE%C!$N>2YO!$N>8Z!uE7D!$NA5[!uE7E!$ND;[!uE7F!$NGY_!%N7$NGQ!$NJ'_!$NJ4!/Uo$SNH!uE3I!-Q994aO!&nD~!&nD@N?QN@QNAQ!xSJNCQNDQNEQ!vdVNGQNI!-Q9<4a!-Q9~!-Q9IN>Q!-Q9'!v:~!v:;!%aK74_!y7~!y7~!y7[!-Q9:4_!-Q9~!-Q9IN=Q!-Q9'!y7~!y7C!%cQ/4`!y7~!y7~!y7Z!-Q9;4`!-Q9~!-Q9IN<Q!-Q9'!v:~!v:;!-Q974[!y7~!y7~!y7[!-Q97!u{~!u{D!y4%MpQN;!s/$nQMop+02m!v<~!v<;IUQ!-6<D5f!-6<&NJ!#HF+!?&U&SNKQ31QN!'~W%NLQNH!sI-!#G[$!3\P$!sr'!+J+Q5a!#L3%d!s5$!0hD$ep!1P3&ap!0]9&Ep+03Jp!3|j&^p!%`,&`!#?9$!xU%!xa~!xaA;2QN:Q!-6E'!#9$~!#9$A!-6E/4]!~o~!~o~!~oY!+WL=!'?C0!s%@!:TO8RO2!s71QO2Q<;O3!,]r&NM!s`&NM!#|@&O3!+l5KI@!-5m/!-6,G!s`&g!:T+%O!,plEf!-5v><A!#c@%!'FdXKJ!#}|@KHQ!-2;P!+[Qg!-6UC!-66D!-5oD!-3Uf!-36D!-2ouIn!-1u%!t$+!-/,~!-/,8!s+$!/LB$!--s~!--sJ]QIXQ2~f<!9u<%IqQ!'fO$Irf@O2Q!,':%tfDO2QIuQIvQIwQ!-,Y,Iy!-,B$Q!-+M~!-+M~!-+ME!:wo&NJQNKQ!-+M&5!?CR0SNNQNL!sA%1GO1!#>{1m!s0+j!#?,>K!#?,J!#;<+1A!#?141j!#?6'1p!0uD&!#?6+]!#?62!#;Y$!#Dq~!#Dq@sQN9!s/$qQMrp+02e!#?;~!#?;9J1Q!,wo<!xj%!#DB3m!x;hj!#DBA!x2H!#DB~!#DBEMvQN8!s/$tQMu!u1$!x2~!x2<4Q!,g?<!x2&N!x55!}Jim!x5<!}F3!x5>!w{%!x5~!x5ByQN!$-M$wQMx!#UB~!#UBB!#pZ&dO!,gK/5!36]%!sD,p+02!#[r~!#[r~!#[rX!,gK5!v5%!v31_!#Uq~!#UqG|QN!$0`$zQM{!yc~!ycCNK!yS,!}@$!yE~!yE~!yE[!,gK4!yE'!v3~!v3O!yE%N0QN!$<Y$}QM~!#94~!#94:9Q!,Wp3NJQ!,Wp&5!#Cx0!#>OT!#97A!t3+!#>F92i!#>F5!#92-!,Wy~!,Wy@!wr~!wr;@Q!,Lk<!w{%!wS-Z!{Z,!w|6!#>4^!w{I!#>/=!,Lt~!,LtHN!s/%CQ;D!#`Z~!#`ZB!,Lt/4^!#7I~!#7I~!#7IWJCQ!,=n9!#K?8!#hQ_!w+,!#K47!#hF=!,=w~!,=wEN3!'vV%N1QN2p+03!#hK~!#hK:!,8X?!#P69e!x#h{!#3q@!#mR$A!#mR~!#mRa!$J#>!$9j/!,2c&1!%4$lPO!$Iv?!sE-m!s62q!s62u!s61!$<7+!$Iv=!sE$!$IvPNO!,2X$N!,-p%NP!,,M9NO!,2X$N!,-p%NQ!sO>eO2SN!,-p%NR!sO>fO2SN!,-p%NS!,2X9NO!,2X$N!,-p%N!,-p:NO!,2X$N!,-p%NU!tI>iO2SNV!sO&V!sx>jO2SNW!sO&W!sO>kO2SN!$it%NX!,2X9NO!,2X$N!:1T%NY!,2X9NO!,2X$N!%kU%NZ!tI>nO2SN!:1T%N[!ul>oO2SN!:1T%N!:1T'!$JX>SN]eQN]eQ=gQNOQ!'k>~!'k>;!,1k>SN^O2SN_eQN_!,1i-1!'6Jk5Q!~4AQ!~42Q!~42Q!~42Q!~42Q!~4AQ!~4T!,1T$N`eQN`Q!,1T&fo!v6&!%=^lR!v6AR!v62R!v62R!v62R!v62R!v6AR!v6TSNaQJ_O4SNbQ!,/U&foQNaQ!:#h/!%$N%Lp!%#m04Q!%$:/NcO3SNd!,1>$NeO4SNf!|W$Q!+o>'!$K,-T!#l-$g!$K,2U!$K,9V!$Hf6h!$K,5W!$Hf6i!$K,;W!$Hf6j!#@dG!$K,-Z!uE%k!$K,2[!$K,9\!uE7l!$K,5]!uE7m!$K,;]!uE7n!#BSS!$K,$!$J_&!9YN$M!s9$!$K,4c!%rQ5SNp!1Sl:!#[M~!#[MCgQNhQNiQ!xPJNkQNlQNmQ!vaVNoQNpQK;Q!+qk8!$K&~!$K&E!#;N'!$}w$Na!+qh$Nq!0`k0Nq!+qe-eQ>\QNa!+qb/!+qT&!#3>$!+qC&!s1%!+3K3NbeQ9{Q!~w$Q!,0P'L!tH$!|F%!s7$N!7B#'Ns!%-ca!,-s-A!%'G%LpO2O!+XOCNr!%'/+!xW-!t]`!tW2NcO2!,',1!t]=s!44F6!x89!%'1&SNt!uc%!x=+t!vz,!x=,Nd!+vy5Ne!+G|&!xH%!+Gy'NeO3SNu!xV+Nu!xV6f!+8{&!+8s$!si%!+8^1Ne!+8L%SNvO4SNweQNw!+8D,Q@QQ7OQ!8fG/Q@SQ:S!#;?%!8fB,rg05!%nl$1O1O1Q!8f-$SNxQMlQN^QNvp!&:\$!#=zcSO!#=z?!sE-m!s62q!s62u!s61!#=z$!sF-!#=z6!sE$!#=zBSNy!+8P'g05gXSNz!2`A%NzO2SN{fp!+8]6!+8W1!s+$4@O1!s$5SN|O1SN}Q5!+71&!+8Su7rQ1Q!tX$6!tB%~!t1+!+8e4!tZ+!+8]~!+8]>!s/2!8e>'!8e-'!8d~'MiQ!8d~3!s$YSO0Q!+7r%Q7!#Ja'!#KQ~!#KQ4!+7`>Q!+7L1NdQ!+7:,Q@s!s5'Q!8WmD!#E['O4!%91$LrO!8XMFxQ1i!sY':SO4Q!8XE%9SO1QLzQ!+7q6!s@$O4!0\$$!+7q-!#4@$!8W~$NxQ@~QNz!#3h%!+7q$NyO2QNv!+7q/O2!8Wt2NzO1O!+7~D1!%Z3lT!#4d@T!#4d1T!#4d1T!#4d1T!#4d1T!#4d@TO!#K`SO3QA5Q!~V$O4!+7i<:QMlQA;O2QO4!wt$>1O3S!&$W%!+2I+1K!'sE=fqQO3QO1!+2F51IQN{fq!'VK0!+'e&O3QAB!tq&6O2O1QADQO3fqQAE!s=&7O!+7hM1!%[llU!x]AU!x]2U!x]2U!x]2U!x]2U!x]AU!x]V8Q!xU0!x05L!x0?rQO8!x0:JQN{fr!x0:8Q!x$-8frQ!wx:!&UXRW!&UX%V!&UX:!ve$Yp+05!6|7$5V!&UX/xfyfzO!+7>X1L!y]lW!y]AW!y]2W!y]2W!y]2W!y]2W!y]AW!y]V9!y]CN!y]?tQO9!y]:LQN{ft!y]:9!y]/9ft!y]5!wg0M!wglX!wgAX!wg2X!wg2X!wg2X!wg2X!wgAX!wgV:QO4!+76,!wg,!8V5%1O!wg?uQO:!wg:MQN{fu!wg1!%6W&O:!wg/:fu!wg3!~>S[!~>&Z!~>;^p+05]p+05!7j'$5Z!~>0|!&='$!+7#Q1O!yOlZ!yOAZ!yO2Z!yO2Z!yO2Z!yO2Z!yOAZ!yOTQO4!+6j,!yL,!8Uj%1R!yL?x!v]&P!v]l!4C]@5!4C]15!4C]15!4C]15!4C]15!4C]@!sE%!}-R;!|E:PQN{fx!|E1!+6o&O;!|E/;fx!|E4!wU3!+6l%1S!wU?y!wU&Q!wUl\!wUA\!wU2\!wU2\!wU2\!wU2\!wUA\!wUV<!wU:QQN{fy!wU1!%Ci&O<!wU/<fy!wU1!#4rR_!#4r%^!#4r:bp+05ap+05!5jK$5^!#4r-p!$Wk&Bp!7_a%!+6HK!yF,!8UC%1U!yF?|!yF&T!yFl!4@Y@5!4@Y15!4@Y15!4@Y15!4@Y15!4@Y@!sE%!yFR=!yF:TQN{f|!yF1!+6W&O=!yF/=f|!yF2!w#+}!w#&U!w#l!4@:@5!4@:15!4@:15!4@:15!4@:15!4@:@!sE%!w#R>!w#:UQN{f}!w#1!%MF&O>!w#/>f}!w#/!}ESc!}E&b!}E;fp+05!$4A%!}E$b!}E3Ep!-E=&!'HeL!+60&1@!xs&W!xslb!xsAb!xs2b!xs2b!xs2b!xs2b!xsAb!xsT!xp:XQN{p+01!8jS1!+62/1X!vTlc!vTAc!vT2c!vT2c!vT2c!vT2c!vTAc!vTTSO?!{l/?!vI%!{o0!vp3Y!vp&!8v~%O@!vs+=Q1cQN|O1SOA!sH,O3SOB!+5P1!s[3!wP+Y!wPld!wPAd!wP2d!wP2d!wP2d!wP2d!wPAd!wPVCQN}!wP+C!v_%!+x:'!wU<Z!wU&C!{G1>Q!wJ%!s=%O!+4o/OB!+4o4N!E;A%ODQOA!%yw%N!9=t%1!+4o&OD!+4o'OAO!+4o/O!/1H$@!su/!+4o%N|!&7A$OAO3SOF!%dB%OAQ!32351\!uE&!3O/$SOG!uH+@f0!s?,O!+4S+OD!8Q%71[!sp&D!v71?QOD!s=,O3Q!3>RQi!#88%h!#88:!5z;$p!5z9$!sP%!#881Kp+0!CFY$MO!#88ESOHf@!3>UI!'Sk%5g!uk1B!3>U<!tx%p!5}$,!t}3J!u&,!t}$B!t}9!wc%!3>X?!3Rs%5f!tl1AQ2Op+01F!to8!tj%p!6#<,!to3I!tt,O3SOIO3f!{b$F!tu/g05hhSOJQ4dO1Q!3>f'!tl-!?op%5!?op$SOK!z9,!#v~%!sd&!&ju$!z`'L!u#3!tz%p!6$k%O!sz&!u&2H!u/,O3SONO3f@!s|%!t3'7SOOQ!3?k$OKQOGQOL!3;\%!3><?h!'-m$!xo1p+01^!+A<15g!+:3-5fO!+=M5SOP!|}0QL4QL5!tO&L3!tO8i!3>L%!|/%SOQ!tS/_!3>O1h!tR0g!tR9R!tR1!3>YEj!u{%i!u{4`!+>415i!tO0h!tO9S!tO0p+01N!3>l0!u[2QL3Q!u+&SOTO3!$+&$!3>j'K}!3>j9!v}F1^f0QO!3M=1BQOAQ!wq3OEQOF!sr&OD!sr,OT!s^+Cf0Q!v|3!tQ%!+E;4!vc/f0Q!v2&!sq+DQODQ!vG2f3!+Dp0!tH/!sU$!tI'f0i4l3Hm!2OH$l!v'&OA!v8-!vR/!4Hy$!#:7$!~/'OJQ1GQ3~QONO1SOU!#qx$VO3!4^9$j7!}W$ON!|t&O4SOWQ1]Q!3:1$OMO1QOUO2SOX!2Zd0OMO!2Zd+ONO!2Zd%e!sl%5SOYO2SOZ!&6s'O!>92%OWQOZ!tu$!&lL$ON!sX%!%ng$[!s:1SO!7G;$!&l#$ONO2SO\g05kCSO]!u/+O3SO^O2SO_!#4/$A!t6$[QO_p+01@!s4$\QO^fU!&UE+@!4rS&k!4rS,k!&MA+O`O2SO!&]p/1!4vik5g!#Bb@g!#Bb1g!#Bb1g!#Bb1g!#Bb1g!#Bb@g!#BbSQEEQO0QO`O2O!&M+%N~O1SObf<QO`O!&Lo&O!&]T-OaQObO!4\{$!4eJ$AO2SOcQ1]Q!4eE%OIfAO3SO!4e7$E!zh'I!yq$4dO3SOe!#Au&^fB!Dqp$Ob!#C<&SOf!4e91A!&9X$Og!1Pi'!EHY1A!&97$Oh!&97$Oi!sD2EmO2SOj!&94$Ok!sD21}O2SOl!&91$Om!sb3IO2SOn!&9-$Oo!sD3rO2SOp!&9'$Oq!td38O2SOr!&9$$Os!tF3pO2SOt!&8}$Ou!sb3;O2SOv!4dp$Ow!sA0?O2SOx!E6%$OyO2SOzO2SO{O2SO|O2SO!uH$~O2SP0O2SP1O2SP2!&5A01]!vt%P3QF3!&'@/g!&5Z-YQP3p!DJ9$bQ!&4s%Ogf9!&5l82lQ!4eN->9Q1aO3Q!4di%P4!#sg$!#5$$2WQP!t`4jO2SP5QF8!t`3!&5s+UQP5!t`&jQ!&5c%2Vf9!&6,2!t<1OiQP1!t<2!2Ov$!&,w+EQ!#7r'NQOhf9Q2C!&,Z,C!sy3kQP0!sy2Em!sy2V!sy+MQOjf9QEm!sy,Em!sy3mQO~!v23}O2SP6QF9!v23!&7w+MQP6!v2&}Q!&7g%Olf9!&812!t<2oQO}!u73I!u72J!u7+PQOnf9QEI!u7-I!sy3qQO|!sy3r!sy2[!sy+LQOpf9QEr!sy-r!sy3sQO{!x$38O2SP7QF:!v22!&9{,IQP7!v2%28Q!&9k%Orf9!&:52!t<2uQOz!wH3pO2SP8QF;!wH3!&:G+QQP8!wH&pQ!&:7%Otf9!&:Y2!t<2wQOy!uR3;O2SP9QF<!uR3;O2QF<p+05EQP9!uR&!4hx0!&5<$!tL%vf9!sE3!tL-!tC2?O2SP:QF=!tC3?O2QF=p+05AQP:!tC&!4iE0!tC/xf9!sE3!tC,!$k\7O!,ha$OdQOf!#8E12dO2SP;Q!&=M'!E'?6A!&GP$P!>pM85!E'#'SP=!s^2F4O2SP!>pJ+!t,'SP?!t03!xp$!>pG+!sP,A!sP3tO2SP!>pD+!sP,C!sM0yO2SP!>p>8!u%/EO2SPFO2SPGO2SPH!#7j3!vA%I!|n/!vL+i!tI%!|z%SPJ!xI3dO2QPJp+058QPI!xI&dQ!&@|%P;f9!&AF2!z|1P=QPH!t^3!wR$K!t^2!w]5i!uZ'!tl'L!tl3hO2QPLp+054QPK!tl&hQ!&AK%P<f9!&Am2!tl2?QPG!tl2F4O!&@J3m!vI4fOQP>f9QF4!t,,F4!t,3AQPF!us3!y=$M!t03q!wS6N!ue3pO2QPNp+04lQPM!ue&pQ!&Bn%P@f9!&C82!t^2CQPE!t^3!zK$O!t^3u!t^6P!t^3tO2QPPp+04hQPO!t^&tQ!&C=%PBf9!&C_2!#3c<!{S$Q!y&6!{^1!y&4R!tc3yO2QPRp+04gQPQ!tc&yQ!&C[%PDf9!&C}2!#4'6!}i,!#3b&!'J1%hp+05eO2SPS!#3o2!#3e6Q!sM$!&<`1!#3V&Q!sj6!#3G%!sA7!#38%!sA-!s>%!#3%5!tE-!uR&2O!4m@-!uK+4PQOIO1SPT!uDIT!uD?T!uD=T!uD=T!uDFT!uD7OdeQOef!2^2$:!#8w$]!#J},ei4m3G8!3%E$m!xF&9{QOXQOYg05lR!yh$Q4dO2!3Jp0g!#42'!s00!xi$!#Xx+e!#Xx/dO2SPUO3SPV!+cr1!t%MPV!+d7%!sYL!tV&DQPUQ!3LI/!sG'O!3LI0!|N$!$mz2jO!$mz8k!$k[4!$mw5l!'a5Ml!$kU4!$mqSoO!'a5460O!$mn761!u9B!sL%2!'a5L62!u97!$meV66!'a5066!$mb368!$mb5QG2Q!3K^+6;O!3K^~!3K^BPW!x$1!uU$!3K^9hO!+k]H!vZ0!sw$!3K^<j!3K^V0Q1CQP!&P,$2SPX!w'$!3Kf&!3K[$PX!t5+O2SPYO2SPZ!'LT%!3KJ$PX!3KJ0!3K9$PX!3K9B!DgB$P[!3K9'PXQP[!#5+&Q!3H\$G>QPYO2eQPZ!3HF$!w-3!{|$!+oe84gO!+oes4i!w-JL>!3B-0!+k;,!vn,O!3B-6!sP-!3B-%P\Q!3B-4!sM/!w/$SP!%-D&P[!sD/!vr%SP^O2SP_O2QGAQP\QP_QB0QP]QP^Q1!3B=y!-xU'!%v]ASQ5B!-<4-!'wGD!u_$f0QK[!u^%K\Q9[!#3#%12;Q!?kR&QP]!3B=$!yR'!#6b3!$z+9f!yR?!sk4!yR/!3No<h!yRK@!yR'!3N\$L?!yJ7!3NK$L?!y<+`!s?'E!s?'!}7/P[!3N:'L?!|w+SPa!3H6$P`QPaQGHQP`!3KZ'K!#<j3!#D&%gp!#=~$!#ih0eQOYe!#Q_&Oe!#Dp'!$5G$OH!3?T%!#l4&!s2$5pB014li4n5Hin!2DR%nf1!3>JBo3Hfr!sS$o!sSEp3H!F4f$4p!sSC!s+$2!sL'!3F->4:!s+$;!s+$<!s+$=!s+$>!s+$?i4q3W!xY%4qi4r3W!ui&ri4s3W!3FL$4si4t3W!3FL$4ti4u2W!s?%ui4v3W!3FL$4v!s+%i4w5Mrod!zX$4w!s+$kp!vk,!s2$3ti4x3K!0WO%xi4y3K!=K^$4y!uN+!3Ip9i4z2K!uz$4z!sRE{2K8!sR${!sRE|2K7!sR$|!sRE}2K!~H$4}!wN7!sR1~2K!yY%~!sRD502K4pB0150!sRE12K3!sR$1!sRE22K2!sR$2!sRE32K!w_$53!sR?!x@'!3K{6!xX$!yF%!3KN%!s+$4!sD$pi542c'pB215!s8$4!49B%!$?\GAm!+R#5Qp!6#H'O3p+04M!$$?-QL8!+Nq%P!+&w$!,:i$Op+04LO!,N_I!3KK/!u+$!3KC%!xH$6!}jG!3K3D!sL$8!sLH9!~^h554Hrm!sX$55QGR!#zD+!t3$@f0O1i561s!{r$15601021112H1112gi572s!sd%!4N@R3!4RK%3!4RK:42p+041p+04!4RK$3n!@vx1!sH/p+03m!@vxF!x6$2!7D3$K!u|$V!xH$!zZ%!@y6Sj!u<&i!u<:!8XX$lp+03!71$$3i!@y62!sH-p+03h!u<Hi583Fd!wA%8pB0158i592F!s2%9!yYCi5:3F16!sS$:!sSE;3F2!#4E$;!sSE<3F!'j%$5<!sSE=3F4!s3$5=!sSE>3F4!uW%>!sSE?3F5!uW%?!sSE@3F7!u&%@!sSEA3F8!tU%A!sSEB3F9!tU%B!}h7!sS1C4F10!w/%C!sTED3Fsv!sS$D!tV?!#4_'WpB014X!s+$Y!t,+!#;%:5E5Routp!t/$E!sUC!s{$d!u&EF3Rin!sy$F!sSC!sy$b!sLH^!sLH_!sLHc!sLH`!sLHa!sL?2!v/$G3RI!}}%GpB2136!s+$!'s3/!wBG3:!t_He!whEH4X!@gg%5H!sTEI3X!x>&I!tOG3!#3FC!sL$<!srH=!srH!#31?!wJ%J4M!ui$215Ji5K6Mmap_W!s6$Ki5L!s6%P!s6$Li5M!s6%S!s6$Mi5N!s6%Z!s6$Ni5O!s6%f!s6$Oi5P5Moutc!s5$Pi5Q3Mfr!s3$Qi5R3Mzs!s3$Ri5S4Mou!tU%Si5T4Minp!s4$T!y&$?!s+$@!s+$A!s+$B!s+$Ci5U4Mrod!sR$Ui5V3CSb!s3$Vi5W5Csp47!s5$Wi5X3CP!uP%Xi5Y3CI!s3%Yi5Z3CI!uZ%Zi5[3CS!s@%[i5\3CS!s@%\i5]3CSI!s3$]i5^3CZ!sM%^i5_3CZO!s3$_i5`3CZ!sM%`i5a3CZ!vM%ai5b3Cf!sZ%bi5c3Cf!t%%ci5d3Cf!sZ%di5e3Cf!sZ%!#NO$Qi5f3Co!s`%fi5g3Co!s`%gi5h3Co!s`%hi5i3Co!s`%ii5j3Co!w`%ji5k7Cnofas!w&%ki5l6Chook!wH%l!t6$!sS$4[!s+$\!s+$R!s+$!sx$4!wP$4U!s+$]i5m4C!yO'mi5n3G!#UU$5ni5o3G2!#Hl$o!}vCi5p3G2!#9u$p!}%Eq2G!#9t$q!sREr3G1!sS%r!sSEs2G!|A$5s!sR=i5t1X!ug$!&Ie$!+#8$D!uYEu2G!#:w$u!sREv2G!vY%v!u'Ew3G!#@%%w!sSEx3G2!#LI$x!#3BBi5y3G1!v-%y!sSEz3G25!sS$z!tUE{2G!x\%{!w/?|2HR!sL$|!w&$!+'r92Ni5}5Hre!2tx$5}i5~2RI!s2$~!sS$!Cs<$Oi601!sX$6!tV%}!s+$Fi611c!s=$!v7%6o").
Qed.
  (* [comment removed for export] *)
  Definition tpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (20, ELit 16209); (25, ELit AddrP.a_inflate_1);
     (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (9, EVar 39%nat); (23, EVar 40%nat); (24, EVar 41%nat);
     (27, EAdd (EVar 43%nat) (EVar 44%nat))].

  (* [comment removed for export] *)
  Lemma llt_segA : forall s c r R M,
    is_mode s = LENLENS -> is_have s = 19 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> TREG v r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x758))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ll_after (cv_flush v) s c r) R' M' pc'.
  Proof.
    intros s c r R M Hmode H19 HP HM HRC HX HR.
    destruct (llt_facts_of_pinv v s c r Hmode H19 HP) as (Alens & Awork & Acodes & Blens & Bwork & Bcodes & L7 & RI & CI & Hret0).
    destruct HR as (G2 & G25 & G21 & G19 & G24 & G3 & G4 & HV & G26 & G8). unfold INF_FRAME in G2. unfold A6P_JTAB in G24. pose proof HV as HV0. unfold LVR in HV. destruct HV as (G9 & G18 & G1 & G22 & G23).
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI. open_frame Mfr.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    hide_disj_inflallp. arm_symexP (@nil (Z * expr)) ilS 20%nat (@nil bool)
      [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EAdd (EVar 33%nat) (ELit 160)); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
      tpins (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x758))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTA" G end.
    replace (Z_to_le_bytes 8 (cv_S v + 1384)) with (Z_to_le_bytes 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0))) in Hms1 by (cbn [codeptr_addr]; f_equal; lia).
    set (sA0 := iset_lencode s (CDyn 0)). set (sA := iset_distcode sA0 (CDyn 0)). set (sB := iset_lenbits sA 7). set (sC := iset_next sB 0).
    set (M0 := wbytes M (zw (cv_S v + 120)) (Z_to_le_bytes 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)))) in *.
    set (M1 := wbytes M0 (zw (cv_S v + 128)) (Z_to_le_bytes 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)))) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 136)) (Z_to_le_bytes 4 7)) in *.
    set (M3 := wbytes M2 (zw (cv_S v + 160)) (Z_to_le_bytes 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)))) in *.
    assert (HM0 : LMEM v (mkW sA0 c r) M0).
    { apply (LMEM_store_scalar v C s c r _ M 120 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      exact (is6p_upd_lencode_h M (cv_S v) _ s (CDyn 0) Msc ltac:(clear - CS; lia) ltac:(clear - CS; unfold is6_SIZE; lia)). }
    assert (HM1 : LMEM v (mkW sA c r) M1).
    { apply (LMEM_store_scalar v C sA0 c r _ M0 128 _ HM0); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_distcode_h M0 (cv_S v) _ sA0 (CDyn 0) (lm_sc _ _ _ HM0)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW sB c r) M2).
    { apply (LMEM_store_scalar v C sA c r _ M1 136 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_lenbits_h M1 (cv_S v) _ sA 7 (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW sC c r) M3).
    { apply (LMEM_store_scalar v C sB c r _ M2 160 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      replace (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)) with (cv_S v + 1384 + 4 * 0) by (cbn [codeptr_addr]; lia).
      apply (is6p_upd_next_h M2 (cv_S v) _ sB 0 (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof HM3 as HM3'. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0.
    open_lmem HM3'. unfold mapped in *.
    pose proof (is6p_next_h _ _ _ _ Msc) as C144. pose proof (is6p_lenbits_h _ _ _ _ Msc) as C120. cbn [w_s] in C144, C120.
    replace (is_next sC) with 0 in C144 by (subst sC sB sA sA0; destruct s; reflexivity).
    replace (is_lenbits sC) with 7 in C120 by (subst sC sB sA sA0; destruct s; reflexivity).
    replace (is_lens sC) with (is_lens s) in Mlens by (subst sC sB sA sA0; destruct s; reflexivity).
    replace (is_work sC) with (is_work s) in Mwork by (subst sC sB sA sA0; destruct s; reflexivity).
    replace (is_codes sC) with (is_codes s) in Mcodes by (subst sC sB sA sA0; destruct s; reflexivity).
    symex_reg HR1 (10%bv : reg) as Q10. symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (13%bv : reg) as Q13.
    symex_reg HR1 (14%bv : reg) as Q14. symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (1%bv : reg) as Q1.
    destruct (ITABLE M3 R1 CODES (cv_S v) 0 19 0 7 (cv_S v + 136) (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x78c))) (is_lens s) (is_codes s) (is_work s)
                Q10 ltac:(rewrite Q11; f_equal; lia) Q12 Q13 Q14 Q15 ltac:(rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2) Q1
                ltac:(apply ret_ok_lit; [lia | reflexivity]) ltac:(left; reflexivity)
                ltac:(clear - CS; lia) ltac:(clear - CS; lia) ltac:(clear - CS; lia) CoS
                ltac:(unfold ITFR6p, IMG6P_TOP in *; clear - Csp; lia) ltac:(clear - Csp; lia) ltac:(clear - Csp47; lia)
                ltac:(clear - Csp; replace (cv_sp v - 224) with (cv_sp v + (-14) * 16) by lia; rewrite Z.mod_add by lia; destruct Csp as (_ & _ & E); exact E)
                ltac:(unfold ITFR6p; clear - CSb; lia))   (* [comment removed for export] *)
      as (R3 & M4 & HmsT & T10 & Tret & T2 & Tfr & Tlens & Tcodes & Twork & Tnext & Tbits & TLt & TLw & TRt & TRw & Tsh & Tg & Tag).
    { intros x Hx. apply Mmap_f. unfold ITFR6p in Hx. clear - Hx. lia. }
    { exact Mmap_S. }
    { exact Mrod. }
    { exact Alens. } { exact Acodes. } { exact Awork. }
    { exact Mlens. } { exact Mcodes. } { exact Mwork. }
    { replace (cv_S v + 1384 + 4 * 0) with (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (CDyn 0)) by (cbn [codeptr_addr]; lia). exact C144. } { exact C120. }
    { exact Blens. } { exact Bcodes. } { exact Bwork. }
    { lia. } { lia. } { lia. }
    { intros i Hi. pose proof (L7 i Hi). lia. }
    { intros _. split; [lia|]. split; [reflexivity|]. intros i Hi. pose proof (L7 i Hi). lia. }
    { intros X; discriminate X. }
    { lia. } { lia. } { cbn [it_room]; lia. }
    change (inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)) with (ll_call s) in *.
    (* [comment removed for export] *)
    assert (Et0 : exists t, t = ll_call s) by (exists (ll_call s); reflexivity).
    destruct Et0 as [t Et]. rewrite <- Et in *.
    assert (IT : inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) = (it_ret t, it_tbl t, it_table t, it_bits t, it_work t))
      by (exact (eq_trans (eq_sym Et) (it_eta t))).
    pose proof (LMEM_itable v C sC c r M3 M4 136 (it_table t) (it_bits t) (it_tbl t) (it_work t) HM3 Hput ltac:(left; reflexivity)
                  (ITF_agree v 136 M3 M4 Tag) Tg Tcodes Twork Tnext Tbits) as HM4.
    subst sC sB sA sA0. rewrite (ll_S1_alt s t) in HM4.
    assert (HRC4 : RETC v (mkW (ll_S1 s t) c r) M4).
    { apply (RETC_itable v C (mkW s c r) 136 M3 M4); [subst M3 M2 M1 M0; retc_tower C HRC | left; reflexivity | exact (ITF_agree v 136 M3 M4 Tag)]. }
    assert (HX4 : LX v (mkW (ll_S1 s t) c r)).
    { apply (LX_step0 v s c r _ c r HX NH NB); unfold ll_S1; try (destruct s; reflexivity); [destruct s; cbn; cbn in Xlive; exact Xlive | exact Xret | exact Xmsg | bk_side]. }
    assert (HB4 : BREG v (ll_S1 s t) c r (it_ret t) R3).
    { unfold BREG, INF_FRAME, LVARK, A6P_JTAB. cbn [w_r]. split; [exact T2|].
      repeat match goal with |- _ /\ _ => split end;
        first [ exact T10
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Tfr n eq_refl), (Hfr1 n eq_refl); assumption end
              | match goal with |- ?G => idtac "BREGT LEFT" G end ]. }
    assert (HPI : it_ret t = 0 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (iset_mode (iset_have (ll_S1 s t) 0) CODELENS) c (irset_ret r 0))).
    { intros R0. unfold ll_S1.
      exact (lenlens_codelens_pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v)
               ltac:(pose proof (ic_I0 _ C) as X; clear - X; lia) ltac:(pose proof (ic_P0 _ C) as X; clear - X; lia) s c r
               (it_ret t) (it_tbl t) (it_table t) (it_bits t) (it_work t) HP Hmode H19 IT R0). }
    destruct (llt_segB (ll_S1 s t) c r R3 M4 (it_ret t) ltac:(unfold ll_S1; destruct s; exact Hmode) RI0 Hret0 Tret
                HPI HM4 HRC4 HX4 HB4)
      as (R' & M' & pc' & Hms3 & HPOST).
    exists R', M', pc'. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 (addr! AddrP.f_inflate_table)) M3 s6p_rom)); [subst M3 M2 M1 M0; by_run Hms1 | eapply msteps_trans; [exact HmsT | exact Hms3]]. }
    unfold ll_after. cbv zeta. rewrite <- Et. fold (llB_res (cv_flush v) (ll_S1 s t) c r (it_ret t)).
    apply (arm_post_chain v (mkW s c r) (mkW (ll_S1 s t) c r) M M4); [unfold ll_S1; destruct s; split; [reflexivity | split; reflexivity] | | exact HPOST].
    cbn [w_r]. apply (MFRAME_trans v (ir_put r) (ir_put r) (ir_put r) M M3 M4); [| exact (MFRAME_itable v (ir_put r) M3 M4 136 C (proj1 Hput) ltac:(left; reflexivity) Tg (ITF_agree v 136 M3 M4 Tag))].
    subst M3 M2 M1 M0. do 4 (apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflNeed6p.
Import InflA_Cl1p.InflArmLib6e.
Import InflA_ClSp.InflA_CodelensS.
Import InflA_ClSp.InflA_LenlensS.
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
  LFIX v R /\ LVR v r R /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 15 = zw (is_have s) /\ getr R 12 = zw (is_ncode s).
Definition lenlens_core_stmt (v : icv) : Prop :=
  forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_have s < is_ncode s ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> EREGt v s r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x67c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_LENLENS ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.

(* [comment removed for export] *)
Definition ilTB : cfg := ilSx [(addr! (AddrP.f_inflate + 0x308)); (addr! (AddrP.f_inflate + 0x624))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section ArmTABLE.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis LCORE : lenlens_core_stmt v.

  (* [comment removed for export] *)
  Definition JS (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 12 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r).
  Definition JE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 26 = zw (cv_I0 v + ir_next r).

  Ltac open_js HJ :=
    let X := fresh in pose proof HJ as X; unfold JS, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26); open_fix HF.

  (* [comment removed for export] *)
  Lemma table_step_H : forall s c r R M,
    LMEM v (mkW s c r) M -> JS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 14 -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom)
               /\ JS c (pull1 c r) R1.
  Proof.
    intros s c r R M HM HJ RI CI Hb Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    hide_disj_inflallp. arm_symex ilTB 14%nat [true; true] (@nil (option expr)) [(12, EVar 41%nat)] (@nil (nat * Z)) v r (@nil Z) NoVals
      (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTH" G end.
    exists R1. split; [by_run Hms|].
    assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hh Rnx0 Rhv0 Rnh CI0; lia).
    symex_reg HR1 (18%bv : reg) as Q24. symex_reg HR1 (23%bv : reg) as Q23. symex_reg HR1 (24%bv : reg) as Q8.
    symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (27%bv : reg) as Q26.
    cbn [famA] in Q23. rewrite bmod_get in Q23 by exact Hby.
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q23;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
    unfold JS, LVR, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
    split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
    regs_via Hfr; first [ rewrite Q24; rewrite ?szwrap32_small by (clear - Hh32 Rnh Rnx0 CI0; lia); f_equal; lia
                        | rewrite Q23; f_equal; lia
                        | rewrite Q8; f_equal; lia
                        | rewrite Q12; f_equal; lia
                        | rewrite Q26; f_equal; lia
                        | match goal with |- ?G => idtac "JS LEFT" G end ].
  Qed.

  (* [comment removed for export] *)
  Lemma table_step_E : forall s c r R M,
    LMEM v (mkW s c r) M -> JS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 14 -> 14 <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x624))) M s6p_rom)
               /\ JE c (pull1 c r) R1.
  Proof.
    intros s c r R M HM HJ RI CI Hb Hb8 Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    hide_disj_inflallp. arm_symex ilTB 16%nat [true; false] (@nil (option expr)) [(12, EVar 41%nat)] (@nil (nat * Z)) v r (@nil Z) NoVals
      (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hh Rnx0 Rhv0 Rnh CI0; lia).
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    symex_reg HR1 (18%bv : reg) as Q24. symex_reg HR1 (23%bv : reg) as Q23. symex_reg HR1 (24%bv : reg) as Q8.
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (26%bv : reg) as Q27.
    cbn [famA] in Q23. rewrite bmod_get in Q23 by exact Hby.
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q23;
      [| clear - Hby; lia | clear - Rbits Hb'; lia
       | clear - Hby Rbits Hb'; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
    unfold JE, LVR, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
    split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
    regs_via Hfr; first [ rewrite Q24; rewrite ?szwrap32_small by (clear - Hh32 Rnh Rnx0 CI0; lia); f_equal; lia
                        | rewrite Q23; f_equal; lia
                        | rewrite Q8; f_equal; lia
                        | rewrite Q26; f_equal; lia
                        | rewrite Q27; f_equal; lia
                        | match goal with |- ?G => idtac "JE LEFT" G end ].
  Qed.

  (* [comment removed for export] *)
  Lemma table_dry : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> JS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 14 -> ir_have r = 0 ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros s c r R M HM HRC HJ RI CI Hb Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    hide_disj_inflallp. arm_symex ilTB 8%nat [false] [RVal (EVar 45%nat)] [(12, EVar 41%nat)] [(45%nat, 2 ^ 64)] v r
      [ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTD" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (9%bv : reg) as G8'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr. rewrite G8'. apply zw_neg_mod.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflNeed6p.
Import InflA_Cl1p.InflArmLib6e.
Import InflA_ClSp.InflA_CodelensS.
Import InflA_ClSp.InflA_LenlensS.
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
    let X := fresh in pose proof HJ as X; unfold JE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G26 & G27); open_fix HF.

  Lemma table_body : forall s c r r1 R M,
    is_mode s = TABLE -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    NEEDBITS 14 (mkW s c r) = ARun tt (mkW s c r1) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> JE v c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 14 <= ir_bits r1 ->
    let s3 := tb_s s (ir_hold r1) in
    let r4 := cdrop (cdrop (cdrop r1 5) 5) 4 in
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x624))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M
           (if (286 <? is_nlen s3) || (30 <? is_ndist s3)
            then ARun tt (mkW (iset_mode s3 BAD) (icset_msg c MSG_too_many_length_or_distance_symbols) r4)
            else arm_LENLENS ivar_16 (cv_flush v) (mkW (iset_mode (iset_have s3 0) LENLENS) c r4)) R' M' pc'.
  Proof.
    intros s c r r1 R M Hmode HP HN HM HRC HX HJ RI CI Hb14. cbv zeta. open_je HJ.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI. unfold mapped in *.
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
      apply (is6p_upd_ncode_h M (cv_S v) _ s (nc + 4) Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW sB c r1) M2).
    { apply (LMEM_store_scalar v C sA c r1 _ M1 148 _ HM1); [lia | cbn; lia | exact Hput | | subst sA; destruct s; reflexivity | subst sA; destruct s; reflexivity | subst sA; destruct s; reflexivity | subst sA; destruct s; reflexivity].
      apply (is6p_upd_nlen_h M1 (cv_S v) _ sA (nl + 257) (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW s3 c r1) M3).
    { replace s3 with (iset_ndist sB (nd + 1)) by (subst s3 sB sA; unfold tb_s; destruct s; reflexivity).
      apply (LMEM_store_scalar v C sB c r1 _ M2 152 _ HM2); [lia | cbn; lia | exact Hput | | subst sB sA; destruct s; reflexivity | subst sB sA; destruct s; reflexivity | subst sB sA; destruct s; reflexivity | subst sB sA; destruct s; reflexivity].
      apply (is6p_upd_ndist_h M2 (cv_S v) _ sB (nd + 1) (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (MF3 : MFRAME v (ir_put r1) (ir_put r1) M M3).
    { subst M3 M2 M1. do 3 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
      apply MFRAME_refl. }
    (* [comment removed for export] *)
    assert (BADPOST : forall R' (L : list reg),
      (forall rg, reg_in rg L = false -> getr R' rg = getr R rg) -> keeps_regs fix_regs L = true ->
      reg_in (18%bv : reg) L = false -> reg_in (19%bv : reg) L = false -> reg_in (1%bv : reg) L = false ->
      getr R' 23 = zw (ir_hold r1 / 2 ^ 14) -> getr R' 24 = zw (szwrap 32 (ir_bits r1 + -14)) -> getr R' 27 = zw (cv_I0 v + ir_next r1) -> getr R' 9 = zw (-3) ->
      let M' := wbytes (wbytes M3 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.d_lit_imsg_too_many_length_or_distance_symbols)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209) in
      arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s3 BAD) (icset_msg c MSG_too_many_length_or_distance_symbols) r4)) R' M' (arm6p_pc BAD)).
    { intros R' L Hfr HL L24 L19 L18 Q23 Q8 Q26 Q9. cbv zeta.
      set (c' := icset_msg c MSG_too_many_length_or_distance_symbols). set (s' := iset_mode s3 BAD).
      set (M4 := wbytes M3 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.d_lit_imsg_too_many_length_or_distance_symbols)).
      assert (HM4 : LMEM v (mkW s3 c' r1) M4) by (exact (LMEM_store_msg v C s3 c r1 M3 MSG_too_many_length_or_distance_symbols HM3 Hput)).
      assert (HM5 : LMEM v (mkW s' c' r1) (wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209))).
      { apply (LMEM_store_scalar v C s3 c' r1 _ M4 8 _ HM4); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h M4 (cv_S v) _ s3 BAD (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_too_many_length_or_distance_symbols) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s' s3; apply (same_blocks_trans _ _ _ Fsb); apply same_blocks_mode |]].
      - split; [apply (LMEM_regs v s' c' r1 c' r4 _ HM5); try reflexivity; rewrite Er4; reflexivity|]. split.
        { apply (RETC_regs v (mkW s c r1)); [| rewrite Er4; reflexivity]. subst M4 M3 M2 M1. retc_tower C HRC. }
        split.
        { apply (LX_step0 v s c r1 s' c' r4 HX NH NB); subst s' c'; rewrite ?Er4; cbn [ir_in ir_ret];
            first [ subst s3; unfold tb_s; destruct s; reflexivity | exact Xret | exact Xmsg
                  | rewrite K11; unfold MSG_too_many_length_or_distance_symbols; clear; lia
                  | subst s3; unfold tb_s; destruct s; live_mode_tac
                  | subst s3; unfold tb_s; bk_side ]. }   (* P2-A: bk_ok at BAD *)
        unfold LREG_arm. split; [apply (LFIX_frame v R R' L HF Hfr HL)|]. split; [| intros _; exact Q9].
        unfold LVARS; cbn [w_r]. rewrite Er4; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
        split; [rewrite (Hfr _ L24); exact G9|]. split; [rewrite (Hfr _ L19); exact G18|]. split; [rewrite (Hfr _ L18); exact G1|].
        split; [exact Q23|]. split; [rewrite Q8; rewrite szwrap32_small by (clear - Hb14 Rbits; lia); f_equal; lia|]. exact Q26.
      - cbn [w_r]. subst M4 M3 M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [exact MF3 | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    rewrite Fnl, Fnd.
    destruct (Z.ltb_spec 286 (nl + 257)) as [B1|B1]; [| destruct (Z.ltb_spec 30 (nd + 1)) as [B2|B2]]; cbn [orb].
    - (* [comment removed for export] *)
      assert (Hc1 : 29 < ir_hold r1 mod 2 ^ 5) by (rewrite E1; lia).
      hide_disj_inflallp. l1sx_armP j1011_pins ilTB 40%nat [true; true] [RVal (ELit (JT BAD))] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x624))) M s6p_rom) R' HR' Hfr Hms.
      5: l1sx_cut_sok.
      7-12: l1sx_go.
      5-6: l1sx_go.
      4: l1sx_ob_fb.
      3: l1sx_cut_vb.
      9-28: l1sx_go.
      3-8: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTB_A" G end.
      rewrite E1, E2, E3 in Hms.
      symex_reg HR' (23%bv : reg) as Q23. symex_reg HR' (24%bv : reg) as Q8. symex_reg HR' (27%bv : reg) as Q26. symex_reg HR' (9%bv : reg) as Q9.
      eexists R', _, (arm6p_pc BAD). split; [subst M3 M2 M1; by_run Hms|].
      apply (BADPOST R' _ Hfr eq_refl eq_refl eq_refl eq_refl Q23 Q8 Q26 Q9).
    - (* [comment removed for export] *)
      assert (Hc1 : ~ 29 < ir_hold r1 mod 2 ^ 5) by (rewrite E1; lia).
      assert (Hc2 : 30 <= ir_hold r1 mod 2 ^ 10 / 2 ^ 5) by (rewrite E2; lia).
      hide_disj_inflallp. l1sx_armP j1011_pins ilTB 40%nat [false; true; true] [RVal (ELit (JT BAD))] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x624))) M s6p_rom) R' HR' Hfr Hms.
      5: l1sx_cut_sok.
      8-12: l1sx_go.
      5-7: l1sx_go.
      4: l1sx_ob_fb.
      3: l1sx_cut_vb.
      9-28: l1sx_go.
      3-8: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTB_B" G end.
      rewrite E1, E2, E3 in Hms.
      symex_reg HR' (23%bv : reg) as Q23. symex_reg HR' (24%bv : reg) as Q8. symex_reg HR' (27%bv : reg) as Q26. symex_reg HR' (9%bv : reg) as Q9.
      eexists R', _, (arm6p_pc BAD). split; [subst M3 M2 M1; by_run Hms|].
      apply (BADPOST R' _ Hfr eq_refl eq_refl eq_refl eq_refl Q23 Q8 Q26 Q9).
    - (* [comment removed for export] *)
      assert (Hc1 : ~ 29 < ir_hold r1 mod 2 ^ 5) by (rewrite E1; lia).
      assert (Hc2 : ~ 30 <= ir_hold r1 mod 2 ^ 10 / 2 ^ 5) by (rewrite E2; lia).
      hide_disj_inflallp. l1sx_armP j1011_pins ilTB 30%nat [false; false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x624))) M s6p_rom) R' HR' Hfr Hms.
      5: l1sx_cut_sok.
      6-10: l1sx_go.
      5: l1sx_go.
      4: l1sx_ob_fb.
      3: l1sx_cut_vb.
      9-28: l1sx_go.
      3-8: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTTB_C" G end.
      rewrite E1, E2, E3 in Hms.
      set (s4 := iset_mode (iset_have s3 0) LENLENS) in *.
      set (M4 := wbytes M3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16197)).
      set (M5 := wbytes M4 (zw (cv_S v + 156)) (Z_to_le_bytes 4 0)).
      assert (HM4 : LMEM v (mkW (iset_mode s3 LENLENS) c r1) M4).
      { apply (LMEM_store_scalar v C s3 c r1 _ M3 8 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h M3 (cv_S v) _ s3 LENLENS (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM5 : LMEM v (mkW s4 c r4) M5).
      { apply (LMEM_regs v s4 c r1 c r4); try reflexivity; try (rewrite Er4; reflexivity).
        replace s4 with (iset_have (iset_mode s3 LENLENS) 0) by (subst s4 s3; unfold tb_s; destruct s; reflexivity).
        apply (LMEM_store_scalar v C _ c r1 _ M4 156 _ HM4).
        8: subst s3; destruct s; reflexivity.
        7: subst s3; destruct s; reflexivity.
        6: subst s3; destruct s; reflexivity.
        5: subst s3; destruct s; reflexivity.
        3: exact Hput.
        2: cbn; clear - Hput; lia.
        1: clear - Hput; lia.
        apply (is6p_upd_have_h M4 (cv_S v) _ _ 0 (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HRC5 : RETC v (mkW s4 c r4) M5).
      { apply (RETC_regs v (mkW s c r1)); [| rewrite Er4; reflexivity]. subst M5 M4 M3 M2 M1. retc_tower C HRC. }
      assert (HX5 : LX v (mkW s4 c r4)).
      { apply (LX_step0 v s c r1 s4 c r4 HX NH NB); subst s4; rewrite ?Er4; cbn [ir_in ir_ret];
          first [ subst s3; unfold tb_s; destruct s; reflexivity | exact Xret | exact Xmsg
                | subst s3; unfold tb_s; destruct s; live_mode_tac
                | subst s3; unfold tb_s; bk_side ]. }   (* P2-A: bk_ok at LENLENS *)
      assert (HP5 : pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s4 c r4)).
      { subst s4 s3 r4. apply (table_lenlens_pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(clear - CI0; lia) ltac:(clear - CP0; lia) s c r r1 HP Hmode HN).
        rewrite Fnl, Fnd. apply Bool.orb_false_intro; apply Z.ltb_ge; lia. }
      symex_reg HR' (23%bv : reg) as Q23. symex_reg HR' (24%bv : reg) as Q8. symex_reg HR' (27%bv : reg) as Q26.
      symex_reg HR' (15%bv : reg) as Q15. symex_reg HR' (12%bv : reg) as Q12.
      assert (HE : EREGt v s4 r4 R').
      { unfold EREGt, LVR. rewrite Er4; cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
        split; [apply (LFIX_frame v R R' _ HF Hfr); reflexivity|].
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                | exact Q23
                | rewrite Q8; rewrite szwrap32_small by (clear - Hb14 Rbits; lia); f_equal; lia
                | exact Q26
                | rewrite Q15; subst s4 s3; unfold tb_s; destruct s; reflexivity
                | rewrite Q12, E3; subst s4; transitivity (zw (is_ncode s3)); [rewrite Fnc; reflexivity | subst s3; destruct s; reflexivity]
                | match goal with |- ?G => idtac "EREG LEFT" G end ]. }
      destruct (LCORE s4 c r4 R' M5 ltac:(subst s4; destruct s3; reflexivity) HP5 ltac:(subst s4 s3; unfold tb_s; destruct s; cbn; cbn in Hnc; lia) HM5 HRC5 HX5 HE)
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
      then msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x2fc))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x624))) M s6p_rom) /\ JE v c r R1
      else msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x2fc))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x308))) M s6p_rom) /\ JS v c r R1.
  Proof.
    intros s c r R M HF HV RI. cbv zeta.
    open_ictx C. open_fix HF. open_vars HV. open_rinv RI.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    destruct (Z.leb_spec 14 (ir_bits r)) as [GE|LT].
    - hide_disj_inflallp. arm_symex ilTB 6%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x2fc))) M s6p_rom) R1 HR1 Hfr Hms.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTA1" G end.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (26%bv : reg) as G27'.
      unfold JE, LVR; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. regs_via Hfr.
      all: first [exact G27' | rewrite G27'; f_equal; lia | match goal with |- ?G => idtac "JE_A LEFT" G end].
    - hide_disj_inflallp. arm_symex ilTB 6%nat [false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x2fc))) M s6p_rom) R1 HR1 Hfr Hms.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTTA2" G end.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (12%bv : reg) as G12'.
      unfold JS, LVR; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. regs_via Hfr.
      all: first [exact G12' | rewrite G12'; f_equal; lia | match goal with |- ?G => idtac "JS_A LEFT" G end].
  Qed.

  Theorem arm_TABLE_sim0 : forall w R M,
    is_mode (w_s w) = TABLE -> ENTRY v w R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc TABLE)) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.
  Proof.
    intros w R M Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) TABLE) with (arm_TABLE ivar_16 (cv_flush v)).
    destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    arm_begin C HM HRC HX HF HV HP.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (table_A s c r R M HF HV RI) as (R1 & HA).
    change (arm6p_pc TABLE) with (addr! (AddrP.f_inflate + 0x2fc)).
    destruct (Z.leb_spec 14 (ir_bits r)) as [GE|LT].
    - (* [comment removed for export] *)
      destruct HA as (Hms1 & HJE).
      assert (HN : NEEDBITS 14 (mkW s c r) = ARun tt (mkW s c r)) by (unfold NEEDBITS; apply NEEDBITS_k_done; cbn; exact GE).
      rewrite (arm_TABLE_run (cv_flush v) s c r r HN).
      destruct (table_body v C LCORE s c r r R1 M Hmode HP HN HM HRC HX HJE RI CI GE) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HPOST].
    - (* [comment removed for export] *)
      destruct HA as (Hms1 & HJS).
      pose proof (need_loop v 14 (addr! (AddrP.f_inflate + 0x308)) (addr! (AddrP.f_inflate + 0x624)) (JS v) (JE v) C ltac:(lia) (table_step_H v C) (table_step_E v C) (table_dry v C)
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
        exists R2, M, pc6p_leave. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Callee6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflNeed6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflA_Match2p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflDec6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflA_Dist3p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.Callee6ip.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P.InflMem2p.
Import InflA_Cl1p.InflArmLib6e.
Import InflA_ClSp.InflA_CodelensS.
Import InflA_Cl1p.InflA_Codelens3.
Import InflA_Cl2p.InflA_Codelens6.
Import InflA_Cl3p.InflA_Codelens10.
Import InflA_Lenlens1.
Import InflA_Lenlens2.
Import InflA_Lenlens3.
Import InflA_Table1.
Import InflA_ClSp.InflA_LenlensS.
(* [comment removed for export] *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Definition ilL4 : cfg := ilSx [(addr! (AddrP.f_inflate + 0x6d8)); (addr! (AddrP.f_inflate + 0x67c)); (addr! (AddrP.f_inflate + 0x70c))] [].

(* [comment removed for export] *)
Lemma codelens_core_ok : itable_run6p -> inflate_fast_spec6p -> ffok_stmt -> fastok_stmt -> gfast_ob_stmt -> fframe_stmt -> InflA_Cl1p.InflA_Codelens5.cl_pinv_stmt ->
  InflA_Cl3p.InflA_Codelens10.cb_c_stmt ->
  forall v, ictx v -> codelens_core_stmt v.
Proof. intros IT IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC v C s c r R M Hm HP HM HRC HX HR. exact (codelens_core v C IT IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC s c r R M Hm HP HM HRC HX HR). Qed.

Section Core.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis ITABLE : itable_run6p.
  (* [comment removed for export] *)
  Hypothesis IFAST : inflate_fast_spec6p.
  Hypothesis FFOK : ffok_stmt.
  Hypothesis FASTOK : fastok_stmt.
  Hypothesis GFOB : gfast_ob_stmt.
  Hypothesis FFRAME : fframe_stmt.
  Hypothesis CLPINV : InflA_Cl1p.InflA_Codelens5.cl_pinv_stmt.
  Hypothesis CBC : InflA_Cl3p.InflA_Codelens10.cb_c_stmt.   (* P2-A (J6U's E9p): Cl3p's codelens_core takes CBC *)
  Hypothesis LL1C : InflA_ClSp.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : InflA_ClSp.InflA_LenlensS.ll2c_stmt.
  Let CCORE : codelens_core_stmt v := codelens_core_ok ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC v C.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lenlens_tail : forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_ncode s <= is_have s ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> FREG v s r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x70c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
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
    { open_lx HX. apply (LX_step0 v s c r s2 c r HX NH NB); subst s2; try (destruct s; reflexivity); [rewrite Em, <- Hmode; exact Xlive | exact Xret | exact Xmsg | bk_side]. }
    destruct (llt_segA v C ITABLE CCORE s2 c r R2 M2 Em ltac:(subst s2; destruct s; reflexivity) HP2 HM2 HRC2 HX2 HT2) as (R' & M' & pc' & Hms3 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    apply (arm_post_chain v (mkW s c r) (mkW s2 c r) M M2); [subst s2; destruct s; split; [reflexivity | split; reflexivity] | exact MF2 | exact HPOST].
  Qed.

  Lemma lenlens_core : forall s c r R M,
    is_mode s = LENLENS -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_have s < is_ncode s ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> EREGt v s r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x67c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_LENLENS ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HP Hlt HM HRC HX HR.
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    destruct HR as (HF & HV & G26 & G15 & G12). pose proof HV as HV0. unfold LVR in HV. destruct HV as (G9 & G18 & G1 & G22 & G23). pose proof HF as HF0. open_fix HF.
    open_ictx C. pose proof RI as RI0. open_rinv RI.
    (* [comment removed for export] *)
    hide_disj_inflallp. arm_symex ilL4 14%nat (@nil bool) (@nil (option expr)) [(15, EVar 45%nat); (12, EVar 46%nat)] [(45%nat, 32); (46%nat, 32)] v r
      [is_have s; is_ncode s] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x67c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: unhide_disj_inflallp.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTE1" G end.
    symex_reg HR1 (13%bv : reg) as Q13. symex_reg HR1 (14%bv : reg) as Q14. symex_reg HR1 (15%bv : reg) as Q15.
    assert (HL1 : L1REG v s r R1).
    { unfold L1REG, LVR. split; [apply (LFIX_frame v R R1 _ HF0 Hfr1); reflexivity|].
      repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | rewrite Q13; unfold A6P_ORDER; f_equal;
                rewrite (Z.mul_comm (is_have s)), Z.mod_small by (clear - Hhv; lia);
                change (2 ^ 32) with (2 * 2 ^ 31); rewrite <- Z.mul_assoc, (Z.mul_comm 2), Z.mul_assoc, Z.div_mul by lia; clear - Hhv; lia
              | rewrite Q13; unfold A6P_ORDER; f_equal; clear - Hhv Hnc; try lia;
                match goal with |- ?G => idtac "Q13 LEFT" G end
              | rewrite Q14; f_equal; rewrite ?Z.mod_small by (clear - Hhv Hnc; lia); rewrite ?Z.div_mul by lia; clear - Hhv Hnc; try lia;
                match goal with |- ?G => idtac "Q14 LEFT" G end
              | rewrite Q15; f_equal; clear - Hhv; try lia; match goal with |- ?G => idtac "Q15 LEFT" G end
              | match goal with |- ?G => idtac "L1REG LEFT" G end ]. }
    destruct (ll1_loop v C LL1C 18 s c r R1 M Hmode HP Hlt ltac:(clear - Hnc Hhv Hlt; cbn; lia) HM HRC HX HL1) as (R2 & M2 & pc2 & Hms2 & HL).
    destruct (lenlens_while1 19 (mkW s c r)) as [u w1 | w1 | rc w1] eqn:E1.
    - destruct u. destruct w1 as [s1 c1 r1]. cbn [l1post w_s w_r w_c] in HL.
      destruct HL as (-> & Hm1 & Hhn & HF1 & HM1 & HRC1 & HX1 & HP1 & SB1 & MF1).
      destruct (lenlens_facts v s1 c1 r1 HP1 Hm1) as (Hnc1 & Hhv1 & _).
      destruct (lenlens_tail s1 c1 r1 R2 M2 Hm1 HP1 ltac:(rewrite Hhn; apply Z.le_refl) HM1 HRC1 HX1 HF1) as (R' & M' & pc' & Hms3 & HPOST).
      rewrite (arm_LENLENS_run (cv_flush v) (mkW s c r) (mkW s1 c1 r1) _ c1 r1 E1 (ll2_fill 19 s1 c1 r1 ltac:(clear - Hhv1; lia) ltac:(clear - Hhv1; cbn; lia))).
      exists R', M', pc'. split; [eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | exact Hms3]]; by_run Hms1|].
      exact (arm_post_chain v (mkW s c r) (mkW s1 c1 r1) M M2 _ _ _ _ SB1 MF1 HPOST).
    - cbn [l1post] in HL. rewrite (arm_LENLENS_leave (cv_flush v) _ _ E1).
      exists R2, M2, pc2. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HL].
    - cbn [l1post] in HL. destruct HL.
  Qed.

  (* [comment removed for export] *)
  Theorem arm_LENLENS_sim0 : forall w R M,
    is_mode (w_s w) = LENLENS -> ENTRY v w R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc LENLENS)) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.
  Proof.
    intros w R M Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) LENLENS) with (arm_LENLENS ivar_16 (cv_flush v)).
    change (arm6p_pc LENLENS) with (addr! (AddrP.f_inflate + 0x41c)).
    destruct (lenlens_facts v s c r HP Hmode) as (Hnc & Hhv & Halen & RI & CI).
    destruct HE as (HM & HRC & HX & HR). destruct HR as (HF & HV & _). pose proof HF as HF0. open_fix HF. pose proof HV as HV0. open_vars HV.
    open_ictx C. pose proof HM as HM0. open_lmem HM. pose proof RI as RI0. open_rinv RI.
    pose proof (pins_of_regs _ _ _ _ _ HF0 HV0) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    unfold mapped in *.
    pose proof (is6p_ncode_h _ _ _ _ Msc) as C128. pose proof (is6p_have_h _ _ _ _ Msc) as C140.
    destruct (Z_lt_le_dec (is_have s) (is_ncode s)) as [LT|GE].
    - (* [comment removed for export] *)
      hide_disj_inflallp. arm_symex ilL4 8%nat [true] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 32); (46%nat, 32)] v r
        [is_ncode s; is_have s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x41c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTLA1" G end.
      symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (15%bv : reg) as Q15.
      assert (HE1 : EREGt v s r R1).
      { unfold EREGt. split; [apply (LFIX_frame v R R1 _ HF0 Hfr1); reflexivity|].
        split; [unfold LVR; repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end|].
        split; [lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end|]. split; [exact Q15 | exact Q12]. }
      destruct (lenlens_core s c r R1 M Hmode HP LT HM0 HRC HX HE1) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
    - (* [comment removed for export] *)
      hide_disj_inflallp. arm_symex ilL4 8%nat [false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 32); (46%nat, 32)] v r
        [is_ncode s; is_have s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x41c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: unhide_disj_inflallp.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTLA2" G end.
      symex_reg HR1 (15%bv : reg) as Q15.
      symex_reg HR1 (9%bv : reg) as Qs0.
      assert (HF1 : FREG v s r R1).
      { unfold FREG. split; [apply (LFIX_frame v R R1 _ HF0 Hfr1); reflexivity|].
        split; [unfold LVR; repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end|].
        split; [lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end | split; [exact Q15 | exact Qs0]]. }
      destruct (lenlens_tail s c r R1 M Hmode HP GE HM0 HRC HX HF1) as (R' & M' & pc' & Hms2 & HPOST).
      rewrite (arm_LENLENS_run (cv_flush v) (mkW s c r) (mkW s c r) _ c r (ll1_done 19 s c r GE) (ll2_fill 19 s c r ltac:(clear - Hhv; lia) ltac:(clear - Hhv; cbn; lia))).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
  Qed.
End Core.

Section Arm.
  Hypothesis ITABLE : itable_run6p.
  (* [comment removed for export] *)
  Hypothesis IFAST : inflate_fast_spec6p.
  Hypothesis FFOK : ffok_stmt.
  Hypothesis FASTOK : fastok_stmt.
  Hypothesis GFOB : gfast_ob_stmt.
  Hypothesis FFRAME : fframe_stmt.
  Hypothesis CLPINV : InflA_Cl1p.InflA_Codelens5.cl_pinv_stmt.
  Hypothesis CBC : InflA_Cl3p.InflA_Codelens10.cb_c_stmt.   (* P2-A (J6U's E9p): Cl3p's codelens_core takes CBC *)
  Hypothesis LL1C : InflA_ClSp.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : InflA_ClSp.InflA_LenlensS.ll2c_stmt.
  Theorem arm_LENLENS_sim : arm_stmt LENLENS.
  Proof. intros v w R M C Hmode HE HP. exact (arm_LENLENS_sim0 v C ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC LL1C LL2C w R M Hmode HE HP). Qed.
  (* [comment removed for export] *)
  Theorem lenlens_core_ok : forall v, ictx v -> lenlens_core_stmt v.
  Proof. intros v C. unfold lenlens_core_stmt. exact (lenlens_core v C ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC LL1C LL2C). Qed.
End Arm.
End FXG.
End InflA_Lenlens4.
Export InflA_Lenlens4.

