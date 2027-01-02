(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvDec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvArms5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Cl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCov.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvTbl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Match2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Dist3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflMem2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Ll () := KReplay.lz_vm "#&k<I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t4y5icall!t+}regs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C!wZx7is_mode!t+zLENLENS!t+l:!t+&Inv4RINV!t#\4D17b3J6U8InflCtx65cv_NI!swsO!vwy6ir_ret!|+>Z01!yb9or00!s^@2!sD@3!uGl;!x:,C5pinvc!wCrWN!swn7cv_TOT0K!x>x2iw01!yAy9iset!~B~!t-%hav!t-z8CODE!#3Ko!u52rset_retI!yCm4LMEM!#7Y]!sx6RETC!svn2LXC=!sthA_Ll>!s/&enlens33FXG4SegT4BREG!#4573and00C8!xA[PropExec4getrK!#=-C!#>C,!tS-4True01C9!tTZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!#54qsp!swn9INF_FRAME!zrocv_S!ulrZP!swrR!}\o5LVARS!#CJ9x00I!{V[6CatSim6msteps!#3`cD6U6Segs6u8s6u_segs!}AfmkstC!}A@7Z_to_bv!u5l7s6u_rom!x2n8arm_postC;!#5vz7llB_res!u+ocv_flush!#;lx7ir!#=y$!#57;add!}PrP!#Lay6ir_put!vG~old!t+}bits!w0rI!#Pk{r_next!t}n6ic_ret!#4\[5Hoare6ret_ok!#4[@4BvWf!w0oic_sp!|P<2le!~noIMG6_TO!#;un;INF_SCRATCH!u=>t!#3'<po!#AY<6modulo!w7r!#>no4ic!#@_pic!}2_!sw9P!swsWB!#3uq!swp8ic!#;?a!sz57ic_TOT0!turhook!#7arfa!sws!#5In6cv_opq!sxn9ic_nofastI!#O8<!x#o6ic_o_Z!sxooffimg!trtS!sxtI!sxtP!sxtW!~Vrd_fZ!#Ug^6SymAux3sep!thuS!syuI!syuP!syu!xTuZ!vjuZ!vjuZO!syu!vjuS!uouS!y[uS!uouI!ttuI!ttuP!syssp47!syn9ic_Sbelow!s{n6lm_ro!#W:jRod6:rod6_clear!tvn5lm_s!#uPe3IS6;is6_scalarsK!#:bZ3J6S8ISLayout7is_ptrs!#tK~t_hea!#Y#y3w_!#H@rh!#]~n7lm_lens!#?X_MemRel5cellsK!$,V:3nat!#}q-!sE7!xSm6ZIface7arr_ge!#_R{s!v[%!wVqwork!u#}!t+`!u#58lm_cod!#gr]!#|k@is!t,b!#7@8winC!#xe7not!#3p{_wind!#9[o5lm_in!wA{c_in!#hw{3w_c!xCro!tz~r!y+{c_outbuf!y+rz!|@o4izs6!torf!#@Sn7iframe6!#70qoutc!#;`e4cell!yVy6ir!{]`!#7w8leftc!u#y7ir!t,$!u$rmap_f!wqf6mapped!tlvZ!szvS!szvP!szvW!yb{s_wrap!t+y8is_w!#{3_!t,@4HEAD!t%y3B!t$^!x459live!$B_}8is_flags!#w^<op!xSz5ir!#Aw{6ic_msg!t'y;is_havedic!#6Jn5bk_o!#KD}bac!t+z5FLAGS!#IK78eq_ind_r!#Q4;4list01I4!z?&9micromega:ZM!s1';!zT%!u$$!$Xw=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!$Hv72eq!$Wt3!t\-bool!$Wz-!sF81!tZA=!tZ0C!yu<4fi!ts4!zz32K!{nM2!wRD5Psatz06!sOK4!xo>3Pol!xmF!sp&!u>O1!}f@2!{JF8!zwE2!zwI1!wf<!$e[&2!#;q;=pow_lt_mono_r!t>I5!st<>pow_pos_nonneg!sN<:pow!sJ&!vf@3!vBE7!zz+5Lists4List2In!|M=prod!|M?!sF$1!#;km;saved_slots!$<q@;bv_unsigned!#:976!#:9$!$+z75False!$k7>!$lI+0!t+89!sh$_!~P$!w>C3!yi=mod!xs$bound!$Vki6zw_mod!$<<<eq_dec!v726Specif7sum!#63$!$rGx4ares!vr4!yi-negb!#F+<eqbK!tf~!#oq{cset!#F0o!#kL%LMSG_invalid_code_lengths_s!#kam!$kU&Arms<arm_!$eN~te7ivar_16!#3~+!#4^$7ListDef6Forall02I!$1CaEx28sidecond00C!stgc_denot!sr_9!sr%Tac3mkE!|8<3app!t5i6NoVals!ssi2F0!usjF0'K!xOo1K!%#C?5Instr;branch_!sX&!#78h4e!#@1$!sto1!v:p5!$i_jed!#aae<cell_read_a!$PA=mul!#;'<of_n!sc>9mod_small!#IG5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#S}8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#D{;3nat!$r5f3rdn!#I<C1!%2g:?!s<26BvBase=bytes_le_to_Z!#9oB1!#8ye9scs!#8zn=!tj%_o!zh$!#S273a!#5&s3!u3i7pins_okI!tjo!#Z;69SatDivModCZ_mod!#Mp%!#Mw<!#QA2!#M}E4!}i,7!|%&?Relation!#3[+flexivity!sTEBPreOrder_R!s]&!$k3<;le_preorder!}A<:comparison!#OD=!sL/2!#8njvv!yHi8vb_go!#@Dk8f!sup7rg!su$!#Ewe6regi!wn$!srm1!#^OA2!#56e7fla!$jg$!#8^:s!#RP`!uJ'sok!t5@fst!#8[J>Riscv!sE+8store_ok!y'i>symex_!s{'!#W?2Peano2le00!~;34Znat5Nat2Z6inj_le!#<xA7!#@B%!#AT<to_na!#9pi8!{S&!|Jj;!vE&oun!#~ke;InflArmLib63ilS!tri4RVal!}Gf9sym!%N5%1!#32fsentry!#32h!sr&!tfg!u]-!#Slf3run!z&j!uZ$!ti%!#3H;6!#YI$!#5jfregs!#3Va!we+_reg!}%j6reg_i!vrj7chang!#On`!st-sr_pi!$Lta!st%5sr_i!#9iginv!x4i4s_pc!snf9mem!#Jkd!vF+_log!#Ng[7CatExec6wbytes!#NGRZ_to_le_!sc$!%Ww=N00!#m7@5bv_eq!#98pCLMEM!#=X%fscratch!t0q9!t0$!~9$!#gQq3ar!$GPy:ic_next!$1e{;ic_avail!t0~!u9&!$Ko{<!u:+!t1|;ic_tota!vE}<!t0+!u;|8ic_adler!u8}data_type!$,$8or!#zqf!~3/A!#3=,!$eZ$!#VhE!$MHe4IS6h>is6_upd_mode_!#4]e3IS68is6_SIZ!#n]<2i!$f6l4Prog3blk!#z2x7codeptr0!%_hy!%po11!xGshav!xGh!zq/:RETC_other!t#w!{r$!t#q8LX_step!$=9F7!#3cx4SYN!%_0n8fl_guar!$,:E6!uHy6LENEXT!vMzDIST!$DE;tra!#Img6s!$m~`!w]1Dec65LFIXc!%Tr|5HREGc!$@=9x01C!%[1a<!%[1$!w$&!};p?!%X0&_rebas!~Af<!t+-b>!t,+cha!#@s]!$9/7me_block!$VTy;is_self_bl!$M~y=!$o-'!t2`!xG8<MFRAME!#7_v;!t%&refl!#Bp;2!xZn6!t?%!$>4;sym!$t08iff!#qd49Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subr!#rg&!#8N&4Bool!s'$=negb_true!#fh?7eqb_neq!$+\o3C<!#5Rz3FXG4ilCB!yzq9le8_mod64!s~q>!#IP,!$=5^!#6K8!$>5'_fact!#7Qq6disp6u!#@=npc6_di!%sDkRod67arm6_p!&'FoENTRY!unoLREG_ar!%mAn4LFIX!#<+q@!#;&,!$g[$!$5q;leb!#@nm!tT%_Table12JE!t%}S!uI<8leb_sp!$K~3!#Qh+8BoolSpec!%U;f!|x/4famA!$>{S5!tSq:bmod_rang!#=Uq:h!t#{w!t#,!#:\]!$,T,3vf1!z:{4ilTB!#NfD5!tN{5EREG!%yO|1=l!s/%!#:%a!#a2As_nc!&Cy|!$qO%!t+l!%?q-le!#eJl!&Dy-C!&Dy^!t#3;!t#&Arms;arm_!&G'b!yM+4IS6h;is6!x/%_!$FA+!#7/%:!s,%_dec;Z_lt_le_dec!#5mS6!#ER{4!#ER%L4!$@qo<!stp!tjq9!#C0m8A6_ORDER!#7Si6szwrap!#[HbAux>!sp%32!$No%3!#y,$7tactics<f_equal_help!#6?|5L1REG!t-}8ll1_loo!u9~6l1pos!$aNx>!#9V&while1!#lXx2iw00!v>}4FREG!&F:{!#4N$Core<!vJ'tai!$Wi<7le!$U:$!ufd9!tV%ClS!t`1S8ll_aft!#wSz!%Za$lens!u:~5fillo!t/~?!#<W,_run!wV~8ll2_fill!$oK~2!u7~A!vJ/leave!u@~03!wQ~8ll1_done".
Module InflA_Lenlens1.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvTab.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InftreesCoverage.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItCovIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvCov.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvTbl.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflMem2.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
    ltac2:(KReplay.run1z (kr_t_InflA_Ll ()) [] "#BY`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5g0000S10g001VS11g0034S12g004Rg005>S13g005\S14g006AS15g006fS16O1O1S17O1S18g007KS19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g007nS1BQ!sv&;!sd%CO1pB1!u#$Dg008PS1Eg008nS1FQ!s1$9HS1Gf5O1g00:fS1HO3g00<DS1Ig00=]S1Jp,1v!sF$>nS1K!s4%f4O3Q!sj'@?S1L!sj&A\S1M!sj$B:S1N!sJ%f3Q1MO3S1OQ!s9,g00BTS1P!ua%3!s=-C2S1Q!s=&O2O2!sA&4!sk&Rg00CPS1SQ!tj'Q!te'g00DkS1T!s4+F<S1U!s4+GOS1Vg00HjS1Wg00JJS1Xf:Q1MO2g00KjS1YO2f9g00MIS1Zf8!sA$O3O5!ve%g00NiS1[p,1vQ1Vf:f9f8O3f6!uh$P;S1\!sA';f:f9O3f7!sA$QKS1]!sA'<f;f:O3!tB$RYf=!s7$8f:O5g00TAS1^!uh$@g00T\S1_f;g00UcS1`Q18Q1P!y6/ag00VFS1bO3S1c!sy$VbS1dg00WlS1eg00XIS1f!uz+YZS1gO2S1hO1S1iO3Q!t='Q1_f;Q!t3,!z4$jQ!t%%kO2Q!s|$ZoS1l!st%O1S1m!sg>5Q14Q!{$%nO1S1oO1S1p!sw&q!sw'\?S1r!sw,s!sw>4!um+t!sl&uO2Q1_g00]PS1v!x|'uO2S1w!so>!tb$x!sj&y!sj$Q!se,yO2S1z!se$g00^aS1{!x%'>f=f<O3f;!zo&!uj7!~=$|O1S1}!t0&~!ub$f9!{7'!s$%g00`2S20Q1AQ1AQ20Q1DQ1D!s/$E!s%$^g00`LS21g00aUS22g00bgS23p,2fxf?g00cnS24Q1?!tK'!w:%5!s%=4!s%$;O1S25O1!vl$2!vs$!s1%7!s1'!s7'8O2S29f>g00dTS2:O5Q!tN'2Q!tI$f0O2S2;f1Q2:O5S2<!{X$eeS2=!vU'BfAf@O3S2>!so$g9S2?g00h[S2@!#3W%!sI$f=O5f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f0!wU,=Q1cO2Q!{B4>Q!{+%m!s>5!zK$s!s>5!yu$w!s>5!yI$!y8%Q!y3,Af@f?O3f>!y3/>Q!xm'<!xm1!sz0?!tj:?!tj:?!tj:?!tj82>f?!tb/?!tb+=!tb/Q!zJ@Q21Q22!xk+CQ29fB!xa$Q2<O3Q!x\,FfEfDO3S2AfBQ2?Q!xR+!s?$fA!xR/!xK'!xE'!x?7A!v;:B!v;:B!v;:B!x#;EfDfCO3fB!vC/B!vC+@!vC0!sx/C!tP:C!tP:C!we9AfC!tH/C!tH+A!tH,!wcPGQ29fF!wc8JfIfHO3S2BfF!wc0!s?$fE!wcSE!uy:F!uy:F!wK;IfHfGO3fF!v%/F!v%+D!v%-!sv/G!t6:G!w19BfG!t-/G!t-+E!#?T'!w/OKQ29fJ!w/8NfMfLO3S2CfJ!w/0!s?$fI!w/SI!u_:J!vo;MfLfKO3fJ!ug/J!ug+H!#B=+!st-K!vU9CfK!sl/K!sl+I!sl%!vSPOQ29fN!vS8RfQfPO3S2DfN!vS0!s?$fM!vSSM!#=d$2E!uH$S2F!vA1QfPfOO3fN!uS/N!uS+L!uS&!v#-DfO!sR/O!sR+MO1O3!u}PSQ29fR!u}8VfUfTO3S2GfR!u}0!s?$fQ!u}K!u_+TfSfRO3fQ!u3/R!u3+PO1O3f1!u\+GfS!y|2T!#Be04!#@u$2HO1S2IO1S2J!#@z$2KO!#C^%ioS2LfUO1!#IT$!sr:nO1S2M!sb&N!sb'kMS2Og00kjS2Pp!#F9&m;S2Q!sx$2!sz@4!#@z,!#D^$2RO1S2SO1S2TO1S2U!t?&V!t?'nXS2W!t{D4!t~&XO1S2Y!sj&Z!sj&106S2[!sj,!sg7!tb$!t[%\O1S2]O1S2^!so&_!so$Q2Og011TS2`!uo'12eS2a!uo,!#8_UXQ29fW!z&8[fZfYO3fW!z#0!s<$fV!|~SVQ!xo&Q2LfW!vm6WQ!xT&Q2OQ!xJ'Q2QfX!xE8WQ!wj&Q2W!sI$!sG6!wG%Q2[!sG,!sD-!vt+Q!vo'Q2a!t<,!#9H5X!tq;Y!tq8X!tq/Y!tq6X!tq/Y!tq3X!tq;Y!tq/!x[P\Q29f[!x[8_f^f]O3f[!x[0!s<$fZ!x[SZ!vG;[!vG8[!vG/\!vG6[!vG/\!vG3[!vG;\!vG0!sw/\!t@/]!t@6\!t@/]!t@3\!t@;]!t@,!w_P`Q29f_!w_8cfbfaO3f_!w_0!s<$f^!w_S^!un/_!un6_!un/`!un3_!un;`!un-!su/`!su/a!su3`!su;a!y=+!vcOdQ29fc!vc8gfffeO3fc!vc0!s<$fb!vcSb!uK/c!uK3c!uK;d!uK'g014Cp,1vp,1CO2g015U!#Vf0!#8e'6O1Q1bg016[S2b!s<-O2dO3S2cO2O1g017>!sv,Q1^g018OS2!tQ%Og018kQ1g!t9$:?S2eO2Q!#[?&!sV';VS2f!s<+g01<2S2gQ1a!#=o,!s%+!#<&%hO1S2iO1S2jO1S2kO1S2lO2S2mO!#`%%g01<OS2n!t#+!st$<O1S2oO2S2p!#`H$2qO2S2r!to$<o!uA0Q2fQ1MQ!#[O'2S2s!s=&2O!s=+!#X3,!s%$!ti%tO1S2uO1S2vO1S2wO1S2xO2S2yQ!tq,Q2n!sm-jO2S2z!td&{O2S2|O2S2}g01>@!tg8l!tg,~!tg-l!tg7!#?f&2w!v_$30!yS$!s$$S31O2S32!th3!sn'!vN$3!#d]%34O2S35O2S36g01?P!th7!z:'O2S37!th,!zQ+!#dR&O!tB%S38!sK$dQ1x!sB-S39!sv$!#e#&!y&+!xb$3:O2S3;O2S3<O2O2S3=O2S3>g01@a!tc8P!t#,?!tc-!#8r&!#f-&!tc+@!tc'M!sB-S3A!sv$!s7&Q!tP%BO2S3CO2S3DO2S3Eg01B2!tS2dQ1Mg01CCS3F!st,G!tX,!s='Q!#gR&!tX&Q1N!#50&E!sB+!wT&H!s=&!sb,M!#5`'!y>+!su-d!sg,!vm%2JO2S3I!#:E&!sX%!to,!x},!t0+!x}%J!t8&!s$%S3KO2S3Lg01DT!un6!#5O'O2S3MQ2d!s7+!x>$RO1S3NO2S3OO2S3Pg01Eh!sm7!#jV&O2!tx$U!uA01PQ1>O1S3QO2S3R!tf%Sg01G;!sr1!wT-HOS3!v=-fQ!s4'Q!sg%!sU2I`S3!tQ0!s4'!sU-!sR'K1S3V!sR0V!sR0O2O2g01L!#760MXS3Wg01N4!s=0OFS3X!#33+2x!s<$PX!uO-3X!}i,31!sF$Qj!sF-!x{&!|m-YQ3X!}K7!#mn&1S<!sf5!{p-Z!sf$!|N5!sf+TN!tn1!{H6g01U`!ua0W3S3[Q1eQ1hQ2eO2S3\Q2OQ1g!s4&]!u}04g01X:!t5/[Q3\Q3]!v'04g01YM!sL/Y!sO,!ux54!u8+Z!tj-Q3Z!s[-!um4!s[,\3!t^7!us54g01]F!sR1!uR-!u84^Y!sR=!u;6g01_l!sX>!u85g01a?!sX=!u89bRp!vv3!u/-!v|@cep!v|3!sa0!w&>e8!tv2!s^-!tv9fK!sX1!tg4!v0:g^p!uV3!sa5!tA6!ty+i1p!u\3!t84!sg@jD!sg-2d!#@`+!#A\-2I!#=b$^O2S3_!|X$kW!s^132Q3\!s@$l!vL$Q1Vp+01Ip+01Hp+01GO3p+01Ef}!up$n>!s4$O1g01oTS3`!s[-J!s`,O3S3ap+01Ff~O4g020eS3b!s7$!w]+g0227!yc,!#;H-cg023GS3dg024gS3eQ3a!sW$6AS3!#DY'!t#$7R!tP-K!tU,O3S3g!u7$p+01@!sR$8eS3hQ22!s=$!#AN?|O1S3i!v\%j!s,%kO2S3lQ1ag029nS3mQ3mg02:MS3n!sH%o!#C~215!sp$O1S3pO1S3qO1S3r!s7%sg02:lS3tQ1Eg02<DS3uQ3eQ3gO1!uS$7g02=b!uS-L!uX,O3S3vp!wi'AO4Q!uN+H!#CvA2T!#Cl+!w3%wQ1aQ!u36oO1S3xO1S3yO1S3z!u-%{Q!u%'?5S3|!u%$v!u%-@S!u%-M!u-,O3S3}p!y7'B!u%/I!#EyB4Q!wR%!u-1~Q1xQ!wM$Q3oO1S40O1S4!sg/4!up1HO1S42!so1S43!uG+AgS44!uG$}!uG-CF!uG-N!uL,!{~%!z'$C!yt$DXS45Q3!t4$6!uT,K!}~-!#MZ%3mQ3n!~6-!tP+E1S47Q3e!t<&O!tA,O3S48!td'!~d'2FQ!tj$48p!y1'D!vw/K!#4D,!tI3J!tI2GbS49g02IAS4:Q!t:,g02J[!ux-P!tg,O3S4;p!xP'E!tH/L!#4},!tH22Qg02KmS4<Q4;O1!tQ-MGS4=Q4:!s>&!tL&Ng!tL-Q!tQ,O3S4>p!wU'F!wI$P!#8P$+01M!sn$>!#R?$2QH!sj-R!so,!x2%!w$$G!sg$RYS4?!sj'NO2g02S!#5n-S!sg,O3S4@p!v''H!se$U?S4A!uy&O!{<$h!zM,!z9'S4BO2!zw'!s%$4!s<$CO1S4DO1S4EO1S4Fg02VGS4GQ4<Q4@!sb$5g02Wd!t^-T!tc,O3S4!~m$!v=$IO4Q!tY+P!tY&2xO2Q!t#$Y8S4I!t#$H!t#+ZV!t#-U!t+,!vC%!vO$J!u\$[jS4!{^$Q!#@U$!w%$]4!sd-!si-!sd%!vQ$KO4Q!s_%R!#C6/3g02^!wh/W!sj,!se%!uX$L!se+S!#A=/3g02_\!se-X!sj,!se%!u>$M!se+T!#=l53g02a0!sk-Y!sp,!sk%!uE$NO4Q46!sn&V!#=853!}R%!sR$Q1!td/Z!s|,!sw%!tk&NQ!$60'p+01[!sR,!#Nt'N!s%'!#Wk$2bDS4!~L$\!|n&7O1S4L!#[>%EQ!sC16!#^H0!sE0MO3S4MQ2dQ1jg02cbS4N!sC&O2S4O!#L/$N!s_5aO3!s>8t!s>93N!tk92hO1S4P!#PD&S4Q!#Mv'!#R@-!tc+!u$$!t/,!#=s$\O1g02eAS4R!t4+!s@/f\S4SO3O2S4T!t,%4OQ2d!s|-2J!tN%Q1NQ3H!#Np&!#4g%!v0-!#Sw2!#BK$!sG-!#ko,g02h6S4U!tY,O1!uN'!x6&iKS4V!uP4!uk+!sA,!$>d&S4W!u5$T!sI'!t%$ZO1Q4I!s0&!#h,&!so$4WQ4M!ui&Q!uM%g02jjS4XQ3;O1S4Y!t5,!#O6$!tD,3;!#QI&O!#i#,Eg02kGS4Z!tH'!#I:'!#f9$!vY$4YQ!#8c$Z!s}'!s5+!s}&!sR,!uS&g02lcS4!{e$[!s\%dQ!s5+!#FO&\O1S4!s'$]!sl+!vn,n@S4^!vn1!vE%!s;,!{v0g02obS4_!yD/313S4`p!x`3!sG-2QS4!{e6]!{}:]!{}:]!{}7]O1Q!{u,!#3R$!wL/O!#prQ!sz$Q29!u4$!#hZ6p+01!ud$_p+01^!#4A$\!#hf-!sH2p!wW$!#hrI!#4g/!uY&^O1Q!#4Z3^!#4Z@^!x>'2dQ1j!}#&^!}#$!#4O5^!wP:^!wP:^!wP7^!wP0!#4D=_!#4D9_O1Q!#4?3!s;$!#4:%bO!#[b'j!sr,!{_&!t%+!#4IE_!#4IB_!#4I1Q!#4D'_!#4D2!~^&_!#4?<_!#4?0c!sv$b!sI'!s|$]!#4?']!#4?2c!w'0!t5'!~$1!sC/!x56_!x5:_!x57_!x50Q!#4M'!uB+!#5L-_!#5L<Q!#5G$!~'$!#5G>]!#5G0]!#5G<!#53%^!#5B0!z5$!#523!#4p%_!#5,6_!|I5!#5$'!ut$`p!y:3!sB,!v}6`!w=:`!w=:`!w=7`!w=0S4d!#4y9!|c;`!|c:`!|c7`!|c-e!|c5`!|c1`!|cI`!|cC`!|c<`!|c:`!|c=`!|c1f!sv$e!sI'!s|$^!|c+^!|c3f!wo5!|c+4dQ!{[2`!{[1`!{[D^!{[C^!{[1^!{[D_!{[1_!{[?`!{[7`!{[>`!{[+`!{[4`!{[:a!{[:a!{[:a!{[7aO!#=SB!#=QRa!#=Q%`!#=Q:dp+01cp+01b!#=Q$`!#=Q2!sH-p!w1$!#=QI!}L7b!}L:b!}L7b!}L+!}I5b!}I1b!}IIb!}ICb!}I<c!}I:c!}I=c!}I1g!sd0!s|+!un5c!un+!su'!s=$a!}u+a!}u3g!y\0cO!#;Z=c!zf:c!zf:c!zf7cO!#;Z>c!~}1c!~}Da!~}Ca!~}1a!~}Db!~}1b!~}?c!~}7c!~}>c!~}+c!~}4c!~}:d!w=:d!w=:d!w=7d!w=0S4h!#3$7!zt/d!zt:d!zt=d!zt1i!zt6d!zt7d!zt9b!zt+b!zt3i!v$5!#9k+h!yl3d!yl1d!ylDb!ylCb!yl1b!ylDc!yl1c!yl?d!yl7d!yl>d!yl+d!yl4d!yl:e!yl:e!yl:e!yl7eO!#9k@!#9iRe!#9i%d!#9i:hp+01gp+01f!#9i$d!#9i2!sH-p!w/$!#9iH!{]+f!{]:g!{]=g!{]1j!{]6g!{]7g!{]9e!{]+e!{]3j!wD0gO!#7S=g!xN:g!xN:g!xN7gO!#7S>g!|e1g!|eDe!|eCe!|e1e!|eDf!|e1f!|e?g!|e7g!|e>g!|e+g!|e4g!|e:h!w=:h!w=:h!w=7h!w=0S4k!|h6!z`5h!z`=h!z`1l!z`6h!z`7h!z`9f!z`+f!z`3l!ul5!#7?+k!yX3h!yX1h!yXDf!yXCf!yX1f!yXDg!yX1g!yX?h!yX7h!yX>h!yX+h!yX4h!yX:i!yX:i!yX:i!yX7iO!#7?>!#7=Ri!#7=%h!#7=:lp+01kp+01j!#7=$h!#7=2!sH-p!w,$!#`SL!{--j!{I=j!{I1m!{I6j!{I7j!{I9h!{I+h!{I3m!w00jO!#7'=j!x::j!x::j!x:7jO!#7'>j!|Q1j!|QDi!|QCi!|Q1i!|QDj!|Q1j!|Q?k!|Q7k!|Q>k!|Q+k!|Q4k!|Q:l!w=:l!w=:l!w=7l!|QA!vt2j!vtCj!vt1j!vtDk!vt1k!vt?l!vt7l!vt>l!vt+l!vt4l!vt:m!vt:m!vt:m!vt7m!vt>!#4ERm!#4E%l!#4E920p+01op+01n!#4E$l!#4E1!sH/p!w'$!$WfL!xh'l!xhCm!xh1m!xhDn!xh1n!xh?o!xh7o!xh>o!xh+o!xh4o!xh920!xh9!s>%t!s>9!xh3!s;$!xh<!vT5n!vT1n!vTDo!vT1o!vT>!u/%!vT2!s;%!vT9!u3%`!s0&!vT1!sB%!v<61!vT:1!vT:1!vT71!vT<!|<R21!|<%20!|<;4p+023p+022!|<$20!|<3!sH-!w%%!#`]K!xH-!v`&!xH'!yC%!xH?22!xH022!xH?3!xH73!xH>3!xH+3!xH43!xH:4!xH:4!xH:4!xH74!xH=!u~:3!u~13!u~?4!u~74!u~>4!u~+4!u~44!u~:5!u~:5!u~:5!u~75!u~:!{FS5!{F&4!{F;8p+027p+026!{F%4!{F3!sH-p!w#$!{FO!wr15!wr15!wr?7!wr77!wr>7!wr+7!wr47!wr:8!wr:8!wr:8!wr78!wr;!uK58!uK78!uK>8!uK+8!uK48!uK:9!uK:9!uK:9!uK79!uK8!z=S9!z=&8!z=;<p+02;p+02:!z=%8!z=3!sH-p!x8$!#M:R!w&$:!w?7:!w?>;!w?+;!w?4;!w?:<!w?:<!w?:<!w?7<!w?9!tj/<!tj+<!tj4<!tj:=!tj:=!tj:=!tj7=!tj6!y%S=!y%&<!y%;@p+02?p+02>!y%%<!y%3!sH-p!wU$!#cTI!v^'>!v^+>!v^4?!v^:@!v^:@!v^:@!v^7@!v^0S4n!va&1!$6T5!sS%L!sh6!zq2!sE4M!$6T02@O!$6T&4n!#7=&M!sW&A!#78'!s5'Q4PO2O2fQ!ta6A!ta7A!taAA!ta7!tE$S4o!#5}$!t64B!t67B!t6AB!t67B!uq%!ul3C!ul1C!ul+S4p!#3B/!sE,!t\3C!t\3!sZ1D!sZ7D!sZ/!tb3E!tb1E!tb-q!#Ms+!sB,LO3g033mS4r!s@$LQ!}#&dQ1Mf0O2S4sQ2df0!sm&i231z!{t$3S4tg034KS4ug034kS4vO1g035WS4wQ!s3&67S4xQ!$aN$36US4y!s3'73S4zg037WS4{!s;'8BS4|g038aS4}Q4}g039AS4~g039aS50Q!sQ&Q4|Q!sG$Q!sB$:ES51Q1Eg03;0S52!u;$MO2S53g03;SS54Q!s<%4LO2S55O4g03<:S56O7Q!s}9Q!sx$Q55Q!sc,PO2S57O4Q56O7O7g03<Z!sb,~O2S58g03=<f0f2g03=nS59g03>HS5:g03>hS5;O2S5<Q1FQ!s9$?Hf0f2O2Q5;O3dg03@4!u4%f1O3O4S5=i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!y$-L!xy&L!}D'0i277__arith!sT$7!xz&FO1f0O6i283Xw1!xN$8f0O1!yG4!z7,!yG%!s6&Q4tQ4u!xc$Q!xk&Q!xf&Q!xa&Q4z!w,9!wD@3!wD,!tI'2S5>!wI&!scB>!sc$!wv,Q58Q5=!vf%!vZ%!vQ3!t2+!s6$!uR'!v[&!vP7!vI,n20010!s#$211000!s'$i291H!sK$9!vn%^!~^5!#3u2C!u[%?!#4L4D!sU7D!sU%@Q!~@4F!sU7G!uU$!x+&M!x#~54Q53!woI3!wo0S5A!wrH!~?$B!{S'!}R$C!wn4HO1f1O6i2:2_!wO%:!wz&1f0O2!w|-12!s/&!wu,!xB9!x=/!#:x4!#=u6!s>$t!s>9!#=u3!#<+%!#hb'!#:s4!t17B!t1:B!t17B!t1-Q!#:K$!zS3a!~A,a!~<~!~<,aO2S5D!yFID!~7U!t,$E!s4$a!~09D!~03!#=X6!w%7C!w%7C!w%/!#=m5!so7D!so7D!so+Q!#=Y7!so$!wp&t!wp~!wp,tO2S5F!wpIF!wpUt!#6|%t!#6wI!vd3E!vd7E!vd,!sU2F!sU7F!sU&!#B=2G!#B=0GO!#8l+!sf0G!s{'!w_%3N!w_~!w_+3NO2S5G!w_IG!w_T3N!uq%3N!w_9H!w_5!v02!vp$!#E?%P!v0_A!uSB7!uSN5C!x>$P!uKJ!#8aB!sFy!zF3@!zF1@!zF+Q!#[t%!#>v'!#M?&!#W^%!{b'!#Q]$AO!#}L4!s;%!$Hn,4o!t7$!so+2JO2S5H!#5/&!$Hb8!#Oy%!s~&!$Hb5!sG%!t4,!uT&!#N-+!tC,B!$I|'fN!uS6C!uS:C!uS7C!uS25?!t6,C!$K41!t62D!t6:D!t67D!t63@!t6,D!t6+!v^>E!v^CE!v^=F!v^1F!t>+!#V#$!$O+%!uQ-E!uQ:E!uQ7E!uQ2!so/F!so:F!so7F!so+!u~>G!u~CG!u~=H!u~1H!u~6!u2-H!u2:I!u27I!u2GJ!u2CJ!u2/Eg03@SS5IQ4vg03A3S5Jg03A_S5K!sD%BH!s-%C1!sx$!$0`%2g03CRS5LQ1E!%&'&O2O3Q!s8&nO2S5MO3g03D;S5NO2S5O!#6y&O3S5PQ!#T^+DgS5QQ1Ef1O2S5RQ!#T^+EES5S!#:?Sg03EiS5T!u#$6O2S5Ug03FLS5V!#J<+S5Wg03G3S5XQ4}O!#;P_U!sz+Y!sVBU!#<$+!y+$!s^'ZO7S5[O8!#9':i2;4__x!#S+$;!uO$FQ1Ef0!yT$S5\!zE+!vc%]Q2df!z8'S5^!z;%pB112;f0!xx&LO1f3O2!#9r$i2<3_H!#8c$<!#Kz$i2=1E!s1$=!#L#F!tQ'j!#3T/!{p+E!#40FF!z|CF!z|0!#=c3!yT,Q!yO:!xUX!#EZ$jO2S5_!x`0Q5ZO7Q!yY'!x0?!x$-!vE&f0!v=$f0!v5'!wm:HO1f2!wm'!w`%!w[&!#=qB!w{<!#4c2!#<#$5HO2p+02;Q1I!%6R+!%,l&p+02@!#iM&!sG;A!#F=-2ap!#<G'!s;,L!s;0!xY%2O!sS,!sH1!$0W/!sh&Q!s}64I!s}:!sS'!sH1K!s}/!#77%Z!sP'!$1t7!sd'!$>N$!#>m,!s5'!%P-,!tg,e!sF-!tO/!u:2!uR,[!sJ-f!s5,Q3Q!#9c02W!sO1!s5'!%XD&!sn,!s$9!#obRE!#ob%D!#ob:Hp+02!#<Q%3!sP&!#ob0!sH-p+02C!#obI!yb/D!yb7E!yb:E!yb+E!ybBE!yb7E!yb:E!x9+E!ybBE!yb@E!yb+E!yb1E!ybB!tO3!u:2!yb2E!yb1E!yb<E!yb1E!yb2E!yb>!wW2F!wW:F!wW+F!wWBF!wW7F!wW:F!v-+F!wWBF!wW@F!wW+F!wW1F!wWB!tO3!u:2!wW2F!wW1F!wW<F!wW1F!wW2F!wW;!~9SI!~9&H!~9;!wy$Kp+02J!~9%H!~93!sH-p+02G!~9Q!sd$H!yK:I!yK+I!yKBI!yK7I!yK:I!wz+I!yKBI!yK@I!yK+I!yK1I!yKB!tO3!u:2!yK2I!yK1I!yK<I!yK1I!yK2I!yK<!w@5J!w@+J!w@BJ!w@7J!w@:J!uo+J!w@BJ!w@@J!w@+J!w@1J!w@B!tO3!u:2!w@2J!w@1J!w@<J!w@1J!w@2J!w@9!}cSM!}c&L!}c;Pp+02Op+02N!}c%L!}c3!sH-p+02K!$LRO!y4+L!y4+L!y4BM!y47M!y4:M!wc+M!y4BM!y4@M!y4+M!y41M!y4B!tO3!u:2!y42M!y41M!y4<M!y41M!y42M!y4:!vi2N!vi7N!vi:N!u@+N!viBN!vi@N!vi+N!vi1N!viB!tO3!u:2!vi2N!vi1N!vi<N!vi1N!vi2N!vi7!|uSQ!|u&P!|u;Tp+02Sp+02R!|u%P!|u3!sH-p+02O!#;ZP!vI$P!x]7Q!x]:Q!w4+Q!x]BQ!x]@Q!x]+Q!x]1Q!x]B!tO3!te+!x]8Q!x]1Q!x]<Q!x]1Q!x]2Q!x]8!vR2R!vR:R!u%+R!vRBR!vR@R!vR+R!vR1R!vRB!tO3!te+!vR8R!vR1R!vR<R!vR1R!vR2R!vR5!|/SU!|/&T!|/;Xp+0!tL%!%[a$2T!|/3!sH-p+02S!|/P!vS%T!xF:U!vu+U!xFBU!xF@U!xF+U!xF1U!xFB!tO3!te+!xF8U!xF1U!xF<U!xF1U!xF2U!xF6!v;5V!tj+V!v;BV!v;@V!v;+V!v;1V!v;B!tO3!te+!v;8V!v;1V!v;<V!v;1V!v;2V!v;3!{YSY!{Y&X!{Y;\p+0!t:%Z!{Y%X!{Y3!sH-p+02W!#BYS!vH$X!v^+X!x/BY!x/@Y!x/+Y!x/1Y!x/BY!tO+Y!x/-Y!x/:Y!x/1Y!x/<Y!x/1Y!x/2Y!x/4!ud2Z!ud@Z!ud+Z!ud1Z!udB!%bp'!s_'Q!s2,!ud5Z!ud1Z!ud<Z!ud1Z!ud2Z!ud1!zkS!%^f%2!%^f:2`p+02_p+02!%^f$2!%^f2!sH/p+02[!$orT2\!wX@]!wX+]!wX1]!wXB!%Z1'!s_'Q!s2,!wX5]!wX1]!wX<]!wX1]!wX2]!wX2!uD2^!uD+^!uD1^!uDB!%Rj'!s_'Q!s2,!uD5^!uD1^!uD<^!uD1^!uD2^!uD/!ytS!%O1%2!%O1:2dp+02cp+02!%O1$2!%O12!sH/p+02_!$mRP!vM$`!w8+`!w81`!w8B!%L,'2a!w8-a!w8:a!w81a!w8<a!w81a!w82a!w80!ta2!%Er'2b!ta-b!ta:b!ta1b!ta<b!ta1b!ta2b!ta,!xqS!%B9%2!%B9:2hp+02gp+02!%B9$2!%B92!sH/p+02c!#D/M!vU'd!vU+d!vU-d!vU:e!vU1e!vU<e!vU1e!vU2e!vU-!t45f!t41f!t4<f!t41f!t42f!t4'!waS!%6]%2!%6]:2lp+02kp+02!%6]$2!%6]2!sH/p+02g!$o`P!v$'h!v$1h!v$<i!v$1i!v$2i!v$'g03GU!s>,j!sw$!$=$C!$SwAg03H<S5`Q!$I@,!$<i92f!$$>'1a!$<f-!tP`!$AE-QO2S5a!tVD!vZ$!sS%b!tT'O5!w1,!v8%!vr&!vh-!%2c$3RO!$3U%g03HcS5c!sH3!&L:%aO2S5d!xB0l!sF-!t$/m!wj%!$$P'000Q5EQ3Wg03IKS5e!sQ,nO1f1O3pB0000i2>2Ha!yZ$>!sW%!t='g!sX0!t'0!sR$!u'$!uz%fQ5dQ5b!te&3RO2S5g!tY/S5h!t'&!tW%3Q!tP,!tJ%S5i!tM0!sk%j!tA/S5k!}+'EQ5IQ4vQ5JQ5K!s5$LQ1EQ4CO2S5l!s:10O2S5mQ5MO3O3Q5NO2!$4w+!$4t,IoS5n!s]$QQ1Ef2O2S5of1!s5&3O2S5pO4S5q!$-`B!$5HUQ!$5C%5!$]D'rQ5`Q!zG+S5s!$-c+!snF4!sn+tQ5`g03JMS5u!sG$DQ1?O3S5v!$Fg&8!t$,!$1$P!$6&E`Q5t!$Gw,!t6Y!}rFr!}g+s!t6-!u/a!v?'S5wO7S5xO8O8!$2}Bi2?4__x!#79$?i2@4__x3!s4$@!zy,2ff!~|%S5yQ2ff3!{S&z!$qJ&^Q5]!sL$f!$@10!zD%{!sZ&!#7p'5{Q5z!~Y1!$47-!s+$?!s+$@f0!~6/3!%1q%!s2'!#8M$30O1f5f6f7O6!$9R&A6__sat!#5@$Ai2B!s6%1!s6$Bi2C!s6%!$5;$Ci2D!s6%3!s6$D!s+$9!#9k2j!#9k0jO!&\g&p+01KQ!&A1'2i!#=}%E!$>Z$K0g03KGS5|!s9%O2g03KgS5}!s6%f1f0O4g03LGO3S5~!&?a'2mQ2OQ1e!&k80!&Hc$>O1S60O1S61O1S62O2S63f1O2S64Q4Fg03M^S65Q1?!&nM/24Q18f!#?r%S66!'Kz&i2E1o!w9$Ei2F1r!s1$FQ1^!t[,jQ2OQ63!tR-5Q!'DL$S67O1S68O1S69O2S6:Q4F!#>]'O5!sm;!u6%;O2S6<Q4FQ3l!sR=!tA,iO1S6=O!&L8&6>Q4FQ4XQ!&Lu24Q!&Q3$O2O1S6?!t%C2]!uA%@!s|%AQ4FQ1QQ!&Ma1!&le+kO1S6BO!&L~06CO1S6D!u=GSO1S6EO1S6F!u@'G!tB$!&N?-!'Ht4!s;$3x!tF1!tP/H!tK=3qO1S6IO2S6J!t9'4!t&1!s+$!uM%S6K!sz'L!s/'M!t'>yO1S6NO2S6O!t'$e!#Tx'Q1xO2S6P!sc=2vO1S6QO2S6R!yR$!&R1=!s%-4\!ux7SO2S6T!z5>FO1S6UO2S6V!tx&!zj'!$v9$6W!u]>p!wr%X!tu63rO1S6YO2S6Z!xq>=!sh%[!{Y$w!tv>E!sO%\!sO$~!sO:2oO2S6]!t]3!}?%^O5!t%6jO2S6_!u762!#<s$6`O5!#Kv&!s$5!#J|Ro!#J|%n!#J|932p+031!#7o$3!sP&!#J|/!sH/p+02m!#J|J!#BW$!#6O,oQ64Q4FQ!#5O+!#5J$!#5E5mQ!#4u?mQ!#4b9mQ!#4@$!#3x3mQ!#3[$!~}4mQ!~X%!}q4mQ!}^%!},4mQ!|r%!|a4mQ!|N%!{e4mQ!{R%!{A4mQ!{1%!zp4mQ!z`:mQ!zP:mQ!zE%!z41mQ!z%%!ykB!so/n!wAAn!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA;n!wA8n!wAF!~+R33!~+%32!~+;6p+035p+034!~+$32!~+3!sH-!~6$!%9JJ!uM&30!y5@31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5:31!y5731!y5G!sm/2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx;2!vx82!vxD!},S7!},&6!},;:p+03!sI$8!},%6!},3!sH-p+035!},S4!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl;5!xl85!xlE!sk/6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v];6!v]86!v]B!|IS;!|I&:!|I;>p+03=p+03<!|I%:!|I3!sH-p+039!|IS8!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ;9!xQ89!xQC!si/:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB;:!vB8:!vB@!{kS?!{k&>!{k;Bp+03Ap+03!$k:$3>!{k3!sH-p+03=!{kS<!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x6;=!x68=!x6A!sg/>!v#;>!v#;>!v#;>!v#;>!v#;>!v#;>!v#;>!v#;>!v#8>!v#>!{5SC!{5&B!{5;Fp+03Ep+03D!{5%B!{53!sH-p+03A!{5S@!ws;A!ws;A!ws;A!ws;A!ws;A!ws;A!ws;A!ws;A!ws8A!ws?!se/B!ud;B!ud;B!ud;B!ud;B!ud;B!ud;B!ud;B!ud8B!ud<!zWSG!zW&F!zW;Jp+03Ip+03H!zW%F!zW3!sH-p+03E!zWSD!wX;E!wX;E!wX;E!wX;E!wX;E!wX;E!wX;E!wX8E!wX=!sc/F!uI;F!uI;F!uI;F!uI;F!uI;F!uI;F!uI8F!uI:!yySK!yy&J!yy;Np+03Mp+03!';m$3J!yy3!sH-p+03I!yySH!w=;I!w=;I!w=;I!w=;I!w=;I!w=;I!w=8I!w=;!sa/J!u-;J!u-;J!u-;J!u-;J!u-;J!u-8J!u-8!yCSO!yC&N!yC;Rp+03Qp+03!'<~$3N!yC3!sH-p+03M!yCSL!vz;M!vz;M!vz;M!vz;M!vz;M!vz8M!vz9!s_/N!tk;N!tk;N!tk;N!tk;N!tk8N!tk6!xeSS!xe&R!xe;!s'$Up+03!'>b$3R!xe3!sH-p+03Q!xeSP!v_;Q!v_;Q!v_;Q!v_;Q!v_8Q!v_7!s]/R!tP;R!tP;R!tP;R!tP8R!tP4!x/SW!x/&V!x/;Zp+03Yp+03!'@_$3V!x/3!sH-p+03U!x/ST!vD;U!vD;U!vD;U!vD8U!vD5!s[/V!t5;V!t5;V!t58V!t52!wQS[!wQ&Z!wQ;^p+03]p+03\!wQ%Z!wQ3!sH-p+03Y!wQSX!v%;Y!v%;Y!v%8Y!v%3!sY/Z!sr;Z!sr8Z!sr0!vsS_!vs&^!vs;bp+03ap+03`!vs%^!vs3!sH-p+03]!vsS\!uf;]!uf8]!uf1!sW/^!sW8^!sW-!v=Sc!v=&b!v=;fp+03ep+03d!v=%b!v=3!sH-p+03a!v=S`!uK8a!uK/!%jo%HQ1EQ45!$_o$f0Q4RO3O!%O`$!%Uf'P!$5Y,5Q15Q6KO1S6a!$1$$b!$11&cQ1PQ!$5[$dO3g03NHS6eQ1EQ6c!vM%p-0f0g03NdS6fg03OAS6g!s;$Q3WQ6fQ6fi2G1pn0112G0003100!%Jo'S6hQ6f!sB$30003001012G!s'$i2H1e!u+$HQ1bQ6df0O6Q!t3%fS6iQ6ff0O2S6ji2I2H!$>Y$I!sW$9!uu+Q1H!uv&e!%XS$3f!wU%`O6!sK-!s@'!sR&!vh<S!vh46cQ6MO3Q!v46!ut$!v&&!s-+fQ!ui,!v,&!ug'0!sE%!sB=!vF9!vA-M!vA&Q6j!v+=S!v+/g!v+%a!v+5!&sS'1!{~'!$Lb4m!$LW/3oO2!$LT@Q!$L'E!%Z6@PES6kQ!$GK%tO3Q5V!$HL-!$IW@!$I@Ft!srKY!$I]f!$JY,S6lO7!$IZF!s+$?!s+$!$IJ,!$s%&!&0g$f1O3Q5{!$I+%2!$Hu'2df3f4O!$TV1!$H{=4I!xz'!$d~&!$_I$3gO1f~p+01Cp+01G!$Hx&Q!$H2+Q!|b&O2Q2d!s5,!$eo/g03Php+03dQ3RQ5fQ5hQ5iQ5k!$YHd!$MX,!$Y=;5g!$Y2&!$Jv$!$Jl$!$ng$!u<&n!tl'O2S6m!$JN$6m!+$\&4rQ1@Q1dp+03eO1!s3$!+8{%p+03hQ1~O2f0O3i2J1b!wz$Jp+03DQ1d!t&&e!sr%1S6ng03QO!sq&O6!sp0g!+Nt$6nO3g03R]!vk$Q!+o%$3S=S6o!xp%!s>+3S6pQ45Q6p!wH$!sF/g!sF&q!sF$qO1!#;TR!&dV%3!&dV:40p+03op+03!&dV$3l!&8F$S]S6r!|C$g03U:S6sg03UXS6tp+03k!uF$!sB$V5S6uQ4}Q56Q1VQ1W!s|$Q4S!uf$WRS6v!t1$g03Y2S6wO2Q1Z!t>$!so$O2S6xO3!vJ$Z_S6yg03\AS6z!#=$'!s|%Q1X!t#%1MO2Q1YO2S6{!t#$Q!sf%n!%^Z'0000!$@3H!w,'h!w,&|!&3~+1EQ1NQ5\!%kt'f0Q1!&@d+!s8'!&s|&O2O2S6}!s?&!%lW&!+uX5!%cq+!+1h'!uV/1!uV,!ue&!vJ$oQ!+u>0!z/0n!+U}&Q2nf!$ah$S6~!$wl&!|''!$V9&70!|$%70!|$'!yiQ4!$9}%4!$9}:46p+045p+04!$9}$42Q5:Q!yd&Q6sQ6tf7!yW&Q!yR56!yR$Q!yM$45Q!yH,44f7O2S71O3O3Q6yQ!y;;6!y;-7!vf$5Q!s\%!y;Si2K3HrmpB112Ki2L3G1!#6{$Li2M3HPI!s3$Mi2N4Hret!s4$Ni2O3!s3$012!+|?+!yk$MO3S73!s:1!yk1!s9$!yl/Q7!y_O!{z'!|q&!yM?m!yM-!$dt'74O1S75!yQ/74O2S76!yJ$4!yJ&S77f2Q59!u#%O2S78O1!{VW2!{V11!xX&0!u/+g03]_S79g03^@S7:g03_NS7;!#G{%og03`ZS7<!s\$g03adS7=Q!#A7$1EQ63!s/&!$N&'!s5&r!s50!y]+!s5&L!t[$!s6,P!sE1Q!sE14I!sU2W!s62[!sV2G!sF2`!t,1a!sE11MQ4uQ1EO1O3S7>O3!s$;g03bAS7?!s0$cNS7@g03dWS7AO4S7BO3S7Cg03eaS7DQ5;g03foS7Eg03gaS7F!'x%/!s%~!s%'4FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lg03hoS7mQ1MO1O4S7nQ5IQ!za$j=S7oQ7FQ!t:%pQ6IQ4FQ7mQ6!uH$qO4S7rQ4uQ7:!xE%sQ78!~`%g03kKS7tQ7BQ7lO2Q!s1&!t6&2O3eQ!{f,!sA$nO4eQ79Q7:Q7CQ!t#,g03lUS7u!sS+!#u5&Q6MfZ!#;3%6!#;3$!#M9$Mf0O!$hS$3!#C^a2!sv%O2S7vQ5VQ7!#CiC!tQ'Q6MO3!$wV'2nQ6!$sh%g03meS7wQ1jg03nBS7x!y[&yO2S7zO2S7{O2g03nbS7|Q6MQ7{g03oES7}!#5#+!tc%~Q2f!sH%O2S8!&b[%!s<+!$ip$!t9$!$ZS$81O2S82O2S83O2g0400S84Q7~Q80!s+$3g040YS85Q7~Q7~Q59p-0Q7~O2O3g041?S86!w/$EQ2fQ1Ef0i2P1x!w2$P!s9%!xk$41dS87!$lA$0O2O1i2Q1y!sM$Q!sS%S88!vD%!#7#%6MO2Q7{Q82g042BS8!#7=$!s%12g!tB$!t=&!s19!sJ$!x'$9!tY%2hS8:!tg+3KS8;Q2g!tg&4O2i2R1m!sc$Ri2S1n!s1$SQ1aQ1a!#8l&aO2Q7zQ81Q!tf87w!tfE!sJ$!tf+Q!ta'Q8;Q7w!t\,!tW%!tR'jQ1j!tR'!x/$<Q7y!yP$43oS8=g044TS8>!tY-xQ7x!tQ:8>!sr&7xf0O!#>`&PS8?Q4FQ1jQ8<O<S8@OBOBS8AO<O6!${<%!yO%BQ!$}2'8!$}'+8!#OD1S8C!${A/81!${A38D!${A/8!$|Y1S8E!&CN}!}z-!sS?7v!#O:/!&@n@!}%+!#?@$!#OL74O3O6S8FO8Q20Q4wQ1CO1S8GQ8GQ!%DG%BQ8GO1S8Hg0453S8I!#5J$40!+a9%7tQ!#>c$1Q!#>^j2!#>^@2!#>^12!#>^12!#>^12!#>^12!#>^@2O1Q!#>K>Q7?O3Q7@Q7AO4S8JQ7pO2Q6IO2O1Q4FO4g0469Q8Gf0O2S8!+~}&Eg046[S8Lf0O1Q7tQ8JQ7q!&0V$i2T2bs!zG$TO2!#9|3rO4eg047XS8M!#:%$O2O6O6g0489S8N!sS/5I!sH$nQ7sO3O4S8OeQ8Og049FS8P!sB$;!x0+8JO3!sX'r!sa,!#<+'O3S8Qf0O4Q!t3'!s[$Q8QO4S8ReQ8Rg04:ZS8S!#G$-42Q1cO2S8TQ1dQ63O1S8U!%Mo+!sL-kO2S8VQ1mO3S8W!sG6qO2S8XQ1sO3S8Y!sG52KO2S8Z!zJ$!yR$3O1O1O3S8[!sS6NO2S8\!+i2&!+qn+!s_'2!sa%]!sa6VO2S8^!+mp$!t60_!sS6ZO2S8`!+j`$!sS0a!sS6_O2S8b!+jo4!tc2c!v<6~O2S8dQ1d!#@P$3S8eQ3WO2S8fO2S8gO2S8hO2S8iO2S8jO2S8!w8$lO!yG$dQ8SQ8WQ8lp+03`!s4$YQ8kp+03\!s4$[Q8jp+03K!s4$]Q8ip+03G!s4$_Q8hp+03C!s4$aQ8gp+03?!s4$cQ8fp+03>!s4$eQ3Wf4Q1bO4!s$3!uK,!yC%!#3T'2!#3Tk3!#3T@3!#3T13!#3T13!#3T13!#3T13!#3T@3!#3TPmQ7p!+y828V!v8&8mQ7FQ7_O1S8n!sL4X!sL1`O1S8o!sL4Z!sL1bO1S8!t@5\!sL+g04;5S8q!sT$cO1!s-$dO1O2S8r!s^4^!t+1fO1S8s!sL4`!sL1gO1S8t!sL4b!sL,!tM&i!tM&j!tM%u!sY4d!t#-l!sD&3WO2!s$3S8veQ8veg04<CS8wQ8m!z2%5IQ5|!#7R$=QS8xO2S8yQ!%-S$8xQ1aQ7pO4Q5IQ!s=0jQ8n!s=6pQ8o!s=52JQ8!sk62MQ8r!s=6UQ8s!s=6YQ8t!s=6^Q8u!tX6}Q7lO4Q4uQ8y!#8#$!s$1S8zO3S8{eQ8{Q8SQ!#II+3O2S8|Q2f!%'s2!s%~!s%d6!%%x3!s$AS8}!sKE!s$AS8~O1S90O2S91O2S9!%5E$!vf'!#4f&O2S93Q2f!#4w+!sY%4O2S95!sY1!+xa+9!%G\$r!sY07O2S98!sY&3MQ2f!#5V+4PO2S99O2S9:!s{0!#5i$4!s|%;!sZ$!s8'Q1PQ8}O1S9<O2S9=O2S9>!sc1!+u3+9?!sb$P!t`0@O2S9A!sY1Q!t>-B!sZ$!s8'Q!t6%CO2S9D!s[0!#7/$!s[&EQ2f!s8,!s[&FO2S9G!t81W!s[-HQ!%:1&!uP'15Q8~!wo$9IO2S9JO2S9K!sh1[!sh-LQ!%I~&!sh$3QO2S9MO2S9N!tz1G!s[-O!tz$G!tz1!wQ$Q!t81!+zY+9R!t7$`!vg0SO2S9T!sY1a!t6-U!sZ$a!t61VO2S9!#Az$^Q5B!#Lx%!#d4&2S9XO2S9Y!#>_$9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2Q8SQ8|Q91g04>_S9f!,#E19gQ9!%Mt&!s7%h!u:'!%@o1S9iQ9f!+xC19jQ3G!sW'!s7$k!s4&3J!se3l!#Oq%2lO2S9m!#Oq+2l!#Oq'2m!s\3n!#Oq/2l!#Oq39o!%M[0m!#Oq19p!%MO&!vP$q!tF,3^!tF+3_!tF3r!%MT0^!tF5s!%MT0_!tF3tQ9!,-B+!v<&u!w1'!,-o+!vP+2p!tR3vQ!%Q^,4;!y/%wQ!%QV04<!s>%xQ!%QY34!%7O$9y!t#3z!vs1!sR$>O!#Sm49{!%QW:4>O!%QW3S9|!u#'!}g$}!tx-J!w1,I!t\3~!t\1J!tU4:0!w11I!tF2:1!#|x/!x]&:O2S:2!x]-:!tR,;O2S:3!tU0:4!x`1:!tU55!tU1;!tU36!x`$!#mZ%:7Q5BQ5jQ76!t618!sL$l!y-/:9Q93!xx,33!vA2::!uK&4Np+04G!xE$:;!uR,!s>%!&dx%!xu-!s>%I!sV%<!s|3=!uh0!sR%J!xu6:!%WN6!sU+!xu4:?p-0Q1!&\Z~!&\Z-!$0,$!$03%!'3J'!#?Y?!,4Z-!#>V/:@O2!#f3&2O2S:AO3!s{06@!sN%BO2S:CO3S:D!&cW0:Eg04?PS:F!u%7f3O6S:GO7S:H!%V^I3Q54g04@4S:I!s7$UQ:AO3S:JO!%VN+!%S%@U4__p!$7l$US:K!wd&!#:L$2OQ2OQ:@!uf$Q!uN%Lf0O2S:!&dH$:N!#4b&ef1!v4&O!x`0!$0Q$US:Pf0Q2r!#53'p+03QO!%QH$7i2V:!%Qx$62!tn&Vi2W!s:,!$0^$Wi2X!s:,!#^>$Xi2Y!s:,8!s:$Yi2Z!s:,9!s:$Zi2[!s:+3!#_$$[i2\!s:,!%SD$\i2]!s:,!%SH$]i2^!s:,!u&%^i2_!s:,!vx%_i2`!s:,!u>%`i2a!s:,!u>%ai2b!s:,!u>%bi2c!s:,!u>%ci2d!s:,!u>%di2e!s:+4!u>%ei2f!s:,!u>%fi2g!s:,!u>%gi2h!s:,!u>%hQ9gQ9iQ9jQ9lQ9mQ9nQ9oQ9pQ9qQ9rQ9sQ9tQ9uQ9vQ9wQ9zQ9{Q9|Q9}Q9~Q:0Q!#6^1:2Q:4Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:=Q:>Q!~_$!~bs:G!#f1X!%\J$!%_q'3Q2kO1O3S:Q!}i+RQ!}d:4O6S:SO7O7S:T!}fI:J!t>$2Q1E!#DN$:U!}^J!}V%i2i4__p!#jx$iS:V!vi,1^f!&mI$ff0!,?7$:W!%XX$S:XQ2fQ:O!tA$!}Q5!s+$iS:Yf0Q2qQ2dQ:L!#?j,S:Z!}k2!tm%!zu%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'Fq$g!s+$hO4Q8SQ95Q9e!s/$3Q94!z}~!z}=!#:^~!#:^0!$=R%!#98+[Q!#8p$\!z0,Y!ySIS:]!#8',f!'OC&:^!#7p$_Q5]!#7^6`f0Q35!#?z'p+03O!#7^&!s+$!xq~!xq5!#4\~!#4\~!#4\f!$Ia+!%us$!w}$aO3S:bQ5`Q!#4b,cQ!#4G&d!#?/IU!sh$!y},e!yjI!#47&f!#476Q2Of0!tu&g!#4B%h!#4B&i!%k>$!#5\$j!#4D<kf0Q34Q2~!z@2!#43~!#43F8Q9d!s/$6Q97!zT~!zT:Q:]Q!}Q$2|!#Tc'p!$p5%B!}Q~!}Q~!}Q~!}Q~!}Q82xO2S:lO3S:m!}Q2n!}Q+o!}Q+!||Sp!||=!tH%q!||&r!||'sQ!|r?tf0Q2{Q2s!ya2!|r~!|rH:Q9cQ8SQ3MQ99!#>#~!#>#~!#>#,YQ:G!$YB-!#=OKu!#=O+4sf1O2!#=B9vf0Q3O!$e?/K!~o~!~o~!~o\!~ls!$]KF!'N-&S:w!xM/!#K@E7!#IuOS:x!~U/2df0!'OX$:yO2!#<>$4P!#T+8zf0Q3M!y0~!y0P!~>&>Q9b!s/$;Q9=p+01\!#9:~!#9:>!s%8Q1E!s%<!&4^8FO2S:{!s:1EO2S:|!s:11!$gA%S:}O3S:~O3S;0!$gL1S;!{#-!&4x$!s+;QQ1Ef9O2S;2f9!$:&&O4!s2/S;3f9!sV&!s;&f5!s`&8O2S;4O4S;5!s[1f1!t664O2S;6f2!t&/7!t&+!t019!sZ&7O2S;8O4f3!s7&6O2S;9O!tC$:O4S;;!#MSz4!&6C&=O2S;<!}`';=!#U,:;O6S;>O7S;?!$j`_!#>Q%!tK$2uO2S;@Q5U!$kj%!s<%SO2S;A!ta&!$kue;@!uU+B!&7E}!u3$4\!'GV+;C!vk;<O6S;DO7S;E!t_~!t_$2iO2S;!'br&S;G!tb;=O6S;HO7S;I!tbZ!t#:>O6S;J!s[R?O6S;K!s[R@O6S;L!v:A;A!#]r3j!#3^$M!#9k&7!&=^~`!}/'n!y?-N!uH;AO6S;OO7S;P!t_~!t_$2h!t_-Q!t_;BO6S;RO7S;S!t_w!#m0%!v@%7O2S;T!tb+U!tb;CO6S;VO7S;W!#?LO!#bN$<!um-X!$vY$S;Y!s/%O8S;Z!$vkPi2j4__x4!s4$ji2k4__x5!s4$ki2l4__x!s\%li2m4__x!'MC$mi2n4__x8!s4$ni2o4__x9!s4$o!#LU-i2p4__p!$Xx$pi2q4__p!t<%qi2r4__p!t<%ri2s4__p!t<%si2t4__p!t<%ti2u4__p!t<%ui2v4__p!t<%v!#>9Y!$'O&!#;~$[!#<g$\Q1!$yi&8f1O2f5O!'|b$M!sF%]Q1^Q;]f=!$XS$;]f!'}r$fAQ1^fBQ1^fCQ2ff9!+aU,!#`6+!si$^fEO2S;_!sf$^fGO2S;`!t\&:Lf9O2fIO2S;a!sn%9!#wx1!s+AS;b!s;2!${D1!s+$j!s+$k!s+$l!s+$!$k~$n!s+$o!#Pd-!s+$p!s+$q!s+$!&Ak$s!s+$!$l4$u!s+$v!#rv$2|Q35Q39Q38Q37Q3KQ2d!#y=+!#~s$;c!$1A+H!$1A&;d!s8-!$/p$HO1!sa-!,Y?+!$jW'!&7{'!$-m'!$&h'L!sg&p!,^+&lp!+Sa&9p!%Pa&Np+03Op!%JS&QOK!|4$!#Gp~!#Gp@AQ9a!s/$?Q9@!#\|~!#\|A3D!$8X'p+03M!#\|~!#\|~!#\|\!#3RQ!#Jh97!~<$eQ;0!%2\=!#J3E:O2S;ff:!#IJ,!s2-S;g!s51hf:!#I>7:Q;8O4S;i!sF+!s@'6Q;!$N~%!#JK1;6f2!tS&5O2S;j!tI$!sc13!t552!$Ou'!#J-X;=Q;D!#@cyTQ1EQ6=O2S;k!#EN,jO2S;l!#I<'!#Br?l!s^-\O2S;m!#Bj'!#Ivfk!#=w'n!#H=~!u5$]!#?5,oQ;H!&[X~!tA&tO2S;p!tD+qQ;J!tD\!#HB<!#O<FUQ;mO3!#fY/Q;L!x5G!#F^D!#EGD!#D,,:e!#CG&!s$,!#CJL!s+$j!s+$k!s+$l!s+$!$n-$!$n%$oi2w5__x1!$7V$w!s+$!#C%%!s+$p!s+$q!s+$r!s+$!$cE$!%&{$u!#5lY!#AZ$:!#A;%df8f9O2Q2df9f!%OB$!#B0'>!#B0'@!#B0$B!#j-+5!s\%mO2fC!s\%_Q;`Q!#AY'0!#AYN!#AViw!s+$!#A\M!#AV/CQ3?Q3KQ;cQ!#A//!$K1$!s0$I!#A9>K!#A9E!#=W+!#A8$Xp+!,OR$!#A8,M!#A8~!#A8VDQ9`!s/$BQ9Cp+01T!#b&~!#b&o!#`w?;3!#`a1!#_H2;5!#<l%;:!#;|D!#]jhUQ;k!#]_$!#74'!#4aC!#:/C!#[hD!#ZN[!#Z3<!#8T<!#YUCpQ5`Q!#YB'S;r!#YE1!#Sa&S;s!#7=v!s+$!#7-NB!#RQ]!#R=-1f8!#R=%!#PA~!#PA@S;t!#5l/AQ3@!#5o:!#5ecQ!#Ox2`!#5f~!#5fjGQ9_!s/$EQ9F!u1$!#5f~!#5fS!#M-ZIO2S;uQ:~!#M-H!#L@,!#K',5!#Kv/;7!sJ+;i!#KZ36Q;2O4S;v!#K]`n!#K]^;=!#H-|UQ54Q!#L,O!#8B'!#Kza!#9C$;k!#o|'!#9CK!vE;CQ;JO7S;w!sg[GQ;KO7S;x!sg[L!s@<O!s@<RQ!#923!tDRNQ;V!sd]!#iy;DO6S;y!t#]!#i>;EO6S;z!#;r-X!#L44!#;ww!#L,TB012vi2x5__p!#Lr%x!#5-_!#ge'7O2S;{!#ZA$|!s=,!s6$}f<!#Li'2f:!#Li$:f6!#g=$!#<y&:f3O2f7!${?$;}!#Lo%Q;}fB!#Ly$DQ1^fEQ1^fFQ2ff:!#h'7!t?$~fH!sc&~fJ!tI'Q:Lf:O2fL!$,4$:!#gzQ!#MM~!#MMD!s+$v!s+$x!#>kAd!#={+!%d~,!#Mt7!sO,!#?5Y!#?v'fQ!#Mw0`!#?7AN!{c$!#?7~!#?7@KQ9^!s/$HQ9J!#h1~!#h1:uQ:vf0Q!$wu'H!'Em04H!$gT$!sD,p!-NI$!u<$!$:]~!$:]~!$:]~!$:]G!$:0R!#yb$I!#aS'!$:8I<0!$:8/ff!%d%+ff1!sw$!#3I3US<1!'wI+!xd'!xp3N!$:E~!$:EGNQ9]!s/$LQ9M!|H~!|HC!#M--p!-Va%B!$Ca~!$Ca~!$Ca~!$Caj!'I%-<2!|W-<2!{}K3!{}5!'Co$5y!{v74!{v,!#5j+!xd~!xdQ!{v&QQ9\!s/$OQ9!#QL~!#QLN!#C5;!#Q=1!$Bh2D!$Bh&<5!#wPZ;4f8!#`p,!s2:S<6!sA0!#Qt,8!su0!#Qo&8Q;9!$Ah$!s=05Q;8!#vbd!#IO9:O!{Q$!#Q`w!#v:%!+ZI';>!#Q6a!#v2%!#RY&S<!'RYC!#c%~N!#t{_QQ;K!#Ng^;L!sd/Y!#NH~!#N<I!#MpP^Q;{f8O2S<!'Pf%f7f1O!#MP$;[!sF$[!$6:'[!$6:%!#Ln%!s]$:fA!s:%<:fC!#Ln-!sD$;fE!so$!#L^~!#L^'!#LRG!#L@/KQ;cQ!'p}&!#L42!#d<M!#K|=G!#98-!#rs:!#Ku-G!y8$!$1o~!$1o~!$1og!#9PJ:~!#9/F<6!#87'!#81,j!#cQ2!#8[;8O4S<<f3Q!$S>$!#8LD!#7m[;>!#bRG!#a}5!#p9$!#3t~!#3t9B!#p1,B!#[%]<9Q1^f:Q2df1f!&PS';[!#Zm&;[!$$>%f@!$CC,2ff8!#Z91<:fD!s0+F!s0&;fH!#M#$8!#Z$Z!#4<y!s+$!#YhJ!'~o&!#YP0!#4X3!#YUY!#4W7!#YN>J!ys$!#G4~!#G4@TQ9[!s/$RQ9S!$BY~!$BYB=!%PJ'p+03N!$BY~!$BY~!$BY~!$BY'!#tK2lQ:}!#Iv%S<=!$e[,<>!#7sB<<!#Hy%!#7n8;jf3!#Im+!#7^~Q;o!#G{G!sd;q!#u9_H!#J3W!${~+!$=x$HO2S<?!$<H2!t$W!%G~%xO2S<@Q54Q<?!#K@'J!#qecK!#Ia_L!#Ia_O!sd-!$>=2!#<i~!#<i?!#<WU!#pC$;{!#<J%f>Q!$=N'3f7!$=N%!#I?%1xf7O2f?!#ob27O2S<A!#Ir'A!#Ir07O2fE!#<`$7!$>'T!#<Z~!$=k0<!$X@%!$-z3!$WjY!#8U+1P!$W_A!#I]~!#I]?!#<+%WQ9Z!s/$UQ9Vp+01`!$=M~!$=Mz!$tmD!$<gk@!$&J%!$s=3!$f>R!~_F!$9[YQ!$7D1!$`b,!{H3!$_U'!{R\a!#D^2lp!->7%!$`>~!$`>bYQ3WQ8SQ5BQ9Xg04@WQ1EQ2dg04AE!s1+B:O3Q1MO4Q59g04B_g04CEO2O!&%x8!s$,Q!%mF,g04CkS<B!&&+%3!&&+k4O!&&+?!sE,!%qi+!&&+-!s6-[!sV2G!sF2!&&+64!&&+O<CQ7^O2S<D!%cJ$<DQ9!-/A+!%ph&<BQ<CQ7_O2S<!#9-$Q<E!sO>`O2S<F!sO&F!sO>aO2S<G!sO&G!,Sn-!sO2bO2S<!#P3$Q<H!$qj$!sO8cO2S<I!sO&I!tI>dO2S<!%j?%<J!sx>eO2S<K!sO&K!sO>fO2S<!$,%$Q<L!#xz$!sO8gO2S<M!sO&M!+4P,!sO3hO2S<N!sO&N!tI>iO2S<O!sO&O!ul>jO2S<P!sO&P!sx>kO2S<!+Bx%<Q!%uz+O2!&+]7!s$,S<ReQ<Reg04E5S<SQ<CQ!&+b$8>Q1EO2S<TQ5}!s4%Q7^Q90O4S<UQ5IQ!s@0_!s@&V!s@4`!s@&W!s@4aQ4PO4S<X!s@4bQ9<O4S<Y!s@4c!st&Z!s@4d!sZ&[!s@4e!s@&\!s@4fQ9IO4S<]!s@4gQ3QO4S<^!s@4h!st&_!s@4i!tj&`!s@4j!sZ&a!s@4k!ws+4S<bQ4uQ<TO1S<c!~r=O3S<!{v$eeQ<eQ1bQ3WeQ3WeS<fg04FDS<g!#5}%4!#5}k5!#5}@5!#5}15!#5}15!#5}15!#5}15!#5}@5!#5}NQ<cO2S<heQ<hQ8Sg04GSS<i!&C6%4!v9&5!v9l6!v9A6!v926!v926!v926!v926!v9A6!#98PjQ5}g04HaS<kQ5:g04ImS<lQ7pQ3QQ4BO3S<mg04K9S<nO4S<oO4S<pQ1^Q!va-!sm$Q!sh$Q<lQ8nQ1jQ6YO3S<qQ!s^%rO4S<s!s^A!tC%6NO3S<tQ5;O4S<uO4S<v!t>G1P!+;g$<wO3S<x!sf&yO4S<z!sfE!+<0,2XO1S<{!%u6%<|!u@&}!sx&~O4S=0!&,=$=1O2S=2O2S=3!&+h$!$$v%OQ6!+F<$S=4O2S=5Q!%s?$63Q!/\{$RO2!#J2M!&$c-!&$0$=6!&$c2>O!+S;74?O!+S;3S=7!&$]5@!%zf5=8!&$];@!%zf5=9!#KyS!%}<-!%|d$=:!%}<2J!%}<9K!uQ7;!%}95L!uQ7<!%}9;L!uQ7=!$0{[!%zWO!#M+%:JQ5aO3S=!-1I&S=?!$0mI=@!tx&!%y~'2OQ:O!zM&AO2S=B!#Uf3US=Cf!%z&3S!#eF~!#eF@S=D!|/N=6Q=7Q=8Q!z@V=:Q=;Q=<Q!xQ$!xT]!%uEI!xN,!,aT$B!,hb$4Q!+WU/!%^6J!u$,:X!#3j%:O!#3j+!xV5!#Zl$!%u+$!%ts1SO4S=E!t8$!#PS~!#PS<!#FF'!&^v$<jQ7pO2S=F!zz&GO2S=H!u]&=F!u],O2eg04KYS=IQ<jQ<mO2eQ5:p-0g04LdS=J!#8<&oO3g04MAS=K!#8],g04NKS=L!sL-S=MO4Q!sv%=MO2!&}X,101eQ<peQ8SQ<sQ=3!#8G/!#U-+jO2S=NO2S=OQ2dQ6Z!&4U$=P!{?~!{?=!{<Z\!#4jT5UQ5_O3S=!%f_'=R!#4jJS!{4'_!vp+f!vi'TO2S=U!#4i6V!%w54QO3S=!zy%!#4l~!#4l;X!#4l~!#4lud!#4lN!%lB'6YO2S=Y!#4o1S=Z!#4rYi!~;%f1!t$$!|>&[!#4t=!%u\4QO4S=!x7%!#4t~!#4tN8nO2S=]!{,&^O2S=_!#4t&]!u`/`O2e!#3z%<q!#4r'Q!#4m+rO3Q!#4h/Q!#4c+rO3S=a!#4c+a!#4c5s!#4c$vQ=2Q!&Wn$!#Eq$6O!'0/&=b!u7&!#HY$2S=cQ!-Mj%4NhS=d!tK+1dQ=4O1S=eQ4FO4Q5;O3S=f!#FWO!#55~!#55F!$Lv:E!s@<RQ:G!#vf/!sO:=?!#>EO!w1%gO3S=h!#>K0!$VkJ=i!#lI&^Q:M!s+$Wf!#[;$1^Q=B!#>\+!t:%j!x`&!#6N6k!#>^$!#D9~!#D9MQ8SQ=cQ=f!xO4!$#i%!xT,!#:A?aQ54Q=g!#mz'!vs9Q=c!&xZ&S=lg04OhS=m!{\+=4Q4FQ!#Es~!#Es~!#EsH=>!#=W%n!#En[S=o!#Eq5=AQ1j!#EqAS=pQ!#E\~!#E\@Q7}g04Q=S=qQ3!05W%4FO2Q2!-+5+!#7m$rQ86!#`E%=qQ7x!#oD$QWS=s!s`+!sX'!'+=%!&\Z'=t!''D,!{<b!-Z'$_!{<Dr!,'J'4S=uQ1!0Xh&=4Q65!16+&=v!#So$=v!wu$4Q7yO2S=w!#8i$xp+02Uf1g04R9S=y!sh3!uQ$zO2S={!sk$zQ=wO2S=|!#42%!s<'!t%%1j!#hC%=}Q84Q={Q=|!sJ4!'/;,jO1S=~O2S>0O2Q87Q={O1Q!'4K2!sT&2fQ88!tP$z!wD&!tg$>1Q=wQ>0!'2282O!'22D!sJ$!w?$!'2232O!'228S>2Q=4Q=4!tX'4O2Q7yQ=~Q8@OBO<O6f0O4S>3Q=}!#[\Y!+t1$>4!#[\2A!#[\9B!#Y15>5!#[\5C!#Y15>6!#[\;C!#Y15>7!#[\_L!uQ%8!#[\2M!#[\9N!uQ79!#[\5O!uQ7:!#[\;O!uQ7!-5D$!#795!$;^$of1!$^+,><!#?vY!~`@=!~`%!'c$+!#35?rQ5`Q=n!#?D'S>=!#@YB!sw@!&Xq$:JQ:CO3S>!tZU!#9i$>>!#AH&A!sp$O3S>?!ts-@!$+4H!wT&!#4F$2OQ1ef0!&Y8$>A!#VC$>Bf!yM%f1Q2OQ>B!#7u$>CO!sL$D!#I5&eQ:O!&Z;$>Ef2!sX%2!sX$EQ2OQ6!&ZX%>F!#4s$!#:l3?f0!#5l%FO2S>G!#B''fD!#B$~!#B$@i2y3Hx!#8V$yO2i2z2H!'CP$!-t&$PO8!$&H,!#Ya-6N!#Ya'!sA$!#J3%Q!#J-1GO1g04R`S>HQ1eQ6N!#{g$1S>I!#J@%O2O2e!#L21<tO4!#LZ4uO3S>J!#L];!sE$K!#L]'>K!#L]5v!#L]$zQ=1!#L]&O!y0'!#ZE&<w!#N=&>LO2S>M!xp'j!sA$S>N!ua9NO1S>OQ41!#Li&>P!#Li~!#Li~!#Li/[!s@<c!#Li%S>Q!#LlCR!#VEO!w/%R!#VE2>S!#LlK>T!#Ll,!z|$:h!#Ll$S>U!xg$UQ!#VY&!x`-V!#Ln7>W!#VX$!#\>2>!}W%!#Lq~!#Lq=>NQ>P!#D[a_Q54Q>R!#D[B>N!#Lq'>YQ!#Ll-NQ41Q!#]s~!#]s~!#]sH=QQ<@O3S>Z!#Ll\>[!#]k4Q=TQ1x!#LlB>\Q!#]T~!#]T@Q7}Q!#Lg-1!#Lg1xO2S>]!#Lg4Q!#Lb5=tQ41Q1x!#Lk&!sb$^!#L]h<@!{$D]!#L],>_!#L],NQ!#LS1NQ7x!0Zp$>`O2S>a!#3<$bp+02Sf1Q!#LV+N!#Jc%c!#Kj%>aO2S>d!#;Y$!s<+!sz%1x!#LL%>eQ84Q>cQ>d!sJ4!#K$,xO1S>fO2S>g!#LL$>c!#LLH>1Q>aQ>g!#LA_>2!uT$N!#Kh&NO2Q>`Q>fQ8=!xZ&!s%%!'Vj??!x`&>^O<S>h!#LI-iQ>e!#3;M>4Q>5Q>6Q!#JZU>8Q>9Q>:Q!#Hk;!#HVyQ!#FzS>Z!#Fa,j!#<CB6l!szG:b!sz-k!#G]Wf0!#G;%l!#GR0l!}|&m!{?%!/?U%f1!#GF-f!1$G$S>o!sK%p!#G@7>G!#<K'fDO3S>q!}c%!s+$!#5I~!#5I3!s+$y!#T_%!#G+7!#kq,!#>x'!~Q&!#DI9^O1Q!#G#$<w!#X5$1S>r!#G#>x!#G#6yO3S>s!#G#;!sE$t!#G#+t!#G#5zeQ8SQ=0!$Mp%!#nY-!#G#+|O2S>uO2Q=P!uN%2dQ!$4e$2S>v!uY8>uO1S>w!#F|-x!#F|~!#F|s!#FAD!|yA!#{51!#FD$!vg$!w]$z!#FA'{Q=Z!#>{K!uD%!#F/$!#{E,!t#%!s'$}Q=[!#>|6Q!#Er~!#ErEvQ>x!#=p`>yQ54Q=Y!#=pCv!#=p&!#Eo->uQ41!$&6~!$&6|>{!#LRJ~!#E$&_Q>}!#K~5?0Q!$%%~!$%%@!#J1~!#J1~!#J1F>z!#J1$?1!#J1\?2!#J15>|!#J1E?3!#J1~!#J1B!#Gc->u!#Gc1>uQ>`O2S?!+C7$!#GX2>u!#GX$?5!#Fv%?4O2S?6!#9]$!s<+!so%!#GX'?7Q84Q?5Q?6!sJ3>fO2S?8!#GH$?5!#GHK?4Q?8!#GHb>uQ>u!#GH%>u!#GH'!#Fg-Q?7!#Fd~!#Fd~!#FdI>z!#FdS?1!#Eh'!#5K+!#Ep[<|O2S?9!#Ep/?9!#Ep$?:O2O2Q!#EK6Q!#E9~!#E9a!#Br'=]!uU&;O2Q=`!#E<%!#Ba8?;!#E<'6Y!s]$O1!#E9>}!#E96~!$2n=~O3S?<!#E6'?<!#E64=0e!$k;/g04S@S?=!sw/!$a6$!sz$O2S?>Q<oQ5IQ?>Q<r!s/'u!s/'y!s/'~Q4uQ?>O1S??!$V|+S?@O4S?AeQ?Ag04TOS?Bp,2fxQ22g04UaS?CQ7N!tB$:Q5;Q4uQ5!+3o$?DQ5IQ1BQ8xO1g04W3S?EQ7qO1S?FQ4u!sA'O1S?GO3S?HQ8zQ<dQ?@p+046Q!$Zxd7O!$Zx?!sE,!$Zx$!sU-W!s62[!sV2G!sF2!$Zx67!$ZxAS?IQ7?!$Zy$Q28!+Fk%5Q2:g04X>S?JQ7m!'Ng34Q14Q!26[3?KO1S?LQ5IQ8xQ7F!#[`$!s4&q!s/'p!sF,40O1S?M!s7-!sm$N!s7-CO1S?O!s7-DO1S?P!s7-EO1S?Q!s7&8n!s/'r!sI'm!,pk&6!tu'R!sd,7I!tp,FQ7JO1S?S!s7-K!sE0L!s40M!s40N!s40O!s4+8o!s/'t!sF-R!sT0S!s40T!sb,!vJ-7V!s=,s!s/'u!sF-Y!sk0Z!s40[!s40\!s40]O1Q4u!{l%3!s$ES?T!sEAUQ5Ig04YMS?Vg04ZYS?WQ8nQ<|Q41!+=n'4Q5IQ?VQ!sB%1j!sB'!z#%4Q!+fh'?X!sT1!$bB%F!sp-4uQ?V!u4'S?YQ3mQ7kO1S?!$lO&!$n&'!$mq'!$m`'!$mO'!$m>'!$m,'!$lt'!$lc'!$lR'!$lA'!$l0'!$kw'!$kf'<bQ!$ko13nQ9I!uC%!s=0!#dr%!sB8o!s=840!s=9!sk94C!s=9D!s=9E!s=9F!s=87G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!$sm@!s$GS?[!sE?!tG$kQ<m!s/'q!s/'t!s/'x!s/'}Q4uQ<k!~l,\!sh$4u!#?u%<kO2S?]O1S?^Q?!~6$5|!s%&8xQ1EO2S?_Q8>O2S?`Q8xO2S?aQ5}Q!s4$!s/$_Q8>!u}$x!u}$pQ6IO4!$L<$7q!#4>%a!#?e$bO9S?cQ8QQ59Q5|g04[eS?dQ4w!+7s$2S?e!sz$!s9+Q!sU$O4S?fO2Q1FQ?eg04]4S?gQ22Q!#@x%;Q?DQ?Hg04^;S?hQ28!#@F$g04_MS?iQ1EQ?IO2Q?@O5Q!+91&8Q?fO3dQ5<Q59Q1@Q1dQ28O1S?jO2S?kf4f3!+[l%L!+^f+1^g04_mS?l!$uL%7!$uLk8!s6,!#AR6!sE,!#AR$!sU-W!s62[!sV2G!sF2!#AR68!$uLO?mg04a8S?nQ?cO1S?of0!+/N%9Q1!vd$p!$RR'bBS?qf0g04cOS?rg04d]Q8zg04e!z?$sQ?!0%^$<nO3S?t!+0:%1_f2f!y+$u!+9F%9f1O2O3S?v!#LK,F!wZ%g4S?w!#HC%6Q?mQ?cO4!+cH4!,l@%4!,l@$S?x!sC'f0!+1P%!uQ$h>S?y!uQ&zO2O1g04iFS?{Q?m!se$g04jSS?|!sJ&}O3!sw$!#K?$O2i2{1!$@I${O!+e<,1^Q!yO+8!yOl9!yOA9!yO29!yO29!yO29!yO29!yOA9!yOQ~Q!yB,?pQ!x\+!xS+:!xb$@0O3!xS2Q!xN+7Q?~!xN:!#I'&7!xN%@1!xN5~Q!xA%Q?{Q?~!sv&!x/3!x&%!+j>R!,ik%4!,ik$S@2!+jA5>p+04=p+04!,in$4:!+iF>>!+dS0=!+dS%<!+dS&3!+oTH!z91:!z9l;!z9A;!z92;!z92;!z92;!z92;!z9A;!z9P@3!z9C<!#3f$!z6<9Q@3!z6::!xh&9!+p$%!z32@3!z3-@!xe$9!z35!wk0;!wkl<!wkA<!wk2<!wk2<!wk2<!wk2<!wkA<!wkQ4Q?of1!wk51_f!-GO$@5!wt&=!s5%6!ww>:Q@4!ww/@!wz+f1!w`'4!w`/4!s\%!w`2!~eS!,le%4!,le$S@7!~e6Bp+04Ap+04!,lh$4>!~e?B!~e1A!~e&@!~eQ!yr+=!yrl>!yrA>!yr2>!yr2>!yr2>!yr2>!yrA>!%9|O?of3!yo86!y`%8!yo&@!s5%9!yo>=!vg&>!vgl?!vgA?!vg2?!vg2?!vg2?!vg2?!vgA?!}[Q:!#5\9>!{_&=!#5\04!|z':!|z/:!sP%!|z3!we57!wV%;!we&A!#7LA>!wb&?!wbl@!wbA@!wb2@!wb2@!wb2@!wb2@!wbA@!wbQ<!#5G/7!wK+5!wK'<!wK/!{+&!wK0!#5ER!,ru%4!,ru$S@=!#5E5Fp+04Ep+04!,rx$4B!#5E>F!#5E0E!#5E%D!#5EQ!y]19!y]%>!y]&C!y]BA!y]&B!y]lC!y]AC!y]2C!y]2C!y]2C!y]2C!y]AC!y]Q?!~A:B!x[&A!~A18!yt'?!yt/?!sP%!yt1!w'/!%\+&C!w'lD!w'AD!w'2D!w'2D!w'2D!w'2D!w'AD!w'Q@!}b0=!vl+9!vl'@!vl/@!vP%!vl-!}`S!,u~%4!,u~$S@A!}`6Jp+0!&&f&!}`$F!}`?J!}`1I!}`&H!}`R!x~'D!x~&E!x~lF!x~AF!x~2F!x~2F!x~2F!x~2F!x~AF!#@/P!}$8F!w{&E!w{&B!y=+<!y=&!vR%F!vRlG!vRAG!vR2G!vR2G!vR2G!vR2G!vRAG!|RQC!|1/C!vG%!|10!|k%A!vT+=Q1dQ?KO1S@Dg04k\S@EQ!s%$!vd%=eg04ldS@FQ!#:#%S@GO3Q>OQ@FQ41Q?XO2S@HO3Q>w!s9&!sL%I!tD+S@J!$/`+!tO8!w}+G!w}lH!w}AH!w}2H!w}2H!w}2H!w}2H!w}AH!w}QKQ?L!w}+K!w@%?Y!w}3!{m-H!{m&G!{m&L!vn+>Q@DQ!x2/GQ=eQ!wz+!wo'!wd,!#>2$ef0O1Q@Jg04maS@MQ1!0,v%9f!1NJ&FQ19f2O1f1!#V6$!,3l$5f3f2O2!s/%!#bp$@N!sz%!sI,2f1!sI%2f0O2!sc&9f3O1!sA$!tR&S@OQ@!,CX$9f4O1!t$$!sB&g04n?!#6=%3f0!0'#/!s-%0i2|2b!#6G$|i2}2b!+L^$}!s+$SS@PQ!uM4@OpB112|!s+$}!s+$SS@Qf0Q1?Q1`Q1?Q?K!2td$@RQ@D!$7S%?KO!&s#&!-tM$@R!uU$!s1$DO2O3d!+&u%9S@!+|Y'!su,Q2b!s2%O2dO3Q@DO3S@T!,S`%@DQ1@!x`5J!x`&I!#?Q0@f0!x\0I!x\'S@U!x_<012Jf1Q@Rf0O6!t95!/u3%4H!t91?Q@R!t:0H!ypBQ@UQ1DQ@Ef0!sH+!s6+!sP&1D!#;k%N!#<&%2!,L+%QQ1YO2Q10!#<M+R!#<M+Q10fZQ!$5A+Qf!1-_'!s2%!,Yi14ncS@Vp!2L$%p+04Tp+04Sf3p+04PQ3QQ@Gg050ES@!2LO$!sI+!tH$!sS/!vA%!xx%2Qf!1,$$!s5%4G!s51I!s5+g051]S@XQ4!vy$S!sL'@XQ!#d-$!s8+1Eg0531S@Y!s=54RS@Z!s=564S@[!s=57VS@\!s=599S@]!s=5:[S@^!s=2!1&X$!sO2<>S@_!s=5=]S@`!s=+OFf0Q8S!,N`+3QQ3QO3S@a!s7,1PQ3zO1S@!|o$cO2S@dQ1FQ8>Q?iQ1CQ@GO2S@eQ4FO3g05?@S@fQ@aQ@c!tn&3Q!#3x$gQ59Q8>!'}s$@hO4O;Q1!2EL,!x]+!3KJ&5?ZS@i!y#/U!sM$f4f3f7Q1jQ@Hf0!$h&a3!%5aH9h!$p+'@j!tACg05A:S@k!$BHT!$V\%_!$KA$@!&`x$!+E;$kO2S@!'X4&!&=`]6SO2S@n!um2!s^?!tU%:!&l0&O!,;'?N!$LT%1j!$B}$@o!u1$!~f&6S!$bD$@pQ2dQ@oQ3!~[$!,;Q+S@q!sj07x!y}'HO2O1S@rO2S@s!sz+!so&s!so+ef!wE$^S@tf7!#?{+3c!yV$Q!2VW&Q1YQ!2W~-!yq+O3f7f0O4!$I=/!&5@%!&J?&!%V40^O3S@u!u5%!s+$!,=`%!s+$C!sn0!$I[/9Q::!$R,~!$R,&:b!$Qw\@v!$Qw2>o!$Qo@@w!%Sh7`O4S@x!vC;!s+$Di2~!/55$!td%~Q!%'<0g05C4!$}\&@yeO9!#7C%3u!x/$!#7U,3|!s8344!s847!s8+OB!#47+!#97$!xw%6O3Q1!#AY&1G!#?|$HO3S@z!,[FRf!,cs,S@{p+04Wf7O3O5!tI-2p+04X!sB$!#R$$UO3!2J~+!th%Y!sJ$!sE%VO3!2Jv+f!uX$Z!sJ$!#W]$!3;w'5p+0!#8t$!/f?$4YO3Q3b!s0$!|1/Q3df6!|1+O2S@|!2UF,4ZQ3lQ!2\5$3s!2U#$Q3uf7!sQ%}O7!sQ,[Q!2\`'!2\;&Q3|f8!sQ%~!sQ/\Q!2['$41Q!2ZE&Q44f9!sQ$A0O7Q!2Y_,4^!2Y_JQ47f!+w2$A1!2YC+5DCSA2!{7$!10o2f;O!1'g1!s8$!%HO&!1,v1!sB%!0wv-!t<%!#g8$!s|2!0s&2!s;%t!s;6!0is/!t`%!0t+'O2O2SA3Q!u6&!0b:2f<O!0Y&4!s;$!0Y#/!s8%!2'y5f!+z@$A4Q2d!su'!2'vAf!19c/!0QM2!sD%!u4,SA5!1sE$f=O1O1SA6Q!wQ,!u;%Vf>!u;&SA7!uV1!sA&!1c@'A8!uy'!uO'>!ua4>!ua+SA9!so'Gp+04cO!&lq&cO!,hJ&!t=%A8!wF,!t['!xi&N!s@2!xD3>!xD7>!xD4>!xD0!vs&4Y!uY&!$_P$!ue&!&d9+SA:O!ys3^f?!xa+!s80!zq,SA;!1;'$f@O1Q4`f!%Ij$A<!wA'!vI'AO!1;'4f!0z~6f!0z{6f!0zx3f!0zu-!#8}&O2SA=!#J0+!sL%!#J0$!sX,!uc$>!sL-Nf!17C+!s2$!0Z]&A?!-+K-f!0fz&O1SA@!s@0E!xv'1SAA!#6n,Fp+04lfLO3!3Lw$!s?'Q1WfG!#aY'mfM!sG'FQ10Q1XQ1WfH!#7q$A!#{/&WQ1XfH!#83+O3i303HM2pB1130i313HM1!s3$1i322NB!s2$2i332NH!s2$3i34:Xwbits_rng!s:$4i359Xwrap!s9+5i363Xf!s3%6i373Xbk!s3$7i383Xhd!s3$8i396Xflags!s6$9i3:5Xlive!s5$:i3;6!t;%!s6$;i3<5!t7$!s5$<i3=4Mwin!s4$=i3>6Mcode!sS%>i3?5Mwor!tF%?i3@5Mlen!sD%@i3A3Msc!s3$Ai3B2HV!s2$Bi3C2HX!s2$Ci3D3HRC!s3$Di3E2HM!s2$!/;'$Mi3F5Hmod!t|%!wp$V!x=$!s%F@XQ1Bg05D_SACO1!sE2g05F1SADQAD!se<!s%%!s8+AC!s2'!yi&g05GQSAEfU!3QD$!3T'$!3X\%K!3\m%G!3aZ%C!3g6%?!3k8$!3p\$f8f7f6f5!$BT,VO!#?E%AF!#?ERQAE!3SU%!t[hOV!#@<,AGp+05bp+01C!#@?0QAEfW!tFmOVSAHp+05c!t?$O3p+05`O!#A9,QAEfX!tAmOVSAIp+05d!tD$!t?%aO!#B3,QAEfY!tAmOVSAJp+05e!tD$!#C,0QAEfZ!t<mOVSAKp+05f!t?$!uS%d!#D#&5d!#D#1QAE!3S-%!tNhOVSAL!#Dy-AM!#Dy,5e!#Dy7QAEf\!tTmOVSAN!tK%O!#EH,5f!#Es7QAEf]!tMmOVSAP!tK%Q!tK/g!#Fm7QAEf^!tMmOVSAR!tK%S!#Gg05i!#GgMQAEf`!3SW%!thfOVSAT!td%U!#Ha&Q!#H\9QATO1SAV!#H`-AV!#H\8AV!#HX0!sb$!#Ad2AV!#@Y1AV!#@U1AV!#@Q-AV!#HI3W!#HI:QAEfa!vHmOVSAXO1SAY!#IF3Q!s?%Z!#Fg-AZ!#IF5AYO2SA[Q2dQAY!#I>@AY!#I::AY!#I60\!#I6$QAEfb!ugmOVSA]O1SA^O1SA_!#J34QAE!3V;%!t@hOVSA`O1SAa!#K0%b!x=0Aa!#K+-c!#K+1Q!sa%d!wG0d!#K+'!2Zl/5n!#K+&5n!#K+2!2dQ+!sx&f!#K06Af!zs3f!zs3f!zs0f!#Jx7Aa!#Jt$Aa!#Jp/gO!#Jp3QAEfd!w3mOVSAhO1SAi!#Km-Ai!#Ki0j!#Ki$QAEfe!tLmOVSA!2/;$QAk!#3|$l!#Ld1QAEff!tBmOVSAmO1SAn!#Ma3QAE!3ZY%!t:hOVSAoO1SAp!y63p!y63p!y60p!#NR7q!#N++Ap!#N$$!sP%!y=$r!#NJ-QAEfh!uAmOVSAsO1SA!1DW%At!#OC'u!#O%-QAEfi!tGmOVSAv!#P=,w!t:3j!t<mOVO1SAx!#Q7'y!#Gf0k!t:mOVSAzp+067p!3,W+[O!#R70QAEfl!tDmOVSA{!#S1&68p!3-Q$!tG'59!#xk'QAEfm!tHmOVSA|!#St,2pB0130!s+$1!s+$!s8%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$!122$M!s2$Fi3G:is_req!#Si$013Gi3H!s:&!#Sn$013Hi3I;is_self_blk!s;$Ii3J6is_wa!s_%Ji3K7is_bac!sG%Ki3L7is_sane!s7$Li3M8is_!#TQ%013Mi3N7is_!#TS$013Ni3O7is_!#TU$013Oi3P7is_next!s7$Pi3Q7is_hav!s|%Qi3R8is_ndis!sI%Ri3S!sZ$len!s7$Si3T!sI$cod!s[%Ti3U;is_dist!uq+Ui3V:!tK%!s:+Vi3W!sO'!sd+Wi3X!sO&!s:+Xi3Y8is_extra!s8$Yi3Z9is_offs!-J[$3Zi3[9!s_%gth!s9$[i3\!vU$!t@'\i3]!uW$old!s7$]i3^=is_window!wF+^i3_9!s=+!s9$_i3`8is_w!vL+`i3a!s8$!vM+ai3b!s8$siz!s8%bi3c!s8$!tQ+ci3d!tQ$ea!tQ%di3e8is_total!s8$ei3f!x:$he!x]&fi3g7is_dmax!s7$gi3h8is_!#Z|%013hi3i;!x&&dic!tq%ii3j!xr$!z+'ji3k!xr$a!x>&ki3l7is_m!w2'l!#Lb^!#Wx4i3m1in0113m0101V113l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X13W13V13U13T13S13R13Q13P13O13N13M13L13K13J13I13H13Gp+04PfSp+04Kp!$Cu/1p!/S0&;p!/\g3!0Bd$dp!0OW&\p!0}f&!10~1Ef_f^!ud$!3e&$0Q1X!4N]$2f3!-j`%!s:$5!s:$SA}!s6$!#bc'0p!#rj&f8O3i3n2s'!wQ$nQ!$%3+!#qy$Vf6QA}f8Q<|Q@If1!$%1f>y!$%1B!#>9$<|O!0=nL!$%1\>y!$%1$A~Q54Q!$$~`!$$s$!uW-!sS?!t?%!$$sQ<!%NI$SB0!$$s1<|O2SB1Q2dQB0!$$s3!sg0!$$p+IO2O1SB2O2SB3!sw+!sl&3!$$p,3g05I7f8!#Za-f5!$$j,M!$$j+!yP+O3f8f1!$$gN`O3SB4!#}J:!$$g@Q@vQ!#~I9bO4SB5!s};!s+$!04H$~Q!#}|$10Q@zQ@{!|F$!#dFJ!|f%Yf9O3O5SB6!#}x2!#{o&!}4$O3SB7!#|X,4p!#{w1XO3SB8!#|[,!vt$\!sM$O3O2SB9!#|^,6p+04]!sH$!se%[O3SB:!#|a%[!#|a27!#^f,O4SB;!#{c/!#|a68!sQ$7SB<!sQ,]!#|a89!sQ'=!#|3/!#|a6:!sQ'>!#|a/`!#|aN!#xB$!#Z{%SB?!#Z~:!#y}$!#|\/<O!#|\<!#zz'A4!#Qi1!sB&!#tT2!s;$t!s;6!#tT0!tT$!#[,0B@!#|P;=O!#|P5=O!#ym2!s8$!#|P6=!#tv,=!#|ME!sV%!s~&!#|M3!sD$!#Z=,BA!#|M%>O1O1SBB!#|M5?!u8/^!s>2!#XD'BC!#XD1!sF$!u[1?O!2`^64!2pc'4e!sq%D!wv+^QBC!w@,!tX'O!#|J3?!x>7?!x>7?!x>4?O!#|J;?O!#|J+?O!2`L2O2SBE!t'-^f!25O'!s81!#W_,BF!#|J%AO1Q4`f!241$BG!#|J2BO!#|J5C!u\7C!u\7C!u\4CO!#|J7BH!#TX,K!#{|,!sX+!u]$I!#T~-fD!zR-!1cS+SBJ!#|04!#S3$BK!s@0!1a/'1SBL!#6c,!x|$nfN!4H6$SBM!#RU-Bp+04ofO!sC'!ud$@XQ3u!#|L%I!#t%$BO!#Aj$BPO1Q3uQBOO!$PX$130!s+$!#|?$!#|R$!s>%4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!#}A$!#zI%!s+$!#zC%pB213!#{i$Fp+04W!v3$!s%F@XQ1BQ!#z;5Q!#z6XAFQAG!#;fT5dp+01E!#;i$Q!wh/I!#tT-p!#w5$SBR!#w1-J!#sc2cO3SBS!#v;-Kp+05g!sN$!|@%T!#uE-Lp+05h!sI$!sg%fO3SBU!#tO%f!#tO3N!#;n1V!#pd/!#sV7P!#:q&W!sR,h!#r]9R!sR'X!#p</!#qd9!#o|kf:OV!tH'Y!#qa/k!#qaOX!#<h0Z!#ph<XO1SB[!#<l-B[!#<h8B[!#<d%[O!#<d/B[!#4j1B[!#4f1B[!#4b-B[!#<T3\!#p[<]O1SB]!#<X1A^!#k9/^!#<P5B]!#4x$B]!#<H@!sN$!#4o%!#<D0B]!#<@0^Q4UQAdO1SB!#nV7hO1SB`!#<@4B`!#<<-a!#<<1!s^&b!uG/Bb!#<<560!#<<&60!sq%cO!#<<,a!xB-!sx$d!#<@6Bd!wr3d!wr3d!wr0d!#<07B`!#<+$B`!#<$5e!v5-^QAkO1SBf!#<+-Bf!#<$0gQ4_QAnQ4`QAm!#;}$h!#kc3!2jE6QAsO1SBi!uJ3i!uJ3i!uJ0i!#;v7j!#;P+Bi!yR&i!#;n'k!#;n-QAvO1SBl!sL&l!#;n'm!#;T+Ax!#;j'n!#gw0z!#;k,o!#6e-{p+069p+01!#K/$1]O3SBp!#f01|!#e7':!#e0%!sQ+q!$L2'!#fZ%n!#e<lOVSBr!#<w%sO1!#e:~!#e:T!#<g$013F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!#ep$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#c:$b!s+$c!s+$!#a1$!#_X$f!s+$g!s+$!#c>$i!s+$j!s+$!#a7$!#_|q!#_w~!#_wHQfTp+04Lp!#_|/2p!04-/!#_|02ip+02ep+02ap+02]p+02Mp+02I!#_|1!{N$2f1OH!#V9/B6QB7QB8QB9QB:QB;QB<QB=QB>QB?QB@QBAQBBQBEQBFQBGQBHQBIQBJQBKQBLQBMQ!#E~+|Q!#Ei$|!#Ei~!#Ei~!#Ei~!#Ei1BQQBRQBSQBTQBUQBVQBWQBXQBYQBZQB\QB^QB_QBeQBgQBhQBjQBkQBmQBnQBoQBpQ!#5<+|Q!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48Q44!#48$44!#48~!#48~!#48~!#48|44!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48S7!#48%7!#48~!#48~!#48~!#48}7!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48VOBf4!2YG$!13M$!#}70Uf5!%1?'JMSBtp!$/2%!#}7'Vf6O3SBuQ@Ef9!%9V+uQ@IQ!sU-Buf9Q=NQ@Hg05KfSBvp!%21,W!sp&p+04SO6!$%T5=SQ=VQ!$%?[>[Q>\Q!$%#I!&ft%NQ@rO2SBw!%$;$Bxe!tf6!#3Y$!&N@T!$0kV>?!&N@/SBy!%3NGrQ:a!'&?$>!'m&'BzO7SB{!%,R'!t]W!'P~$!t3+5_O3SB|!$1^G!s[%B|Q<@!th%!'nl'!%-YI?SB!1:/%Q!%3/+eQ>A!'6[$B~Q>FO!&&f$C0Q!%-p$B~O2SC!s9$2!s\&=jQ2Of2!%4=$C3!%?~%OQC3!&Z<$=AO!'7I7SC4f0!#p%+!'RM-RO3SC!y~<!tF&6OQ=NO2SC6Q2dQBwQ=4O2O2eO:!yy6>~Q?0!{a]?2Q?3!{aQ>uQB2O2SC7!{a%C8!{ao!z5q>yO3SC9!z5NC9!z5]!uk&!yW4<|O2SC:!yW,:!yWAQ!y9G>u!sv%C7!y6-!#xJ%Bu!5e^$5M?SC!4{$$!%3='!#6K$5!s2$f7p+04Kfaf`!#EJ%!$tCL!%4P$Y!%In%X!#~D$C<O3O5SC=!%4a2!$722C>!%4d2!$722C?!%4g2!$72,C@!%4j2!$722CA!$727@|O4SCB!$6}:@}O7SCC!$6q:@~O7SCD!$6e:A0O7SCE!$6YS!%4,+SCFQA3QA5Q!%/a-!%/O'!%/8$A9Q!$1&%!%+`&SCGQA;QA<QA=QA>QA?QA@QAAQ1WfF!#m5$CH!$Ej0Gp+04!/p#%4!/p#&fRO3SCI!sM-1p+05!/vu%4o!sM0J!#oi01XfIQ!$yI+CKp+05!/o#%50!s`0L!$$2,!s`%!%eI,SCMp+05!/u;%51!s`'SO3SC!#sl,!s_%K!s_/OO1Q4KfKO1O3i3o4HRC!#L9$oi3p3HM!s3%!%%4$!#Ld%i3q2s!#G4$q!s8$!#Lp~!#LpA!#Lj&!#K],!s%A!#Lju!~^M!$~r$d!wm&c!wm&O5SCP!#v=-Hp!$,|5CQ!$,|-Ip!$,|5CR!$,|-Jp!$,|0CS!$,|-!z%$!$,|2CT!$,|7AMO4SCU!$,n:AOO7SCV!$,a:AQO7SCW!$,T:ASO7SCX!$+QS!$v'+SCYQAWQA\Q!$p5-!$n~'!$nk$AeQ!$#M%!$lO&SCZQAjQAlQAqQArQAuQAwQAyQ1WQAz!|,&[!~`0!#zx%:!x/%69!x/&p+01^O3SC\!~d26;!sP&:!sP3]!~g3QBr!}M/^p+06<!sd&;!sd3_!~k3QAEfo!#{klOVSC`!t]/ap+06!&>s%6<!t]-_O3SCb!%Y%&KQAEfp!tXmOVSCc!#U['o!s+$!$ZQ$!#Ug'!#43$!$c_~!$c_H!s+$!#Ug~!#Ug~!#Ug~!#Ug~!#UgaRfUp+04Mp!#Ul/3p!12R4!#Ul'!1u7$fp!2#o&^p+!2R7%J!#Ul1!{P$!uc'J!#DY%C=QC>QC?QC@QCAQCBQCCQCDQCEQ!#@T-!#@%:!#?w$CIQCJQCLQ!#=q+NQ!#=_$N!#=_$pB1!|=$!#=P2!#=J~!#=J~!#=JtCPQCQQCRQCSQCTQCUQCVQCWQCXQ!#9D-!#8q:!#8f$C\QC]QC_Q!#5X+NQ!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_hV!#4_%V!#4_~!#4_~!#4_~!#4_~!#4_2V!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_g!%y4DNVSCd!#dNT!%x/$?XO2SCeQ5V!/Wz,4Q14Q!1uw'CfO2SC!+:4&O6!$v$<F!sx%QCfO3Q6f!#Q~$!$y>+!$M;'Yg05O:SCh!0e\$4UQ1Y!s/'G!&+M+X!#Nj-iO1SCjO1e!#7i~Eg05PUSCkQ1GfKO1Q1GQCOO1SClO2QCkQClQClO2!#8%~!#8%~!#8%~!#8%~!#8%,!wb$!#Uu%Cc!y8/mO1SCnQCnO2!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$dZ!#f+%!0[m$O1!2\Z$52!#F5~!#F5~!#F5~!#F5~!#F50Zp+06=!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7d!'\F-!%>AB!%=GUg05QiQ1EQ;MO2SCoQ5!4#\O!-[K,O!3oiB4Y!#?M$:3!0SL8!sM-L!#{f%!%ui$O1SCp!$pX$Cp!$pX%ep+02R!#8+~EQ4^!#W-%^!#W-~!#W-~!#W-~!#W-~!#W-2^!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-g!+[<X!2x\$!+[91!5IS+!+Z90!5VS$!$:d+!2d+'!+[6/`!+Xc4!+[3;`!sx212>!+[0_i!uE1!s;%j!uE4!s>%k!uEB!sL%l!uEH!sR+!uE3!&MH%!#<OZS!#[~T!#[s5!'f$&!1Fy%Cq!#\$&rO2SCs!#=''!$Bl%!-9}92O6SCtO8!tdh!t^$!tW,uO2SCv!tW4GO8!#><<!wS$!+~@1^!#]{,rO3f!7+S%!s<-uO3f!%,L'!wj$!+~J+!%,9+`!x=+SCwQ2d!s8,Q6!4k='!s@3!,T9$O2!#?h,!'}@~!'}@4!uu+1Yg05RLSCxO3!uL3Y!uL%y!u2,!33s+!vL0!sk$SiSC!6jP%!sY3!v#%!vi'eQ4_Q1Y!sF&XO1!s9&CjQ4`QC!}P$eOD!%S|2!&RV$2g05UDSC{!'-k%LQ2cQ?peSC|O2SC}!&sy/V!&sykWO!&sy?!sE,!%Ls$!sU-W!s62[!sV2G!sF2!&sy6W!&syNg05UbSC~Q?UQC|!y~$1Q1d!1&4$D0fHQC|O!+s-$@QD0O2SD!1B=+C}QD0O3Q8Sg05V!vF$fMO2SD!&Un-7p!%YY&SD3fMO3SD4Q!0mN,fM!0mK$D5Q!0mC2fM!0m@$D6!0m@$D7!sD3qO2SD8!0m=$D9!sD3!6V,1O3SD:O2!u&$SD;!sT3uO2SD<Q1wO3SD=Q2FO2SD>O2SD?O2SD@!1F1+_!w,$!7%k%!1F4%f0!u5$pB012JSDAp+04IQD5fEQ1cQ59Q5:Q?q!s2$IQ?pQD:!s/&1!'z0$pO1SDBO3O3SDC!~N%O6Q8SQD7QD@!tH3k!tH11m!tH,Dp+04EQD6fEQ1k!tH-kQ!t#29QD?!t#3q!t#2s!t#,Ep+04AQD8fEQ1q!t#-q!t#3;QD>!&ld$!vf$!t23u!t22w!t2,Fp+04=QD<fEQ1u!t2-u!t2/!sv2y!sv2z!sv,!|>$9Q2EfEQ1y!sv-y!sv-!,kP,D2e!zZ22KO2SDHQ!0so'!6jr6M!0si$DIQ!0si7!6jZ'SDJ!s^3VO2SDKQ!0sf'!t,&SDL!sP3ZO2SDMQ!0sc'!sP+N!sM0_O2SDOQ!0s]7!tW-PO2SDQO2SDR!{?4!6nP$!vp-!ur'!6kR%!v|%p+040QDHfEQ2K!vy,2K!x}3JQDR!t03N!t05!vU4!6l>'!t>+3lQDIfEQ2N!t>-N!t>3LQDQ!t>3V!t>5W!uH73hQDKfEQ2V!t0-V!t03NQDP!t03Z!t05[!t08dQDMfEQ2Z!t0-Z!{E=!6dd$!vI4!xG1!vI6cQDOfEQ2_!t5-_!{\6!y},!{L'QC<!{J3!{@7!sM%!0qA1!{1'!sj7!zz&!sA-!s>%!zk6!t&-!t~&2e!tw64<QD3O1SDS!u#H!sM$!u#;!sj6!u#'!sA,!u#=!t&,!u#,D4eO4g05X=S!6\g$!#;S'fMO5SDUeQDUp,5CCOREf8p+04Zf:fNf;Q!$_2X\f<!&l\6!$]p-ZO!&l\3^!sJ$!$^7'!$^s2!zF$^O!&l\5`!sE$!s_%^!&l\'^!$^m3!$]b+_!$^j3!$]~/!$^g1!sB,a!$^d3!$^a/c!$^aO!$^^G1F!#BO+!5J^'4!5J^+!&dY'!#`0=!$^j052fRO3fUO3!$^\23fS!s?3Q!$^<$4fT!s@'!$RA'!$]t$5fUO3f!&qS/QCOp+056fV!ws$!z1%!$]|%L!#{x,DVp+057fWfkO!%Q7,!sO%M!sO/WO1Q1YO3i3r2H!&av$ri3s3HX!#ah$!&_q$!#b@~!#b@g[Q!#aQ71!#ac6!$^M~!$^MFgp!6W\$!&^A0Hp!$]61e!y%0!$^?$i!sK$!$]V'!$^<3j!sK$!~#1!$^9%k!sF$!sa%i!&Z]'i!$^63!$]'+j!$^33!$]G/!$^01!sB,l!$^,3!$^&/n!$^&O!$^#G!~$-63!~$'63!~$,!&Ki&!#fa=!$^22=!$\k%p+0!%\R$!$^#0>!$[S%!sE4Q!$]a$?p+01`!sF-!~;,ap+06@!s?&p!5|}$!~A/mp+06A!s?&!~D2QAEfq!$\`lOVSD!$6J-DYp+06Bp+!5~E$27O5!#if%1Y!#ia%r!s+$!&8|$!#im~!#im~!#im~!#im~!#im~!#im~!#imKUfXp!'An&Op+0!#dK$6p!2_q/?!#i|/2mp!%3}4Qp!%3}&Lp!4;A'!|,$!ui,0OLfX!s2+;!'[YNfQ!7ZD$Q?KO2SDZf!2bF7f;p+04]f=O3SD[f!'tV3D[!'[+F!tfPRQDZf?!t[8<p+04^f>O3SD\f?!t[4\!t[E!'^tR!3jC%4!3jC:!#E4%!tg$!#E9$\!'^q4f=!sK$f?O!+';M!vIFTQDZfA!vI8>!tj$f@O3SD]fA!vI4]!tW?!tJGUQDZ!7[-'!s:&3Q!7`}'!t[0?p+04afAO3SD^f!'ll3D^O3f3!t[9!wvS!3hE%4!3hE:4dp+04cp+04!&vT$4`!wv6A!sK$fCO3SD_O3SD`!w|I!vO?WQDZfD!vO15!vO7D_fDQD`f5!t@3!t'>XQDZfE!t'16Q2;f2!wT5B!u}$fDO3SDafE!wT4aO3f6f2!tJ/!wLS!3fx%4!3fx:4hp+04gp+04!3fx$4d!wL6E!sK$fGO3SDbO3SDc!wLI!v>6ZQDZfG!v>18Q2;f4!v>5D!te$fFO3SDdfG!v>4dO3f8f4!tV%!t95[QDZf!'VJ19!7j0%1O2f5!x]3bfHQDcf9f5f1O7!w1S!3fH%4!3fH$SDe!w46lp+04kp+04jO3SDf!sV%!w75I!sN$fKO3SDgO3SDh!w7H!uv1]QDZ!7^9'!s:&;!uv&3O2f7!w85H!ti$fJO3SDifK!w84iO3f<f8f4O7g05Y]SDj!vBPl!vB&k!zM,SDk!vB1op+04np+04mO3SD!vQ%!vB6Lp!&7s&!#7qDf=QDj!toGk!to&j!vU1?!#6N8!tx,!uS$!|O%j!tz6Kp!'6r&O3f?!tz9f9!tr$!ti<j!ti&i!ti1>Q2;f:!ti8!td%!uM$!ti%i!ti6Jp!'8~&O3f>f:!ti/f5Q8S!tX&De!tA+=!y[&5O2f!+;q$SDm!|V-!{=&Dhf=f9f5!yB$Z7SDn!sn2_QDZf!4LK%DmQ@PQ!'d1028!#q<%oQ?!1ly&28O!'d10Do!'d1'?jO!'d1/Dp!#_h%!su-!'d1%28!'d1$?!}>$qQ6eQ1@QDoQ!'d16k!&Nv$!y&2a!'ig2j!'igC012JQ@SQ@T!t?&@R!t?8lQD!{l$!|5%SDr!tC+b!'eM1k!tB;SDs!tE1DpQDq!#gR%?j!tE8m!u^%l!u^1c!'eU2l!u^HfRQDo!'ff,!u;/Q@RQ!tn+f0i3t4Hms!#OU$!5JD$9Q@D!%Tu,?j!s3,f1O6g05[!72f$!#6S0!wt%K!z>1!yP'Q!$Ak%j!$Ak&DtO2g05\b!#7H3!#6x$uQDg!sq$fL!ss,!#e@X!~Z%!#e@3!#5=&!tC$!#e@4!#5a$!sE%l!#e@35!wt$o!#e@55!%A;$!s_%o!#e@'o!#e@<50!#e@<51!#e@<52!#e@?54!#e@~059!#Z>&59!#e@^CfcO3ff!#e@4Dfd!s?3!#e@%Efe!s@'!#e@1FffO3fg!#e@5Gfg!#Yz-!#e-$Hfhf|O5!#7`+QDWp+05IfiO3SDvf!#9F3DvO3f[fWfSO7g05^@SDw!70I$fNp+05JfjO3O1!s9%!#e}%N!#Z6+!sI-O2i3u5HPOSTpB113u!s+$r!s+$!#f&~!#f&ml!#;x&!s%C!#f&~!#f&H!&z$'!#f&469!sF$!}g$66!#f&46:!sK$!sF%7!#f&46;!sK$!#f&66<!sF$!sa%:!~j'6:!#f&<6;!#f&<6<!#f&<6=!#f&?6?!#f&~06D!#f&'D!#f&_Np+01o!vN$22!#f&4Op+020!sE6!#f&%Pp+021!sF-!#f&1Qp!6&C+3!#f&5R!s?&!#3-,Yp+06Sp!0V$&H!#34/!#fH'r!#fJl!'MA-p+06Tp+025O3SDxp+026!#4@3x!#hJ$g!#fj&1_O7!$/?%ACg05_WSDy!#4?-QAEfs!u%mOVSDz!u&1U!tx$O3O1SD{O1Q!tN+Dz!sE3|O1SD}O!#}a'!#3,$g05a9SD~Q!se%~Q!sN$E0O3SE!5JY&7wQ4N!s?&2!s1${O1O2Q7wQE2QE2O2SE3O3SE4!'ki$ACQD}!-]w$E1QE!-%?$!#4D%E0!'{D'E3O2O4O!#i^$u!s+$!#jH~!#jH~!#jH~!#jH~!#jH~!#jH~!#jHWffip+04ap!#du/Gp!3-@4Op!/%g&>!$UA&!3gz$2p!$UA/]p!4XP'fuft!v3-Af0OMg05b]SE5p,1v!$6|%j!$7-'!s00p+04h!#KB+h!+3,'E6!%wD1!stME6!%wa$!sYM!tI&4!+0{$d8SE7!s`1!sG$O3!$WeX51O!$We45!+2w%!$We25!20z$!$WeA54!$WeL54O!$Weo5=O!$We45!-ju4!s>%?O!$WeE5@!$WeL5!-jo5Q1!+#s@!$l5?!16E$U!',iA!tc$;SE8Q1EQ2df0f!$TG&;SE9f0!yB%!u}$1!sX$!$S`~!$S`9SE!%w70!,W+%@Q!-i&547O!-0m-!%wI<!{5&!y:-=oQ=p!-dH649O!%xE;!s+$!&$A14Q7xQ@eO1O2SE;Q3RO2eQ@fQ!$Ua$3\Q=4O2SE<Q2dQE;!t8+O2SE=O2SE>!#D^%2!'aO,!sY%?!sY&3!#DM$!sM,r!sM0@!sM&2yO!&bW+!$Dh4!22G$EA!-?x$!sY%EA!#EQ$O2!z;B!,Q3W>!%x=/!%yXAn!{#0!{%CQ1!#b^$dQB~Q>B!uG%>Cf0!|c&!5K5$!w2+!{3&SE!$tN&1eQ63!&$F$EC!vf&DQE=O2eQE>eO3O=QE:!&/::!'1h345O3SEE!zIH!&/O9!'1h647O4SEF!zLHBxeg05eRSEG!z9-NO2SEH!vF$w!z9-!yd0!z3+!sS$I!sS&!z3%SEJ!z67!sP$K!sP&!z60EA!,z-$!sA%!yv'SELO2Q@fQEJQEL!z&v!#5V$!-hR'!zWBZQ54!,vy-!z&Jf0Q>!&i>%>mQ:g!z&1!ve&O1SEM!z,'NQEJeO3!ye=!&,>$!yP\!&,>$!y8JC8eQ!y3/!&$y,!y0B!sP-!y,'O!y,6!sM-!y&3!sA-!y&,P!y&&OQEP!y&|!,r<'!sSA!,gS$!y&X?!0k^$Q?:!y&0Q!xu'QEO!xr&g05elSE!7g=$DtQDtp!#f8$O5eQ!s=&2QQ4<QDuO1!$N^$4<QDgO1!#CD%!sQ$f0O<O=!$Qb&pB013ui3v4Hms!#Mn$vf1!5Xw$1!+Tv$10!5]t1!s+$0!sL'!5YY$!sL%12P!sL11!sLH2!sL?212HpB213ri3w2Q!#On$w!s+$s!s+$o!s+$p!s+$!sV$31i3x5Hput'!s5$x!s+$n!s+$qi3y2r!s>%yi3z2M3!s2$zi3{2M2!s2${i3|2M!t7%|!s+$!#kx%i3}4__rc!s:$}!vK$ti3~4Hinv!s4$~!vY+1!vY9i404Hfr1pB0140!sTE13HR!sS%1!sSE22!sR&!vnDi434HsokpB2143i443Hfb!s3$4i453Hv!s3%5i465Hpin!w/$46i474Hsc!sk$47i483Hs!v'$4!1{v$M!$#7R2!#x?%1!#{s+!#x-0!2|Q$p+043!#lY$1Q!2|V2Q!63N%!2|W75!2|W-4!2|W-3!s[$SERO3!2|X@5!#Yk/44QERO3SES!2|XTe!s/$K!s+$L!s+$M!s+$Np+03if0p!3B1'f3f4O:i492R!xL$4!+^Y$45Q6|O1g05g>!u~$sQ!3-&$i!uC&TO1SEUQ5;g05gZSEVQ!,gu$!s:$O3!s4'TQ<n!$r&%h3p-0QE!1zg%g05hUf0f!u''!2kT%g05i!sc'!tB+!#sj$SEWO1SEX!t-0W!t-$f0O7i4:5lemma!u<$:g05iiQET!#hp+^!s}'t!zr%!s`$!3@3+2f1O3O1SEY!#MN%!s@+1f0!3=d$!se'!+cO$<nO3!sQ%SEZQEY!sF,!+d:$!sF,g05jJ!tC%!+c;8!ux/!t}&EZpB1!s;$112P!wx%j!6Co%!#3%$!/V[$!tB$5;QEU!'VH$!s4%5:!|-S0!|-%3o!|-;!{z$!zV$!#ef$3o!|--f3!{x63!{x/2!{x/1p+03nO2SE[!{zC3!$L2,E\!sp%!s\%!{zS!s-$J!#bJ%!399$!-st$Q1MO3SE]f!'4n+p!36T&3!s93!'-b&!s;0!3,8+!s=,l!s}&^p+03gQE^!34|/5\!3'fV4!#3#03!vm&!%O6%!3,o741!34>-!4`7%1SE_O!$~C,6~!#VL$6~!-9>&45Q1OO!#ep&2nf4!vI,!{}&5!s3$!z^$=pB1149!s2$KSE`!s/$L!#sd&012O!30FP!xW'!yD&!uU?0!uU%75O3Q77Q45Q73!u-+7!9/'$Q7!1J3$=!#57$p!#5r4+03!$'6$3hf7f8f4f2O!&Hd$!6C@0!xG&!xs5l!xs1!sU-m!sU7m!sU,!s;,n!t{$f0!s80!sb+4!6MX/!yYS!36w&!vp%4!vp?3!vp%!y8$!x97SE!'9M&!t[+!{O$b!t]KESO5SEc!tI0!2`T$2!ug+!&P&$Ed!$lC&!zf%Ed!zf%Ed!zf-Eb!x^+E!':~$!3Pb%Ed!#5F$!3PO'3W!3Or3!3SX&!uQ$HSEeQ1b!2/U$!3Ou$iQEb!#\j$2!#Dq&!y\@o!#7P%f9f:f6f4!y\1!xF-Q!xF2!6nr%!vz,Q!vz/fQ!vN<Q!vN/g!vN2g!vN&g!vN/f!vN,g!vN0gQ!uv7f!uvk!5{x=I!sF=!3V5%=!u1$]O1SEheQEh!30o&!2v3&!,HV%3m!%2#j!,yS&!%2#9!sE-4I!sU2W!s62[!sV2G!sF2!%2#5!sE/!3Hi$!#6~$!39q'O!%2AHSEiO3SEjQ7DQ<nQ7EQ7l!,u1+SEkQ!35{%5jkSEl!/WW+@bO3SEmQ<lQ8oQ6UQ6QO3SEnO2SEoQ!2y51ElQEmQ<xO2SEp!sC'oQ7pQ69Q4FQ7FQ7aO1SEqO4SE!36h-EsO3SEtO3SEuO3SEvf!#BW+Q7tQEi!36t'Ei!36t-O1!2{x,lQEiQEk!36v+EjQEoQEu!{q'!6x`-3!7,v03!7,v02!0;9%!s=%G!sV1!s5'!+yN/!t{&2!5ev%40O!/v'&!7,x%!#5i%!#89&Q!5Jm&41O!$tI&!#nr$!s|+!1\>%!sw&!+zs'1!2fI&!+yF$9!6Wt'!sj$!6{/$1^Q:ZQ2rO2Q3LQ3PQ3!-Mw,!%JJ$<!uF+!s5'Q!/oM+2!%Fc,!'bl,!s5&!62f'^Q!2[o$!%%]$<O!53f9!si'f!s5,Q9y!sO7>!sO1>O!8W_3!vS&!'`4%d!s5,!wT2!sU+n!t@$!#5p%w!#5`%w!s}'2}Q36Q3>Q3EQ3[QECQ>F!~v,2xO!2D^=!%La3KO1!%La4LO!#q[2!s>%!5hA%!#sz@4N!%LaM!/#C2!#sz2!#sn-!#`'-9fp!,%/$R!yw'!s6$O2Q5j!vd0R!vT&!u&0!&ncw!&n6Ll!&n61O7SEx!&f|_!/@L1@bO2O3SEy!&nI0!+{&$UO2SEzO3SE{!&gEM!sf,QO2SE|!&gP`1NQ!&n?$2Of!8_`$QB~O2O2SE}Q!&ny':O!u@$SE~!&gu$!u1$F!6:a$!s8&Q!&gt=f0!{|,!-~l'@!#t}&i4;7__sat6!tu$4;i4<!s7&6!s7$<i4=!s7&7!s7$=i4>!s7&8!s7$>i4?!s7&9!s7$?i4@!s7%7!#[F$@i4A!s7&1!s7$Ai4B!s7&2!s7$Bi4C!s7&!tg$4Ci4D!s7&!vd$4Di4E!s7&!tx%Ei4F!s7&!tx%Fi4G!s7&!tx%Gi4H!s7&!tx%Hi4I!s7&!tx%I!w+,63!w+%F1Q2!8q9,!w3%2!w3'!s?-QO2SF3!&kC%SF4eQF4ei4J3CfZpB014Ji4K3CP!#Z4$Ki4L3CI!s3%Li4M2CS!s2$Mi4N3CZP!s3$N!#Bs$i4O4Hput!s:$Oi4P7Rhold64!s7$Pi4Q5R!+4P&4Qi4R5R!+3E&4!$2I$!$4Y%i4S5CTOT!tE%Si4T6Cflush!s6$Ti4U3CWB!s3$Ui4V3Csp!s3$Vi4W4Rl!,C6$4Wi4X4Rpt!s4%Xi4Y4Rhv!s4%Yi4Z4Rnx!s4%Zi4[3Rpl!s3$[i4\3Rn!t:%\i4]4Ro!uJ&]i4^4Xmsg!s4$^p+01jf}p!8IX&Fp!8F;&Vp!8Mo&Jp+037p+!4|22!89K%fuftfsf7f6p!4qO43p+02hOH!x\,!#?u%pO2SF5!xg&6!s?,8oO2SF7!xl$!xi+F7!|w%2OQF5!/1m$F8O2!3=Q/!#@W$o!#@W/7rQEtQ!3PE'l!3PE/WQ!3Bf&!3B^-8HQ!3BQ&3m!%:N%!%RI&3n!#GHko!#GH@o!#GH1o!#GH1o!#GH1o!#GH1o!#GH@o!#GH1l!#GHYF9!x7&:!3Bn-Q!3Bb+Q!3B]+F9!3B]'pB!3BW3!x+$7r!#E]0pQEs!%dwY5O1O2SF;!#??26!#??97!#??4SF<!#?B58!/>b5F=!#?E;8!#?E4SF!$4DH!#?H$:!#Bc$F?!#?K+:!#?K4<!#?K5SF@!%ei5!'|6$FA!%el2B!v74!s>%C!v77B!%eo5D!v77C!%er;D!v77Dp-!#e?&!'$NUz!#@PB:S!#?OI!/4$&!#?DS!s+$U!u<,C1Q1Nf3!#>m'<w!#>m=!s+$U!1$j$F!$&`$!'-J72l!2PB~!2PB@!#7n%!#7X/nO2SF!3WC$!#7X+!/7j$Q!#7M9p!~G1!#R5'!#7R/!5'#/!s/+fk!#[>%!#ij+!4#p'!sI'!3a1+!#3DLF;QF<QF=Q!}UJF?Q!|o+FAQFBQFCQFDQ!$=8aV!$=8J!um+f0!uf%!$,{%!u{'!$=4~!$=4@Q2n!wc,7{O2Q7|!s7/Q!3cJ$!3<117{O2SF!0ls%!sB282O2SFGO2Q84Q3MQFF!s+$GQ85Q3MQ3M!3c'%3MO2O3!-gi@!yg4!$ju&!vV'!3ba%Q!3^;%!yX~!yX$8BQ8CQ8DQ8E!#7U5C!#R|0!#6:,!#7R5EO!$EYE4F!%v@MF!#8|$HO!$E\O!-hkPYQ!2U#0x!#6iB!xK$^Q4sQ:y!yE%!5UP%!#;K2!{w1p+03GO!%rl~!%rl?i4!3$X+4!#Mo$_i4!3$X+4!#Mr$`!3aZ$!#EoHF:Q69!#BVDE!#BVAErO4eQ!3^&$Ej!3^&$!s$%!3\v'!sO%!#c9%kQEvO3O4SFIeQFIQ!3]~03mQF9!-OA$7:QE!#co'!#cd'!s8+o!sw,!3^A,!s$%SFJ!3^G/!s|$QFJO4SFKeQFKQ!3^B03o!%ou$FLQ!3^:53o!%ox$FM!%ox$FN!sG6qO2SFO!%o{$FP!sG52KO2SFQ!%_&$p!#c'%1O3SFR!sS6NO2SFS!%_44!s_'!%gv$FT!sa6VO2SFU!%_F$!t60V!sS6ZO2SFW!%_X$!sS0X!sS6_O2SFY!%_m4!tc2Z!v<6~O2SF[!#pI$!wV%!#Eo$\!sY%]!0@O$F^O2SF!t5$`O2SFaO2SFbO2SF!wc$d!3^G$aQ8SQFNQFdp+03]!s4$PQFcp+03Y!s4$RQFbp+03H!s4$TQFap+03D!s4$VQF`p+03@!s4$XQF!tq$<!s4$ZQF^p+03;!s4$]Q3Wf7!3^GAFLQ!%zm,3o!%zmk0O!#OJ>!sE-!#hS$!sU-W!s62[!sV2G!sF2!%zm6!sE,F\!#O@Ue!3^W5FM!vH&FeQ!3^O4FO!sD-!3^G3!|F%!sD&!t$5S!sD-!3]}3!{r%!sD&!3]u3!{c%!sD&!3]m3!{T%!sD&!3]X3!{7%!sD%!3]X@FfeQFfeQ8wQFe!y>%8zO3SFgeQFgQ8SQ!3W$$!3VS$!3U~$!3Ub71!#<A$hQ2f!s8,!3Pa$FiO2SFj!sa$!3U,6!sa&k!sa$Q!sa1lO2SFm!s[0!#p-,SFnQ!3U,'!s[,oO2SFp!t81W!s[-q!#ml+!s[$IO2SFrO2SFs!s[1[!s[-t!#oC+1!#oC%SFuO2SFv!tm1G!s[-wQ!3Tx'!tm,xO2SFy!v,$!3TK6!sa&zQ!3TK'!sa,{O2SF|!s[1np+03n!#4e%}O2SF~Q2fQF}!uO%G0O2SG1!#4v$G2O2SG3O2SG4O2SG5O2SG6O2SG7O2SG8O2SG9O2SG:O2SG;O2SG<O2SG=!3T^,!#WaY!,Y>$G>!#Wa29O!#Wa8:!#C|4SG?!#Wa5;!#TP5G@!#Wa;;O!#TP4GA!#WaM!#sF%G!#vj%!s9$!#Wa4?!#Wa6GC!#G25!7SF$GD!#G52E!v7-!#F%/!sp$E!#G%5G!v$7F!#G+;G!v$7GQ:KQ!3GV6!12r~!12rlG>QG?QG@Q!xAJGBQ!w[+GDQGEQGFQGGQ:VQ!3?z&!0It1N!3?i~!3?iIG=!s/$!3?iQ!v:l!+l%8L!y7~!y7~!y7[fQ!38m9L!38m~!38mIG<!s/$!38mQ!y7s!38m1M!y7~!y7~!y7[pQ!3529M!352~!352IG;Q!352U!v:l!1nS%!3351H!y7~!y7~!y7[xQ!30$6!u{~!u{C!y4%FjQG:!s/$hQFip+01Y!v<~!v<:!$Zq$!s%;Q1E!s%B!1Hr1;e!1l1&!30/'l!4p-%SGH!1I3&GI!s^&!s/8!#aQ%!#Pg&SGJ!#a\+!1IT,!s+/;8f4!05-,GKf;!1Z:1;!2d1%!s?+;j!1k|'!s+&QQ1Ef;O2SGLf;!st,!s2/O4O4SGMf!tX>f!sb;SGNf2Q;v!sx3SGO!#d%B!'8>W!6@+&!6cw$SGPQ!7NI-O6SG!/c9+!tFn;T!t60SGRO6SG!2}5w!,4S$GP!t9+TQ;HO7SGU!t<}!6C3+!&@x$!tI'V!2@d$GW!tIC!#y8F!t2'2t!x%%X!2B\+!,5K'!t5_!vW&X!srJ!vL:;B!2Bg$GY!w5~!w5%!3%L,GZQ;LO7SG[!u,[!2Ck>!s@;V!{[Bm!&zA1O!31&~!31&&|!v4-\Q;yO7SG]!tD~!tD%;!tD-^Q;zO7SG_!tDw!30L-2RO2SG`!tG+a!&hd:FO6SGbO7SGc!tbC!$'l9GR!$EXW!#5N%!%3QH!sS&!&iu$!7`m&SGd!yV-SGe!u7+;XO8SGf!1V<$SGg!1VG&SGh!1VTy!2HW%i4a5__x1!$y$$!6Vp$!&k%&B!1lZ~!1lZ'!s%,FQ1E!:nA$!'K3+SG!9,[%f2!s?3!+r^+f<O2SGkf=O2SGlQ1^QGkf?O2SG!8m\&2Of<f4O2f9!$Tn&!sS%n!sS$n!1WV&GnfE!s0$fGQ1^fHQ1^fIQ2ff=!2I%7!si$ofKO2SGp!sf$ofMO2SG!,_9&:Lf=O2fOO2SGr!$hH'f=Q!$n|/f=!$hU2f=!4{v1Gs!tT%!1nnVSGt!sMD!$3%0!2J,Q4a!s2$!1oIf!33>6G!$X%%SGu!#g_+E!#g_&Gv!s;$np+04B!#b-%!+BW%GxQGw!sV-!#g%$!}f$!t#+!1RDN!t1%!#kY$EO1fGfIfMp!9mu&ip+021p!8W}%!5dJ$Kp!1p>/!tD$>OR!}m$!#Qj~!#Qj@AQG9!s/$!33lQ!#^4s!33l0J!#Qj~!#Qj~!#QjV!#6$`!#NT4u!2ev0HO2!#Nn+<5!#wg%!#NY$y!#NG&!s/7!#NY1!#NVC!#M&'<!#M&,!#Nh,!s>0<!#NX@<O2!sU/SGzf6!#NX0!#NU=GL!t92!s2,!3X2-G{!tT+!s+%!#PM&<Q;4O4SG|!sF+!s@'7!34}M!#N0D!#M?[GT!#KG%}!sg[V!1p?^!#@|@!2h`$<!#AQH<Q!2i5P<!6j'Z;C!1rC_G!1rC0!sdRR!vhX!08/';pO!1v}H;qQ;V!#KVH!#JZD!#I^D!#HDD!#FU,!35,6!#FL~pB014ai4b5__x12!s5$!5E7$!#FRT!#7Ga!#CN$;!#F32~Q!#F6$Gnf>O2SH0!s3&!2gZ%2df<f=O2Q2df=f9O2O2Q!#E{'D!#E{'!$FC$f!,@i$fQ2Of8!s\%m!sI+I!#F'%GpQGqQGrQ!#Dq'0!#DqT!#Dn~!#Dn&4b!s8$!3Q-`B!256%GuQGvQ!#D/2!$+m$!s0$I!#D9>K!#D9J!#@L%!#D81Up+01a!#D80J!#D8~!#D8ZFmQG8!s/$kQFlp+01Q!#hn~!#hnx!#gc3!#f<3GN!#>A-!#g_6v!#=t~!#=t0!#cAD!#b@hUQ;l!#b0%F!#a<I!#<VD!#a?D!#`C~!#`CTF!38'0H1!#;n1!#Y_&SH2!#:9~!#:9+!s2$!#YV~!#YV=GiQGjQGlQ!#Xd-4f<!#Xd%!#U|~!#U|dSH3f!2FJ9!#8:9!#80hQ!#UC8]!#81~!#81opQG7!s/$nQFo!u6$!#81~!#81V!#RQY!#RH%JO2Q!#yn+H4!sM&!s/8!#R;[7!#R;;G|!#R68Gz!#Q9-!#Qr/!#Q9,!#Q3,!#9y~!#9y2!#PPZ<8!#PP^GV!#NL^!#n}@U!#Q6TF!#Q6K!#<]E;l!#wg+F!#vsd!#Q,\GZQ;R!tJ]V!s@<y!s@<zQ!#<F3!u&R\QGb!sd]^!#s0:GO!wL]!#t-<H!s|0!#qj&O!#R@~!#R@3p!#R7^B012xi4c5__p!#rV%c!#7Hh!#R<$H!'^V+f;O2SH5f@O2SH!8gg+!#RY$7!3:}%Q2df5f>!#RS$>f!0SW$!#@/'>f6O2!;[k$^QH7!2_k&H7!3;0%fJQ1^fKQ1^fLQ2ff>!#q`7!t?$8fN!sc&8f!0n6+:Lf>O2fRO!%Zy+f>!#qW1>!#qW3>!5ga1!tH$!3<Fe!#BY}!#SgZ!s+$x!sh$c!#Bb@!%I/'E!%I//!#T6=!sU,!#C+^!#Cr'!#C+$fN!#T90]!#C-FU!}R$!#C-~!#C-@sQG6!s/$qQFr!$D7~!$D7A!$_v'!we$!$ZL,E!$WJ$!sD,p!:hq%B!$DV~!$DV~!$DVS<0Q!3:I3!v5$!v31!4Mh~!4MhGFvQG5!s/$tQFu!yc~!ycCGv!yS,!}J$!yE~!yE~!yE[3Q!37p3!yE&!v3~!v3O!yE&yQG!s/%wQFx!#P,~!#P,P!#?TA!37y2{!38&,!6;v+SH9!#Og&!s/7!#OyY4!#z8-!#Oy/:Q;i!4/J,;jf3Q;gO4SH:!#z^?;2!41U:!#z^/H;!sA/!#z/~!#z/GDO7SH<!#Ow]HO7SH=!#Ozv!#OM$!39_,!37>E;!tXD!#d0}G\!#O__^!#O_^Ga!3bZG!#x%,!39T4!#Le~!s+$!#LYN!#L5YFQ1Ef9!#w[1H>!#w[%H5f<O2SH?!s3&>O2SH!1$8%f;f4O2f@O2QGkQ!$?%$!$>T&k!$>T%!#KS%!sj$AfG!#KS%AfI!#KS-!sD$BfK!#KV-<!#KV1<!#KV3<!$>/1HCQGk!#KF~!#KFN2!2p`ZKQGuQ!%qS&!#Jt3!#fsR!#JdBG!#Jd/!#wu?!#J]3!3`e~!3`e?!#fL~!#fLx!#=N'GH!#=8%D!#<~&!s/7!#=8LGK!3xt64O4SHEO4f:Q!#<q/H;!sT79!#e]~!#e]0!#;~D!#;_[;J!#d^G!#d15!#u_-!#7o~!#7oKB!#uW,!#]Ag!#7t$H?QH@!3=W$2df4!$09%!#7S$B!s0+!$0@$fF!$O8,2ff<!#\Q1HA!3pz&HAfL!s0&BfNO2QHC!sW%!#[`q!#74~!#74/!s+$!#[HJ!&&=&!#[&0!#7P9!#[5^!#7O=!#[-CQ!{&$!$MS~!$MS@TQG3Q!3>fU!$MSs!3>f0K!$MS~!$MS~!$MS~!$MS4!#:4$<=Q<>!#:%?;6!#9C%!#9l=HE!4YG%!#9g~!#9gr!40cD!40Du!$4^IAO!3>oe!3>d$!30f+;O!#u2b!#NU^^!421^GaQ!41n/!$Gt8!#=|~!#=|Q!#=jg!#sn$H5!4/c-!$Fc%6f;O!3?62;!3>[$!#s50;O2SHF!#N`'F!#N`0;O2f!3&@$f:!$G5f!#=d~!#=d5f!3?Z6!$5[9!$cn^!#9T%!#=;0!$cc=O!&n%%!s+$!#d5~!#d5:|QG2!s/$zQF{p+01]!$FL~!$FL~4vO1Q!%+dD!$Ef~!$EftGX!%$p:!$u;~!$BZhQ!$?e1!$nf,!}09!$m<'!}:aa!#GP8ip+01m!$n&~!$n&iG1Q!1rf$F~QG0!#tx~!#txBxQGwfM!#{5~!#{5~!#{5eGwO2!uz~!uzG!3FoOQ!3Fj'0!%jOk!6lw,!%jO6!6mN,I!sU2W!s62[!sV2G!sF2!%jO6!sE,F}!%jOTHG!3Fz$H!3E-%HH!3Ao9HG!3Fz$H!3E-%HI!sO>`O2SH!3E-%HJ!sO>aO2SH!3E-%HKQ!3Fz8HG!3Fz$H!3E-%HL!3C:9HG!3Fz$HM!sO&M!tI>dO2SH!3E-%HN!sx>eO2SH!3E-%HO!sO>fO2SH!3E-%HPQ!3Fz8HG!3Fz$H!3E-%HQ!3Fz9HG!3Fz$HR!sO&R!tI>iO2SHS!sO&S!ul>jO2SHT!sO&T!sx>kO2SHU!sO&U!uC'!3FuAHVeQHVeQ<SQHGQ!1Mt$!1WP~!1WP;!1O9+kQ9IO4SHW!1O<ASHXO2SHYeQHYQ<fQ!3Cs'!6bN~!6bN~!6bN6!s6&np+03o!&F{X!3D5$HZeQHZQ8S!3>M+1!vN&!6YH~!6YH~!6YH6!vN-40!&JKYH[Q!3A['Em!3CM$H\O4SH]Q!3B,-1Q!sP0n!sP&^O4SH_!sP><x!sP&`O4SHa!sP5<uO4SHb!t;A5;O4SHcO4SHd!si6yO4SH!6a'%HfO2SHgO2SHhO2SHi!%sB$!2|/$F!&4<$!#?~M!%sJ-!1V?$Hj!%sJ2;O!%sJ8<O!%sJ4Hk!%sJ5=!%pH5Hl!%pH/!6EB/!sF$m!#A^G!%s;$!%rm$SHn!st%!s9$!%s;4A!sL&o!u&3!'Fs&!%s>-!&9{$Hq!%s>2GO!&;M8H!v'7r!%sM5I!v'7!6J20!6BP/!sF$t!'Vf9!5xc~!5xcBSH!$?mNHjQHkQHlQ!xGJHnQ!w^+HqQHrQHsQHt!#Sz+!&>JT!2yuJ!&gg$!3@WgE!'0o$!#\E3!3@O>PO4SHv!t0$!#IF~!#IF=!#?s&!&N+$H[!&Yf$Hw!%B<$HxO2SHyQ!&N2$HwQ@b!3@O+Q=IQH[QEm!32V5H\!1~f-1QH[!1~f+H\O3SHz!1~f$H[QHz!1~f4H]eQ8SQH_QHiQ!3@;'F2O2SH{Q2dQF!7BC%H|!zW~!zW=!zTZ!3@&XEzO3SH}!$u]'~!zeISI!z_+!3@&/6UO2SI1O2SI!zl6SI3!%sw4!4f>~!4f>ASI4!#4%~!#4%uo!xSI!xM,!&sq%!2hU+I5!#47YsQ!&sx&6Q!0ic&I6!#4A>!%vR3OO4SI!xV%!#4A~!#4AN8oO2SI8!zw&!'X8%2OQI8!u],O2SI:!#4A'n!#4A6^!#4A=^O3SI;!#4A'I;!#4A5_!#4A$aQH!38/$OQ>L!zY~!zY:!'f|9!&2t~!&2tBSI<!}Y~!}Yw!0uS+>S!|yZiQ>V!|g>!&-L4NO4SI!t4%!|g~!|gQnO2SI>!-o,$I?!|g,>!2\g-SI@!|g'<x!|g7`!|g>`O3SIA!|g,A!|g6a!|g%bQHg!|g$bQ!2~/71Q!3I//IB!#LlO!}5liQ!3ED6!4q|~!4q|B!3ED$IBQ=l!2WH+1!3D#%!#I0~!#I0:!'zw$Q!#FX~!#FX@Q!3>n$!3>>$Rf1Q!3:HR!2V/R!#QR$!%b_%IC!#QR+B!#QR4D!sL&D!#PQ1I!&ev&!2[54!s%+!#5B3!$4c,!$G,&2Q5p!$4a,!s='4!s6:!$5H'4!$^Q8!s$%SIF!#6TB>!$4+C!&$u\<{O2SIG!&$p2IH!tAwG`!t64!4mgZ!#I]EI!:e~'!%$@96O6O7SIJ!#:R+@!#|\_U!yk3>DQ1R!$X~+IKQIK!#8|'f6O2f7O2SIL!s:'eQ1ef4!6l|,IMf5O2Q2ff5Q2OQIMQ!39\3!$0ENU!$tv%!|<$G!|<&N!s-&OQI!#Z;$Q!3:A/fLfNfRO!6j<$!#3x~!#3x9!s+$!2Sy>!#SL-!3::C1Q1dQHxO1Q!39}:!#ad$!39},!39o-!sC$!39a&!s1%!#<d4b!#<d$dQHfQ!2q`$H{QH|!$6$'!'O~$2SIP!tl8F2O1SIQ!#=#-R!#=#~!#=#:!#D3[!}h:!39E=n!3_0IH~QI5!2q9Q!38T+rf1!y/'I2QI6!#\A6!#Nx$!#TP~!#TPMQ8SQIPQIR!wK4!#9:%!'$'HEzQ54QE!/7o+!vZ9QIP!2qE41QF2Q4FQ!#V&~!#V&~!#V&HH}!/;3$IS!#c;[SIT!#V,4QI1!3]|EIUQ!#Un~!#Un@Q!3[G-F2!2m'1F2!3[=$IVO2!2m'$Q!2m'-F2!2m'$IW!sY$zQIVO2SIX!|s&!s<'!so%!3[''IYQ84QIWQIX!sJ3=~O2SIZ!2m'$IW!2m'KIVQIZ!2m'bF!s%$!',&$F2!3Z77QIY!#Fj}ICQ!#F%V!#DoD!#AzVH}Q!2m4RISO!%IqJ!#E6D!#DHD!#C?,!uW:!35}I!6,;+!#D,p!|3%2Of0!#_H%[f!#uN$!2oQ$I[!#Uv%\O2O2Q!#DL$!#D;&f4f5O2SI]!#D'&f4Q2x!#D&a!#Cj1r!#Cj~!#CjlI:!s+$!#Ad8I9!2pJ+Q!'PJ$1!#C_=En!2pJ5Hc!#Y^=cO3SI^!#Y^+^!#Cx5d!#Cx$e!$Br%!3V7$!38a41Q!3U|/I_!#Y^~!#Y^;>TQ!3R46N!#@v~!#@vD>NQI_Q!3Pq-1!3Pq%!#d2~!#d2:!/V]%!#b4~!#b4@!3'2%!3KA$Pf1Q!3G]R!#9r~!#9rO!3FK,!#8Z~!#8Z+>k!#Tsqn!#7A/!#78/!0a3&!#78jl!#78~!#78m@!#57:1dQI?O1Q!3Fb:!#Sd$!3Fb,!3FT-!#Sd$t!#Sd+!3FF5He!3$60O4Q!3$3'!$7y$IQ?>QH\!s/'^!s/'`Q!3$11Hc!s8'yQ!3$%-O3SI`O4SIaeQIaQ!3#~-5l9SIbQ7RQ!3#~$<nQ!3#~+I!sv$!3#c%Q?F!s40EQEqO1Q?G!t-%dQ8zQHXQI`p+04!$>`&!$>i^!4n,~!4n,H!$>i-1!$>iKSIe!3$;52Q2:Q!3$62!9mD1!s%-6!3$E1!s$,SIfO1SIgQ!2{c'!++T&8!3$O6!3$G'!3$?'!3$7'!3$/'!3$#=!3#m'E!t$'!3#`'8oQ!2|TAIhQ!2|-5qO4!s=-oQ6U!2{o&P!v31!9qd068!v+9iO!2|h9l!2|c3IjQ!2|[~!2|[DHWQ!2sKGE!2sK&En!s/&!2sB+t!sA6!2sT0Ik!ss,?]!$DA%!s|%<x!vJ&!s=1EnO4Q?^!s[$Ik!sG$!2sTC9!2sT&EqO4Q?bO3O9SIlQFJQ59Q!2s73!s@$O4SI!=eZ%?eQ!2s2$!#4+%;QIcQIdQ!2s,'HXQ!2s$$IeO2QI`!2s$/Im!2s$%!2rm<!2YK+!4lI~!4lI~!4lI6!#4A-2!#4AK!$L+0InQ?nQIlO1SI!2eN-!#;B$?qf0Q?rQ?sQI!2r\,I!,N7&!2ek'6!2NfA3QI!t4$!2Ap54!#5k%3!,K]0!2ek&InQ?y!to&qO!2:&%I!uj$3Q?|!s@&rO!2m06O!2r49!4o'~!4o'~!4o'6!xs/3!xs[sQ!xk0!xN57!xNB4QIs!xN:!<6z%44!xN:sQ!xF-s!ss&!x>9!+W$G@1!+Vi5;p+04:p+04!,BC$47!+V\5;!+V\-:!+V\-!u7$6O!2r&[!3#f~!3#f~!3#f6!z//5!z/[t!z/4!2~m3!ys,6QIt!ys/!2~N5It!y\/t!s\&!y\3!wZ0!2}q~!2}q~!2}q6!wZ/6!wZ[uQI!2r3-!~c+@5Q!2~#AIu!we/!2}e,!2qv&Iu!we/u!s\&!we1!+b=R<!#3^%;!,_'$Iv!~U6?p+!2}b&!~U%;!~U6?!~U/>!~U/=p!+#}$O!2qrS!2}S~!2}S~!2}S6!ys/8!ysYQI!2r4-!yp,8Q!2xhA!vl%!2|T~!2|T~!2|T6!vl/9!}a[w!|~0!,rq+!2qz&Iw!|~/w!vj%!|~3!wS3!2qq&>!#>&A;!w\&<!w\l=!w\A=!w\2=!w\2=!w\2=!w\2=!w\A=!w\2:!w\[x!w\/Iv!w\+!2r3&Ix!w\/x!vj%!w\0!#5ZR@!#5Z%!-1<$SIy!#5Z5Cp+!3$W&!#5Z$?!#5Z5C!#5Z-B!#5Z-Ap+04>!#5ZN!yj/>Q!2}8?!2xT~!2xT~!2xT>!s6%Ew!yWVz!~50!2xd+!2qn&Iz!yW/z!v`%!yW1!v|/?!v|&@!v|lA!v|AA!v|2A!v|2A!v|2A!v|2A!v|A!sE-!}_$>!}_[{!}_0y!w-+!2r0&I{!w-/{!vj%!w--!}]SD!}]&C!}]&|!}]6!uw$Fp+04E!}]%C!}]6G!}]/F!}]/Ep!$Il$O!2r+S!2|1~!2|1~!2|1>!y</@!#@AZl!2xC6!2r+0!2{X~!2{X~!2{X6!s6%Ho!|^V}!|=/}p!yc$!|=0!|w%|!vd+=Q1dQ!#i2$~!-#b/CQ=eQ!2r2$GwO2O3QIQ!s6&IiO2SJ0!2rB-6MO2SJ1!t7+SJ2!2r/1!tB3!x$+D!x$lE!x$AE!x$2E!x$2E!x$2E!x$2E!x$A!sE,G!#9hUJ3QIg!x$'J!#3}%Ij!x$3!#4y,!;lj%4!-AV1>Q!x72D!x7,!}=%C!$K@%!xA%!x6'!x'-!#>c$!2rN$J2!-2L4If!-2L$J4QI~!$:#%I!3[x%1!-2L&J4!-2L'I~O!-2L/J!+rb$@!su/!-2L%If!-2L$I~O3SJ!-p@&I~Q!-/l'!2xg,!2o@2F!u`3E!u`&SJ7!uc>!2oR%J4!-/j,!2~t,?QJ4!t50E!t5,ID!ve>Q6eQ8GQJ7Q8G!s}'!2w++A!s}3GQ=ef0!st<i4d1!+^z$df0!tM%!z4%2SJ8g05m\!zC&!u:,!vH-!t;3!vI$J8!u2=!#:j$!|6$FO2Q1!#;1&K!#;1%1!#;N%M!#;N$10!t#&J!v;+!sf$!v=$!2r0&!t9'!2rP,!tA$1DfXQ!$hk+Qf!<qM'!s2%!+rb0!2q[0Rp+04Q!0`O$NQ3Q!tJ,MO2SJ9Q!2qc+!sQ%p!-Vg&!s['p!wB$!-4$&f!+Yv$!/H|%G!s51I!s5,!2q^'Q!s8/=!s801EQ!2qY$!s80Z!s84[!s84\!s84]!s84^!s834!sn5_!s84`!s8+!2q6&!2p_1J9O2Q4FO3Q@gQ!2p66!w8'O3f3O3g05o4!wW/!2ud$f7f4Q6wf0f1O9!sf1Sf6f7!sc%Q!2pn0Tf7f8f6f4Q1jQJ1f0Q@jQ!2kX:J1O2O1SJ:O2SJ;!2kX1J;!1if,2Q@tf!$9;+!2kS%T!1ig+4S!2kS0!tV$O3f4!2kPP]!$:8/!1idh_!,fEI!2h_4T!zV-!2h_$!s8/!,L;$!s807!s8+!2h_/6!v'&3O3Q!0kL07f8f9O3SJ<Q@Ef6!~=+=NQJ1!sR/J<f6QF2QJ0Q!0kD0!2o\%!|V&!+R$'!vJ-I0Q!%,e6_!w1?!sk4!w7/ITQIU!%%-7a!,jPOF2!zI-0O2O1O2SJ!+3W%J!$;I+!tU-1!$:87!+amD!+{?a!0c=$!+zhOE{Q5_!+z]`!+zC'=jQ!+z-+QF!4ZF$!+z/Op!8U9-!x_6!0c='!+w1&J=!0iM?!0r0$!2v2Z!$BQ%!2sTB!s+$!0r0,!#4V$!%ER%J@!0iM6B}Q!0lL<P!uwA!0l>$J?!0f-4J<f4O3g060Q!}%$!#=V%!+E6$EQ@Y!#=o%!s?%SJAO1!#:T%UO!+E`,EQ@ZQ!sC%Z!sC7[!sC&[!sC7\!sC&\!sC3@XQ49!sC%!#<<$!sC3=!sC&=!s}7]!s}&]!sC7^!sC&^!sC7_!sC&_!sC7`!sC&`!sC-!s@$4!u[&6w!#tu&!s$1!vt6V!vt&B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt5B!vt+V!vt2B!vt<!#[#RX!#M+%!?0o7p!0lz'p!0mI,!#Z|-f=f>!-n2N!x\1X!x\$!xY+X!xY4!sM%Y!y'&C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf5C!xf+Y!xf2C!xf=!vU5Z!vU&D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU5D!vU+Z!vU2D!vU:!|;S\!|;&[!|;;!ti$!/>D/!|;0AfBfC!|;S!x='\!|;+!x:$\!x:4!sM%]!xd&E!xG+]!xG5E!xG+]!xG5E!xG+]!xG5E!xG+]!xG5E!xG+]!xG5E!xG+]!xG5E!xG+]!xG5E!xG+]!xG2E!xG;!v65^!v6&F!v6+^!v65F!v6+^!v65F!v6+^!v65F!v6+^!v65F!v6+^!v65F!v6+^!v65F!v6+^!v65F!v6+^!v62F!v68!{US`!{U&_!{U;!-{&$p+04!/6a$4_!{U0EfFfG!{US!wv'`!{U+!ws$`!ws4!sM%a!xE&G!x$+a!x$5G!x$+a!x$5G!x$+a!x$5G!x$+a!x$5G!x$+a!x$5G!x$+a!x$5G!x$+a!x$2G!x$9!uo5b!uo&H!uo+b!uo5H!uo+b!uo5H!uo+b!uo5H!uo+b!uo5H!uo+b!uo5H!uo+b!uo5H!uo+b!uo2H!uo6!zoSd!zo&c!zo;!-~M$p+04!0z}$4c!zo0IfJfK!zoS!wW'd!zo+!wT$d!wT4!sM%e!w~&I!wa+e!wa5I!wa+e!wa5I!wa+e!wa5I!wa+e!wa5I!wa+e!wa5I!wa+e!wa2I!wa7!uP5f!uP&J!uP+f!uP5J!uP+f!uP5J!uP+f!uP5J!uP+f!uP5J!uP+f!uP5J!uP+f!uP2J!uP4!z1Sh!z1&g!z1;!-qu+i!z1%g!z10MfNfO!z1O!w8/h!z1'!w5%h!w54!sM%i!w_&K!wB+i!wB5K!wB+i!wB5K!wB+i!wB5K!wB+i!wB5K!wB+i!wB2K!wB5!u15j!u1&L!u1+j!u15L!u1+j!u15L!u1+j!u15L!u1+j!u15L!u1+j!u12L!u12!yKB!/+6+!/'z'!xp-QfRfS!xpS!v>'l!xp+!v;$l!v;4!sM%m!ve&M!vH+m!vH5M!vH+m!vH5M!vH+m!vH5M!vH+m!vH2M!vH3!tj5n!tj&N!tj+n!tj5N!tj+n!tj5N!tj+n!tj5N!tj+n!tj2N!tj0!~WR5!-'j%4!-'j:53p+052!-XS$!~W$o!xe0UfVfW!#9bR!vR&50!#9b']!s5$!vO4!sM%1!vy&O!v\'51!v\5O!v\'!sC4`!sC&`!sC-!v\+O!v\1!tK5!-,{$SJP!tK+2!tK5P!tK+2!tK5P!tK+2!tK2P!tK-!x#S!$_\%53!x#;7p+056p+055!x#$5!-0^/fYfZf[!x#S!v3'4!x#+!v0$4!v04!sM%!:8&$SJQ!v=+5!v=5Q!v=+5!v=2Q!v=/!t+56!t+&R!t++6!t+5R!t++6!t+2R!t++!wAS!$rd%57!wA;;p+05:p+05!$]C$5!$]C/f]f^f_!wAS!ul'8!wA+!ui$8!ui4!sM%9!v;&S!uv+9!uv2S!uv,!se5!$^{$SJT!se+:!se2T!se&!v[S!$UL%5;!v[;?p+05>p+05!$UI$5!$UI/fafbfcO3SJU!v^Q!uP'<!v^+!uM$<!uM1!sJ%=!sJ'!uW$!1Qe'!ti/!tV%p!#5r%!?>Z%!#}$&Kp!-df&!s8'N!s84V!s8,!%LmB!%\zV!:1I$!0p|L6M!0p|B4SQ!0pw,4S!0pw-!uB$Q4SO2SJVO1SJWO1e!u`&CkQJWQJW!}|$!us&Zp!-hT'!%1\-1!&px&5O!s/-PO3!&q'-!%M3C!#v+:W!#vFW!,Qr%!=[7I!sS$!+Su/!%CKB!sv@!0W5%U!tKL!+[r0!#w`A!xf$!:65&4Y!%CD+3!0;x,!#wM$!2Tg$=p+059O2!#tA4!sk+!0Wa'!sS%:!$'4$X!t$$QJX!0Wc&!,X9%6!:2V$!$1z$!':#$f!=/o'!-&_$!ty$!::ID!v|WGdQ!3tX'1pO2SJY!w/HJY!s^,4!8L7+O!0[FB!-6~'!34]%1p!uZ&!2qY+!sN06w!sN%6w!sN&e!#4Q+!$cm$!=J:$!|d'^!#3Y+!%<8L!-u=-!,T-$!-u=1E!s;$!-u=4!<zQ%!%8^-!&Bv45G!-u=M!,4=5!%pSL5I!$JE$!%pP&5IO!%pP25K!$=o%!u&0!#|t$!-uu-P!u}1!s;%Q!u}4!s>%R!u}B!sL%S!-uuMS!u}5!%Yr%!{k[S!#96[!0N23!0Mo[!sw&!0MRm6M!0MR66M!0MRN!w3%SJZQ!0JQ&5SO!0MR-!s@3!0MR~!0MRP4SQ!0MM5!-|K$SJ[!u,,@O!0MM74SQ!0MH&!sT3!0MH54S!sF&?O!0MH&JWQ4`QJVO!0MH0JUO2g061o!#Cy$,1vfbfcfdfvf_p,1Cf[!0:/-5!@Ib%!0F_$oQ1_fv!s8$fn!0FfD!s/&!0He&!=MW$bO3SJ\!sB4\!sB+]Q!0G>$O3O3SJ^O2O2SJ_!0;p25=!0G<$!0F~$k!tg&k!tg%!0G,0!sj'`!sj%!#:Hu!-2?%dO2SJaQ!:C-P!&CW&Ja!0W}+6=O1SJbO2O3!#:[J6d!:KM$2dQ6!6qn$dQ!sh$!#:^44R!$IT$2dQ4SQ2OQ4R!sQ$SJcO!0<g&!sM%!#Dk'@!sX$O1SJd!s_%JdQ!sT&O<!#K%+!#Jo2fw!/]@$g063DO2SJef`!$R600!sG+4XSJfQ1G!@#0%2!sP&!#MT+@Q1_f0!yI&4]!$Pl&8Q4]!?~D$JgO2Q1!#=6$!?}3&O1SJhO3!%601!z;/<w!sp,<w!$Q^$!z[3tO1SJi!sN,Ji!sN/Jg!zp,!-bA%1!%1T+fy!$rM-i4e2rgpB114eO2O2i4f2R2pB014fO2!vh>xQJefa!v[8Q!vV%d!vV&a!vVDO3SJjO2QJhO3SJk!v;C!v/2!v#$!us,j!us+SJl!%9w&Jm!uy0z!$uH2!us%!um%!#QXR!4^z%5A!#QX:Ep+05Dp+05C!#QX$A!#QX/gfhfiO!%3/P!wR1zQJe!@0/'!wR8f!wR&c!wR-!w/%!v82|!v89!tB5{QJefd!tB11!tB0!?f=%!sK&!xn21Q!x`+!tT0@5Q1_f}!tT7!w^S!4YX%5E!w^;Ip+05Hp+05!?lI$5E!w^0kflfm!w^L!v<1}QJeff!v<13!v<0!?fE$2!sK&!v<24!v<;!4t{%1A!v?8!si/5!si;!$~4%1B!si5!w$S!4O1%5!4O1$SJn!w'6Mp+05Lp+05KO3SJo!sV%!w-/ofpfq!}f%p!#Z@K!uZ$7!uZ:1_f:f1O2!u`&E!u`6!/tVP5!=<$%5!=<$:5Pp+05Op+05!=<$$5L!uZ0rfsft!ybG!/rS%!t`EL!t`&K!y{1;!/tG;!tl&!uD$O3SJq!sd%!tt/qfrfs!wP%rf;!tw9fl!/tD?5!;X`%5!/y^1:Q2;fm!tf8!ta%!uJ$O3SJs!sd%!tf/pfqfrO3SJtO3SJuf:fm!ti/!|`&o!#<L$vQ!/tQ'Jn!tN+!/}~%QJvO2f!/o7$SJw!tY,!zW'Jpf9flQJvO7Q!/tN$!sk,p+01DQJe!sf&QJw!/pS%!/s3>5L!#XZ$!wn1p+01F!$ja15K!$c[-5J!$jY?012JQJ5QJ6!tL&J4!tL8M!/s@$!zw&SJx!tP/G!$iP05L!tO0K!tO7SJy!tR1!/sMD5N!ux%M!ux4H!$gV15M!tO0L!uxDfu!/sZ0!uU2QJ4Q!t~+!#EK$!/sU'I~!/sU:5O6!/r3&F!-jK$5!@76$!4FMS!:zj05O!#^$%N!-oa3!/rc/!#3M0O!/rc2!#3q%!sE%!td$!/rc0Q!sJ$O!/rc5R!sE$!s_%P!0M{'P!$c9-!/rc1Q!/rc=R!/rc=S!/rc@U!/rc~05!=':'5ZO1!#rm%!/rc@!wG,!z7$cp!@%n$!}\$O3!/r|1!#l'$J!sE6!4;9$4S!x]$!?{W$K!sM-!2+S,fI!sM+Kp!?|2+G!x=/Q1WfJ!sM+Lp!+1:$O2!|o41`QJe!tg$!#6r0U!#?W-Q1WfK!#ML%O1!sz%I!#76&!#U8'!sN%L!sN'3pB113v!s+$!/r^=!/rX~!/rXK5M!#:4&!s%C!/rXv!#30%6U!#30WQAH!#31/6!1RE%6Y!#31;!/s-%!sL%!yT$6WO!/s-4[!sK$!sF%XO!/s-4\!sK$O!/s-6]!sF$!sa%[!/s-'!2D{0!/s-0\!/s-=]!/s-=^!/s-@`!/s-~06!3O4'6!?@q+!/s-@!wK-zp+06np+02!;f:$2Q!~o0A{p!=O4&U!sF7!35O$!~B&2Up!=Fp+Q!#381QBr!sN+Vp+02!4XL$2R!#391QC`!sN+Wp+02X!#3:72k!#3:$!=HR'!#3T+a!#3=1QCc!#3>0!sZ&O!3uQ$!0f:&DX!sL'2pB013!/Cj$!/n_=!/nY~!/nY~!/nY~!/nY~!/nY~!/nY~!/nY/5!s'$Cp+05Bp+05Ap+05@p!/kZ&3p!/=x'p+!;KR-_p+03[p+03Wp+03Sp+03Cp!0ZN33<p!@/X'!/yt'=f5OL!#;j-foO1!/-1'4SQ1E!#Je'!#Ml%Jrf;fnQJff0O1O!9Z|$3Q!-BH%EQJfQ4SO1!|q&3eQJtO1SJzO1SJ{O1SJ|O3Q1^g065k!s~%tf:fmO4SJ}Q1^Q!01V$JsO1QJzO2SJ~!/R10JsO!/R1+!t&$K0O1SK1p+05JfmO5SK2O2SK3!$&B'J|!'<d$J}QK!tx%[!tH'!A0T&\!s7-SK!&[w$!#l2%tO2SK5g067<!t~+O3SK6O2SK7O2fiQ8SQK4QK7fh!s1$5QK6f>Q8Sg068Pp,1vf:O2SK!4]H${!sl0!#Ce&J{Q4SO3SK:!#U?+;!#UZ+!#8N$SK;!u@%!#Ub+!-FP$K<!17G4:!-FM$K=!-FM$K>!sD2J]O2SK?!-FJ$K@!sb3qO2SKA!sD&B!sb3\O2SKCQ1!@Z-+O1SKDO3SKE!sR2D!ur$F!18%$KG!t63uO2SKH!18%$KI!sA0yO2SKJ!A${$KKO2SKLO2SKMO2SKNO2SKOO2SKPO!102/1E!v1&QQDA!#o+/K!#pm,5=QKQf|Q1cQ!#oV%K<f1!#pu+<nO2SKR!1,l&K>QKP!t43!v|$SQDD!t43!#p:'59QKSf|Q1kQ!#ox%K=f1Q1kQ!t%-@QKO!t%2!wa%TQDEQ!1AV$K!:|w/5K!%C7j5L!%C7?!sE-!#K;$L!%C70!s6/[!sV2G!sF2!%C75!sE/np!$$F+!%CASKUQC~QIh!vW$O2O1Q1sp+01AQJ]O!1AX&1sO2SKV!1AX'KT!A7N$!wA&sQDEQKV!wJ&F!sq$f0O6i4g1GpB214gQK?f1QJ]!x+/BQKN!y/3!|I$WQDE!y/3qO2QDEp+055QKWf|!1=B2!#v<$!y?%Af1Q1q!t9/EQKM!y?3!}>$X!s9$F!142$KD!#V@&SKY!yU'!;#n&!vG,\!vG&KD!vG&\!vG+KDO2SKZ!vG,X!s{$!tI&KDQKYQKZ!vG,\!vG%!vB'Cf1QJ\!u//GQKL!u/2!~s%[!u//D0!u/,\!u/'[!u/3D!#RK$1QD0!u/%D:O1Q!1Fw,K[!1Fw$!t>%D0QK\QD1!t|+D:!t|1Ff1QD:!t|/IQKK!x@3uO2SK]QDF!x@3uO2QDFp+051QK]f|!1AP2!x@/Hf1Q1u!t9'!t02yO2SK^QDG!t03yO2Q!1Ab$mQK^f|!1Ab2!t0/Jf1Q1y!t0&O!'fV0K8e!uU$9QK;!#9912KO2SK_Q!-W[&5!23,$!#9E22NO2SK!;5Y$!-WU2!sY$2SK!6%/$Kb!sa3VO2SKcQ!-WU&!t0'SKd!sP3ZO2SKeQ!-WR&!sP,f!sM0_O2SKgQ!-WL6!tZ%!s[%hO2SKiO2SKj!#8u3!um%k!zB/!ux+M!tD%!zN'l!w\22KO2QKlp+04dQKkf|!1BE2!w\/_f1!sE4l!sE+8SQKbQKj!tk3!w3$m!tk3!w>4M!ub'!ty'n!ty3NO2QKnp+04`QKmf|!1C$2!ty/`f1!sE4!ty1dQKi!ty3!xK$o!ty3W!vf6p!tk3VO2QKpp+04\QKof|!1Cc2!tk/cf1!sE4!tk1fQKh!tk3!yf$q!tk3[!tk6r!tk3ZO2QKrp+04XQKqf|!1DF2!tk/ef1!sE4!tk,!tb2!z{$s!xJ6!{-1!xJ4t!tp3_O2QKtp+04WQKsf|!1E%2!tp/gf1!sE4!tp+O!'r]-!#6F$!~n&!#fW%!{|$IO2SKu!~{3!~q7QKuO1SKvO!-YC1!~b'Q!sm6!~S&!sA-!s>%!~D6!sJ%!t&$!u8&!1EZ-!u1+K0!tzEK1!tr=0!tr=0!trF0!tr5K9eQK:f!x@%:!#7?$6e!wB&8SQJ~QK2g069`p+05N!$2[$!0<i-5L!#6q-!s0,p+05J!#n++!%U[/!w~%wO3SKx!%JB1!t%MKx!%J_%!sYL!tV&4QKwQ!0>B-!sG+!0>B[!5Ek%!$H'0!%Ma$!$H'4!=xK%!#{i'!$H'8V!$H'MVO!$E+3!$H'MX!$H'1X!$H'4Z!$H'H_O!$H'5`O!$H'8a!u}B!sL%b!$H'Mb!u}6E8Q!0=W,`O!0=W~!0=WBKy!yi1!&ct$!0=W8YO!%V8H!zJ&!xO-!0=W<[!0=WU!%R,$Kw!#bK$SKz!xx$!0=_&!0=T$Kz!t5+O2SK{O2SK|!#g+%!0=C$Kz!0=C0!0=2$Kz!0/v0Ka!0<r'KzQKa!#4T&Q!0:=$EDQK{O2eQK|!0:#$Ky!%UuK4XO!%Uus4Z!vnJJ>!03g0!%QK,!vV,O!03g6!sP-!03g%K}Q!03g4!sM-!vo%SK~!vr,!sD-!vr%SL0O2SL1O2QEGQK}QL1Q@fQK~QL0Q1!03vy!'bJ'!sSA!'-F$!&zv,!$]}D!u_$f0QI[!u^%I\Q:q!~g&!09z%!vG&!~Z'QK~!04$$!y\'!%Ug8!0@]4WO!%`^Z!0@Z<Y!y\K@!y\'!0@G$J?!yT7!0@6$J?!yF'L!s?+K!s?&!}%4!0?}%J?!}%+SL3!09y$L2QL3QENQL2!0=E'Q!#<\1Kvp!#co&eQK2!#>z&!#e{&!$3%%!$2h$!#ec&O7eQ1Gfp!?%6&212!+k+%O4i4h4Hfr2pB014hi4i4G26'!s4$if1!02\4!&k&$!x}$!#nw$v!sLG4f!sL7!07@3si4j3K!,FQ%ji4k3K!9[1$4k!sf+!09B9i4l2K!t:%l!sREm2K8!sR$m!sREn2K7!sR$n!sREo2K!|9$4o!v4Ci4p2K5!sR$p!sREq2K!/Uu$q!sREr2K3!sR$r!sREs2K!xh%s!sREt2K!w_%t!sR?!/t7$!0<<8p!0<3+z!s+${p!0;a+ni4u2c'pB214u!s8$yp!$4D'!$4J&p!0;w,!s+$!0;oC!u$$0!sLH1!sLH2!{0G!;6R$!/7&%5!s+$!#\a$7!s+$8i4v4Hrm!/_#$vQEX!}O,!t3$9f0O1i4w1s!z+$14w01021112H1112Si4x2s!sd%x!$EqQ3!16v%3!10r&!$C72!<>k$mp+03!16e$3j!<Tc2!sH-p+03i!<TcF!#C%$L!s+$K!u0$O!x<$!0Aa$!${CR3f!u<&e!u<;ip+03hp+03!1_~$3e!u<3!sH-p+03d!u<Hi4y6Fdistb!wo$yi4z5Flen!s5%z!yYCi4{6F!4q\'4{!sVE|5F!4qz&4|!sUE}5F!4na&4}!sUE~4Ffl!#45$!0EJD505F!4sy&5!0EKD513Fin!sS$!0EKD524Fb!4oz$52!sTE35Fjta!w;$53!sUE47Fm16224!sW$4!sWE56Fn!4v$&55!sVE6!xs$!sU%6!sUE76F!/f$'57!sVE83Fsv!sS$8!sS?!#5y&4!/h?$Q!s+$R!sX'0!#:U:595Routp!t/$9!sUC!s{$]!sL+!u&<:3R!xl&:!sSC!sy$[!sLHW!sLHX!sLH\!sLHY!sLHZ!sL?2!v/$;3RI!s3$5;pB2134!s+$!$25/!wBG38!t_H^!whE<4X!<Gb%5<!sTE=3X!x>&=!tOG39!zh?!sL+!y2H3;!srH<!sL?!wJ%>4M!ui$215>i5?6Mmap_W!s6$?i5@!s6%P!s6$@i5A!s6%S!s6$Ai5B!s6%Z!s6$Bi5C!s6%f!s6$Ci5D6Mleftc!s6$Di5E5Mou!s5&Ei5F3Mfr!s3$Fi5G3Mzs!s3$Gi5H4Mou!te%Hi5I4Minp!s4$I!y:$=!s+$>!s+$?!s+$@!s+$Ai5J4Mrod!sR$Ji5K3CSb!s3$Ki5L5Csp!#?X$5Li5M3CP!u`%Mi5N3CI!s3%Ni5O3CI!uj%Oi5P3CS!s@%Pi5Q3CS!s@%Qi5R3CS!t^$5Ri5S3CZ!sM%Si5T3CZO!s3$Ti5U3CZ!sM%Ui5V3CZ!v]%Vi5W3Cf!sZ%Wi5X3Cf!t%%Xi5Y3Cf!sZ%Yi5Z3Cf!sZ%!w/$4Ji5[3Co!s`%[i5\3Co!s`%\i5]3Co!s`%]i5^3Co!s`%^i5_3Co!wp%_i5`7Cnofas!w&%`i5a6Chook!wH%a!t6$!s`$4T!s+$U!s+$!#@6$L!s+$M!s+$N!s+$Vi5b4C!y_'bi5c3G2!~#$5ci5d3G18!s3$d!~-Ci5e3G22!sS$e!}9Ef2G!{P$5f!sREg3G!#;5%g!sS=i5h1X!u;$h!s^$!$=j$B!u,Ei2G!t'%i!sREj2G3!sR$j!u+Ek2G!vY%k!sREl3G27!sS$l!sSEm2G!w,%m!v+?n2HR!sL$!4%4$!$AU92Ni5o5Hre!/{{$5oi5p2RI!s2$!$CP$F!sM$Oi5q1!sX$5!+nb${!s+$Fi5r1c!s=$rpB014wo").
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvDec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
    ltac2:(KReplay.run1z (kr_t_InflA_Ll ()) [] "#/Y:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g001Vg0034g004Rg005>S10g005\S11g006AS12g006fS13O1O1S14O1S15g007KS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g007nS1>Q!ss&8O1O1O1pB1!tp$68PS1?p,1vf1O2g00^aS1@p,1vg00GOS1Af5f4f3O3f2O3g00<DS1Bg00=]S1Cp,1vO1g00>nS1D!s4%f4O3g014!sC$p,1CO2g015Ug00T\S1Eg00]PS1F!sb+UcS1GQ!uj$BTS1H!uU$g00VFS1Ig016[S1JQ15Q!sA&O2dO3O2O1g017>!t4/0TAS1Kg018OS1Lg00kMS1MQ1Mg018kg00YZS1N!t^$:?S1O!sZ$XIS1P!t[%O2Q!se$;VS1QQ!s<'g01<2S1R!tN$!wC,S!s6$1!s%1!sB&TO1S1UO1S1VO1S1WO1S1XO2S1Y!tA$8nS1Zg008PS1[g01<OS1\!t>+!s~$9O1S1]O2S1^g00A\S1_O3S1`O2S1a!u8$<o!uq,Q1KQ1QQ1_g00\?S1b!uF'S1c!sB'MQ!s='!u?'!s%+!t}$d!y/%S1eO1S1fO2Q1YO2Q1ZQ1[Q1\!sd1!z3$gO2S1hQ!th%iO2S1j!th$>@!th9ZoS1k!th,l!th-k!th71!s/'e!tg%m!tp%!s3%nO2S1o!tr3!sn+!vY$p!tj&qO2S1r!tj$?P!tj811TS1s!tj,t!tj-!s=&Q!{U'!v8&S1u!sK$L!u'$!}A$v!sJ-S1w!sg$!s7&Q1RQ!yI&!y%$xO2S1yO2S1zO2O2S1{!tm$@a!vY9kjS1|!t%,}!tm-!s=&Q!}6'!tm+~!tm'_!sB-S20!s_$!s7&Q1y!tM$2!sA$2!tR$B2!tR2L!vA%CCS23!sn,4!tR,!s='g00DkS25!tW0g00B:!sR$!wl$!sD'!wa$!s:'3!s:-!tC&!ur&Q!st/L!sd-!vm+!}/%4O1S26O1S27O1S28O2S29O2!vd-!t4+!yG/!tH,]O2S2:!tP&!s$%S2;!v/$DT!v/80h[S2<!v/,=!to$!s7&!{0'!~r+2>O1S2?O2S2@!s|$Eh!s|9F<S2A!tx,QQ!s4'!uj-:O1S2BO2S2CO!w{%G;!st2!w~,HOS2D!sw0!xk'!sd%!sU2I`S2E!sU0E!sU5!sR&K1S2F!sR0F!sR0!tk&L!#8Z0MXS2Gg01N4!s=0OFS2H!#3m,f!s<$PX!uO-2H!~A-n!sF$Qj!uo/!xW$!};-2I!sZ$!}y5!#;F&1S<!sf5!|<-J!sf$!|r5!sf+TN!tn1!yh+!zw,g01U`!ua0W3S2Kg00WlS2LQ2L!#8J,NO2Q1OO2S2M!~=$N!s4&N!v804g01X:!tH/KQ2MQ2N!v>04g01YM!sL/I!sO-!v344!uK+Z!t}-Q2J!s[-!v$4!s[,\3!t^7!v-54g01]F!sR1!uR-!u84^Y!sR>!u;5g01_l!sX>!u85g01a?!sX=!u89bRp!vv3!u/-!v|@cep!v|3!sa0!w&>e8!tv2!s^-!tv9fK!sX2!tg3!v0:g^p!uV4!sa4!tA6!ty+i1p!u\4!t83!sg@jD!sg-1!|2/!#8J,27!#6\$!|2$P!|k$kW!s^2oQ2MO2fSQ!#Fg%U!#4s%ZQ1<Q1EfVQ1GQ15!s{$IO3S2QO2g00VbS2R!}S1!#@+':!tD%SO1S2TO2S2UO1S2VO3!t#9g!t#&WO2Q2R!w|+O1S2X!sZ;!uU%>O1S2YO1S2Z!sj&[!sj&b!sj,\!sj>!#9z$7O1S2]!sT%^!so&_O2Q!sa?!#<=$`!sT&a!tE%!#;7'1S2b!tE>3O1!s_&c!t~&H!#CW,!#Cc'!s+%W!#C_+!#Cg'2dO1S2e!v<@!#<I$!t6&fO2Q1EQ!#Jw&Q2fO2S2g!#?K%!sd1v!sZ&h!sZ3hO2S2i!#>A+!#:_$0`2S2jQ1=Q1=g03>HS2kp-0g06;@S2l!t\$!t}$mg0106S2nfYO!#Jl&0`LS2og00aUS2pg00bgS2qp,2fxfXg00cnS2rQ1;Q!#Hd2!vF+1!vO41!#HP$2s!vI%t!vX1u!s51vO2S2wfWg00dTS2xO5S2yQ!tQ'0Q!tLB!tU-!t71!t41zO2S2{fWQ2xO5O3g06;]S2!~O$fZfYf0O4!},%2oQ2pQ!tP@!#Me&!u@3}O2S2~!t2/=8S30p!#Qd$ioS31fYO1g012eS32fYO1Q!wR%!tQ&7O2n010!s#$20101i202R1pB0120O2f0!yB,XQ2QO2Q!~24YQ!}|%X!s>5[!|_7YQ!|w9YQ!|a%b!s>5!|@$e!s>5fO2Q!{71Y!zp$Q!zp3!s_0Z!u#:Z!u#:Z!u#:Z!u#:Z!u#:Z!u#7Z!u#7Q!|j'Q!|e$Q2lQ2mQ2nf]!|S&!yJ'!yG&\Q2wf[!xs$S33!y^/{!s=&O3Q!z9&^f]!z93!sY1~!sY,!y`%Q31f]O1Q32!s,$!tU%!sn&!yV4!yP7\!w7:]!w7:]!w7:]!w7:]!w7:]!w77]!w78!s]/^!te:^!te:^!te:^!te:^!te7^!te5!xt<a!xt9`Q2wf_!xt&4!xt1_!xt2bfa!xt4!sY0~!sY,!xt,a!xt%a!xt%aO1!sn&!xtH`!vu:a!vu:a!vu:a!vu:a!vu7a!vu6!s[/b!tK:b!tK:b!tK:b!tK7b!tK3!x@<e!x@9dQ2wfc!x@&5!x@1c!x@2ffe!x@4!sY0~!sY,!x@,e!x@%e!x@%eO1!sn&!x@Hd!v[:e!v[:e!v[:e!v[7e!v[4!sY/f!t1:f!t1:f!t17f!t11!wd<i!wd9hQ2wfg!wd&6!wd1g!wd2jfi!wd4!sY0~!sY,!wd,i!wd%i!wd%iO1!sn&!wdHh!vA:i!vA:i!vA7i!vA2!sW/j!so:j!so7j!so/!w0<m!w09lQ2wfk!w0&7!w01k!w02nfm!w04!sY0~!sY,!w0,m!w0%m!w0%mO1!sn&!w0Hl!v#:m!v#7m!v#0!sU/n!sU7n!sU,!vT<q!vT9pQ2wfo!vT&8!vT1o!vT2rfq!vT4!sY0~!sY,!vT,q!vT%q!vT%qO1!sn&!vTHp!ue7q!ue,foQ!#q-$Q1AfuftfsO3fr!w%2s!#L/%28!#L/$39O2Q2RQ31f!#Hi$!sU91HQ2]O1S3:!s]&;!s]%!#ge,g00m;S3<!sn$2!sp?!#J2$2>O1S3=O1S3!s0$?!t$&@!t$$g00nXS3A!tdC11Q!#QL%3B!sg&C!ti%2n!sb,!s_72Q2YO1S3DO1S3E!sb&F!uM,!#WQ&32!uH,!#:4Av!yn9uQ2wft!yn&G!yn1t!yn2wfv!yn4!sY0~!sY,!yn,!tv&v!yn%vO1!sn&!ynHuQ!xs-v!w56vQ!x]6Q3<fw!xX8vQ!x2&Q3A!sI$!sG6!wj,w!wj3vQ!wL:w!wL2!sy/w!tq;x!tq8w!tq/x!tq6w!tq/x!tq3w!tq;x!tq/!y=<z!y=9yQ2wfx!y=&H!y=1x!y=2{fz!y=4!sY0~!sY,!y=,z!tt%z!y=%zO1!sn&!y=Hy!w%;z!w%8z!w%/{!w%6z!w%/{!w%3z!w%;{!w%0!sw/{!t@/|!t@6{!t@/|!t@3{!t@;|!t@,!xA<~!xA9}Q2wf|!xA&I!xA1|!xA1p+01@f~!xD4!s\0~!s\,!xD,~!tu%~!xD%~O1!sq,!xGH}!vV/~!vV6~!vV-!t&$!vY3~!vY:!sS'!v\'!s{-!sA$!s~2A!s~2!sJ&!t%<A!z7+!w]:p+01C!w`8p+01BQ2w!sm$!wf&J!wf0!s@,!wi0D!sz$!wl4!sb0~!sb0!wo+!t\&!u3&C!wu$!s0&!t$0!w{G!u6%!v]1C!v]6C!v]>D!v]'p!w-$1B!#l?,!#j|%p+01E!x|&LQ1_!s`&F!vr'!s;&1!s;1!#{a$M!sS,!sH1!#o5&!s}/<!s}5g02Y8S3K!t&:!sX'Q!sH0D!t&0ZQ1[g02kGS3L!sU'!tM2!t;$!si+g02VGS3M!sx-LQ!s5+!#wc,!tv+2!sF/!tY/!uI3!ua'!wr%!s>&Q!s5,Q2B!s}-1_Q3A!sO0!s5+!#n{%!sn-!s$9!{{?H!{{<G!{{&F!{{&N!{{4F!{{5I!sz$!{{4N!{{4F!{{8H!zQ+H!{{+H!z;%!t$+!{{@!zY-H!zY7I!zY:I!zY+I!zYBI!s}2K!s}:!sS'!sH1!zT5Q!zO%I!zO@!sn$M!sn-L!s5,!zJ@!tO3!u:3!zJ1I!zJ1I!zJ<I!zJ1I!zJ2I!zJ>!wW2J!wW:J!wW+J!wWBJ!wW7J!wW:J!v-+J!wWBJ!wW@J!wW+J!wW1J!wWB!tO3!u:3!wW1J!wW1J!wW<J!wW1J!wW2J!wW;!~y?L!tc'!~y4K!~y&J!~y&O!~y4J!~y5!uu$L!~y4O!~y4J!~y8L!~y+L!~y+L!~y%!t$+!~yF1!uP0!z32M!z3+M!z3BM!z37M!z3:M!xb+M!z3BM!z3@M!z3+M!z31M!z3B!tO3!u:3!z31M!z31M!z3<M!z31M!z32M!z3<!w@5N!w@+N!w@BN!w@7N!w@:N!uo+N!w@BN!w@@N!w@+N!w@1N!w@B!tO3!u:3!w@1N!w@1N!w@<N!w@1N!w@2N!w@9!~K?P!ta'!~K4O!~K&N!~K&P!~K4N!~K5Q!sz$!~K4P!~K4N!~K8P!~K+P!~K+P!~K%!t$+!#GCB!yt-P!yt+P!ytBQ!yt7Q!yt:Q!xK+Q!ytBQ!yt@Q!yt+Q!yt1Q!ytB!tO3!u:3!yt1Q!yt1Q!yt<Q!yt1Q!yt2Q!yt:!vi2R!vi7R!vi:R!u@+R!viBR!vi@R!vi+R!vi1R!viB!tO3!u:3!vi1R!vi1R!vi<R!vi1R!vi2R!vi7!}]?T!t_'!}]4S!}]&R!}]&Q!}]4R!}]5U!sz$!}]4Q!}]4R!}]8T!}]+T!}]+T!}]%!t$+!#=&E<!uP0!yE/U!yE:U!wt+U!yEBU!yE@U!yE+U!yE1U!yEB!tO3!te+!yE8U!yE1U!yE<U!yE1U!yE2U!yE8!vR2V!vR:V!u%+V!vRBV!vR@V!vR+V!vR1V!vRB!tO3!te+!vR8V!vR1V!vR<V!vR1V!vR2V!vR5!|o?XO!|o;W!|o&V!|o&R!|o4V!|o5Y!sz$!|o4R!|o4V!|o8X!|o+X!|o+X!|o%!t$+!|oFK!uP0!y-2Y!w]+Y!y-BY!y-@Y!y-+Y!y-1Y!y-B!tO3!te+!y-8Y!y-1Y!y-<Y!y-1Y!y-2Y!y-6!v;5Z!tj+Z!v;BZ!v;@Z!v;+Z!v;1Z!v;B!tO3!te+!v;8Z!v;1Z!v;<Z!v;1Z!v;2Z!v;3!|A?\O!|A;[!|A&Z!|A&S!|A4Z!|A5]!sz$!|A4S!|A4Z!|A8\!|A+\!|A+\!|A%!t$+!#DiH<!su+K!u]-!xo<]!xo@]!xo+]!xo1]!xoB]!tO+]!xo-]!xo:]!xo1]!xo<]!xo1]!xo2]!xo4!ud2^!ud@^!ud+^!ud1^!udB^!ud+^!ud-^!ud:^!ud1^!ud<^!ud1^!ud2^!ud1!{S?`!{S<_!{S&^!{S&T!{S4^!{S5a!sz$!{S4T!{S4^!{S8`!{S+`!{S+`!{S%!t$+!{SE!x@%`!x@@a!x@+a!x@1a!x@Ba!x@+a!x@-a!x@:a!x@1a!x@<a!x@1a!x@2a!x@2!uD2b!uD+b!uD1b!uDBb!uD+b!uD-b!uD:b!uD1b!uD<b!uD1b!uD2b!uD/!z\?d!z\<c!z\&b!z\&U!z\4b!z\5e!sz$!z\4U!z\4b!z\8d!z\+d!z\+d!z\%!t$+!z\@!wx-d!wx+d!wx1d!wxBe!wx+e!wx-e!wx:e!wx1e!wx<e!wx1e!wx2e!wx0!ta2f!ta+f!ta-f!ta:f!ta1f!ta<f!ta1f!ta2f!ta,!yY?h!yY<g!yY&f!yY&V!yY4f!yY5i!sz$!yY4V!yY4f!yY8h!yY+h!yY+h!yY%!t$+!#G#A!w=+h!w=+h!w=-h!w=:i!w=1i!w=<i!w=1i!w=2i!w=-!t45j!t41j!t4<j!t41j!t42j!t4'!xI?l!xI<k!xI&j!xI&W!xI4j!xI5m!sz$!xI4W!xI4j!xI8l!xI+l!xI+l!xI%!t$+!~|E!vh+l!vh1l!vh<m!vh1m!vh2m!vh'g03GU!s>,n!sw$g034KS3Xg034kS3YO1g035WS3ZQ!s3&67S3[Q1[!s3%US3\!s3'9aS3]g037WS3^!s;'8BS3_g038aS3`Q3`g039AS3ag03:ES3bQ1[g03;0S3cQ1[!$iE&!tl$H<S3dQ!s>&SO2S3eO4g03<:S3fO7g03<ZQ!t8&Q3aO2S3gg03=<f0f2g03=nS3hQ2kg03>hS3iO2S3jQ1Z!s9%?Hf0f2O2Q3iO3dg03@4!t7$_f1O3O4S3ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Q!$kT+SO2f0i247__arith!sI$4Q3X!ve$Q!vm&Q!vh&Q!vc&Q3]!uG,_Q!vO$Q3aQ!vE$!v$'_O2S3lg03;SS3m!s<&2BO2S3nO4Q3fO7Q3gQ3k!u-%!tz%!tq'!yg%!sS$of0!td%O5!ym,!xt%!yV%!yL/o!yk$2C!$|{+3HcS3p!sH3!$}k%!wt$q!z~/20!sF/!t$,21!zN%!s}%!s+%!s^&!sl%rQ2Gg03IKS3s!s\,2O1f1O3pB0000i252Ha!|I$5Q!sW$!sh'R!sX0!t60!sR$!u6%!v,$tQ3qQ3o!tp&!u`,!s+%S3u!t$&!tT&B!tM,!tG%S3v!tJ0!sh0!sF$w!x,$[!{X%@SS3xQ3Yg03A3S3yg03A_S3z!sD%CRS3{!$1I$9nS3|Q!s%-g02:MS3}!$IA$~O1S40O1S41O1S42O2S43Q!sn$Q!si$Q40O2S44!s4&3}O2S45O3O3g03D;S46O2!zV'O3Q!~G,IoS47!t]%DgS48Q1[f!t,$9f1Q!s5%3O2S4:O4Q!~c,EES4;!{'8!s=:!{Y?g03EiS4<!vT$!%=d%2S4=Q3dQ!{S+S4>g03G3S4?Q3`!|SC!ss&1!ss+@Q!~\$JMS4A!v?$eQ1;O3S4B!t-&O8Q!t$'!u99g0373S4C!uUTQ3lQ3m!ta'!vk$D!uK+E!u>BDQ3dQ4@!ts'7!tsBQ!tn^=!#3]&4>!t6/!sw9!u/J!v|'S4FO7O8O8O8!#4d:i264__x!#;b$6i274__x2!s4$7i284__x3!s4$8!|o+Q1Qf!#4w$S4GQ1Qf3!}F$S4H!#3h&!#;z%f!xr$I!sV$f3!#<=/!{D%J!sd&!#<Y'4JQ4H!~{1!~E-6!s+$7!s+$8f0!#40/4!#6B$!s2'!#=6$24O1f5f6f7O6!#75$i296__sat!#7E$9i2:!s6%!v3%:i2;!s6%!v=%;i2<!s6%3!s6$<i2=1H!s1$=!#>Y2n!#>Y0nO!%8J&g06>S!#B#+o!#<p$6?5S4!#IQ$m!#842!s5+Q2mO2!#Be/!sJ$O3!s:/!#8L%2kQ!sv1!#8L$!sv+21!sv+!#Cl/f!#C\723!#C\$22!#C\$4L!#C\2!s@&!#C\-25!w;$!#C\2!sb1~!sb0!#C\-!x#%2!s0'!x;+!t$0!#C\<1!us02!#@w%]_S4Mg03^@S4Ng03_NS4OQ2p!v0$g03`ZS4P!sW$g03adS4Q!}S$xQ1[Q2U!s/&!%3d'!s5&b!s50!%@y'!s5%!uB%3!sT,|!sE1<!sE13K!s62A!s61!uE%!sF-M!t,2s!t,12!sE+XQ1[O1O3!s$;g03bAS4RO3g06?YS4S!w'$!w5$!vZ$dWS4TO4S4UO3S4Vg03eaS4WQ3ig06@lS4Xg03hoS4YQ2ZO1S4Zg03gaS4[Q!#<E0!s%~3|Q42O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O4S52Q3XQ4NO1g04>_S53!%<c,gO2S54!#BP&!%R++55!s:'gO2!s1'h!#B5156Q53!%IP157Q2!sv+!s7$8!#B2&:!se39!#CJ%1XO2S5:Q!#EK'1X!#ED+Y!s\3;!#CR/1X!#CR35<!#Dv0Y!#CR15=!#Dj&OO2S5>!tF,2O!tF+2P!tF3?!#Dr0O!tF5@!#Dr0P!tF3AQ53!%;&,!v<$B!tt'!%Xh+!vP+1^!tR3CQ!#I+,2:!wq%DQ!#H|1;!#H|9<!#H|4S5E!uM1!sO$=!#Ho-!uT'F!#Hl;=!#Hl4S5G!ty'8O2S5H!tr-8!w',9!t\3I!t\18!tU5J!w'19!tF3KQ3tQ3uQ3vQ3w!yw'xO2S5L!yw-x!v?,y!tR3M!yw1x!tR5N!v%1y!tR3O!xW$!%Xq/5P!sT'!%Z7+5Q!xZ-p!tU3RQ1[!#Q&3!#I1$!sc$S!#Q/'!#HkU!#Q0&mO2S5TQ3mQ!#F<'Q!#HYG!sf&ZO2S5UQ3d!sf,!#D:<!#D2$Q1[Q1LQ2mf0!#>|%Zf1!v`06f0!yp&DO1fAO2S5V!#B=&>7__sat65!s7$>i2?!s7&!#B_$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s7%7!#C;$Ci2D!s7&!u5%Di2E!s7&!u@%Ei2F!s7&!#C>$Fi2G!s7&4!s7$Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7%8!tx%MQ1Qg03kKS5WQ4UQ4!wU$XQ!s4%5!y=$YO2eQ!#?x+!s?$2O4eg047XQ4NQ4VO2S5ZO6g0489S5[!sQ/3xQ4NQ!#99+O3S5\O4S5]eQ5]g049FS5^!sm$!t1'2Q!#@~$3Q!#@yj4O!#@y?!sE,!#@y$!s6-A!s61!#Cx'!#@y/!t,-!#@y6!sE$!#@yBQ4RO3Q!#@o$5p+026O2Q4TO4S5_O3S5`Q5\f0O4Q!v}+2Q5_Q!vj%aeQ5ag04:ZS5bQ1!$c^+24Q2QO2S5c!%AU3!sD&WO2S5dQ2XO3S5e!sG6[O2S5fQ2\O3S5g!sG6_O2S5h!sG&i!sG6aO2S5jQ2bO3S5k!sG6cO2S5lQ2eO3S5m!sG539O2S5nQ2R!x>&5!$f@$S5o!sS6;O2S5p!$q64!s_'2!sa%q!sa6@O2S5r!$lP$!t60s!sS6CO2S5t!$g}'!sS,u!sS6FO2S5v!$h-7!tc/wQ2GO2S5xO2S5yO2S5zO2S5{O2S5|O2S5}O2S5~O2S60O2S61O2p+01KQ5bQ5eQ61p+01G!s4$gQ60p+01C!s4$iQ5~f~!s1$kQ5}fz!s1$mQ5|fv!s1$oQ5{fm!s1$qQ5zfi!s1$sQ5yfe!s1$uQ5xfa!s1$wQ2Gf`Q1IO4!s$7!uu,5cQ2RQ5W!~/&4!~/l5!~/A5!~/25!~/25!~/25!~/25!~/A5!~/S6p+027!~/'62Q4[Q4vO1S63!$x`25d!vQ&!sL&wO1S64!sL4f!sL1xO1S65O2O1S66!sO0hQ!s72j!s`1yO1S67!t-4l!sL-YQ2dO1S68!sL4n!sr1zO1S69!sL4p!sL+g04;5S6:!sT${O1!s-$|O1O2S6;!s^4r!t+1~O1S6<!sL4t!sL,51!sD4v!sD,!tE%!#NO$50O1S6=O1S6>!tU%3|Q6>O1S6?!t]%@!$v0&GO2!s$7S6AeQ6Aeg04<CQ6!#87$Q3xg03KGS6BQ1[g04=QS6CO2S6Dg03KgS6EQ1[Q6CQ1SQ63O4Q3xQ6DQ!s=,gQ64!s=52ZQ65!s=6^!s=9`Q67!t&6!#n\%68!sY68Q69!s=53:Q6;!s=6?Q6<!s=6BQ51!s=6EQ6@O4Q3XQ6D!|@;S6FO3S6GeS6HQ6GQ5b!x3$!#Hq$UO2S6IQ1QQ2U!%XL9!s%~!s%Z2SO1!s$1S6J!s93!sG3KO1S6L!sLA!s$CS6MO1S6NO2S6OO2S6P!vi$KQ5QQ1Q!#6l+!sH%QO2S6R!sH'5!sH$b!sH0SO2S6T!sH&2=!wM$!%v9-TO1S6!wi$VO2S6W!sP&!x&%!#7U$6!|b%XQ1Q!s8,Q1HQ!ug%YO2S6ZO2S6[!sc0!%|6,6\!th$|!th0]O2S6^!t>1<!t>-_!t>$!s8'Q!t6%`O2S6a!s[1K!s[-b!s[$K!s[1cO2S6d!s[1A!s[-eQ!#e,&!uP'12Q6M!wU%fO2S6gO2S6h!sh0!#9r$!sh&i!#d5+6!#w+%S6jO2S6k!tE1M!s[-l!tE$M!tz1mO2S6n!vg1s!vg,!#u:$s!vg0pO2S6q!t612!t6-r!t6$2!t61sO2S6t!#@?$6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71Q5bQ6IQ6OQ54Q56Q57Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5BQ!#Wh1=!to$72!#Wh2>O!#Wh8?O!#Wh473!#Wh5@!#Wh574!#Wh;@O!#Wh475Q5HQ5IQ5JQ!#VT15LQ5MQ5NQ5OQ5PQ5Rp-0Q1!#T\4!#TRD!#r7Ug03PES76Q1[Q!s+%!$&\+!#5+@m!#3x977O2!#U#&TO2S78O3!s{63D!sX,9O2O3S7:!#V8/g04?PS7!u`8f3O6S7<!#V]KlQ3mg04@4S7=Q!#t$$78O3S7>!#VeIi2N4__p!#l,$N!wg&!|-&MQ1MQ77!ud$Q79O2S7?f0O2f1!#cs'2Lf1!v+&@!#WC0!s+$Nf0Q1a!#`D'!yZ%!#Ub$!#UW$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#r_$I!s+$J!s+$K!s+$L!s+$M!|zN72Q73Q74Q!{3R!{6s7<!#zaW!#ye%!#}q'0!%tp$3S7A!#]C&!z+:4O6S7B!#|I/!t8@7>Q!$3u'6NO2S7C!y~J!yv%i2O4__p!#zw$O!v`,1Kf1!z4$Qf0Q1YO2f!$;s%QQ7@!t8$!yq5!s+$Of0Q1`Q1LQ7?!#gC-!z01!z&%!z0~!z0%O4S7DQ5bQ6RQ70Q5bQ5QQ6Q!zG~!zG'!#6T~!#6T/Q3l!#cL/Q!#4Z/4E!xuIS7E!#3p,QQ1_!#3]'4I!xX5S7Ff0Q1r!#C\'!#;B$!#3N~!#3N~!#3N~!#3N_!#;m$4D!#:s&nO2O3Q3dQ!#3N,!#33M!#4E$!#3$'S7G!y4I!~{=Q1Mf0!tf$!#3'0f!#Ci%7H!#3,>qQ1l!yY2!~w~!~w3I!~w$TQ6!#]6$5Q6S!yp~!yp$Q7EQ!|I%j!#L]'!#DM$!|I~!|I~!|I~!|Isf!|ID!{tlf!{t1!{jAiQ1c!xz2!{j~!{j3J!{j$WQ6}Q5bQ2=Q6V!#;c~!#;cv4E!#;9ZK!#H'0_f0O2S7L!#;<=Mf0Q2@!#W-'p+02:!}q~!}q~!}q8!}ns!#:'C!$Oo'?O2O!$DB3!#:jE!#Fw%U!se,!}yI!}p/Lf0!tO%!#:W&U!#MN92=!xh~!xh>O4S7N!}_$[Q6|!s/$XQ6ZfY!#7t~!#7t+!s%5!vZ$!s%73xQ3YQ3y!$O10]O2!s71\O2S7O!s:1!}'$5O3S7PO3S7QO3S7RQ!$ON0S7S!$,#+7!s]$!s+-!$W=%f3!s<'8Q1[f7O2S7Tf6!sE'O4O4f2!sC&4O2S7UO4f!sv?5!sS&8O2S7VO4f8!sr,!s2/O4S7W!#IXz!$N/&3>!{Q+S7X!#PT::O6S7YO7S7Z!$MxB!#<3F!$R%'2!&^E$7[!#^=$\Q4DO3g03FLS7]!sN&2]O2S7^O!$0c1!$1bW!uo$7\!srJ!vzd=!vz-_!vz;;O6S7`O7S7a!t_Z!t#:<O6S7b!s[R=O6S7c!s[R>O6S7d!xiB^!#Wi3V!}:%e!#7P'!$Tp~d!ye'!{W/f!uH;?O6S7gO7S7h!t_~!t_$17O2S7i!tb+j!tb;@O6S7kO7S7l!tbw!#cJ%!$X5&S7m!tW;AO6S7nO7S7o!#<JUY!wF-p!$XB$S7q!s/'r!$XR>!#<a,7!s+$8i2P4__x4!s4$Pi2Q4__x5!s4$Qi2R4__x!sV%Ri2S4__x!s^%Si2T4__x8!s4$T!#HV-i2U4__p!t:%Ui2V4__p!t-%Vi2W4__p!t-%Wi2X4__p!t-%Xi2Y4__p!t-%Yi2Z4__p!t-%Z!#;>S!#Dp'!y2$s!#8y$tQ1!%3|%f7f1O2f5O!$iB%!sF%uQ1KQ7uf<O2Q1Kf>Q1Kf?Q1Kf@Q1Qf8!&pG%O!$Z|&Q!s_+vfBO2S7w!sf$vfDO2S7x!tR&7?f8O2fFO2S7y!sn%6!$Jh1!s+;S7z!s;2!$[`1!s+$P!s+$Q!s+$R!s+$S!s+$T!#LG-!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$ZS7{!#hZ%jQ1rQ1wQ1uQ1tQ2;!#tA+G!#tA&7|!s8-!#rp$!sB$!$NA'!%/I%!$ES,!$OQ'!$K>&!#xP$GO1fJfff!st$;p+02=p+02>p+02?!#b{$!#Bm$!#C]~!#C]'}Q5bQ6^Q6{!s/$\Q6]!#W&~!#W&/22!#zw'p+02<!#W&~!#W&~!#W&8!}qL!#F4:^O2S7~Q7RO3Q!$n,8!#Db5!#Dh09Q7VO4S80f3!#Da,2!#Ev/5O2S81f4!s;&7Tf9!sR,S82O4!#EuA9!so&9O2O4!sc13f9!t:06O2S8!sJ0O4O4!#OFZXQ7`O7S85!#:|v!#EJ'!#~J%86!$n3,2Q3!#|o$87!#DI&!ss@87!sc,7[O2S88!#P|4!#Ew\86!#;g&89!#Ez~Q1[Q2!x2$:!t?+;Q7b!#Bc[!#Dg<!#_AH88!#_93d!vrG!#C'D!#AiD!#@Z,7G!#?t$!s$,!#?wL!#?o$!#?g$!#?_$!#?W$!#?O$i2[4__x9!s4$[!s+$!#a5&B012U!s+$V!s+$W!s+$X!s+$Y!#41S!#>H$9O2S8<!#=`$f7f8O2Q1Lf8!#3&$=O2Q!#>r'=!#>r$?!#bV+4!sU%YO2f@!#bU$wQ7xQ!#>C'N!#>CH!#>@c[!s+$!#>FG!#>=-21Q1}Q2;Q!#>$0M!s0+K!#>24D!#>2D!#;#&fJfRf^!#>1'<!#>1~!#>1@8>Q5bQ6aQ6z!s/$_Q6`fQ!#Zh~!#ZhW!#Y`I84O4S8?!#:r'!s@'!#:m,!#Xp/!#:jA8Q!#YW5!sI%81!sp3S8@!#:YB!#XMhDQ86O3Q7]Q!#6w'!s}C!#8WD!#V<\b!#7uT!#UCB8:Q3dQ!#U0'S8A!#U31!#OW$S8BO8S8C!#6an!#6SMB!#NZW!#NF-1f7!#NF%!#LZ~!#LZ58D!#5C/0Q1~!#5F7!#5<X!$DZ$!#LH$Z!#5=~!#5=MEQ5bQ6dQ6y!s/$bQ6cfM!#5=~!#5=W!#It;_!#i&'7~Q7P!$Xh$!#I|J80!#5q%!#5n5!#IH1!#Hr,81!#HhR!#HIyDQ3mQ!#H%O!#5n'!#Gva!#6o$86Q4D!#6o1S8F!#6rd!#5t:_!#Gkx7d!s@<gQ!#6a3!tDRfQ7k!sd]jQ7n!sd]!#bH;BO6!#9'-p!#Hf2!#9,q!#H`NB!#`gX[Q!#H_'1f8O2Q8=O!'N\'Mf8f2O2f6!#`g'9O2S8GQ1KQ8Gf>!#Hs$@Q1KfAQ1KfBQ1Qf9!#`g7!s_$HfD!s:%8HfF!sD&LQ7?f9O2fH!#z>$9!#`^K!#IG~!#IG8!s+$Z!#;0H!#IP+<!#;:XK!#;:+RfZfb!#;<<!#:@$!#;<~!#;<%Q5bQ6hQ6x!s/$eQ6g!#`[~!#`[$KQ7Mf0!$Zf+GO!%XH/2G!$U8$!sD,fI!$-0~!$-0~!$-0~!$-0%4F!$,VWf!$,V^Qf0!'W_'Qf1!st$!}f4Nf0!$`O/!xE$!xC-H!$,c~!$,c0!{C$kQ6w!s/$iQ6j!{L~!{L1!#3I-fJ!$68~!$68~!$68~!$68J!%VI-8I!{[-8I!{%[!%P;$4G!zz>!#4A,!x7~!x7<!zz&nQ6v!s/$lQ6m!#KY~!#KY8!#?M8!#KM1!$55'43Q!%]O$!#KEL!#Z=,!#n-$!$4QC7Q7TO4f7!#mS-Jf7!sL4!#Ko%!sP2K!#m^c!#D|89O6O7S8L!#LSw!#jl$7O2S8M!%=]07Y!#m+hM!#[rI!#[P\f!#K~_jQ7c!#Iz_d!sd/E!#I^w!#IRB!#I@J!$&~&6O2S8Nf!xe$O!#IN%6f1O2f9O2Q7sQ1KQ7s!$&q%!#Hi%!sS$P!#ID%Q8Pf@!#Hi-!sD$QfB!se$!#HY{!#HMA!#HA/;Q!&%}&!#D;$!&%}'!#\ZD!#H==!sv'!#jh1!#H6-!#7<$!#~~~!#~~~!#~~@!#7aG7Q!#7KF8?!#792!#6j,81!#6Z-!#[KG!#5vZ7Y!#[NG!#Zy58B!~A~!~A3B!#Tm+i2\4__p!#w5$\!wnT!~P$f9!#Tz$5!#T-&7sf;!#TW$=!$6E-Qf7!#TW18PfA!s0+C!s0&QfE!#I-$7!#TFT!~_n!s+$!#T-%!s+$\!#T4:!&6:&!#T40!~{3!#T9P!~z/p!#T5;!~;%!#Ck~!#Ck-qQ6u!s/$oQ6p!$en~!$en0{!%,z'p+02=!$5j~!$5j~!$5j]!#FG143Q7P!#j[O1!$5D1!#6%4!#EH$!#5o{8;!#D2G!#6U:`!#EgW!#yb'!$4R%8O2S8R!$0-2!t$W!$i7%vO2Q3mQ8R!#Ff'b!#hPcc!#ET_d!#ET_g!#h8-G!#ER~!#ER9B!$1`Q!#EG$8Nf9!#9e$;!#E9&Mf2f6O!+?t&!#F%$vf6O2f<!#gM26O2S8S!#Eb'S!#Eb06O2f!&45$f6!$1hN!#:#s!$Hg/z!$Hd%!#9W9!$HHE!#6Q&fJp!$HC;!#ES~!#ES,!#9T%tQ2G!s/$rQ6sf]!$15~!$15b!$b2D!$/Lj7\!#w[$!$`K4!$U=R!}N@!$+aSQ!$&\0!$P8-!#M$01!z\X!$P]'fJfffjp!$O~~!$O~H!%]9/S8TO!%]@6!#Rq%g04CkS8U!%]B%5!%]Bk6O!%]B?!sE,!%K;+!%]B-!s6,!wg%!sF-M!t,2!%]B6!sE$!%]BN7p+028!%]B&8VQ4vO2S8WO2Q1QQ8WQ6N!#71'!%JK&8UQ8VQ4wO2S8!%|h%8X!sO>xO2S8Y!sO&Y!sO>yO2S8Z!sO&Z!$tN$!sO8zO2S8[!sO&!$_S%!sO8{O2S8\!sO&\!tI>|O2S8]!sO&]!sx>}O2S8^!sO&^!sO>~O2S8_!sO&_!#p;$!sO750O2S8`!sO&`!&Ng-!sO16=O2S8a!sO&a!tI=6>O2S8b!sO&b!ul=6?O2S8c!sO&c!sx'!%^C:O2O2S8deQ8deg04E5Q8VQ3xQ6Bg044TS8eQ1[O2S8fQ6EQ!s4$Q4vQ6NO4S8gQ3xQ!s@0w!s@&h!s@4x!s@&i!s@4yQ6UO4S8j!s@4zQ6YO4S8k!s@4{!st&l!s@4|!sZ&m!s@4}!s@&n!s@4~Q6fO4S8o!s@350Q2BO4S8p!s@36=!st&q!s@4>!tj&r!s@4?!sZ&sQ3XQ8fO1S8t!~1=S8uO2S8veQ8vQ5b!~~$!xZ'!~G%9p+02:Q3}f0O4S8w!xc&wQ2T!xF%xi2]1xpB112]!sc$!si<|Q3}O1!sn%y!sn&yQ1HQ6JO1S8!+XF$8{!sq%S8|!stA~!so%}!so&}!so$LO1S8~!so$9!#C1$]S91!%V|$9!{3$[g06A^g02:lS93!&Lm$Gb!t#$O1O2f0O2Q8xepB012]Q5bQ8|Q9!s^&C7Q!sY'<Dp!&/@&!sY%{!sY-!t@$!sY%DP!sY+Ag!sY190!sY'!#9v&!ug2g06EiS94!#9b%7!#9bk8!#9b@8!#9b18!#9b18!#9b18!#9b18!#9b@8!#9bR!x`%!#9b&95!zK%3S96!xj%96!zK&!zC994Q95!z<-3S97!s_&7Q!z4%!s_@~!sZ%!&2m%98Q!yw%!sZ&!#5K&S99eQ99eg04FD!wx&6!wxl7!wxA7!wx27!wx27!wx27!wx27!wxA7!wxS8!w}$!wx&Q!#4Q13}Q2!s=7!wg%Q8z!sB6~Q8~O4Q!#4y'2S9:eS9;Q9:Q1Ig04S@!&$~%6!wz$X!#9S$HaS9<Q2kO2O1S9=O4S9>eS9?Q9>g04TOS9@p,2fxQ2pg06G4S9AQ4^Q3xQ2kQ3iQ3XQ2kO1O3S9B!ux$>Q6CO1O1S9CQ6FQ8uQ9=!ug$Q!xRe9!xRA9!xR29!xR29!xR29!xR29!xRA9!xRGS9DQ4R!xS&:p+02;O2S9EQ4TQ2v!&M@%7Q2xg04X>S9FQ4YQ2zO1S9GQ3xQ6CQ4[!xU%!s4%68!s/'3!sF,40O1S9H!s7-!w8$I!s7-2!sh+4[Q4\O1S9J!s7-]O1S9K!t%'4!s/';!sI-`O1S9L!s7&5!t^+9!s/'5!s/'@!s[-e!tE0fO1S9M!s7-g!uN,5!t$34[Q4j!se0k!s40lO!tR44[Q4n!s=,<!t`7q!sk0r!s40s!s40t!s40u!x]%!{4$3!x_?N!sE?!s$'S9OQ3Xg04YMS9PO1Q3|Q6?O1S9QQ!~%%!#CN'!#C='!#C+'!#Bs'!#Bb'!#BQ'!#B@'!#B/'!#Av'!#Ae'!#AT'!#AC'8sQ!#3y46f!#3y<!sB8~!s=840!s=9!sk942!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=%!#IO>!s$cS9RQ3XQ9<!#3-%BQ9<Q9<!#<7$S!sA2!s%&CQ1[O2Q8eO2Q6C!sQ%TO9S9UQ5\Q3h!#=&$[eS9VQ3Z!&C-$2S9WQ6EQ!s9,Q!sU$O4S9XO2Q1ZQ9Wg04]4S9YQ2pQ!#=8%iQ9BQ9Cg04^;Q2v!#<{$g04_MQ1[Q9DO2Q9=O5S9ZQ!&DA&8Q9XO3dQ3jQ3hQ1<Q2RQ2vO1S9[O2S9\f4f3f2f1f0OL!&aR+1Kg04_mS9]!#C[%9!#C[k:!sT,!#>/6!sE,!#>/$!s6-A!s61!#>/$!sF-M!t,2!#>/6!sE$!#C[N!#zE$!#HU'^g04a8S9_Q9UO1S9`f0!&5j%6Q15O1S9aQ!&{N%4bBS9bf0g04cOS9cg04d]Q6Fg04ekO2S9dQ9`O2O2g04K9S9eO3S9f!&6[%1Ef2f!y?$g!&@w%;f1O2O3S9h!#kY$i2^1rpB112^!wu%g4S9i!#D>%8Q9^Q9UO4!&fY49!#@?%8!&fY$9j!&eu-RQ5WQ!u[$h>S9k!u[&lO2O1g04iFS9mQ9^!se$g04jSS9n!sJ&oO3!&fT%!#J8$i2_1!#eg$_!&hC-1KQ!yj+:!yjl;!yjA;!yj2;!yj2;!yj2;!yj2;!yjA;!yjS!tc$=!yj+pQ!y],9aQ!xr+!xi+<!xi'q!#qD,^!sU$!x_'9Q9p!x_::!x_&9!x_&r!x_5pQ!xR%Q9mQ9!sv'!x@3!x;%!x90!t:4;!t:&:!t:&s!&mN3:!&mN4=!uZ%0O4!t3&!'0t%!yD1<!yDl=!yDA=!yD2=!yD2=!yD2=!yD2=!yDA=!yDS!#m4$!yD+t!yDC>!yD'u!yD<;Q9t!yD:<!x0&;!x0&v!yD5t!yD/t!sv&!yD3!x&0=!x&l>!x&A>!x&2>!x&2>!x&2>!x&2>!x&A>!x&S!#r3%!x&'wQ9`f1!x&51Ef3!&/E$!x0$?!x0'x!x0<<Q9w!x0:=!x0&<!x0&!+si+1!x0'w!x0/!sS&!x02!~FA?!t2&>!t2&z!~F4>!~F5!wH$@!~F4!y<+?!y<l@!y<A@!y<2@!y<2@!y<2@!y<2@!y<A@!y<S!tC$B!y<+{Q9`f3!y<86!y<-B!y<'|!y<<?!vx&@!vxlA!vxAA!vx2A!vx2A!vx2A!vx2A!vxAA!vxSBp+02C!vx+}!|A:@!{5&?!{5&~!{5+4!|A'}!|A/}!sS%!|A3!wv57!wv-C!wv&:0!wv<@!wv&A!wvlB!wvAB!wv2B!wv2B!wv2B!wv2B!wvAB!wvSCp+02D!wv':1!wv:A!wv&@!wv%:2!wv+5!wv&:1!wv-:!~s%!wv1!#57@C!t0&B!t0&3!#573B!#574!xU$D!#574!y&19!y&-E!y&'4!y&<C!y&&D!y&lE!y&AE!y&2E!y&2E!y&2E!y&2E!y&AE!y&SFp+02G!y&+5!y&:D!wx&C!wx&!+pw+8!y&'5!y&/5!sS%!y&1!w?/!#o6&E!w?lF!w?AF!w?2F!w?2F!w?2F!w?2F!w?AF!w?SGp+02H!w?+7!w?:E!w?&D!w?&!+mX+9!w?'7!w?/7!sS%!w?-!}AA!+O4%2!+O4%:9!}A4!+O442I!u2$!}A5!xK'F!xK&G!xKlH!xKAH!xK2H!xK2H!xK2H!xK2H!xKAH!xKS!v?$J!xK+:!xK:H!wC&G!wC&;!wC+<!xK&!vf%H!vflI!vfAI!vf2I!vf2I!vf2I!vf2I!vfAI!vfSJp+02K!vf+<!{P/!u#$G!{P1!w#3I!w#&H!w#&=!w#+=Q2R!#sM$:>!sH,O3S:?f!&Y+$]!su&!s[3!w\+I!w\lJ!w\AJ!w\2J!w\2J!w\2J!w\2J!w\AJ!w\S!tS$L!w\+@Q9G!w\+@!vk%3XQ9PO1O3S:A!wd<J!wd&I!wd&B!w/+>Q!w\%!s@%O3!#=V$ef0O1Q:?g04maS:CQ16!s8$16f1O!&</$ZQ16f2O1f1!#Tt$Z!&[|$M^S:Df3f2O2Q!s/$!#>W%E!t#%!%7t%:D!#aM$!s/%0O2!sh&6f3O1!sA$!tW&S:FQ:E!sB&4O1!t$$!sB&g04n?!#fr%3f0n20!'G9&12!s-%0i2`2b!#67$`i2a2b!&ZH$ai2b1n!s1$bS:GQ!uW4:FpB112`!s+$a!s+$bS:Hf0Q1;Q1GQ1;Q2z!+zE$:IQ:>Q3h!y'$zO!%:N&:DQ1;Q:I!uZ$!s1$>O2O3d!&>o%=S:J!#B%&!su,Q1J!s2%O2dO3Q:>O3S:Kg033mS:LQ1<Q:>Q1<!xN5L!xN&K!xN&M!xN+@f0!s?,O3i2c1b!uo$cS:Nf1Q:If0O6!sx5!+V_%2!+V_%:!+U{+?Q:I!s@,O3g05Y]S:P!#;A=M!ss&L!ss&!+AP3!s@&!#;A/Op+02N!#;A-f@Q5b!#32&!uY-!sj&K!sj5N!tL$f@O4S:RQ:GQ!x22!,O`%:SQ9[!x2'v!x23S!x2+9[!x22T!x21v!x2-v!x2%9[O3S:Ug03NHS:V!x2$S!x28N!wp%M!vB&!'ls+B!}Y&M!}Y+012cQ:JQ:KQ!sy&I!sy8OQ:S!t%$!sz&X!sz+C!t;%N!sy0S:YQ:TQ:UQ!z'%9[!s|8P!sb%O!s{&Z!s{+D!y0&O!s|0f3Q:S!y{-!tT/!sW&!tU'f0i2d3Hms!v~$d!w+%Q:>f0!'Wa%=Q9[!s3-!&xP%!#KX&@!'47$:[Q2VO3S:\!sD3WO2S:]!'47$:^!sD3_O2S:_!'3k$:`!sD3cO2S:a!'3G$:!tF4fO2S:cQ2gO3S:d!sA0hO2S:eQ2iO3S:!sN$gO2S:!s=$iO2S:jO2S:k!sx3[O2S:l!t\&m!sD23;O2S:nQ!'4/7!+[<$1O3S:o!s^3@O2S:pQ!'4+'MO1!sP%q!sP2!,3`%m!|/&rO2S:sQ!'3b7!t>&S:tO3S:u!so81HQ3=O!,Z;%:vO2S:wQ!'6j'!&u[$:xO3S:y!u|0aO2S:zQ!'5W'!sP&{O3S:|O2S:}O2S:~O2S;0O2S;1O2S;2Q5bQ:\Q:j!{/&!#Q[$L!y5%;3!s9$ZQ1<f0!y@$!{d&;4p+01cQ:[f8Q2QQ3hQ2kQ9b!s2$xQ9aQ2a!s/&:v!s/'rQ3XQ9aO1S;5!#=V$S;6!#ga$O6!tV$^Q:i!tV3WO2S;7!tV0X!tV,8p+01_Q:]f8Q2W!tV-WQ!t&2`Q:h!t&3_O2S;9!t&0\!t&,:p+01WQ:_f8Q2_!t&-_!t&3bQ:g!t&3cO2S;;!t&0e!t&,<p+01OQ:af8Q2c!t&-c!t&3dQ:f!t&3fO2S;=!t&0g!t&,>!'9z$:cf8Q2f!t&-f!t&/!sy2hO2S;?!sy0i!sy,@p+01JQ:ef8Q2h!sy-h!sy-!$[O,5bQ:mQ;1!t43[O2S;AQ!vy%[Q:lf8Q2[!sv-[!uu3oQ;0!sl2!~0$;B!tz0!~;7N!~;'!u<'Cp+01BQ:nf8Q3;!tD,3;!tD3qQ:~!tD3@O2S;D!tD2!~y%N!~y%!t6'Ef}Q:pf8Q3@!t3-@!t33uQ:}g05UDS;FQ1<Q!#3;$!#I@'L!#I@kM!#I@@M!#I@1M!#I@1M!#I@1M!#I@1M!#I@@M!#I@RNp+02O!#I@&;Gg05UbS;HQ9OQ:r!v_$1Q:tf<Q:rO1!$-b%:tO2S;IO6!vv$!x$$!#7$7!y'&S;J!yV6!sQ1O!yV3K!t:&;JO2S;LQ1EfA!t`$f0O6i2e1!$dv$e!xL$yQ:|Q!xG&w!xG&;GQ!u=&v!u='xf<Q:vO1S;M!u@'xO2S;NO6!sj$!u@'!x8%!z#$S;O!zD31!t~'!t|+!ty'OO2!tv&v!tv%S;P!tt&!tk&z!tk32a!tk'{f<Q2aO1S;Q!tk'{O2S;RO6Q:|!tk,!y-%!tk&S!tk2!sC%!tk0S;T!tn'SO2S;U!tq%2a!tq'!'Uu$e!$h'2:kQ;2O2eQ:R!sB$!#A2-i2f4__rc!s4$f!t6$di2g4Hinv!s4$gf1f0O2n211100001012!#Ls%!sF$=i2h3Hfr!s3$h!sSEi3H!,iw%i!sSC!s+$0!sL'0!sL-12]000i2j1e!u/$ji2k4Hso!$o5$ki2l3Hfb!s3$li2m3Hv!s3%mi2n5Hpin!#D-$ni2o4Hsc!'VE$oi2p3Hs!v%%pi2q2GE!tQ$q!#Nw$!&?m&2!'r?&4M!'V7$Q4WQ9eQ4XQ4ZQ51O4S;W!$8e&!$t:M5DQ5EQ5FQ5G!%-jM1!%PyV!%P_E5TO!$s=1!%9UE5UO!%Y/HQ1[!%Pv%mO2Q1Lf1Q2Z!%Xw0Q!'^+&!s+$!%0|~1LQ5YQ5X!'[i4;WO4eQ5ZO6Q!'[W6!xU,O3S;XO4S;YeQ;YQ!'[R$5`Q;X!'X=5!sP%ZeQ;ZQ!'DW'6PQ71Q!'$--!&tA-!&ka-!&a4-!&Da-!&,b-!%wW~!%wWm!${_,!&+,f!%s\,!&$e~!&$eDQ!&L<0!%jV<<p!%=9WKp!${&'!%jJ?!${&~!${&0!$zu5!$qI%Q!$lm%!$_4$9?Q9>Q!$^V+Q9AQ4`Q!$^Q$9eQ!$^Q+;[Q!$^D3!$[f$!$[W5Q!$[R%}O1S;\Q!$W/'!$[R?!$[J'!$[B'!$XJ'!$[5'!$[,=!$Z}F4[Q4d!tQ,!t,+M!sa,!$XQI;]!#e_&Q9QQ!$MU,!$ME,9TO9S;^Q;XQ3hQ!$Lh3!s@$O4S;_!$Lh&Q!$Lc+`Q3iQ!w:%!$LC/;_!$LC%!$L0<Q9]Q9^Q9_Q;^O1S;!$;|-1Z!#I?$f0Q9cQ9dQ;`O2O2Q9eO3S;aQ!$H3&!#}f58Q9^Q;^!#p{'!$Gg7Q9k!tD&b!$,K'!$G]$Q9n!s@&cO!$B>6!$GS49pQ!u20;aQ!$D7B!tm/!$Cu7!te-!s\&!t]:!#x%5!$C[0~p!$C[-!+1G/<!#HK'<!+1G'<!%F2%p!$Cy%7!$Cy89t!uj5!$@]A!uj/!$@C7!uj-!$@C%!uj4!tL'wQ;!$=>-;aQ!$<yB!tL/!$<_7!tL-!$<_%!tL2!w07z!w04>!w08@!w0+@!w0+@!w0%!$<c'7!$<c29{Q;!$9^-;aQ!$9A?9}!u\0!$5z7!u\-!$5z%!u\3!t:+!$5]?:1!t:/!$2>8!t:,!$2>&!t:0!vn6!$1|0!vn$B!vn8D!vn+D!vn+D!vn%!$2B'!vn2!uJ%!$1}>:5!uJ0!$-^7!uJ-!$-^%!uJ1!sx/DQ:7!sx0!$'?7!sx-!$'?%!sx-!vB79!vB4!,RO72!,RO'2!,RO'2!,RO$!$'C+7!$'C:::!u00!$#|4:<!u0/!#|w%!u00!s`%!#|]2}O1S;dp!#|]-;e!#|]D:@Q;\!#S,$!#yC1!#y%/!t$%!#y%6;e!#pt5}!#fu$;fQ;dQ!#pt%}!#pt1;f!#pt';d!#pt0;g!#g9&!su,!#pt&}!#pt$;dO3S;!#d9&;dQ:Nf1Q;f!#n5-!#tp-;fp!#tp,Q!#tk4:!,6?3!#tQ+!xm0NO!#Y{,!#V2+p!#to-7!#toD!t0$K!t08MO!#k/,!#]D+p!#u5-7S;i!#qq&!#sj3!#sQ/!x%%!#sQ1;gQ;h!s`&;fQ!#re=!#rL/!vd%!#rLM!sW%!#rL+!xO$!#rE&;d!#rE=!#p-$!#on$!#o<$!#np$:yQ!#n,914!#n,&;jO2S;kQ:tO3S;l!sW<U!sW+mO2S;n!sW&!t<%|!s];2s!s]+pO2S;qQ:{O3S;r!sW239O2S;sQ:xO3S;t!sD3FO2S;u!tA&v!sD3CO2S;w!t$&x!sD'!,%[$!y;5O2S;yQ;yO3S;z!sS,!#co+1M!s3,g03meS;{Q1gQ2L!#ce-!#r;,2O2O3S;!u{%!%/H&!#qr+2S;}Q!'k>'!t0$yO2S;~O2S<!+gN2!sX&<1!sm'!u,-<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AQ!#rd1;3Q!#rAD;jQ!#rJ:;m!s/'pQ!#rK&O3O3S<B!#iy/!#rO,;7Q!#r+>!s_2!#r+,;9Q!#qa>!s_2!#qa,;;Q!#q>>!s_2!#q>,;=Q!#ps>!s_-!sV&?Q!#pP>!sV,O!#pP2<@!si'!#pC@!tz2oQ<?!s_'BQ!#o^>!s_2qQ<>!s_'DQ!#o/;!s\2yQ<=!#ia8;]!#ia-Q;MQ!#iO&!#hT'5bQ;lQ<<!sg&;k!sg3;j!sg'tf<Q;jO1Q;IO6Q;l!tx'JQ;KQ!#kV&;j!#gk$!t,-oQ<;!t,'n!t,4m!t,0m!t,+o!t,9m!t,3:|Q<:!#jk8;]!#jk-Q;QQ!#jY&!#iX&!tn$rQ<9!tn'q!tn4p!sg+f<Q;pO1!sk%;r!tn'SQ;TQ!#jb&;p!uu4tQ<8!sR&!#t{'9O2Q!#km,;O!#:3&p+01FQ;sf8Q39!xc-9!xc2;vQ<7!s|3F!s|2J!#;1'xQ;uf8Q3F!sy-F!sy3xQ<!#z623C!sy2S!sy+yQ;wf8Q3C!sy-C!sy3zQ<5!#aW0!#`y,!#`I$!#hC2!%lc%9f1!&2k,<C!#`c'!%jMI=O3S<DQ7]Q<!&19'!#`SE!#b1&!&NH&0f1O2S<EQ<EO3!#gv$!s+$7f0!#8]%RO!%[i&RO1O!sy%!#D>$:!s+$;!s+$<i2r!+b8$!sB%r!v=$|Q<4!v=R!v$K4!ur$!v-'g06H!#zl$!%ld$gO2Q!'rg%=!vJ$!s$$!vEYf0!'V_$!#=/&f1f!#<w'!vP<!#<N$!vP@!vF,<0Q<3!vO$}Q;~!vO?!&@{UE!&3s/!usAS<F!y|$L!'T71S<Gf0!xt,fu!uLE!u:9!#i`5!%v724!&b0/3~!'L41!%8:%O!'K}$O3O!%vbH:!%v\/1Q49O4!#r[_!'|?%i!&_Z'!+pm'!%g|_!'HJ%i!srJ!%s/:!sT8f5O6!sXR6!sXT7O6!}oB@!&pC/!%w31!#voE!sa,!%uMV!#n[0!#q/5!#5p&2!'qA%3Q4JQ1Kf5Q1Kf6Q1Kf7!+rE$1yO2S<H!~i%Q<!'bM+!s+/!%sj6!%sR/f0!%k`+!#3E+!%kG'!}&,qfyp+02HO9!}1A!#Cc$<1Q<2!#3P;!&XM,!#4W'!,'Q$!s5+fUO3!~BYQ<FQ!#36$!uE'fy!#36B!#oz2!s$3Q!$&|$<AO2eQ;i!$&|3!s+$!$&t%!s+$g!$%jGh!sLH!$&^c!tl$j!s+$!zg%l!s+$m!s+$n!s+$o!s+$pi2s2L!#vD$sf0O1n200212c!sw%2!t$$!s'$i2t2b!t#%!,2q$ci2u7Rhold6!v8%ui2v5!s7$!su$vi2w5Rbits!s5$w!t|+0!uJ9i2x5Routp!s5$x!sUEy4!sU$B012y!v%7!sT1z3Ri!$Te$z!sSE{3Rpl!s3${!sSE|4Rl!#_E%|!sTE}4Rpt!s4%}!sTE~3Rnh!s3$~!sSD304Rhv!s4$30!sTE14Rnx!sT%1!sT?2!sT$23G25!sS$2i333G18!s3$3!wmD343G22!sS$4!tcE52G9!sR$5!sRE63G24!sS$6!u6E72G!sR%7i382G3!s2$8!u4E92G1!sR$9!sR'!$5W;3:3G1!sS%:!u4E;2G!va%;!sRE<3G1!u$%<!sSE=3G!#9v$3=!sSE>2G!wb%>!vaE?3CSbpB213?i3@5Csp47!s5$@i3A3CPW!s3$Ai3B3CI!s3%Bi3C3CIP!s3$Ci3D3CS!s@%Di3E3CS!s@%Ei3F3CSI!s3$Fi3G3CZ!sM%Gi3H3CZO!s3$Hi3I3CZ!sM%Ii3J3CZS!s3$Ji3K3Cf!sZ%Ki3L3Cf!t%%Li3M3Cf!sZ%Mi3N3Cf!sZ%Ni3O3CfZ!s3$Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R3Co!sg%Ri3S3Co!sg%Si3T3Co!sg%Ti3U7Cnofast!s7$Ui3V6Chooks!s6$Vi3W5CTOT!vn$3Wi3X6Cflush!s6$Xi3Y3CWB!s3$Yi3Z3CP!sP%Zi3[3CI!s3%[i3\2C!tN%\i3]3CZ!tu%]i3^3Csp!s3$^i3_4Cre!tX%_!,Jt:f6O1!#p_$!#f-$!#sg,wf4Q2xO5S<!-Qd14!#m1'|p,1vf7f6!,-+2!sY1~!sY,!#iQ'f6O1Q32!s,$!tU%!sn&!,,r;ei3`2RI!zi$`i3a2HV!s2$ai3b2HF!s2$bi3c1M!s1$c!s^$_!s+$^i3d1!s7$3di3e1s!s1$eo").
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvArms5.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflMem2.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
    ltac2:(KReplay.run1z (kr_t_InflA_Ll ()) [] "#35Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000S10g001VS11g0034S12g004Rg005>S13g005\S14g006AS15g006fS16O1O1S17O1S18g007KS19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g007nS1BQ!sv&;!sd%CO1pB1!u#$Dg008nS1Eg008PS1Fg009HS1Gf4O1g00:fS1HO3S1Ig00CPS1Jg00=]S1Kp,1v!sI$>nS1L!s4+DkS1M!s4+F<S1N!s4+GOS1Of5f4f3O3O5g00NiS1Pp,1vQ1Of6f5f4O3f2O3g00P;S1Q!sA'7f6f5O3f3!sA$QKS1R!sA'8f7f6O3S1SO2S1Tg06I4S1Up,1vf9!sB$4g06JRS1V!s:$:f9f8f4f5O6g00TAS1WQ1Wg018OS1Xg00BTS1YQ!w%%Zg06L:S1[f:O1O2Q1XQ!s2%Q1YQ14!s%$!sO$\O1S1]O1S1^O2O2Q!s{$Q!sv$A\S1_g06MYS1`!sn-!s2$Q!sV-EQ1Fg06O7S1a!s1$2<DS1b!sY'Y!x~7!yK$cO1!s$,S1dO3!uH$0<DS1eQ!wq'Q!wl'f8O3g06POS1f!sD69O3O2!s$%!u=+Q1ZQ1[f;!u{-;!u31!sL%_Q1`!sL-`!sL3EQ1FQ!uT$Q1b!sO'!t~%Q!ty89O3Q!tt8:!tt'g00`2S1gQ1A!s%$gQ1D!s%$g!t4$F!v%%`LS1hg00aUS1ig00bgS1jp,2fxf<g00cnS1kQ1?!w+1!xN%!s2+!s8+!s2+!}8$l!w@,m!s,%n!wV/!s9%oO2S1pf;g00dTS1qO5Q!tN'2Q!tI$f0O2S1rf1Q1qO5S1s!{Q$eeS1t!{Q'?f>f=O3S1uf;g06QhS1vg03\AS1wg00h[S1x!vF'uO3f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f0!x`0=!x`-=!x`<>!x`->!x`?>!x`E<!x`;=!x`'!tL3?!tL-?!tL??!tLE=!tL;>!tL%Q!z#@Q1hQ1i!xH+@Q1pf?!x>$Q1sO3Q!x9,CfBfAO3S1yf?Q1vQ1wQ!x&,y!x&/!w{'!wu'!wo5!u{$A!u{-A!u{?B!u{E@!u{;A!u{'!s|4C!s|EA!s|;BO3!vwRDQ1pfC!vw8GfFfEO3S1zfC!vw4z!vwK!uS1E!uSED!uS;E!uS%!s]:E!s];FO3!v0PHQ1pfG!v08KfJfIO3S1{fG!v04{!v0K!u47G!u4;IO3fAQ!#<s%KfIfHO4!}l'E!#?~$T\S1|fIg00UcS1}Q18!#6z&!#@q%~g00VFS20O3S21O2g00VbS22g00WlS23g00XIS24!tJ'!#7_'>!sf$25O1S26O2S27O1S28!x'&EQ1@Q1|fIQ!tC,;O1S29Q!t9%:O2Q!t4$ZoS2;!t+%O1S2<!sg>5Q1\O1S2=O1S2>!so&?!so'\?S2@!so,A!so>6O1!sd&B!sd$!#?M&5!#9}3!#:'-!s%%!vV%2CO1S2DO1S2EO1S2F!#:&2O1S2GO1S2H!tV>!su'!t[&IO2Q1|g00]PS2J!w8&2IO2S2KO3!si6Z!s_&L!s_$Q!sZ,LO2S2M!#?H+!#3S+!tR4!vp$N!so&O!vk'kMS2Pg00kjS2Q!s|%g00m;S2RfJO1O2O1!uNA!vf+!vN&SO1S2TO1S2UO1S2V!t?&W!t?'nXS2X!t%$!t#<^!sZ&Y!sZ&106S2Z!sZA!yL$!ws%[O1S2\!sj&]!xf%2Pg011TS2^!uZ'12eS2_!uZE!uB%`!su&a!u='ioS2b!ta,!t^7lO1S2c!s_&d!z>&`fL!sZ%!wx/!#4GMMQ1pfL!#4G7PfOfNO3S2efL!#4G22e!#;JM!uC'KQ21O2Q!~J4KQ!~4%<!s>5!}[$A!s>5!}5$H!s>5IO2Q!{Z1K!{;$Q!{;>L!te:L!te:L!te:L!te:L!te7L!te5!s[0MQ!|b&Q2PQ!|X'Q2RfN!yw8MQ!{x&Q2X!sI$!sG6!{e%Q2Z!sG;!{B+Q!{='Q2_!t?=!zz%Q2b!sv,!sD-!z_,P!z_`QQ1pfP!z_8TfSfRO3S2ffP!z_4f!z_G!#Sm$!#?8%!u0$N!x{:O!x{:O!x{:O!x{:O!x{7O!x{BP!tK:P!tK:P!tK:P!tK7P!tK3!sY0Q!zF;R!y,8Q!zF/R!y}6Q!zF/!sG:!zF9!t?<!zF,R!zF3Q!zF/T!zF`UQ1pfT!zF8XfWfVO3S2gfT!zF4g!zFYR!xa:S!xa:S!xa:S!xa7S!xa@T!t1:T!t1:T!t17T!t11!sW0U!yj;V!xQ8U!yj/V!yI6U!yj/!sG:!yj9!t?<!yj,V!yj3U!yj/X!yj`YQ1pfX!yj8\f[fZO3S2hfX!yj4h!yjYV!xG:W!xG:W!xG7W!xG>X!so:X!so7X!so/!sU0Y!y6;Z!wu8Y!y6/Z!xm6Y!y6/!sG:!y69!t?<!y6,Z!y63Y!y6/\!y6`]Q1pf\!y68`f_f^O3S2if\!y64i!y6YZ!x,:[!x,7[!x,<\!sU7\!sU,!sS0]!xZ;^!wA8]!xZ/^!x96]!xZ/!sG:!xZ9!t?<!xZ,^!xZ3]!xZ/`!xZ`aQ1pf`!xZ8dfcfbO3S2jf`!xZ4j!xZY^!wk7_!wk:`!wk;a!vR8`!wk/a!wJ6`!wk/!sG:!wk9!t?<!wk,a!wk3`!wk/c!wk5!so-a!u_;b!tF8a!u_/b!u>6a!u_/!sG:!u_9!t?<!u_,b!u_3a!u_/d!u_1!zJPeQ1pfd!zJ8hfgffO3S2kfd!zJ4k!#`NM!u$$c!w6;d!uu8d!w6/e!vm6d!w6/!sG:!w69e!t?;!w6,e!w63d!w6/g!w63!sm-e!u-/f!te6e!u-/!sG:!u-9f!u-8e!u-/f!u-3e!u-/h!u-/!y<PiQ1pfh!y<8lfkfjO3S2lfh!y<4l!y<Sg!v]/h!v<6h!v]/i!sG9!v]9i!v]8h!v]/i!v]3h!v]/k!v]1!sk-i!tc/j!tc6i!tc;j!tc8i!tc/j!tc3i!tc/l!tc,!x@PmQ1pfl!x@8pfofnO3S2mfl!x@4m!x@Sk!v:/l!v:6l!v:;m!v:8l!v:/m!v:3l!v:/o!v:/!si-m!t@;n!t@8m!t@/n!t@3m!t@/p!t@'!wRPqQ1pfp!wR8tfsfrO3S2nfp!wR4n!wRSo!uo;p!uo8p!uo/q!uo3p!uo/s!uo,!sg-q!sg/r!sg3q!sg/t!sD'!vVNuQ1pft!vV8xfwfvO3S2oft!vV4o!vVSs!u>/t!u>3t!u>/w!sD%g014Cp,1vp,1CO2g015U!#kE/!#n#2g016[S2p!s<-O2d!z{$1g017>!ss,!v#$X!x1$Pg018kg00YZS2q!t6$:?S2rO2Q!#qE&!sV$g01;VS2s!s<+g01<2S2tQ1~Q1YQ2FO1S2uO2S2vO2!uQ$Fg01<OS2wQ!#r7/<O1S2xO2S2yQ1_O3S2zO2S2{!tJ$<o!tt12sQ1_Q!#q$'2S2|!s=&2P!s=+!#s6,5Q!#kH$}O1O1S2~O1S30O2Q!tc,Q2w!s_,29O2S31!tV%32O2S33!tV$>@!tV8!#sI&2S34!tV-;!tV6!#n]'2~!tZ$35!xF$!s$$S36O2S37!te3!sn'!v=$38!te&!tr$:!te$?P!te8^!te,;!te-!}U'!#wz&!u~&S3<!xo&1Z!sB-S3=!sv$!#xO&!xI,EO1S3>O2S3?O2S3@O!vG$A!t`$@a!t`8Q!s|,B!t`-!#C;&!#yS&!t`+C!t`'_!sB-S3D!sv$!s7&Q3?!tH%EO2S3F!tM$B2p!{<31_g01CCS3G!sn,H!tR,!s='Q!$:8&!tR&g00B:!#4&&F!sD+!wJ&I!s=&!sd,_!#4Z'!uk'!sw-1X!sg,!vf+!#x%%7O1S3JO1S3KO1S3LO2S3M!#9X&!sp%!u1,!y3,!tH+!y3%N!tP&!s$%S3O!v,$DT!v,6!#4f'O2S3P!s:$!#~q'YQ2SO1S3QO2S3R!sj$Eh!sj8N!vL,s!s4+!uS->O1S3SO2S3TO2!so$G;!so2!we,HOS3U!sw/!s4'Q!sd%!sU2I`S3V!sU0V!sU5!sR&K1S3W!sR0W!sR0!tk&L!#6Z0MXS3Xg01N4!s=0OFS3Y!#35+30!s<$PX!uO-3Y!}n,36!sF$Qj!sF-!y2&!|u-Z!sZ$!}S5!#S~$g01S<!sf5!{{-[!sf$!|Y5!sf+TN!tn1!{Y6g01U`!ua0W3S3\Q23!s%$!#7V&2qO2S3]Q2rO2S3^!}z$q!s4&_!v604g01X:!tF/\Q3^Q3_!v<04g01YM!sL/Z!sO-!v144!uI+Z!t{-Q3[!s[-!u~4!s[,\3!t^7!v+54g01]F!sR1!uR-!u84^Y!sR>!u;5g01_l!sX>!u85g01a?!sX=!u89bRp!vv3!u/-!v|@cep!v|3!sa0!w&>e8!tv2!s^-!tv9fK!sX2!tg3!v0:g^p!uV4!sa4!tA6!ty+i1p!u\4!t83!sg@jD!sg-1X!|5-!#81,3K!#=x$`O2S3a!|i$kW!s^137Q3^O2p+01SQ!$La'p+01Zp+01Yp+01XO3p+01VO3g01ll!sJ-[!sO,!sJ%Wp+01T!vB$n>!s7$O1g01oT!s[-\!s`,O3S3b!t1$p+01UO4g020e!s7$!x++g0227!z2-!#<9,cg023Gg024gS3dQ3b!sT$6AS3e!sK'!sy$7R!tM-]!tR,O3S3fp!u]'V!sR$8eS3gQ1i!s=$!#B0?cO1S3h!#B$'2Q1~g029nS3iQ3ig02:MS3j!wH%kQ1dg02:lS3lQ1FQ1bQ3dQ3!#X0$2O7g02=b!ts-^!tx,O3S3mp!w-'WO4Q!tn+Z!#CxA2U!#Cn+!tp&Q3k!sO15Q2=O1S3n!tw%oO1O1Q!ts$g02?5!tu$m!tu-@S!tu-_!tz,O3S3pp!xH'X!tu/[!#EoB4Q!vf-!tz+ZQ!vg$Q3kO1S3qO1S3r!sd-!$Lp0!#@T$s!sl1!u>+Ag!u>$p!u>-CF!u>-`!uC,!{-%!y6$Y!y#$DXQ3IO1S3t!uH,]!}R-!#Lc%3iQ3j!}b-!tJ+E1Q3d!t6&a!t;,O3S3u!t^'!~5'2F!~c$Q3up!xn'Z!vh/]!#3m,!tF3K!tF2Gbg02IAS3vQ!t7,g02J[!uo-b!td,O3S3wp!x>'[!tE/^!#4K,!tE22Rg02KmS3xQ3w!w:0MGQ3v!s;&!tI&Ng!tI-c!tN,O3S3yp!wI'\!w=$P!#7s$+01_!sn$y!#Q?$2QH!sj-d!so,!w~%!vz$]!sg$RY!sg'`O2g02S!#4g-e!sd,O3S3zp!u}'^!sb$U?S3{!us&aQ2PQ3]!z8,!y|+2!z_'!s%%rO1S3|O1S3}O1S3~O1S40g02VGS41Q3xQ3z!s]$5g02Wd!t[-f!t`,O3S42p!v7'_O4Q!tV+b!tV&30O2Q!t#$Y8S43Q3xQ42!t#+ZV!t#-g!t+,!v=%!vI$`!uY$[jS44!s:$!#?r$!v{$]4!sd-h!si,!sd%!vN$aO4Q!s_%d!#BS/3g02^!wb/i!sj,!se%!uX$b!se+e!#@Z/3g02_\!se-j!sj,!se%!u>$c!se+f!#=153g02a0!sk-k!sp,!sk%!uE$dO4Q3t!sn&h!#<U53!}F%p+01R!$K$7!s}$!sx%S!sG<k!#\o%XQ1_Q2!{A$l!#50$!s;+b!s;1!#Mv$P!sS,!sH1!#Ac&!s}/R!s}643!s}:!sS'!sH1L!s}0!#X{$2kGS45!sU'!tH2!t6$!si+Q41!ss-X!s5,!#J,,!tl+23!sF-!tT/!u?3!uW+Z!sJ-s!s5,Q3S!#N+/Q2X!sO1!s5'!#AG%!sn-!s$9!#`:Np+01oQ1pp+01n!#`@6p+022p+021p+020O3S46!sS&!#`L046!#`LJ!y\-n!y\7o!y\:o!y\+o!y\Bo!y\7o!y\:o!x-+o!y\;Q!yW%o!yW@o!yW+o!yW1o!yWB!tO3!u:3!yW1o!yW1o!yW<o!yW1o!yW2o!yW?!wW020!wW920!wW'!sH'!wW;!sh-!wW,!s}7!sS'!sH1!wW;!sP$!wW<!sn%1!sn-X!s5,!wW?!tO4!u:3!wW0!sJ's!s5,!wW9!sO-!s5'!wW/!sE%!wU9!~-P23!~-%22!~-;6p+02!v_$4O3S47!sS&!~-27!~-Q!xv$2!y@:3!y@+3!y@B3!y@73!y@:3!wo+3!y@B3!y@@3!y@+3!y@13!y@B!tO3!u:3!y@13!y@13!y@<3!y@13!y@23!y@=!w@44!w@+4!w@B4!w@74!w@:4!uo+4!w@B4!w@@4!w@+4!w@14!w@B!tO3!u:3!w@14!w@14!w@<4!w@14!w@24!w@9!}XS7!}X&6!}X;:p+029p+028O3S48!sS&!}X28!$k2O!y%+6!y%+6!y%B7!y%77!y%:7!wX+7!y%B7!y%@7!y%+7!y%17!y%B!tO3!u:3!y%17!y%17!y%<7!y%17!y%27!y%;!vi18!vi78!vi:8!u@+8!viB8!vi@8!vi+8!vi18!viB!tO3!u:3!vi18!vi18!vi<8!vi18!vi28!vi7!|jS;!|j&:!|j;>p+02=p+02<O3S49!sS&!|j29!#;DP!v>$:!xR7;!xR:;!w%+;!xRB;!xR@;!xR+;!xR1;!xRB!tO3!te+!xR8;!xR1;!xR<;!xR1;!xR2;!xR9!vR1<!vR:<!u%+<!vRB<!vR@<!vR+<!vR1<!vRB!tO3!te+!vR8<!vR1<!vR<<!vR1<!vR2<!vR5!{|S?!{|&>!{|;Bp+02Ap+02@O3S4:!sS&!{|2:!{|P!vH%>!x;:?!vj+?!x;B?!x;@?!x;+?!x;1?!x;B!tO3!te+!x;8?!x;1?!x;<?!x;1?!x;2?!x;7!v;4@!tj+@!v;B@!v;@@!v;+@!v;1@!v;B!tO3!te+!v;8@!v;1@!v;<@!v;1@!v;2@!v;3!{NSC!{N&B!{N;Fp+02Ep+02DO3S4;!sS&!{N2;!#B8S!v=$B!vS+B!w|BC!w|@C!w|+C!w|1C!w|BC!tO+C!w|-C!w|:C!w|1C!w|<C!w|1C!w|2C!w|5!ud1D!ud@D!ud+D!ud1D!udBD!ud+D!ud-D!ud:D!ud1D!ud<D!ud1D!ud2D!ud1!z`SG!z`&F!z`;Jp+02Ip+02HO3S4<!sS&!z`2<!z`P!wM%F!wM@G!wM+G!wM1G!wMBG!wM+G!wM-G!wM:G!wM1G!wM<G!wM1G!wM2G!wM3!uD1H!uD+H!uD1H!uDBH!uD+H!uD-H!uD:H!uD1H!uD<H!uD1H!uD2H!uD/!yiSK!yi&J!yi;Np+02Mp+02LO3S4=!sS&!yi2=!yiK!w,-J!w,+J!w,1J!w,BK!w,+K!w,-K!w,:K!w,1K!w,<K!w,1K!w,2K!w,1!ta1L!ta+L!ta-L!ta:L!ta1L!ta<L!ta1L!ta2L!ta,!xfSO!xf&N!xf;!u7$Qp+02PO3S4>!sS&!xf2>!#C[L!vJ+N!vJ+N!vJ-N!vJ:O!vJ1O!vJ<O!vJ1O!vJ2O!vJ/!t44P!t41P!t4<P!t41P!t42P!t4'!wVSS!wV&R!wV;Vp+02Up+02TO3S4?!sS&!wV2?!}>P!uu+R!uu1R!uu<S!uu1S!uu2S!uu'g03GU!s>,T!sw$g034KS4@g034kS4AO1g035WS4BQ!s3&67S4CQ1F!s3%US4D!s3'9aS4Eg037WS4F!s;'8BS4Gg038aS4HQ4Hg039AS4Ig03:ES4JQ1Fg03;0S4K!w>$!$SJ&g03H<S4LQ!s>&~O2S4MO4g03<:S4NO7g03<ZQ!t8&Q4IO2S4Og03=<S4Pf0f2g03=nS4Qg03>HS4Rg03>hS4SO2S4TQ1EQ!s9$?Hf0f2O2Q4SO3dg03@4!t?$_f1O3S4UO4S4Vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q2s!$,V'1~O2f0i267__arith!sI$6Q4@!vp$Q!vx&Q!vs&Q!vn&Q4E!uR,GQ!vZ$Q4IQ!vP$!v3'_O2S4Wg03;SS4X!s<&3!uW$YO4Q4NO7Q4OQ4V!u-%!tz%!tq&!yI%!sS%Zf0!td%O5!yx,!y#%!ya&!yW-U!yv$3TO!$Fz'3HcS4[!sH3!$Gj%!x#$\!{10V!sF-!t$/W!zY%!$$b%!s+$!s^&!sl%]Q3Xg03IKS4^!s\,XO1f1O3pB0000i272Ha!|T$7Q!sW$!tH't!sX0!t60!sR$!u6$!v,%_Q4\Q4Z!tp&!u`,!s+%S4`!t$&!tT%3S!tM,!tG%S4a!tJ0!sh0!sF$b!#3m&Fg03@SS4cQ4Ag03A3S4dg03A_S4e!sD%CRS4f!xF$|O2S4gQ!s?$Q!s:&qO2!s1'jO2S4hO3O3g03D;S4iO2!y|'O3Q!}x,IoS4j!t'%DgS4kQ1Ff2O2S4lf1Q!s5%3O2S4mO4Q!~<,EES4n!zQ9!s=:!{#>g03EiS4o!uz$!%Q$%2S4pQ4LQ!zy+S4qg03G3S4rQ4H!{yD!ss%4!ss+sQ4Lg03JMS4t!sG$MQ1?O3S4u!t-&O8Q!t$+!u98g0373S4v!uUTQ4WQ4X!ta'6O2S4w!uK+x!saBw!u{$s!ts'7!tsBQ!tn^p!tc+yQ4q!t9/!sz:!u2I!w#'S4zO7O8O8O8!#45:i284__x1!|G$8i294__x!#;L$9i2:4__x3!s4$:!|@+Q2sf!#4H$S4{Q2sf3!|o$S4|!#39&!#;V%f!xu$}!sV$f3!#;q/!{G%~!sd&!#<5'4~Q4|!~L1!}n-8!s+$9!s+$:f0!#3Y/Z!#5%$!s2'!#<j%ZO1f5f6f7O6!#6^$i2;6__sat!#6n$;i2<!s6%1!s6$<i2=!s6%2!s6$=i2>!s6%!vS%>i2?1H!s1$?!#>52T!#>50TO!$Yr&g06SIp+02S!$9~,cp+02WQ!$J]&fjO6!$<o'2SQ2!$FE03oO1S50O2S51Q3rQ1[!#7U&5g06T\Q1`!#6V%!sA&X!#=Y%S=S5!#88$!sG7!u6$!s5'!sI,!wT$!s]/Y!s]+Y!s]1Y!s]+!s?&!#CWPZ!#CW%Y!#CW:]p+02\p+02[O3S53!sS&!#CW053!#CWI!uF+Z!uF+Z!vF&]_S54g03^@S55g03_NS56!wT&Wg03`ZS57!v=$g03adS58!|}$c!{u$7!s/'!wx'!s5&@!s50!#EW+!sD%b!v_'!s6&Q!sE1R!sE1!#J'$!sU-X!s62Z!sV21!sF2^!t,1_!sE1!v6%[!s6,[!s6+@Q1FO1O3!s$?g03bAS59!s0$cNS5:g03dWS5;O4S5<O3S5=g03j=g03gaS5>!$FN0!s%a40O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XQ50Q3rQ!uOM!s^%YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO4S5gQ4cQ!zu$eaS5hg04K9S5ig06UCS5jQ5>Q!sY%kQ!sW%l!sW%Q5hQ!sM$@lg03hoS5mQ1!tH$nQ5kO4S5oQ4@Q55O1O3S5pO3S5qg03lU!|$'Q!#4=-[!|d+[O1f3g033mS5r!ye11F!#^q%!s9%\O1f0O3i2@1z!}`$@g04>_S5s!$t]15t!#6k&!$ul+5u!s:'9!#4C%_Q31!#D[15vQ5s!$m^15wQ3H!sb'!s7$x!se'N!se3y!#Ep%2uO2S5zQ!#Gq+u!#Gj+v!s\3{!#Ex/2u!#Ex35|!#GD0v!#Ex15}!#G8&`O2S5~!tF,3`!tF+3a!tF260!#G@0`!tF461!#G@0a!tF262Q5!${5+!v<%63!tt'!${b+!vP+2y!tR34Q!#KR-`!wq$65Q!#KJ1a!#KJ9b!#KJ4S66!vm1!sO$c!#K=-!uT'!#K:<c!#K:4S68!w''LO2S69!w'-L!w',M!t\3:!w'1L!tU5;!w'1M!tF3<Q4_Q4`Q4aQ4b!tR'>O2S6=!tR->!tR,?!tR3>!tR1>!tR5?!tR1?!tR3@!xW$!$|k/6A!vW';!|s+6B!xZ,38!tU3CQ1F!#SP4kQ1Ff!sc$D!#SUIwg03FLS6EQ!#Hw'!#F0:!#F$$!#3O'f0f0O3!#DN$f0!#3]%lO1O1!#Cx&A8!#Ch$29!s8$Ai2B!s8&3!#D4$Bi2C!s8'!s\%Ci2D!s8'!#D8$Di2E!s8'!t]%Ei2F!s8'!ti%Fi2G!s8'5!s8$Gi2H!s8'!#EX$Hi2I!s8'7!s8$Ii2J!s8'8!s8$Ji2K!s8'!u&%Ki2L!s8&4!u&%Li2M!s8'!u&%Mi2N!s8'!u&%Ni2O!s8'!u&%Oi2P!s8'!u&%PQ2w!#7E,!|@$g03meS6FQ29g03nBS6G!$\b$6HO2S6IO2S6JO2g03nb!sb-6Jg03oE!#G>+!sA+O2S6K!{1$!sS-O2S6L!#Im$!sC3!}n%!tO$Q1ZO2S6MO2S6NO2S6OO2g0400Q6KQ6L!s+$Og040Y!s1$KQ4Qp-0Q6KO2O3g041?Q!#K{&!yC$i2Q1x!yY$Q!s9%Q1Fg041d!#Kl$0O2O1i2R1y!sJ$R!sP&!#;#5Q4Q!#:x/O2Q6JQ6Ng042BS6PQ!#ME'!s%+2t!tQ$!sz'!s18!sJ$!{y$Q!th%2hS6Q!tv+3KS6RQ2t!ty&4O2i2S1m!sc$Si2T1n!s1$TQ1~Q1~!tr'~O2Q6IQ6MQ!tf86F!tfE6F!tf/Q!ta'Q6RQ6F!t\,!tW%!tR&29Q29!sW&29O2Q6HQ1Zg043og044TS6S!tS-GQ6G!tK;S!tE'Gf0O!#IK&QQ3rQ1Z!u['ZO2O<OBOBO<O6Q5tQ5vQ5wQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q62Q63Q64Q65Q66Q67Q!#8\'6MO2!#7,+!s4$!#7,$6!#>\1!#7&/6M!#7&2!#7#/!sb0127Q69Q6:Q6;Q!#8\16=Q6>Q6?Q6@Q6AQ!#6a8!#6W-!#W<mK!vh'S6TQ4X!#73+S6U!#VxD!#d/&1^O2S6V!sa+WO7S6X!#X&i!#\9'3Q1=O1O3!#ZF'!#X3<!wU$!#9%$!#4J$Zf0O2S6YQ1Xf0!t~&!ul$[Q1WQ!#WY%!#45%1Y!t7$S6\!#k}$!x3-!#9g+nO1!#@{$!#6x$!#8:$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#VQ$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2U!#7n&!#9`$Ui2V!s8'!tL%VO4O3O6O8Q1gQ4BQ1CO1S6]Q6]!u|$EQ1BQ6]O1g0453!#IG%X!%Ez$g03kKS6^Q!#RR$YQ!#RMjZO!#RM?!sE,!#RM$!sU-X!s62Z!sV21!sF2!#RM6!sE,!#RM$\O!#RM0!s6$!#RMFQ59O3Q5:Q5;O4S6_Q5XO2Q50O2O1Q3rO4g0469Q6]f0O2O!%F1$Fg046[f0O1Q6^Q6_Q5fO2O3O2i2W2bs!za$WO2eQ!#Vv+Q5<Q5gO4eS6`Q54Q55Q5=Q5lQ5p!#Wt$6^!sI$kO2S6a!s4'fO2S6b!sp6lO4e!sm-!#OB'!#6&Y!#4nKp-0Q!#4qmg04?PS6c!sB7f3O6S6dQ!#3y$e!#3y'6W!~{Ci2X4__p!#d6$X!u%&1Wf1Q!~w%fQ1Xf!&DB$S6g!~b/!s+$X!$B3'!yq%!$mu%!s2'!z<%!tE%!~z~!~z%Q1XQ!x},nO2!xz6oO4eg047X!x|%O2S6hO6O6O6g0489S6i!sU/!#V+%gQ5qO3O4S6jeQ6jg049FS6k!sB$!t,'XQ6_O3S6!#Va'o!s/'!s8+g!#VS,6mO3O3S6nf0O4Q!tD+XQ6_Q6nO4S6oeQ6og04:ZS6p!|X$@Q1|!vo$Q21O2S6q!&+y3!sD&:O2S6rQ2<O3S6s!sG6?O2S6tQ2AO3S6u!sG6BO2S6vQ2HO3S6w!sG6OO2S6x!%U0&!%e4+p!#DC&!u\%y!sa6WO2S6z!sa$X!sU'!sS${!sS6YO2S6|!sS$Z!sS0}!sS6]O2S6~!%Vm4!tc170!sa6aO2S71!%Sx$!t6/72!sS6dO2S73!%T/$p+02]!sS'4Q3XO2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2p+02;Q6pQ6sQ7<p+027!s4$uQ7;p+023!s4$wQ7:p+01o!s4$yQ79p+01f!s4${Q78p+01b!s4$}Q77p+01^Q6pQ70Q76p+01Z!s4$2Q75p+01V!s4$4Q3Xp+01UQ20O4!s$5!uj,6qQ22Q!#;X'Z!#;Xk!#eI+!#;X7!sE,!#;X$!sU-X!s62Z!sV21!sF2!#;X6!#fo,!x0'Q!#;X-!s6$!#;XT7=Q5>Q5VO1S7>!%]w26r!vi&7=Q5X!sD4t!sD->Q5YO1S7?!sL4v!sL-mQ2GO1S7@!sL4x!sL+g04;5S7A!sz$\O1!s-$]O1O2S7B!s^4z!tR1_O1S7C!sL4|!sL1`O1S7D!sL4~!sL,!tM&b!tM&c!tM%E!sY3!}6%!t#,[O1S7F!sL43!sL-k!sD&3XO2!s$5S7GeQ7Geg04<CQ7=!{$%4cg03KGS7H!#@'$=QS7IO2S7Jg03KgS7KQ1FQ7IQ1~Q7>O4Q4cQ7JQ!s=+29Q5X!s=6>Q7?!s=5!$0\&7@!sY6NQ7B!s=6VQ7C!sp6^Q7D!sT6\Q7E!s=6`Q7F!s=6cQ5kO4Q4@Q7J!{C9S7LO3S7MeS7NQ7MQ6p!wC$!#^^$7O2S7OQ2sQ27!%@42!s%~!s%a2!%_3,!s$%S7P!s93!sG3QO1S7R!sLA!s$CS7SO1S7TO2S7UO2S7V!vi$WQ6B!va$!#65&!sH%WO2S7X!sH&5u!sH$@!sH0YO2S7Z!sH&3PQ2s!%Z;0CO1S7[O2S7\O2S7!#L_$!x&+bp!#Ib$O2S7^!t+$!s8'Q1YQ!ug%_O2S7`O2S7a!sc1!%`1+7b!sb$Q!th0cO2S7d!sY1R!t>-e!sZ$!s8'Q!t6%fO2S7g!s[0!#8<$!s[&hQ2s!s8,!s[&iO2S7j!t81X!s[-kQ!$#q'!uP&15Q7S!wU%lO2S7mO2S7n!sh1Z!sh-oQ!$9A'\!$9A%S7pO2S7q!tz11!s[-r!tz$1!tz1sO2S7t!t81!%eT+7!xQ%^!vg0vO2S7w!sY1_!t6-x!sZ$_!t61yO2S7z!s[0!#:v$^!s[%{Q!#~A'^O1Q6!y4$|O2S7}!s[1[!s[-~Q!#bz'!s[+80O2S81!#@u$82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?Q6pQ7OQ7U!#NJM!#ps-!#9A$8@!#ps2dO!#ps8!&&i$!#l:08A!#ps5f!#ps58B!#ps;fO!#ps48C!#P9~!#P9?!$:aBPES8DQ1FQ!s+%!$F@+!#6E?35!#5<98EO2!sk&2!xn$FO3!s{:4!%gh$8G!se/HO2O3S8I!#_`/Q6d!$7~-!$8cCg04@4S8!#^q&8FO3S8KO!$;x+!#Rd>!#R\1Q1!%uE%Q8E!uI$Q8HO2S8Lf0O2f!$2$&_Q23f1!ui&!#uA0!#R{+2{!#y4'p!%I\%B!#Rk~!#Rk'!|_M8@Q8AQ8BQ!zpR!zss6d!#f;X!#dN32FO1O3S8N!ya+!#Y'84O6S8O!$@90!t8?8KQ!$O>'7TO2S8P!yvPi2Y4__p!#l4$Y!v`,1Wf1Q1WQ2sf0Q2vO2f!$U=$2sQ8M!t8$!yq5!s+$Yf0Q2zQ1XQ8L!$$3-!z01!tX%!z0~!z0%O4S8QQ6pQ7XQ8>Q6pQ6BQ7W!zG~!zG'!#69~!#69/Q4W!xp$!#4R/S8R!yU,x!xxIS8S!#3s+2sQ1_!#3`&S8TQ4}!x^5S8Uf0Q3:!#Dc'p!%Xh$!t&$!#3T~!#3T~!#3T~!#3TY!#;X%w!$W:&6O2O3Q4LQ!#3T+!#39$S8V!#:<Iw!se$!#31&S8W!#:+I!#3+;Q2Pf0!ti$!#34,S8X!#qt$!#4H$Y!#39=39Q34!y_2!#3'~!#3'1!#]$$ZQ8=Q6pQ5uQ7Y!yv~!yv$Q8SQ!|O%3!#Mj'p!%`\$!tf$!|O~!|O~!|O~!|Om0!|O;!|L+!{wl0!{w0Q!{jA2Q2|!xz2!{j~!{j3[!{j$]Q8<Q6pQ3PQ7\!#;o~!#;owx!#;E%\!#;EU]!#H:/!#;E$S8^!#;H$_!#;H9`f0Q3R!#XA'p!%q[$!t,$!}w~!}w~!}w1!}tt!$-6J3QO2O!$`D4!#HCE!#G1$[!se,!#M~Pf1!$,_$!tO$2!#:]%[!#M`93P!xh~!xh>O4S8a!}e$aQ8;!s/$^Q7`fY!#7z~!#7z+!s%5!vZ$!s%74cQ4AQ4d!$k00~O2!s71}O2S8b!s:1rO2Q4hO3S8cO3S8dO3S8eQ!$kP0S8f!$F%+j!sc$!s+%!$r_$f8!s6B5!$F_%8O2S8g!#sp$f!sq2!s+%!sM$6O2S8hf3!s5&7O2S8iO4f8!sw'!s2%!sX-4O2f2!sD,S8jO4O4S8k!#J%z!$jH'5Q!%6=%!#Cj&l!#Q&::O6S8mO7S8n!$j>C!#<UE!tM$2UO2S8oQ4wO3Q6E!s<'[O2S8!$jH&!t;`!ub%8o!srK!vmcl!vh-q!vh;;O6S8rO7S8s!t_Z!t#:<O6S8t!s[R=O6S8u!s[R>O6S8v!xWBp!#X,3E!}D%!#Q<&!s$%!w[{L!w[&3J!w[-x!uH;?O6S8yO7S8z!t_~!t_$1\!t_-{!t_;@O6S8|O7S8}!t_w!#c;%!}#%C!t_-~!t_;AO6S90O7S91!#<YU_O2S9!t4+93!$tS$S94!s/'5!$tc>!#<s,9!s+$:i2Z4__x4!s4$Zi2[4__x!sN%[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x!sr%^!#Hn-i2_4__p!$uS$_i2`4__p!t-%`i2a4__p!t-%ai2b4__p!t-%bi2c4__p!t-%ci2d4__p!t-%d!#;PS!#E,'7O2S96f8O2S97Q1!%LE%f7f1O2f5O!$`/%!sF%8Q1WQ98f<O2Q1Wf>Q1Wf?Q1Wf@Q2sf8!&Ug%O!$vq%!#ZT$!s_$9fBO2S9:!sf$9fDO2S9;!tR&8Lf8O2fFO2S9<!sn%7_!#n@0!s+;S9=!s;2!#AE&!$wq%!s+$Z!s+$[!s+$\!s+$]!s+$^!#L_-!s+$_!s+$`!s+$a!s+$b!s+$c!s+$dS9>!#h~$33Q3:Q3=Q3<Q3;Q3O!#uf+m!#uf&9?!s8-!#t=$!sB$!&0w'!%H]%!$^g,!$he'!$dR'b!s]&fJfffnp!&8'&bp!&4v&d!#cG$!#C9$!#Co~!#Co&9@Q6pQ7dQ8:!s/$bQ7c!#WB~!#WB0!$4z+p!&;z$!tf$!#WB~!#WB~!#WB1!}qL!#FF940O2S9AQ8eO3Q!%2A8!#Dy6!s+$8hf9!#Dd,!s22!#E{/!s66kQ1Ff9O2O4O4S9B!#F34m!s\68gO4S9C!t0/!sH04Q8iO4S9Df2!t0&5O2S9E!$</%!#F/X8lQ8rO7S9F!#<kw!%3o&8GO1O2S9G!#C9,4Q!$AY$S9H!#DT'!ss?9H!#<#,DO2S9I!#Q95!#F&[9G!#;j'J!#F,~!ur$<O2S9!#ya&S9LQ8t!#Bn[!#Dr<!#_\H9I!#_T3v!vrG!#C6D!#AwD!#@`,8W!#?w$!s$,!#?zL!#?r$!#?j$!#?b$!#?Z$!#?R$i2e4__x!sR%e!s+$!#aP&B012_!s+$`!s+$!%AE$b!s+$c!#44S!#>K$9O2S9M!#=c$f7f8O2Q1Xf8!}d%NO2Q!#>u'=!#>u$?!#bq+4!sU$2vO2f@O2O2Q9:Q9;Q!#>F'T!#>FH!#>Cce!s+$!#>IG!#>@/EQ3BQ3OQ!#>'/!$4R$!s0$3!#>54L!#>5E!#;&%fJfRf^!#>4'a!#>4~!#>4AOQ6pQ7gQ89!s/$eQ7ffQ!#Z}~!#Z}W!#Yu:!s+-9E!#Xm2!#Xy4!#ZL;!#Z2?!#Z$$!#YQ'9P!t'8!#:m$!sL,Q!#;z$R!#:nB!#X[hwQ9G!#XP$!#74'!#4aC!#8lC!#V\[!#VA<!#82<!#UcB9KQ4LQ!#UP'S9S!#US1!#Oo$S9TO8S9U!#6vn!#6hMB!#NrW!#N^-1f7!#N^%!#Lr~!#Lr6V!#5X/DQ3C!#5[7!#5QYR!#L`+Z!#5R~!#5RMWQ6pQ7jQ88!s/$hQ7ifM!#5R~!#5RW1!#J495?!#iT'9AQ8cO3!#J<T9E!#J<=!#If59Pf9Q!#IQ%!#58$!#55B!#H^ywQ4XQ!#H>O!#5n'!#H3a!#6o$9G!#hA'!#F},X!#6rd!#5t:q!#H$x8v!s@<yQ!#6a3!tDRxQ8|!sd]{Q90!sd]!#bc;BO6!#9'-3!#H{2!#9,q!#HuNB!#a#XFQ!#Ht'1f8O2Q9NO!'4>'Pf8f2O2f6!#a#'9O2S9YQ1WQ9Yf>!#I0$@Q1WfAQ1WfBQ2sf9!#a#7!s_$ZfD!s:%9ZfFO2!#`y+9O2fH!#zh$9!#`vK!#I\~!#I\8!s+$d!#;0H!#Ie'!#:['!#;:P!#;q'fJfRfZfb!#;<<!#:R$!#;<~!#;<%Q6pQ7nQ87!s/$kQ7m!#`s~!#`s$]Q8`!%#d$!$\K$!vq$!$UY,!'Od$2!sD,fI!$-Z~!$-Z~!$-Z~!$-Z&zO!$-$Vl!$-$]2sf0!'=X&!$-$$l!$-$9!$b4-!xE$!xC-H!$-5~!$-50!{C$qQ86!s/$oQ7p!{L~!{L1!#3I-fJ!$6b~!$6b~!$6b~!$6bJ!%ru-9[!#=K-[!{%[!%ld$4{!zz?!#4A+!x7~!x7<!zz&tQ85!s/$rQ7s!#KY~!#KY8Q!#KMF!$5_+gQ!%y{$!#KEM!#Yq%7!s648hO4O4!s?6!sO4i!#YX$\!#ZU99E!#ZU-f7!s20!$56$!#n&\!#E399O6O7S9]!#Lbw!#mG$}O2S9^!$fn08m!#mPh^!#\%I!#[_\x!#L5_{Q8u!#J1^8v!sd/x!#Imw!#IaB!#IOJ!$'M&6O2S9!$'T%`!#I]%6f1O2f9O2Q96Q1WQ96!$'@%!#Hx%!sS$a!#IS%Q9af@!#Hx-!sD$bfB!se$!#Hh{!#H\A!#HP/OQ!&DS'm!#H&,O2!#\iC!#HL>1!#HL-!#\`+!#HE-!#7]$!$#M~!$#M~!$#M@!#7pG8d!#[yU7!#6U;!#7359P!#6yW!#6B[8m!#\%G!#[T59T!~e~!~e3B!#UH+i2f4__p!s|%f!x:T!~t$f9!#UU$5!#Ta&96f;!#U2$=!$78,2sf7!#U219afA!s0+C!s0&bfE!#Ia$7!#TyT!#3'm!s+$!#Ta%!s+$f!#Tg:!&Q4'!#Tg/!#3G2!#TlP!#3F-!#Th<!~q%!#DF~!#DF-wQ8!s/%uQ7v!$6]~!$6]0A!%0:'p!'Jm%B!$6]~!$6]~!$6]Y!#kI2gQ8c!$6LW!#6;O4mf7Q9E!#66~!#66&9L!#DuH!#6t9r!#FRW!$ih+o!s5$GO2S9c!$1=2!t$W!%gs$9c!#GI't!#iBcu!#F7_v!#F7_y!sd-!$3#0!#:N~!#:N3!#:4QQ9_f9!#9|$!'{5+f2f!$v}&!#Fd&Zf6O2f<!#h?26O2S9d!#FE'd!#FE06O2fB!#:D$6!$2oN!#:>s!#:2/@!$In%!#9n9!$IRF!#6h%fJp!$IM;!#F6~!#F6,!#9k%zQ83!s/$xQ7yf]!$2<~!$2<b!$c7D!$0>j8o!#xM$!$a]4!$VGR!}N@!$,SSQ!$'N1!$QB,!$Q00b!z\Y_!#AL+ffjp!$Q0~!$Q0H!zX$}Q82!s/${Q7|!#fj~!#fj/1X!%IQ%oO!%kn$!s5,p+02]!#f|~!#f|~!#f|k!%ov,!#nhK6\!#nhQS9e!to&6f!#n]$6\!#n]6S9f!%pA1!'X_%!wz~!wz=!zw%81Q3X!zw$~Q80!#l4~!#l4wU!%JI1x!#k_QQ6Yf1O2!%$C7!wr&[!|n1[!wr-!$[,~!$[,~!$[,3Q9eQ!z[+Z!u[,!ug~!ugAO4!%n]3S9gO!%nj6!#c-%g04CkS9h!%nl%[!%nlk!&%h+!%nl7!sE,!%]D+!%nl-!s6-Z!sV21!sF2!%nl6!&'6,!%Zb'!%nl-!s6$!%nlT9iQ5VO2S9j!%K2$9jQ7!+;V3Q9hQ9iQ5WO2S9k!sO&k!sO>YO2S9l!sO&l!sO>ZO2S9m!sO&m!%,\$!sO8[O2S9n!sO&nQ7_!sO;\O2S9o!sO&o!tI>]O2S9p!sO&p!sx>^O2S9q!sO&q!sO>_O2S9r!sO&r!$$w$!sO8`O2S9s!sO&s!&{P-!sO2aO2S9t!sO&t!tI>bO2S9!&SZ%9u!ul>cO2S9v!sO&v!sx>dO2S9w!sO&w!#;R$!sO8eO2S9x!sO&x!sO'!%qC8!s$,S9yeQ9yeg04E5Q9iQ4cQ7HQ6SQ1FO2S9zQ7K!s4%Q5VQ7TO4S9{Q4cQ!s@0W!s@&|!s@4Y!s@&}!s@4ZQ7[O4S9~!s@4[Q7_O4S:0!s@4\!st%:1!s@4]!sZ&2!s@4^!s@&3!s@4_Q7lO4S:4!s@4`Q3SO4S:5!s@4a!st&6!s@4b!tj&7!s@4c!sZ&8!s@4dQ6\O4S:9!s@4e!s@&:Q4@Q9zO1S:;!#3V@S:<O2S:=eQ:=Q6pQ1!#s9+Q5:Q3jf0O2S:!&T>%:>Q26!xo$:?pB112Q!sT$!sZ2!+-4$!s_%@!s_&@Q1YQ7PO1S:A!sg%B!sg%S:C!sj7k!se%D!se&D!se$RO1S:E!se%F!se'G!%iA$:HO2Q!#?{5!#^X%!#@$+!#{yV!$h9$W!$+t&:!%%ZG8F!#m2,!#@[8!uj,1_O2S:JQ!%ig%!w'$!'%P&Q:?eQ:?!$CI$QQ6pQ:CQ:H!ud^!u7I!#Gn$!wv$!u?G!u4+!xP%!u4,BeQ:B!u4/GQ3X!u4~!u40E!u4TE!u41FeQ:F!u4'!#@\&!zq2g06EiS:K!#@D%]!#@Dk!#>f+!#@D7!sE,!#@D$!sU-X!s62Z!sV21!sF2!#@D6!#@4,`p!&cW$Q!#@D-!s6$!#@DT:L!#3^$3S:!&Po%:M!{Y&!#3[8:KQ:L!#3^,3S:N!s_&N!z+&!s_@k!sZ%O!sZ&O!xR&!sZ&!#;3&S:PeQ:Peg04FD!x8&\!x8l]!x8A]!x82]!x82]!x82]!x82]!x8A]!x82_!x82_!x8XQ!#9v13jQ26!s=6!+?m%:A!sB6kQ:EO4Q!#:F'2S:QeS:RQ:QQ6pg04GS!&AP%\Q:LQ7Kg04HaS:SQ4Rg04ImQ!&t1$!+EJ-2=!%tH':TO3S:UQ5iO4S:VO4S:W!#S1%!#9c%!%rj%!'#]-:T!'8t%!#NoM!%zr-eO1O2S:X!%zr2f!%zr9g!%zr5:Y!%zr5h!%zr5:Z!%zr;h!%zr5:[!#U>~!#U>%!%jn-!#<GD!%\^150O2!&X&+!#U_N8T!u{'Pf1!sn%!%Q?9!%kK0!%wy~!%wyZ:XQ:YQ:ZQ!wwR!wz]!%j'I!wt2:T!%aT$XQ!':;/!wzFB!%aB08!{$$!x$$!}6+!x'5!s+$!%ix8!%u}~!%u}1!#9X+2PQ6^Q:LQ5XO2S:\!z4&!#3X%:\!uB,O2eg04KYS:]Q:LQ:UO2eQ4Rp-0g04LdQ:SQ4RQ:VO3g04MA!#5K,g04NK!sF-S:^O4Q!sm&^O2n010!s#$20101eQ:WeQ20O4g04S@!#6;-!#Nd$!so$O2S:_Q:VQ4@Q:_O1O3S:`O4S:aeS:bQ:ag04TOS:cp,2fxQ1ig06V5S:dQ5!$$S$RQ5i!s/-@Q4R!#92$S:eQ4cQ1BQ7IO1g04W3Q5f!#9V%!s;%!t=%fQ7LQ:<Q:!#X`$Q!#<Rd!#:t+!#<R7!sE,!#<R$!sU-X!s62Z!sV21!sF2!#<R6!#<B,!uH$aO!#<R0aO!#<RIS:gQ59!#<S$Q!+FB&2]Q1qg04X>S:hQ5m!#;7/!+Y^/!-##4:iO1S:jQ4cQ7IQ5>!#<}$!s4%7@!s/'>!sF-qO1S:k!s7-rO1S:l!s7-|O1S:m!s7-}O1S:n!s7-~O1S:o!s7'X!t5'B!s8'mQ!+\T5!s2/!uN$3!uE4!uM,pO1S:q!sv'f!t0'F!t0+g00C2S:rQ1]O1S:s!ul,E!s/'AQ5k!tZ'6!t#$2!sA%g06WXQ6\g06Xf!sH$_O1!&cA$!sH,Z4Q5k!sb+!s>&Q7?!s/'D!v-,5J!tL+5>Q5K!s40L!s40M!s40N!u+,C!s=-P!sK0Q!s40R!s40S!s40T!s40U!zS%!}L$!zQ@t!sE?!s$'S:uQ4@g04YMS:vO1Q3iQ5eO1S:wQ!#D#$!#[M'!#[<'!#[''!#Zr'!#Za'!#ZP'!#Z?'!#Z-'!#Yu'!#Yd'!#YS'!#YB'!#Y1'!#Xx'::Q!#EV2jQ7l!#F1<!sB8k!s=9q!s=9r!s=9|!s=9}!s=9~!s=840!s=85?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=%!#a+B!s$cS:xQ4cQ:SQ:UQ4@Q:S!#=i$yQ4@!#?I%:SO2O1S:z!sF'Q4cQ7H!s%'IQ1FO2S:{Q6SO2S:|Q7IO2S:}Q7KQ!s4$!s/${Q6SQ7K!sV%!#OP$O4Q3rO4Q5fO4!t&$}!tJ%~O9S;0Q6nQ4QQ7Hg04[eS;1Q4B!&k8$2S;2Q7KQ!s9,Q!sU$O4S;3O2Q1EQ;2g04]4S;4Q1iQ!#@z%SQ:eQ:fg04^;Q1o!#@C$g04_MQ1FQ:gO2Q:`O5S;5Q!&lK&8Q;3O3dQ4TQ4QQ1@Q22Q1oO1S;6O2S;7f4f!'N5&L!'O_,Wg04_mS;8!#V{%_!#V{k!#ZW+!#AO7!sE,!#AO$!sU-X!s62Z!sV21!sF2!#AO6!#[},`p!'@6$Q!#AO-!s6$!#\5T;9g04a8S;:Q;0O1S;;f0!&a]%9Q18O1S;<Q!'jI%4bBS;=f0g04cOS;>g04d]Q7Lg04ekO2S;?Q;;O2O2Q5iO3S;@!&l_'f!&=&$;A!&lk%af1O2O3S;B!#Kc$i2g1rpB112g!x0%g4S;C!#HD%^Q;9Q;0O4!'To4_!#C]%^Q1qO5S;D!,DR'0!&cd%!uV$h>S;E!uV&F!,B8$4iFS;GQ;9!se$g04jSS;H!sJ&IO3!sw$!,7Q&i2h1!'71$hO!'Vc-WQ!y}+`!y}la!y}Aa!y}2a!y}2a!y}2a!y}2a!y}Aa!y}2c!y}2c!y}ZJQ!yp,;<Q!y2+!y%+b!y%'K!#Qf,g!sU$!xw'_Q;J!xw:`!xw&_!xw&L!xw5JQ!xj%Q;GQ;J!sv&!xX3!xS%!'\6Rc!tL&b!tL&M!'\95fp+02ep+02dO3S;N!sV&!'\90;N!'\9FS;Of0!z?3b!z?lc!z?Ac!z?2c!z?2c!z?2c!z?2c!z?Ac!z?2e!z?2e!z?ZP!z?Cd!z?'Q!z?<aQ;P!z?:b!xq&a!xq&R!z?5P!z?/P!sv&!z?3!xB0c!xBld!xBAd!xB2d!xB2d!xB2d!xB2d!xBAd!xB2f!xB2f!xBZSQ;;f1!xB51|f3!&\M$!xH$e!xH'T!xH<bQ;S!xH/;M!x-+!&vL&;S!x-/S!s\&!x-1!#3?Rg!yL&f!yL&U!#3?5jp+02!ts$hO3S;V!sV&!#3?1V!#3?HWf0!yu,e!yulf!yuAf!yu2f!yu2f!yu2f!yu2f!yuAf!yu2h!yu2h!yuZXQ;;f3!yu86!yu-h!yu'Y!yu<e!w8&f!w8lg!w8Ag!w82g!w82g!w82g!w82g!w8Ag!w82i!w82i!w8ZZ!#6\9f!|6&e!|6&[!}T+4!}T'Z!}T/!#sG$!}T5!x647!x6-i!x6'\!x6<f!x6&g!x6lh!x6Ah!x62h!x62h!x62h!x62h!x6Ah!x62j!x62j!x6Z]!#6J/U!wt+5!wt']!wt/]!vy%!wt0!#6HRk!y8&j!y8&^!#6H5np+02mp+02lO3S;_!sV&!#6H1_!#6HH`f0!yc39!yc-k!yc'a!yc<i!yc&j!yclk!ycAk!yc2k!yc2k!yc2k!yc2k!ycAk!yc2m!yc2m!ycZb!~s:j!xa&i!xa&c!y}+8!y}'b!y}/!vA$i!y}3!wW-j!wW&k!wWll!wWAl!wW2l!wW2l!wW2l!wW2l!wWAl!wW2n!wW2n!wWZd!~<0^!w=+9!w='d!w=/d!vy%!w=-!~:S!#qs&!,97$S;e!~:532p+031p+030O3S;f!sV&!~:2!-OXGS;gf0!y+,l!y+&m!y+ln!y+An!y+2n!y+2n!y+2n!y+2n!y+An!y+130!y+1!s6%!y+Vh!}]:n!x+&m!x+&!sC+f<!yF&!v~%n!v~lo!v~Ao!v~2o!v~2o!v~2o!v~2o!v~Ao!v~21!v~21!v~Zj!|c/j!vp%!|c0!}E%e!v}+=Q22Q:iO1S;kp!|M+O3S;l!'i[+!s[8!wZ+o!wZk!y|-!wZ7!sE-!wZ$!sU/X!s62Z!sV21!sF2!wZ6!{J/!wZ$2!wZ22!wZZmQ:j!wZ+m!w'%4@Q:vO1O3S;n!wb1!{{,30!{{&o!{{&o!wG+>Q!wt%!s@%O!,Mw%ef0O1Q;lg04maS;pQ19!s8$19f1O1Q1!'Hd$9f2O1f1!#X5$!'a&$3M^S;qf3f2O2Q!s/$!#?~%r!t#%!%gA%;q!#ey$!s/%!'al+9f3O1!sA$!tW&S;sQ;r!sB&4O1!t$$!sB&g04n?!#6^%3f0n20!$/z&12!s-%0i2i2b!#6h$ii2j2b!'^/$j!s+$TS;tQ!uR4;spB112i!s+$j!s+$TS;uf0Q1?Q1}Q1?Q:i!-ii$;vQ;k!'qF%:iO!%in&;qQ1?Q;v!uU$!s1$kO2O3!&ng&?S;w!#CK&!su,Q2p!s2%O2dO3Q;kO3S;xQ5rQ1@Q;k!sT$!xD32!xD%3!/+/$!xA+@f0!s<,O3i2k1!$x4$kS;yf1Q;vf0O6!su51!su&0!y;&z!sx+?Q;v!s@,O3Q!'J;%!#E`&@!']1$;{Q28O3S;|!sD3:O2S;}!']1$;~!sD3?O2S<0!']-$<1!sD3BO2S<!-Oj$S<3!sD3IO2S<4Q2KO3S<5!sA0LO2S<6Q2MO3S<7O2S<8O2S<9O2S<:O2S<;O2S<<!sx3OO2S<=Q!']z63!,@9$1O3S<>!s^3WO2S<?Q!']w&!sR$!sP$@!sP3YO2S<AQ!']t&!sP,B!sP2!-14+cO!-vX%<CO2S<DQ22g06[BS<!&\D$<F!sa;3J!sa+GO2S<HQ2!$m0%!'=o$S<IO3S<J!ts3aO2S<KQ!'^Y&!ts,L!t8;8G!t8+MO2S<NQ22Q:sO1S<OO3S<P!t13]O2S<QQ!'`G6!w0/R!t?;!+ub$!t?$SO2S<T!sq&!#6s$5O!,dC'O2O1S<UO3S<V!ss82x!sn&!x3$X!v|$2jjS<Y!vI/!t]%Z!u:0dO2S<[Q22Q6FQ1~!tJ,!u4'\O2S<!u`$^O2S<_O2S<`O2S<!w#$bO2S<cO2S<!so$eO2Q6pQ;|Q<;!~Z&1|!~I%!|p$<f!s9$EQ1@f0!|{$!~7&<gp+02SQ;{f8Q21Q4QQ4RQ;=!s2$cQ;<Q<C!s/'G!s/'M!s/'S!s/'W!s/&2dQ4@Q;<O1S<h!#:/-S<i!#g_$O6!tw$~Q<:!tw3!|j$j!tw0<!tw,kp+02OQ;}f8Q2:!tw-:Q!t&1<1Q<9!t&3?O2S<l!t&0A!t&,mp+02KQ<0f8Q2?!t&-?!t&33Q<8!t&3BO2S<n!t&0H!t&,op+02GQ<2f8Q2B!t&-B!t&35Q<7!t&3IO2S<p!t&0K!t&,qp+02CQ<4f8Q2I!t&-I!t&/!sy2LO2S<r!sy0M!sy,sp+02BQ<6f8Q2L!sy-L!sy-!$w5,6pQ<>Q<e!t43OO2S<t!t40!#5o64!{W'!tN'up+02>Q<=f8Q2O!tN-O!vM3@Q<d!tD3!}=$v!tD3X!t8'!t6-wp+02:Q<?f8Q2W!t6-W!t63BQ<c!t63YO2S<x!t63Z!t66yp+026Q<Af8Q2Y!t6-Y!t63FQ<bg05UDS<zQ1@Q<D!#Fb-32!#Fbk3!#Fb@3!#Fb13!#Fb13!#Fb13!#Fb13!#Fb@3!#Fb15!#Fb15!#FbX<{g05UbS<|Q:uQ<C!vw$1Q22Q:pO1S<}f<Q<CO1S<!+7U$@Q<}O2S=0O6!#7>%<DQ<}O3S=1!x\&<}!xO2!#;z$!xH%!$1c+<!/<c%|fA!tF$f0O6S=2i2l1!$PB$l!xM$JQ<aQ!xH&H!xH&<{Q!t~&G!t~&<If<Q<GO1!ts'I!y6$<J!tb&!#<r'!/2r$=3!tq2!sC%7!zB/!sp&=3!ts+G!ts%!tk-LQ<`!{J3aO2S=4!{J3b!{J5=5p+01nQ<Kf8Q2a!{J-a!{J3PQ<_!u{'N!u{4M!u{'Of<Q<M!u{,OO2S=6O6Q<P!wb'O!tg/<O!uc+=6!u[&M!u[4RQ<^!u[3]O2S=7Q!#4U4!#?<0!#4U2=8p+022Q<Qf8Q2]!ui-]!ui3VQ<]!ui'T!ui4S!ui'Uf<Q<S!ui,U!xf%V!xf,!#@/'6!#@/1=9!u65!sP%7!sP1!y$39!y$+S!vK4ZQ<\!u,'X!u,4W!|m+g06\VS=:Q6\Q23Q!'aL&!#@X%!tm$;f<Q<W!uQ+=;!uQ$!}'&XQ=;O3!u\,!sp5!+oM$=<O2S==O1!ub2!#BH'!{Z%1S=>!u]+5rQ1FQ=<Q1!+L3$@Q22f0O1Q!sJ+@!}}-Y!|h/!~1$==g06]d!sh&!%?0U!+<{D!$cw?!$^r$r!'k2$=?O2Q4XQ8!$d;'wO3S=@O!%I@&!sq?=@Q4LQ!&y@'!+=[H!+=<$1XQ=?!wW%f!wO$A!$he$=A!%,%%!$_^-!+=?&37!%8K$iO!+=?%!xa%!z&$W!z&0!yy&[!yy32d!#7h+6!#8z-!+>l+!y/&B!y|%Cf<Q!$'H$!y|%C!y|/[Q=C!y|/!sx+6O1Q=BO2S=D!yq4!#Hg-7!|P1g06_6!ym$!}Q%2Q=D!sV0!$U8%!+GY$@!#Wj%22!$m<Z3!,VM$!$m903!,S6'!$l903=!}2%!w_+!+Gi2!sL%>!$m64!$m3:3>!sx2!+H#3[!w[0!tw,!s9,!tu%=B!tf>!sS&!td@!sg0!sC$!%@3?!}nB!|B>g06HQS=!,Df$w!+G706!#@&$Q6EQ!sG&M!}E$!}B+!|iC1!s\$6Ff0!uG$!yQ%!#]f$!|W,!y_$IO!+YY'!s+$!$hy}!s+$U!s+$VO8!}d%2d!}d/!%B'2!s$%g06_Sp!-6Y$35p+033f@O4S=FeQ=Fg06a3!#[r$!-E>%p,4LL1CQ5H!|8$!s\+4fAp!#p10fK!%Y</!'@?8kO!'@?1!$Z,$O2!&1WHlf!%+z'O!&0'Z4yQ8O!%dZ[!&0f95O6Q6WO!&A-I!'o0'4p!$pp$!+P#'!%ZwO!'S<4FQ1WQ4}f!$,o$f4Q6gO!$nq$3f2f3O2Q1^O!%cN2!%c60!$q?+1!%JJ+3!,o='!#@:,!%W5'!s5%!#9A-e!#9F$!zH%6!tO%!#=H+!#6u/6GQ5IO1O!sZ$1Lp!$&2'f0OB!#w|NfD!/ih$Q:iO2S=G!zi$!#dc%sO3g06bVS=!-;&,39p+038!u,%3S=I!sX$g06d7S=JQ5IQ=IO2!#x&D!tsPEQ!th%!,vE-!tc0:!th,O3S=K!sS%!t^&K!t^E!#{OQ38!#g7%7!t_-!#{L/;!td,O3S=L!sS&!#{L0=L!#{LG=M!$JC%!vGEG!vG&8!vG;<!tk,O3S=N!sS%!vG&N!vG?!tMGH!tM&9!#k=03Q!/pZ+=O!ta3=!tf,O3S=P!sg%!ta&PO2f3!ta9!wzS<!wz&;!wz;?p+03>!ta$O3S=Q!sS&!wz2Q!wzIRf0!vJAJ!vJ&;!vJ15!vJ/S!vJ,!t]'!v6&QO2f5!tT3!t<>K!t<&<!t<16Q1rf!-2]$S=T!w`3@!v4,O3S=U!sg%!tP&UO2f6f2!tP/!wXS@!wX&?!wX;Cp+03Bp+03AO3S=V!sS&!wX2!$GXH=Wf0!v98M!v9&>!v918Q1rf4!v9&X!v93!tc%!u;$O3S=Y!sg%!v9&YO2f8f4!t_%!t?5N!t?&?!t?19!/yr%1O2f!#7%$S=Z!xo-!ut&!t2&VO2f9f5f1O7!w=SD!w=&!/qk$S=[!w@6!to$Fp+03EO3S=\!sV&!w@2\O3S=]!wCG^f0!u|2P!u|&A!u|1;!u|&3O2f!#6\$S=_!wD3!tg%!uB$O3S=`!wX$!v8'`O2f<f8f4O7!s9'\!,9y$]S=a!#?O%QQ!s1&f!|F$E!s5'!sX&!t5%H!v$,O3S=bO2f0O3!sQ%!sZ;Jp+03I!sd$O3S=c!sZ'!u5/K!sO,O3S=d!t5$f1fAf=f9!x>UL!x>&K!vM&!$6T6!s'$Np+03MO3S=f!sV&!x>2!$6TGi2m2HLpB112mi2n2E1!s2$nf1Q4Hg06e[S=g!v=;M!u#$!tL$O3S=hO2S=ig03V5S=jQ4H!$$A$!vO3N!sa,O3S=k!v^$Q!sW%2f1O3fDf@f<O7!w_>P!u},O3S=lO2!sg&0f3!t@5Q!sY,O3S=m!tO$!sW&1f4O3fGfCf?!wsUR!ws&Q!#5J:Up+03Tp+03SO3S=n!sS&!wp2!/2XG!wj%!wd&3!v75=f!u{'Q4Nf2!u|/=l!w4$!sD,3O3fFfBf>O7Q!xM=R!vZ,O3!t'/!xC6S!sW,O3S=o!w3$!sX,1O3fIfEfA!w&UT!w&&S!w&;Wp+03V!w4$O3S=!sS'!w&2p!w&T4Q10Q11Q1!#3Y5=p!v--Q1O!$0m&!v75X!tq,O3!uF%!s^/!tc$O3O3fNfJfFO7!uz$EQ1FfG!%4u6!s//!-iL$!s$2S=qO!$+l$I!sq+Q1`f4O1Q1[f4O!$`#$g06g6S=rp,1vf4f2fO!%=P%!0>3'4!$3J$S=sfK!sx&Q!yd%!s7,!-nU$=s!#;_%J!&$m+!&CD'!/+&+!/$u&=sO5!tP$5^@S=tp+03Yf4O2g05elS=u!sz$!#r:$WO1Q2Rf2O1!xM$fKO5!#h{%!s$+!yeS!,J;%3!,J;:3]p+03\p+03[O3S=v!sS&!ye2v!,woNfIQ!w\$!#f_%q!tj$!#<-/h!#<-%Y!#<-0SQ1rfO!s:$O3!x=-Gf9O1Q1HO3S=w!xU0!s>$[f9!xU&Q!xP&9f7fT!xP39f8f7O3S=xfP!xP1!s7,!xP&x!xPQx!xP$Q!xK%^f9O2Q!xF0\!xF%!#S1$3ZfP!xF3S=y!xIU!$ym%3^!xI;bp+03ap+03`O3S=z!sS&!xI2!04:GS=!&ho%i2o4Hms!#3A$oi2p3pc!sL%p!xR2g!xR&X!xR1R!#Tb%=qO2S=|fN!x]78!x]&!xZ0!s;$[f8!xZ28f6fS!xZ1SfO!xO0!s7-T!xFN1S!xF/]f8!xF3[!xF%6!xF%YfO!}f7WQ=wQ=yQ={!|-'Q1G!0Ef$!uX3<!uX%<!uX2<f:fW!{43<f;f:O3S=}fS!{41!s7,!{4&}!{4Q}!ul/af<!ul3_!ul%:!ul%]fS!ul3!uJ0=!uJ%=!uJ2=f;fX!uJ3=f<f;O3S=~fT!uJ1!s7,!uJ&~!uJQ~!uJ/bf=!uJ3`!uJ%;!uJ%^fT!uJ1!}QS!$|y%3b!}Q;fp+03ep+03dO3S>0!sS&!}Q1>0!#6tNQ!0EL&[f?!w32@f>f[!w33@f?f>O3S>1fW!w30!s7-!w3%>1!w3P>1!w3/ef@!w33c!w3%>!w3%afW!w33!u/+Af?f\!u/3Af@f?O3S>2fX!u/1!s7,!u/&2!u/Q2!u//ffA!u/3d!u/%?!u/%bfX!u//!y:S!$vt%3f!y:;jp+03ip+03hO3S>3!sS&!y:2!,`EJ!vp&CfAf^!vp3DfCfBO3S>4f[!vp1!s7,!vp&4!vpQ4!vp/ifD!vp3g!vp%B!vp%ef[!vp1!ts/EfDfCO3S>5f\!ts1!s7,!ts&5!tsQ5!ts/jfE!ts3h!ts%C!ts%ff\!ts,!xcS!$m7%3j!xc;np+03mp+03lO3S>6!sS&!xc2!-t4K!v\&zf^!vQ01OfHfGfFO3S>7f_!v\17!v\Q7!v\/mfH!v\3k!v\%F!v\%if_!v\/!t`/IfHfGO3S>8f`!t`18!t`Q8!t`/nfI!t`3l!t`%G!t`%jf`!t`'!x<S!$g9%3!-yJ:42p+041p+040O3S>9!sS&!x<2!-Y|K!vI&{fb!v>01OfLfKfJO3S>:!vIQ:!vI-41fL!vI3o!vI%J!vI%mfc!vI,!tM/MfLfKO3S>;!tMQ;!tM/2fM!tM240!tM%K!tM%nfd!tM%!wnR4!-s2%4!-s2:46p+045p+044O3S><!sS&!wn2!-EdK!v6+OfNf!0#^+!v3I2e!v3/5fP!v333!v3%N!v3$41fg!v3'!#FWLOfQfPfOO3!t9/6fQ!t934!t9%O!t9%2fhO5!wDU!-lv%4!-lv:4:p+049p+048O3S>=!sS&!wD2!-C?K!uzLSfRfQ!uz19fT!uz37!uz%R!uz%5fk!uz%!sX':fU!sX38!sX%S!sX%6flO5!vRS!-f^%4!-f^:4>p+04!vH$<O3S>>!sS&!vR2!-A'J!uA%<fW!uA3;!uA%V!uA%9foO5Q!0n~%YfXfWf5fMO6!u9$W!#~}'f!,z~,fYO!0f':!sL,`!sL3!#FN$!0^5&!sO&!0^5>WO!0[H9XO!/{00!tt-Z!tt-Z!tt<!sL,`!sL3!tt1Z!ttEX!tt;YO3!#9xW4!#t4%4!#t4:4Cp+04Bp+04AO3S>?!sS&!y>2!-BkQ!v]$\!v]-\!v]<]!v]-]!v]?]!v]E[!v];\!%EN-!tL/^!tL-^!tL?^!tLE\!tL;]!%AlW4!#tx%4C!x%;Gp+04Fp+04EO3S>@!sS&!x%2@!x%Q!v5$`!v5-`!v5?a!v5E_!v5;`!v5%g06hUS>Afbfaf`f}fyfVf>!#aR%1[fbO!,zm$!y^$c!#u&$!u,$@g06jE!sI&O1Q1`fbO1fRO6fJfFfBfNO<!w:R1AQ=|f|!w77fefdfcO3f|g06jfS>B!w&+g00JJS>Cg06lJS>Dfeg06mjS>EQ1bfe!ti%eO1g04R`S>FQ23Q1^!s;&!$E,$O!$6E$!t1$4!wuE!uMSBQ=|f}!uM8ffefdO3f}Q!uH-Q>CQ>DffQ!u9%f!u9%fO1Q!u4/f!u43efd!u4E!{mSI!{m&H!{m;Lp+04Kp+04JO3S>G!sS&!{m2G!{mK!vrKDQ=|p+01@!tf52k!s?%!vp5h!vp&h!vp%h!vp2h!vp3gff!vp?!tyJE!ty&!$#t%=O!xp0ifhf!/NP%A!u%6i!u%&i!u%%i!u%2i!u%3hfgO4!$4Ei4M!xk&L!xk;Pp+04!s0$NO3S>H!sS&!xk2H!xkK!vgBG!vg&!#79%=S!vg0kfjf!/Pe%C!vg6k!vg&k!vg%k!vg2k!vg3jfiO4!$4vNp+01H!tp&D!tp&T!zT-l!s?%!th5l!th&l!th%l!th2l!th3kfjO4!$56a4Q!xI&P!xI;Tp+04Sp+04RO3S>I!sS&!xI2I!xIK!vN9J!vN&!-nF%=X!x@0nfmfl!x@%F!vV6n!vV&n!vV%n!vV2n!vV3mflO4!$5S=p+01K!t_&!0{i%=Z!t_0ofnfm!t_%G!t_6o!t_&o!t_%o!t_2o!t_3nfmO4!$6$Y4U!x/&!0aA$S>J!x26Xp+04Wp+04VO3S>K!sV&!x22KO3S>L!x5I!vN3M!vN&I!vN&_!vN0rfqfp!vN%J!vN6r!vN&r!vN%r!vN2r!vN3qfpO4!$6>'5r!$%<'!t%5s!t%&s!t%%s!t%2s!t%2S>MfrfqO4S>N!s|+!wWRY!wW&X!|`;\p+04[p+04Z!v2$4Xf!|KFi2q1!'';$qg05Y]S>O!tePX!te&W!te;!t`%!u8$!te%W!vn6v!vn&v!vn%v!vn2v!wq3uft!#?rDf=Q>O!u:GW!u:&V!u:&!s@%f?!$Ef,>P!uN3!uI%!uy$!uN%V!uN6u!uN&u!uN%u!uN2u!uN3tfsO4f?!uN9f9!uF$!u=<V!u=&U!u=1>Q1rf!#VH$S>Q!u=3!u8%!u|$!u=%U!u=6t!u=&t!u=%t!u=2t!u=3sfrO4f>f:!u=/f5Q6!#~d&>J!tm+=!$A+%5O2f!$MS$S>R!tt,!#3\&>Nf=f9f5O7g05Z7S>S!sn1p+01d!$#Z$!#4b'TQ>RQ;tQ!%<W01o!%1M$>UQ;6!$fD&oO!%<W0>U!%<W+6!%<W0>V!sP$@!su/!%<W%1o!%<W%6O3S>Wg03NHS>XQ1@Q>U!sY$!z94f0!z85p+01f!%Ay$!s@&!$o\';wQ;xQ!sy%;v!sy8XQ>Up!}H+S>Y!s}/g!t>%W!s|1>VQ>W!$j_%;6!s|8Y!s_%X!tw4h!%=]$!s@&!sy'p+01WQ>U!%>S,!tW2!s]&!tX'f0i2r4Hms!$d>$r!w3%Q;k!$c#'?Q;6!s3-!xo&T!s{/O!#8}%!$D=$Q>Rfkf1!,w7$5\!/|_$>KQ1OfsfrfqO3S>!}|$T!sZ%!yy'fKfJf0O<!%/,'>Lg06oKS>[!#:u-Q>ZQ!#7~$fpg0716S>\Q5I!t&%Q1!,0+qWO7S>!'Ly+>]!$a-%Pf0f2Q4TQ4UO4S>^!$a=:S>_!#3>%8^Q6Z!#@-$4}Q6gO!$rC/S>`f0!~3&fCO!-0Y&!&Ub[\!$chN6V!+9;$!$ch0Q4OQ!uO=!s+$XS>a!&UT&_Q!$au%^!%cQ$^O!&UT5S>bf!';5%!#5+$!$b{$!ul&!&Zc%O6O8O6i2s5HPOST!t8$si2t4Hms!{N%!->B%n21!%JD$1012!%JM%!sF$?!#5Q%!sL&01!sL,12Q!sL11!sLH2!sL=i2u1e!u0$ui2v2_H!sW$vi2w4Hhv!%Kk$w!se+!u#:i2x4Hnc!sT%x!t;7!sT'212qi2y3MF!sS%yi2z3SB!s3%z!t6E{3HP!sS%{!sSE|3HX!sS%|!sSE}4HRC!sT%}!sTE~3HM!sS%~!sSD303H!ue%30!v:?!sS%13Hhn!sS$1!sSE23Hm!t$%2!sSC!s+$ofJf0fFO!+u{$?!sZB!-Et$ni332r!t4%3i342!xV%34i352s!s2%5!#B5%3i361ii373w_si383w_ci393w_rn01136010131137138139!tO%!t;1:1u!sR$:010101!sI7;2w!tF%;!s+$:!sJ%!$M~7=dO2g072ZS>cQ4Hf!%U8$!$J^/!$Se$p+03J!$J^$HQ!sR%1O2fBf>f:!#IP1!sC$2O2S>d!#HgY3N!#~E%M!#G$4!$SC%!#HVF!s-$qQ!#HLP3!#Y8%3!#Y85!$Q}&!uY%5!$lwDfC!#GU>=!%_E+E!#G>+!t=-!$YN%!t=%4O2fE!t=9f?!#FD?3!/=?%3J!#FD0DQ1rf@!tC3!$X]%!tC%3O2fDf@!#EJ/;!#EJ+!t2-J!t2&!#Pe$S>!uR,C!#Ed%;O2!1XA%S>f!t?-h!s]%>dfCf?f;O7!#?n&!si,X!$F8%!#Qj%>f!#B=%!#D6>3L!%YU$K!uk1Z!#D3$!s=&!#D3M3M!#D3$!y/&S>g!sz+[!t8%L!#D0R3N!s_%M!tq1\!%Zd%M!sv0fK!#D&1!tN-!sW&!tO'!'%V%!#CwCf7O6f!'CI'!$KN3hO3g0747!s9/f2f1O4O!,,'$!#3x%pB013;!%`&$F!#3m2ig075dS>h!$_u5!z&+h!$_a3g03Nd!#3=RP!zB&O!}q6!$[W%!uZ3!0f:I!&l4%1!#8I0!uo%i3<2rc!s2$<!#6i$i3=1wn10112q01032112q13=1113=2113<13=!/8+$!wO$n!#>8$!t%-o!#9r&!#A;?p!#:@6!#@m-i3>2M!u=$3>!sRE?2R!sR%?!sR?212ui3@3HL1pB213@!z&/i3A4__rc!s@$A!t#$ri3B4Hinv!t%$B!uO+!#=L;C4Hf!#<?%C!sTED3HR!sS%D!sSEE2!sR&E!uXEF4Hsok!u?$Fi3G3Hfb!s3$Gi3H3Hv!s3%Hi3I5Hpins!s5$Ii3J4Hsc!sk$3Ji3K3Hs!v'%Ki3L3Hlt!tM$L!|;%!'Qp&ZO!/#U&!$%%$!-L;+!-uY%Q5hQ4SQ5jQ!-uB&>iQ!-ED+>jQ!-M`-!sB,!#H^$6bQ6a!-GS4>iO4eQ!-GF$Q!-G?9>jO3O4S>keQ>kQ!-G:$!-G&'>iQ6mO3S>l!-Fd5>lO4S>meQ>mQ!-3o'7VQ8?Q!,nE-!,bL-!,Yl-!,O9-!,2T-!+sR-!+e2~!+e2m!'hH,!+q`f!+a7,!+n@~!+n@DQ!,:/1!+X1:2Rp!+&9W3p!'gk'!+W}?!'gk~!'gk0!'X+5!'MB%Q!'H3%!'51$:bQ:aQ!&}5+Q:dQ40Q!&}#$4SQ!&}#'S>nQ!&|Y3!&yW;Q!&yR$=qO1S>!&wb'!&y#A!&xw'!&xo'!&xg'!&x_'!&xW=!&wh>>Q5C!tH,E!s=-E!s=+5>Q5F!s4,kQ!&tZI>p!%{w&Q:wQ:xQ:yQ!&h},:~O9S>qQ>lQ4QQ!&gb3!s@$O4S>r!#bb$;2Q!&g]'40Q4SQ!w?%!&g=/>r!&g=%!&g&<Q;8Q;9Q;:Q>!wK$s!&UP,1E!%W9$f0Q;>Q;?Q>sO2!&c:&>tQ!&br&pB!&=H3^Q;9Q>q!&5R+!&bN6Q;E!tD&uO!&#A&!&bD$Q;H!s@&vO!&\e6O2!u:4JQ!u20>tQ!&^^B!tm/!&^D7!te-!&^D%!t]:Q!&\U0;P!tZ5!&XyA!tZ/!&X_7!tZ-!&X_%!tZ4!tL'SQ>s!&UB,>tQ!&T}B!tL/!&T}7!tL-!&T}%!tL2Q!&S6&;XQ>s!&Oq,>tQ!&OT?;Z!tL0!&Ku7!tL-Z!s\%!tL3!t:,!&KX>;]!t:0!&H;7!t:-!&H;%!t:0Q!&FL&>tQ!&F/?;b!t:0!&BP7!t:-!&BP%!t:1!sx/jQ;d!sx0!&?37!sx-!&?3%!sx-Q!&=D2;h!sx0!#K?'!&9e';j!sx/!&6H%!sx/!s`&!&5k1!#7u$wp!&6H->x!&6HD;mQ>o!t=%!&2n1!&2T/!t$%!&2T6>x!#r#4=q!#r#%yQ>w!#r#%=q!#r#2y!#r#'>w!#r#1z!#r#/!su$!#r#%=q!#r#$>wO3S>{!#Rw%>wQ;yf1Q>y!#R9,!&-P/>yp!&-P1!&+9$!&'_$!&';$!&&o$!&&:$!&%-$<R!tW&!%^$$!%~++1O3S>|O2S>}O2S>~O2S?0O2S?1O2S?2!%}n4<fQ!%}KP!%|w$S?!$LU&!%|o3<jQ!%|L>!s_1!%|L-<lQ!%|%>!s_2!%|%,<nQ!%{^>!s_2!%{^,<pQ!%{;>!s_-!sV&rQ!%zp>!sV,!#Ay,!%zp$?2!si'tQ!%z3>!tz2@Q?!%sE'vQ!%y\>!s_2BQ?0!s_'xQ!%y,>!s_2FQ>~Q!%y$1!%dt$>p!%u^+<}Q<~Q=0O6Q=1Q=!#U>$!%rZ&>}!tH&=4Q!%r'>!tH2RQ>|!s_'7Q!%oy>!w^4!%q6'dO2Q!%eL0!%Tw+1!#y`-mQ<[f8Q2d!t#-d!x/8!x3$!$o3$p!%]#0?4eQ?4Q>Ap!%\fD!%V73!$JiOf!$DK%!%V+-!#[A'!%Uk$!$&b4p+039!$&e$!s1$!#T4&!s0$!$&k,!s9&!$&n/p!%Vu+!$J]qf!$Dk%3!$`+5!%VI&!uA8:!uA,:!uA+:!uA5:!uA6!%WS%!$JjD!%UTP!u>$8!u>6!%U@%!u>8<!u>,<!u>+<!u>5<!u>6!%VJ%!$I8`f!$CZ%!%V7&!$I5-!%Ug&!u08=!u0,=!u0+=!u05=!u06!%Vq%!$I?<!%TrG!u,$!%Tr%!$GS-!%T^&!u,8?!u,,?!u,+?!u,5?!u,6!%WG%4!%UUR!tw$!%UU%!$GZ-!%U,&!tw8@!tw,@!tw+@!tw5@!tw6!%V7%!$Gl4!%T8>!tt$!%T8%!$F$-!%Sh&!tt8B!tt,B!tt+B!tt5B!tt6!%Tr%4!%T_A!tf$!$b@%!$F/-!%TD&!tf8C!tf,C!tf+C!tf5C!tf6!%XD%!$F9+!%SI8!tf$!$RS&!$DG,!%Rr&!tf8F!tf,F!tf+F!tf5F!tf6!%S|%!$DQHp+03G!t;,G!t;+G!t;5G!$D]2?5p!%W&+4S?6!#zzZH!#nc%!2Gy5!%T&&!#zz{!0=[%3!0=[5=c!s?%!vT8J!vT,J!vT+J!vT5J!wi6!%V|%!$DIk3F!u;&E!u;%!$D53!t@&!uf$!$$@$E!uL9I!uL,I!uL+I!uL5I!uL6!t,&!$DGZ3E!u;&!$V5%!$D3-=!t`$D!u&9H!u&,H!u&+H!u&5H!u&6!%\&%!$D4?=[Q!$Cq-!%_Q&?6!$Cq&!#}3%=!#Vz+R!~V&!$ZB%>R!#}3FF!#{@$!x2&!sq'T!#Qe$!s=&!#|8+zQ>{!sv'y!sv8G!#}3%!{@%S?7!sz+U!t8%F!sy2!#}3DH!s_%G!tq1V!#QG%G!sv0fE!#}30!tN/!sW&!tO'!#}31>w!#}3:1!#}3/=]Q!$@z-=\Q=\Q!#4C-g077AQ5Ip!%d^0f\O5Q>\!s?5Q>_Q!$??%!ud$!%'X$6O!$?E%Q>aQ!$=#+!sH&!$=&&!sW0!$=0/!v,$!/C<$!#zbH!$<w~!$<w,!tr$upB2!/]s&!wF&p!#zG,p!#z?Gp!#z7Gp!#z0Gp!#z&G!tr$F!s+$G!s+$H!s+$I!s+$Jp!#yT%M3Hge!sw$Mf0O1i3N1si3O1ln200113N01021113O!s'$i3P2s!#zF$Pi3Q4C128!s4$Q!#:oQ2!$TY%2V!#9K41Op+0!#rh$Yp+02XO3S?8!sS&!$&h0?!0rtGei3R7Rhold64!t|$Ri3S5!s7$!uq$Si3T5Rbit!zA$3T!vy+!$>|;U5Routp!sU$U!sUEV4!sU$B013V!w~7!sT1W3Ri!$+T$W!sSEX3Rpl!sS$X!sSEY4R!&p|%3Y!sTEZ4Rpt!sT%Z!sTE[3Rnh!sS$[!sSE\4Rhv!t%%\!sTE]4Rnx!sT%]!sT?!$+z$^3RI!za%^i3_6Mmap_W!s6$_i3`!s6%P!s6$`i3a!s6%S!s6$ai3b!s6%Z!s6$bi3c!s6%f!s6$ci3d6Mleft!$&|$di3e5Mou!s5&ei3f3Mfr!s3$fi3g3Mz!$'h$gi3h4M!xq$213hi3i4Minp!s4$ii3j4Mwin!s4$ji3k6Mcode!s`%ki3l5Mwor!$,&$li3m5Mle!$+h%mi3n3M!$+Z%ni3o4Mrod!s4$oi3p3HM!v#%pi3q3CS!$,T$qi3r5Csp47!s5$ri3s3CP!v@%si3t3CI!s3%ti3u3CI!vJ%ui3v3CS!s@%vi3w3CS!s@%wi3x3CS!#3_$xi3y3CZ!sM%yi3z3CZO!s3$zi3{3CZ!sM%{i3|3CZ!w=%|i3}3Cf!sZ%}i3~3Cf!t%%~i403Cf!sZ$40i413Cf!sZ$41i423Cf!wn$42i433Co!sg$43i443Co!sg$44i453Co!sg%5i463Co!sg%6i473Co!sg%7i487Cnofas!wi$48i496Chook!w/$49i4:5CTOT!vn$4:i4;6Cflush!s6$;i4<3CWB!s3$<i4=3CP!sP%=i4>3C!zN%4>i4?2C!tN%?i4@3CZ!tu%@i4A3Cs!y#$4Ai4B4Cre!tX%Bi4C3G17pB014Ci4D3G12!s3$D!#3~C4E3G14!sS$E!|tD4F3G18!sS$F!sSEG3G2!tU%G!sSEH2G9!sR$H!sREI2G!u$%Ii4J2G3!s2$J!uaEK2G1!sR$K!sR'!$77;4L2G!u_%L!t^EM3G2!wC%M!sSEN2G!v3%N!sRC!ts=i4O1X!xi$Oi4P2CI!sw$Pi4Q2R!s2%Q!v+ER5Halen!sU$R!sUES3Hhv!sS$S!sSET3Hnc!sS$T!#73Aqi4U2HR!sR$Ui4V2HX!s2$Vi4W3HRC!s3$Wi4X2HM!s2$Xi4Y2HP!s2$Yi4Z5Hmode!s5$Zi4[1!sL%!$3L$h!s+$gi4\1!t\%\pB013No").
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

