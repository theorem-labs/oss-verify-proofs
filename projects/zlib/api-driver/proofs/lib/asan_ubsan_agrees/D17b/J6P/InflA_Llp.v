(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_Ll carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflA_Cl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflA_ClSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCov.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvTbl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Match2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflDec6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Dist3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflMem2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflA_Cl2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflA_Cl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p InflA_LenFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Llp () := KReplay.lz_vm "#&EXI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t4y5icall!t+}regs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C!wZx7is_mode!t+zLENLENS!t+l:!t+&Inv4RINV!t#\4D17b3J6P9InflCtx6p5cv_NI!sxtO!vyy6ir_ret!|->Z01!yd9or00!s^@2!sD@3!uGl;!x<,C5pinvc!wDsWN!sxo7cv_TOT0K!x@x2iw01!yCy9iset!~F~!t-%hav!t-z8CODE!#3Oo!u52rset_retI!yDn4LMEM!#7^]!sy7RETC!swo2LXC;!suc:InflA_Cl2p?!s1&odelens64BREG!#4473and00C8!x>[PropExec4getrK!#=/C!#>D,!tS-4True01C9!tTZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!#53rsp!sxo9INF_FRAME!zppcv_S!v4=add!t<jRod6p8A6P_JTAB!w1sR!}}kMem2p5LVARK!#Cq9x00I!{|[6CatSim6msteps!#4&b2DP5DPImg5psegs!}bfmkstC!}b@7Z_to_bv!w5bD6P6Segs6p7s6p_rom!y$o8arm_post!#6:d!s{$A_Llp>!s0&enlens37llB_res!u-pcv_flush!#<5x7ir!#>B`!}3:P!#Ljy6ir_put!v'}lef!t+~hold!t+}bits!x7sI!#Q{{r_next!t~o6ic_ret!#5K[5Hoare6ret_ok!#5J@4BvWf!w2pic_sp!#<d;2l!}Yp9IMG6P_TOP!s|o;INF_SCRATCH!u@>t!#?B<po!#Bm<6modulo!w;sZP!|As!sxq4ic_S!uksI0!sxsP!sxtW!#D@s!sxq8ic!#=0a!s{67ic_TOT0!twshook!#8jsfa!sxt!#6Ro6cv_opq!#67oic_nofastI!#QS<!x+p6ic_o_Z!sypoffimg!ttuS!syuI!syuP!syuW!~bsd_fZ!#X1^6SymAux3sep!tivS!szvI!szvP!szv!xYvZ!vnvZ!vnvZO!szv!vnvS!urvS!ybvS!urvI!tvvI!tvvP!sztsp47!szo9ic_Sbelow!s|o6lm_ro!#dpo;rod6p_clear!tyo5lm_sc!#^n`2DP2Zi4IS6P;is6_scalarsK!#:yZ3J6S8ISLayout7is_ptrs!#w%~t_hea!#ZRy3w_!#Hbshd!|fplm_lens!#?q_MemRel5cellsK!$0::3nat!$$S-!sE7!xUm6ZIface7arr_ge!#a#{s!v[%!wWrwork!u$}!t+`!u$68lm_cod!#j4]!$#M@is!t,b!#7K9winC!#{K7not!#3u{_wind!#9gp5lm_in!wC{c_in!#kV{3w_c!xEso!t{~r!y-{c_outbuf!y-sz!#9upizs6p!trsf!#@bo8iframe!tuq7!yn%c!#;le4cell!y]y6ir!{d`!#8&9map_f!upf6mapped!tmwZ!s{wS!s{wP!s{wW!yfy7is_wrap!t+y8is_w!#zo_!t,@4HEAD!#8WyB!t$^!x569live!$CO}8is_flags!#w=<op!xTz5ir!#@'{6ic_msg!t'y;is_havedic!#6Po5bk_o!#IT}bac!t+z5FLAGS!#GY78eq_ind_r!#OE;4list01I4!z@&9micromega:ZM!s1';!zU%!u$$!$Yl=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!$Ij72eq!$Xg3!t\-bool!$Xm-!sF81!tZA=!tZ0C!yu<4fi!ts4!zz32K!{nM2!wRD5Psatz06!sOK4!xo>3Pol!xmF!sp&!u>O1!}f@2!{JF8!zwE2!zwI1!wf<!$fP&2!#;r;=pow_lt_mono_r!t>I5!st<>pow_pos_nonneg!sN<:pow!sJ&!vf@3!vBE7!zz+5Lists4List2In!|M=prod!|M?!sF$1!#;ln;saved_slots!$<V@;bv_unsigned!#::76!#::$!vx<7add_0_r!$'u75False!$lN>!$m`+0!tM89!sh$_!~r$!w`C3!z3=mod!y=$bound!$X%i6zw_mo!v8=6eq_dec!v726Specif7sum!#6U$!$s^x4ares!vr4!z3-negb!#FO<eqbK!tf~!#nN{cset!#FSo!#j#%LMSG_invalid_code_lengths_s!#j<m!$lj&Arms<arm_!$fa~te7ivar_16!#4H+!#5$$7ListDef6Forall02I!$07aEx28sidecond00C!stgc_denot!sr_9!sr%Tac3mkE!|8<3app!t5i6NoVals!ssi2F0!usjF0'K!xOo1K!%$Z?5Instr;branch_!sX&!#78h4e!#@S$!sto1!v:p3!stf6region!thr5!$l_jed!#IS59SatDivModCZ_mod!#Bj%!#Bq<!#=q14!#F^E6!sJF3!#e_e<cell_read_a!$Sq=mul!#>Y<of_n!sc>9mod_small!vj6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Wu8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Hs;3nat!$vyf3rdn!#M4C1!%7T:?!s<26BvBase=bytes_le_to_Z!#=EB1!#<Oe9scs!#<Pn=!tj%_o!zh$!#W&73a!#8Xs3!u3i7pins_okI!tjo!#Hi,7!za&?Relation!~;,flexivity!sTEBPreOrder_R!s]&e!#3f;;le_preorder!{y<:comparison!#Qt=!sL/2!#9:jvv!x$i8vb_go!#BRk8f!sup7rg!su$I!#>Rl!#`3B2!~zf7fla!$l/$!#6J:s!#Sj`!uJ'sok!t5@fst!#6GJ>Riscv!sE+8store_ok!x7i>symex_!s{'!#XY2Peano2le00!}G34Znat5Nat2Z6inj_le!#:dA7!#>-%!#?@<to_na!#7\i8!z_&!{Vj;!vE&oun!$$Ue<InflArmLib6p3ilS!tsi4RVal!#H$e9sym!%Pg%1!~?gsentry00K!srm!tfg!u]-!#U/f3run!z'j!uZ$!ti%!#3I;6!#Zd$!#5kfregs!#3Wa!we+_reg!}&j6reg_i!vrj7changed!stjsr_pi!$Lja!st%5sr_i!#9jginv!x4i4s_pc!snf9mem!#HXd!vF+_log!#LT[7CatExec6wbytes!#L4RZ_to_le_!sc$!%ZQ=N00!#ns@5bv_eq!#99qCLMEM!#=Z%fscratch!t1r9!t1$!~;$!#hnq3ar!$GCy:ic_next!$3M{;ic_avail!t0~!u9&!$Kb{<!u:+!t1|;ic_tota!vE}<!t0+!u;|8ic_adler!u8}data_type!$-g8or!#|Xf!~40A!#3?,!$eU$!t/e5IS6hp?is6p_upd_mode_h!$gQk8is6_SIZ!#o\<2i!$ejl4Prog3blk!#{1x7codeptr0!%azy!%s,11!xLuhave_!#9cr:RETC_other!t$x!{W$!t$r8LX_step!$>_F7!#3Jx4SYN!%aEo8fl_guar!$-?E6!uIy6LENEXT!vNzDIST!$El;tra!#IWg6s!$m^$!spbAux:zw_neg_mo!$XYo4LFIX!swo5LVAR!$+#{!$Ms$!%Ya}5HREGc!$D[9x01C!%_ua<!%_u$!yw&!#44p?!%\y&_rebas!#5;e=!t,-bp>!t-+cha!#CT]!yL6;same_block!$Zwy;is_self_bl!$RGy=!$q]'!t2`!xJ9<MFRAME!#:\w;!t&&refl!#ET;2!x]o6!t@%!$BW;sym!$vb8iff!#sX49Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subr!#t[&!#;K&4Bool!s'$=negb_true!#iP?7eqb_neq!%vZ~64ilCB!y,r9le8_mod64!t#r>!#K?,!$@B^!#5\9!$AC'_fac!%c?f!#Fu$;is6p!#L?%!$88S6!u[r=jt6p!$1B$li!$bGj!%v5$!t$$o!%S7f!u$02JT!#3Hn9pc6p_di!%{>k!us%arm6p_p!&3BpENTRY!sxo8LREG_ar!%twe!#=x0@!#<u,!{Q$".

Module InflA_Lenlens1.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Callee6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflA_Match2p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflDec6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflA_Dist3p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.Callee6ip.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflMem2p.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
    ltac2:(KReplay.run1z (kr_t_InflA_Llp ()) [] "#Fzqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp'2p'3p'4p'5p'6g0000S10g001VS11g0034S12g004Rg005>S13g005\S14g006AS15g006fS16O1O1S17O1S18g007KS19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g007nS1BQ!sv&;!sd%CO1pB1!u#$Dg008PS1Eg008nS1FQ!s1$9HS1Gf5O1g00:fS1HO3g00<DS1Ig00=]S1Jp,1v!sF$>oS1K!s4%f4O3Q!sj'@AS1L!sj&A^S1M!sj$B<S1N!sJ%f3Q1MO3S1OQ!s9,g00BVS1P!ua%3!s=-C4S1Q!s=&O2O2!sA&4Q!t$&CRS1RQ!tg'Q!tb'g00DmS1S!s4+F?S1T!s4+GSS1Ug00HnS1Vg00JNS1Wf:Q1MO2g00KnS1XO2f9g00MMS1Yf8!sA$O3O5!vb%g00NmS1Zp,1vQ1Uf:f9f8O3f6!tc$P@S1[!sA';f:f9O3f7!sA$QQS1\!sA'<f;f:O3!tB$R`p,1vf=!s;$8f:O6g00TBS1]!ui$@g00T]S1^f;g00UdS1_Q18Q1P!y7/`g00VGS1aO3S1b!s}$VcS1cg00WmS1dg00XJS1e!u~+Y\S1fO2S1gO1S1hO3Q!t='Q1^f;Q!t3,!z5$iQ!t%%jO2Q!s|$[2S1k!st%O1S1l!sg>!{0%!{U$mO1S1nO1S1o!sw&p!sw$!sN$4!{^-4!s+1!s%/!uh&qO1S1rO1S1sO1S1tO1S1u!sA%!tb$O1S1w!s/'xO1S1y!trA4!tr&zO1S1{O1S1|!tr&}!uk'\CS1~Q!un'!uS-!se%mO1S20!tB%O1S21O2S22O1S23!tI>4!sh-!uR%24O1S25O1S26O1S27!tV%28!tV+`S29!|=%!s{=!sr&:!sc&;O2Q1^g00^5S2<!u8&2;O2S2=!so>:O1S2>!sj&?!sj$Q!se,?O2S2@!se$g00_GS2A!{H'>f=f<O3f;!~3&!t$4!vL$B!t$&C!uQ$f9!~K'!s$,g00`YS2DQ1AQ1AQ2DQ1!s%$2DQ1E!s%$]g00a3S2Eg00b<S2Fg00cIS2Gp,2fxf?g00dPS2HQ1?!wy-4!yu15!s57;O1S2IO1S2J!xD,K!s1'!s$,S2LO2S2Mf>g00e6S2NO5Q!tN'2Q!tI$f0O2S2Of1Q2NO5S2P!~s$fGS2Q!vQ'BfAf@O3S2R!so$g\S2Sg00i?S2!#4o%!sI%f=O5f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f0!wQ,=Q1bO2Q!~Y4>Q!~C%l!s>5!}b$y!s>5}O2Q!{I4>Q!zn&Q!zi6>!z8$Q!z84>!yi$Q!yi&Q!yd,Af@f?O3f>!yd/>Q!yN'<!yN5!s~0?!uK:?!uK:?!uK:?!uK??!uK:?!uK82Rf?!uC/?!uC+=!uC3Q!{d@Q2EQ2F!z,+CQ2MfB!y{$Q2PO3Q!yv,FfEfDO3S2UfBQ2SQ!yl+!s?$fA!yl/!ye'!y_'!yY7A!vt$S2V!vw$S2W!um0B!vz:B!vz:B!vz?B!vz:B!yG;EfDfCO3fB!w&/B!w&+@!w&4!s|/C!u1:C!u1:C!u1?C!u1:C!y,9UfC!u%/C!u%+A!u%1!y'PGQ2MfF!y'8JfIfHO3S2XfF!y'0!s?$fE!y'SE!vZ:F!vZ:F!vZ?F!vZ:F!xe;IfHfGO3fF!vb/F!vb+D!vb2!sz/G!to:G!to?G!to:G!xK9XfG!tg/G!tg+E!tg/!xIPKQ2MfJ!xI8NfMfLO3S2YfJ!xI0!s?$fI!xISI!v@:J!v@?J!v@:J!x1;MfLfKO3fJ!vH/J!vH+H!vH0!sx/K!tU?K!tU:K!wo9YfK!tM/K!tM+I!tM,!wmPOQ2MfN!wm8RfQfPO3S2ZfN!wm0!s?$fM!wmSM!u~?N!u~:N!wU;QfPfOO3fN!v-/N!v-+L!v--!sv/O!t6:O!w69ZfO!t-/O!t-+M!t-'!w4PSQ2MfR!w48VfUfTO3S2[fR!w40!s?$fQ!w4SQ!u_:R!vo;UfTfSO3fR!ug/R!ug+P!ug+!st/S!#H:%\!sw$S2]!v[/[fS!sr/S!sr$S2^Q1cfQ!su%!v\PWQ2MfV!v\8ZfYfXO3S2_fV!v\0!s?$fU!v\SU!vD;YfXfWO3fV!uP/V!vD+T!uM&!u|-_fW!sR/W!sR+U!{k$!uwO[Q2MfZ!uw8^f]f\O3S2`fZ!uw0!s?$fY!uwJ!u_,\f[fZO3fY!u3/Z!u3+XO1O3f1!u\+`f[!z#2\!#Q}3:O1S2aO1S2bO1S2c!#Mz%d!sx$g00jTS2ef]O1!~|4!sr/4Q!sj%fO1S2g!sj&h!#3_$1~g00l2S2ip!#VO&mDS2j!s{$2!s}?!sz%k!su&l!ta'naS2m!taF1zO1S2nO1S2!#V@%2!#V@$g010?S2q!sjD5Q!#S`$rO1S2s!sj&t!sj'1]S2u!sj,!tS:4Q!#TQ$vO1S2wO1S2x!so&y!v>,13;S2z!v>'14MS2{!v>,!#>&W`Q2Mf_!zV8cfbfaO3f_!zS0!s<$f^!}LS^Q!yC&Q2ef_!vo6_Q!xx,Q!xs'Q2jf`!xn8_Q!xX&Q2m!sI$!sG6!#[O%2q!sG;!wj%Q2u!sG,!sD-!w?+Q!w:'Q2{!t],!#>o7`!u<;a!u<8`!u</a!ts6`!u</!sG:!u<,a!u<3`!u<;a!u<1!yIPdQ2Mfc!yI8gfffeO3fc!yI0!s<$fb!yISb!vj;c!vj8c!vj/d!vI6c!vj/!sG:!vj,d!vj3c!vj;d!vj2!sy/d!tc/e!tB6d!tc/!sG:!tc,e!tc3d!tc;e!tc/!xMPhQ2Mfg!xM8kfjfiO3fg!xM0!s<$ff!xMSf!v9/g!up6g!v9/h!sG9!v9,h!v93g!v9;h!v90!sw/h!t@/i!t@6h!t@/i!t@3h!t@;i!t@,!wQPlQ2Mfk!wQ8ofnfmO3fk!wQ0!s<$fj!wQSj!un/k!un6k!un/l!un3k!un;l!un-!su/l!su/m!su3l!su;m!~V+!vcOpQ2Mfo!vc8sfrfqO3fo!vc0!s<$fn!vcSn!uK/o!uK3o!uK;p!uK'g015kp,1vp,1CO2g017>!#j9/!#>n+6O1Q1ag018DS2|!s<-O2dO3S2}O2O1g018g!sv,Q1]g01:9S2~Q1~!#?5$:UQ1f!t9$;kS30O2Q!#r,&!sV'=CS31!s<+g01=_S32Q1`!t@$tO1S33O2S34O!#vK%g01><S35!sZ+!sO$<O1S36O2S37!#wW$38O2S39!tJ$>\!tt0Q31Q1Mg01?nS3:!t]'S3;!sB'~Q!s='!#p=05Q1qO1S3!t;$=O1S3>O1S3?O1S3@O2S3AQ!tv,Q35!sm-iO2S3B!ti&CO2S3DO2S3Eg01A@!tl6!#qg'O2S3F!tg,!#q~;!s/$!tY%G!y1$!s$&S3HO2S3I!th2!sn+!vS%J!th&KO2S3LO2S3Mg01BQ!th7!yr'O2S3N!th,!z1+!#z|&O2!tB$S3O!|A$~Q2>!sB-S3P!s_$!#{Q&!xb,sO1S3QO2S3RO2S3SO2O2S3TO2S3Ug01Cc!tc8i!t#,V!tc-!#=k&!#|X&!tc+W!tc&1M!sB-S3X!s_$!s7&Q!tP%YO2S3ZO2S3[O2S3\g01E5!tS1!so$g01FGS3]!st,^!yh-!s=&Q!#}|&!tX&Q1N!#4h&E!sB+!wT&_!wv']!s=-!t?%!y>,!su,2~!sg,!vm%2oO2S3`!#9}&!sX%!to,!zg-!t0'!x}%a!t8&!s$%S3bO2S3cg01GY!un6!#5/'O2S3d!xX$!s7&Q1P!#K<$3eO2S3fO2S3gg01Hn!sm7!$%$&O2!tx$T!uA01PQ1!||$hO2S3i!tf%jg01JB!sr1!wT-KWS3k!sz/!s4'Q!sg%!sU2LiS3l!sU0l!sU4!sR'N;S3m!sR0m!sR0O2O2g01ONp!#6n-PdS3ng01Q@!s=0RSS3o!#33+3@!s<$Sf!uO-3o!}i-H!sF$U9!sF/!x{%!|m-pQ3o!}K7!$+@&1VL!sf5!{p-q!sf$!|N5!sf+W_!tn1!{H6g01Y2!ua0ZFS3rQ1dQ1gQ30O2S3sQ1~Q1f!s4&t!u}04g01[M!t5/rQ3sQ3t!v'04g01\a!sL/p!sO,!ux54!u8+^!}|/3q!s[-!um4!s[,_I!t^7!us54g01`]!sR2!uR,!u84b1!sR=!u;6g01cE!sX>!u85g01dY!sX=!u89emp!vv3!u/-!v|@gAp!v|3!sa0!w&>hU!tv1!s^/!tv9ii!sX1!tg4!v0:k=p!uV3!sa5!tA6!ty+l!#;j-!u\%!t84!sg@me!sg-2~!#@e+!#5N+4Q2n!#=b$uO2S3v!|X$o9!s^13IQ3sO2g020OS3wp!#EX$p+0!s'%Tp+01SO3p+01Qp+01JO4g021bS3x!s:$O1g023:S3y!sa-V!sf,O3S3zp+01Rp+01K!sd$4LS3{!s:$!wi+g025a!yo-!#;T,|g0271S3}g028QS3~Q3z!sW$9kS40!sN'!t#$;=!tS-W!tX,O3S41!u@$p+01L!sR$<QS42Q2F!s=$Q22Q1`g02=ZS43Q43g02>9S44!v^$45!#CW3nO1S46O1S47O1S48!sN%9g02>XS4:Q1Eg02@0S4;Q3~Q4!#B4$2O7g02AN!ts-X!tx,O3S4<p!w:'MO4Q!tn+T!#CJA26!#CB-O2S4=Q1`Q!u-52bO1S4>O1S4?!u%%@O1S4AQ!u%'BbS4B!u%$<!u%-D@!u%-Y!u-,O3S4Cp!xZ'N!u%/U!#EMB4Q!$8N+!u-,DQ2>Q!wH$Q45O1S4EO1S4F!sg-!$8R-{!sg1S4G!u?+EUS4H!u?$C!u?-G4!u?-Z!uD,!{G%!yC$O!y4$HGS4IQ3_O1S4J!uL,W!}J-!#L^%43Q44!}Z-!tP+H`S4KQ3~!t<&[!tA,O3S4L!td'!~0'2J!w'%4Lp!y%'P!vo/W!#3h,!tI3J!tI2KRS4Mg02M1S4NQ!t:,g02NK!ux-\!tg,O3S4Op!xH'Q!tH/X!#4I,!tH22jg02O^S4PQ4OO1!tQ-Q8S4QQ4N!s>&!tL&RX!tL-]!tQ,O3S4Rp!wU'R!wI$Sjp,1v!s;$!sn$R!#QC$2U<!sj-^!so,!x2%!w$$S!sg$VNS4S!sj'ZO2g02Wc!sb-_!sg,O3S4!},$!v'$T!se$Y7S4U!uy&[!{4$gQ1PQ47O1O2!zb'!s%%FO1S4VO1S4WO1S4XO1S4Yg02Z?S4ZQ4PQ4T!u{$5g02[\!tQ-`!tV,!u5%!v,$U!tN$]1S4!t]$\!#>k$!us$^;!sd-a!si,!sd%!v#$VO4Q!s_%]!#AL/3g02_P!se-b!sj,!se%!v&$W!se+^!#?S/3g02`e!se-c!sj,!se%!u>$X!se+_!#<&53g02b:!sk-d!sp,!sk%!uE$YO4Q4J!sn&a!#;N53!|D%!sR$Q!$Jd'p+01e!s|,!sw%!tk&YQ1!w?/f!sR,!#M2'N!s%'!#V-$2cOS4!wV$g!{`&7O1S4]!#Y4%EQ!sC16!#\>0!sE0MO3S4^Q2~Q1ig02dmS4_!sC&O2S4!#N$%N!s_5`O3!s>72:!s>93e!tk:qO1S4a!#NZ&S4b!#L4'!#PV-!tc+!u$$!t/,1G!s>&g02fLS4c!t4+!s@/ggS4!vk$S4e!t,%4`Q2~!s|-2o!tN%Q1NQ3_!#M-&!#3Y&!v0,!#R52!#@a$!sG-!#iI,g02iAS4f!tY,O1!uN'!x6&jWS4g!uP4!uk+!sA,!$SI&S4h!u5$e!sI'Zp+01eO1Q2m!s0&!#e{&!so$4hQ4^!ui&b!uM%g02l6Q3RO1S4i!t2,!#MI$!tA,3R!#O\&O!#fr,Eg02lSS4j!tE'!#GM'!#d+$!vV$4iQ1L!t\'!#NH$!s5'!s}&!sR,!uP&g02moS4kp+01fO!#UR%!s5+Q2x!s\+!v[,oLS4l!v[1!v2%!s;,!{c0g030nS4m!y1/32@S4np!xM3!sG-3^S4o!{:5h!{j:h!{j:h!{j7hO1Q!{b,!#3?$!w</O!#nGQ!sz$Q2M!u4$!#f=6p+01!vs$!x-$i!#4-$!#nY/!sH2p!wG$!#fUI!#4T/!uY&iO1Q!#4G3i!#4G@i!x>'2~Q1i!|l&!#m#$!#4<5i!wP:i!wP:i!wP7i!wP0!#41=j!#419jO1Q!#4+3!s;$!#4#%pO!#Ye'i!sr,!{O&!t%+!#46Ej!#46Bj!#461Q!#41'j!#412!~N&j!#4+<j!#4+0q!sv$p!sI'Zp!{Y'm!s0&!#4+0q!w'0!t5'!~$1!sC/!x56j!x5:j!x57j!x50Q!#4='!uB+!#5<-j!#5<<Q!#57$h!#57Bh!#570h!#57<!#4{%i!#520i!#527!#4p%j!#5,6j!|I5!#5$'!ut$np!y:3!sB,!#4v5k!w=:k!w=:k!w=7k!w=0S4r!#4y9!|c;k!|c:k!|c7k!|c-s!|c5k!|c1k!|cIk!|cCk!|c<k!|c:k!|c=k!|c1t!sv$s!sI'!|c$i!|c+i!|c3t!x/5!|c+4rQ!{[2k!{[1k!{[Di!{[Ci!{[1i!{[Dj!{[1j!{[?k!{[7k!{[>k!{[+k!{[4k!{[:l!{[:l!{[:l!{[7lO!#=SB!#=QRl!#=Q%k!#=Q:op+01!ub$m!#=Q$k!#=Q2!sH-p!w1$!#=QI!}L7m!}L:m!}L7m!}L+!}I5m!}I1m!}IIm!}ICm!}I<n!}I:n!}I=n!}I1u!sd0!s|+!un5n!un+!su'!}u$l!}u+l!}u3u!y\0nO!#;Z=n!zf:n!zf:n!zf7nO!#;Z>n!~}1n!~}Dl!~}Cl!~}1l!~}Dm!~}1m!~}?n!~}7n!~}>n!~}+n!~}4n!~}:o!w=:o!w=:o!w=7o!w=0S4v!#3$7!zt/o!zt:o!zt=o!zt1w!zt6o!zt7o!zt9m!zt+m!zt3w!v@5!#9k+v!yl3o!yl1o!ylDm!ylCm!yl1m!ylDn!yl1n!yl?o!yl7o!yl>o!yl+o!yl4o!yl920!yl9!s>$!yl6!s>$!yl3!s;$!#9k>!#9iQ20!#9i%o!#9i923p+022p+021!#9i$o!#9i1!sH/!w/%!#9iH!{]'21!{]922!{]<!sA%!{],x!{]5!sI$!{]3!s;%!{]4!wH%m!s0&!{]1x!wD02O!#7S<!sC%!xN62!xN:2!xN72!#7S>22!|e0!sh%!|e?!z2%!|e>!ug$!|e,!z2%!|e?!wt$!|e,21!|e>!x0-!s;3!|e9!ut%n!u`,!x&4!|e63!w=:3!w=:3!w=73!#7S1y!|h6!z`53!z`=3!z`1z!z`63!z`73!z`91!z`+1!z`3z!v+5!#7?+y!yX33!yX13!yXD1!yXC1!yX11!yXD2!yX12!yX?3!yX73!yX>3!yX+3!yX43!yX:4!yX:4!yX:4!yX74!#7??!#7=R4!#7=$23!#7=:7p+026p+025O3!sP&!#7=0!sH-p!w,$!#`SL!{--5!{I=5!{I1{!{I65!{I75!{I93!{I+3!{I3{!w005!#7'>5!x::5!x::5!x:75!#7'?5!|Q15!|QD4!|QC4!|Q14!|QD5!|Q15!|Q?6!|Q76!|Q>6!|Q+6!|Q46!|Q:7!w=:7!w=:7!w=77!|QA!vt25!vtC5!vt15!vtD6!vt16!vt?7!vt77!vt>7!vt+7!vt47!vt:8!vt:8!vt:8!vt78!vt>!#4ER8!#4E%7!#4E:;p+02:p+029!#4E$7!#4E2!sH-p!w'$!$UIL!xh'7!xhC8!xh18!xhD9!xh19!xh?:!xh7:!xh>:!xh+:!xh4:!xh:;!xh:;!xh:;!xh7;!xh?!vT59!vT19!vTD:!vT1:!vT?;!vT7;!vT>;!vT+;!vT4;!vT:<!vT:<!vT:<!vT7<!vT<!|<S<!|<&;!|<;?p+02>p+02=!|<%;!|<3!sH-p!w%$!#`]K!xH/;!xH1;!xHD=!xH1=!xH?>!xH7>!xH>>!xH+>!xH4>!xH:?!xH:?!xH:?!xH7?!xH=!u~:>!u~1>!u~??!u~7?!u~>?!u~+?!u~4?!u~:@!u~:@!u~:@!u~7@!u~:!{FS@!{F&?!{F;Cp+02Bp+02A!{F%?!{F3!sH-p!w#$!{FO!wr1@!wr1@!wr?B!wr7B!wr>B!wr+B!wr4B!wr:C!wr:C!wr:C!wr7C!wr;!uK5C!uK7C!uK>C!uK+C!uK4C!uK:D!uK:D!uK:D!uK7D!uK8!z=SD!z=&C!z=;!u?$Fp+02E!z=%C!z=3!sH-p!x8$!#M:R!w&$E!w?7E!w?>F!w?+F!w?4F!w?:G!w?:G!w?:G!w?7G!w?9!tj/G!tj+G!tj4G!tj:H!tj:H!tj:H!tj7H!tj6!y%SH!y%&G!y%;Kp+02Jp+02I!y%%G!y%3!sH-p!wU$!#cTI!v^'I!v^+I!v^4J!v^:K!v^:K!v^:K!v^7K!v^0S4|!va&1!$6T5!sS%]!sh6!zq2!sE4M!$6T02KO!$6T&4|!#7=&M!sW&L!#78'!s5'Q4aO2O2fQ!ta6L!ta7L!taAL!ta7!tE$S4}!#5}$!t64M!t67M!t6AM!t67M!uq%!ul3N!ul1N!ul+S4~!#3B/!sE,!t\3N!t\3!sZ1O!sZ7O!sZ/!tb3P!tb1P!tb,50!#Ms+!sB,]O3g035:S51!s@$]Q!}#&~Q1Mf0O2S52Q2~f0!sm&i231z!{t$3S5!sa$XS54g0368S55O1g036dS56Q!s3&7DS57Q1E!s3%bS58!s3'8@S59g038dS5:!s;'9OS5;g039nS5<Q5<g03:NS5=g03:nS5>Q!sQ&Q5;Q!sG$Q!sB$;RS5?Q1Eg03<=S5@!u;$MO2S5Ag03<`S5BQ!s<%4]O2S5CO4g03=GS5DO7Q!s}9Q!sx$Q5CQ!sc,aO2S5EO4Q5DO7O7g03=g!sb,=O2S5Fg03>If0f2g03?;S5Gg03?US5Hg03@5S5IO2S5JQ1FQ!s9%Uf0f2O2Q5IO3dg03AA!u4%f1O3O4S5Ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!y$-]!xy&]!}D'0i277__arith!sT$7!xz&QO1f0O6i283Xw1!xN$8f0O1!yG4!z7,!yG%!s6&Q53Q54!xc$Q!xk&Q!xf&Q!xa&Q59!w,9!wD@A!wD,!tI'2S5L!wI&!scBL!sc$!wv,Q5FQ5K!vf%!vZ%!vQ3!t2+!s6$!uR&!v['!vP7!vI,n20010!s#$211000!s'$i291H!sK$9!vn%]!~^5!#3u2N!u[%M!#4L4O!sU7O!sU%NQ!~@4Q!sU7R!uU$!x+&M!x#~5BQ5A!woIA!wo0S5O!wrH!~?$P!{S'!}R$Q!wn4SO1f1O6i2:2_!wO%:!wz&1f0O2!w|-12!s/&!wu,!xB9!x=/!#:x4!#=u6L!#=u9L!#=u6L!#=u/!#:s6!t17M!t1:M!t17M!t1-Q!#:K$!zS3`!~A,`!~<~!~<,`O2S5R!yFIR!~7U!t,$S!s4$`!~09O!~03!#=X6!w%7N!w%7N!w%/!#=m5!so7O!so7O!so+Q!#=Y7!so$!wp%2:!wp~!wp+2:O2S5T!wpIT!wpT2:!#6|$2:!#6wI!vd3P!vd7P!vd,!sU2Q!sU7Q!sU&!#B=2R!#B=0R!#8l,!sf0R!s{'!w_%3e!w_~!w_+3eO2S5U!w_IU!w_T3e!uq%3e!w_9S!w_5!v02!vp$!#E?%a!v0_O!uSBE!uSN5Q!x>$a!uKJ!#8aB!sFy!zF3K!zF1K!zF+Q!#[t%!#>v'!#M?&!#W^%!{b'!#Q]$LO!#}L5!s;$!$Hn,4}!t7$!so+2oO2S5V!#5/&!$Hb8!#Oy%!s~&!$Hb5!sG%!t4,!uT&!#N-+!tC,M!tC&O2fN!uS6N!uS:N!uS7N!uS25M!t6,NO!$K40!t62O!t6:O!t67O!t63N!t6,O!t6+!v^>P!v^CP!v^=Q!v^1Q!t>+!#V#$!$O+%!uQ-P!uQ:P!uQ7P!uQ2!so/Q!so:Q!so7Q!so+!u~>R!u~CR!u~=S!u~1S!u~6!u2-S!u2:T!u27T!u2GU!u2CU!u2/Eg03A`S5WQ55g03B@S5Xg03BlS5Y!sD%CU!s-%D>!sx$!$0`%2g03D_S5Z!uA$!%$b$O2O3Q!s8&4O2S5[O3g03EHS5\O2S5]!#6y&O3S5^Q!#T^+F4S5_Q1Ef1O2S5`Q!#T^+FRS5a!#:?Sg03G6S5b!u#$6O2S5cg03GYS5d!#J<+S5eg03H@S5fQ5<!#;P`c!sz+g!sVBc!#@a,oO2!s^+hO7S5iO8!#9':i2;4__x!#S+$;!uO$FQ1Ef0!yT$S5j!zE+!vc%kQ2~f!z8'S5l!z;%pB112;f0!xx&WO1f3O2!#9r$i2<3_H!#8c$<!#Kz$i2=1E!s1$=!#L#F!tQ'i!#3T/!{p+P!#40FQ!z|CQ!z|0!#=c4!yT+Q!yO;!xUW!#JL$iO2S5m!x`0Q5hO7Q!yY+!x0>!x$-!vE&f0O!#]}%!v5&!wm:SO1f2!wm'!w`%!w[&!#=qB!w{<!#4c2!#<#$5VO2p+02FQ1I!%51+!%,Y&p+02K!#iM&!sG;L!#F=-2{p!#<G'!s;,e!s;0!xY&~!sS,!sH1!$0W/!sh&j!s}7m!s}:!sS'!sH1K!s}/!#77%!sP+!$1t6!sd+!$>N%!#>m+!s5'!%N1,!tg,d!sF-!tO/!u:2!u=,u!s>,31!s5,Q3h!#9c02q!sO1!s5'!%VG&!sn,!s$9!#obRP!#ob%O!#ob:Sp+02Rp!}Y$3!sP&!#ob0!sH-p+02N!&$TJ!yb-O!yb7P!yb:P!yb+P!ybBP!yb7P!yb:P!x9+P!ybBP!yb@P!yb+P!yb1P!ybB!tO3!u:2!yb2P!yb1P!yb<P!yb1P!yb2P!yb>!wW2Q!wW:Q!wW+Q!wWBQ!wW7Q!wW:Q!v-+Q!wWBQ!wW@Q!wW+Q!wW1Q!wWB!tO3!u:2!wW2Q!wW1Q!wW<Q!wW1Q!wW2Q!wW;!~9ST!~9&S!~9;Wp+02Vp+02U!~9%S!~93!sH-p+02R!~9Q!y%$S!yK:T!yK+T!yKBT!yK7T!yK:T!wz+T!yKBT!yK@T!yK+T!yK1T!yKB!tO3!u:2!yK2T!yK1T!yK<T!yK1T!yK2T!yK<!w@5U!w@+U!w@BU!w@7U!w@:U!uo+U!w@BU!w@@U!w@+U!w@1U!w@B!tO3!u:2!w@2U!w@1U!w@<U!w@1U!w@2U!w@9!}cSX!}c&W!}c;[p+02!u^$Y!}c%W!}c3!sH-p+02V!$LRO!y4+W!y4+W!y4BX!y47X!y4:X!wc+X!y4BX!y4@X!y4+X!y41X!y4B!tO3!u:2!y42X!y41X!y4<X!y41X!y42X!y4:!vi2Y!vi7Y!vi:Y!u@+Y!viBY!vi@Y!vi+Y!vi1Y!viB!tO3!u:2!vi2Y!vi1Y!vi<Y!vi1Y!vi2Y!vi7!|uS\!|u&[!|u;_p+02^p+02]!|u%[!|u3!sH-p+02Z!#;ZP!vI$[!x]7\!x]:\!w4+\!x]B\!x]@\!x]+\!x]1\!x]B!tO3!te+!x]8\!x]1\!x]<\!x]1\!x]2\!x]8!vR2]!vR:]!u%+]!vRB]!vR@]!vR+]!vR1]!vRB!tO3!te+!vR8]!vR1]!vR<]!vR1]!vR2]!vR5!|/S`!|/&_!|/;cp+02bp+02!%[N$2_!|/3!sH-p+02^!|/Q!vS$_!xF:`!vu+`!xFB`!xF@`!xF+`!xF1`!xFB!tO3!te+!xF8`!xF1`!xF<`!xF1`!xF2`!xF6!v;5a!tj+a!v;Ba!v;@a!v;+a!v;1a!v;B!tO3!te+!v;8a!v;1a!v;<a!v;1a!v;2a!v;3!{YSd!{Y&c!{Y;gp+02fp+02e!{Y%c!{Y3!sH-p+02b!#BYS!vH$c!v^+c!x/Bd!x/@d!x/+d!x/1d!x/Bd!tO+d!x/-d!x/:d!x/1d!x/<d!x/1d!x/2d!x/4!ud2e!ud@e!ud+e!ud1e!udB!%b]'!s_'j!s2,!ud5e!ud1e!ud<e!ud1e!ud2e!ud1!zkS!%^f%2!%^f:2kp+0!u@%!%^f$2!%^f2!sH/p+02f!$orUg!wX@h!wX+h!wX1h!wXB!%Z1'!s_'j!s2,!wX5h!wX1h!wX<h!wX1h!wX2h!wX2!uD2i!uD+i!uD1i!uDB!%Rj'!s_'j!s2,!uD5i!uD1i!uD<i!uD1i!uD2i!uD/!ytS!%O1%2!%O1:2op+02np+02!%O1$2!%O12!sH/p+02j!$e2O!sZ%k!w8+k!w81k!w8B!%L,'2l!w8-l!w8:l!w81l!w8<l!w81l!w82l!w80!ta2!%Er'2m!ta-m!ta:m!ta1m!ta<m!ta1m!ta2m!ta,!xqR3!%B9%2!%B9:33p+032p+03!%B9$2!%B92!sH/p+02n!#D/M!vU'o!vU+o!vU-o!vU930!vU030!vU;!sO-!s5'!vU/!sE%O!~d2!t4+1!t411!t4<1!t411!t421!t4'!waS!%6]%3!%6]:37p+036p+03!%6]$3!%6]2!sH/p+032!$o`P!v$'3!v$13!v$<4!v$14!v$24!v$'g03Hb!s>,5!sw$!$=$D!$Sw@g03IIS5nQ!$I@,!$<i93!$VK'Q1`!$<f,!tPa!$AE-hO2S5o!tVC!vZ%!sS%p!tT'O5!w1,!v8%!vr%!vh/!$U~$3iO!$3U%g03J0S5q!sH41Q!$KG'r!xB07!sF-!t$/8!wj%!$$P'000Q5SQ3ng03JXS5s!sQ,9O1f1O3pB0000i2>2Ha!yZ$>!sW%!uT'2!sX0!t'0!sR$!u'$!uz%tQ5rQ5p!te'iO2S5u!tY/S5v!t'&!tW%3h!tP,!tJ%S5w!tM1!sk$x!tA/S5y!}+'EQ5WQ55Q5XQ5Y!s5$!$4f$VO2S5z!s:1EO2S5{Q5[O3O3Q5\O2!$4w+!$4t,K<S5|!s]$_Q1Ef2O2S5}f1!s5&3O2S5~O4S60!$-`C!$5HTQ!$5C%!'Sr%2S61Q5nQ!zG+S62!$-c+!snF4!sn+3Q5ng03KZS64!sG$RQ1?O3S65!$Fg&8!t$,!$1$P!$6&EnQ63!$Gw,!t6Y!}rE61!}g'62!t6/!u/`!v?'S66O7S67O8O8!$2}Bi2?4__x!#79$?i2@4__x3!s4$@!zy,31f!~|%S68Q31f3!{S%69!$qJ&]Q5k!sL$f!$@10!zD$6:!sZ&!#7p'6:Q69!~Y1!$47-!s+$?!s+$@f0!~60!%1q$!s2+!#8M%;O1f5f6f7O6!$9R&A6__sat!#5@$Ai2B!s6%1!s6$Bi2C!s6%!$5;$Ci2D!s6%3!s6$D!s+$9!#9k25!#9k05O!&Zj&p+01JQ!&?h'!&`D$!$m{$Eg03L=g03LTS6!$74$EO2g03M4S6<!s6%f1f0O4g03MTO3S6=Q!&?s&38Q1~Q1d!&i@/3GO1S6>O2S6?f!|A$@Q4Yg03NlS6AQ1?!'W30HQ18f!#?b%S6B!'`?&i2E1o!w%$Ei2F1r!s1$FQ1]!tK,5Q1~Q6!'Ut-5Q2vO1S6!&H6$1S6DO2S6EQ4Y!#>J'O5!sjA2rO1S6FO1S6!u>$HO2S6IQ4Y!&@O'!shC!&J%&S6JO2S6KQ4YQ1Q!&K82!s/&u!sR%!s$'S6LO1S6M!t2=4?O1S6NO2S6O!t$$x!sR=3>O1S6PO2S6Q!sR$d!#Qr'Q2!wg$R!sc=!uz%SO2S6T!sc$!&MZ=!s%-2w!uH1!uL%UO2S6V!uL>!#6[%W!tu&!wt'!$s0$6X!w:>=!s`%Y!tr648O1S6ZO2S6[!sh:2sO2S6\Q4YQ4=!sJ:36O2S6]!sJ$D!tX;iO2S6^!vG<2JO1S6_O1S6`!u#%aO5!sm6MO2S6b!w6=4Q2I!vq%c!vz$2S6dO5!#I2&!s$1!#H4R:!#H4%9!#H4:=p+03<p+03;!#H4$9!#H42!sH-p+038!#H4J!tb$!#3_-:Q6@Q4YQ!~o,!~j%!~e68Q!~@@8Q!}u@8Q!}X%!}&48Q!|o:8Q!|\%!|K48Q!|8%!{O48Q!{?%!{-48Q!zv%!z]48Q!zR:8Q!zG:8Q!z<%!yn18Q!yc%!y;>!sk/9!viA9!viA9!vi;9!vi;9!vi;9!vi;9!vi;9!vi;9!vi;9!vi;9!vi89!viB!||S>!||&=!||;Ap+03@p+03?!||%=!||3!sH-p+03<!%5RJ!uI';!x]A<!x]A<!x];<!x];<!x];<!x];<!x];<!x];<!x];<!x];<!x]8<!x]C!si/=!vHA=!vH;=!vH;=!vH;=!vH;=!vH;=!vH;=!vH;=!vH;=!vH8=!vH@!{}SB!{}&A!{};Ep+03Dp+03C!{}%A!{}3!sH-p+03@!{}S?!x<A@!x<;@!x<;@!x<;@!x<;@!x<;@!x<;@!x<;@!x<;@!x<8@!x<A!sg/A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#8A!v#>!{;SF!{;&E!{;;Ip+03Hp+03G!{;%E!{;3!sH-p+03D!{;SC!ws;D!ws;D!ws;D!ws;D!ws;D!ws;D!ws;D!ws;D!ws8D!ws?!se/E!ud;E!ud;E!ud;E!ud;E!ud;E!ud;E!ud;E!ud8E!ud<!zWSJ!zW&I!zW;!sD$Lp+03!$cp$3I!zW3!sH-p+03H!zWSG!wX;H!wX;H!wX;H!wX;H!wX;H!wX;H!wX;H!wX8H!wX=!sc/I!uI;I!uI;I!uI;I!uI;I!uI;I!uI;I!uI8I!uI:!yySN!yy&M!yy;Qp+03Pp+03O!yy%M!yy3!sH-p+03L!yySK!w=;L!w=;L!w=;L!w=;L!w=;L!w=;L!w=8L!w=;!sa/M!u-;M!u-;M!u-;M!u-;M!u-;M!u-8M!u-8!yCSR!yC&Q!yC;!s'$Tp+03!'2$$3Q!yC3!sH-p+03P!yCSO!vz;P!vz;P!vz;P!vz;P!vz;P!vz8P!vz9!s_/Q!tk;Q!tk;Q!tk;Q!tk;Q!tk8Q!tk6!xeSV!xe&U!xe;Yp+03Xp+03W!xe%U!xe3!sH-p+03T!xeSS!v_;T!v_;T!v_;T!v_;T!v_8T!v_7!s]/U!tP;U!tP;U!tP;U!tP8U!tP4!x/SZ!x/&Y!x/;]p+03\p+03[!x/%Y!x/3!sH-p+03X!x/SW!vD;X!vD;X!vD;X!vD8X!vD5!s[/Y!t5;Y!t5;Y!t58Y!t52!wQS^!wQ&]!wQ;ap+03`p+03!'0y$3]!wQ3!sH-p+03\!wQS[!v%;\!v%;\!v%8\!v%3!sY/]!sr;]!sr8]!sr0!vsSb!vs&a!vs;ep+03dp+03!'1b$3a!vs3!sH-p+03`!vsS_!uf;`!uf8`!uf1!sW/a!sW8a!sW-!v=Sf!v=&e!v=;ip+03hp+03g!v=%e!v=3!sH-p+03d!v=Sc!uK8d!uK-g03OVS6eQ1EQ6bQ1E!sM,ff0!sL'!t&$3f0Q6?g03P2Q6?O1O6!sR,eQ6?!vF+!%YR%H!st$I!$I`$f0Q4cO3O!%9Q$!%?W'P!#xJ,!#r&$vO1S6f!#r+$g!#v$&hQ1PQ!#xT$iO3Q!t}&h!wC%p-0f0g03PSS6jg03Q0S6k!s;$Q3nQ6jQ6ji2G1pn0112G0003100!%4['S6lQ6j!sB$30003001012G!s'$i2H1e!u#$HQ1aQ6if0O6Q!t3%US6mQ6jf0O2S6ni2I2H!$$E$I!sW$9!up+Q1H!uq&e!%B?$3j!xK%dO6!sK-!s@'!sR&!vc<d!vc46hQ1x!v49!ut$!v&&!s-+jQ!ui,!v,&!ug'0!sE%!sB=!vF9!vA,1x!vA&Q6n!v+=d!v+/k!~h&!v+5!&{&'!v%%!s%$!$6N2{!$6C05O2!$6@@Q!$5oE!%Cz@R4S6o!tA$cQ6!t7$d!$28,!$3CB!$3+E3!srKg!$3If!$4E,S6pO!$3FG!s+$?!s+$!$36,!$\m&!%rS$f1O3Q6:!$2p%2!$2a'2~f3f4O2S6qO!$2jJ2m!x}'!$Nm&!$I8$3kO1fwf{p+01@!$2d&Q!$1v+j!|b&O2Q2~!s5,!$O[/g03RWp+03hQ3iQ5tQ5vQ5wQ5y!$C4d!$7D,!$C%;5u!$Bv&!$4b$!$4X$!$XS$!$?H%5!tl'O2S6r!$4:$6r!'hK&51Q1@Q1cp+03iO!s3%!'xJ%p+03lQ2CO2f0O3i2J1b!wz$Jp+03@Q1c!t&&i!sr%1S6sg03S>!sq&O6!sp0k!+<v$6sO3g03TL!vk$Q!+mB$3TlS6!'&p%!s>+3S6uQ4IQ6u!wH$!sF/k!sF&v!sF$!x>$!#<JO41!#<J$40!#<J944p+043p+042O!s,$0!%z2$ULS6w!|C$g03ViS6xg03WGS6yp+03o!uF$!sB$WdS6z!xA$DQ1UQ1V!s|$Q4d!uf$YAS6{!t1$g03ZaS6|O2Q1Y!t>$!so$O2S6}O3!vJ$\NS6~g03^0S70!$1<+!s|$Q1W!t#%1MO2Q1XO2S71!t#$Q!sf%n!%HF'0000!$_AL!xk%!w,$7!%uj,1EQ1NQ5j!%U`'f0!$Kr&O3!s8,!&]h&O2O2S7!s?'!%VC&!+sq5!%M]+1!uV75!uV,!ue&!vJ$3Q!+sW0!z//42!+D#&Q35f!$KT$S74!$aX&!|''!$?}&75!|$%75!|$'!yiR7!yi&6!yi;:p+049p+048!yi%6Q5HQ!yd&Q6xQ6yf7!yW&Q!yR5:!yR$Q!yM%9Q!yH-8f7O2S76O3O3Q6~Q!y;;:!y;/7!sm%!s\%!y;Si2K3HrmpB112Ki2L3G1!#6x$Li2M3HPI!s3$Mi2N4Hret!s4$Ni2O3!s3$012!+zU+!yk$!y|$8!s:1!yk1!s9$!yl/Q78!y_N!{z'!|q&!yM?1!yM-!$N`'79O1S7:!yQ/79O2S7;!yJ$9!yJ&S7<f2Q5G!u#%O2S7=O1!{VW6!{V15!u/&4!u/+g03_NS7>g03_oS7?g03a=S7@!#Gv$43g03bIS7A!s\$g03cSS7BQ!#A7$1EQ6?!s/&!$:l'!s5%!'[V'!s5%!y]+!s5&e!t[$!s6,i!sE1j!sE2m!s62q!s62u!s614Z!sF2z!t,1{!sE11MQ54Q1EO1O3S7CO3!s$;g03d0S7D!s0$e=S7Eg03fFS7FO4S7GO3S7Hg03gPS7IQ5Ig03h^S7Jg03iPS7K!'`Y0!s%~!s%'YO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7!sl$ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qg03j^S7rQ1MO1O4S7sQ5WQ!za$klS7tg03m:S7uQ7KQ!tB%vQ3hQ3@O3S7wQ!s?&!tV$xQ1iQ6ZO3S7yO2S7z!sp+nFS7{Q7vQ6HQ4Y!sX$!u'$|O4S7}!sM%Q!sH&D!sH'!uH$~O4S80!sH1J!sH$r!$CY/!'m_/4!$H%,!$H29!s%~!s%>t!$IO4!s$~!s$+S8!s'$2O4S83Q54Q7?!}=$84O3S85O3S86O3S87Q7=!#7g$g03oTS88Q7GQ7qO2Q!s1&!y=&2O3eQ!#4m+!sA$sO4eQ7>!wn$HQ7zQ86!$_u&3O2S89Q!$ak'33!$ad+4!#J60S8:!$_z03!$_z38;!$_z0!sh/!sF$<!tF'uO2S8=!tF-u!tF,v!tF3>!tF1u!tF5?!tF1v!tF3@g040^S8A!+;_18B!sY&!s='O2S8C!sm'!sH$D!s4'J!te3EQ!$e_,4:!sc%FQ!$eW04!&cu+!$dR/4<O!$eW3S8G!u`0!sO%=!$eU-!ug'H!$eR:4=O!$eR3S8I!ty'oO2S8J!tr-o!tk,`!t\3K!t\1o!tU5L!tU1`!tF3M!#O/0!xj%QO2S8N!xj-Q!tR,RO2S8O!tU1P!xm1Q!tU5Q!tU1R!tU3RQ8A!+C318S!sT':!xh,T!x|'!sH$U!sH'B!v73V!sv$!+<B/8WQ3^Q!yD,a!sZ3XQ8A!s@$!t&$YQ5PQ5xQ7;!sL1Z!sL$e!t$0[!td'!+H%+!t6,7!t63\!w,&4_p+04H!uO%]!w4,!s>%I!zT4!s>%J!sV%^!s|3_!wJ0!sR%K!zW7`!zW6!sU+!zW5ap-!$S#&!#U=3!$j|$}f!#UH'O4S8b!#[|^Q!#[w$61!$qu&HO2S8cO3Q5Bg041OS8dQ1EQ!s+%5c!sM&6>O2S8eO3S8f!&I_,5Q6G!#7j$gO2S8hO3S8i!#Za&8j!#[[&g0422S8k!te7g042VS8l!sB7f4O6S8m!uGP6ZO2S8n!uG$!sB&8fQ5oO3S8!$m3&!$l2$!#\EDi2P4__p!#cj$P!wn,2~Q1~f!+@5$S8pQ1dQ1df0!vD&qQ!v+%rO2S8sQ1Nf!&IQ$~f2!tl$Q1~Q1df1!sU&t!$iO$8u!y12!#\h-P!%#'%!$]E$@O2S8v!$\/0!|a$wO2S8x!s<-!|=&p+02gO!u]%7i2Q8!$hY$0!ui%Qi2R!s8'!#]O$Ri2S!s8'!#[S$Si2T!s8'8!s8$Ti2U!s8'9!s8$Ui2V!s8&1!#\7$Vi2W!s8'!$io$Wi2X!s8'!$iq$Xi2Y!s8'!$is$Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8&2!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c!s8'!u&%cQ1N!wh&!#?s%vO2S8y!ws$!s<-xO2S8z!wu$!#a@$1~Q8z!y,+8y!$nc%O2!#@Q3z!#@Q0}Q85g043:S8{!sN+!$LF0!s/+fc!&@p&!#8O'!#dR&!sI+0O!$q+$3S8|Q89Q8:Q8;Q8<Q8=Q8>Q8?Q8@Q8BQ8EQ8FQ8GQ8HQ8IQ8JQ8KQ8LQ!#;/18NQ8PQ8QQ8RQ8SQ8VQ8WQ8XQ8YQ8ZQ8[Q8\Q8]Q8_Q8`Q8aQ1!&$h@!#gaBd!&$/-!~7?S8}!us+f0!ul%1!s>$~f0!#;P+1S9!#d:%S9!xt%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!+YP/32Q1`g044JS92Q1ig044gS9!#OD%94O2S95O2S96O2S97g045GS98!sg,96g045jS99Q1]Q8TQ31!sC/O2S9:O2S9;!sE6!#:]$!tF$!#3k$9<O2S9=O2S9>O2S9?g046US9@Q8TQ9:!s+$>g047>S9AQ8TQ8TQ5Gp-0Q8TO2O3g047dS9B!#6I%31!wO$i2d1x!wh$d!s9%Q1Eg048IS9C!$w~$0O2O1i2e1y!sM$!#ub$dS9D!{U5!#Y+%!#@e+Q96Q9=g048gS9!#m:'!s%-32!tT$!tO&!s19!sJ$!z-$G!tk%9MS9F!ty+:0S9GQ3!#^-$2O4O2i2f1m!sc$fi2g1n!s1$gQ1`Q1`!#Zw&`O2Q95Q9<Q!tf89!tfF9!tf0Q!ta'Q9GQ9!t\-!tW%!tR'iQ1i!tR'!xD$HQ94!yr%:TS9Ig04;9S9J!tY-3Q93!tQ;J!tK'3f0O!#`k&dS9!$ur$iQ9HO<S9LOBOBS9MO<O6S9N!#3l~!#3l,!#D:$!zu%O!#D3+9<!#D+'9=!#Cr19!#H>09<!#Ck39!#H>0!sh0!sF$R!#EZ/!#E&$9S!#EZ2K!#EZ9L!#M059T!#EW5M!#EW59U!#EW;M!tV%V!t|3W!#@j%!&8k~!&8k,AQ5n!&>B,9X!smX!#{A'!#FH%@O2S9YO3S9ZQ5nQ!%14+3!#X&$3S9[!tA+\Q!#EI93O6S9]O7O7S9^!#zt'6!#D`HPS9_!#DU&!+bk%f0O2S9`!s6'~f0!tx&a!+e}$9bf!xZ$S9cQ!%-E+!#g'&9d!#D@3PS9ef0Q3C!#57'p!$\E$S9!&n;$!#A4$!#:N~!#:N3i2h!#AF&!v9%hi2i!s8'!vE%iO4O3O6O8Q2DQ56Q1CO1S9gQ9gQ!%W{%BQ9gO1S9hg04;XS9i!#@e%4!+rP%88Q!#hS$5Q!#hNj6O!#hN?!sE-m!s62q!s62u!s61!#hN$!sF-!#hN66O1Q!#h;>Q7DO3Q7EQ7FO4S9j!#E'$9kQ6HO2O1Q4YO4g04<^Q9g!y}%l!#oJ&g04=@S9mf0O1Q88Q9jQ7|!&D5$i2j2bs!zm$j!#E=5}!#E=/80Q84Q!#E8-!$sW/!s/+fg!&cc&!#nA'!#E8&!sI+!#E8+9n!#E8~!#E898}Q8~f!#t~+O!#C^$7S9o!s/$!#Cg~!#Cg7!vI+!#Ba$pQ98!s:/Q!#C5$3dQ31!sR3qO2S9r!sE7=O2S9sO2S9tQ9@Q3dQ9q!s+$sQ9A!sT$d!#Bm%3dO2O3Q!#Bh2!#=i%31Q9D!xV5!#=~%!vb+!#B9%Q!#=k&u!xG~!xG/9OQ9PQ9QQ9RQ9SQ9TQ9UQ9!|j$!#:bl!&QQH!&fH&S9v!$5?,!#9#DS9w!w@$]Q!''B&3eO2S9xO2Q!#8E0S9y!zv-p+0!#_u$!#89~!#89<!s+$!'#}$!#7y/!#7q-9hQ!#7d39kQ6D!#4e'Q!#4Y+Q!#4T0~!#4T$!#4N:80!#4N0!#mH'!#4S/!$op%Q81f_!#J+&5Q6M!|M$O2S9z!u'MJ!u'E82!u'B3O4eg04>=S9{!u0%O2O6!s$'g04>^S9|!sY/!#sZ%sQ87O3O4S9}eQ9}g04?kS9~!sB$!t1'4Q9jO3!sX&8!s/+!#tF'!#tq'z!s|,!#pu'!s$'S:0f0O4Q!tT+4Q9jQ:0O4S:1eQ:1g04A?S:2!$$o/6Q1bO2S:3Q1cQ6?O1S:4!%qJ+!sL-jO2S:5!,gw$:6!sG6pO2S:7Q1yO3S:8!sG6}O2S:9Q2!tz$:!sG528O2S:;!x#$P!#v[6!s514>!#t+%:<!#tA5:=O1S:>O3S:?!t96dO2S:@Q1c!#?,%7!s]$3S:A!sS6hO2S:BQ!,Ay3!s_'2!sa%C!sa6lO2S:D!t6$m!t60E!sS6!v`$F!sS$q!sS0G!sS6tO2S:H!,6#$!sS0I!sS6yO2S:J!,664!u82K!sa6CO2S:L!sa$M!sL%MQ3nO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2!$>x$:2Q:6Q:Wp+03d!s4$8Q:Vp+03`!s4$:Q:Up+03\!s4$?Q:Tp+03X!s4$AQ:Sp+03G!s4$CQ:Rp+03C!s4$EQ:Qp+03?!s4$GQ:Pp+03;!s4$IQ:Op+037!s4$KQ:Np+036!s4$MQ3nf4Q1aO4!s$9!v2,!|3%!#FC'6!#FCk7O!#FC?!sE-m!s62q!s62u!s61!#FC$!sF-!#FC67!#FCO:XQ7vO!,JW1:5!v8&:XQ7x!sD47!sD-rQ1xO1S:Y!sL49!sL+g04AZS:ZQ7xQ7rQ!'zo$S:[!sY4;!t#0!~R%\!sL4@!sL-KQ7gO1S:]!sL4B!sL,:Z!sO$hO1!s-$i!tM%^!sY4D!t#1jO1S:_!sL4F!sL1kO1S:`!sL4H!sL1lO1S:a!sL4J!ts4n!ts&o!ts%b!sY4L!t#-q!sD&3nO2!s$9S:ceQ:ceg04BhS:dQ:X!{R%5WQ6;!#K^$D6S:eO2S:fQ!%V>$:eQ1`Q7vO4S:gQ5WQ!s@0iQ7xO4S:h!s@4oQ:YO4S:i!s@4|Q:[O4S:j!s@327Q:\O4S:k!s@4cQ:]O4S:l!s@4gQ:^O4S:m!s@4kQ:_O4!s=4oQ:`O4S:n!s@4sQ:aO4S:o!s@4xQ:bO4S:p!s@4BQ7qO4Q54Q:fO1S:q!|x;S:rO3S:seQ:sQ:!%n0,6?O2S:tQ31!%W-0!s%~!s%m>O1S:u!#=:4!s$AS:v!sKE!s$AS:wO1S:xO2S:yO2S:!+1j$]Q8CQ31!#7O+!sH%{O2S:|!sH'!#jb0!sH%}O2S:~!sH&!#Nu14aO2S;0O2S;!'Dk$!$UN'ep+048!}T$;!%`I$!s8'Q1PQ:vO1S;3O2S;4O2S;5!sc1!,Cx+;6!sb$i!t`/;7O2S;8!sY1j!t>-9!sZ$!s8'Q!t6%:O2S;;!s[1m!s[-<!s[$m!s[1=O2S;>!s[1q!s[-?Q!%bs&!uP'15Q:w!wM$;@O2S;AO2S;B!sh1u!sh-!wZ$!s8+!#|A$;DO2S;E!s[0!#:r$!s[&FQ31!s8,!tz&GO2S;H!t81!,IF+;I!t7$z!vg0JO2S;K!sY1{!t6-L!sZ${!t61MO2S;!'-=$]Q5!,Ia$!'Ka,S;OO2S;P!#Ae$;QO2S;RO2S;SO2S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2Q:2Q:tQ:y!#TIA!$70-!%^r$;]!$702!'pN$!$704?!sV%!$/Z2;_!$735@!#i%5;`!$73;@O!$/Z4;a!#m$e!#kH,S;b!#k`2L!u`-!#jN/!uN$c!#kQ5N!uN7d!#kQ;N!uN7e!#kN~!#kN3!$/`%!#je$!$1J,!s%E!,70$w!#6?A;fO2Q8eO3Q8hO3S;g!'+%0;hQ9]O7S;i!%vhIAQ5BQ8fO!%vE+!#kWE;j!#kW+2!,Ym%Q;fQ6>O2!$0w$;kf0O2S;lf!xy$m!ws&8t!$0]5PS;nf0Q39!$0&-3IO!$+4$!#Z,~!#Z,9!~3B;]Q;_Q;`Q!|Ab;bQ;cQ;dQ!za$!zds9]!#sNXcQ5nQ!#r3+;oQ8mO7O7S;p!yiI8fQ5n!{b&!#7q$q!ytPi2k4__p!#[?$kS;r!v;,1]f1Q1]Q31f0!#rH$;s!%tu$S;tQ31Q8t!tA$!yy5!s+$kS;uf0Q38Q2~Q;k!$@H,S;v!z;2!$7?%!s+$!z;~!z;5O4Q:2Q:|Q;\Q:2Q8CQ:{!zO~!zO=!zLqX!#4F%w!y[,g!#3tJx!#3t+9`!#3W$yQ5k!#3O6zf0Q3L!#Dw'!#wl%!s{$!#3O~!#3O~!#3O~!#3O}!$#0'8cO3S;{!#3]1|!#3]'}!#:HIcQ5nQ!#3R'S;~!yUI!#3M%<0!#3M6!#~z%HO2S<1!#3X$<2!#3X%<3!#~t$:xO2S<4!#3Z;<5f0Q3KQ3F!z52!#3I~!#3IF~Q;[Q:2Q8TQ:}!zI~!zI:Q;xQ!}F%D!$&4/H!}F~!}F~!}F~!}Fk9\!|c'<6!|c+!|6S7!|659b!{y'8Q!{o?9!$/i%;!x^2!{o~!{oG;1Q;ZQ:2Q3dQ;0!#<:~!#<:~!#<:+5gQ9]!%1v-!#<7J<:!#<7+52f1O2!#<48<;f0Q3f!#{d/C!}l~!}l~!}l\!}is!$$W/!#;/E!'eY+!xJJ<!}k/9xO2!#:\$4a!#N07<=f0Q3d!xQ~!xQP!}_&5Q;Y!s/$2Q;4p+01U!#7X~!#7X>!s%8Q1E!s%<!&NG8YO2S<>!s:1XO2S<?!s:1F!%?>%S<@O3S<AO3S<BQ5\O2S<C!zF'O3S<D!$bf2!s+/!$bm$f9!&Nk%5O2S<EO4f9!sM@7O2S<FO4S<Gf9!$cZ+O4f!t32!sT$4O2S<Hf2!$d',<I!t0B8O2S<JO4S<Kf3!sJ26!sJ&9O2S<LO4S<M!#x3$S<N!$FfzB!&P/&sO2S<O!#E$&<P!$EV:;O6S<QO7S<R!%B`_!#G:%!tK$2wO2S<SQ5c!%Cj$!s<&!w{$!'xp+!%Cuc<S!uU+U!suD!vnb6C!'aB+<V!vk;<O6S<WO7S<X!t_~!t_$1rO2S<Y!tb+Z!tb;=O6S<[O7S<\!tbZ!t#:>O6S<]!s[R?O6S<^!s[R@O6S<_!v:A<T!$NC3s!#3^$`!#9d&7!&WJ~n!{L'a!y?-a!uH;AO6S<bO7S<c!t_~!t_$1q!t_-d!t_;BO6S<eO7S<f!t_w!#fJ%!t_%7O2S<g!tb+h!tb;CO6S<iO7S<j!#?EO@!t@$3!um-k!%NY$S<l!s/%O8S<m!%NkPi2l4__x4!s4$li2m4__x!%Z|$mi2n4__x!s\%ni2o4__x!'g/$oi2p4__x8!s4$pi2q4__x9!s4$q!#Kd-i2r4__p!$Ky$ri2s4__p!t<%si2t4__p!t<%ti2u4__p!t<%ui2v4__p!t<%vi2w4__p!t<%wi2x4__p!t<%x!#><Y!#tQ&!#;1$n!#:l$oQ1!$a-$~f8f1O2f5O!$s{$M!sF%pQ1]Q<pf=!%Qs$<pf?!s0$fAQ1]fBQ1]fCQ31f9!+{A,!#W]&!si&qfEO2S<r!sf$qfGO2S<s!t\&;kf9O2fIO2S<t!sn%;3!#q'0!s+AS<u!s;2!#Dn&!%SA%!s+$l!s+$!%Cr$n!s+$!&[H$p!s+$q!#P0-!s+$!&[[$s!s+$!%D$$u!s+$v!s+$w!s+$x!#l}$3DQ3LQ3PQ3OQ3NQ3bQ2~!#rH+!%+d$<v!#zC+L!#zC&<w!s8-!#xr$LO1!sa-!,rp+!%BW'!%0O'!$qE'!%$}&!#~\$LO1p+01Ip!,rW&mp+!,<A$!&@E$Fp!&85&H!#gh$!|@%!#Gs~!#Gs@8Q;X!s/$6Q;7!#[E~!#[EB[!$%Z'p+03E!#[E~!#[E~!#[E\!#3RQ!#Jk97LO2S<xQ<B!%b\<!#HT6:!s64!#H1$f!#Jb>4Q!#J1$yf2!s@25Q!#IA$zO4!t%43!tI5_Q1Ef:O2S<{!$B]'!#IMX<PQ<W!#@&y!&s6&3<O1S<|O2S<}!#<{,5Q1rO1S<~O2S=0!#Hk'!sy?=0!sf,2vO2S=!%d5&!#IMh}!#=N&=2!#Gl~!u5$6!#>d+=3Q<[!&ts~!tA%3<O2S=4!tD+5Q<]!tD\!#Gq<!#NkFcQ=!|p$!#n|,Q<_!x5G!#F5D!#DvD!#C\,;~!#Bv&!s$,!#ByL!s+$l!s+$!${F$!${A$o!s+$p!s+$qi2y5__x1!$08$!$}j$!#BX%!s+$r!s+$!$hu$!%ZF$u!s+$v!s+$w!#5CY!#A1$:!#@j$2~f8f9O2Q2~f9f!&#g$!#A_'>!#A_'@!#A_$B!#q|+5!s\$34O2fC!s\%rQ<sQ!#A0&!#~T/!s+S!#A,Zy!s+$!#A3M!#A,/ZQ3VQ3bQ<vQ!#@^/!$;b$L!'9%&!#@h;K!#@hE!#=-+!#@g$Qp!-7l%!#@g,E!#@g~!#@gV;Q;W!s/$9Q;:p+01M!#a\~!#a\o!#`N:!#^o+!s6$<Gf9Q<E!#=<5<Hf2Q<K!#`c-!#<j'!#^x&!#<NB!#][hcQ<}!#]P$!#7N'!s}C!#:ID!#[YD!#Z?[!#Y|<!#8n<!#YFB=4Q5nQ!#Y3'S=6!#Y61!#SR&S=7!#7Wv!s+$!#7HNB!#RB]!#R--1f8!#R-%!#P2~!#P2@S=8!#6-/XQ3W!#619!#6#dj!#Oi2Y!#6$~!#6$j>Q;V!s/$<Q;=!u1$!#6$~!#6$S!#LwZNO2S=9Q<A!#LwY!#L}2FO4S=:!#L<35Q<L!#6P$!#7'6!sl4JO4S=;!#M+E6Q<{O4S=<!#L}_=2!#L}^<P!#I>|cQ5BQ!#M=O!#98'!#M2a!#:9$<}!#pc'!#:9K!vE;VQ<]O7S==!sg[ZQ<^O7S=>!sg[_!s@<b!s@<eQ!#:$3!tDRaQ<i!sd]!#j`;DO6S=?!t#]!#i};EO6S=@!#<h-k!#MD4!#<mw!#M=TB012xi2z5__p!#N&%z!#5|_!#hL'7O2S=Af:O2S=B!s=,!s6$Cf<!#My'2f!+rH$f:f6!#g|$!#=o&:f3O2f7!$n,$=C!#N#%Q=CfB!#N1$DQ1]fEQ1]fFQ31f:!#hj7!t?$DfH!sc&DfJ!tI'Q;kf:O2fL!$,v$:!#haQ!#N]~!#N]D!s+$x!s+$z!#?aA~!#>q+!&=e,!#O+8j!#@'b!#@l&fQ!#O/0Y!#@,AN!{c$!#@,~!#@,@BQ;U!s/$?Q;A!#hp~!#hp9<:Q!$:I$!$i^&LO!'\V/4!%Nq%!sD,p+01H!$:h~!$:h~!$:h~!$:hM66!#8N-!#zIK@!#bc'!$:pI=E!$:p-!$[9$!%ey$31f1!sw$!#3I3PS=F!+0k+!xd'!xp3G!$;/~!$;/GEQ;T!s/$CQ;D!|H~!|HC!#M|-p+01I!|&~!|&~!|&~!|&Q!{uG!'cT'=G!|W-=G!{}KH!{}5!'^B$68!{v7I!{v,!#5j+!xd~!xdQ!{v&HQ;S!s/$FQ;G!#RB~!#RBM!#C5;!#R31!$CR2W!&[j0S=J!$CG,=K!#RA?8!s<;_Q1Ef6O2S=LO4S=M!sP,!sJ+!#Re$N!#RN/<I!sO43Q<z!#wnb!#I;9:O6O7S=O!#QLv!#w6%!%sW'<QO!#w-f!#RE'S=P!suC!#cc~a!#uw_dQ<^!#NS^<_!sd/g!#N4~!#N$I!#M\P]Q=Af8O2S=Q!#M8%7f1O!#M<$<nQ1]Q<n!$6e'n!$6e%!#LZ%!s]$RfA!#LZ%RfC!#LZ-!sD$SfE!so$!#LJ~!#LJ'!#L>G!#L+/bQ<vQ!+3<&!#Kx2!#dvM!#Kh<!t$+!#so?!#Ka-G!y8$!$2B~!$2B~!$2Bg!#9<J<A!#8v%T!#8v-U!#8vG=Nf8!#so2!#8B7!#cH3J!$1DJ!#7u[<Q!#bFG!#aq5!#p{$!#3|~!#3|9B!#ps,B!#Zu]=QQ1]f:Q2~f1f!'%|'<n!#Za&<n!$%B%f@!$Cv,31f8!#Z,1=RfD!s0+F!s0&SfH!#Ls$8!#YtZ!#4Dy!s+$!#Y\J!+A6&!#YD0!#4`2!#YIY!#4_8!#YB>J!ys$!#G$~!#G$@KQ;R!s/$IQ;J!$C4~!$C4BT!%B#'p+03F!$C4~!$C4~!$C4~!$C4'!#u52zQ<@!#Im'V!#7u-W!#7uA=M!#tT4y!$e<-!#7z'<E!#7u38!#7u~!#7u&=3!#HBH!sd:5!#uD_[!#JRW!&,c+!$CM$zO2S=X!$=c2!t$W!,F:%>O2S=YQ5BQ=X!#K_']!#qpc^!#J$__!#J$_b!sd-!$?X2!#=$~!#=$?!#<nU!#pN$=A!#<a%f>!#Ih&~f3f7!$>i%!#I^%2>f7O2f?!#om27O2S=Z!#J9'Z!#J907O2fE!#<w$7!$?FT!#<q~!$?-0S!$Y2%!$?-3!$X\Y!#8l+1I!$XQA!#I|~!#I|?!#<C%NQ;Q!s/$LQ;Mp+01Y!$>h~!$>hz!$u_D!$=hkS!$&U$!$t/4!$g0R!~_F!$:\YQ!$8E1!$aT,!$8E3e!{Rc{!#Du2ep!/GW%!$a0~!$a0bPQ3nQ:2Q5PQ;Og04EDQ1EQ2~g04F2!s1,gO3Q1MO4Q5Gg04GLg04H2O2O!%v9>O!%v=&!$$&%g04HXS=[!%v?%7!%v?k8O!%v??!sE-m!s62q!s62u!s61!%b9+!%v?=8!%v?O=\Q7cO2S=]!%]5$=]Q:!-LD+!%b\&=[Q=\Q7dO2S=^!sO&^!sO>eO2S=_!sO&_!sO>fO2S=`!sO&`!,nL-!sO2gO2S=a!sO&a!$r\$!sO8hO2S=b!sO&b!tI>iO2S=c!sO&c!sx>jO2S=d!sO&d!sO>kO2S=e!sO&e!#y,$!sO8lO2S=f!sO&f!+O-,!sO3mO2S=g!sO&g!tI>nO2S=!+\\%=h!ul>oO2S=i!sO&i!sx>pO2S=j!sO&j!%gn+O2!%wV=O2O2S=keQ=keg04IbS=lQ=\Q!%wU$9JQ1EO2S=mQ6<!s4%Q7cQ:xO4S=nQ5WQ!s@0d!s@&o!s@4e!s@&p!s@4fQ4aO4S=q!s@4!v\$4S=r!s@4h!st&s!s@4i!sZ&t!s@4j!s@&u!s@4kQ;@O4S=v!s@4lQ3hO4S=w!s@4m!st&x!s@4n!tj&y!s@4o!sZ&z!s@4p!ws+4S={Q54Q=mO1S=|!~r=O3S=}O2S=~eQ=~Q1aQ3neQ3neS>0g04K1S>1!#5}%8!#5}k9!#5}@9!#5}19!#5}19!#5}19!#5}19!#5}@9!#5}NQ=|O2S>2eQ>2Q:2g04L@S>3!&:9%!&0Q&9!v9l:!v9A:!v92:!v92:!v92:!v92:!v9A:!#98O>4Q6<g04MNS>5Q5HQ7wg04NZS>6O4S>7O4S>8Q1]Q!vN-!sZ$Q!sU&yQ!sP%9O4S>:!sP?uQ!'5f$6NO3S>;Q5IO4S><O4S>=!s^BxQ1iQ1P!0_|$>>O3S>?!sf&@O4S>A!sfE!+R2-f!%nS'>B!'7+$>C!su&DO4S>E!%ve$>FO2S>GO2S>H!%v8$!#6b$!&v7%hO2S>IO2S>JQ2~Q8v!'#q$>K!#IaA!%vY-!%v%$>L!%vY2@!s>%MQ!%v\4A!sA%N!%t41>O!%v\5B!%t45>P!%v\;B!%t45>Q!#KV_!%v\-!&af$>R!%v\2NO!&c>8OO!&c>4>S!%vk5P!u]7T!%vk;P!u]7U!$0c[!%t`Q!$0T'>V!$0GI>!&e#&!%t<+uO2S>X!#U&3PS>Yf!%t?3K!#dy~!#dy@S>Z!{tB>LQ>OQ>PQ!z#b>RQ>SQ>TQ!x8$!x;]!%s2I!'+:'9YO3S>[Q5BQ!+qJ/!%]NK>\!t~,;t!xO$~Q8t!&fV$>]Q3i!%ru=>^f0Q38Q!%rd1KO4S>!w[%!#Os~!#Os<!#Ef'!&e@$>4!&bL$>!+yg%>aO2S>b!uc&>`!'$g$!$A[$eg04O:S>c!s\$wO2eQ5Hp-0g04PES>d!#7}%>7O3S>eg04PbS>f!#8I,g04QlS>g!sO0hO4Q!sy%>hO2!'Um,101eQ>8eQ:2Q>:Q>H!#86+8wO2S>iQ2~Q6[!#8'%j!{5~!{5=!{2Zw!#4GN!#i&+mO3S>k!#4U'l!#4UJm!{+'y!xk+f!'2k%>nO2S>o!#4_6pf!%uO3IO3S>q!t1$!#4b~!#4b;r!#4b~!#4bu}!#4bN5cQ!':/'!+{j'>s!#4bN!t{,<!'9C&1!'3<$!|3%t!#4^:f!%sv6IO4S>u!t:$!#4[~!#4[OxO2S>v!zz&!~e$x!#4[&v!u`/yO2e!#3^%7y!#4Y'Q!#4T+9O3Q!#4L/Q!#4G+9O3S>z!#4G+z!#4G5:!#4G$=Q>GQ!&HT$!#ED$6O!&w{&>{!u7&!#H%$2S>|Q!-gO%4RIS>}!tK+1cQ>IO1S>~!&b_$5IO3S?0O2!#5&~!#5&q!#sG9;h!s@<oQ!&|o$!|2,!sO9>V!#>0I!'C`%NO2S?1O3S?2!#>;0!$U}J?3!#kP&]Q;l!s+$s!&}T$!xU$X!#>I+!t:%4!x`&!#6C5?5!#>E$!#C|~!#C|M!zq$|Q?0!xO5!#~w$!xT,!#:6?oQ5BQ?!+#%+!vs9Q>|!'xy&S?6g04SIS?7!}%,IQ4YQ!#E^~!#E^~!#E^Io!#=L$?8!#E^\?9!#E^6uQ1iO2!#E[@?:Q!#EC~!#EC@Q99g04T^S?;Q4!0Ms%4Y!'FM%!,DZ&iO2S?<Q9B!#_L%?;Q93!#nK$U8S?=!s`+!sX'!':'%!&MU'?>!'92,!{<b!-sh$m!{<C?<!,E/'4S??Q1@!#86%>IQ6A!1`{&?@!#SA$?@Q1!sA$94O2S?AO2O2S?Bp+02Nf1g04UZS?C!sh3!uQ$DO2S?E!sk$DQ?AO2S?!$=G%!s<+!t%%!'JF$O2S?GQ9@Q?EQ?F!sJ4!'=%,iO1S?HO2S?IO2Q9CQ?EO1!&~a@?!s%$!wD%!tg%JQ?AQ?I!'?x81~!'?xD!sJ$!w?$!'?x31~!'?x8S?KQ>IQ>I!sZ&>!u6$4Q?HQ9LOBO<O6f0O4S?LQ?G!#[4MB!yb%M!#[42CO!&Rg8D!#XO5?N!#[-5E!#XO5?O!#[-;E!#XO5?P!#[-kP!u]%Q!#[-2Q!#[-9R!u]7R!#[-5S!u]7S!#[-;S!u]7T!x|'!}z2!']_E!$6mU8oQ!,Ev/!#7r@1Q5nQ?8!#?/'S?U!#@DB!tLAi!tLT!#9F%i!s/'eQ8hO3O3S?V!te-W!$&pH!}\']!#9D&q!#UU$?Xf!xx%f1Q1~Q?X!#7H%Y!#3d$Z!sX'dQ8t!&S\$?[f2!sX%2!sX$[Q1~Q6>!sC&\!#4F$!#:?3?f0!#5?%FO2S?]!#AV'fD!#AS~!#AS@i2{3Hx!#8%${O2i2|2H!$Ns$|!#4`$O8!$$z,!#Xs-6N!#Xs'!sA$!#I^%Q!#IY1aO1g04VAS?^Q1dQ6N!#zA$1S?_!#Ik%O2O2e!#K]2;O4!#L,4<O3S?`!#L0;!sE$a!#L0'?a!#L05=!#L0$AQ>F!#L0&i!uJ&!#pj'>>!#Mh&?bO2S?c!xp'i!sA$S?d!ua88wO1S?eQ4F!#L<'f!#L<~!#L<~!#L<-!'KI<;|!#L<%S?!+E{C>l!$E;J@Q1E!w/&h!#Up2?i!#L?L!&^[,!'K&$<2!'Jm%?k!xg$oQ!#V+&!x`-l!#LA8m!#V'$!#[^2?!+Lm$!#LD~!#LD=?dQ?f!#D-amQ5BQ?h!#D-Cd!#LD+oQ!#L?,8wQ4FQ!#];~!#];~!#];H>kQ=YO3S?p!#L?]q!#]>4Q>nQ2>!#L?CrQ!#]#~!#]#@Q99Q!#L:-F!#L:02!}]$s!#L:4Q!#L55?>Q4FQ2>!'GO&!sb$t!#L0h=Y!{$Ds!#L0-u!#L0+8wQ!#K~08wQ9!0rl%?vO2S?w!#3<$xp+02Lf1Q!#L%'8w!#J6%y!#Kw&wO2S?z!#Kw%y!#KS+8w!uf$!so%{Q9@Q?yQ?z!sJ3!#JH,2>O1S?|O2S?}!#Kw%y!#KwH?JQ?wQ?}!#Kl_?KQ8wQ8w!ws&8wO2Q?vQ?|Q9I!xZ&!#L$%!'d'>K!x`&?tO<S?~!#Kt,@0Q?!&e#B?MQ?NQ?OQ!#J,a?QQ?RQ?SQ!#H>~!#H>5>k!#H>Tp!#FW+@1!#<CB6p!szG;{!sz-2!#GSWf0!#G;$@3!#GR/@3!}|%@4!{?$@5!sW%f1!#GF+8p!sA%6!#G67?]!#<A'fDO3S@!#59$!#5?~!#5?9!s+${!#T$%!#Fz7!#k:,!#>n'!~G&!#D?8>wO1Q!#Fu$>>!#WV$1S@8!#Fu>?!#Fu6@O3S@9!#Fu;!sE$:!#Fu'@:!#Fu5A!#Fu$E!$L@%!#mz-!#Fu+BO2S@;O2Q>jO!sJ'!$3Y$2S@<!uY8@;O1S@=!#Fr,@>!#Fr~!#Frs!#F7D!#9s@!#zK1!#F:$!vg$?O3S@@!#F7&@AQ>s!#>qK!uD%!#E}$2!#z[+!t#%!s'$CQ>!&}Z7Q!#Eh~!#EhD@<Q@>!#=f`@?Q5BQ8n!#=fB@!#bp'!#Ee-@;Q4F!$%L~!$%L|@A!#LHI@D!#j7&yQ@C!#Kt5@EQ!$$?~!$$?@!#J#~!#J#~!#J#F@@!#J#$@F!#J#\@G!#J#5@B!#J#E@H!#J#~!#J#B!#GY-@;!#GY1@;Q?vO2S@IO2!/1m$!#GN/@;!#GN$@J!#Fl%@IO2S@K!#9]$!s<+!so%!#GN'@LQ9@Q@JQ@K!sJ3?|O2S@M!#G>$@J!#G>K@IQ@M!#G>b@;Q@;!#G>%@;!#G>'!#F]-Q@L!#FZ~!#FZ~!#FZI@@!#FZS@F!#E^'!#5K+!#Ef[!#;S$N!#Ef0N!#Ef%OO2O2Q!#EK6Q!#E9~!#E9a!#Br'>v!uU&PO2Q>y!|5&!#Ba9P!#E<'6Z!s]$O1!#E9>C!#E96D!$27=DO3S@Q!#E6+Q!#E65Ee!$ic/g04VaS@R!sw/!$_^$!sz$O2S@SQ>7Q5WQ@SQ>9!s/'<!s/'@!s/'DQ54Q@SO1S@T!$UL+S@UO4S@VeQ@Vg04X0S@Wp,2fxQ2Fg04YBS@XQ7[Q5WQ5HQ5I!{z$HO1O3S@YQ5WQ1BQ:eO1g04ZUS@ZQ7|O1!s>-Q@ZQ7~!s9482O1Q54!s9'O1S@[!t_'\Q:rQ=}Q@!+sK$Q!$Yod;O!$Yo?!sE-m!s62q!s62u!s61!$Yo$!sF-!$Yo6;!$YoAS@]Q7D!$Yp$Q2L!+vT%9Q2Ng04[`S@^!+f$0!-15-!$W^$!2aL6@_O1S@`Q5WQ:eQ7K!#\/$!s4%:_!s='v!sF-EO1S@a!s7-FO1S@b!s7-VO1S@c!s7-WO1S@d!s7-XO1S@e!s7'x!t>4|!s/'~!s[,7OO1S@f!s7'!+dN$!sE-QO1S@g!s7-RO1S@h!s7-!{;$i!s7-TO1S@j!tL']!s/'^!s/'Y!sR-!u%$k!s@'[!s/'!vX':!v0':\!s[-]!vj,!v?-7!w:$l!u@-PQ<~O1S@mO1S@n!sP-aO1S@!'`/$eQ82Q54!{o%!y+-p!yI=!s$?S@qQ5Wg04\oS@rg04^;S@sQ7xQ>BQ4F!+hO'4Q5WQ@rQ!sB%1i!sB'!y~%4Q!,>K'@t!sT2vQ3h!+mV&!sp&4Q@r!u4'S@uQ43Q7pO1S@!$jO&!$lx'!$lg'!$lV'!$lE'!$l4'!$k{'!$kj'!$kY'!$kH'!$k7'!$j~'!$jm'!$j\'={Q!$je144Q;@!uC%!s=0!#e6%!sB85!s=9E!s=9F!s=9V!s=9W!s=9X!s=9Y!s=87L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9!v`97!v`97!v`97!v`:Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!$rc@!s$GS@w!sE?Q5WQ>5Q7w!s/'y!s/&>;!s/'?!s/'CQ54Q>5!~l,x!sh'!#@C$>5O2S@yQ!$kO$!s|%7yO!#3K$yO1S@zO3Q@x!sX&!s%%:eQ1EO2S@{Q9JO2S@|Q:eO2S@}Q6<Q!s4$!s/${Q9JQ6<!sV%!+{0$O4!$LD$82!v_%!sYED!sY'7~!sYKH!sY+|!u@&}O1S@~!uz&A0O9SA1Q:0Q5GQ6;g04_GSA2Q56!+/H$2SA3Q6<Q!s9,Q!sU$O4SA!22N%A3g04`VSA5Q2FQ!#Bt%IQ@YQ@\g04a]SA6Q2L!#As$g04boSA7Q1EQ@]O2Q@UO5Q!+0^&8QA4O3dQ5!+Rp$!+,:$LO1SA8O2SA9f4f3!,5&%L!,7|+1]g04cOSA:!$up%;!$upk<!#C#@<!#C#1<!#C#1<!#C#1<!#C#1<!#C#@<!$upOA;g04dZSA<QA1O1SA=f0!'zk%9Q18O1SA>!$So'edSA?f0g04g1SA@g04h?SAAQ:rg04iMSABO2SACQA=O2O2Q>6O3SAD!'{]%1^f2f!y2$E!+-j%=f1O2O3SAF!#NM,F!w`%jVSAG!#JE%:QA;QA1O4!,<d4;!#E6%:Q2NO5SAH!sC'f0!'|s%!uW$k`SAI!uW&JO2O1g04lhSAKQA;!se$g04n5SAL!sJ&MO!-iL$!#MA$O2i2}1RpB012}!,>X-1]Q!yU+<!yUl=!yUA=!yU2=!yU2=!yU2=!yU2=!yUA=!yUQNQ!yH,A>Q!x\+!xS+>!xb%OO3!xS2Q!xN+;QAN!xN:!0f}%4!0f}$SAP!xN5NQ!xA%QAKQAN!sv&!x/3!x&%!,CZR?!tL&>!tL&Q!,C]5Bp+04!xp$@!,C]$>!,Bb>B!,=o0A!,=o%@!,=o&3!,HpH!z91>!z9l?!z9A?!z92?!z92?!z92?!z92?!z9A?!z9QR!z9C@!#3f$!z6<=QAR!z6:!-J#%4!-J#&!z33R!z3/R!ss&!z33!wk0?!wkl@!wkA@!wk2@!wk2@!wk2@!wk2@!wkA@!wkQSQA=f1!wk51^f3!~x%T!wt&A!s5%U!ww>>QAS!ww/AQ!w`+1!w`'S!w`/S!s\&!w`1!~eSC!x{&!32%$SAV!~e6!tn$Ep+04D!~e%B!~e?F!~e1E!~e&D!~eQ!yr+A!yrlB!yrAB!yr2B!yr2B!yr2B!yr2B!yrAB!%:NOA=f3!yo86!y`%W!yo&D!s5%X!yo>A!vg&B!vglC!vgAC!vg2C!vg2C!vg2C!vg2C!vgAC!}[QY!#5\9!-O^%4A!#5\04!|z'Y!|z/!{$$A!|z4!we57!wV%Z!we&E!#7LAB!wb&C!wblD!wbAD!wb2D!wb2D!wb2D!wb2D!wbAD!wbQ[!#5G/V!wK+!+I6&A[!wK/[!vP%!wK0!#5ERG!xd&!3:C$SA\!#5E5Jp+04Ip+04H!#5E$F!#5E>J!#5E0I!#5E%H!#5EQ!y]19!y]%]!y]&G!y]BE!y]&F!y]lG!y]AG!y]2G!y]2G!y]2G!y]2G!y]AG!y]Q^!~A:!-Rd%4E!~A18!yt'^!yt/!}f%!yt2!w'/F!w'&G!w'lH!w'AH!w'2H!w'2H!w'2H!w'2H!w'AH!w'Q_!}b0\!vl+!+S-&A_!vl/_!vP%!vl-!}`SK!x'&!3?Z$SA`!}`6Np+04!sL$L!}`%J!}`?N!}`1M!}`&L!}`R!x~'H!x~&I!x~lJ!x~AJ!x~2J!x~2J!x~2J!x~2J!x~AJ!#@/P!}$8!-U5%4!-U5$SAa!y=+<!y=&!vR%J!vRlK!vRAK!vR2K!vR2K!vR2K!vR2K!vRAK!|RQb!|1/b!vG%!|10!|k%`!vT+=Q1cQ@_O1SAcg04o>SAdQ!s%$!vd%>~g050FSAeQ4Y!{-$SAfO3Q?eQAeQ4FQ@tO2SAgO3Q@=!s9&!sL%h!tD+SAi!$SF+!tO8!w}+K!w}lL!w}AL!w}2L!w}2L!w}2L!w}2L!w}AL!w}QjQ@`!w}+!}A%Q@u!w}3!{m-!#~X&K!{m&k!vn+>QAcQ!x2/KQ>~Q!wz+!wo'!wd,!#>2$ef0O1QAig051CSAlQ1!0H~%9f!1iR&FQ19f2O!,@%$!-4n'Af3f2O2!s/%!#bp%m!sz%!sI,!'|=$!s/$0O2!sc&9f3O1!sA$!tR&SAnQAm!sB&4O1!t$$!sB&g051a!#6=%3f0!0F//!s-%0i2~2b!#6G$~i302b1pB013!z8%gSAoQ!uM4A!&#o$~pB1!sO$1!sO$pf0Q1?Q1_Q1?Q@_!3;X$AqQAc!$9U&_O!&s\&!/7e$Aq!uU$!s1$cO2O3d!+']%9SAr!#BS&!su,Q2|!s2%O2dO3QAcO3SAs!-+|%AcQ1@!x`5!-\c%4!-\c$SAt!x`+@f0!x_0M!x_'SAu!xb<012Jf1QAqf0O6!t<5M!t<&L!#@g0?QAq!t:0L!ysBQAuQ1DQAdf0!sH+!s6'!sP'1D!#;n%R!#3@%vQ12!,}N%UQ1XO2Q10!#<S+V!#<S+Q10f!$xW'MQ2jf!1ep'!s2%!-33152ESAwp!2e9%p+04Xp+04Wf3p+04TQ3hQAfg053hSAx!sM$!sI+!tH$!sS/!vD%!$db%!}i$V!tJ$!s8%!#3'$!s8'g055ASAyQ!#?1$W!sO'AyQ4Q!s801Eg056USAz!s=586SA{!s=59XSA|!s=5;:SA}!s=5<]SA~!s=5>?SB0!s=2!1E]$!sO2?bSB1!s=5AASB2!s=+OEf0Q:!0o8,3hQ3hO3SB3!s7-@O3SB4O2SB5Q1FQ9JQA7Q1CQAfO2SB6Q4YO3g05BdSB7QB3QB4!tf&3hO2O3SB8Q5GQ9J!+#/$B9O4O;Q!3zn'p!xL-!3zt&5C>SB:!xn/!z6$Xf4f3f7Q1iQAgf!%?7bA!%6yH8U!$qq'B;!tAD!,b$8!$wbGm!$M3$B<Q!0\E+1O2SB=!tq+!&=z[6UO2SB>!uh2!s^?!tU%8!&c0&O!0ok?!,\O&1i!$Do$B?!u1$!~P&6U!$d+$B@Q2~QB?Q3H!#g`$!vw,A!sj093!yx'gO2O1SBBO2SBC!sz+!so&C!so+ef1g05D_SBDf7!#?k+3!|}$YQ!2oF&Q1XQ!2pp-!yl+O3f7f0O4!$K;0!&6J$!&Jp&!%W<0VO3SBE!u5%!s+$!-?:%!s+$C!sn6!$K_,!$Sw~!$Sw&;{!$Si\BF!$Si28p!$Sa@BG!%T{7XO4SBH!vC;!s+$Di31!/P,$!td$31Q!%+|0g05F7!%#D&BIeO9!#76&;!x/$!#7H-B!s84H!s84K!s8+OB!#42+!#8y$!xw%6O3Q1!/}}'G!#?l$HO3SBJ!-4RR!-=a$!-9B%B!tI$[f7O3O5!tI-2p+04\!sB$!#Qp$YO3!2ec+!th%]!sJ$!sE%ZO3!2e[+f4p+04^!sJ$!#^C$!3[,'5p+0!%;A$!2j3$4]O3Q3{!s0$!|1/Q3}f6!|1+O2SBL!2nu,4^!2w{$Q45Q49!2nV$Q4;f7!sQ%MO7!sQ,_Q!2v/'!2ub&Q4Bf!+nh$BN!sQ/`Q!2tR%FQ!2st&Q4Hf9!sQ%OO7Q!2s6,4b!2s6JQ4Kf;!sj%P!2rr+5GISBQ!{7$!1Kg2f;O!1F_1f!1gP5!sB1MO!1:n+!t<%!#g$$!s|2!15z2!s;$!11'2!s;$!1+k/!t`%!16|'O2O2SBRQ!u6&!0}22f<!t`'!0sz,!s;$!0sw/!s8%!2Fq5f<!vL%SQ2~!su'!2FnA!sY%!t%'!0lE2!sD%!u4,SBT!26=$f=O1O1SBUQ!wQ,!u;%gf!1fV&SBV!uV1!sA&!1~8'BW!uy'!uO'>!ua4>!ua+SBX!so'Zp+04g!&mR'gO!-AV&!t=%BW!wF,!t['!xi&N!s@2!xD3>!xD7>!xD4>!xD0!vs&4i!uY&!$aB$!ue&!&dj+SBYO!ys3lf!1f|3f!1fy1SBZ!1U{$f@O1Q4nf!&##$B[!wA'!vI'AO!1U{4fB!u\7B!u\7B!u\4B!u\0!}6%O2SB\!#Ir+!sL%!#Ir$!sX,!uc$!$Zc,4_fC!sL+!s2$!0uU&B^!-]W-fD!xn&O1SB_!s@0E!xv'1SB`!#6n,Fp+050fLO3!3r`$!s?'Q1VfG!#aI&51fM!sG'FQ10Q1WQ1VfH!#7q%a!#7~%VQ1WfH!#83+O3i323HM2pB1132i333HM1!s3$3i342NB!s2$4i352NH!s2$5i36:Xwbits_rng!s:$6i379Xwrap!s9+7i383Xf!s3%8i393Xbk!s3$9i3:3Xhd!s3$:i3;6Xflags!s6$;i3<5Xlive!s5$<i3=6!t;%!s6$=i3>5!t7$!s5$>i3?4Mwin!s4$?i3@6Mcode!sS%@i3A5Mwor!tF%Ai3B5Mlen!sD%Bi3C3Msc!s3$Ci3D2HV!s2$Di3E2HX!s2$Ei3F3HRC!s3$Fi3G2HM!s2$GpB112Mi3H5Hmod!t|%Hp+04ZQ1E!s%HAyQ1Bg05GeSBbO1!sE2g05I7SBcQBc!se<!s%%!s8+Bb!s2'!yi&g05JWSBd!3vO$!3{s%O!4$j%K!4-=%G!44J%C!4;@%?!4?>$!4H%$f8f7f6f5!$BJ,VO!#?E&e!#?ERQBd!3y:%!t[hO!#T_,SBfp+05fp+01C!#@?0QBdfW!tFmOVSBgp+05!s'$fO3p+05dO!#A9,QBdfX!tAmOVSBhp+05!s'$!-rr$5eO!#B3,QBd!3x\$!tAiOVSBip+05!s'$h!#C,0QBd!3zh%!t<hOVSBjp+05!s'$!0>K$5h!#D#&5h!#D#1QBdf[!tNmOVSBk!#Dy/l!#Dy,5i!#Dy7QBd!3z1$!tTiOVSBm!tK%n!#EH,5j!#Es7QBdf]!tMmOVSB!,F-$Bp!tK/k!#Fm7QBd!3}[%!tMhOVSBq!tK%r!#Gg05m!#GgMQBdf`f_!thkOVSBs!td%t!#Ha&Q!#H\9QBsO1SBu!#H`-Bu!#H\8Bu!#HX0!sb$!#Ad2Bu!#@Y1Bu!#@U1Bu!#@Q-Bu!#HI3v!#HI:QBdfa!vHmOVSBwO1SBx!#IF3Q!s?%y!#Fg-By!#IF5BxO2SBzQ2~QBx!#I>@Bx!#I::Bx!#I60{!#I6$QBdfb!ugmOVSB|O1SB}O1SB~!#J34QBd!4#3%!t@hOVSC0O1SC!#K0%C!1H/0C!#K+-C3!#K+1Q!sa%4!wG/C4!#K+&C5!u''Zp+062!#K+&62!#K+1C!#GP+!sx&6!#K06C6!zs2C6!zs2C6!zs/C6!#Jx7C!#Jt%C!#Jp/C7O!#Jp3QBdf!w3nOVSC8O1SC9!#Km-C9!#Ki/C:!#Ki$QBdfe!tLmOVSC;O1Q4nQC!#U_$C<!#Ld1QBdff!tBmOVSC=O1SC>!#Ma3QBd!4$k%!t:hOVSC?O1SC@!y63@!y63@!y60@!#NR6CA!#N++C@!#N$$!sP%!y=$B!#NJ-QBdfh!uAmOVSCCO1SCD!tE&D!#OC&CE!#O%-QBdfi!tGmOVSCF!#P=+CG!t:3j!t<mOVO1SC!/0S&SCI!#Gf0k!t:mOVSCJp+06;p!3SI+[O!#R70QBdfl!tDmOVSCK!#S1&6<p!3ST$!tG'5G!#xU'QBdfm!tHmOVSCL!#St,2pB013!s+%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!/6U$M!s2$Hi3I:is_req!#Si$013Ii3J!s:&!#Sn$013Ji3K;is_self_blk!s;$Ki3L6is_wa!s_%Li3M7is_bac!sG%Mi3N7is_sane!s7$Ni3O8is_!#TQ%013Oi3P7is_!#TS$013Pi3Q7is_!#TU$013Qi3R7is_next!s7$Ri3S7is_hav!s|%Si3T8is_ndis!sI%Ti3U!sZ$len!s7$Ui3V!sI$cod!s[%Vi3W;is_dist!uq+Wi3X:!tK%!s:+Xi3Y!sO'!sd+Yi3Z!sO&!s:+Zi3[8is_extra!s8$[i3\9is_offs!-{g$3\i3]9!s_%gth!s9$]i3^!vU$!t@'^i3_!uW$old!s7$_i3`=is_window!wF+`i3a9!s=+!s9$ai3b8is_w!vL+bi3c!s8$!vM+ci3d!s8$siz!s8%di3e!s8$!tQ+ei3f!tQ$ea!tQ%fi3g8is_total!s8$gi3h!x:$he!x]&hi3i7is_dmax!s7$ii3j8is_!#Z|%013ji3k;!x&&dic!tq%ki3l!xr$!z+'li3m!xr$a!x>&mi3n7is_m!w2'n!#Lb^!#Wx4i3o1in0113o0101V113n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X13W13V13U13T13S13R13Q13P13O13N13M13L13K13J13Ip+04TfSp+04Op!$Ce-3mp+034p!0]H330p!0z[&]p+!15e%Up!2BN&Ap+02@p!2RF'f_f^!ud$HQ1!#aW%!4~#$2f3!/Cl%!s:$!/0a$SCM!s6$!#bc'0p!#rj&f8O3i3p2s'!wQ$pQ!$%-+!#qy$Zf6QCMf8Q>BQAhf1!$%+f@?!$%+B!#>9$>BO!0XfL!$%1\@?!$%1$CNQ5BQ!$$~`!$$s$!uW-!sS?!t?%!$$sQ>!%P;$SCO!$$s1>BO2SCPQ2~QCO!$$s3!sg0!$$p+!&&l$CQO2SCR!sw+!sl&R!$$p,3g05L=f8!#Za-f5!$$j,M!$$j+!yP+O3f8f1!$$gNXO3SCS!#}J:!$$g@QBFQ!#~I9ZO4SCT!s};!s+$Dp!#~?$!#}|$10QBJQBK!|F$!#dFJ!|f%]f9O3O5SCU!#}x2!#{o&!}4$O3SCV!#|X,4p!#{w1\O3SCW!#|[,!vt$`!sM$!#L3$X!#|^,6p+04a!sH$!se%_O3SCY!#|a%_!#|a27!#^f,O4SCZ!#{c-!#|a7!0_{$7SC[!sQ,a!#|a89!sQ'\!#|3-!#|a7:!sQ']!#|a/d!#|aN!#xB$!#Z{%SC^!#Z~:!#y}$!#|\/<O!#|\<!#zz'BS!#Qi1!sB&!#tT2<!#tT6<!#tT3<O!#|P3C_!#|P;=O!#|P5=O!#ym2=O!#|P9!2c#+!sr%!#|MB!sV%!s~&!#|M3!-~?$!#Z=+C`!#|M%>O1O1SCa!#|M5?!u8/]!s>2!#XD+b!#XD1!sF$!u[1?O!2{V64!0{;'4i!sq%cO!#XD,b!w@,!tX'O!#|J3?!x>7?!x>7?!x>4?O!#|J;!2c5$!#|J$?O!2{D2O2SCd!t'-lf@O!#|J2@!z_1SCe!#|J%AO1Q4nf!&|0$Cf!#|J2!2_Q6f!2_N6f!2_K6f!2_H3f!2_E8SCg!#TX,\!#{|,!sX+!u]$h!#T~-fD!zR-D!#|J+Ci!#|04!#S3%j!s@0F!xv'1SCk!#6c,Gp+052fNO3fQO3SCl!#RU-ap+053fO!sC'mQ1F!$70$!#|L%I!#t%$Cn!#Aj%oO1Q4;QCnO!$PH$13!#|F$!s2%4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!#}5$!#z=$D!s+$E!s+$F!s+$!#zC%pB213!#{w$Hp+04[!v3$!s%FAyQ1BQ!#z;5Q!#z6XBeQBf!#;fT5hp+01E!#;i$p!wh/h!#tT-p!#w5$SCq!#w1-i!#sc2gO3SCr!#v;-!sD$k!sN$!|@%s!#uE-!s?$l!sI$!sg%jO3SCt!#tO%j!#tO3m!#;n1u!#pd-!#sV8o!#:q&v!sR,l!#r]9q!sR'w!#p<-!#qd:!#o|kf:OV!tH'x!#qa/o!#qaOw!#<h0y!#ph<wO1SCz!#<l-Cz!#<h8Cz!#<d%zO!#<d/Cz!#bV2z!#bV2z!#bV/z!#<T3{!#p[<|O1SC|!#<X1B}!#oZ/}!#<P5C|!#a{%|!#<H@!sN$!#4o%!#<D0C|!#<@0}Q4fQC4O1SC!#nV6C8O1SD0!#<@4D!/Z0,SD!3I]01G!s^&2!uG/D2!#<<564!#mW'4!sq%!#mZ-D!2?{+!sx&4!#<@6D4!wr2D4!wr2D4!wr/D4!#<07D0!#<+$D0!#<$4D5!v5-lQC;O1SD6!#<+-D6!#<$/D7Q4mQC>Q4nQC!-1=$D8!#kc2C?!#;~5QCCO1SD9!uJ39!uJ39!uJ09!#;v6D:!#;P+D!+|Q$!sP&!uK$;!#;n-QCFO1SD<!sL&<!#;n&D=!#;T+C!/s>&SD>!#gw/CJ!#;k+D?!#6e,CKp+06=p!47V$p!44g%D@!#f00CL!#e7'>!#e0%!sQ+A!$L2'!#fZ%n!#e<lOVSDB!#<w$DCO1!#e:~!#e:T!#<g$013H!s+$I!s+$J!s+$K!s+$L!s+$!#ed$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#c-$b!s+$c!s+$!#`}$!#_L$f!s+$g!s+$!#c2$i!s+$j!s+$!#a'$!#aC$m!s+$!#_|q!#_w~!#_wHUfTp+04Pp!#_|-3np+!19O%!#_|5!1[Y$^p!1nc&Vp!2{L&B!#_|1!{N$2f1OH!#V9/CUQCVQCWQCXQCYQCZQC[QC\QC]QC^QC_QC`QCaQCdQCeQCfQCgQChQCiQCjQCkQClQ!#E~+BQ!#Ei$B!#Ei~!#Ei~!#Ei~!#Ei1CpQCqQCrQCsQCtQCuQCvQCwQCxQCyQC{QC}QC~QD5QD7QD8QD:QD;QD=QD>QD?QD@Q!#5<+BQ!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48RH!#48%H!#48~!#48~!#48~!#48}H!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48SK!#48%K!#48~!#48~!#48~!#48}K!#48~!#48~!#48~!#48~!#48~!#48~!#48~!#48VOBf4!2t?$!1NE$!#}70Yf5!%1:'MUSDDp!$/2%!#}7'Zf6O3SDEQAdf9!%9C+;QAhQ!sU-DEf9Q8wQAgg05NoSDFp!%2+,[!sp&p+04WO6!$$d5>mQ>pQ!$%?[?qQ?rQ!$%#I!$+D$8wQBBO2SDG!%$;$DHe!t36!#3Y$!&P2T!$0kV?V!&P2/SDIQ8jO7SDJ!%+r'!s}X2!&eK+61!'JJ$DK!$0~G!s[%DKQ=Y!',1$!/nvSSDL!#7I&!/hd'rQ?\O!&%k$DMQ8sO2SDN!sF&?4!/n\$1!wY$O!#a@$1~QDO!&[8$!/nZ:SDPf0!#o3+!'Rj-JO3SDQ!yo<!tF%6O!'fp$DRQ2~QDGQ>IO2O2eO:!y'6@DQ@E!zk]@GQ@H!zkQ@;QCQO2SDS!zk&T!zko!ywq@?O3SDU!ywOU!yw]!uk&!yW4>!~:$V!yW,V!yWAQ!y9G@;!#hi%S!y6-!#wT%DE!6<5$5PISDWp!%E{%\!#5U,5!s2$f7p+04Ofaf`!#DT%!$sML!%3Z$]!%He%\Q!%]U%5SDX!%3h2!$692DY!%3k2!$692DZ!%3n2!$69,D[!%3q2!$692D\!$697BLO4SD]!$6+:BMO7SD^!$5x:BNO7SD_!$5l:BOO7SD`!$5`S!%34+SDaQBRQBTQ!%-h-!%-V'!%-?$BXQ!$01%!%'g&SDbQBZQB[QB\QB]QB^QB_QB`Q1VfF!#l<%c!$Dq0Gp+05!0H:%5!0H:&fRO3SDd!sM-1p+05!0O0%53!sM0e!#np01WfIQ!$xP+Dfp+05!0G:%5!$FZ$SDg!sc'h!$#<,!sc%!%n},SDip+056!sc&5!tE'SO3SDj!#rv+!s_%K!s_/kO1Q4\fKO1O3i3q4HRC!#KO$qi3r3HM!s3%r!s+$!#Kn%i3s2s!#F>$!%#r$!#Kz~!#KzA!#Kt&\Q!#K,7!s%5!#Ktu!~^N!xR$h!wm&g!~^-!$1p/gp!$,-5Dm!$,--hp!$,-5Dn!$,--!sg$!$,-,Do!$,--!sb$!$,-2Dp!$,-7BlO4SDq!$+x:BnO7SDr!$+k:BpO7SDs!$+^:BrO7SDt!$'[S!$u5+SDuQBvQB{Q!$o?-C!$lu-]QC5Q!#~W%!$kY&SDvQC:QC<QCAQCBQCEQCGQCIQ1VQCJ!|,&w!~c0!#z&%>!x/%6=!x/&p!5-H$SDx!~g26?!sP&>!sP3y!~j3QD!&<3,SDzp+06@!sd&?!sd3{!~k3QBd!5ad%!#zugOVSD|!t]/}p+06!&=m%6@!t]-_O3SD~!%W~&\QBdfp!tXmOVSE!/xT'3q!s+$r!s+$!#Tq'!#43$!$bi~!$biH!s+$!#Tq~!#Tq~!#Tq~!#Tq~!#TqaVfUp+0!%a`$!#Tv'3op!26}/!#Tv0!2Y/$_p!2l9&Wp!3xz&!4$>1@!{P$!uc'J!#DY%DXQDYQDZQD[QD\QD]QD^QD_QD`Q!#@W-!#@+:!#?z$DdQDeQDhQ!#=q+_Q!#=_$_!#=_$pB1!|=$!#=P2!#=J~!#=J~!#=JtDlQDmQDnQDoQDpQDqQDrQDsQDtQ!#9D-!#8q:!#8f$DxQDyQD{Q!#5X+_Q!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_hg!#4_%g!#4_~!#4_~!#4_~!#4_~!#4_2g!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_~!#4_g!$v-Ag05QaSE1!#dNT!%w9$@tO2SE2Q5d!/R@,!/x^$!6rd&E3O2SE!,J9'6!$u2<F!sx%QE3O3Q6j!#Q~$!$th'!$LE+Xg05RESE5!1=r$4fQ1X!s/'G!&'A+\!#Nj,E6O1SE7O1e!#7i~Eg05S`SE8Q1GfKO1Q1GQDkO1SE9O2QE8QE9QE9O2!#8%~!#8%~!#8%~!#8%~!#8%,!wb$!#Uu%E0!y8/:O1SE;QE;O2!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$~!#F$dj!#f+%!14'$O1!2v\$56!#F5~!#F5~!#F5~!#F5~!#F50jp+06A!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7~!#F7d!']N-!%>kC!%<QTg05U5Q1EQ<`O2SE!&?U$!4A^L!-[p,O!41kB4i!#?M$8O!%<6+p!$&n,!sM-L!$%;%Z!#6U%SE=!$ob$E=!$ob%ep+02K!#8+~EQ4l!#W-%l!#W-~!#W-~!#W-~!#W-~!#W-2l!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-~!#W-g!'o/@!+[Y-!3Lp$!+[V1!3JE'!+ZV1!3G%%!$:X'!2}z'!+[S/b!+Xt4!+[P;b!sx212>!+[Mkm!uQ1!s;%n!uQ4!s>%o!uQB!sL$50!uQH!sR+!uQ3!&LR%!#<OZa!#[~T!#[s5!'fX&!1w2%E!0UQ&E?O2SE@!#=''!$Bl&!-9h82O6SEAO8!tdh!t^$!tW,BO2SEC!tW39]O8O!1-N@!+~]1]!#]{,?O3f!7[#%!s<-BO3f!%+V'!wj$!+~g+!%+C+n!x=+SEDQ2~!s8,Q1PQ:uO1SEEO!%/l%!sH3!140&!#?p,!'~D~!'~D4!u}+1Xg05UXSEFO3!uT24]!uT%G!u2+4!3[c+!vT0!sk$W5SEH!sk%!sY3!v#%!vq'!%Fw$X!sF&\O1!s9&E7Q4nQE6!s7$OD!%S62!&Qh$2g05XPSEI!',m%L!6h>%3Q!&jE&8Q3Q!&jE%>eSEJO2SEK!&s:/Z!&s:k[O!&s:?!sE-m!s62q!s62u!s61!%L~$!sF-!&s:6[!&s:Ng05XnSELQ@qQEJ!z=$!'Bc$!|l$MfHQEJO!+sj$@QEMO2SEN!1rr'EKQEM!%bm%!1sQ%Q6!1K+$O1SEO!s<$!'2H&N!wY/O3SEP!1tA$!}>$J!'Hc$6MO1SEQg05Z8!s3&R!1t0,fMQEPO2QEQO3Q!xZ+NQ2}!xC%SO2SET!xC0\!xCl]!xCA]!xC2]!xC2]!xC2]!xC2]!xCA]!'%&O!x>&S!x>,!tc+O1SEUfJQES!xE,UO2!xB,TQEU!v}/O!w~&2B!|Y,2B!|Y-VO2SEW!w<0]!w<l^!w<A^!w<2^!w<2^!w<2^!w<2^!w<A^!w<WV!w<,!uX'O1SEXfKQEV!w;,XO2SEY!w>,WQEX!w>/P!6v1,zO1SEZ!wF,EZ!wF-[O2SE\!wF0^!wFl_!wFA_!wF2_!wF2_!wF2_!wF2_!wFA_!wFW[!{\-T!wF,]fLQE[!wF,]O2SE^!wF,\QE]!wF/Q!wF,<|O1SE_!wF-_!wF-`O2SEa!wF0_!wFl`!wFA`!wF2`!wF2`!wF2`!wF2`!wFA`!wFW`!wF,@mO1SEbfMQE`!w@,bO2SEc!w@,aQEb!w@/R!7@l,vO1SEd!w@-d!w@-eO2SEf!w@0`!w@la!w@Aa!w@2a!w@2a!w@2a!w@2a!w@Aa!w@We!w@,1MO1fNQEe!w=+!0sP&!#89,f!s;+3Q:2g05[FSEgp,1vfSO2SEhQ1]g05\WSE!uy$Q1Uf=p+04cf?O3SEjfSO3SEk!#=7+S!x%&!wy$O3SElO2SEmQ1cg05]iSEn!&e?$O3SEo!,bF$!sb/!y0$pQ!0{Q2fS!0{N$Eq!0{N$Er!sD,2^QEXO3SEs!sX3!tW%Z!tW&tO2!~?$SEu!sO3}O2SEv!0{g$Ew!sD2!#?W'SEx!t09!'1O%EyO2!{/$SEz!sO228O2SE{Q:>O3SE|!sm3pO2SE}!0}X$E~!sb3;O2SF0Q2=O3SF1Q2]O2SF2O2SF3O2SF4O2SF5O2SF6O2SF7O2SF8O2SF9O!27~'^!yh$!7n^%!#Bq%f0!w,$!#B\$SF:p+04SQEpfKQ1bQ5GQ5HQA?!s2$WQA>!7163O3SF;!sB&2C!s/&Et!s/'l!s/'y!s/'PQ54QA>O1SF<O3O3SF=!{3'SF!+IK%O6Q:2QErQF9!u23j!u211l!u2,?p+04OQEqfKQ1j!u2-jQ!t#2sQF8f3!s1$uQF7f!z?$EwQF6!t=3}!t=123!t=,@p+04GQEvfKQ1}!t=-}!t=3xQF5f5!s1$zQF4f1!s1$|QF3!t=2!7\N$!w`->!t=,Ap+04CQE{fKQ28!t=,28!t=3~QF!xa4p!vU2y!t#,Bp+04KQE}fKQ1p!u>-p!t#2!z4$!u$3;!v?2=!t#,Cp+04?QF0fKQ2;!u$-;!t#/!sv2?!sv2@!sv,Dp!'sB$\fKQ2?!sv-?!sv-!-/j7Ehe!v8$kQEo!#3r12dO2SFEQ!1,a'b!#4F$!}53hO2SFFQ!1,[7!#]$$1O3SFG!s^2F!}m$H!#HI+!t,&SFI!t03pO2SFJQ!1,U'!sP+K!sP3tO2SFLQ!1,R'!sP+M!sM0yO2SFNQ!1,L7!u%-OO2SFPO2SFQO2SFR!#363!7Qj$!yS-!vI'!3F_$!wf&p+042QFEfKQ2d!wc-d!y\3GQFR!t03h!t04!w+5!7L_'!t>+3nQFFfKQ2h!t>-h!t>3IQFQf4!s1$KQFP!tI3p!uS5q!uS73fQFJfKQ2!|1-2!|14MQFO!t03t!t05u!t08bQFLfKQ2t!t0-t!|:>y!vT8!xW1!vT6aQFNfKQ2y!t5-y!|Q8!z7,!|0'!#uU%bQ1MO2SFS!|;3!|17Q!sM$!1%N1!{z'Q!sj6!{k&!sA7!{\&!sA-!s>%!{M6!tE-!uP&2O2e!uI64PQEjO1SFT!uDIT!uD?T!uD=T!uD=T!uDFT!uD7Eke!y+'!#CI$!y#2En!&'9$!xn'Q!$}RXefA!'2-6f!sB$!$|;$cO!'2-3g!sJ$!sE%dO!'2-3h!sJ$O!'2-5i!sE$!s_%g!'2-'g!$}83!$|,+h!$}53!sB,i!$}23!sB,j!$}/3!$}+/l!$}+O!$}%G1F!#Is'5!63K'51!xG'!$}B'!#~P>!$}51;fWO3fZO3!$}#2<fX!s?3Q!$|_$=fY!s@'!$pa'!$|<$>fZO3!7j'$!$vS'Dkp+05?f[!%sL'!z--cQEn!$|Q%!&RT,SFU!z6%i3t3HX!$$1$t!s+$!$$7~!$$7gdQ1E!s%H!$|D~!$|DH60p+01M!&{B2gp+061!sF$!${,$n!xX0Bhp+062!sK$!sF%o!x^0Bip+063!sK$!}V1!$|0$64!sF$O!sH'!}W%62!$|,3!|X+63!$|&3!sB,4!$|#3!sB,5!${|3!}W/67!${yO!${vG!}W-6<!%{k'!8:h'!$|7'!$+X>!$|%2Fp!7#J+f!}^46Gp!7#B$!sE4Q!${X$Hp+01e!sF-!}j,}p+06I!s?&p+01g!x80E:p+06J!s?&!'S$%@!}k/QBdfq!$z\lOVSF!''$-FW!~e$!$/5$!&U/$!$/M~!$/M~!$/M~!$/M~!$/M~!$/M~!$/MK^f]p!'RE'p!'^]&7p+03>p!3ij4:p!4DX&g!$/W0Op!5nm4H!{s$!''>+KQEmf0!#GK$g05_GSFXp,1v!#^O'fSO5SFYeQFYp,5CCOREf>p+04df@fTfA!#B`YffB!#B`6!#BA3!#B`0!#BA&p!#C-$!#B`2!#BF&!#B`4j!sE$!s_%!'0g'4h!#B`=i!#B`=j!#B`=k!#B`@m!#B`~05!&{M'52!#B`^!#BG$[!#B`4!#BF$[!#B`5!#BF,!#B`1?f[O3f\!#B`5@f\!ws$!z1%QFUp+05Af]fqO!#:V&!$^:&fM!#7'-ZO1Q1XO3i3u2H!'Bp$u!s+$!#Bp~!#Bpme!#B%8!#B;7!#Bp~!#BpF1p+01N!#Bp7!#BP3!#Bp1!#B-&p!#C?$!#Bp3!#BU&!#Bp55!sF$!sa%3!#Bp'3!#Bp=4!#Bp=5!#Bp=6!#Bp@8!#Bp~06=!#Bp'=!#Bp_!#BQ-g!#Bp4!#BP-g!#Bp5!#BP3!#Bp1!#BP&p+0!8Zh$!#Bp1K!s?&!~'-Wp+06Lp!-nq&=O5Q!$JC$1X!#Au%u!s+$!#A{~!#A{~!#A{~!#A{~!#A{~!#A{~!#A{Q_f^p+0!#z3$!#B$+8p!3zZ&!#B$52lp+02hp+02dp+02`p+02Pp+02L!#B$1fjfi!uu-0OLf^!s2+;!+;0NfW!8f5$Q@_O2SF[fD!'~Q%!+;2/fAp+04gfCO3SF\fD!+;+2F\!+:[F!tfPXQF[f!3mU7fBp+04hfDO3SF]fE!t[4]!t[E!+>KRg!+%g%f!t_7p!#Cg'p!#_N+f!+>H4fC!sK$fEO!+bjM!vIFZQF[f!68`7fD!tj$fFO3SF^fG!vI4^!tW?!tJG[QF[fH!++u03Q!8ln'!t[0Ep+04kfGO3SF_fH!t[4_O3f3!t[9!wvSk!wv&j!wv;np+04mp+04l!wv%j!wv6G!sK$fIO3SF`O3SFa!w|I!vO?]QF[!8]^'!s:&5!vO7F`fJQFaf5!t@3!t'>^QF[fK!t'16Q2Of2!wT5H!u}$fJO3SFbfK!wT4bO3f6f2!tJ/!wLSo!wL&n!wL:52p+051p+05!#_>$4n!wL6Kp!'e0&SFcO3SFd!wLI!v>6`QF[fM!v>18Q2Of4!v>5Jp!'fp&SFefM!v>4eO3f8f4!tV%!t95aQF[!8^G'!s:&9!8uy%1O2f5!x]3cfNQFdf9f5f1O7!w1R53!w1%5!xW%SFf!w466p+055p+054O3SFg!sV%!w75O!sN$fQO3SFhO3SFi!w7H!uv1cQF[fP!uv1;!uv&3O2f7!w85N!ti$fPO3SFjfQ!w84jO3f<f8f4O7g05`hSFk!vBP6!vB&5!zM;9p+058p+057!#Js$5!v<6R!sK$fT!#7kFf=QFk!tiG5!ti&4!vO1?!#6H8!tu,!uM$!tz%4!tz6Q!sK$fS!tz$?!tz9f9!tr$!ti<!4gq%5!+=J$SFl!tl+>Q2Of:!tl8!tg%!uP$O3SFm!sg%!to5P!sN$fR!to$>f:!to/!$1Y$!t^%Ff!tD+=!y[&5O2f!4HG$SFn!|V-!{=&Fif=f9f5!yB$aBSFo!sn2eQF[!8dj&FnQAoQ!+C`02L!$6M%pQA8!#JY%2LO!+C`0Fp!+C`+8O!+C`/Fq!#r8&!su,!+C`%2L!$Ad%8O3SFr!$TW%FpQ!+C`555!&qu$!y02g!+I>154!+I>C012JQArQAs!t?&Aq!t?86QFpp!|5+SFs!tC+h!+Dy055!tB;SFt!tE1FqQFr!+F@&8!tE87!u^%6!u^1i!+E%156!u^HfXQFp!+F:,!u;/QAqQ!tn+f0i3v4Hms1pB213v!x'%QAc!&4\,A8!s3,f1O6g05bOp!%}1$!#6S-!wt%Q!z>1!yP'jQDgO1SFuO2g05cn!#7>3!#6n$vQFh!sg$fR!si,!#ciW!~V&!#ci2!#560!#ci3!#5Z%!sE%6!#ci35:!sJ$!#ci55;!sE$!s_%9!'mR'9!#ci<5:!#ci<5;!#ci<5<!#ci?5>!#ci~05C!#ci'C!#ci^MfiO3fl!#ci4Nfj!s?3!#ci%Ofk!s@'!#ci1PflO3fm!#ci5Qfm!#ci4Rfnp+01CO5!#7\+QF!uT$SfoO3SFwfp!#<m3wO3f[fWfSO7g05eMSFx!8%X$!#=O$TfpO3O1!s9%!#dc%!+cx0!sI'O2i3w5HPOSTpB113w!s+$!#do~!#dor56!#;w&!s%C!#do~!#doIBp!%ux$!#do5C!sF$!#cl$@!#do5D!sK$!sF%A!#do5E!sK$!#do7F!sF$!sa%D!#do'D!#do=E!#do=F!#do=G!#do@I!#do~06N!#do'N!#do_Xp+0!7:I&8!#do4Yp+026!sE6!#do%Zp+027!sF-!#do1[!s?&p!7-8$!#do3\!s?&!#do2]p!7-L&N!#34/!$$z'r!$$|l!++y-p+06^p+02;O3SFyp+02<!#4@3y!#g7$gp!8,^&_O7!$Jn%Bbg05feSFz!#4?-QBd!8_0%!u%hOVSF{!u&1_!tx$O3O1SF|O1Q!tN+F{!sE3}O1SF~O!$?g'!#3,$g05hGSG0Q!se$G0Q!sN$G1O3SG!#ER&92Q4_!s?&3!s1$|O1O2Q92QG3QG3O2SG4O3SG5!$,x$BbQF~!$Zu$G2QG!#?z$!#4D%G1!+Zo'G4O2O4O!#ic$!']b$!#jA~!#jA~!#jA~!#jA~!#jA~!#jA~!#jAV50fop+0!+a}$!#dn+Ip!4F:/Np!4MI/=p+039p!%6'&1p!'_e/\p!5n['f{fz!v?-Af0OMg05ikSG6p,1v!$Q|$54!$R-&!s01p+052!#K;+2!+jR'G7!&V|1!stMG7!&WA$!sYM!tI&I!+hE$kGSG8!s`1!sG$O3!%8;L5!7:b$!%8;05!7:F$!%8;35!+Pu%!%8;@5<!%8;L5!3QX2!%8;m5GO!%8;45HO!%8;75IO!%8;FJ!%8;MJ!uQ6!+_SA!%Lc?!2p[$c!'eIA!tc$;SG9Q1EQ2~f0f!%4u&;SG:f0!yB&HO!2x,'!s+$!/:+~!/:+4G;!z`1!-7r$WQ!/I`545O3!s\$!&WwB!y@0!-/{$9Q?:!/Dz647!1{L/!&X4B>IQ93QB!-|d$G<Q3iO2eQB!4#c&3sQ>IO2SG=Q2~QG<!t8+O2SG>O2SG?!#D^%2!-H6-!sY$@!sY&3IO2O2!sM,!$uO'!sM%A!sM'A!sM%!sq%!$_h254!tB%B!-xk$!sY%GB!#EQ$O!6ErC!-r'[!&Xk'!&Z-A8!{#0!{%CQ1!#b]$!&`$$X!uG%?Yf0!|c&!6Ee$!w2+!3$:&G!-9d&1dQ6?!-qC$GD!vf&EQG>O2eQG?eO3O=Q!zF3!&fr+!'iH343O3SGF!zIH!&g/9!'iH645O4SGG!zLHDHeg05lbSGH!z9,8wO2SGIQ!&aU$!z9,!yd/!z3+!sS%J!sS&!z3%SGK!z66!sP%L!sP'!z6/GB!-[N$!sA%!yv'SGMO2QB7QGKQGM!z&v!#5V$!/I:'!z&BpQ5B!-XA-!z&Jf0Q@3!uR%@4Q<1!z&1!ve&O1SG!0rL%SGOQGKeO3!ye=!&el$!yP\!&el$!y8KTeQ!y3/!&aO,!y0B!sP-!y,'P!y,6!sM/!y&2!sA-!y&,Q!y&&PQGQ!y&|!-Sf'!sSA!-H}$!y&YN!y&&O!y&0Q!xu'QGP!xr&g05m<SGRp,1vQFuQFup!#f;$O5eQ!s=&2jQ4PQF!y`$!s3'hO1!#CD%!sQ$f0O<O=!$lU&pB013wi3x4Hms!#N$$xf1!6SO$1!,4F$10!6XL1!s+$0!sL'!6T1$!sL%12d!sL11!sLH2!sL?212H!zB$ui3y3Q!3\V$3yi3z3Q29!s3$zi3{3Q!3]<$3{i3|3Q!3][$3|i3}2Q!s?%}i3~3Q3!s3%~!s+-t!s+$q!s+$r!s+$2!s+$3i405Hput'pB214!sx%p!s+$si412r!s>%1i422M!te$42i432M!se$43i442M!t=$44!$$]RQ!$$]%P!#y69!,1l$Sp+04R!$$]$P!#uI4!&/U+T!#V8/4SQAv!$27He!ue$!#ni%i454__rc!uI$!#T,$vi464HinvpB0146!yQ+1!yQ9i474Hfr1!sT$7!sTE83HR!sS%8!sSE92!sR&9!yfCi4:4Hsok!u?$:i4;3Hfb!s3$;i4<3Hv!s3%<i4=5Hpins!s5$=i4>4Hsc!sk$4>i4?3Hs!v'%?!s~$M!xTS!#~d%4!#~d:!485%!#E-$!xT$5Q!48:2Q!45O$2!48;79!48;-8!48;-!48p$SGSO3!48<@9!yQ18QGSO3SGT!48<Te!s/$K!s+$L!s+$M!s+$Np+03mf0p!4Vh'f3f4O:i4@2R!xL$4@f0O1Q4IQ72O1g05nO!u~$xQ!4Af$m!uC&UO1SGVQ5Ig05nkSGWQ!-L?$!s:$O3!s4'UQ>6O!%UH$oDp-0QGW!%Zc$g05off0f!u''!u$%dg060D!sc&!tB+!'rb%GXO1SGY!t-0X!t-$f0O7i4A5lemma!u<$Ag061:QGU!#kh+]!s}'y!zr%!s`$!4So+2f1O3O1SGZ!#PF%!s@+1f0!4QH$!se'!,Eo$>6O3!sQ%SG[QGZ!sF,!,FZ$!sF,g061[!tC%!,E[8!ux/!t}&G[pB1!s;$112d!wx%n!7A?%!#3%$!09M$!tB$5IQGV!%U1$!-M:%H!|-S!$+>%43!|-;7!|T$p!#O2%!sP$!|-,f3!{x67!{x/6!{x/5p+042O2SG\!{zC7!$YW,G]!sp%!s\%!{zS!s-$J!#eB%!#\V$nQ3iO2Q1MO3SG^f!'oF+p!4J8&3!s93!'i:&!s;0!4@t+!s=+4!6pO%G_p+03kQG_!3O`%!4H`$5j!4?JV8!#3#07!vm&!&2\%!4AS85!4Gz-!3Y#%1SG`O!%aa,74!#YD$7!/Zh&!{c$OO!'mv&35f4!vI,!{}&5!s3$!z^$=pB114!0N0$KSGa!s/$L!#v\&012O!4D&P!xW'!yD&!uU?4!uU%7:O3Q7<Q4IQ78!u-+7!+[|%7=!tT$!s+$4!0Go$!#5r0+041!|r%lf7f8f4f2O!'+2$!7@h0!xG&!xs44!4MW/!sU01!sU7!+0:,!s;,!v|%f0!s80!sb+!yT&!%CY&!yYR!4J[&!vp%8!vp?7!vp%!y8$!x97SG!+1;&!t[+!{O$c!t]KGTO5SGd!tI0!36?$35!sz+3iO2SGe!v@%!zf'G!0@T%Ge!zf-Gc!x^+Ge!x^%!4dF$G!$cV%!4d3'3n!4cV3!4g<&!uQ$HSGfQ1a!3bl$!4cY$mQGc!#_b$2!#Gi&!y\@3!#7P%f9f:f6f4!y\1!xF-Q!xF2!7lB%!vz,Q!vz/gQ!vN<Q!vN/h!vN2!0BY%Gh!vN/g!vN,h!vN0hQ!uv7g!uvk!6yH=I!sF=!4iq%=!u1$^O1SGieQGi!3R:&!3OD&0!%VQ%1!%VQk2O!%VQ?!sE-m!s62q!s62u!s61!$[D$!sF-!%VQ6!sE,!#:I$o!#6~$!4MU'!s$=!,a\0GjO3SGkQ7IQ>6Q7JQ7q!-Y,+SGlQ!3R\2tQ7wQ>?O2SGm!s:07uQ7|Q6SQ6PO3SGnO2SGoQ85O3SGpO3SGqO3SGrf!#Ap+Q88QGj!4Dj'Gj!4Dj-O1!3UU,0QGjQGl!3WZ+GkQ7}QGq!3WU+0!4'<;`!|R&!#^5+|!&%^M!,Dk$GsQ5rQ!35u$!&$X19!#mj4SGt!&%U5:!/[K5Gu!&%X;:!#mp4SGv!#pFT[Q8\Q8!{c$?!~e&w!t=%!s9$O2Q5x!tM'5p+04A!sL&xO2SGy!uN1z!&&G/E!v:%{!&&J2F!#q584G!vI7|!/^n5H!vI7}!/^n;H!vI7~Q!4,I~!4,I;97Q!4+c0Q99Q9;Q9?Q!3}BCGsQGtQGuQ!xV\GwQGz!3fU/!wv/!wF$SH0!wv3!#v,94!#v,5SH1!wv6!#v05SH2!wv0!4CP/!sF$3Q9_Q!3w'6!/]z~!/]zA!s+$!3emM!%eu$!3vS,2!#9Vk3!#9V@3!#9V13!#9V13!#9V13!#9V13!#9V@3!#9V040!#9VYH!0;G%H5!3vm-!3g%8H4!3v\'!yZ$!3g%00QGj!3vV/GkQGmQGp!|c~!|c/G{QG|QG}QG~p-!$a_$!'YSWj!'QfB!4H8K!/^2&!'Q-S!s+$!4Go,!4GE2>!'P{>!s+$Pf0Q!4Fa:d!2y4~!2y4@Q!4D,-G!3~$%H6!0E%$H7!s?-xO2SH8!4D00H8!up%1~QH6!/l_$H9O2!zD5Gm!zD1oQ8!/L=%!86;04!6E^$2~!s5,!86;,!16M'3O1!}K,!sV&!}Z+!#M?&!s\%!#Ir$!6{Q%44O!0q$&!6FF$!#Mt&!|j+!6`H&45!$EF&4!64'$!s|+!2X,%!sw&6!tN'1!3S:&!6BT$;9!s;'!sj$!$2m$1]Q;vQ39O2Q3cQ3gQ3!7IC+!7Ya$4!893+!s5'Q!0jJ+!#9x-A!sO+!s5'!7HA']Q!0Ud$!#4u$@O!6IA9!si&!1h#'AO1Q>N!sO7B!sO1BO!9k=3!vS&!+X-'!s5+!wT2]QGyQ31QGx!sh'3EQ3MQ3UQ3\Q3rQGDQ?\!#Ei,@!+j<7!#EE-!7AO$!&G}1!0U~4!s>%!0U~5!#EN5P!&G}M!0Ux5!#63/!#6#4!#6E/!#EH3U!#9,$2!#EE&U!#EE4W!vZ&!u<0!#6\[!#6Q8DI!#6QI9!'`Y&!4Y5&O7SH:!'b@_!0S%%!'i9'!,u:$SO2SH;O3SH<!'bKM!sf,PO2SH=!'bV`1NQDM!wR$~f!9rk$Q8rO2O2SH>!#6H%>]!#8`$!t~%?!#6%&f2!tP$!#8r;f!4O&+!/zY+@!#C]&i4B7__sat6!tj$4Bi4C!s7&6!s7$Ci4D!s7&7!s7$Di4E!s7&8!s7$Ei4F!s7&9!s7$Fi4G!s7%7!#rs$Gi4H!s7&!#xG$Hi4I!s7&!#xd$Ii4J!s7&!#y%$Ji4K!s7&!vY$4Ki4L!s7&!tx%Li4M!s7&!tx%Mi4N!s7&!tx%Ni4O!s7&!tx%Oi4P!s7&!tx%P!vy&!4\%$!vE+!w$%@!#:''!s?,!xY$A!'f3%SHBeQHBei4Q3CfZpB014Qi4R3CP!#qV$Ri4S3CI!s3%Si4T2CS!s2$Ti4U3CZP!s3$U!xw$Ki4V4Hput!s:$Vi4W7Rhold64!s7$Wi4X5R!,-J&4Xi4Y5R!,,?&4!$LE$!$Ns%i4Z5CTOT!tE%Zi4[6Cflush!s6$[i4\3CWB!s3$\i4]3Csp!s3$]i4^4Rl!-<x$4^i4_4Rpt!s4%_i4`4Rhv!s4%`i4a4Rnx!s4%ai4b3Rpl!s3$bi4c3Rn!t:%ci4d4Ro!uJ&di4e4Xmsg!s4$ep+01cfvp+01Kf~p!9lM&Op+01Gp+01Cp!6gH&jp!6n>&hp!9fs'!$US%7f6p!6gk/lp!%QC&`OHQHBe!xR&!#?Y/|O2SHC!xW$!#?Y+C!|W%!#?N9o!#?N/!4>D10!4>D;d!#X@%!s@+!4>$C!#GKuQ!4=g~!4=g;!4=V79rQ9tQ!4;\C!#T,vH0QH1QH2QH3Q9wQ!4993?O!499~!499o!#RJ&H5!499DH4!499>!{C$!499-Gk!49970!499/\Q!48~B!tp/J!tpE!48~=!tp%3O4eQ!48y$Gk!48y-O6!47H+!sQ$!#d7$GlQGrO3O4SHDeQHDQ!48q11QH4O!48q<Go!s/'!#e0'}!t$,!48z3O3SHE!48|01QH4QHEO4SHFeQHFQ!48w13!&<D$HGQ!48o63!&<G$HH!&<G$HI!sG6pO2SHJ!&:=$HK!sG6}O2SHL!&<-$HM!sG528O2SHN!&;E$HO!sG6dO2SHPQ!&,w'4!%t1$SHQ!sS6hO2SHRQ!&,B7!6l+$!sa$S!sa6lO2SHTQ!&1K'!t6+U!sS6!un$VQ!&,/'!sS+W!sS6tO2SHXQ!&+R'!sS+Y!sS6yO2SHZQ!&'~7!u8-[!sa6CO2SH\Q!5N5&4!#rE%H]!sY%^!0}d$H_O2SH`O2SHaO2SH!xp$cO2SH!w0$eO2SHfO2SHgO2SHh!482$eQ:2QHIQHhp+03a!s4$KQHgp+03]!s4$MQHfp+03Y!s4$OQHep+03U!s4$QQHdp+03D!s4$SQHcp+03@!s4$UQHbp+03<!s4$WQHap+038!s4$YQH`p+034!s4$[QH_p+033!s4$^Q3nf7!482GHGQ!&I}-3!#_zk4O!#_z?!sE-m!s62q!s62u!s61!#UF$!sF-!#_z6!sE,H]!#_pUi!48B5H!44`&Hi!48B5HJ!sD,!48:4HL!sD-!47}3HN!sD-!47u3!~>%!sD&!47m3!~/%!sD&!47X3HT!sD-!47P3!}[%!sD&!47H3!}L%!sD&!47@3!}=%!sD&!47'3H\!vJ-!47'EHjeQHjeQ:dQHi!zF%:rO3SHkeQHkQ:2Q!4/2$!4-n$!4-R$!4-675O1O2SHlQ31!s8,!4%5$HmO2SHn!sa$!4,Y6!sa&oQ!4,Y'!sa,pO2SHq!s[1!#[i+SHrQ3!#[{,!s[&sO2SHt!s[1q!s[-u!#YO+!s[$@O2SHvO2SHw!s[1u!s[-x!#Z~+5!#Z~%SHyO2SHz!s[0!|4%!s[&{Q!4,L'!tm,|O2SH}!v,$!4+w6!sa&~Q!4+w'!sa+I0O2SI!wE1!#6T$!-Bo%I2O2SI3Q31QI2!uO%I4O2SI5!#6e$I6O2SI7O2SI8O2SI9O2SI:O2SI;O2SI<O2SI=O2SI>O2SI?O2SI!sj$A!4,2L!4ZU_!#Z4,B!uH&!5>r%!s9$!#Z74D!sL&C!#r`1ID!4`_/;jQ!3}c6!1nE~!1nE`!vdeIBQ!u{3rQ!3y_&!1,h1F!3yN~!3yNIIAQ!3yNI!v:x!,N{8D!y7~!y7~!y7Z<0Q!3s<9D!3s<~!3s<II@Q!3s<I!y7~!3s<2E!y7~!y7~!y7[7Q!3p\9E!3p\~!3p\II?Q!3p\I!v:x!2[<&!3n_0@!y7~!y7~!y7[<Q!3l16!u{~!u{C!y4%HnQI>!s/$lQHmp+01R!v<~!v<:!$[;$!s%;Q1E!s%B!2+E$<CQ<DO3SIE!$n:+!2+&-!s+4<{f7!2'w,4!s2,SIFf;!2'{1;Q<LO4SIGO4!sB+!2+J$!s\,H!3Ht4!sd&2!s<1_Q1Ef;O2SIIf;!sh/Jf6!s5,!t8-!tZ4JO4SIK!sc/O4O4SIL!#vcB!'sNW!%Ji$4Q2bO1O2SIMQ!8K[-O6SIN!-fl+!tFm<g!t64!2Qcw!,nj$IM!t6&SI!2}D$SIQ!t<}!vr&=!3Hz+IR!2{C$IS!tDD!#ycD!3Hf%=O2SIT!2}6+1!'AV2!t0W!vM&!3o\K!vB9<U!2}A$I!3oN~!w'%<!w'-VQ<_O7SIW!u,[!2~E>!s@;i!t{A=1!']D1O!3lC~!3lC%1m!v4-XQ!2~e]!tAM;!tA-YQ!3##/!tAn!3k_-24!tA-!3sV;FO6SI!30n-!3j|'I\!26L&SI]!26Yy!3$g%i4f5__x1!$v;$!11K$!'Kb&B!2LvPSI^!#<Cb1FQ1E!;}T$!+'o+SI!:~k%f2!s?3`!#Yp'f<O2SIaf=O2SIbQ1]QIaf?O2SIc!sc%Q1~f<f4O2f9!$9y&!sS%d!sS$d!27^&IdfE!s0$fGQ1]fHQ1]fIQ31f!'e?$SI!'/L$!sR$!28P$!sl$ff!0JN%IffM!$8#';k!sD%gfOO2Q31f<!#\%%h!#Xn-!s+ASIi!sMD!$Aa0!28wF!3%T,4f!$B?$!s+$!2N|SSIjf!3kOBK!$<K%SIk!#`F+I!#`F&IlQ31!#\0%F!#\0%m!s-&nQIm!sV-!#_h$IO1!t#-!21cN!t1%!#d@$IO1fGfIfMp+01Fp!:a^&jp+!:<'$!76C$Cp!2Ot/FO!+o^-!#Mp~!#Mp:8QI=!s/$!3kxE!#T%~!3kx1B!#Mp~!#Mp~!#MpV!#5=c!s%$!2P#1=9!3F?0MO2!2sC&!48''z!2s;%O3O!2PP%Io!sn&Io!$@K&!sC%!#KTG!#J2$<O2f=!#J/-p!#K^-!sA/f=!#KK&zf3Q!3Es$!#KCM=!t73qf=!3Gf%!t$+!sf'!s637QII!#w^'!#K5A!#J7D!#II[IP!#Do%r!sgZ=2!#D:%s!tP[RQ<bO7SIt!#@Uv!2vA$!4:N'!#MAAOQ!3Hgv=0O!3Hg0SIu!t$C!2w@D!#GM:VQ<eO7SIv!sg[ZQ<iO7SIw!y$[?!wpX!0r6'=4O!2WT0SIx!t:<5Q=@!#Ia_IXQI!3O{\IY!#G4:GO6SIy!t#]!#H5;HO!39B-!2WU&SIzO8!s$7!#H3vpB014fi4g5__x12!s5$gi4h!s5$3!s5$h!sP$!#HHY!#:-h!#H2$<!#H22{Q!#H5->O2SI|!2{d&!s:%;O2SI}!2XQ&!s:%?O2SI~!2X[+f>!sZ$2~f?f:O!$\H-!s@%f;O3SJ!33L%f@O2SJ1Q1]QI~fHO2SJ!#H&$~fJO2SJ3Q1]fL!#HP&~f:!t&$34O2SJ4!sO&M!#Hu2?O2SJ5fO!s:%J5fQ!#Hu-?O2fS!#Hr$>!2ZG9SJ6!#I+L!#H{~114g!s+$h!s>$!2q,fY!2q&%IkQIlQ!$\o'I!$\o/SJ7Q!#H`2!$&,$I!$`{'I!$;R'!#Ht:K!#HtJ!#E4%!#Hs$fN!#Hu'!s0$Vp!;/n&!#Hz+B!#Hz2!#EE$!#i^~!#i^@qQI!$9j$oQHpp+01J!#F&~!#F&x!#iP?!#i%$!#DL'!#hq/IG!#DLEIJ!#gt0!si+IKf;Q=!3e1%SJ8!#Cy~!#Cy&!#ePD!#dThc!#@p'!4PE'!#@md!#cXD!#b\~!#b\S<Y!3ul0J9!#?|1!#^B&SJ:!#=5~!#=5+!s2$!#^9ZJ;!|vd_QI`QIbQ!#]G-4f<!#]G%!#[K~!#[KeJ<f!3'L9!#9H$!#Zg3m!#8qgj!#Zg8!#8kG!#Zg~!#ZgEHtQI;!s/$rQHs!u1$!#8k~!#8kV!#{NM!3Ko+x!3vq+SJ=!sE&J=!#WC7!#7}~!#7}N!#MC:P!3GW^IR!2};H!#9#D=0!#vJ'!#9#K!#7=:U!2~:^IV!2~:0!tJR!#8{?!#Rz;!#8h3!u&RX!#rQ^IY!#RL_ZQ!#R1/!3sv8!#:u~!#:u`i4i5__p!#r{%iSJ>!#37e!#;/'1]QI}!#PX&Id!#PN$!#;@&=f5O2f!6uC%Id!3@0&Id!3@0%!#qO&1]fJQ!#qJ-IffL!s0+N!s0&gfPO2Q!#q+N!#<\~!#<\b!sh$iSJ?!#<b@!#Nl5!#NXim!#<e/!#NY,V!#<bA!#<P$!#<b~!#<b@wQI:!s/$uQHv!$?=~!$?=B!$WX&IO!3sS0!%F>%!sD,p!-\{$!u<$!$?\~!$?\~!$?\P=EQ!3pn3!6eI$!v30D!$?l~!$?lGzQI9!s/$xQHy!yc~!ycCIl!yS,!}@$!yE~!yE~!yE[HQ!3n=3!yE&!v3~!v3O!yE&}QI!$n1${QH|!#Ia~!#IaP!#=DA!#I6$=JQ=K!#yLK<L!$D?-!#yB/:!s20!$ERK<{!s`2!#[y,SJ@!4AD'=:f:Q=;!#xt~!#xtKWO7SJA!#J[][O7SJB!sgZ!#w^E!3oN,!#LTE<!#\p~!#\pBIX!#K?^IYQ<e!#I;^!4@50g!#I9~!#I94!#I3NSJC!#HgZFQ1Ef9!#r[1JD!#r[%I}f<O2SJE!s3&>O2SJF!#pM$f;f4O2f@O2QIa!sF$a!$;S'a!$;S%!#q:%!sj$GfG!#q:%GfI!#q:-!sD$HfKO2QI}!#Hs~!#HsH!#HmNSJI!#H[/bQIkQ!%Rt'!#pU0!#^NT!#H^A!t3+!#^E1N!#^E5!#H\-M!z_$!$6p~!$6p~!$6pm!#;MKTQ=U!#;MN7!#;MT!#:l-;f:!#oj'!#:l~!#:l&!#:MD!#:-[<!43~EB!#]u+!#6n,!#ln-!#6b~!#6bJ!s+$!$&W&!#Xf%J!yvc!#6g$JEQJF!3qh$2~f4f9!#W{'afBO2SJK!s3&!#X\$fF!$K,,31f<!3r71JG!4M&&JG!#Xc&JHfN!$$u$;Q!4M,e!#6e~!#6e5!s+$!#XT1L!#XT=!%c7'!$$9/!#7%8!#X`^!#7$?!#X^=P!z}$!$J'~!$J'@KQI7Q!3roI!$J'~!3ro1C!$J'~!$J'~!$J'q!#3;A!#:3%VQ=W!#:3N:!#:3;=L!4h$,<z!$m>-!#:@2=:!#:3~!#:3r!4e1D!4dju!$+9H<TO!3s2e!3s#$!3e%+<b!#pCb!#MH^Y!4fW^IZ!$fU0!53Y6!#>H~!#>HRSJM!#>6jQI}!4d;&I}!4d;-!$@6%6f;O!3s[2;!3s$$!$@:0;O2SJN!#M~'N!#M~0;O2fK!#>C$:!53{`!#>=~!#>=;SJOf!3t&6!$,@8!$`w_!#:2%!#=l1!$`l=!#Mi~!#Mi?!#=g$I1QI6Q:2QH~QI0p+01V!$>p~!$>p~55O1Q!$~XD!$=N~!$=NtIT!$zq:!$q^~!$:BjPQ!$7M1!$kr,!$7M9e!}=h{!#H+8bp!<Kk&!$k6~!$k6`I5Q!2Pd$I3QI4!#s+~!#s+BnQImfM!#yA~!#yA~!#yAeImO2SJQ!u}~!u}G!3{@OQ!3{;'4!%aHk5O!%aH?!sE-m!s62q!s62u!s61!%X$+!%aH=!sE,I!&B:UJR!3{K$J!$Ya$QJS!3v@9JR!3{K$JT!sO&T!sO>eO2SJU!sO&U!sO>fO2SJV!sO&VQ!3{K8JR!3{K$JW!sO&W!3wc9JR!3{K$JX!sO&X!tI>iO2SJY!sO&Y!sx>jO2SJZ!sO&Z!sO>kO2SJ[!sO&[Q!3{K8JR!3{K$J\!sO&\!3{K9JR!3{K$J!4$,%J]!tI>nO2SJ!4$,%J^!ul>oO2SJ!4$,%J_!sx>pO2SJ!4$,%J`!uC'!3{FAJaeQJaeQ=lQJRQ!2'O$!25'~!25';!2+l+pQ;@O4SJb!2+oASJ!{m$deQJdQ>0Q!3xD'!7Ey~!7Ey~!7Ey6!tz&5p+043!&NLX!3x^$JeeQJ!2fc$!3s?&5!vN&!7&+~!7&+~!7&+6!vN/4!&QtYJfQ>7O4SJgQ!3vf-5QJfQ!3vf'Gn!3xX$JhO4SJi!sP>>?!sP&jO4SJk!sP5><O4SJl!t;A5IO4SJmO4SJn!si6!|@$o!%iJ$J!~h$qO2SJrO2SJs!%hz$>JQ!3wSO!0|g$Jt!&En2!/~}$!&En4>O!&[~4Ju!&Eq5?!&[~5Jv!&Et/;!&[~2Jw!#AHY!%jZ$!%j4%J!%jJ%!s9$!%jZ$JQ!u#1y!7FQ/!'Q/8!6R9~!6R9BSJz!x2BJtQJuQJvQ!vR\JxQ!u~3\Q!3q29HO4SJ{!tj$!#Dx~!#Dx=!#;M&!&<b$Jf!&UV$J|!%:x$J}O2SJ~!sJ$~QJ|!3q2/Q>c!sW$!3q,+Q>!2X^,!|i%!3pZ%!s1%!2X$3JgeQ:2QJiQJsQ!3pZ'H@O2SK0Q2~QH!&jx%K1!w~~!w~:!#Vj%!1<sU!3pZXH;O3SK!%HF'K3!1=+HSK4!tx&!3pZ06SO2SK5O2SK!2`74PSK7f!%hM3!58A~!58AASK8!xP~!xP=!xS\!6\',!#ZYH!&Q1&!3Ae+K9!1BVN!t{,<8!}G%f!&LX$!|0&:!xS5!#dG$f!%k$6GO4SK;!t:$!#4$~!#4$O|O2SK<!zw&=!&Ig'K<!u],O2SK>!#4$&GnO!3pT4Jh!2eC-!#43$g!sB-SK?!#4A'K?!#4A5i!#4A$kQJrQ:2Q>iQ?b!#9'~!#9':!'^l7!&#J~!&#JBSK@!}Y~!}Yv!1L{,?i!1LQOKA!||-3Q?l!|j;SKBf!%{$6FO4SK!'\2$!|m~!|mQxO2SKD!/GQ$KE!|m,D!36/-SKF!|m'>?!|m7jO3SKG!|p<!sE$H!|p,H!|p6k!|p%lQJq!|p${Q!3WH75Q!3ys/KI!34iC!}>w?3Q!3v06!5R~~!5R~B!3v0$KIQ?6!30k+5!3tk%!#F`~!#F`;?9Q?:Q!#FH~!#FH@Q!3oZ$!3o&$Kf1Q!3k4F!3/R_!#M5,!/Ug%KJ!#M5+G!&8i4I!sL&K!#OK1KL!34X5!s%%!#5H3!$0[-!$WM2!s6&3!sL1~!$0Q-!$0]0!$0_$!s6'SKM!#6MB?!$SeC!%u|]5!4M@$2SKN!%tl2K!%tl}KN!#Bk'!5I#;5O6O7SK!#x2+?W!#veWP!xK0?ZQ1O!$RG+KR!#7Y'f4O2f5O2SKS!s:'dQ1df3!7>8,KTf!'P/$f4Q1~QKTQ!3iO3!$&?BP!$lu$!z\%K!z\&!&t'$SKVQKUQ!3i{/fLfRO!~9%!~?~!~?;!s+$!3'c>!#Q[-!3irC5Q1cQJ}O1Q!3i]:!#:t$!3i],!3iO-!sC$!3iA&!s1%!#;'4l!#;'$nQJpQ!3IJ$K0QK1!$/m'!'C<$2SKW!tl8H@O1SKX!#;F-Y!#;F~!#;F:!#B[[!83I,!}U:K3QK9!3HCQ!831$K6QK:!&vC5PQ!82g~!82g@Q:2QKWQKYQ!-DaC!#4E>H;Q5BQH!0p2+!v99QKW!3H-45QH@Q4YQ!#SQ~!#SQ~!#SQHK2!/hb$KZQ!1o%[K[!#ST4QK5!44-EK\Q!#S=~!#S=@Q!41Q-H@!3Cl1H@!41G$K]O2!3Cl$J!3Cl-H@!3Cl$K^!sY$DQK]O2SK_!#4@$!s<+!so%!415'K`Q9@QK^QK_!sJ3?HO2SKa!3Cl$K^!3ClKK]QKa!3ClbH@QH@!+L}%H@!40A7QK`!#D0~!{n$KJQ!#CGM!#BBD!#@XVK!/jn$!$7x+!|R@1Q5nQKZ!$]}4!t`:!#B\D!#AP,!u5:!3d7H9!tc,!#B>e!#Ap%~f0!#\?%bf!#q0$!3Eb$Kb!#Rg%!/f#$KRQ!#BL$6q!#B3&f3Q3@!#B2U!#Ar'!#_U&!#Ar~!#ArdK>!s+$!#?l8K=!3F<+P!'&e$1!#Ag=Gn!3F<5Jm!#_w=mO3SKd!#V,+d!#B$5n!#B$$o!$:f%!4'w$!3fS45Q!4'd/Ke!#V,~!#V,<jQ!4#t6F!#V,~!#V,D?dQKeQ!3~Y-5!3~Y%!#`b~!#`b:!0&]%!#^^~!#^^@!3X|%!3y%$If1Q!3uEF!#8{~!#8{X!3t0-!#7ce@2!#6ue@5!#6J:H!#6J^!|Z'!#6J~!#6JeF!#4I:1cQKEO1Q!3sf:!#5m$!3sf,!3sX-!sC$!3sJ&!s1%!#5|4o!3U:0O4Q!3U7'!sf$!3T`%!3U+&Jh!s/'jQ!3U51Jm!s8'@Q!3U,-O3SKfO4SKgeQKgQ!3U&-62<SKhQ7WQ!3U&$>6!{5$!3U&$KiQ!3T-$JcQKfp+047Q!$5Dd!5A1~!5A1H!$5D-5!$5DKSKj!3TH56Q2NQ!3TC2!8CD-!:^[-4Q6!>cJ$!s$6SKkO1SK!3P>'!3TRA!3TJ'!3TB'!3T:'!3T2'!3T&O!3Sz+KQ7PO1SKm!s@'!3Su&!3Sm'!3Se'!3S]F!3SUO:bQ!3RI[KnQ!3Q{4:YO4!s=-|Q6S!9@<0!wo2!s%'6`!wk9o!#A~$!3R]4!85G%!3RX,KpQ!3RP~!3RPDJbQ!3I@PGnQ!3I72;!sA7!3II/Kq!ss,!3I@1Gn!vJ&!s=1>?O4Q@z!s[$KqQA0O9SKrQHEQ5GQ!3Fy3!s@$O4SKsO2Q1FQA3Q!3Ft$!#4f%IQ!#4V$!3Fo'JcQ!3Fj$KjO2QKf!3Fj/Ks!3Fj%!3FW<!3,/+!5@W~!5@W~!5@W6!#5K-6!$CiYKtQA<QKrO1SKu!392,!#;|$A?f0QA@QACQKuO2!3F@&KvQ!'2r$!39O':!2zJA7QKtQKr!2mT6!=1t%47!,?j0!39O&KtQAI!to&wO2!2ef$Kt!sX%AL!s@&xO!39_0pB!3Ep>!5C9~!5C9~!5C96!xs/7!xs[yQ!xk0!xN5;!xNB8QKy!xN:9!xN&8!xN:yQ!xF-y!ss&!x>9!+HDGAP!+H,5?p+04>p+04!=/:$4;!+Gx5?!+Gx->!+Gx-=!w4%!2x~L!z/2!3SP~!3SP~!3SP6!z//9!z/[z!z/4!3RQ3!ys,:QKz!ys/!3R25Kz!y\/z!s\&!y\3!wZ0!3QU~!3QU~!3QU6!wZ/:!wZ[{QKu!3Eo,!~c,TQ!3QcAK{!we0!3QI+!3EZ&K{!we/{!s\&!we1!+SYR!=2F%4!=2F$SK|!~U6Cp+!3QF&!~U%?!~U6C!~U/B!~U/!y>$>!~UN!3Q7~!3Q7~!3Q7?!ys/<!ysYQKu!3Ep,!yp,WQ!3LLA!vl%!3P8~!3P8~!3P86!vl/=!}a[}!|~0!3OZ+!3E^&K}!|~/}!vj%!|~3!wS3!3EU&B!#>&A?!w\&@!w\lA!w\AA!w\2A!w\2A!w\2A!w\2A!w\AA!w\2>!w\[~!w\/K|!w\+!3Eo&K~!w\/~!vj%!w\0!#5ZR!=9c%4!=9c$SL0!#5Z5Gp+!3T;&!#5Z$C!#5Z5G!#5Z-F!#5Z-Ep!'M5$O!3EkM!yj,]Q!3Pt?!3L8~!3L8~!3L8>!s6%Gx!yWUL1!~50!3LH+!3ER&L1!yW-L1!v`%!yW1!v|/C!v|&D!v|lE!v|AE!v|2E!v|2E!v|2E!v|2E!v|A!sE,!}_%B!}_ZL2!w-/L0!w-+!3El&L2!w-/2!vj%!w--!}]S!=>?%4!-+]$SL3!}]6Kp!3PS'!}]%G!}]6K!}]/J!}]/Ip+04F!}]O!3Om~!3Om~!3OmF!s6%IC!#@7Ur!3Ku6!3E^0!3O2~!3O2~!3O26!tz&!|^$E!|^[4!|=/4p!yc$!|=0!|w%3!vn+=Q1cQKkO1SL5!39r/GQ>~Q!3En$ImO2O3QKX!s6&KoO2SL6!3E~-1xO2SL7!t7+SL8!3Ek1!tB3!x2+H!x2lI!x2AI!x22I!x22I!x22I!x22I!x2A!sE,Im!x$V9QKl!x$+9!wH%Kp!x$3!#4y,I!#4y%!-941>Q!x72H!x7,!ys%!$S`$!xA'!x6'!x'-!#>c$!3F2$L8!,~Y4K!?Z6%L:QL!,x/&KkO!,~Y0L:!,~Y'L5O!,~Y/L;!#?{%!su-!,~Y%Kk!,~Y$L!yZ$<!,{y%L5Q!,{y'!3LK,!3By2J!u`,KKO2SL=!uY>0!3C%$L:!,{m,!3RN,?QL:!t'0I!ve3H!veCQ6eQ9gQL=Q9g!t/'!3Jh+A!t/3KQ>~f0!st<i4j1!+8t$jf0!tW%!z4%2SL>g063^!zC&!uD,!vH-!t;3!vI$L>!u2=!#:j$!yw$JO2Q1!#;1&O!#;1%1!#;N%QQ4dO2SL?Q10!t&&N!vH+!si$!v@$!3El&!t<'!3F4,!tD$1DfXQ!$e4'2jf!+OD$!3EA$5O!+Kv1!3E<0!3FI$!14F$RQ3h!tJ,QO2SL@Q!3ED+!sQ%p!,:J&!s['p!wE$!-$8&!sE$!tM$!/ul%Z!s80!3E?'U!s8/Q!s801EQ!3E:$!s80{!s84|!s84}!s84~!s83!3Dy$!s8/!+TC$!sJ01!s842!s8+!3Do&!3DH1L@O2Q4YO3QB8Q!3Cw6!w/'O3f3O3g0657!wN/!3I<$f7f4Q6|f0f1O9!sf1Wf6f7!sc%Q!3DW0Xf7f8f6f4Q1iQL7f0QB;Q!3?F:L7O2O1SLAO2SLB!3?F1LB!2=T,2QBDf4!#9A+!3?A$X!2=U+4d!3?A0!tV$O3f4!3?>PU!$9~/!2=RhW!,ZSI!3<M4X!zV/B!s84H!s84K!s8+!3<M/6!v'&3O3Q!1?:07f8f9O3SLCQAdf6!~4+8wQL7!sR/LCf6QH@QL6Q!1?20!-U%$f9!zR%!1?21SQ8VQK4Q!%&'6W!w1J!$96/!sw%[QK\!$}L7Y!,^^OH@!zI-6O2O1O2SL!%74%LEe!uB61!$:%7!+U[D!+T_a!17y$!+TFOH<Q5mO!+T;_!+Sy'?4Q!+So+QH!;c:$!+SpOp!8|:3!17y9!+P}&LD!1>1?!1Ev$!3IxZ!$B?%!3GBBpB!1Ev0!#4V$!'KH%LG!1>16DLQ!1A0<H!uwA!1@z$LF!1:j4LCf4O3g066U!}%$!#=P%!+2d$EQAz!#=i%!s?%SLHO1!#:T%YO!+36,EQA{Q!sC%{!sC7|!sC&|!sC7}!sC&}!sC3AyQ4M!sC%!#<<$!sC3Q!sC&Q!s}7~!s}&~!sC6B0!sC%!#;m$!sC31!sC&1!sC72!sC&2!sC-!s@$4k!s@%6|!#to&!s$1!vt6Z!vt&I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt5I!vt+Z!vt2I!vt<!#ZyR!<ag%4!<ag:!%hy$^p!1B0,!#Zv-f=f>f?O!$#=K!x\1\!x\$!xY+\!xY4!sM%]!y'&J!xf+]!xf5J!xf+]!xf5J!xf+]!xf5J!xf+]!xf5J!xf+]!xf5J!xf+]!xf5J!xf+]!xf5J!xf+]!xf5J!xf+]!xf2J!xf=!vU5^!vU&K!vU+^!vU5K!vU+^!vU5K!vU+^!vU5K!vU+^!vU5K!vU+^!vU5K!vU+^!vU5K!vU+^!vU5K!vU+^!vU5K!vU+^!vU2K!vU:!|;S!<as%4!<as:4cp+04bp+04!<as$4_!|;0AfBfC!|;S!x='`!|;+!s5%!x:4!sM%a!xd&L!xG+a!xG5L!xG+a!xG5L!xG+a!xG5L!xG+a!xG5L!xG+a!xG5L!xG+a!xG5L!xG+a!xG5L!xG+a!xG2L!xG;!v65b!v6&M!v6+b!v65M!v6+b!v65M!v6+b!v65M!v6+b!v65M!v6+b!v65M!v6+b!v65M!v6+b!v65M!v6+b!v62M!v68!{US!<ao%4!<ao:!/9o%p!/UV,!{U0EfFfG!{US!wv'd!{U+!ws$d!ws4!sM%e!xE&N!x$+e!x$5N!x$+e!x$5N!x$+e!x$5N!x$+e!x$5N!x$+e!x$5N!x$+e!x$5N!x$+e!x$2N!x$9!uo5f!uo&O!uo+f!uo5O!uo+f!uo5O!uo+f!uo5O!uo+f!uo5O!uo+f!uo5O!uo+f!uo5O!uo+f!uo2O!uo6!zoS!<as%4!<as:!->4-!zo%g!zo0IfJfK!zoS!wW'h!zo+!wT$h!wT4!sM%i!w~&P!wa+i!wa5P!wa+i!wa5P!wa+i!wa5P!wa+i!wa5P!wa+i!wa5P!wa+i!wa2P!wa7!uP5j!uP&Q!uP+j!uP5Q!uP+j!uP5Q!uP+j!uP5Q!uP+j!uP5Q!uP+j!uP5Q!uP+j!uP2Q!uP4!z1S!<b0%4!<b0:4op!-~7'!z1%k!z10MfNfO!z1O!w8/l!z1'!w5%l!w54!sM%m!w_&R!wB+m!wB5R!wB+m!wB5R!wB+m!wB5R!wB+m!wB5R!wB+m!wB2R!wB5!u15n!u1&S!u1+n!u15S!u1+n!u15S!u1+n!u15S!u1+n!u15S!u1+n!u12S!u12!yKR5!<bb%4!<bb:53p!/$6'!yK%o!yK0QfR!-v]%!yKN!vq&50!yK+Qp!0Pn%!vn1!sM%1!w@&T!v{'!/hm$!v{1T!v{'!sC41!sC&1!sC72!sC&2!sC-!v{+T!v{3!tj52!tj&U!tj+2!tj5U!tj+2!tj5U!tj+2!tj5U!tj+2!tj2U!tj0!xeHFl!xN0!-z4'!x=-UfVfW!#9mR!v&'4!#9m'!v#$4!v#4!sM%5!vQ&V!v4+5!v45V!v4+5!v45V!v4+5!v42V!v41!tK5!,wD$SLW!tK+6!tK5W!tK+6!tK5W!tK+6!tK2W!tK-!}>S!$_a%5!>jW:!-se%p!-sc$!sP%!x#/YfZf[!x#R!v3+8!x#'!v0%8!v04!sM%!;=/$SLX!v=+9!v=5X!v=+9!v=2X!v=/!t+5:!t+&Y!t++:!t+5Y!t++:!t+2Y!t++!wAS!4}]%5!>e\:5?p+05>p+05!$]H$5!$]H/f]f^f_!wAS!ul'<!wA+!ui$<!ui4!sM%=!v;&Z!uv+=!uv2Z!uv,!se5!$_$$SL[!se+>!se2[!se&!v[S!$UQ%5!>`q:5Cp+05Bp+05!$UN$5!$UN/fafbfcO3SL\!v^Q!uP'@!v^+!uM$@!uM1!sJ%A!sJ'!uW$!1~T'!ti/!tV%p!/#s%!7BM$H!#}3&\p!-{3%!#}E'_!s84g!s8-!%KoA!1F;\!$6c$]Q5dQ!1EvL1x!1EvB4dQ!1Eq,4d!1Eq-!uM$!$+Q%^O1SL_O1e!uk&E8QL_QL_!~/$!u~&j!xX%1O2!%1l/1!&iL&5]!s/-^O3!&iW-!%L@C!#vB:e!#v\W5!:rE$!>J3Ic!0kv,!=|p&SL!+LT-!%C5B!t-@!1+?%c!t[L!+My0!#x-AQ1EQ73!}w$~Q4i!%C9+!&yO$!#ws-!/3L$Ap+05=O2!#tg4!sk+!1+k'!sS%>!$'Z$!7Ch%La!1+m&!,CG%6|Q1!%Dl'!v^%f!=v{+xO!$mo&!>;5xL`Q!4Hl+cO2SLb!w/HLb!s^-x!8>C+!10PB!,^z&2c!$4r%c!uZ&!3Em+!sN06!2|}%6|!sN&e!#4l+!$d5$!>9F$!|t'l!#3t+!%<L@!-iq-!,tz$!-iq1!-g[$!-iq4!,t72!-iq8I!-iqM!,q92!-iqW!%m6+5N!$GI$2!%m3%5NO!%m325P!$=8%!u<1!-jQ,T!v11!s;%U!v14!s>%V!v1B!sL%W!-jQMW!v15!%Y7%!{k[a!|&V!#9F$!0{<3!0zy[!sw&!0z\m1x!0z\61x!0z\O!w3$SLcQ!0z:'W!0wS'Q1]Q!s@3!0zT~!0zTP4dQ!0zO55D!uG%d!u,,DO!0zO74dQ!0zJ&!sT3!0zJ54d!sF&CO!0zJ&L_Q4nQL^O!0zJ0L\O2g0684f!3M~1~Q1UfbfcfdO3SLeO1SLf!$<b+!$<_%Lef_f[O4!;{q&f_!%MR%1GQLf!<XS$!/C>$F!-8[$5!@`Z$!4O5S!2=<$!/<3'G!#:T%F!-=q3!/Cn0G!sK$!#F2$DO!/Cn3H!sJ$!sE%EO!/Cn3I!sJ$O!/Cn5J!sE$!s_%H!/Cn'H!v`0!/Cn0I!/Cn=J!/Cn=K!/Cn@M!/Cn~05R!'F=&5RO1!#O\%!/Cn@!wG,!tn$[f|O3fyO!/7r-Gf|f}!s<3!4Cj$4dO2f}f~!sD'!25q,fI!sD%~p+01@O3fz!ww/Q1VfJ!sG$!sE$p+01A!x#$!zU%|!zU,1Vf!$a,$!z\%!|k'!s@%L!s@'3i4k3C8'pB114!4BT$!/Bt=!/Bn~!/BnL!#OF$!s%F!/Bnv!~>&6M!~>XQBg!~?06R!2:?%Q!~?<!/CD%R!sL$!}@$6OO!/CD4S!sK$!sF%PO!/CD4T!sK$O!/CD6U!sF$!sa%S!/CD'S!~C1!/CD/T!/CD=U!/CD=V!/CD@X!/CD~06!=j['6]!~C+!/CD@!/C>,Jp+06fp+02!5<V$2E!~40CK!sA$p!?&j+!sF1!3=E$!}n&!0:|$J!sN-!~^-QDB!sN+Jp!>A;+F!~e2QD|!sN+!tK$L!~f,!tZ$!~i/QE0!~j,!#Hf$!s>%FV!s>'2pB0!~a$!/>B@!/><~!/><~!/><~!/><~!/><~!/><~!/><0?p!#g<0p!/]2%4Xp!<Gn&^p!<LU4Lp!7xz&Dp!<}c&0p!,rX/jp!,s7%1Kp+01J!/I?'1f0OL!#;>-fcO1O!-TH'Gfd!#8e$!#<#$b!|<%f0!<@r'1Q4df0!#Cw'a!|]&4dO5Q!@dm'fefffgO3fbf^O4Q3xfbO1!1%|+zQEJO2SLg!$mZ-5E!$mZj5FO!$mZ>!sE/m!s62q!s62u!s61!#AL$!sF-!$mZ5!sE-!#Qx$C!%7KYELQKn!1@H+EMfv!1@@$!1@5,Lg!1@5-!1?}1|Q!1?o3EQQ!1?]0{!1?]6|QESO2SLh!wf0!$wNk5H!wfAH!wf2H!wf2H!wf2H!wf2H!wfAH!wf2E!wfa!1?p2!/?N$SLifx!1?p-Li!1-],LhQLi!w8/}QEVO2SLj!w80!$vTk5I!w8AI!w82I!w82I!w82I!w82I!w8AI!w82F!w8a!1?l&EXfy!1?^$!1?S,Lj!1?S1~QE[O2SLk!vy0!5Igk5J!vyAJ!vy2J!vy2J!vy2J!vy2J!vyAJ!vy2G!vya!1?G&E]fz!1?9$!1?-,Lk!1?-0p+01@QE`O2SLl!v|0!5J9k5K!v|AK!v|2K!v|2K!v|2K!v|2K!v|AK!v|2H!v|a!1>}&Ebf{!1>u$!1>j,Ll!1>j0p+01A!14J+6CO1SLm!1>m+Lm!1>m+LnO2SLo!wJ0!5I^k5!5I^@5!5I^15!5I^15!5I^15!5I^15!5I^@!sE-!wJ%I!wJ`Ln!#7U+!,{$35!90~$1SLpf|QLnO!#7c'p!#7c-oQLpO3!-kZ-fj!w;%1!5kfk5M!w;AM!w;2M!w;2M!w;2M!w;2M!w;A!sE$!w$C!%-{1qO3SLrQ7{!%rz0SL!<5v%Q!<9t%69HQ@nQ7rQE_O1SLtO4SLu!sJ'{!6Jq'!%x</!%x90!;<N+SLv!%sC,LwQ!6G=/!:n]3!s/&4Q!=R$%!s$4SLxO1SLyO4SLzQ!<2W+L{O3SL|!-2+$fj!#Ft'Q1xf!0/@&35Q4!;fQ$!;iS&?v!#SM$O2!-2I<fkQ!-_\01!%HMk5N!y[AN!y[2N!y[2N!y[2N!y[2N!y[AN!y[V}Q7xO!33;$O1!&9j$!-5G7L}!,~B$!-5G4fjQLqQL!<6[,LrQLuQL{Q!&PM_!#y8$E_O2SL~!#yI+@!,K<+!#yG;2~QE_!sP$!#y2'2!x^$LqQLt!-s6$LqQ@nO2!u=3u!u=1!zQ+g06::fjQ1~Q1MQLwO2SM0QE_QLxf7!#|nw!&`d$L~!#|cH~Q!9<$'3Q!#|cMM!w$$Q31QE_!s`%!4G,,!#Z?$~Q29Q92Q2>!sR$O!$-8+L!4jy+Lxg06;WQE_O1O3d!}5CM0!z+=Lx!y|1!}~FL}!-xK+!wc$!{2CLy!{2?z!-=P+Lr!-=P&!-;n$!sH%!#6:$LsQL|O3O4SM1eQM1!-=G-fkQL}O!-=;&L!;Nt&!#6v'L!;N}1SM2!-<{+!sc$QM2O4SM3eQM3Q!-<x01D!-<x$M4Q:4O3SM5!#uO&!sG-jO2SM6!-<{$M7!sG52CO2SM8!1RQ$M9!sG5EtO2SM:!1RI$M;!t16}O2SM<!-=D$M=!sh6PO2SM>!1RR$M?!sG6yO2SM@!1RJ$MA!ts68O2SMB!->-$MC!tR6pO2SMD!-?9$ME!sh6dO2SM!;Mi$ep+05!A2=$3SMG!sS6hO2SMHQ!->O6!s_$2!sa%I!sa5F;O2SMJ!#QM+!t6+K!t66!u+$!1=Q$q!sS0M!sS6!wN$NQ!->O&!sS,O!sS6!vp$P!#BM8!u8&SM!wV$R!vl6_!#Fh$!%EA$MSO2SMTQ!sU%U!'DC$MVO2SMWO2SMXO2SMYO2SMZO2SM[O2SM\O2SM]O2SM^O2SM_O2SM`O2SMaO2SM!zs$cO!1J</5N!1VL$F:p+05@QM4f{!1V68!1U{=MSQ!1UZ,MdO2O2SMeO2O6QM5eQ:2QM7QMc!tG3jO2QF?p+05<QM6f{!1UK2!sp'f!sp%7!sp%9QMb!0I`$M;QMa!1J8$M=QM`!t-3}O2QF@p+054QM<f{!1U<2!t-'g!t-%!7UK$M?QM_f7!s1$AQM^!1Ve$MCQM]!t-228O2QFAp+050QMBf{!1U,2!t-'h!t-%C!t-%EQM\!tx3pO2QFBp+058QMDf{!1Tv2!sp'!#YM$ME!sp%GQM[!tb3!1OQ95P!zu%!#^Z$p+04_QMFf{!1OQ2!t7'j!t7%G!t7%IQMZ!t73!1OXE!tC$2!tE1[QMHf{!1OX2!tE'k!tE%I!tE%KQMYf6!s1$MQMX!tP3!1O_9!ua5SQMLf{!1O_2!tB'l!tB%M!tB%OQMW!t73!1Of9!t75OQMNf{!1Of2!t7'm!t7%O!t7%RQMV!t73!1OvE!vr7NQMPf{!1Ov2!tE'n!tE%R!tE%UQ3nf2!'f8AO!-Ha/M4!#Sq-1!%fPk5OO!#I#?!sE-m!s62q!s62u!s61!#I#$!sF-!#I#6!sE$!#I#PMo!-HV5M6!v=&Mo!-HV5M8!sD-|!sD4:!sD-~!sD4<!sD,!-Ht4M>!sb-r!2&D$Mp!sL4@!sL,@n!sD4B!t0-!-I`3MD!sD-!-Jb3MF!sD-!-I~3MH!sD-!-I~3MJ!sD-!-I~3ML!sD-!-I~3MN!sD-!-I~3MP!sD-bO2O1SMq!sG0TQ!s7$!'e%@!|I%reQMreQ:dQMo!{a%5WQ:fQ!;Y['!;YJ42B!6e=%!s=1EZ!6f/':fQ!;YM43QQMp!s]6_Q@n!s],!;Yj&!;ZO'!;Yb'!;YQ4!$%s&!;YV,!;YE'!;Y4'!;X{4LmQ:bO4Q!;Xs<!s$'SMsO3SMteQMtQ!-M$K!#4n$SM!-K3$!s8'!,l;$MvO2SMwQ!-M$9!sa'!-K9$j!sa1yO2SM!-K90!#3<$!s[&{Q!-M$&!s[-|O2SM}!s[1q!s[-!-K3$!s8'!-JW$N0O2SN!uP2!#8]'2SN2Q!,k`&5!?:W&SN3O2SN!'uh0!#4S$!s[&5Q!-M$&!tm,N6O2SN7Q!-M$9!sa'8Q3!#8j,!sa&9O2SN:!#Dc$N;O2SN<O2SN=O2SN>O2SN?O2SN!uF$AO2SNBO2SNCO2SNDO2SNE!;RSW!$Jg$SN!<b]2!$Jg$!$N25!$J,2000SN!<b]55X!'bK5N!<b];5XO!$K,3SNI!$N;_!8QJ$SN!'<K+5]!$N>4_!$N>5SNK!$NA/c!vC%L!$ND2dO!$ND8e!vC7M!$NG5f!vC7N!$NJ;f!vC7O!-Oz94aO!+&N~!+&N^NFQNGQNHQ!xP\NJQNKQNLQNMQNNQNO!-Oz<4a!-Oz~!-OzINEQ!-OzI!v:x!%aH74_!y7~!y7~!y7Z!-Oz;4_!-Oz~!-OzINDQ!-OzI!y7~!%cN14`!y7~!y7~!y7[!-Oz:4`!-Oz~!-OzINCQ!-OzI!v:x!-Oz74[!y7~!y7~!y7[!-Oz7!u{~!u{D!y4%MwQNB!s/$uQMvp+02m!v<~!v<;I^Q!-4}D5f!-4}&NP!#HC+!?'r&SNQQ!'Pf&5a!#CE%R!s-&SQNR!sV-!#Ge$dO1!t#-!+HmQ5a!#L=%d!s5$!0h,$ep!1Ot&ap!0\z&Ep+03Jp!3|S&^p!%`7&`!#?F$!xb%!~|~!~|B8QNAQ!-5-I!#95~!-5-04]!~|~!~|~!~|Y!+V5=!'?C0!s%@!:T>8RO2!s71QO2Q<@O3!,\[&NT!s`&N!9oJ,!+jvKII!-4V/!-4nG!s`&q!:Ss%O!,oUEp!-4_><F!#cJ%!'FdXKP!#~-@KNQ!-0|P!+Z:g!-5>C!-4wD!-4XD!-2>f!-1wD!-1XuIx!-0^%!t$+!-,n~!-,n8!s+$!/K5$!-,\~!-,\J]QIaQ2~f<!9u'%I{Q!'f\$I|f@O2Q!,%{%~fDO2QJ0QJ1QJ2Q!-+B,J4!-+'$Q!-'6~!-'6~!-'6E!:w^&NPQNQQ!-'6&5!?D|0SNUQNS!sA%1GO1!#>{1m!s0+j!#?,>K!#?,J!#;<+1A!#?141j!#?6'1p!0u,&!#?6+]!#?62!#;Y$!#D~~!#D~@zQN@!s/$xQMyp+02e!#?;~!#?;9J;Q!,vX<!xj%!#DB3m!x;hj!#DBA!x2H!#DB~!#DBEM}QN?!s/${QM|!u1$!x2~!x2<>Q!,f$<!x2&U!x55!}Jim!x5<!}F3!x5>!w{%!x5~!x5AN1QN>!x5$~QN!#UO~!#UOC!#pd&!?S51!#iz$O2!sD,p+02!#\#~!#\#~!#\#X!,f45!v5%!v31_!#U~~!#U~FN4QN=!s/$2QN3!yc~!ycCNQ!yS,!}@$!yE~!yE~!yE[!,f44!yE'!v3~!v3O!yE&7QN<!s/$5QN6!#94~!#94:CQ!,VY3NPQ!,VY&5!#Cx0!#>OT!#97A!t3+!#>F92i!#>F5!#92-!,Vb~!,Vb^!wrxJQ!,KT<!w{%!wS-Z!{Z,!w|6!#>4^!w{I!#>/=!,K]~!,K]HN;Q!,K]I!#`Z~!,K]04^!#7I~!#7I~!#7IWJMQ!,<W9!#K?8!#hQ_!w+,!#K47!#hF=!,<`~!,<`EN:!'vV%N8QN9p+031!wr~!wr<!,7A>!#P69e!x#h{!#3q@!#mR$A!#mR~!#mRa!$J1>!$9t/!,1A&1!%42lPO!$J$?!sE-m!s62q!s62u!s61!$<A+!$J$=!sE$!$J$PNV!,16$N!,/B%NW!,+'9NV!,16$N!,/B%NX!sO>eO2SN!,/B%NY!sO>fO2SN!,/B%NZ!,169NV!,16$N!,/B%N[!,,N9NV!,16$N!,/B%N\!tI>iO2SN!,/B%N]!sx>jO2SN!,/B%N^!sO>kO2SN!$i~%N_!,169NV!,16$N!,/B%N`!,169NV!,16$N!%k_%Na!tI>nO2SN!:0I%Nb!ul>oO2SN!:0I%N!:0I'!$Jb>SNdeQNdeQ=lQNVQ!'k>~!'k>;!,0I>SN!z+$feQNf!,0G-1!'6Jk5Q!~4AQ!~42Q!~42Q!~42Q!~42Q!~4AQ!~4T!,02$NgeQNgQ!,02&fo!v6&!%=hlR!v6AR!v62R!v62R!v62R!v62R!v6AR!v6TSNhQJjO4SN!,/H+foQNhQ!:#W/!%$X%Lw!%#w04Q!%$D/NjO3SNk!,/t$NlO4SNm!|W$Q!+oKI!$K7-!%iY$Nn!$K72X!$K79Y!$Gr6o!$K75Z!$Gr6p!$K7;Z!$Gr6q!#@dY!$K7$!$Ji$SN!uO&!s9$!$K7-NR!u>3s!$K,/e!v9%t!$K,2f!$K,9g!v97u!$K,5h!v97v!$K,;h!v97w!1SK:!#[C~!#[CanQNoQNpQ!xF\NrQNsQNtQNuQNvQNwQKAQ!+qn8!$K,~!$K,E!#;D'!$}w$Nh!+qk$Nx!0^s0Nx!+qh-eQ>cQNh!+qe/!+qW&!#34$!+qF&!s1%!+3A3N!+{8$!~m$Q!,0S'M0O2SN!,,$$!{_%j!tA&SNz!%-ca!,-v-A!%'G%LwO2O3!%-cBNy!%'/+!xo-!t]`!tW2NjO2!,'01!t]=z!43}6!x89!%'1&SN{!uc%!x=+{!vz,!x=,Nk!+v|5Nl!+Gr&!xH%!+Go'NlO3SN|!xV+N|!xV6m!+8q&!+8i$!si%!+8T1Nl!+8B%SN}O4SN~eQN~!+8:,Q@XQ7OQ!8e~/Q@ZQ:Y!#;5%!8ey,rg06<lQ4!CiC$1Q!8ee$SO0QMsQNeQN}p!&:\$!#=pcSO!#=p?!sE-m!s62q!s62u!s61!#=p$!sF-!#=p6!sE$!#=pBSO1!+8F'g06>>SO!DG/%QO2O2SO3fp!+8S6!+8M1!s+$4@O1!s$5SO4O1SO5Q5!+7#&!+8Iu7rQ1Q!tX$6!tB%6!t1+!+8[4!tZ+!+8S~!+8S>!s/2!8du'!8de'!8d]'MpQ!8d]3!s$YSO7Q!+7h%Q7!#K+'!#KG~!#KG4!+7V>Q!+7B1NkQ!+70,Q@z!s5'Q!8WLD!#EQ'O4!%91$LyO!8X+FxQ1i!sY':YO4Q!8W|%9SO8QM!'>,$!+7g2!s@$O4SO9O!+7g0!#4@$!8W]$O0QA6QO2!#3h%!+7g$!#iY$}!+7g/O9!8WS2O2O1O2!+7tC1!%Z3lT!#4d@T!#4d1T!#4d1T!#4d1T!#4d1T!#4d@TO!#KVSO:QA<QO8O1SO;!+7_<AQMsQABO2QO;O2!+7g&O<!$xX%!+2?&1K!'s;=fqQO:QO8!+2<51IQO3fq!'VK0!+'[&O:QAI!tq&=O2O1QAKQO:fqQAL!s=&>O!+7^M1!%[llU!x]AU!x]2U!x]2U!x]2U!x]2U!x]AU!x]V?Q!xU0!x05L!x0?rQO?!x0:JQO3fr!x0:?Q!x$-?frQ!wx:!&UXRW!&UX%V!&UX:!ve$Yp+05!6{n$5V!&UX/xfyfzO!+74X1L!y]lW!y]AW!y]2W!y]2W!y]2W!y]2W!y]AW!y]V@!y]CN!y]?tQO@!y]:LQO3ft!y]:@!y]/@ft!y]5!wg0M!wglX!wgAX!wg2X!wg2X!wg2X!wg2X!wgAX!wgVAQO;!+7+,!wg,!8Ul%1O!wg?uQOA!wg:MQO3fu!wg1!+7F&OA!wg/Afu!wg3!~>S[!~>&Z!~>;^p+05]p+05!7ib$5Z!~>0|!&='$!+6uQ1O!yOlZ!yOAZ!yO2Z!yO2Z!yO2Z!yO2Z!yOAZ!yOTQO;!+6`,!yL,!8UI%1R!yL?x!v]&P!v]l!4C<@5!4C<15!4C<15!4C<15!4C<15!4C<@!sE%!}-RB!|E:PQO3fx!|E1!%CS&OB!|E/Bfx!|E4!wU3!+6b%1S!wU?y!wU&Q!wUl\!wUA\!wU2\!wU2\!wU2\!wU2\!wUA\!wUVC!wU:QQO3fy!wU1!+6^&OC!wU/Cfy!wU1!#4rR_!#4r%^!#4r:bp+05ap+05!5j&$5^!#4r-p!$Wa&Bp!7_@%!+6>K!yF,!8Tz%1U!yF?|!yF&T!yFl!4@8@5!4@815!4@815!4@815!4@815!4@8@!sE%!yFRD!yF:TQO3f|!yF1!%Jm&OD!yF/Df|!yF2!w#+}!w#&U!w#l!4?q@5!4?q15!4?q15!4?q15!4?q15!4?q@!sE%!w#RE!w#:UQO3f}!w#1!+6F&OE!w#/Ef}!w#/!}ESc!}E&b!}E;fp+05!$47%!}E$b!}E3Ep!-Ct&!'HeL!+5~&1@!xs&W!xslb!xsAb!xs2b!xs2b!xs2b!xs2b!xsAb!xsT!xp:X!&Rl$1!8j21!+62/1X!vTlc!vTAc!vT2c!vT2c!vT2c!vT2c!vTAc!vTTSOF!{l/!yb$A!{o1!vp3Y!vp&!8v]%OG!vs+=Q1cQ!#h&$H!sH,O3SOI!+5P1!s[3!wP+Y!wPld!wPAd!wP2d!wP2d!wP2d!wP2d!wPAd!wPVJQO5!wP+J!v_%!+x0'!wU<Z!wU&C!{G1>Q!wJ%!s=%O!+4o/OI!+4o4!$>^$3SOKQO!'+U&O!DH{+!+4d$OK!+4o'OH!+4o0!&M\%@!su/!+4o%O4!&7A$OHO3SOM!%dB%OHQ!31j51\!uE&!3Nf$SON!uH+@f0!s?,O!+4]+OK!8P`71[!sp&D!v71?QOK!s=,O3Q!3>1Qi!#88%h!#88:!5yr$p!5yp$!sP%!#881!tN$Lp!3~U%!#88CSOOf@!3>4I!'Sk%5g!uk1B!3>4<!tx%p!5|_,!t}3J!u&,!t}$B!t}9!wc%!3>7?!3RR%5f!tl1AQ2Op+01F!to8!tj%p!5~s,!to3I!tt,O3SOPO3f!$;/$!tu/g06?TSOQQ4dO1Q!3>E'!tl-!?q8%5!?q8$SOR!z9,!#v~&!sd%!&ju$!z`'S!u#3!tz%p!6$J%OT!sz%!u&2H!u/,O3SOUO3f@!s|%!t3'7SOVQ!3?J$ORQONQOS!3;;%!3=s?h!'-m$!xo1p+01^!+A<15g!+:3-5f!+=M6SOW!|}0QL;QL<!tO&L:!tO8i!3>'%!|/%SOX!tS/_!3>-1h!tR0g!tR9Y!tR1!3>8Ej!u{%i!u{4`!+>415i!tO0h!tO9Z!tO0p+01N!3>K0!u[2QL:Q!u+&SO[O3!$+&$!3>I'L5!3>I9!v}F1^f0Q!w\&!~=-OHQ!wq3OLQOM!sr&OK!sr,O[!s^+Cf0Q!v|3!tQ%!+E;4!vc/f0Q!v2&!sq+DQOKQ!vG2f3!+Dz0!tH/!sU$!tI'f0i4l3Hm!2O#$l!v'&OH!v8/!vR-!4HX$!#:7$!~/'OQQ1GQ3~QOUO1SO\!$#Z$]O3Q1]g06@i!}W$OU!|t&O4SO^Q1]Q!39h$OTO1QO\O2SO_!2ZC0OTO!2ZC+OUO!2ZC%e!sl%5SO`O2SOa!&6s'O]!$@w$O^QOa!tu$!&lL$O!#IZ$!%ng%[!s:1SO!7Fr$!&l#$OUO2SOcg06B;SOd!u/+O3SOeO2SOf!#4/$A!t6$bQOfp+01@!s4$cQOefU!&UE+@!4r2&k!4r2,k!&MA+OgO2SO!&]p/1!4vHk5g!#Bb@g!#Bb1g!#Bb1g!#Bb1g!#Bb1g!#Bb@g!#BbSQELQO7QOgO2O!&M+%O6O1SOif<QO!sv$G!|]$!&]T-OhQOiO!4\Z$!4e%$AO2SOjQ1]Q!4d|%OPfAO3SO!4dn$E!zh'P!yq$4dO3SOl!#Au&^fB!Ds8$Oi!#C<&SOm!4dp1A!&9X$On!1OR'!EIy1A!&97$Oo!&97$Op!sD2EtO2SOq!&94$Or!sD21}O2SOs!&91$Ot!sb3PO2SOu!&9-$Ov!sD3yO2SOw!&9'$Ox!td38O2SOy!&9$$Oz!tF3pO2SO{!&8}$O|!sb3;O2SO}!4dO$O~!sA0?O2SP!4\;$SP1O2SP2O2SP3O2SP4O2SP5O2SP6O2SP7O2SP8O2SP!4dg11]!vt%P:QF:!&'@/g!&5Z-YQP:p!DKY$bQ!&4s%Onf9!&5l82!4dN&!}>%>!EZo$Q!4dH%P;!#sg$!#5$$2WQP9!t`3jO2SP<QF?!t`3!&5s+UQP<!t`&jQ!&5c%2Vf9!&6,2!t<1OpQP8!t<2!2OU$!&,w+EX!#7r'NQOof9Q2C!&,Z,C!sy3rQP7!sy2E!&0'1E]!sy+MQOqf9QE!&/t,Et!sy3tQP6!v23}O2SP=QF@!v23!&7w+MQP=!v2&}Q!&7g%Osf9!&812!t<2vQP5!u73P!u72Q!u7+PQOuf9QEP!u7-P!sy3xQP4!sy3!&1~1Eb!sy+LQOwf9QE!&1a,Ey!sy3zQP3!x$3!{8$>QFA!v22!&9{,IQP>!v2%28Q!&9k%Oyf9!&:52!t<2|QP!|64pO2SP?QFB!wH3!&:G+QQP?!wH&pQ!&:7%O{f9!&:Y2!t<2~QP1!uR3;O2SP@QFC!uR3;O2QFCp+05EQP@!uR&!4hW0!&5<$!tL%}f9!sE3!tL-!tC2?O2SPAQFD!tC3?O2QFDp+05AQP!#eQ%!4h|1!tC-P0f9!sE3!tC,!$kR7Oje!v%$kQOm!#8E12dO2SPBQ!&=M'!E+_6A!&GP$PCQ!&<c7!E+G'SPD!s^2F!w0$!4^u$m!t,-SPF!t03!xp$GQ!&<C'!sP+H!sP3tO2SPIQ!&;\'!sP+J!sM0yO2SPKQ!&:r7!u%-LO2SPMO2SPNO2SPO!#7j3!vA%P!|n/!vL+i!tI%!|z%SPQ!xI3dO2QPQp+058QPP!xI&dQ!&@|%PBf9!&AF2!z|1PDQPO!t^3!wR$R!t^2!w]5i!uZ'!tl'S!tl3hO2QPSp+054QPR!tl&hQ!&AK%PCf9!&Am2!tl2FQPN!tl2F!4r=1!xh+!vI0fOQPEf9QF!|K-F;!t,3HQPM!us3!y=$T!t03q!wS6U!ue3pO2QPUp+04lQPT!ue&pQ!&Bn%PGf9!&C82!t^2JQPL!t^3!zK$V!t^3u!t^6W!t^3tO2QPWp+04hQPV!t^&tQ!&C=%PIf9!&C_2!#3c<!{S$X!y&6!{^1!y&4Y!tc3yO2QPYp+04gQPX!tc&yQ!&C[%PKf9!&C}2!#4'6!}i,!#3b&!'J1%hp+05eO2SPZ!#3o2!#3e6Q!sM$!&<`1!#3V&Q!sj6!#3G%!sA7!#38%!sA-!s>%!#3%5!tE-!uR&2O!4lw-!uK+4PQOPO1SP[!uDI[!uD?[!uD=[!uD=[!uDF[!uD7OkeQOlf!2]i$!/Pb$!#P'&PfAO3ei4m3G8!3$|$m!xF&:2QO_QO`g06CP!yh$Q4dO2!3JO0g!#42'!s00!xi$!#Xx+e!#Xx/dO2SP\O3SP]!+cr1!t%MP]!+d7%!sYL!tV&IQP\Q!3L$/!sG'!3L$O!Aj9$!$mp1mO!$mp8n!$j]4!$mm5o!'a5Mo!$jW4!$mg^64!'a5064!&9u366!'a5A6:O!'a546!?xk4!s>%<!v1B!sL%=!'a5L6!?xe5QG9Q!3K=+!tZ$!3K=~!3K=@P^!yu1!wD$!3K=9hO!+k]U!sw$!3K=<j!3K=U!+k]$P!&N{$2SP!$s~$!3KE&!3K:$P_!t5+O2SP`O2SPa!'LT%!3K%$P_!3K%0!3Jp$P_!3JpB!Dhb$Pb!3Jp'P_QPb!#5+&Q!3H;$GEQP`O2eQPa!3G}$!w-3!{X$!+oe84gO!+oes4i!w-JLE!3Ae0!+k;,!vn,O!3Ae6!sP-!3Ae%PcQ!3Ae4!sM/!;L,$Pd!sJ&Pb!sD/!vr%SPeO2SPfO2QGHQPcQPfQB7QPdQPeQ1!3Aty!-xX'!%vSAZQ5B!-<&-!'wGD!u_$f0QKb!u^%KcQ9a!#3#%12;Q!?lo&QPd!3At$!yR7BQ!3NQ<f!yRJ!#92%!yX-!3NN<h!yRKG!yR'!3N;$LF!yJ7!3N&$LF!y<+g!s?'L!s?'!}7/Pb!3Mq'LF!|w+SPh!3Gm$PgQPhQGOQPg!3K9'R!#<j3!#D&%gp!#=~$!#ih0eQO`e!#Q_&Ve!#Dp'!$5G$OO!3?3%!#l4&!s2$5pB014li4n5Hin!2C;%nf1!3>%Bo3Hfr!sS$o!sSEp3H!F6-$4p!sSC!s+$2!sL'!3Ee>4:!s+$;!s+$<!s+$=!s+$>!s+$?i4q3W!xY%4qi4r3W!ui&ri4s3W!3F'$4si4t3W!3F'$4ti4u2W!s?%ui4v3W!3F'$4v!s+%i4w5Mrod!zX$4w!s+$kp!vk,!s2$3ti4x3K!0V-%xi4y3K!=KC$4y!uN+!3IO9i4z2K!uz$4z!sRE{2K8!sR${!sRE|2K7!sR$|!sRE}2K!~H$4}!wN7!sR1~2K!yY%~!sRD502K4pB0150!sRE12K3!sR$1!sRE22K2!sR$2!sRE32K!w_$53!sR?!x@'!3KZ6!xX$!yF%!3K,%!s+$4!sD$pi542c'pB215!s8$4!48y%!$?\GAt!+R#5Qp!6##'O3p+04M!$$?-QL?!+Nq%P!+&w$!,:i$Op+04LO!,NUI!3K&/!u+$!3Jz%!xH$6!}jG!3JjD!sL$8!sLH9!~^h554Hrm!sX$55QGY!#zD+!t3$@f0O1i561s!{r$15601021112H1112gi572s!sd%!4MwR3!4R&%3!4R&:42p+041p+04!4R&$3n!@x@1!sH/p+03m!@x@F!x6$2L!s+$K!u|$V!xH$!zZ%!@zVSj!u<&i!u<:!8X7$lp+03!70_$3i!@zV2!sH-p+03h!u<Hi583Fd!wA%8pB0158i592F!s2%9!yYCi5:3F16!sS$:!sSE;3F2!#4E$;!sSE<3F!'j%$5<!sSE=3F4!s3$5=!sSE>3F4!uW%>!sSE?3F5!uW%?!sSE@3F7!u&%@!sSEA3F8!tU%A!sSEB3F9!tU%B!}h7!sS1C4F10!w/%C!sTED3Fsv!sS$D!tV?!#4_'WpB014X!s+$Y!t,+!#;%:5E5Routp!t/$E!sUC!s{$d!u&EF3Rin!sy$F!sSC!sy$b!sLH^!sLH_!sLHc!sLH`!sLHa!sL?2!v/$G3RI!}}%GpB2136!s+$!'s3/!wBG3:!t_He!whEH4X!@i/%5H!sTEI3X!x>&I!tOG3!#3FC!sL$<!srH=!srH!#31?!wJ%J4M!ui$215Ji5K6Mmap_W!s6$Ki5L!s6%P!s6$Li5M!s6%S!s6$Mi5N!s6%Z!s6$Ni5O!s6%f!s6$Oi5P5Moutc!s5$Pi5Q3Mfr!s3$Qi5R3Mzs!s3$Ri5S4Mou!tU%Si5T4Minp!s4$T!y&$?!s+$@!s+$A!s+$B!s+$Ci5U4Mrod!sR$Ui5V3CSb!s3$Vi5W5Csp47!s5$Wi5X3CP!uP%Xi5Y3CI!s3%Yi5Z3CI!uZ%Zi5[3CS!s@%[i5\3CS!s@%\i5]3CSI!s3$]i5^3CZ!sM%^i5_3CZO!s3$_i5`3CZ!sM%`i5a3CZ!vM%ai5b3Cf!sZ%bi5c3Cf!t%%ci5d3Cf!sZ%di5e3Cf!sZ%!#NO$Qi5f3Co!s`%fi5g3Co!s`%gi5h3Co!s`%hi5i3Co!s`%ii5j3Co!w`%ji5k7Cnofas!w&%ki5l6Chook!wH%l!t6$!sS$4[!s+$\!s+$R!s+$!sx$4!wP$4U!s+$]i5m4C!yO'mi5n3G!#UU$5ni5o3G2!#Hl$o!}vCi5p3G2!#9u$p!}%Eq2G!#9t$q!sREr3G1!sS%r!sSEs2G!|A$5s!sR=i5t1X!ug$!&I[$!+#8$D!uYEu2G!#:w$u!sREv2G!vY%v!u'Ew3G!#@%%w!sSEx3G2!#LI$x!#3BBi5y3G1!v-%y!sSEz3G25!sS$z!tUE{2G!x\%{!w/?|2HR!sL$|!w&$!+'r92Ni5}5Hre!2sa$5}i5~2RI!s2$~!sS$!Ct\$Oi601!sX$6!tV%}!s+$Fi611c!s=$!v7%6o").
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p.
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
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Callee6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflA_Match2p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflDec6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflA_Dist3p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.Callee6ip.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflMem2p.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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

