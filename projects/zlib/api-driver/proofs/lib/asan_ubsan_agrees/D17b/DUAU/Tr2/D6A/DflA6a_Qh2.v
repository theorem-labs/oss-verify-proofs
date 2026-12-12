(* DflA6a_Qh2: a helper text of DflA6a_Q (speed split, proof only): cases of DflA6a_Q's lemmas as Section lemmas, each its parent's statement plus the case premises, over a word-for-word copy of DflA6a_Q's Section; DflA6a_Q keeps every name, statement and pin *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DflA6a_Qh2 () := KReplay.lz_vm "#%TuC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#x7SPLD176!v,xdregAK!t$xstgA08!|l25Logic2eq!}-/!#3-3Z00C!}&x9ds_gzhead!tf83and00C56Stdlib6ZArith6BinInt1Z2le!#53=Z01!u'y:ds_pending!ti>t!sB<3pow!u-@2!u-yC!u-,_buf_sizeK!#76C!#8K,!w`-4True01!uZ=sub!s_82or01!#81;4prod00K!sFA1I!t$;!yB=3ad!yz95False!tB4!|#,1C4!sz&5Lists4List2In!ts=list!#;V-!sF81!#4Jwdreg_ofC8!yW[PropExec4getrC!y4@4BvWfC9!t8Z2E1:SymEx2Expr2zw!yE<2!t2_7BitsLib2BR!w7n6Segs6a8s6a_segs!#>jxFd!{5=mul!#3+x>ds_lit_bufsize!uPyRZ!#9F|window!t-y7ds_prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1%!#>k7not!tJl8GzHeader8gzh_hcrc!#Ao9x00I!#4MZ4LibA5ExecF7mstepsF00!#7aemkst!#9Txstg_pc!#6Gt7s6a_romC>!t$l:DflA6a_Qh23FXG4Walk5hc!u5q8!t3&A3GCK!#:E^8DSLayout6p!}[$!#AX<bool00!t:_9!#<e$Tac6reg_i!#@X=!t;$!#<ng6BR_out!vBh;dsl_scalars!swh:dsl_arrays!#3Hk9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#Lh-!{V<!#\P&2!v'f5cell!x`i8p!#@c%!u/<3na!#K8>!sE$!#Rll6ZIface7arr_len!s~xget!#6Njprev!srkhea!{FaZ!#4r&z!#4ri!sw'9zsl_inpu!#>9n<DeflBlkApi6a:zsl_outA!#aAo!#J4+6RZmisc!t&x3CST!t#x<region_fact!x7i6zp_ou!#\,<6of_natC!#4s;length!#^:ycs_out_!#Lr{<cs_avail!#>lc!vn'5zp_in!t|y8cs!}&t!yr,5dsh_K!t%x9dsh_flush!t,n!#mG,6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!#31%s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#BWd!}3'8z!#CM%!#SE7!#gl$0I!#e7&9micromega:ZM!s1';!#5V$!tP$!#xl=!#e+$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#TFA1!sxA=!sx0!sR6!{`&4find!|E@3!sD@!v<F5!#YinRtCellsA9rt_c!s0$!#6JjShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#;V14rwin!t%n4DS6a@ds6a!#UC-!#Tye4cell!tws<!tw/!t's;!t'$status!#l^|!t-&!#Qtkadler!#Hw|!t,%!#Gtv8apart_ij!#6d5;ZifyClasses;rew_iff_rev!#o&2Peano2lt!siB5mkrelI!#[0?!$%<34Znat5Nat2Z6inj_lt!#;_H5!xJ_:FillWinMem5!v>$!uh,!$&#$7ListDef3nth!#F5_@!#WL,_free:zr_!#H;%!#]3r3arr!#}+<div!$%j@;bv_unsigned!#6TrApiF6a:gzx!#;^&!#VA;modulo!#v+ytex!$4k=opp!tF{ime!t%u6gzh_os!t#u=gzh_extra_len!x{y8gzx_bufA!u5u9!u5+!xZ<4land!uO~strA!ybzna!ybw;gzh_comment!v6y;gzx_r!~]&!t0m6DKitDA@disj_zrf_of_gzxD!#4q}apart!#u9f<!u'$franges!u#y<!w<$!#9g$A!#sdC1!#?jrPremA8nul_lenA!#<9p3ZRF!t~x7!}x$hA!t'x:aslice_ok!v,]!$0l,3rng!~l\!tv,6DAUImg5p!$>1q8Callee6a8!sS$!#Mlp9!t'%F6a<win_shad_rng!#R'i9!#R~$WrA3shw!#9@;>pow_pos_nonne!$MM<:pow!sJ'!#F`49SatDivModCZ_div!sP&!sW'!#6,s6shz_mD!t#u9shz_shz0D!$:h78eq_ind_!#[;+!#I~'div9Zplus_mod!tgu7cell_mD!wg<=mod!x7$b!#]w5!$;Z+1!tiu!#Sv$!$V'$!vU96!vU%!$9:~alk9!#UN$bsH!vC<8eqb_spec!#OM;7reflect!$Qg>eqb!sC=ltb!uz89False!u}$!sb;7div!yT$!xR@neg!xR%!sM+5!}:$8PreOmega1Z;div_0_r_!#JN-!sL5mod!sL'!v-<:comparison!v1>7!sL%eK!#df?!#n-/3!#S/C5Psatz!#k17!sO84!#d]=3Pol!$jL>1Z!t_M2!u\N!sRO!#n6F7!#V]H!#g`E6!sIE4!#WK_!$VA+6szwrap!}L=lt!}LB8BoolSpec!$[T-!#X:06Forall02I!#FW^!u'%8sidecond!$CU`!st+c_deno!$&S_!$DI+3mkE!$,y;3app!t5i6NoVa!$;m`!ss,2F!$G>i3F0'K!xOo5K!{Ji4e!#v8$!sto3!stp1!stp:!wLp1K!${}?5Instr;branch_!sXZ!wbq;!stp<!uDT6!|^i=symex_read_le!#7H;9mod_small!$XSd3rdn!#9Oi2ed!%&N:?!s<26BvBase=bytes_le_to_Z!#O3n!#N,$Sym6sh0_rd!#?4J5!sOK7!#;@B1!#:Je9scs!#:Kn=!tj%_of_rev!#K\73and!u2a!t=,7pins_okI!}So0!zlkvv!u\i8vb_go!#=3k8f!sup7rg!su$!#Bfe6!#a0$00K!srm!|4g7flat_ok!#Be<snd!t6f6sok!t5@fs!#rn3!#z0,9is!#ZQImod!#ZQ1!ypi!xy&!yp]!#aa,6acc_in!sqg<rng_acc_litZ!#W<~alk3FRf!u&g;!u&-!u%~Walk4FRs!%&q3!$%|%e!$%:Ee!vq~!vq&!#4Z_7!z_%F7accs_ok!srg8run_accs!#4Ye3cfg01!#6>e5aview!$nRj;entry!%A{$!vQg<symexF!$B0%!ude9sym!%Ci%!v[g6s!uf$!$y<]!ti8!#VPf3run!%=k=N00!$/R@5bv_eq!#;Ofreg!|Pc!w5+_reg!#?jjchang!$oW`!st-sr_pi!$s'`!}H'sr_i!#>Yginv!w?i4s_pc!snf9mem!#JYd!vF+_log!#q:;tra!wUh6s!$o6c!y=,:!$}J$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_H. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKitDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
Local Ltac run_cfg_open C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof using HH. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-HC" g; fail end.

Local Ltac dreg_in := unfold dreg_of; cbv zeta; cbn [app In]; repeat (first [left; reflexivity | right]).

(* the exits: flush_pending's and crc32's entries, the two bytes, status := BUSY_STATE, D_BLK, the epilogue *)
Definition dfCAE : cfg :=
  CFG [] [] [EVar 1%nat]
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32; (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x234c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2474));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x24d0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08))] [].

Hypothesis CRCNF : CkNullF6a.crc32_null_run6aF.
(* both: flush_pending's frame is 112 bytes (l.103781 add sp,sp,-112; ASan 96); the name is the citers' *)
Hypothesis HK96 : FR + 112 + 4096 <= K.

(* the registers the stage holds behind its reloads (l.101745-      , l.101849-      ): the both GCK *)
Local Abbreviation GCK := (DflA6a_A.GCK S p sp).
Local Ltac hg_run pins fuel dirs rds vbx pvx :=
  run_cfg dfCAE ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat);
                  (8, EAdd (EVar 32%nat) (ELit 40)); (20, EAdd (EVar 35%nat) (ELit 32));
                  (22, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
                  (23, EAdd (EVar 32%nat) (ELit 8));
                  (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]
                  ++ pins)
    fuel dirs rds vbx pvx.
Local Ltac hg_run_open pins fuel dirs rds vbx pvx :=
  run_cfg_open dfCAE ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat);
                  (8, EAdd (EVar 32%nat) (ELit 40)); (20, EAdd (EVar 35%nat) (ELit 32));
                  (22, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
                  (23, EAdd (EVar 32%nat) (ELit 8));
                  (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]
                  ++ pins)
    fuel dirs rds vbx pvx.

Lemma ds6a_pbsH : forall m S' p' X, ds6a_scalars m S' p' X -> cell s6a_segs m (S' + 24) 8 (ds_pending_buf_size X).
Proof using . intros m S' p' X H. exact (fields_nth s6a_segs m S' _ _ 3 24 8%nat _ H eq_refl eq_refl). Qed.

Local Ltac open_z HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & _ & _);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold amem_rng, SHB, HIGHMEM_LO in AS5; lia);
  unfold ds6_SIZE in AS1; unfold zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C8 := fresh "C8" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (ds6a_status _ _ _ _ Hsc) as C8;
  let Z96 := fresh "Z96" in
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96;
  unfold cell in C16, C40, C8, Z96;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L56 & L64 & L72 & L80 & L88 & L96 & L104 & L112 & L120 & L136 & L144);
  unfold cell in L56, L64, L72, L80, L88, L96, L104, L112, L120, L136, L144;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).

(** * +0x2474: status := BUSY_STATE, then flush_pending(strm), ra = +0x248c. The both code: the merge point of the
    hcrc = 0 branch and crc32's return (l.101856); S + 8 and its shadow address are in s7 / s8, strm in a1 *)

(** * crc32(0, Z_NULL, 0) from deflate()'s frame (unit-d's DGzA_1.crc0_call in this kit): the call writes only its
    144-byte frame below SP, so DI and AF hold across it and every cell at or above SP is kept *)

(** * crc32's return (+0x2450): strm->adler := a0 (0); s4, s6, s7, s8 and a1 = strm back from the frame
    (l.101849-      ); on to +0x2474 with the both GCK *)
(** * The gzip record (deflate()'s call premises over its entry memory, as unit-d's DGzA_7 / DGzA_8 take them) *)
Variable L : ABase.alayout.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.
Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* pending_buf_size (S + 24): dsl_layout field 3 (DS6a names no lemma for it) *)
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) DeflApiF6a.gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply DKitDA.disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (DKitDA.shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply DKitDA.shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                                | lia | lia];
  clear WG.

(** * D_HCRC (+0x2274): the hcrc test (hcrc = 0: +0x2474), then the room test (flush_pending, ra +0x230c; or the
    two bytes at +0x234c). The both code reads &gzhead from the slot SP + 128 and reloads a1 = strm and s4, s6, s7,
    s8 from the slots before the hcrc branch: every exit has the both GCK and x11 = strm *)

Definition hc_pc (Y : deflate_state) : word :=
  if gzh_hcrc gzh =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2474)) : word)
  else if ds_pending_buf_size Y <? ds_pending Y + 2 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x234c)) : word).

Local Ltac hc_run dirs rds vbx pvx :=
  run_cfg dfCAE [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40))]
    60%nat dirs rds vbx pvx.
Local Ltac hc_run_open dirs rds vbx pvx :=
  run_cfg_open dfCAE [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40))]
    60%nat dirs rds vbx pvx.

Lemma hc_testA_c2 : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dregA S p flush sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_HCRC Y regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 62 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 62 ->
  gzh_hcrc gzh <> 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_HCRC) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (hc_pc Y) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GCK R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + 2 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x230c)) : word))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 20; 22; 23; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRg FRgd HF HGA HH.
  ltac2:(KReplay.run1z (kr_t_DflA6a_Qh2 ()) [] "#:mHp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Df2f1f0O<g008JS1E!sY>Q1Df2O8g009eS1F!s>$f3f5O3g00;?S1G!sc,5flush!sI%4O5g00<XS1H!sG%2sp!s\&>4!sY8g00?NS1If5f9O7g00@jS1Jg00ADS!u1$AbS1Lf6O1p,1G!sp$CBS1Mg00C]S1Ng00D9S1Og00DWS1Pf7O1O2g00F8S1QQ!s7%g00FTS1Rg00G1S1S!wk/TQ!s6&1!s%-!sB&UO1S1VO1S1WO1S1XO1S1YO2S1ZO2O2Q1MQ1NQ!tJ$GOS1[f8O1O2Q1QQ!s2%Q!sN%f3g00I9S1\Q15Q1Tg00I\S1]O3S1^g00J8S1_!v'$!tY'2Q!y>%`O1S1aO1S1bO2S1cg00JUS1dQ!v@$JoS1e!yH$5O1S1fQ1KO2S1gg00KOS1hQ!s9$Q1^Q!t,+DO2S1iO4S1jQ!sG0cO4S1k!v}$KoS1lQ1JQ1g!sJ-!u2%S!v<$2Q!{m%mO1S1nO1S1oQ!uE%!u8/!s%J1!s%C!wA$qO1!s$5S1r!s=7!sE,s!s,%tO4S1uQ1kO3Q!uQB1Q!}l%vO1S1wO1S1x!uQ&yp,1SO4S1z!soE!~R${!s_&|g00LIS1}p,1S!v>-!v\$~O1S20O1S21O2S22O4S23Q!wP&LfS24O2O2!{7$MCS25!t?$kO2!sF$M]S26!s8%g00N4S27!s4$jQ!s/&u!s/'z!s/&23g00NTS28Q1gO1O3!s$%S29O3S2:eQ!s&$!sz,O4S2;!}n8Q1If9O6O3eO3!v#$=g00PPS2<f=!v$'TQ1]g00QWS2=!s7%O2dO3!uD$R:S2>Q1cO1S2?O3f4Q1pQ1tg00SDS2@!vz'jQ1u!w30u!s7$S2A!s:-z!sK223!s7%!v[%S2BO2Q1dQ2AQ2BQ!vb&uO2O3O3!uc'uQ!uy%CeQ!s&$!s<+!ut=:!ut0Q2<f>!uo'oQ1]Q!uj&o!uj&Q2>Q1tO1S2DO3f5Q!yg%Q!ua0z!ua3zO3S2E!ua1!s:$F!ud1z!ud&S2GO2S2HO2Q2@Q2EQ2H!up$FQ2G!up'z!up%!ur,z!ur&IeQ!s&$!s<+!ur=;!ur4?!ur'x!ur-x!ur,!|L$1O3f6Q1|Q22!uo023!uo22!zS$J!uo0!s:%K!uo0!s:%L!ur&MO2S2N!ur&JQ2N!s/$KQ2M!u{$LQ24!u{&23!u{'!u}+23!u}&OeQ!s&$!s<+!u}=<!u}4@!u}'{!u}-{!xq-22O1S2PO3f<Q!#=XKQ1Df?f>f=O<Q1Mg00S^S2Qg00TeS2R!#6r91!#6`?!sA+!#;1$2SO1S2TO1S2U!#6D12V!#6Y52W!#88<1Q2VO1S2X!s\5Y!tz<!sT7Zg00V@!v6>O6S2[!v\1g00WXS2\g00X5S2]!sW$O1!tF$7O1S2^O2S2_f?f>O;!vk%YZS2`!wPN@f?g00[2S2af>O1g00\RS2b!s2&^0S2c!s2&_NS2df>O1O?Q1M!y<$Kg00`lS2ef>O1Q2e!tn&O3!sG/bLS2f!sG%f!sG-JQ1KQ2]!s?%!uP'O3!#8p'coS2g!sk+dHS2hp,3gzhO1Q1OO3S2iO1S2jg00ecS2kQ!#EU%Mg00f=S2lQ2Rp,3RNGg00gKS2mp,2fxfEg00hRS2nQ1IO1fBg00inS2oO5Q!sI'0g00kHS2pfAO1fBQ2oO5O4!t%%lmS2q!vr-spf0O4S2r!ui'!|H$0!#<w04O1S2!x#$]O3S2t!|L$g00nES2up,1p!y9%vO3S2wQ1MQ2j!#BW%BO1Q1}Q1P!s0%T!#C1'!t8'2!t8-m!t0+xO2Q2v!~&/!sN/3!sN+yO!s>%<!{1-1!s+42!|y1!s/+vO1S2zO1S2{O1S2|!{Q'}O1S2~O1S30!{n3O1S3!tK&32O3O2S33!#J1$!s+%Q1f!#D>$oQS34g0101S35f0Q27Q1fQ2y!s/'x!s/'t!s/&!uU+2T!uU&!s?31!ta$6!tL&7!sE42Q2sO1S38!v='39!sJ41!sJ&:!sJ+;!sn7TO1S3<O1S3=!sM&>Q28Q1f!#@5+!#@;%3?O3S3@O2g011>S3AO3S3B!w~-f1O2S3CQ2<fGf1O2O!vN&i201rpB1120!|B%O2i211RpB0121O2!sL%f0Q2QQ2RQ2WQ2YQ2ZQ!#3j2Q2_fAf@O;!z6$!#3ANCfBQ2afAO1Q2b!s,%c!s,%dfA!#3,/Q2e!s?%!#3$5Q2f!sB%!~{7A!~{7!twTDfCQ2a!|P$2b!s,%c!s,%dfB!tw4B!tw>B!tw;B!tw5Q2jQ!#4E,Q!#4@,!#3p'IQ!#46&FQ!#410Q2pfE!s>+O4!sh$r!s+$!#3$0F!#3$'F!#3$+!|c5!yj+!ya%K!ya/!y\1!yW5!w2OFfEQ2afD!w2%!s,$c!s,%dfD!w24E!w2>E!w2;E!w25g011^!{MDGfFf5!#?\%12iS3D!sY/f!#U]'fFO8!sK%4:S3EQ2R!sB%fF!#8T%15JS3F!w7%Mg016gS3G!sM'p!sM,86S3H!tY+fG!uX$g019CS3I!sz%g01:MS3J!us%3IfGg01;[S3K!#8f$Q2_O3!~j$!#;S$A!sr&0O1g01<nS3LQ1@O1S3MO3O1S3N!sP+fIf1O1Q!s?%!#3;&21x!x]$!x[&!s$'!tK$!v,1H!v,+G!v,$Q!v$%!s=$fG!zP%3FfG!u{$Q!uv%H!sV&!sC%!uq-H!uV+!sf$Q!ug-HQ!ub4!u;/J!u;4!u65!|yGN!|y+K!|y6J!s>+!|y>K!|y+K!|yNP!|yN!wI2J!wI+I!wI/K!wI$J!wI+J!wI/!vj$!sC+!wI-K!w8+K!wI3K!wIAM!wIG!tl+L!tl$K!tl+K!tl/L!tl$K!tl5L!t[+L!tl3L!tlAN!tlD!y5GR!y5+O!y56N!s>+!y5>O!y5+O!y5NT!y5O!w#$N!w#$M!w#+N!w#/O!w#$N!w#5O!vn+O!w#3O!w#AQ!w#E!tW%O!tW/P!tW$O!tW5P!tF+P!tW3P!tWAR!tWB!xVGV!xV+S!xV6R!s>+!xV>S!xV+S!xVNX!xVOFfQ!vj/!~b%R!vj5S!vY+S!vj3S!vjAU!vjC!tK+T!tK$S!tK5T!t:+T!tK3T!tKAV!tK@!x5GZ!x5+W!x56V!s>+!x5>W!x5+W!x5N\!x5O!v^$V!v^$U!v^5W!vM+W!v^3W!v^AY!v^A!t62X!s}+X!t63X!t6AZ!t6>!wlG^!wl+[!wl6Z!s>+!wl>[!wl+[!wlN`!wlO!vI-Z!v8+[!vI3[!vIA]!vI?!sh%\!sy3\!syA^!sy<!wBGb!wB+_!wB6^!s>+!wB>_!wB+_!wBNd!wBOIf^!v43_!v4Aa!v4=!sf%`!sfAb!sf:!vrGf!vr+c!vr6b!s>+!vr>c!vr+c!vrNh!vrQb!uyAe!uy:fN!#ORPefdQ2a!u?$2b!s,%c!s,%dfc!#OR%g01=PS3OQ2Rfeg01>YS3P!tj&!#\z%g01?gS3Qg01@FS3R!s8$@eS3SQ1KQ2afd!#{L$1B=S3T!s:/O7!xb$!t'+CUS3U!t''TQ3Q!s%$R!#\e$VQ!sw&b!sc%Q!sr&b!sr9DaS3W!sr-!se+c!se1c!se-g01EmS3X!sj$Q!#`i&!v\&1SQ2d!sS$6!sQ%G>S3Y!sQ$!sH$!sD'4!sD%HMS3Z!sA23!sA%J0S3[!wnNffe!sh'<g01KLS3\!sL$!vg&!uz&!uB&!sQ'5!yx'O!#3xIk!|++h!|+6g!s>+!|+>h!|++h!|+Nm!|+O!xO$gQ!zC3!y@'!xT'aff!xT/!s5&!y;/hQ!z&0!yu-g!yu1g!s`6!yp:!s`0c!s`0!yk$h!yk9g!yk&Q!yf%h!yK+g!yf&Q3Z!s<2!#6l$!y\Oifh!sc'<Q!yW-g!yW%!s,$!u%$!sL'!yW1!ut+i!vV<h!vV1h!vV3i!vV<!s`0c!s`0!vV$i!vV9h!vV1i!v@+h!vV-!s<1!vVUjfi!sc'!vV0h!vV%!s,$!u%$!sL'5!},Qo!},+l!},6k!s>+!},>l!},+l!},Nq!},Tk!xi<j!xi1j!xi3l!xi<k!xi1k!xi3l!xi9k!xi1l!xS+k!xi-!s<1!xiUmfl!sc'!xi0k!xi%!s,$!u%$!sL'5!|?7m!ur<l!ur1l!ur3m!ur9l!ur1m!u\+l!ur-!s<1!urUnfm!sc'!ur0l!ur%!s,$!u%$!sL'5!{[Os!{[+p!{[6o!s>+!{[>p!{[+p!{[Nu!{[To!x,<n!x,1n!x,3p!x,9o!x,1p!wo+o!x,-!s<1!x,Uqf!sc+!x,0o!x,%!s,$c!s,%!sL%5!zw0!u6$q!u69p!u61q!tx+p!u6-!s<1!u6Urfq!sc'!u60p!u6%!s,$c!s,%!sL%5!z;Mw!z;+t!z;6s!s>+!z;>t!z;+t!z;Ny!z;O!wI$s!wI9r!wI1t!w3+s!wI-!s<1!wIUuft!sc'!wI0s!wI%!s,$c!s,%!sL%5!yW-!tf$u!tP+t!tf-!s<1!tfUvfu!sc'!tf0t!tf%!s,$c!s,%!sL%5!y/K{!y/+x!y/6w!s>+!y/>x!y/+x!y/N}!y/O!vy$w!vc+v!vy-x!s<+w!vyXyfx!sc'!vy0w!vy%!s,$c!s,%!sL%5!x_+Zfy!tK+x!tKXzfy!sc'!tK0x!tK%!s,$c!s,%!sL%5!xDHp+01@!xG+|!xG6{!s>+!xG>|!xG+|!xGMp+01B!xJOZf{!vd+z!vdX}f|Q2df{!vd3{!vd%!s,$c!s,%!sL%5!x/&!t3O~f}Q2df|!t33|!t3%!s,$c!s,%!sL%5!woJD!wo'p+01A!wr5!x;$!sD/!wx=!sJ$!w{'!s3+!w~MF!w~O!v[N!tY$!zS&df~!va2!uW&Q2b!s0+c!s0+d!s0&O5g01Le!tBC!$Cg'ra!tO0,2HHO<Q1M!s%$Np,1K!sF$O2S3]!s7$2spQ1RQ!$VN%qO1S3^O2S3_O2O2S3`!sb+Q1Op,1SO2S3a!s5$!$P#2!$9J33:O1S3b!$8e4cO2S3dQ3_O2S3eO2S3f!t5'QQ1O!#UH'O2!t7%!#UY+2\Q1T!$,^,2S3gO2Q!t|'h!t|/!#L0'!sm,!#LA&!s[0i!s[1W!s[3W!tJ1f!tJ-j!sm-k!sm1!#`d%O2S3l!sp'!#`x,2S3m!sa+n!sa0!$>f'2S3o!sa&!s:'!w54UO1S3!$?;$3!x'$rO1S3sO2S3t!w#&uO2S3v!t1/g01NGS3!#9O$!ua/!s8'Q1}g01OSS3xg01P3S3yQ1Kg01PSS3zQ2d!uz'!ts${O1S3|g01R4S3}!sD3~O2S40!ub'41!tT/SWS42!tT-QQ1}Q!s8+!#HM$g01TbS43!s~/S44O2S45O2S46!t%+7O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>!#5X%`Q4>!#4VII!#4V-F!#4V8E!sD/!#4V@F!#4V-F!#4VP!$7qN!uY%1MQ3fQ4=!ubJM!ub/J!ub9!sD0!ubAJ!ub/J!ubQO!ubO!uY$1MQ3hQ4<!ubJQ!ub/N!ub9M!sD/!ubAN!ub/N!ubQS!ubO!uY$1MQ3iQ4;!ubJU!ub/R!ub9Q!sD/!ubAR!ub/R!ubQW!ubO!uY$1MQ3kQ4:!ubJY!ub/V!ub9U!sD/!ubAV!ub/V!ubQ[!ubO!uY$1MQ3nQ49!ubJ]!ub/Z!ub9Y!sD/!ubAZ!ub/Z!ubQ_!ubO!uY$1MQ3vQ48!ubJa!ub/^!ub9]!sD/!ubA^!ub/^!ubQc!ubO!uY$1MQ41Q47!ubJe!ub/b!ub9a!sD/!ubAb!ub/b!ubQg!ubN!uY$g01VA!#F-eNQ1OQ1D!#@'%Dp,1KO!$Iv$W\!t,j!sO'O2S4?Q1N!s6'Q1S!$Zh$4@O2S4A!tD$Y;!tD^A!tD'g01ZX!$u/&!uJ%S4B!u[$!#HZ21!#Gg$4CO1S4DO2S4EO2S4F!t\$\2!t\cQ!vs+g01]O!uSdg01_2S4GQ4B!uN'H!{^$!$Lk&`JS4IO2S4J!s=%!#IL+3gO2S4K!s='!#Ht-S4L!s='!#HV&3jO2S4M!s='!#G{/4N!s=&!#GW&g01aTS4OO2S4P!sV$!#Fb'!#Ep$QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4W!#D^$4HQ4W!}rJn!}r/k!}r9j!sD/!}rAk!}r/k!}rP20!}rO!uY$1MQ4JQ4V!ubI22!ub/o!ub9n!sD/!ubAo!ub/o!ubQ4!ubO!uY$1MQ4KQ4U!ubJ6!ub-23!ub822!sD/!ub@23!ub-!s3%!ubM8!ubO!uY$1MQ4LQ4T!ubJ:!ub/7!ub96!sD/!ubA7!ub/7!ubQ<!ubO!uY$1MQ4MQ4S!ubJ>!ub/;!ub9:!sD/!ubA;!ub/;!ubQ@!ubO!uY$1MQ4NQ4R!ubJB!ub/?!ub9>!sD/!ubA?!ub/?!ubQD!ubO!uY$1MQ4PQ4Q!ubJF!ub/C!ub9B!sD/!ubAC!ub/C!ubQH!ubO!uY$1]g01bbS4Xp-0p-0Q1KQ28g01c>S4YO1g01cjS4ZQ!s3&dJS4[Q!#Uw$S4\g01dhS4]Q1K!sE$eFS4^g01ejS4_!s;'fUS4`g01g4S4aQ4ag01gTS4bg01h4S4cQ!sQ&Q4`Q!sG$Q!sB%XS4d!sB:i<S4e!sB7f3O6S4fg01i`S4g!se:jDS4h!#[9$joS4i!s1%kRS4jQ1KQ13O2S4kg01l5S4lQ1KQ3cO2S4mO3S4ng01lXS4oQ!sA%1tO2S4pO4g01m?S4qO7O7Q!u19Q!u+:4O6S4rQ!u#9Q!tz$Q4nQ4og01m_S4s!s7$!tM%TO2S4tQ10Q4CO1O3S4uO4Q4qO7S4v!tZ$3LQ4aO1Q4vO8g01nB!t4,bO2S4wg01ndf0f2Q25Q34g01oVS4xO2S4yQ1J!s9$206f0f2O2Q4xO3dg020b!tN$Of1O3O4S4zi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zY$6i274__p!s4%7i284__p!zu%8!zZ,1lQ1Mf1!#a~$f0!w^&{!wK$O2Q1Mf2Q1NQ4{Q!#FC$|!s=%!sT$1!sT&}!sB$!|3-6!s+$7!s+$8f0!sU$!%<Us!s%2!se2a!#i,,4~!#i@2!s$SS50!#ja$Q3ap!$jz%i297__arith!wE$9i2:;liafast_de!wi%:Q1NQ3d!v?$Q1]Q!~u1!~c$Q!~k&Q4\Q!~W&Q4^!zv9!~98!|%<f!{fBi!s+$k!{^&3sO2S51O3S52Q4oQ4p!{\&!}3>!|pB!so&!|M+53!|M053O8Q4wQ4z!{G%!{;%!{2%!{&%!zz%!zrD!u0$4!zr354!w=$!zo1sO2!zlF50!#l;,Q3o!s4+f4O!to%9!xM-t!xM8!xP5g021AS55!w=$[Q1Kf2O2S56f!s@$_S57!vg$O4S58!xyrr!xyIg022=S59!s4$!#7a$!%K?%2S5:!y?&2^O2S5;O3O3S5<!yAK!#7N85O6S5=!y\B<!y\2>!y\1>!y\Ci2;4__x!#5R$;!yj:!ym'!yB'0Q2\f1!uc$O2S5?!yt-3!y9$?!yt52\f2!sX&!y{9;!z%8!#sy+Q3l!${}+!s>+f9O5!z34m!t0%+02DQ!%RyBp+02!$xo$g022`S5@p+02HO!${a$24>S5AQ2R!s;$p,1SQ4I!#B2$!s=,!#UJ/!sB4U!sB>!#UT,!sB4!#UY,!sB3!#v7'4!$n^%!wk&N!#U_+f!zU$B!wE&!%0T$5CQ40O2S5DQ1QQ1O!|q%Eg025RS5F!t,&Mf4f3O4!wf%S5G!#D8-i2<4len'!wk$<i2=2P!s2%=!vL%6eS5H!tu+1iQ1_!w,&O2S5!vW%g028<S5J!w,,!u5,!#u|'!t~%!s:$5CQ46O2S5LQ!t[1!tS%!tM/9_S5M!wY53!v]$M!vv5!s?1!#Y:-3!v@%Q45O2S5N!sK&I!#wm,45!#Fz&!#Ft&!s$5!#IKIN!#IK-K!#IK8J!sD/!#IK@K!#IK-K!#IKP!$~'N!|8%!$}S%!z\+K!|39K!|3>K!|3>K!|3>K!|3>K!|3;5BQ5DQ5EQ!{W+P!{W1O!yz>Q!{D+KQ1iQ!{8&Q!{3%K!{3/5KQ5LQ!ssBM!v853!s?0!zj9K!zj3!z_+L!z_S!vQ/L!x$9L!x$>L!x$>L!x$>L!x$>L!x$MQ!x$1P!x$HL!x$5L!x$6P!x$EL!x$;L!x$;L!x$<M!x$P!#3_IR!#3_-O!#3_8N!sD/!#3_@O!#3_-O!#3_P!%+UN!xy+N!zP9O!zP>O!zP>O!zP>O!zP>O!zPMT!zP1Q!zPHO!zP5O!zP6Q!zPEO!zP;O!zP;O!zP<P!zPQ!vO/P!wg>P!wg>P!wg>P!wg>P!wgMU!wg1R!wgHP!wg5P!wg6R!wgEP!wg;P!wg;P!wg<Q!wgN!#37IV!#37-S!#378R!sD/!#37@S!#37-S!#37PX!#37VR!z7>S!z7>S!z7>S!z7>S!z7MX!z71S!z7HS!z75S!z76S!z7ES!z7;S!z7;S!z7<T!z7O!vM/T!wI>T!wI>T!wI>T!wIMY!wI1T!wIHT!wI5T!wI6T!wIET!wI;T!wI;T!wI<U!wIL!~XJZ!~X/W!~X9V!sD/!~XAW!~X/W!~XQ\!~XWV!yq>W!yq>W!yq>W!yqM\!yq1U!yqHW!yq5W!yq6U!yqEW!yq;W!yq;W!yq<X!yqM!vK/X!w'>X!w'>X!w'M]!w'1V!w'HX!w'5X!w'6V!w'EX!w';X!w';X!w'<Y!w'J!}tJ^!}t/[!}t9Z!sD/!}tA[!}t/[!}tQ`!}tWZ!yS>[!yS>[!ySM`!yS1W!ySH[!yS5[!yS6W!ySE[!yS;[!yS;[!yS<\!ySK!vI/\!ve>\!veMa!ve1X!veH\!ve5\!ve6X!veE\!ve;\!ve;\!ve<]!veH!}8Jb!}8/_!}89^!sD/!}8A_!}8/_!}8Qd!}8W^!y5>_!y5Md!y51Y!y5H_!y55_!y56Y!y5E_!y5;_!y5;_!y5<`!y5I!vG/`!vGMe!vG1Z!vGH`!vG5`!vG6Z!vGE`!vG;`!vG;`!vG<a!vGF!|TJf!|T/c!|T9b!sD/!|TAc!|T/c!|TQh!|TWb!xoMh!xo1[!xoHc!xo5c!xo6[!xoEc!xo;c!xo;c!xo<d!xoFg02;:!sS$!#w5'+02cp+02IO5g02<[S5\!#3L&!$pV-9!#xK$Q!s%4VO1S5]O1S5^O1S5_O1S5`O1S5aO1S5!%Oj+!t,$=!t9$e!tK/dp+02JO5Q!tF+eQ22Q5b!yG&d!sa&?@p+02f!sa/ep+02K!sa/f!u%+{O2S5cQ5^g02@\!sT$!so&B<!sS&g!y=+!vU$!s^$!t]%f!{C$1cO7!t%,gQ!$oR73<!$0L$dO1S5eO2Q5bg02CK!sp,!tE&DjS5f!$R$]HQ3R!%J='1]Q4Xg02FHS5gg02G3S5h!sG-O!$no$O!%Jv&O2S5ig02GKS5jg02H0S5k!zi$hQ3xQ1Qg02HOS5lQ3RQ1OQ25!{1$OO2S5m!tD,!%Kk%!sD&!t%,nO<!$2J3!$+Y%!$+T+!$'d?l!t>,og02I1S5p!s<'!t6,q!$&?%!$&':Q5if0!$#n$O4i2>7!$4[%!s9$>!vT%Q5g!ul$!%N#&QQ5bO1S5r!vR&!&3`&S!&2x$5sO2S5tQ5jQ!vP1Q5l!v745nQ5rQ5s!v@&!sb%u!v;c5qQ!v'+!sy%v!u~Dt!u~,!us%O@g02IXS5wg02JeS5xQ1e!#4^$O2S5yQ3Rg02KA!$|u$1S!z='!z]-O6S5zQ1h!#5<%1OQ1OO4S5{O4S5|Q5xQ5y!v1+5zQ!s?%}O2Q!{_e5_!x+1RQ5_!{K+4@O2S5~!wj:!{7$5mQ5_Q4@!w`&!sX$60!w`do!w`,!sy%1!w`D~!w`3!uO05_Q!zH'4@!x\%62!uO9!uF%60!z1&!y~e61Q5pQ!ysE62!u93S63O@Q5wQ!xu+5_!xp+64!xpi`!xp4`!#5=-2SO1S65O2S66!xxC`Q65!xx&!sX%7!xxo!sy%8!veD6!xxA`!xx+65!xx&9!xx:!uF$67!xxm8!xxJ9!xx5:!xx3`!xx,;!xxf!#3f&_!#7u7!~t+!#78%!}L%<!#7eL!|c&!#7Zh!~mE6<!xs4!|Z+}Q!|Ih!v8'`!vO9`!vO1!z{%=!vOM!z:&!vOj!|DE=!vO5:!vO,!yxf5_!vJ3!s8$!#7;'!v@%>!#7;B!v6j!#7;$!v6F>!v6<64!v6$p+02l!&X/Op+02op+02np+02m!$s-$!&HWD!s],!&H]Tp+030!sg$!%?+$2nO!%?+%!s0%c!s0+d!s0&!&Bj0!sE+!&Bm8!sE+!&Bp5!sB+!&Hx3!#S<G35!#S<,32!#S<731!sD/!#S<?32!#S<,!s3%!#S<K37!#S<M!x>H3!u,$0!x>Y3!ui&a!ux&!x>%!s0%c!s0+d!s0&!x>4!sE%!x><!sE%!x>9!sB%!&N8bp+034!u?$!u:&2!u:+2!u:+2!u:+2!u:72!u:A2!u:>2O!&NSVp+039!zP/6!zP95!sD/!zPA6!zP/6!zPQ;!zPO!wbR6!u>$!wb&4!wb+4!wb+4!wb+4!wb'3O!#U,$36!#Yx+1!%w&9!vE&O!%w,+!s8+!%m3,!ss&!%mp8!si4b!si>!%e~8!si4c!si3X!si+!#W~9!sT$!%_W+!sR$!sI$!sE-!xp$3Z!sB8!zu$!%P3Q37!ta&!sl+!%P6135!wx+5!wx+5!wx+5O!%wi5!|h/6!|hA6!|h>6!|h\=!|h/:!|h99!sD/!|hA:!|h/:!|hQ?!|hK!|n+!z&+8!{bI7!{b47!zw69!{b?8!{b48!si9!{b=8!{b48!{b69!{b<8!{b49!{F/8!{b1!sB4!{bX:!ta&!sl+!{b38!{b+8!{b+8!{b+8O!&$M:!t'$!w7?9!w749!w76:!w7?9!w749!w76:!w7<9!w74:!vs/9!w71!sB4!w7X;!ta&!sl+!w739!w7+9!w7+9!w7+9O!%{C3!#3q-:!#3q@:!#3q=:!#3q[A!#3q->!#3q8=!sD/!#3q@>!#3q->!#3qPC!#3q\<!zk?;!zk4;!zk6=!zk?<!zk4<!zk6=!zk<<!zk4=!zO/<!zk1!sB4!zkX>!ta&!sl+!zk3<!zk+<!zk+<!zk+<O!&'08!t%$!vJ?=!vJ4=!vJ6>!vJ<=!vJ4>!v-/=!vJ1!sB4!vJX?!ta&!sl+!vJ3=!vJ+=!vJ+=!vJ+=O!%~Y1!~5/>!~5A>!~5>>!~5\E!~5/B!~59A!sD/!~5AB!~5/B!~5QG!~5]@!y~??!y~4?!y~6A!y~<@!y~4A!yb/@!y~1!sB4!y~XB!ta&!sl+!y~3!%o<'3!%o<'3!%o<'!sX$!&,Y4!t#$!u]<A!u]4B!uA/A!u]1!sB4!u]XC!ta&!sl+!u]3A!u]+A!u]+A!u]+AO!&%]/!|[/B!|[AB!|[>B!|[\!%i>-3!%i>83E!sD/!|[A!%i>-3!%i>P3K!|[U!y9'D!y9<C!y94E!xu/D!y91!sB4!y9XF!sq$!sl-!y93D!y9+D!y9+D!y9+DO!&/p4!s}%!tk-E!u/1!sB4!u/XG!sq$!sl-!u/3E!u/+E!u/+E!u/+EO!&+>,!{@/F!{@AF!{@>F!{@\!%nt-3!%nt83!sD0!{@A!%nt-3!%ntP3O!{@U!xc'H!xG/G!xc1I!sB/H!xc[J!sq$!sl-!xc3H!xc+H!xc+H!xc+H!xc/!tf%J!tf/I!tf[K!sq$!sl-!tf3I!tf+I!tf+I!tf+IO!&-X'!zI/J!zIAJ!zI>J!zI\!%s[-3!%s[83M!sD/!zIA!%s[-3!%s[P3S!zIU!xB$L!xB/K!xB[N!u`$!sl&L!xB6L!xB+L!xB+L!xB+LO!&3tWp+03O!v{&d!w2&!tH4M!tH+M!tH+M!tH+MO1O5!yb3N!ybAN!yb>N!yb\!%w[-3!%w[83Q!sD/!ybA!%w[-3!%w[P3W!ybU!w|RQp+03P!wJ&O!w|6P!w|+P!w|+P!w|+P!w|1!#`$-Q!#H0$g!w}/!#S_-!sF%!xL8!#Hw-!sM&f!sM2g02LZS6?Q!&,w$!sO&1Q44!so/1}Q3xQ3y!s{$z!sO/O2O1S6@Q!&/^$!s<'S6AO2!%6[%!%oq&!s9$1NQ3|Q6@!wD'O!#<r5R!zkAR!zk>R!zk\!%|d-3!%|d83U!sD/!zkA!%|d-3!%|dP3[!zkT!yK5S!yKBT!yKIT!yK9Q!yF/T!yFKT!yF,B!yF,!s<$S6C!yF5C!yF,B!yF9!uH/U!uHIU!uHFU!uHKU!uH,D!uH,!s<$S6E!uH5E!uH,D!{f=V!{fAV!{f>V!{f\!&&h-3!&&h83Y!sD/!{fA!&&h-3!&&hP3_!{fa!x|$W!x|IX!x|FX!x|KX!x|,F!x|,!s<$S6G!x|5G!x|,F!{D>c!wA&!twDY!twKY!tw,H!tw,!s<$S6I!tw5I!tw,H!zs;Z!zsAZ!zs>Z!zs\!&/y-3!&/y83]!sD/!zsA!&/y-3!&/yP3c!zsa!xS$[!xSF\!xSK\!xS,J!xS,!s<$S6K!xS5K!xS,J!xS2!tN/]!tNK]!tN,L!tN,!s<$S6M!tN5M!tN,L!yy9^!yyA^!yy>^!yy\!&48-3!&4883a!sD/!yyA!&48-3!&48P3g!yyW!x&/_!x&K`!x&,N!x&,!s<$S6O!x&5O!x&,N!x&3!t/8a!t/,P!t/,!s<$S6Q!t/5Q!t/,P!y17b!y1Ab!y1>b!y1\i!y1/f!y19e!sD/!y1Af!y1/f!y1Qk!#4+Y!wc8c!wc'!w`,!s9&!w]2!sE+d!sE&!wi%!sx5!sF&!s&$2!sf6e!sfBe!sf,!xh3f!xhAf!xh>f!xh\m!xh/j!xh9i!sD/!xhAj!xh/j!xhQo!xhU!wB1g!wBBh!wB=i!wBAi!wB>i!wB5!wY$Q!+9X9p+03kO5!u#$Q1M!$k8'3l!vX$cQ1SQ3qO1S6RO2S6SQ5bQ1}g02MnS6TQ!$k\2:O1S6UO2S6V!&?W/1!'|D$6WO2S6XO2S6Y!%|v$6Z!#TM$!tF71;O1S6[O2S6\Q5bQ6V!sR>2Q12Q2zO1S6]O1S6^O1S6_O2S6`!u&%Q!t}$p!&b90wO1S6aO1S6bO1O2S6cQ!tm%d!tm&e!tA@20O1S6fO1S6gO2S6h!tu$c!tuC3!+?u$6iO1S6jO2S6kQ5bQ5!s_;5eO2S6l!u>,5!tu'm!tu&n!tAC!%{9$!$`5$oO1S6!&`i$6q!um%r!vB/!xA-{O2S6s!t;&t!t;&u!t;:3sO2S6v!uz$s!t_GVO1S6!wI$xO1S6y!tZ%zQ5b!&Gg'!uMH18O1S6{O1S6|O1S6}!uR%~O2S70!uP,22!u?%71!u?%72!$tl,!t&2!yV$73O1S74O2S75Q5!$zw+!$8f0O!#C[,!st+mQ!|:%!{F4mQ!{3:mQ!zh%!z14mQ!yn:mQ!yN:mQ!yC%!y,4mQ!xX%!x14mQ!w~:mQ!wV?mQ!v~%!vh1mQ!vME!#8_H43!#8_,40!#8_8o!sD/!#8_?40!#8_,!s3%!#8_K45!%%CN!v%'o!xu:40!xu:40!xu:40!xu:40!xu:40!xu:40!xu:40!xu:40!xu?40!xu740!xuG!sm/1!v2;1!v2;1!v2;1!v2;1!v2;1!v2;1!v2;1!v2@1!v281!v2D!|#J7!|#/4!|#843!sD/!|#A4!|#/4!|#Q9!|#V43!xZ;4!xZ;4!xZ;4!xZ;4!xZ;4!xZ;4!xZ;4!xZ@4!xZ84!xZE!sk/5!uo;5!uo;5!uo;5!uo;5!uo;5!uo;5!uo@5!uo85!uoB!{IJ;!{I/8!{I97!sD/!{IA8!{I/8!{IQ=!{IW7!x?;8!x?;8!x?;8!x?;8!x?;8!x?;8!x?@8!x?88!x?C!si/9!uT;9!uT;9!uT;9!uT;9!uT;9!uT@9!uT89!uT@!zkJ?!zk/<!zk9;!sD/!zkA<!zk/<!zkQA!zkW;!w|;<!w|;<!w|;<!w|;<!w|;<!w|@<!w|8<!w|A!sg/=!u9;=!u9;=!u9;=!u9;=!u9@=!u98=!u9>!z5JC!z5/@!z59?!sD/!z5A@!z5/@!z5QE!z5W?!wa;@!wa;@!wa;@!wa;@!wa@@!wa8@!wa?!se/A!tv;A!tv;A!tv;A!tv@A!tv8A!tv<!yWJG!yW/D!yW9C!sD/!yWAD!yW/D!yWQI!yWWC!wF;D!wF;D!wF;D!wF@D!wF8D!wF=!sc/E!t[;E!t[;E!t[@E!t[8E!t[:!xyJK!xy/H!xy9G!sD/!xyAH!xy/H!xyQM!xyWG!w';H!w';H!w'@H!w'8H!w';!sa/I!t@;I!t@@I!t@8I!t@8!xCJO!xC/L!xC9K!sD/!xCAL!xC/L!xCQQ!xCWK!vh;L!vh@L!vh8L!vh9!s_/M!s}@M!s}8M!s}6!weJS!we/P!we9O!sD/!weAP!we/P!weQU!weWO!vM@P!vM8P!vM7!s]/Q!s]8Q!s]4!w&JW!w&/T!w&9S!sD/!w&AT!w&/T!w&QY!w&WS!v,8T!v,4!vC%!,,3%!x@$!ut$!#sF$!s^+V!u3$i!#ja,!+m?&2S76!%^?$NKS77Q1<!u+&XQ2y!ts$5!sp>6y!sk'8!t{$!sf01|!sfD!#l;'3pO1S79!tc&!sx$:!sx6\Q15Q5s!+ca$7;!t-D3r!st'<!st;1SQ2zO!+e'%7=!u%M6oO1S7>!u%/?!t36!vcFq!sf'@!sf537!t`J!+sx,2S7A!tX6p!spD5!$#A%S7B!tX69!tXG!'YW'2S7C!sk6!wzE6i!sf'D!sf6>!wgKnO1S7E!t[,F!xo?U!xo+G!tnEf!sy'H!sy>6p!sy+I!sy&!sv;bO1S7JO1S7KO2S7L!s|>7>!s|+M!s|%!#3P&!s$1!#5{I\!#5{-Y!#5{8X!sD/!#5{@Y!#5{-Y!#5{P^!#5{VXQ76!vL3Z!#4f8YQ!#4Q4[!#4Q8YQ!#4&4[Q!#3t7YQ!#3_4[Q!#3L7YQ!~}5[!~}9YQ!~h5[!~h9YQ!~I5[!~I9YQ!~45[!~49YQ!}r5[!}r9YQ!}]5[!}]9YQ!};5[Q!}$8YQ!|k5[Q!|X5YQ!|=5[Q!|&B!t7/Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,6Z!y,6\!y,@!#6/I`!#6/-]!#6/8\!sD/!#6/@]!#6/-]!#6/Pb!#6/V\!{U6^!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U6]!{U6_!{UA!t5/^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX6^!xX6`!xX>!#5,Id!#5,-a!#5,8`!sD/!#5,@a!#5,-a!#5,Pf!#5,V`!{$6b!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$6a!{$6c!{$?!t3/b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'6b!x'6d!x'<!#4'Ih!#4'-e!#4'8d!sD/!#4'@e!#4'-e!#4'Pj!#4'Vd!zS6f!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS6e!zS6g!zS=!t1/f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV6f!wV6h!wV:!#3%Il!#3%-i!#3%8h!sD/!#3%@i!#3%-i!#3%Pn!#3%Vh!y~6j!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~6i!y~6k!y~;!t//j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%6j!w%6l!w%8!~#I50!~#/m!~#9l!sD/!~#Am!~#/m!~#P52!~#Wl!yQ6n!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ6m!yQ6o!yQ9!t,/n!vT550!vT9n!vT550!vT9n!vT550!vT9n!vT550!vT9n!vT550!vT9n!vT550!vT6n!vT550!vT6!|}J4!|}-51!|}850!sD/!|}@51!|}-!s3%!|}M6!|}V50!x|62!x|851!x|63!x|851!x|63!x|851!x|63!x|851!x|63!x|851!x|63!x|551!x|63!x|7!t'/2!v#64!v#92!v#64!v#92!v#64!v#92!v#64!v#92!v#64!v#62!v#64!v#4!{{J8!{{/5!{{94!sD/!{{A5!{{/5!{{Q:!{{W4!xO66!xO95!xO67!xO95!xO67!xO95!xO67!xO95!xO67!xO65!xO67!xO5!t%/6!uR68!uR96!uR68!uR96!uR68!uR96!uR68!uR66!uR68!uR2!zyJ<!zy/9!zy98!sD/!zyA9!zy/9!zyQ>!zyW8!wz6:!wz99!wz6;!wz99!wz6;!wz99!wz6;!wz69!wz6;!wz3!t#/:!t}6<!t}9:!t}6<!t}9:!t}6<!t}6:!t}6<!t}0!ywJ@!yw/=!yw9<!sD/!ywA=!yw/=!ywQB!ywW<!wM6>!wM9=!wM6?!wM9=!wM6?!wM6=!wM6?!wM1!s}/>!tP6@!tP9>!tP6@!tP6>!tP6@!tP-!xuJ!+t{-5!+t{85@!sD/!xuA!+t{-5!+t{P5F!xuW@!vx6B!vx9A!vx6C!vx6A!vx6C!vx/!s{/B!s{6D!s{6B!s{6D!s{+!wsJH!ws/E!ws9D!sD/!wsAE!ws/E!wsQJ!wsWD!vK6F!vK6E!vK6G!vK+p!xe$!-Qg,!sm$O3p,3HGXg02O5!%lk'Gp,1Ep,1Np,1C!-6Z%6Q1!+wV%p,1GO2S7NQ!%FY%}p,1GQ6gO2S7O!%?G%6[O2S7PO2S7QQ!%A`&g02PVS7R!sV$1{O2S7S!-7Y$7T!y6,!tT+Q5^Q7Rg02Q6S7U!-82+!t/%UO2S7VO2O5S7W!t1$!+Yg$2RQ!%@s,WO1S7XO2S7YO1S7ZQ!so,O2Q1Q!s6-Q7YO2O2S7[!tZ2!uX'1{!'-J&RnS7\!sn+5S7]!tO+Q1OQ!sB-!t2%!s6+Q7P!t2%^!t2:36O2!un+TI!s^,!u`&_!s^;=!tj$p,1EO5S7!+}^2E!tW$p,1E!tP+a!sp:6U!tP$g02UbS7b!u\/c!u\1b!u\2b!t|12S7d!t2:21!t|'NO5S7e!t|2N!t|'N!t|+f!t|;R!sp'CO5S7g!sp2C!sp'C!sp+h!xL;SQ6}O1S7iO2S7j!wK%Q!-?B,7VO2S7kO5S7l!t5,7Z!sJ-!v#%!sZ/!yi&m!+'M$WBg02Xa!sE'p,1Eg02Z=!vZ/1SQ1r!$Ln$n!tp%O4!sd%Z[S7og02\:S7p!sj-N!sM&3Q!sE$]US7q!sE-C!sE'!tY%rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7!}Z$|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84!#72I!++?-5!++?85J!sD/!#72@K!#72-K!#72P!++?N7NQ8!tW$7QQ83!ubJ!'zB-5!'zB85N!sD/!ubA!'zB-5!'zBP5!'zBN!uY%1MQ7TQ8!#AGJ!'pm-5!'pm85R!sD/!ubA!'pm-5!'pmP5!'pmN!uY%1MQ7WQ81!ubJ!'gw-5!'gw85V!sD/!ubA!'gw-5!'gwP5!'gwN!uY%1MQ7[Q80!ubJ!'_e-5!'_e85Z!sD/!ubA!'_e-5!'_eP5!'_eN!uY%1MQ7]Q7~!ubJ!'X7-5!'X785^!sD/!ubA!'X7-5!'X7P5!'X7N!uY%1MQ7^Q7}!ubJ!'QE-5!'QE85b!sD/!ubA!'QE-5!'QEP5!'QEN!uY%1MQ7_Q7|!ubJj!ub/g!ub9f!sD/!ubAg!ub/g!ubQl!ubO!uY$1MQ7`Q7{!ubJ!+t<-5!+t<85j!sD/!ubA!+t<-5!+t<P6!+t<N!uY%1MQ7aQ7z!ubI6!+t<-5!+t<85n!sD/!ubA!+t<-5!+t<P6!+t<N!uY%1MQ7cQ7y!ubJ!+t<-6!+t<862!sD/!ub@6!+t<-6!+t<P6!+t<N!uY%1MQ7dQ7x!ubJ!+t<-6!+t<866!sD/!ubA!+t<-6!+t<P6!+t<N!uY%1MQ7eQ7w!ubJ!+t<-6!+t<86:!sD/!ubA!+t<-6!+t<P6!+t<N!uY%1MQ7fQ7v!ubJ!+t<-6!+t<86>!sD/!ubA!+t<-6!+t<P6!+t<N!uY%1MQ7gQ7u!ubJ!+t<-6!+t<86B!sD/!ubA!+t<-6!+t<P6!+t<N!uY%1MQ7hQ7t!ubJJ!ub/G!ub9F!sD/!ubAG!ub/G!ubQL!ubO!uY$1MQ7lQ7s!ubJ!#Qv-6!#Qv86J!sD/!ubA!#Qv-6!#QvP6!#QvO!uY$1MQ7mQ7r!ubJ!#Qv-6!#Qv86N!sD/!ubA!#Qv-6!#QvP6!#QvO!uY$1KQ5kQ26Q5y!'_E'f1Q3xf0O1O4g02_3S85O3S86g02`U!&Qj=p,1L!#[l%f2O2S87Q3xf1O1p,3HGAg02b8!seB!#e'9!,=|$KQ1K!ty4f0O4Q85O3g02cYS88g02di!t5BO7S89Q87f1!vK'i2?1w!vP$?i2@1o!s1$@S8:!we$!->6$Kp,1EQ1OO3O1S8;Q88Q89!#ab$n!sn'Q1MQ4Z!'Mh$1JQ1?!s4'O1S8<Q!#\~+g02fLS8=!sF'f0O2S8>O3S8?!t$+!,\,$xg02fnf1O1O!'6+'O2S8@!u3,A1l!u$$A!tN28<Q!#]z+Q!t,%A!t,+CQ!sj,!se&8;Q1l!#h|'E!t=,Q!,B,-!#dX$!yc'!yw%S8B!t#%!xq'4O2Q3xf3O1O3f0Q8:Q8Bf1f!y'$6O1f5O3i2B2_H!zY$Bi2C2AG!s2$C!xE$2n20110!s#$12!s/&i2D1HpB212DO:i2E3Hin!sZ$E!s+$?!s+$@!{=&86Q!x~$hLp!'h%>Q!zg+!v'0?!xr%!z{$Sg02i^!#k9&3RNG!zh:7!#ba$k;S8C!sU3Q6gO4S8DQ1M!w-$QQ1OQ7nO2Q!sR4!yi$4!~O1!xG,8?!sX5NQ8@!sX-!xy28A!sX5C!sX58;g02l[S8E!tX-1O!v5'!xW'F!#5pIX!#5p-U!#5p8T!sD/!#5p@U!#5p-U!#5pPZ!#5pM!wh%5Fg02mc!#pu,!x,%G!xP%o3!s@13S8H!xG$E!x_13S8Ig030P!s=4JO2S8KO2S8LQ!vqL!%5@-6!%5@86X!sD/!vqA!%5@-6!%5@P6!%5@K!vw,GQ8L!vC$HQ8K!ukM!%$|-6!%$|86\!sD/!ukA!%$|-6!%$|P6b!ukU!ub$1MQ8IQ8J!ukM!$ub-6!$ub86`!sD/!ukA!$ub-6!$ubP6f!ukU!ub'1!,Q`%GQ1}Q6g!#zl$8MO2S8!#{^&6g!#y~%21!t`$2k!#>%&!s/'1!&>@&7Rf1Q6[O2Q1O!&>X-7Rf0!s>2Nf!/OI$2!t4&7Of0O2g0322!w5%memf1Q1_f!#Yw$!/G@%O2i2F3RHI!uO$FO2i2G3RLO!s5$GO2O2S8O!sv%!,6r$8Pf6Q8NQ8Og033GS8QQ1TQ6WO2S8R!#82%1TO2S8S!#x^%6WO!'sB&6XO2S8!+UP/S8U!sN&!s\%VQ4Xg033oS8W!t$%!#@C$!#;S$H2Ha!ti$HS8XQ!sS$!t4'!t%$!+;8+!sI$Zg034SS8[!#45$!sI$\!#xS'GO2S8]Q8Y!si'T!sM-^!xR1S8_Q8[Q1_Q7!+'p-8`!sU&!,zj$OQ8`O2!sx/Q!sH+b!sw3cQ1]i2I7__sat97pB212Ii2J!s7&8!s7$Ji2K!s7&!,'6$Ki2L8!s7$10!'hT$LS8d!,7q~!,7q]!s/%!'wP$gO2S8e!+,?&!{}$fO3O3S8g!,8/i!so&!,1Q&!,AS0!u#H8eO3S8h!,2@08i!,8gh!~d%j!,8g28j!,1q4!vK%k!,8jG!~T&8]p,1G!+;g$!,1S+!#EA&M3WG'!s3$M!#EB<Q8Pg035Dp!&wYA!%\+$!'r10p,2HAp+06dp+06cp+06b!#>:%!#7X$!zb$!z\Z!'~LEk!wt+l!xbI5o!xT$!s^,m!xTCS8n!xE$QQ1O!#L+$!-&5$Of!~h$p!wo/S8qf!w`$p+01KO2!wZ/!'uF%!+%:e8e!'tYB!#6u%gO!++v'!s+$>S8rf0f;O!+B=+6c!#Cz'g036]!s<&d!s<&g0389S8s!#9t$Q1}Q7SQ7R!#;%+tO2!$4w$1K!#:C$f0!$7%$8ui2N1z!vb$NQ!sh%1O!sM+!st%f0Q!sh-OO3!sU&5mQ7Sp+01BO6Q7RQ7O!sI$g038W!th&Q1{O3O6!yw&8nQ!wA/L!wA28rf0O8!+EU'!uU+!uk$96p!'$;Hp+06fp+06e!#@G$!$24%k!ve$fDQ7iQ5^!/TQ%!#Tk,Q1OQ2^O4!s7,7iQ3xQ5^O1S8vO4S8wO!/Tx&!s^0{Q1{O4Q8wO3S8x!sH636!t$%!sH%y!sH7=!sj/z!sH66U!sj/{!sH621!sj/|!sj7R!sH/}!sH67i!t4/~!/Vz$90O2S91O2S92O2S93O2S9!s?$5O2Q2@Q8xQ95!s/$yQ94!s/$zQ93!s/${Q9!sJ%|Q91!s/$}Q90Q1dQ!t,$Q25Q5yQ8wO2!/G00!/Wb$!sA$Q85!/W0$!#4T]!#4#Q!,L]07iO2S96O3S97!#:]&!#4=B98Q1KQ!#43&!#9/$!sn%9O2S9:!#4>/9;!{{,M!{{3!#7Ay!#<7%!,Wt$tQ1<O3S9<!#6o&9=!#=3N97Q5;O3S9>Q4oQ!sl+!vCC!z3$!#<n%6gO2S9?Q7PO2S9@!s>%Q99Q2^O2!s<$!vP/!vM,I!#7e2!s^$7jQ8v!s^&efJOC!$GW'6e!~o+O5g03:PS9A!$>/0!#8Ql!v|,0Q1:O1O3S9B!#8dH7VO2S9C!#8g0!&hg-7kO2S9DQ1QQ7k!$BZ&9Eg03;7S9F!~/&!#8;&7kO3S9Gi2O1v!wC$OS9HQ7k!+=S%7kO2O4!#LR%9H!#Lf'9H!#P-I!$$Q-6!$$Q86j!sD/!#P-@!$$Q-6!$$QP7!$$QN1KQ9G!#;=%7!+42$!y>'m!y>%f0O!zl%Nf6f1f0O6!sI,l!sI&1O5!sj0!wj'f0O2S9IQ1Qf0!x?&JO2S9K!sw+2f!'R-%!sV%!x1$LQ1Qf2!x@&g03;Q!w#$!#;8'+06mp+06S!$Om,6n!&d~&6RO2S9MQ5bQ1L!sR$O1!{O$=0S9N!tl$!s=$nO1!ue/70Q!s[$!ue-!|q'6g!uj/o!sN%p,1G!s}%L!sd$!tl/op+06U!tl-70!tl'3=O2S9O!tl$!xW$o!%ys%g03?5Q!/`b02g03?WS9PQ2ig03@:!sF3S9QO2Q9QQ34Q!sL$!zhF7:!/]x6!,aQ-!s/'2}!%rY'!s$0S9R!%mC$9Sp+07!$$\$S9T!{V-34Q1=f2!t8H2!,bP7S9U!t3&V!st%g03@WS9W!vV%7!+,Y-7!+,Y,!t@3!/`O4!s/-7J!tI7!tO'X!tO&Y!/aI?!%y^$!/`g69Z!sg&[n0!#L2%20000!s401!va,!~p@7!$+?-7!$+?&S9\O2S9]!~vH!$+E;S9^!~y,f1!z+%A4!yc<!xY09V!u80!sq04f0O1O2i2P2H0!s<$Pf0O1!uN$JQ1Kf;!#HS$9_f1Q!}S$f<Q1KQ8ui2Q4hc3!sq%Qf0Q7kf;O6!#Hc&k!s^$g03ASS9`!$Qe39a!#s''Q7V!t2&bO1S9c!s<&!|W/}Q2\Q7VQ6T!so5dO2!#8j$!vU&S9eQ!#;u2O2S9fQ9CQ9E!sK'gg03B4S9h!sP5iQ1Q!tc&2S9jQ1M!s7&7k!#Si$!uS%!#r,'S9kg03B[S9l!ss5mQ9b!uH&9d!#m1,S9ng03CAS9o!s[5p!s[,7k!$Tu-!sc+q!st$!#7t%f5Q25g03CgS9rg03DMS9s!#=8&O2Q9CeS9tO1S9uQ9K!#>z%!#<k%KQ27Q4Yg03DnS9vg03EZS9wQ1Kg03FCS9x!s1&l!s-%GM!#]Q&9yg03GkS9zQ1KQ5^O2S9{O3S9|Q!sf$Q!sa$Q9yQ!sH&]O2S9}O3S9~!s9&!+cH'S:0O3O3Q9v!sb'!sY%_O2S:1!s:'{Q!sM%S:2g03HTS:3!sA&:0!sx'RO2S:4O3S:5g03I@S:6O2S:7!v#$!ua$!t3-!tx+~Q:4!tO1!tD/9}!sB$!sk'!#BS$!s9$!#BW'!+a:$6f1!,j%%3O2S:8O4S:9!#G%C!s=8g03IlS::!#G\T9Bg03JPS:;Q5o!#Fe&6S:<!#GUIkQ:;!#G[%!,jY$9B!,j\&!&}0%2S:=O3Q5:O3!#Gm+!t'+!#YzV:Q!t|/S:>!suDd!t4Tg03K7!uX$!#Fq-WO1O3S:?O2!#Zm/!vBD5pQ:?!#bP+!vyN!u]-@O8O8!#aSG;i2R4__x!#W~$RQ!}t+9bQ2!+u%&:A!#7[%!#61+f3O2f2!#5t+!sG&!#lf-Q7Zf2O2!#CY%Y!#=:$!sL$3!#7>$:B!#:X-!#:;,!,lt-Rf0f4f3!#4[,f9f:fcO6!#Lj-!s+$P!s+$0i2S1q!s1$Si2T2H!uq%Ti2U2H!#MG$Ui2V2H1!s2$V!sa-Di2W2E!#K=$WO!,~Q$WQ2gQ9_O1S:CeQ:CQ9`Q1_!#[c%<!uN$Q7VO!uX%Q7PO2!#9w,P!u_&DO1S:E!s<&!sd+=!sd2S:F!v~'PQ6TQ:F!$fB%Q7R!s3,!w8+9A!s;'!#MN&PO2S:G!#M>,R!t;,>!t;4H!sW&I!sg%:I!t/&!t,'hQ!sI&Q1Q!uA&2S:J!#:U&P!t,0?!t,4K!t,&L!#:z$:L!#:z/Q9lQ!sI&Q:D!v8&6T!sw,@!sw4M!t[&!#;1'Q9oQ!s<'!sj+!tc/A!sj4!$j~$Q:N!sj+6TQ!s<'!sd2B!xK81K!xp$}fC!sE-!#?C'1}fD!t9&O!#?E/:!#;{'7R!s3,!x:0!s;%Q9C!x/1}fE!sx&P!#=\$:Q!ww&Q!sl&!ww-!sI%Q!#?C/!sj$F!sj&R!sj&S!w\&S!w\5!sI%!#>h+6TQ1}fG!sg&T!sD%!wL2T!sZ2!tC%H!sZ&U!sD%:U!w<0!s<&!sT+I!vo-1KQ9uQ9Kf=Q25Q9rQ!#?^%!{u%:GeS:VO1!#PL+8O2S:WQ1Qf8!sK'!#4x'!#?t,!#=9,!#?&&:1O3S:X!#=P2:0!sI-4!#_~'!#?-2`O2S:YQ:2!#=]5!#=[2!-$_,4O2S:Zf2!#YO&O4f1!sG05O2S:[f3!sG,O4!#>-XQ!#=6K!#=0$:Q:?O3!#=A<!u1$\O3Q:=!#=<N!tj:!#?mV<!#;3/O6!uUHg03KZS:]!xJ$=!uZ9<!uZ'7O2S:^O3Q4k!uZN!uC::>!tq/!#?\k!#f,%5:!#??G5:Q5pQ!#_g'!#??,!u+;@O6S:_!#?-$!#?0H!#?$$i2X4__x4!s4$Xi2Y4__x!sN%YQ!}J2!#?>&Q1}!#>a%!#?F+5O2f3!#5x,:D!#?v'!#<6'f4!s[0P!s[$!#6U-:B!#@S,`!#35+4O2Q1Qf4!#7:&!#?}$4!#@K$!sX,a!#?z'!#@4C!s+$X!s+$Yf0f4f;f3fMf:f9f@fAfJO9!#@=,Pi2Z2H!--'$Zi2[2r!#?Z$[i2\2q!s2%\i2]2H!$&J$]i2^2H!$&g$^i2_2H!#A3$_!sh'`2H!wW%`!s+$!sh%S!s+$T!s+$U!s+$!#@z/!#@5,Rg03L=S:bQ6Uf<!#;0'!$GF$:ceQ:cg03MK!#W6,9\O2g03MmS:dQ9]Q1NQ9\!sF,O2Q!#ZN'!sU'O3!s:,!'%<-7!'%<-4Q:d!#XH+!%D~-7!%D~&S:e!#:[%e!sM,!#f5%!#^?A@Q!#]O$!%?o3!#]L&9YQ!#ZR2!sV,!#ZD@!%@%-7!%@%P7!%@%Ef1!t9,!+[1-7!+[1&S:f!wY$NQS:gg03O2S:hg03P@S:i!#bk%<g03QLS:jp+07?g03RVS:kQ!#;e$!$H#$!s0%Q1c!s9'!$&3$!s=&!&[,&!sV+G!s0%fA!s^'!tb$;!sH'!u#&!s6$8Q1K!#R=$!s$/g03S3S:l!s0$T@S:mg03UIS:nO4S:oO3S:pg03VSS:qg03WaS:rQ3Q!s%i5rO1S:sO1S:tO1S:uO1S:vO1S:wO1S:xO1S:yO1S:zO1S:{O1S:|O1S:}O1S:~O1S;0O1S;1O1S;2O1S;3O1S;4O1S;5O1S;6O1S;7O1S;8O1S;9O1S;:O1S;;O1S;!#b6$`O1S;=Q5bg03XoS;>Q:rQ!sL%?g03Z=S;@Q6!#Wt$;AO4S;BQ27Q:hQ!v/$[KS;CQ;A!$:H$;DQ1t!uS$RO1Q;@Q1OO1O4S;E!sZ%g03\YS;FQ4xg03]gS;G!sL'!sT/H!t0+Q;?Q6RQ5bQ!w=/!u6%IO1S;JO1S;KO1S;LO4S;M!s`&;FQ3AQ;GQ;L!t#/N!sE/g03^YS;Og03_KS;PQ6WQ;LO2S;Q!sZ/R!t[-CQ;>!sy&7i!~T$!um%S!um:T!t]1O!uc7U!t--L!$%Y%!uc%!uN%VO1S;WO4S;X!sP-<Q74!v5&!uz%YO4S;Z!sH06[Q5b!u$$YQ;@Q6U!x3%[O4S;\!sP1R!sP'CQ;[!$?@$;@!0[_$;]O2S;^O4S;_!s[1j!s['?!sS${!t,%`O4S;a!sP05e!t,-`!t,&!s}$bO4S;c!w{4PQ6[g03`YQ6UQ;WO2O2S;d!vT/e!tY1~!t/-!t_'21!t_%f!wk&g!tB&hO4S;i!sf-g!x+:j!tf'H!xq4!t/$!+W+%!t+%k!sk:l!sk7?Q21!{;,!xQ%mO1S;nO4S;o!sP03=!sP-!sK$pO1S;qO4S;r!vX/g03agS;sQ;q!tr$n!tU$T!u{%tO4S;uQ28Q:hO1O3S;vO3S;wO3S;xO3S;yO3S;zO3S;{O3S;|O3S;}O3S;~O3S<0O3S<1O3S<2O3S<3O3S<4O3S<5O3S<6O3S<7O3S<8O3S<9O3S<:O3S<;O3S<<g03bYS<=!#8T&Q1}Q1cQ;=O2S<>Q5bQ9MQ9Mp+01f!#wt%9!$`5$!#h-$Mf0!$4g'!$&rG!#K-D!$,7'6RO2S<?O3S<@Q:;Q<@!#~cA!#EI$!tl,!$%y$!sl$AQ<AO3!$%],SO!#['$!$%X&7R!uO$!$Kk$\Q1{Q3x!,HI$<B!{J$<CO2g03cmS<DQ9MQ<C!$,[_!#IM88m!v@Bn!$,u00Q1q!yI$<E!#`p&<FO7S<G!#Jv+!#J_[!w6-!sS?<@Q5p!$-],!$-_HMQ9IQ!-]n$3_O2S<HO2S<I!#X/+!$DC$!x'$J!#W|$<J!#\u/!x;/p+05eO2S<K!xC/O3O6O8Q2kQ4Z!0I6$<LQ<LQ!$Pb%?Q<LO1S<Mg03dPS<N!{k&=Q2>Q1}g03eVS<OQ!#AJ$@Q!#AEhBQ!#AE-<!#AE1<!#AE<Q:lO3Q:mQ:nO4S<PQ;<O2S<Q!}c$O1Q5bO4Q8=Q<Lf0O2S<R!'jW&g03f`S<Sf0O1Q<OQ<PQ;AO2O3O2i2a2bs!w]$aO2eQ!#D=+Q:oQ;BO4eS<TQ:gQ:hQ:pQ;EQ<;g03g]S<U!sQ'!$$R$c!#3,$4^Q!$NY&!|$tfO7S<V!{@+!$F=D!s+$7S<W!$Ke&MQ9If1O2S<XQ!$F<0!s+$7S<Yf0Q3e!yj,3!yg/S<Z!$4ummO!$4bG3c!$FH3<[!#4&_v!#[=I!#3s36x!#3s$\!#XH+!~HD4|!~E$}!%VG+!sl$2S<]!~$:4j!$9t0S<^!ueI!#5@U4k!#5@/S<_!#5CF4n!#X|+!#5AF1Nf0Q<AO2S<`Q1QQ<AQ4{!#4x%!#:/9O:Q2kQ!#4^-<MQ!#4Q2!~+'DO2!$Si$!,&@'O4Q!~_,Q!~Z1!#A7%2O3S<a!#PU%!~\7E!~\$b!~\-HQ<:Q5m!s|'O!sM$!su'S<cQ<cO3eS<d!sq3H!sq$e!sq-MQ<9Q!#?^,!$5V'p,1Gf<!#?R$p,1GQ!#=e&!s?$!#?Tn!#yl$k!#?;GS<f!tW+f0!tU%1!s>$g!$7y$!#?53!u2$<CO2Q<D!s2&!}k_!$Di-!$H[D!#?DYk!#=`1S<h!#`qDQ1KQ9@!#4[$f!'~&%!$<]'!#=F0!~J1Gp+01`p+01d!#6e0!#=N+!{fJ?O2S<iQ6R!#;O+!{d<LO2S<jO3!{_>M!zl$k!zl-NQ<8!$M?i:_!voG8o!z&&1!#bX0!vc9dO2S<l!z?0!#`Q'!}\&LO2!}T$O1!ue4N!ue$m!ue-RQ<7p+01Z!sj1Q!sj&!sh4R!sh$n!sh-TQ<6Q!#>a/GQ6gQ7jfG!$W\-Q!u+28r!w+`i!#:wH!$Nc$!#:dO1NQ9!-n-$S<oQ1NQ8kQ!#:_7Gf!$^92!#:Y~oQ!$SB'S<p!#p+A7Q5pQ8h!#:YU1}f0!$Sn$<qO2S<rQ1QQ<qQ9?!#:c1G!#:c]S!#:c;!#:D?T!z:$s!z:-UQ<5Q!#9z4U!sO$t!sO-XQ<4!#9z-!$K>$AfAf?!#9v$fA!#8C+B!#9r3<fQ<gf0fC!#8J3fA!#PX/8v!#PP$uO2Q<DfAQ<u!#PJ~!#PJ:k!#rG/S<vO7S<w!|A+<w!#88G!${-$pQ1Qf1!$#L/!xu'fCf@!{i1!#7vMj!y}$O1Q5^!#7k>W!#L,$!y'<X!xZ$x!xZ-ZQ<3!xZ0!'E2/!s/+p+02X!#X7%!sC+!#VO'!s8'!xy;!'F&+1S<y!y'2!sv,!#>T%!s7/!x~~!x~;!/+J$!#V7,zO7S<{!x~,h!#TwO54!#Tw%|O2S<}!y<0!%s5$<~!y?1!w;/5QO2S=0!yLZQQ74!#>9EY!yLBZO4eS=1!yL-\Q<2!yL/!'}i&Q6Vp+039!y@&6V!y:,6V!#^Q~UO2S=2O3S=3Q:;Q=3!#^QW!sl$4Q=4!#FE&Q!zl56V!zf+!s1$!z`_!yl-!#\}\!ub-!sS?=3!#\}U!zn%!#\g-!vA$5!#\g$=5!#\g5Q!zl^6[!zlF[!zlB\!zl$6!zl-_Q<1!zl0!+6X%Q6!,DE$!zl'Z!zl-Z!zl-!,yi%Z!$9A$6Z!xo,ZQ<CQ9`!{O${!$?n-1{Q1OO3S=7O1S=8!{j+!$&W%1{Q6T!s\'S=9!t$&!s6':!$:F0!t+'!%/x%!sI$;!w_,=:!wU&:!sB$O!$:<,!s`/!t`$2S=!%J/$!s7$!s`%N!s`$!$:21!s`'=7!u2&=9Q!$9x0!sH5:Q6V!sH+=9!s:&!$=U$!$%`$H!$%`%S==Q!$B|'!sA%IO2S=>!$Bl/=>!$9P&7R!s3,!t0'S=?Q9A!s>'S=@Q!$Bg1!s~%JO2S=A!sJ&B!vH&B!zw0S=CQ9hQ!sL+DQ!$BR1!sp%KO2S=!&-[$S=F!vX&F!vX0S=GQ9lQ!sL+H!$BH/!sm%LO2S=I!$+_+!s`'JQ9oQ!s?&S=K!$B>/!s`%MO2S=L!s`%=L!s`,M!vK$!s?%S=N!sZ0N!w8+O!wP$aQ9eQ9fQ9gQ9iQ9kQ9mQ9nQ9pQ!$W/0Q9`!#Vd$!z+$PQ!{&'!s;%!{',!sK-QO2Q7S!wg/RQ9A!sG-SQ!zu/7SO2S=T!w+$S!zx0S=UQ9h!s_-VQ!zt/7!$B$%7!$B$0S=WQ9l!s\-X!zY-Q!w10YQ9o!sO-Z!sO,7Sp,1G!sP,[!sa$K!t:$!$Z;$!$AQ+!u%%Q=;eS=\O1S=]!#>4&Qf0!sD&S=^f=Q9tO1S=_Q1MQ!$Ai'!$pQ$=`fEQ:VO1S=a!v9+f@O2S=bQ1Qf@!#>c&=cfMQ!t5%d!sO,HO2S=eQ1QfH!t?+f!/C6-!/>F0!s%7!$C+$!$Yu'!$BD$:zO2S=g!s:1yO2S=h!s:03VO2S=ig03i9S=j!#js$i!/OT$!vy$kQ:4O3S=lO3S=m!#ku$6O2S=n!tG:!s\$o!$Da2=hO3S=p!sQ1sO2S=q!$Dl&YQ!t3%r!#m+&!t5$s!t5&!s/,n!s/4!sJF!tt+!ti+!t[25aO2S=t!tR$!tM-u!so'u!t%^rO2S=!$G+1bO2S=w!ur,!s/&1!tO+!tU0x!t:E=!$^l4}!ss&S=y!st0z!vi`!sJH!vVF!uK+!t^0!$J$&!s$aQ!$Jf6!s+&!#o7$f9!s6&:[f9!$JQ-!s?+!$KI49O2S={!sU/!s23!t003!s]&!w:$|O4S=}!t/$!td8!t5-8O2!t2?!s2+2!uH:!s6'4!sv&7O2S=~O4!s$%S>0!#N6Y!#FIE!$bz+9O1O2S>!-6G&S>2!/N#:;O6S>3O7S>4!$Ij|!tg%6|O2S>5!#H=G>5Q5pQ8f!#gZ+>6!$Nq~!$Nq18f!$Nq1S>!%F?P!wP%~O2S>8Q=2!$Nz48fQ4kO3S>9Q>5O3S>:!#am+!$NuX!vnA1!uG4;!t6w!uo&WO2S>!$RU0S>=O6S>>!tD}6wO2S>?!u_4@!tAC!sHE!{a]>!%6d'>A!}:;<O6!$jW-!tQ:c!v6V!zK/VO2S>BQ4mO3S>C!tj$8!}BH!sl%>8Q51O3S>D!sa$!$TG5!u/t!$XK$!u5%3pO2S>EQ:=O3S>F!s-&G!u=N!u/&F!u/~KQ!t`&B!t`IC!t`S!uVE!%S3'!sraC!srm!%Ve%bO2S>HQ5pQ:=!{y+I!}/w!-[:%0O2S>J!w$0!ukBE!uk0!umF!~t]!zq'S>K!~t;=!~tH!tQ]!#kx'>L!tQ;>!tQ1!#>>\!#bM'pO3S>M!tH+N!wXBM!#_[3!s$=S>O!$a1R!s+$X!s+$Yi2b4__x!sF%bi2c4__x!%\8$ci2d4__x8!s4$di2e4__x9!s4$e!s+$!%\`%i2f4__p!#^7$fi2g4__p!$b7$g!#P_J!#QS'7O2S>Pf9O2S>Q!s=,9O2Q1Qf9!#Qg&>RQ=7!$a9+>S!#ei+7!&`x$!#Vm&f3O2f;O2S>T!#\U'!sR$f:!#~L0S>UQ!s%%9_!$cJ,!tP'=O2fAO2!%}D'f;!$8[$<O!%^u&<Q3s!t:%!sM-Q1_f;f:O2S>Vf:O2f=!sV+=!/q6$>V!sW4<!u#%Wf;!sW3cO2Q>W!sW%!s:$?!/q{+!s8,c!s8+QQ1bf!0[4%!/j}$1_f@f?!sh&f@!%a2%!u^,CO2S>XfJ!s:%>XfL!sD-Q1}fA!+zm$>Y!t-%>Y!#fN2!s+nS>Z!sA8!$fT=!s+$b!s+$c!s+$d!s+$e!s+$!%cA%!s+$f!s+$gf0Q3eQ3uQ1Qfc!$u+%QfD!uK$fKfDfc!%6^-!#pt'!&$j,KfLf3f2fQfVfWfXf\f`p+04bp+04dp+04fp+05Ip+05Jp+05hp+05ip+061p+06EONS>[!#iu-!s+$!$g'$_i2h3H1!#{Z$hi2i3H1!$g{$ii2j2r!#xi$ji2k2q!s2%ki2l3H1!sq%li2m3H1!$hm$mi2n3H1!$hn$n!sk'o3H1!$iY$oi2p2r!t9%pi2q2q!s2%qi2r3H1!#3V$ri2s3H1!#3i$si2t3H1!tG%t!tr'u3H1!#l=$u!s+$!uR%\i2v2H!te%v!s+$]!s+$^!s+$!$jA%!s+$!$j5-!$jG$!$j;4D!#m9P!$4:F^!#m9A_O4eS>\!#m9,aQ<0!#m9/!+\K%Q5cp+02m!#m9%5cQ1!#m9&5c!#u#w8fO3S>]Q:;Q>]!#>5'!#ttM1{O2S>^Q>^O!$TGA5c!#o0'!s1$!#ty_!$Rxf!ug-!#<D?]!#tyV!$Rb2!vF%!-g_%>_!#5Q2126Q!$RU:!zfGj!zfF`!zfBa!zf$`!zf-cQ;~!zf0!+]Z%Q6np+02i!#ty&n!y',6n!#ty4n!#sw%n!#ty+n!#ty%5c!#r5%!#tc&5c!#tc/!sF&S>a!sj%!s6+b!#tc0!sn+!#la,>b!w4&b!#l^/Q9h!sU,!#lW,!sU%N!sU$!#tM1!sU+!#l#&>a!#tM1!sH5bQ5c!sH+>a!s:&1KQ==Q=?Q=@Q=CQ=DQ=GQ=HQ=JQ=KQ=MQ!#p_$!#pMR=PQ=RQ=SQ=UQ=VQ=WQ=XQ=YQ=ZQ!#mk0Q=]Q=^Q=_Q=`Q=aQ=cQ=dQ!#l4a!#l%'!#kv'=qQ!#kF$!#fE&>c!s[4!#g;4wQ!#fz0>d!s[?!#kB$!sP&e!sP&!t6+!s/,!sA+d!sA3!u7>:0!#lO$>f!t3-g!sp4e!v%Fw!#ia3{!#jV/!t'&h!sz'h!u/=g!uS4!tX4!uwP!uH>!t^K!#iyhS>i!#8L'!#fqD!#eRD!#d+[!#c>P>BQ8f!#c3$!#bo6!#Mx`!s+$b!s+$c!s+$d!s+$!#MX/!s+$f!s+$!#MHK>QQ>RQ!#Lg-6!#4j$!#LV,!#Gd~!#Gd$Q!#F8<!s+$!0CS$i!s+$j!s+$k!s+$!$K0$m!s+$n!sJ-o!s+$!0Ct$!%IS$r!s+$s!s+$t!sz-!#E2/!s+$!#E+~!#E+65e!#=DEb!#=DAcO4eS>j!#=D,eQ;}f4!$PB3d!$PB<e!sj$!$S%-iQ;|!$B?/!+`a%Q72p+02Y!%l:&!&%d+Q72!#>037!$/l%72!#>0'!s1$Q9`Q2!&%b$S>l!#>3+22!#>3/!sI+m!sm%!s6+n!$'u,>oQ9A!sA,p!#>90n!#>9%n!#>9/S>qQ9h!s[,r!#>?0n!#>?%n!$'p0>sQ9l!s[,t!#={,m!$'o->uQ9o!sN,v!sN-nQ2!u0-w!s_$!s=$1!#>N~!#>N~!#>N/!#7d~!#7d~!0Gp&1O2S>xO3S>y!#7r~!#7r~!#7r+21!#7r~!#7r~!#7r~!#7rz6~!#7rEh!#7rAiO4eS>z!#7-,jQ;{Q!$wC422!$wC$<ZQ<[Q!$p`~k!#hW/!|'%{!#hW'|!#S9A{!$pn[!0OY$!}G$}O2S>~Q1QQ>}!$pxpgO!$];WjO4eS?0!$pY/;zQ!$ox/lQ;y!x#69O!x#~!x#>!0\B%=O2S?1O3S?2!x2'?3!soA?2!x2a!tB%4O2S?5Q1QQ?4!x2qk!x2Yl!x2$6!x21x!x21oQ;w!#A;-!/[0,7;O1!s0,p+04!&/I&!sE-!#^_'!%+K&!$\X;!%J''!#^m4!sv,!#Ay&!s8/!$bX~!$bX?!%3|/XO1!%XN'S?!#xQ-!$\eDS?8!yJ&!$EZ'ZO2S?9O2Q!$\R0S?:!vI/p+075O!$byZi!&\k$!#7XBn!#7XAo!y]$;!yK-rQ;v!${Q/!&1@+!y+%!s0'f;!yH'[!yH5[!yHD[!yH=[!yH4[!yH4?8Q!vm%[!vm-4!vm^3=!vmFq!vmBr!vm$<!vm-!%A@'f0Q1Q!#L:&qO2S?=!s4'tO2S?>!su6uO4eg03jKS??!sw%O2S?@O6!s$Og03jlS?A!t$/!%CS%BQ<<O3O4S?BeQ?Bg03l9S?C!t9$!tX'=Q<PO3S?D!s['u!s/'!%DB'!sv+!%EP&!%Eb4!%Fa+!%G6&!%H#'!%Hd+!%IB&!%Iu'!%J['!%K6'!%Ka'!%L<'!%Li+!%MV&!%N;+M!tU4!%P,%Q;B!w^'!#ZsD!s$,S?EO3S?Ff0O4Q!vp+=Q<PQ?FO4S?GeQ?Gg03mMS?H!yX$=!%XH%AQ1^O2S?IQ2?O!&g/'!sD-!xI$JQ2DO3S?K!sG6yO2S?L!3#1,S?M!sM6|O2S?NQ2!w{$OQ4XO2S?PO2S?QO2p+073Q?HQ?KQ?Qp+072!s4$MQ?Pp+071!s4$OQ4Xp!&=%$]!$EX&!t8,?IQ2>Q!%?0'A!%?0iCQ!%?0-=!%?01=!%?0J?RQ;<O2O!-&f,=Q?J!u%&?RQ;]!sD4L!sD-?!sD4N!sD-f!sD&4XO!%]M%S?SeQ?Seg03mhQ?!y#$!%[j$e!$TF$o6S?TO2S?U!&SI%?TQ1TQ;<O4Q27Q!s=0oQ;]!s=6xQ;?!s=6{Q;fO4Q28Q?U!v5,S?VO3S?WeS?XQ?WQ?HQ1MQ3a!'ct$!1e>4!s%~!s%Q!0|EJS?Y!sKE!s$=S?ZO1S?[O1S?\O2S?]!$'e%!#u='cO2S?^Q1QQ1cQ!sJ%_O2S?!'jY&4?!vj$!{=&65O2S?aO2S?b!sG&3oQ1Q!{P,!si%!s|$!$\3$MQ8]!wU%G!wU4!&E91!s%~!s%=r!vdE!s$cS?eO2S?fO2S?!'ka/fDO2S?h!$,Y$1SQ?YO1S?iO2S?jO2S?!1j<0!#33$>O1O2S?l!wy$!s8'!sc$!xY$mO2S?nO2S?o!sc1[!sc-pQ!%hD'>O1Q!s[%qO2S?r!#6B%sO2S?tO2S?uO2S?vO2S?wO2S?xO2Q?HQ3aQ?]!#@t&WQ!%HJ1hO3!#@v/!sN$!%Jur4fQ<FO7S?y!#\-I!#G1$lQ1K!zd&z!#G+'{!%KUH!%KR'f1Q<HO2S?|!$|U$!sv%}!#ZF37f0!1-t%!v56O4Q?HQ?`Q?x!s/$^Q?_!vI+!#\22!#qs$!#ta+iQ:5!#t5&?~!sE&?~!#r:-S@0!$\T8!$Yt'!s6C:ZO4S@1!$[Z6!sZ=8O4S@2O4S@3!&%B-O4S@!&$|C!$PtD!$RY\79O2!$RV2@5!t>C!sHE!$-J]!&=i&!$E2:6O6S@6O7S@!$FcC!$JEx!$J:$!$Pr%k!&+L-!u%;!vt$8O7S@9!}MI!v%%!t1+>HO3S@!#fJ+!s$,!#fCW!1-&7!s%$:`!s%$!$oy,6O2S@;f7O2S@!1[1$bf5O2S@=!sJ&!$AF$5f6O2O2f:O2S@>!#6]&_f6!$N~$@?O!$@kJ!#fL<!&{{+4FQ1QfF!&7G$@@fF!$?F,!&zh%spf:f;f?fCp+05Kp+05LO<!#7#~!#7#'!#]lE!%4T'O7S@A!y&I@:Q5pQ!#7F'!#7CT1Nf!1|''@B!x:$_f1!wg&CQ?\O2!#7R8]!+23'l!#7S7bQ?wQ?HQ4?Q?a!#;F14A!'#S'+05M!#;J~!#;J,!wIF!/x{'!&JYM!/ry-!wFZ4@!$JJ$Qf!/xK$!w884?!vS>!w;&dQ?vQ?HQ3oQ?c!#?[2u!%:&/T!#?`~!#?`-z!vj-!#>}W|O2Q!#>p:o!uJ?!v3&gQ?uQ?HQ8]Q?f!v3&!'#51gO!&v8k!%N^J!#BC/eO2!yXJQ1KQ<o!#B&%e!yA1!%NZ%N!#^,1!u|%kQ?t!s/$hQ?j!y12@@fFfC!y#~!y#0v!|kQ!vA&i!vAL!yY59J!|l'?i!|l:!#:w$FO2S@D!v'5!vb&oQ?s!s/$lQ?n!vb2!#K''@O!3hp$!s5,p+078!v|~!v|/?7!v|Xm!v|RS@E!w#/?9!w#+m!w#7S@F!w&'!v5,!vAB!w:&rQ4X!s/$pQ?q!w:6[!w:1[!sw-7!w:7Q@EQ!t\/[!t\-!sc>O4!#^4,!#^</!#AK%g040DS@G!#^>%B!#^>iD!#^>/>!#^>1>!#^>J@HQ;:O2S@!&WT%@IQ?\!$]7'!#RY&@GQ@HQ;;O2S@!%z-%@J!sO>IO2S@K!sO&!0;{$!sO9JO2S@L!sO&L!sx>KO2S@M!sO&M!#5o$!sO8VO2S@!+C>$Q@N!~}%!sO8mO2S@O!sO&O!{P%!sO8pO2S@!&ZM%@P!sO'!#`a+!s$'S@QeQ@Qeg041NQ@H!#`d%5kQ1!u4$RQ1h!03\%;:Q?\O4S@!xl$!s@0;!s@&T!s@4IQ65O4S@U!s@4J!sZ&V!s@4KQ?eO4S@W!s@4VQ?iO4S@X!s@4mQ?mO4S@Y!s@4p!s@&ZQ28Q@RO1S@[!yu3S@\O2S@]eS@^Q@]!$5g$eQ4Xeg042]!{l&C!{ljE!{l0?!{l2?!{lJQ@[O2S@_eS@`Q@_Q?Hg043lS@a!#ky%A!u,&D!u,jF!u,0@!u,2@!}sLbQ1hg045:S@cQ34g046FS@d!&;@%7KO3S@eQ3AO4S@fO4S@gQ1MQ!uM-!sh$Q!sc$Q@dQ!&@u$1!-kZ$sO1O1S@hO3S@i!sk&jO4S@k!skB?Q3=Q6[O3S@l!s^&!yM$n!s^BSQ1tQ!t>%o!s^&pO4S@q!s^BLQ7iQ6_O3S@r!s^&sO4S@t!s^Bg!t>,u!s^&vO4S@w!s^Bk!s^,x!s^&yO4S@z!#a0$@{O2S@|O2S@}O2S@~O2SA0!#a'$!#3_$6!%FZ%!&8}$7K!&P$&!#]P:!#\t,!#[Gf!#ZQf!#YEf!#X-P!$1R$@:Q<?O3SA1!#X-~!#X-1@<Q@=Q!#WP+}Q@?!$iZ$!#WNtHQ7VO2fH!#WK7<f=fAfEp+05Mp+05N!#WKo!#VZJ!wP+!'Ea%KO2O3Q!'BDN!#HX/@!1^A%Q@C!{r,!#VZBn!#Bd4!#kn'}Q<OQ@b!&81$A2!wp&!t3&A2!t3,O2eg047RSA3Q@bQ@eO2eQ34p-0g048]SA4!~T'fO3g049:SA5!~u-g04:DSA6!sL-SA7O4Q!sv%A7O2!&XB,101eQ@geQ?HQ@kQA0!~o,!-t/$9M!'a0$A8!$x@$A9!u+,8Q@h!u+&g04:aSA:!-~p17@O1O1O2SA;O1SA<!t%&3xQA;!s>%=QA:Q3{O1SA!{1'3|O2SA?Q8[!-uU'A!'Fg$OQ22!'bx-7!'i:1SAAQ8RQ8UQ8XQ8ZQ!'fU$3^O2SABQ!'fJ'3^!#Ao$1OQ3_!sh3C!'eg%!'f7$3^!'f7+!y7$HSAD!'f1/!sh0!sF$E!tF&6UO2SAF!tF,6UO2Q9C!t>1G!t>06U!t>5H!t>07VO2SAI!tA1J!tA&4DO2SAK!tA,4D!ua+!'_m/!tI$L!tI04D!tI5M!tI0!'`W1HSAN!tF&1YO2SAO!tF,1Y!tF+1Z!tF3P!tF01Y!tF5Q!tF0!sh0!sF$RQ8[Q!/%/&A!v~+c!'i,/d!tF3Tg04;FSAU!'5C3AV!yv'!'5=+2QAIQ9D!si1W!xJ'[O2SAX!xJ-[O2Q:!1h7/SAY!xJ1[!u_5Z!xJ1PO2SA[!ub1\!tA&7!ub$]!tA,7X!w&+7Y!ub3^!tI07X!tI5_!tI1Y!w&3`QAU!%]A+AaQ8]!wV'{O2Q=!'og0AbQ8\Q8_QAU!%a6%!v@$c!uJ&d!sa&AcO2QA[!tC'!%ab&]O2SAe!sR&f!uB3gQ8aQ8c!xb$!/'_%Ah!w>'s!xb0t!sb3i!s\$V!s\&j!sN'V!s\0!v\4kQ8[!#5Q&!sK&9M!sY/A8!sY1Q8[!/-`'A!%1;$OQ5!zN1m!t43m!$UnA!#;t2!%T+57Q1KO1f7!s6&:Zf7!%Uj/7!sO:!s6,:[!#Uu$!%U4==~!s|/!s202!s>1!t&2!%V6$O!&zlZ!#B_K>BQ<?!#tr+!#v0B!s}F!$G@-!/7q&O3SAn!t238mO8SAo!%Q1D!%PCD!%OGD!%NN}!%My<9O6SAp!vue5pQ:!&7G&SAq!tv[!%C{;:O6SAr!%C~[>LQ>3!sd->N!#I<-O!$agn!$a[0!$aRA!#6p$}f!#Da'8YQ9L!#3I&s!#4,%1JQ1Kf7!%?s1AtQ!s%%!sE%8!sE1!#Et'f:O2SAu!%?l$Q!%Aw%Q1MQAuf?!s0+A!#5a'1}f9!'xO%!#5#-!s+P!#KC<!$c94!$c,/!%<Y-b!#=T%v!#9@+b!%s|&Awfb!%<c<1GQA8f2fUfVfWf[f_p+02Cp+060p+06DOC!#I@$i2w!+$6%7!%;9$wi2x!s8'!%;X$xi2y!s8'!#Ip$yi2z!s8&8!$c+$zi2{!s8'!$OR${i2|!s8'!#oh$|i2}!s8'!yt%}i2~!s8'!z$%~i30!s8'5pB2130i31!s8'6!s8$1i32!s8'!u&$32i33!s8'!u&$33i34!s8'!u&$34i35!s8&9!u&$35i36!s8'!u&$36i37!s8'!u&$37i38!s8'!u&$38i39!s8'!u&$39i3:!s8'!u&%:i3;!s8'!u&%;i3<!s8'!u&%<i3=!s8'!u&%=i3>!s8'!u&%>i3?!s8%20!u&%?i3@!s8'!u&%@i3A5cst!'&T$3Ai3B4cstr!s4$BQ9`Q9M!#@p%x!$ts+9M!$ts/!sI+y!$ts$!s6+z!$ts,A{Q9A!sA,|!$ts/Az!|j%Az!$ts0A}Q9h!s[,~!$ts/!s[%N!s[$!$ts-B0Q9l!s[+B1!$tK+Ay!$ts-B2Q9o!sN,3!sN-zQ9M!sN,4!s_$!s=$!$sM'!$s;&!#49+!$9b19}!s/'!%v&'iO3Q!%04,!$9l+SB5!#@T'!'QCE!$69[!%Xn'Q5=O7SB!$t'~!$t'+5!#[F$!%hv+>9!%_K$B!'u],!#<+^!t5+4m!#W{$!%\M5!sfE!$gi'@h!#Xk3SB8O8SB9!#;+U7!#:Z0MQ9Lf3O2SB:!$t{/3!,3T$!%SX'2O2f4O2SB;!zF'!|9$}f3!%Q1-!s8&!#Vf'SB<!zs'=!#9HE7f0Q1Qf3!{h&>f3p,1Sf4f2f9p+057O7SB?!uU$!#ZS%!s+$!'P'%!s+$!'5pA!#['8DO2SB@!+5;'NQ1}QB@!u=,O2e!#Z-%@i!#Z~'Q!#Zy+jO3Q!#Zt/Q!#Zo+jO3SBA!#Zo'BA!#Zo5k!#Zo$nQ@~!#Zo+9OO2SB!#]o%p,1S!#Qk$!#fd/Q!#`3W!&l1,!}[F?!$%RW<!#Ud'}f1!$c0$2SBC!xm47!$K9/j!$$Xo!$JrK!|~16[O2SBD!#bn^?|!{r&1!w{,!uq9a!uq:!zg9?O2SBE!vm&!zg'E!t2,!zg-l!zg7m!zg>mO3SBF!zg,F!zg6n!zg%qQ@}!#bX27j!#SU$BG!#bX$BH!tp,G!|Y,QA<QA=QA>QA?QA@Q!#a91ABQACQADQAEQAFQAGQAHQAJQAKQALQAMQANQAOQAPQAQQARQASQATQAVQAWQAXQAYQAZQA\QA]QA^QA_QA`QAaQ!#X='8[!tw'!u3&7jO2SBI!#UN+BG!#V%1!#Xp'\O2SB!&{I$SB!#Ia&BJ!#Xp7^O2SB!&;o%BMO2SBN!s{/SBO!#Xs%AhQAiQAjQAkQAlQ!#Vc&Q1!#VZM!#To%5!s6D:Z!#V;26!s\D3!#Vq'!#Uo~!#Uo$:\Q96!#Uo4!#T^G!#T<~!#T<E@8!#R%D!#SL\!%nv;8!%nv/!#Rc2!#R_]!#u%<1KQ9:Q!#R%15!#R%1BPQBP!sB&6!sB3QQ1MQ:Wf9O2SB!+T-%f6!#Qp$:Wf<O2SB!#hh'}f7!#3W%T!#QvQ!#QjB!#v5+3eQAv!#Q6/!#Q,'BGf6!#Q'3DO>!#7R,w!s+$x!s+$!&Tt$!w9%{!s+$|!s+$}!s+$~pB213!#LI$!#L^$!#NV$!#NJ$!#N>$!#N2$!#M~$!#Mr$!#Mf$!#MZ$:!s+$;!s+$<!s+$=!s+$!t^$3?!s+$@!s+$A!s+$BQ9`Q7j!#g&%!#MF&7j!#MF/!sF&SBU!%D&%!s6'V!%ZH0!sn+!#M@,B!%j[$QBV!#M@/Q9h!sU,!#M:,!sU%N!sU$!%ZH1!sU+!#Ld&BU!%ZH1!sH5VQ7j!sH+BU!s:&!#M'=!#LGO!#KV~!#KV096!#KV$!#KHs8e!#KH:B!#3&X!#J]0!#JS37iO2Q!#JB56g!#JB&!#J0&!}cF7f0Q!#I{%G!#I{$fXO!#Zv$!#IuoSO2SBW!#Iu1W!#Iu7o!#B46p!#B4=pO3SBX!#B4+X!#B45q!#B4$tQ@|Q?HQBIQ!#Ij&GQ6_!#Ij/Q98Q!+G=-iO!$P'k!+FZP!#GT+_!$'ASQ1!'$?$!#GH&_!#GH5!uY,eO!$PA2!x16LO2SBY!&nz$!x1+Y!t%,!x1-r!x17s!x1>sO3SBZ!x1,Z!x16t!x1%wQ@{!#G?+7!tZ,71!#G%~!#G%OAdQ!#wI'!#ETF!#EQF4Q@3!#E,-!s=+!s6A2!#Eh'O4SB[!#E5|>y!#E&~!#E&{6!#p,^!#Eh/!#DH-SB\!$:Fs!#C3'1!+s$&!#DO':aQ:aQBPQ1MQ>Pf8!#Cn$@;f:!#n`-6!#Ck%]!#CkBSB^!#9'?X!#Cb41Qfa!#n9$B_fa!#Cl1Q71fHfUfVfZf^p+06C!$:o/!#Cc~!#CcV!#C]&>lQ>oQ>pQ>qQ>rQ>sQ>tQ>uQ>vQ!%];2!#AA~!#AAt>x!#AA<!#cwe!#@@321!#@@0!#c/HQ!#bevgO2SB`!#?n1`!#?n7u!#:c6v!#:c=vO3SBa!#:c+a!#:c5w!#:c$zQ!$]l$1!#Z|,9!+zK%Bb!}^&c!tp,b!#:y~ATQ8[!tM'QBB!#ZG,!+z;1!#;IMBKQ!#YwO!#;I2!#:I~!$/I'?1!#XXA!#7muBC!#7^+!#6fT!#SJ5QBbf=!#SF,6D!#6\~!#6\c!#SA39!&{M%Bd!#yd,O!#SD/!sI+e!#yd%!s6'f!#yd,BgQ9A!sA,h!#SJ0f!#SJ%f!#SJ/SBiQ9h!s[,j!#SP0f!#SP%f!#yd1kQ9l!s[,l!#S4,e!#yd/mQ9o!sN,n!sN-fQ9!sN-o!s_$!s=$!#9D~!#9Dx?1!#9D~!#9D43=!#9D~!#9DOkO2SBp!#9D1p!#9D7x!#9D6y!#9D=yO3SBq!#9D+q!#9D5ze!$nT3g04<7!sx/27Q1e!s{%O2SBrQ@fQ27QBrQ@j!s/'m!s/'p!s/'s!s/'v!s/'yQ28QBr!$c32SBsO4SBteSBuQBtQ:gQ1eQ1eQ?TQ1KO2SBvQ5!vF$wQBwQ1eQ!s7$p-0f0!sM+p-0f1g04=FSBx!+,N%1hQ1=Q5k!%c^+!$es$J!$esiL!$es/F!$es1F!$esIf1O2f0O2O1f2O4O2i3C1yi3D1si3E1kn200113C!,/u$13D13Ei3F1ai3G1n!sD&F!sD'C13GpB013FSByQ1h!vI%Q1h!vD%Q;<Q;=O4Q5bO4SBz!w`$w!sN7DQ1tO4!%fx+SB{!sS=?Q6R!s{+|!sN=S!s{4}!sS=LQ7iO4Q5^O4SB~!sN=<Q74!tK'C0!sN?6[!sN+1!sN@!uC+C2!sN@j!sN+3!sN?5e!sN+4!sv@~!sN+5!sN=g!vc3C6!sS=k!sS47!x5?21!tP+8!sN?3!yZ+C9!~3$wO1SC:O3SC;O3SC<O3SC=O3SC>O3SC?O3SC@O3SCAO3SCBO3SCCO3SCDO3SCEO3SCFO3SCGO3SCHg04>QSCI!}|&!3p|$Q!'{m$<Bg04?bSCJ!&/0%<BO2SCK!'mFgqQ4o!&wJ+!#9i:Q1N!,BE&Q1{!'mK3CL!$%F/!#Z968!$6jZ!,?LA>HQ!+E#-O7SCM!#<x+!$7fU!%Cp'5!xI$N!$j|/!#b7$;=O2O3SCO!vT+!#>0DCO!&=+$!st+CN!t0&P!u1+!#>1M!#>'-!3K^&!,P'$2SC!&bH'_f1f!s8$RQ!$gh$;=O2SC!$po+C!'9+$!s1$R!sQ%TO2!$+@5!3Kc%!%+/+bO2!$k@'p+05QO4SCU!y+-:O:Q!#:4CE!#:4i!s-&!#:4%A!#:41A!$y%JCV!$j5$CW!'{@-O2SCXeQ!s&':gQBwQByQB{QCGg04AESCY!u_'}!'=g$S!#QK$CZ!#QK$C[Q1}Q1_Q!+[s$3d!,K{,C\!#PP$CZO2!s=/]QA9!#4s&g04BUSC^!26['g04D9SC_!+3B'!#5D&2!}a0!st,`!26t+C_Q3xQ1Ng04DS!sg+1!2:8+!s95!2:Be4oQ!2Q<DC`!#3`&SCa!2AP'Cb!'B%$!2WC%Cc!'B%-SQ!'B%0!sK'dO2!'p9$!s7'e!#Lc,Cf!'B5$!sB'g!#Ld/Ce!#Ld$Ce!#Ld0Ch!'B2$!s\'i!#Le/!s\%N!s\$!#Le-Cj!'B2$!s\'k!#L>+C!+uZ/Cl!'B2$!sO'm!sO-ep,1S!sP,n!sa$K!t:$KQAxQA{QA|QA}QA~QB0QB1QB2QB3Q!$Gx19`QC\!t,&o!#PF+C\!#PF/!sI+p!#PF$!s6+q!va/rQ9A!sA,s!v`1q!v`&q!v`2tQ9h!s[,u!v_1q!v_&q!v_2vQ9l!s[,w!v5-p!v^0xQ9o!sN,y!sN-qQC\!sN,z!s_$!s=$!#PF&f=!'DH$C{Q!'E8,!u2%SC|fE!sE&}Q1MQ!'E-&!sE'~!&@#-Q1K!s%6!$Ky2{!$L&2=i!$L32:0O3!&TB,!$L7%!%_M1t!&Tv&Y!&U#3~!sc5!$Lt&O3SD!%_b8:Zf2Q=|!#p@,:[f3Q!':[$SD1!#=\YA!'mWA!'-]%UO2SD2!'8D2D3!#TB~!#>1+!$7O$^!$LJ$5qO!'7V6:=O3QD2!+_G,SD!';{~!v6$2SO2SD!';{HD!';{3D!#Wy~!#Wy+:^!$Q21!vR+5:O3QD5O3SD!$+sM!$T%\!$fZ&Q!$e[G!yQb^!$Ss0\!+eQ7!uBV>M!#DY+5:!'&S$D!'7RND8!{&%!#f7+M!wp'!{U$:=Q4k!{O&!u',7SD9O8O8SD:O!$h:x!$h1>Mf7Q1Q!&[A%O2SD;!#][,_Q1}f5!$TB$!#@g'!#:V'f4O2f8!#:>,D<!#w}$Q1Qf7!sw+=Q!'&;1!$Ua/5O2f9O2SD>!#^e+S!sX+f9!sP,6!%e7$!$2l+MQ1NQB]QBT!#]i+T!tv1B]!#D3$f8!$>Q$!sB'!s$%!#_t-SD?!s5/!s+2!$><B!$i$5!$V|$C!u}$!#=9$!ub$5f<fCp,1Sf6f=fD!+g#%Bf2fIO?SD@!#IE-!s+$!#`e$!&K}$!&LU$!&M#-!&Ly:!&Lm$!&M#-!&Ly:!+g0MO8!#J}>CV!+9q8O2SDAeQ!s&'!#IB+|QCFQ!#T-&p,!+De&!#T-'E5SDBQCKQ!#RJ&Q!$49A!~R9!+=[B!}X%<@!#P;+!&FjQ<`!z<&<A!x\%!&F^E!vfB?O2SDC!'#]-O2SDDeQ!s&'!vd,}QCE!vd+Q1}Q8^!wI$!#Ll%8bQ8^!}u0B!2_M+3x!wm+1SDEp,4FRgd!#XA%D!3|3'QCa!u/$>!'e5&6X!'mL-6XQ1OO3SDFO1SDG!#JE'!'eH&6X!tQ%!+;L%6XO2SDH!$D</!s|,8T!#FQ+DH!#FQ$DH!sB$!$D=,!sV,1Q!tN&2SD!&|Z$!s7$!sa%NQDH!$DI2!sa,DF!u7&8^!$DJ0!sI6DHp!'e8,!sX$K!t'$K!$G:%!sU%!us&!$G:+6XQBG!$G/'!uq%J!$G/3!up5!%W;%DJ!up3!t:,!ud/J!ud&J!$G/6!u@1BG!$G/4!ub2J!$G//G!s:&!ua%!,wt%!ua,8`!xU-b!ua%!,xA&DK!ua1!sc'!ua0!%YM%DK!ua4!t:+!ua/!1P-%DK!ua4!sU+!xF+b!ua2!sH4DKQ8`!xD,b!s:&!ua%!$Z=%!'rQ+Ae!ua&!'rG$!%3{%O2QAf!u^1!s@&!'r9%BNQ1QQB!,3G$!uV/!$Zr%!'qn8_O2SD!$[;%D!1QK%DM!uk4!sI&!'qh5`O2SD!,3x&!u}0!s<'!'qb4aO2SD!%9B$QD!sZ,6TQ!s<'1KQA!#L[$!&hS~!&hS&fM!'nz/!y7%Q8TeSD!3d<%!'m^&!sA%fUQ!s?'!#<a$!%]}$fP!sF']!sF2!#3I$fX!t%'!&ieO!s%8!#P=$!,1v1:|O2SDQ!s:1xO2!#Q72!s@&vO2SDRO3Q:!#^|%!#Q5,l!sZ:}O2SDSO!'%X4g!#RD3YO3Q=j!sC$kQ:0O3SDT!#`--6O2O2SDU!uB4!sh'DQO!'og1w!uB+DRQ:X!u+<DS!sM,!u>9uO2!t'+:YQ!th8V!th&!s/,U!s/4!sJ~!sJ~!sJZ!#Vd+!s$_!%>k>!s+-!'k#$:O2f6!%=X,@!s21!sV4=O2!sJ3!s2'!'lE-!$II/@!sh0@!sh1!t6:?O2f8!t6;!'nGE;O2!%@4/!u&/4!sV6>!uN@3!t6<<!s^=!$jU3@Q={O!$jU`!#SdJD2!'jQ6!&;4$E!}Q$><!,<~N!#Y~a11Q6!+zM$DW!#T8'!$i48B!'ZW^!sy9CO6!#_'F6aO2SDXQ5pQA!#JZ,!#XUX!&?tVAn!&?l2DY!#_nTD2!$`p$!#_n6An!#_n%X!xk~!xk32{O2SDZ!#_kHZ!wEi!vWK!vQ+!$eD&!vL2!#_h$Z!vL~!vL36]O2SD[!|4BD!|4H!v:a!#3J4An!#^8$D[!,Ffd!tIAWQ!,I':!#5n9!'w6~:!&J=4D\!t>C!sHE!$ZE:!+#T;E!xcG>!+gzC!'ubb6!~-$]!'ub$D^!zy,38O2SD_!#eAN_!'um$D`Q4oQD]!~UM!'umg19O2Q:\O3SDa!s-&b!tW$!u:I!u+&a!u+~KQ!t`&!'WCH!wT%!t`O!st?!'sw%!#m+'!sr'!#i_$!s$C!#iti!'5q%i3H5__x10pB013Hi3I!s5$1!s5$Ii3J!s5$2!s5$Ji3K!s5$3!s5$Ki3L!s5$4!s5$Li3M!s5$!tX$3Mi3N!s5$!ta$3NpB!%TM3B!'n@O!s%7!#j#'5!#j#+@!#jQ$!#j#11Of<!'m8&MfC!#{u$!#R4%DF!%%g+D!,ay'_Q1}f8!$vL$!#lL26Xf6O2fB!t57!t1$QfA!t++!,bs,:!$w[$!sk+7O2fC!sk7BO2fH!sc-f<!s[,8O2fD!s[/!sG$CQ!%+$0DdQ!s%%!sE%DQ!%WG3@DfOO!,S{&!-he$!'pL+D!'pL$!%DX+E!'pL$D!#U^$!'os,DfBO2SDe!u&$F!sV+F!'o_$De!sW4EfCO2SDffC!sW3cO2QDf!sW%QQ1bfDO!'oB'}fB!$4$$DgQ1}fC!s3&h!sf'QDh!wm1!sN$QDe!#o=>!s+~!s+'!#p&N!'>?,3H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$NpB!%Zb2!s+$g!#pl$y!'p='[!#`g$!yr%!&;]$f!,nr$f9fMfTf[fFfy!,r;-8!'pY7Gp,1KfNfUf\f>f5f4fSf3fZf2faflfmfnfrfvp+02Rp+058p+05:p+05<p+06>OV!#lU-!#pO,!'@N/i3O3H2!$\f$Oi3P3H2!$\U$Pi3Q2r!$\m$Qi3R2q!s2%Ri3S3H!s}%3Si3T3H2!$\{$Ti3U3H2!$]6$U!sk'V3H2!$]U$Vi3W2r!$]m$Wi3X2q!s2%Xi3Y3H!#6W$3Yi3Z3H!#6j$3Zi3[3H2!$^N$[!tr'\3H!#s%$3!#sS$!'B\~!'B\j!#psC!+si6O2SDieQ!s&'!#pu+~QCD!#t[-!+z_%Q5^Q8vp,3FRg!#pF%8vO2!$I^l5;!#=V'!$I^D2^!$I^2!#v7_!+y9B>Q4o!+y9S<r!#4}%<q!-JV$!+y,E!x7BLO2!+s/-O2SDjeQ!s&'!x2+C0QCCQ!$No2!+rY$<BQCJ!#yb-!$M-^!$L=a!$L/774O2O3SDk!#GKNk!#zr'!$Kyc!$Kh'!$K_'7!w/$l!#:=+l!#{D$!$KU@Q!$K8KCW!+q~-O2SDmeQ!s&'!xC,1QCB!xC4!+qP$!xC~!xCcBDO3SDn!x;On!x;~!%Ve$Do!x;,o!x;t!+oM,O2SDpeQ!s&'!x;,2QCA!x;5S!x;~!x;^!&BQ'!x,GA1!x,~!,R8$Dq!x,,q!x,u!$,b0reQ!s&'!x,,3QC@!x,5k!#6_~!#6_k6j!#6_$s!}JOs!xC~!t`$SDt!xC,t!xCuj!xC0ueQ!s&'!xC,4QC?!xC5l!xC~!xCm5e!xC%v!xCOv!xC~!2?B$Dw!xC,w!xCt!'ru,O2SDxeQ!s&'!xC,5QC>!#AA40!}`~!}`n~!xC%y!xCOy!}`~!t`$SDz!xC,z!}`u~!xC0{eQ!s&'!xC,6QC=Q!$c^'C[QC]Q72!$=D'C^QCbQCcQCfQCgQChQCiQCjQCkQClQCmQ!$]:1!%=lLCoQCrQCsQCtQCuQCvQCwQCxQCyQ!$ZX6QC{QC|QC}Q!$Y~F!$XE,!$WsD!$VwD!$URD!$T+~!$T+0!%?E&!$Sk6!$O4~!$O4:D;QD<Q!$N0321O2Q!$Mw,!$LYrQ!$K}~!$K}~!$K}&g!#VH9|eQ!s&'!}\,7QC<!}\3Bc!}\\BdQBgQBhQBiQBjQBkQBlQBmQBnQ!%6+1!}\~!}\~!}\~!}\J!%7]&!}\~!}\g3=!}\~!}\~!}\~!}\1k!}\:}eQ!s&'!}\,8QC;!$V[3!'qw$<BQ!$VVf!'{CB!z>%>{!$VV[>~!#?u%>}!$VVcDC!'oV-O2SD~eQ!s&'!vT,9QC:!$Z14O!vTn!'yeB!vT%?2!vT\?!#e$$}Q?4!vTg3!%#{/E0eQ!s&'??!vT%O2!'mVB4FXSE1!#9#&VQ!%4`$BzQCHO3SE2O3SE3eSE4QE3Q25Q4Z!%4X$E5QE2O2SE6Q1JQE5g04GdSE7Q2Rg04I1Q@[Q28!%?B%?T!tw$27Q?T!-<2&!$Zw$E8Q28Q?TO1!7YW%KQ9X!s/&1S!'^w3!s%51Q73!'\w:!%'~'9Z!s/'U!t&4!t,C!7\v$SE9!t2B1!'`{4!-|e11Q!sk?!%,g4Q28g04J:O1O5SE:!vT$!s%^;pO1SE;!tP;!s$3SE<Q4xQ27Q34!s/,3A!s/E!s\98Q34!$I}4SE=!v^$?!xr$Q8=Q?TQ;A!$zy$!s<2!,we'E>!sD6L!sZ1!sJ8W!s~8Y!s<8[!s<8^!s<8`!s<8b!s<8h!tv?!u+8n!sn8q!$}X$!s<&!$MwBSE?g04KESE@Q9RQ?VQ@\!&u&%!z}$p!%6'\H!s^'Pp+07B!%6'1B!%6'<O2QBsO5SEAO7Q!#3p$BdQEBg04LWSECp,2fxQ2RQE:QE<QE=QE?!u0&Bsp+07G!u2dI!u20C!u22C!u2=SEDQ:l!%88$Q9R!-SY%DQ2og04MhSEEQ;@Q9XO1SEFQ!#5O+R!#5]';@Q!4;\$!s4%<!sK,5]O1SEG!s7-^O1SEH!s7-_O1SEI!s7-`O1SEJ!s7-aO1SEK!t+'f!s@-rO1SEL!s@'Y!s/4t!sR,:v!#7\-:w!s40x!s40y!s40z!s40{!u],?!s/'[!s/']!s/'^!s/'`!s/'b!sj,;3!sx/;4!s405!s406!s407!s408!s409!xN%!|N$3!s$KSEM!s?;N!#7X$O7SEOO1QE;Q!'='$!'>x'!'>g'!'>V'!'>E'!'>4'!'={'!'=j'@ZQ!'=s13!7zv&?[!#7Q$P!'y9$!sJ0!#OZ%!sB8V!s=85]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9r!s=8:s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=8;0!s=9!xh9;2!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=%!'F'4!s$cSEQ!t;$cQ@e!s/'i!s/'l!s/'o!s/'r!s/'u!s/'xQ28Q@c!%_b3ER!#Fh%@cQ@cO2O1SES!sR'Q27Q1eQBwQ?TO2SETQ1h!s4%QC9Q;q!ux%!s=08Q;n!s=67!-U#+!sB46!sB>5Q;h!s=64Q;b!s=63Q;`!s=62Q;^!s=61Q;[!s=60Q;Y!s=5B~Q;W!s=6}!u3=B|Q;L!s=6{!sY>zQ;AO4Q28QE!#8#CSEUO9SEVQ?F!#Lq%25Q1eg04PCSEWQ4Z!+8V$2SEXQ1hQ!s9,Q!s[$O4SEYO2Q1JQEXg04QRSEZ!#@A+4x!#@D%!#BT4ED!#A5'[Q!+9e&8QEYO3dQ4yg04RYSE\Q16f0O1Q16f1!$rz%JQ16f2O1f1f0!+?q'77f3f2O2!s/%!-A%$E]!#ZL%!sI+2f1!sI%!%d\$!sc%6f3O1!sA$!#Z|%SE^QE]!sB&4O1!t$$!sB&g04S7!8L[%3f0n20!%j+&12!s-%0i3]2b!$Kz$]i3^2b!$L=$^!s+$GSE_Q!uM4E^pB113]!s+$!s2%GSE`f0Q1<Q9SQ2>Q9RO1SEa!$:f%9R!w;%!uM$!sK%!uO$Q1<QEaO2O3d!%OU%DSEbf6f5f4f3f2Q8sQE5QE2!s+$!#RU&!%V;$H!%V;iJQ!#E&-D!sH'!#E&%!s6$!%V;FE!,/3+ASEdf1QE7!yp7[O7f0O6ON!-rZ-g04S[SEeQEcg04TfSEfQEVO1SEg!yK%MQ1fQ1JQ34Q35f0g04V0SEhg04W>Q?Vg04XLO2SEiQEgO2O2Q3AO3SE!/K?$!-qk,!1$&%SEk!#a5,0!tP%YUSEl!%ok%EQEcQEVO4!-tD:H!#Gi%!1&'$SEm!/[E->Q<O!uA%Z_SEn!uA&oO2O1g04[gSEpQEc!se$g04]4SEq!sJ&rO!0X$&O!-sP/!vK/QEe!xq&I!xqjK!xq0E!xq2E!xqLsQ!wv0!wE5!4/K%SEt!wE2Q!w@+FQEs!w@@I!w@&!41G$SEu!w@5sQ!w3%QEpQEs!s|&!vy9Q!-yxEJ!t@&!0O?$SEv!/Rn-Y!s@,!-yb@!0OY-7!0OYP7!0OY;SEw!y;,f0!y73K!y7jM!y70G!y72G!y7Lx!y7C!2eT%SEy!y7<HQEx!y7@K!wu&!2gP$SEz!y75x!y7/!~-&!y74!vh0L!vhjN!vh0H!vh2H!vhL{QEgf1!vh52<!#<>$!vn&N!vn'|!vn<IQE{!vn@L!vn&I!vn&}!vn+1!vn'{!vn/{!s|&!vn1!|wGN!t8&!0VT$SE~!|w4!0VnE7K!|w/K!|wQ!0Vn;SF0!|w0!y/+N!y/jP!y/0J!y/2J!y/KF1QEgf3!y/86!y/-!2j0%SF2!y/<L!uX&O!uXjQ!uX0K!uX2K!uXL3!zl@O!yZ&!2mi$SF4!yZ+4!zl&F3!zl-F3!sS%!zl3!v\57!v\-R!v\'5!v\<M!v\&P!v\jR!v\0L!v\2L!v\L6!v\@P!v\&M!v\&7!v\+5!v\'6!v\/6!sS%!v\0!~HG!#b`&!0_:$SF8!~H4!0_TE7!0_T-7!0_TP7Tf1O2SF9!~K9:!#<D0!xx19!xx$F9O3SF;!xo<P!xo&S!xojU!xo0O!xo2O!xoL<!xo@S!w_&!2rQ$SF=!w_+8!xo'<!xo/!#64$!xo2!u}/Q!u}&T!u}jV!u}0P!u}2P!u}L>!u}@T!u}&Q!u}&?!u}+9!u}'>!u}/>!sS%!u}-!{lGV!t4&!18<$SF@!{l4!18VE7!18V-7!18VP7!18V;SFA!#;60!x>'S!x>&V!x>jX!x>0R!x>2R!x>LB!x>@W!w0&!2vd$SFC!w0+<Q!+g$-W!uLjY!uL0S!uL2S!uLLD!y{/D!u8%!y{0!ue9X!ue&!0`#$SFE!ue+=Q2>!#rF$FF!sH,O4SFGf!'b1$2!s{0!sa3!vH+X!vHjZ!vH0T!vH2T!vHLHQEF!vH+H!uQ&8QEOO1O3SFI!vPBY!vP&!4<w$SFJ!um+>Q!vH%!4=9&!|:%ef0O1QFGQE_Q!#[@'YQFF!#[8&X!#[82Y!#[8'FF!#[8/!}J&!0#\$9XQ!8mC%<!sj$dO3QFFO3Q8sQ1=QFFQ1=!u:;[!u:&X!u:&K!u:+@f0!s?,O4i3_1bpB013_SFLf1Q9Yf0O6!s~;Z!s~&!1C/$SFM!s~+?!#4U%!1CI'9F!#5KC\!st&!0ch$SFN!#5K3!0d&E7Y!#5K-Y!#5KP!0d&;SFO!#5K&f@Q?H!{p1!vm-!tw&X!tw/!8iM1@O4SFPQ1!+u'+f@Q2tO2SFQQ2vO3SFR!uK3X!uK/X!uK+SFS!sn0BQ2xO2SFT!sn&U!sA0yO2SFVQ32O3SFWO!%$Q/SFX!v102<fB!#FU,]!v75SFYO2SFZO2SF[O2SF\f0Q?HQFPQF[Q!+xg,f@!+xd$F]Q2?O3SF^!ur21pO2SF_!+xd$F`!sD3!u,$a!+xa-Fb!sJ3|O2SFc!+x^$Fd!sD237O2SFeQ2>Q6VO1SFfO3SFg!sL39O2SFh!sL$ZO1SFiO3SFj!sL3;O2SFkQ2>Q5cO1SFlO3SFm!sI0>O2SFn!so$nO1SFoO3SF!uZ$qO2SFrO2SFsO2SF!xb$uO2SFv!}|&!w4%[!vO&wQ1=!t$%f0!vZ$!}P'!|=$MQF]f8Q1^Q25!#d,$Q1^Q3!4L\&6!wS$`QFu!t&3!tY$y!t&0D!t&,zp+07LQF_f8Q1p!t&-p!t&3bQFt!t&3!ws${!t&0!w~+!t0'|p+07KQFaf8Q1y!t0-y!t03dQFs!t03!xY$}!t00P!t&,~p+07JQFcf8Q1|!t&-|!t&3gQFrg04^=SG0Q1=Q!y7%!#:d'[!#:di]!#:d/W!#:d1W!#:dJG1g04^[SG2QEN!2=h&1QFff<Q37O1SG3Q25!u>$fO2SG4O6QFg!#8j&f!vM/Ff!vM'QG4Q2<fA!sv$f0O6SG5i3`1!&d<$`!vE$jQFqQ!v@&h!v@&G1Q!tV&9!tV'if<Q39O1SG6!tV'iO2SG7O6QFj!tV'i!tV0i!tV,7!tV&9!tV'8!tQ-mQFp!tQ'k!tQ4;!tQ'lf<Q3;O1SG9!tQ'lO2SG:O6QFm!tQ'l!tQ0l!tQ,:!tQ&;!tQ'!&g^$`!tH'n!tH4>!tH'of<Q3>O1SG<!tH'oO2SG=O6QFp!tH'o!tH0o!tH,=!tH&>!tH'!&hn$`!&_00QFPe!v,$RQFZ!tc'Q!tc32t!tc&2vf<Q2tO1SG?!tc&2vO2SG@O6QFR!|d'v!tc/2v!|W+GAQG@!tf%2t!tf'B!w[-XQFYQ2jQFS!s5$UQFW!tc'T!|W0]!|Wj_!|W0Y!|W2Y!|WLC!vH'x!vH,>Q2xO1Q!v:%U!v:,!u|+C!sU$f0!0,>$!y',V!wF'!s|+y!s|'>Q31O1SGDf>Q2yO!5tR$=QGDO2!0?f%!sf$GD!#CI'GD!wS/32!y8+!#Dx,GDQ32!#Dx%31!#Dx1GD!#Dx'32!#Dx0!u:%y!u:/O4i3a3_!0B/$3!0sv$B!#>C$f:f1g04_eSGEf1Q3@Q3@Q4yf0O5O2i3b2Hr!s[$!$YJ$0!zc,i3c3Hms!t/$c!tI%i3d4__r!s4$3d!s]$ci3e4Hinv!s4$e!0kq&1!0kq$1!0kq+!t,$Di3f3Hf!t@%f!sSEg2HR!sR$g!sRC!s+$1!0m@1!sL$122000i3h1e!u-$hi3i5Hacc!uQ%ii3j4Hac!uK%ji3k4Hsok!s4$ki3l3Hfb!s3$li3m3Hv!s3%mi3n5Hpin!sk%ni3o4Hsc!%?J$oi3p4Hsc!%=W$pi3q2L!#HX$q!$#G$NQ:f!{S&:O1O2!,Au,!/g%&!,=O+!,=a'!,=s'!,>,'!,>?'!,>Q'UQ!,>u2!,?/'!,?A'!,?S'!,?e'c!s/'!,@1'!,@C'!/`83!,@y5!,AE'!/^s,4xQ!/^n%tO4SGF!$+}'3SGGO3SGHO3SGIO3SGJO3SGKO3SGLO3SGMO3SGNO3SGOO3SGPO3SGQO3SGRO3SGSO3SGTO3SGUO3SGVO3SGWO3SGXO3SGYO3SGZO3SG[O3SG\Q!/R\1G[Q!/G81GZ!,PQ0MQGYQ!/>{1GXQ!/<N1GWQ!/;v1GVQ!/4t1GUQ!/4]1GTQ!//;1GSQ!/%#1GRQ!-yK1GQQ!-3J1GPQ!-'t1GOQ!,mh1GNQ!,m61GMQ!,]@1GLQ!,Xc1GK!,Xc2GJQ!,S{1GI!,S{2GHQ!,Mh1GGQ!,J3-!xm,!&^[$?>Q?=!,Iu4GFO4eQ!,IeRQ!,I`9G\O3O4SG]eQG]Q!,I[$!,IK'GFQ?EO3SG^!,FY5G^O4SG_eQG_Q!,?:$!+\8$!+Z:$!&t;$!$\&$!$[o&!$/,2!$V_g4xQ!$V_:G`QE?Q!$Pr+GadQGaQ!$Pm3!sN%!$Pm0!$OK;Q!$OF%ZO1SG!$Km,!$OF,E8!s/&!$OA'!$O9'!$O1'!$O%'!$Ny'!$Nq4!$Ni+qQ!$KA;Gc!#Zz&QE;QEQQERQ!$?j,EUO9SGdQG^!#V}&5Q!$:o3!sF$O4SGe!$:o&Q!$:j1!vi&!$:N-Ge!$:N$Q!$6d9!$4f5!sl'!$4f6QEeQEcQEfQGdO1SGf!$4\7QEhQEiQG!%WS$3AO3SGgQ!$413Q!$4+0Gd!#^+1!$3j7QEn!tJ&h!#}W'!$3`$QEq!s@&i!$3[IEsQ!u80GgQ!$1_B!ts5!$1E7!tk-!$1E%!tc:!#k<;!$1'0[p!$1'-!$/j:Ex!uF5!$,nA!uF5!$,T7!uF-!$,T%!uF4!tR'{QGf!$'o,GgQ!$'RB!tR5!$'87!tR-!$'8%!tR2!vj=~!vj4!$&v'!$%]4F1QGf!$#x,GgQ!$#[?F3!u85!#}\8!u8,!#}\&!u83!t@,!#}?>F6!t@6!#{@7!t@-!#{@%!t@0!vP<!#z~0!#wW$!vP+!#yb3GgQ!#yN?F<!t~6!#wO7!t~-!#wO%!t~1!#wO0F>!s~6!#uP7!s~-!#uP%!s~-!u|=@!u|4!#u6'!#su<FB!td6!#qv4FD!td/!#p9%!td0!sf/!#ow2ZO1SGjp!#ow-Gk!#owJFHQGb!#Uz$!#m}7!#mc/!t4%!#mc6Gk!#mc/[QGj!#mc&Z!#mc2[!#Oi'Gj!#mc=Z!#mc,Z!#mc$Gj!#Q@+jQ!#ll$[!#ll3!#lR0!#][$!uQ'!#lR:!#l80!#T^$!xM+!#jwK!#j#$!s^+!#h=2F^Q!#du'FwQ!#dR??O!#a@-!#dR,FyQ!#d/?!s_1!#d/,F{Q!#c^?!s_1!#c^,F}Q!#c;?!s_1gQFrQ!#c61!#[B$Gc!#aL-QG3Q!#a:&G!%h4$!#`]BGc!#`]-QG6Q!#`K&!#_sIGc!#_s-QG9Q!#_a&!#_1@Gc!#_1-QG<Q!#^w&!#^G[Gc!#^G-QG?!#Zy%RQ!#]Z:!%Gj&!%2-2!%Gs3!&>#-7Q1!'c&8!,RY%4!sU81Q@2!sC%!s7%O!&>-F!%&l>!&nY$!%5`%\Q4tO3SGl!%HF&!%6~B!t$?GlQ4oQ!&p0+!srB!+wk~!+wk7@!&#yd!%7q=Qf1Q!-]M$!#y8$!%xN$!#vz$f2O2Q!+$A$BQQBRf;!#vL-!s+>!%7z<!&gy,!#sy,DQ!9ak5DQ2yO2Q!9`8$Q!'c%1!#[k%[O!-$J&[O1f2fP!'c8&!+v|0i3r2HcpB013r!v%$!#a9,Q!#a4$?!#a4-p!#a-7p!#a#,p!#`w,p!#`oGp!#`hGp!#`bg!tl$h!s+$i!s+$j!s+$!#`J$l!s+$m!s+$n!s+$o!s+$pp!#_o'n200213_!s}%2!t-$!s'$i3s2b!t,%!#`n$_i3t3Hs!zO$3ti3u3Hh!#ag$u!ts$P!su$1!st$12!st&13h1113G!sh%!vo$0i3v3C!#e}%!2+\I7!24`-7!#@x$!#<r,2pp+072!sD/!$&3@!24`-7!24`P7!24`Kei3w3C!%{6%wi3x3C5!#hz$x!s+%i3y5R!1'T$213yi3z3C!vq&zi3{5E!1'p&3{!t$$Q!xu+0!xu>y!sg'|2S!w>%|!s+%i3}3WG!#eu$}i3~3_H!$f@$~!s+$!#jP%!t27!zO/i402WGpB0140!sRC!s~$|!sLC!{C7!sF'2!t@$12DApB2141i424_H!&5P$42i433Rh!}L$43!t[Hz!t;?!uU%44_H!&6h$44!sTE54_H!&7M$45!sTE63_H9!sS$6!sSE73_H8!sS$7!sSE83_H7!sS$8!sSE93_H6!sS$9!sSE:3_H5!sS$:!sSE;3_H4!sS$;!sSE<3_H3!sS$<!sSE=3_H!xe%=!sSCp!{;$!sLHa!sLG!{{-!tm<>2G!wr%>!sRE?2G!yv%?!sRE@2G!yt%@!sR?!|5%A4L1!&0r$4Ai4B3F!#>L$4Bi4C3F!#>q$4!2#\'!#sx;4D3F!#?L$4D!sSEE3F2!x`%E!sSEF3F2!x`%F!sSEG3F2!x`%G!sSEH3F2!vs%H!sSEI3F2!vt%I!sSEJ3F1!}j%J!sSEK3F1!xv%K!sSEL2F!t#%L!sREM2F!s~%M!sREN2F!v%%N!sR?!yJ%O4L14!x-%Oi4P4L13!y>%P!t6EQ4L1!vf&Q!{0ER4L1!#7_%R!t&ES4L10!tf%S!sTET3L9!u,%T!sSEU3L8!vj%U!sSEV3L8!uY%V!sSEW3L7!uX%W!sSEX3L6!uW%X!sSEY3L5!uW%Y!xBEZ5HSPL!s5$4Z!s[$!tc%4i4[2Ho!s2$[!ww+!#=~;\2E!sR%\!sRC!sL$!#;EC!sL$6!sLH7!sLH8!sLH9!u4H:!sLH;!sLH<!sLH!#:e~!#:e3!t`G!#;,+1!sL6!yq%]3A!#FB$4]i4^3A!/5m$4^i4_3A!/5$$4_i4`3A0!s@%`i4a3A0!s@%ai4b3A!+tW$4bi4c3Z!+uf$4ci4d2C!#:Z$di4e3C4!z~%ei4f3C!t5&f!vW%i4g3SST!s3$g!upCi4h3SPB!sS$h!w9~!w94!vq1!tm=i3SSS!tm$i!sSEj3RTC!sS$j!sS?!ws%k4B47p!vX$ki4l4B47z!s4$li4m4B47S!s4$m!sv$<i4n3AS!#3k$n!yFCi4o3AS!#>c$o!{UR0!wB~!wB&i4p3AS!#;K$p!woe!vm%q3HFK!vP$qi4r3HHI!s3$ri4s3Hfl!s3$si4t3HKF!s3$ti4u3HIN!tU$ui4v4HOU!zu%v!w#Ew5Hstr!wc%w!ugEx3H!{L&x!sSEy3HH!w]%y!sSEz3HPV!sS$!#MTE{2HW!sR${!sRE|2H!{_%|!sRE}3Hsp!sS$}!wpC!sL$:!s+$!#7Vx!wy<~2Zs!sR$~!{S~!{S4p!z~H!u`%i502MPpB0150!w;D512M!wg$51!tRG!#NW~!#NW[523Hsc!u;$2!sS'!#Ap;533HS3!sS$3i543HRZ!s3$4!xiD552H!}4$5!#A='!#<3;562P8pB2156i573P!/JT$57i583P!&YY$58i592P2!s2$9i5:3Hpb!t,$:i5;2H!{p$5;i5<2EG!s2$<i5=4HR!s4&=i5>4H176!s4$>i5?4HSPL!s4$?i5@3HFR!s3$@i5A3HAF!s3$Ai5B3HDI!s3$Bi5C1Y!s1$Ci5D1m!s1$Di5E2m1!s2$Ei5F5regs!u{$5Fi5G4reg!{h$5Go").
Qed.


End Walk.
End FXG.
