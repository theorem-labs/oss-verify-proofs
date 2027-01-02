(* DflA6a_Qh1: a helper text of DflA6a_Q (speed split, proof only): cases of DflA6a_Q's lemmas as Section lemmas, each its parent's statement plus the case premises, over a word-for-word copy of DflA6a_Q's Section; DflA6a_Q keeps every name, statement and pin *)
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
Ltac2 kr_t_DflA6a_Qh1 () := KReplay.lz_vm "#%POC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#x7SPLD176!v,xdregAK!t$xstgA08!|l25Logic2eq!}-/!#3-3Z00C!}&x9ds_gzhead!tf83and00C56Stdlib6ZArith6BinInt1Z2le!#53=Z01!u'y:ds_pending!ti>t!sB<3pow!u-@2!u-yC!u-,_buf_sizeK!#76C!#8K,!w`-4True01!uZ=sub!s_82or01!#81;4prod00K!sFA1I!t$;!yB=3ad!yz95False!tB4!|#,1C4!sz&5Lists4List2In!ts=list!#;V-!sF81!#4Jwdreg_ofC8!yW[PropExec4getrC!y4@4BvWfC9!t8Z2E1:SymEx2Expr2zw!yE<2!t2_7BitsLib2BR!w7n6Segs6a8s6a_segs!#>jxFd!{5=mul!#3+x>ds_lit_bufsize!uPyRZ!#9F|window!t-y7ds_prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1q8GzHeader8gzh_hcrc!#AV9x00I!#44Z4LibA5ExecF7mstepsF00!#7Hemkst!#9;xstg_pc!#6-t7s6a_romC>!t$l:DflA6a_Qh13FXG4Walk5hc!u5q8!t3&A3GCK!#:+^8DSLayout6p!}B%!#Ft7not!#AX<bool00!tS_9!#<e$Tac6reg_i!#@X=!t;$!#<ng6BR_out!v[h;dsl_scalars!swh:dsl_arrays!#3ak9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#Lh-!{V<!#\P&2!v'f5cell!x`i8p!#@c%!u/<3na!#K8>!sE$!#Rll6ZIface7arr_len!s~xget!#6gjprev!srkhea!{FaZ!#4r&z!#4ri!sw'9zsl_inpu!#>Rn<DeflBlkApi6a:zsl_outA!#aAo!#J4+6RZmisc!t&x3CST!t#x<region_fact!x7i6zp_ou!#\,<6of_natC!#4s;length!#^:ycs_out_!#Lr{<cs_avail!#>lc!vn'5zp_in!t|y8cs!}&t!yr,5dsh_K!t%x9dsh_flush!t,n!#mG,6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!#31%s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#BWd!}3'8z!#CM%!#S^7!#gl$0I!#e7&9micromega:ZM!s1';!#5V$!tP$!#xl=!#e+$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#TFA1!sxA=!sx0!sR6!{`&4find!|E@3!sD@!v<F5!#Z&nRtCellsA9rt_c!s0$!#6JjShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#;V14rwin!t%n4DS6a@ds6a!#UC-!#Tye4cell!tws<!tw/!t's;!t'$status!#l^|!t-&!#Qtkadler!#Hw|!t,%!#Gtv8apart_ij!#6d5;ZifyClasses;rew_iff_rev!#fy2Peano2lt!siB5mkrelI!#[0?!$%<34Znat5Nat2Z6inj_lt!#;_H5!xJ_:FillWinMem5!v>$!uh,!$&#$7ListDef3nth!#F5_@!#WL,_free:zr_!#H;%!#]3r3arr!#}+<div!$%j@;bv_unsigned!#6TrApiF6a:gzx!#;^&!#VA;modulo!#vEytex!$4k=opp!tF{im!#xhu6gzh_os!t#u=gzh_extra_len!x{y8gzx_bufA!u5u9!u5+!xZ<4land!uO~strA!ybzna!ybw;gzh_comment!v6y;gzx_r!~]&!t0m6DKitDA@disj_zrf_of_gzxD!#4q}apart!#u9f<!u'$franges!u#y<!w<$!#9g$A!#sdC1!#?jrPremA8nul_lenA!#<9p3ZRF!t~x7!}x$hA!t'x:aslice_ok!v,]!$1,,3rng!~l\!tv,6DAUImg5p!$>1q8Callee6a8!sS$!#Mlp9!t'%F6a<win_shad_rng!#R'i9!#R~$WrA3shw!#9@;>pow_pos_nonne!$MM<:pow!sJ'!#F`49SatDivModCZ_div!sP&!sW'!#6,s6shz_mD!t#u9shz_shz0D!$2_78eq_ind_!#[;+!#I~'div9Zplus_mod!tgu7cell_mD!wg<=mod!x7$b!#]w5!$;s+1!tiu!#Sv$!$V'$!vU96!vU%!$9S~alk9!#UN$bsH!vC<8eqb_spec!#OM;7reflect!$Qg>eqb!sC=ltb!$?$d3rdn!$gp:?!s<26BvBase=Z_to_le_bytesK!#Ox96Forall02I!#>=^!$:E$8sidecond!$;;`!st+c_deno!#z9_!$</+3mkE!#}_;3app!t5i6NoVa!$3S`!ss,2F!$>|i3F0'K!xOo5!st_!$VK,4e!#mv$!sto3!stp1!stp:!wLp1K!$sc?5Instr;branch_!sXZ!wbq;!{6i=symex_read_le!#_HH!$d0<9mod_smallC!ubi2ed!#7SRbytes_le_to_Z!#E&n!#C|$Sym6sh0_rd!#yVE7K!#uD?!#~d/2!wCD5Psatz!#{g7!sO84!#u;=3Pol!${&>1Z!#v@7!t682!u\N!#vwE4!yu<7div_mod!#C0@neg!#C0$!sM+5!t5$8PreOmega1Z;div_0_r_!#a+-!sL5mod!sL'!#@d;:comparison!#@g=7!sL%e!vqK5!sOK7!#?uB1!#?#e9scs!#?$n=!tj%_of_rev!#Gw73and!u2a!t=,7pins_okI!#6~n0!#58jvv!u\i8vb_go!#Ahk8f!sup7rg!su$!#GCe6!#]K$00K!srm!|4g7flat_ok!#GB<snd!t6f6sok!t5@fs!#o13!#vK,9is!#VlImod!#Vl1!ypi!xy&!yp]!#]|,6acc_in!sqg<rng_acc_litZ!#SW~alk3FRf!t1~Walk4FRsd!u=~!u=&s!#>;M3!yW_7!yW%F7accs_ok!srg8run_accs!#3Qe3cfg01!#56e5aview!$iej;entry!%=6$!vQg<symexF!$=C%!ude9sym!%>|%!v[g6s!uf$!$th]!ti8!#Y}f3run!%8~=N00!$&e@5bv_eq!#:Gfreg!|Pc!w5+_reg!#>bjchang!$jj`!st-sr_pi!$n>`!}H'sr_i!#=Qginv!w?i4s_pc!snf9mem!#IQd!vF+_log!#lM;tra!wUh6s!$jI$!t679False_in!y\j:!$x|$_sub".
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

Lemma hc_testA_c1 : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dregA S p flush sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_HCRC Y regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 62 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 62 ->
  gzh_hcrc gzh = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_HCRC) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (hc_pc Y) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GCK R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + 2 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x230c)) : word))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 20; 22; 23; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRg FRgd HF HGA HH.
  ltac2:(KReplay.run1z (kr_t_DflA6a_Qh1 ()) [] "#7W+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Df2f1f0O<g008JS1E!sY>Q1Df2O8g009eS1F!s>$f3f5O3g00;?S1G!sc,5flush!sI%4O5g00<XS1H!sG%2sp!s\&>4!sY8g00?NS1If5f9O7g00@jS1Jg00ADS!u1$AbS1Lf6O1p,1G!sp$CBS1Mg00C]S1Ng00D9S1Og00DWS1Pf7O1O2g00F8S1QQ!s7%g00FTS1Rg00G1S1S!wk/TQ!s6&1!s%-!sB&UO1S1VO1S1WO1S1XO1S1YO2S1ZO2O2Q1MQ1NQ!tJ$GOS1[f8O1O2Q1QQ!s2%Q!sN%f3g00I9S1\Q15Q1Tg00I\S1]O3S1^g00J8S1_!v'$!tY'2Q!y>%`O1S1aO1S1bO2S1cg00JUS1dQ!v@$JoS1e!yH$5O1S1fQ1KO2S1gg00KOS1hQ!s9$Q1^Q!t,+DO2S1iO4S1jQ!sG0cO4S1k!v}$KoS1lQ1JQ1g!sJ-!u2%S!v<$2Q!{m%mO1S1nO1S1oQ!uE%!u8/!s%J1!s%C!wA$qO1!s$5S1r!s=7!sE,s!s,%tO4S1uQ1kO3Q!uQB1Q!}l%vO1S1wO1S1x!uQ&yp,1SO4S1z!soE!~R${!s_&|g00LIS1}p,1S!v>-!v\$~O1S20O1S21O2S22O4S23Q!wP&LfS24O2O2!{7$MCS25!t?$kO2!sF$M]S26!s8%g00N4S27!s4$jQ!s/&u!s/'z!s/&23g00NTS28Q1gO1O3!s$%S29O3S2:eQ!s&$!sz,O4S2;!}n8Q1If9O6O3eO3!v#$=g00PPS2<f=!v$'TQ1]g00QWS2=!s7%O2dO3!uD$R:S2>Q1cO1S2?O3f4Q1pQ1tg00SDS2@!vz'jQ1u!w30u!s7$S2A!s:-z!sK223!s7%!v[%S2BO2Q1dQ2AQ2BQ!vb&uO2O3O3!uc'uQ!uy%CeQ!s&$!s<+!ut=:!ut0Q2<f>!uo'oQ1]Q!uj&o!uj&Q2>Q1tO1S2DO3f5Q!yg%Q!ua0z!ua3zO3S2E!ua1!s:$F!ud1z!ud&S2GO2S2HO2Q2@Q2EQ2H!up$FQ2G!up'z!up%!ur,z!ur&IeQ!s&$!s<+!ur=;!ur4?!ur'x!ur-x!ur,!|L$1O3f6Q1|Q22!uo023!uo22!zS$J!uo0!s:%K!uo0!s:%L!ur&MO2S2N!ur&JQ2N!s/$KQ2M!u{$LQ24!u{&23!u{'!u}+23!u}&OeQ!s&$!s<+!u}=<!u}4@!u}'{!u}-{!xq-22O1S2PO3f<Q!#=XKQ1Df?f>f=O<Q1Mg00S^S2Qg00TeS2R!#6r91!#6`?!sA+!#;1$2SO1S2TO1S2U!#6D12V!#6Y52W!#88<1Q2VO1S2X!s\5Y!tz<!sT7Zg00V@!v6>O6S2[!v\1g00WXS2\g00X5S2]!sW$O1!tF$7O1S2^O2S2_f?f>O;!vk%YZS2`!wPN@f?g00[2S2af>O1g00\RS2b!s2&^0S2c!s2&_NS2df>O1O?Q1M!y<$Kg00`lS2ef>O1Q2e!tn&O3!sG/bLS2f!sG%f!sG-JQ1KQ2]!s?%!uP'O3!#8p$!sc+coS2gp,3gzhO1Q1OO3S2hg00eJS2iQ!#EH%Mg00edS2jQ2Rp,3RNGg00g2S2kp,2fxfEg00h9S2lQ1IO1fBg00iUS2mO5Q!sI'0g00joS2nfAO1fBQ2mO5O4!t%%lTS2o!ve-spf0O4S2p!u\'!|;$0!#<j04O1S2qO1!#;~$2r!|?$g00mlS2sp,1p!y+%tO3S2u!t6%o8S2vQ2hO1S2w!#BW%BO1Q1}Q1P!s0%T!#C1'!tE'2!tE-m!t=+xO2Q2t!~&/!sN/3!sN+yO!s>%<!{1-1!s+42!|y1!s/+vO1S2z!u?%{!{N'|O1S2}O1S2~!{k3!tE'30O3O2S31!#J'$!s+%Q1f!#D8$oQS32g0101S33f0Q27Q1fQ2y!s/'x!s/'r!s/&!uO+2T!t0&!s?31~O1S34!tL&5!sE42Q2qO1S36!tp+7!sJ41!sJ&8!sJ+9!sn7TO1S3:O1S3;!sM&<Q28Q1f!#@/,3=!s1,>O2g011>S3?O3S3@!wx-f1O2S3AQ2<fGf1O2O3!vH%i201rpB1120!|<%O2i211RpB0121O2!sL%f0Q2QQ2RQ2WQ2YQ2ZQ!#3d2Q2_fAf@O;Q1MQ!#3;OCfBQ2afAO1Q2b!s,%c!s,%dfA!#3#/Q2e!s?%!~z6Q2f!sB%!~u7A!~u9!twRDfCQ2a!|J$2b!s,%c!s,%dfB!tw4B!tw>B!tw;B!tw5Q2hQ!#4L,Q!#4G,!#3w'IQ!#4=&FQ!#480Q2nfE!s>+O4!sh$p!s+$u!s+$!~z'F!~z+F!~z,!|c5!yj+!ya%K!ya/!y\1!yW5!w2OFfEQ2afD!w2%!s,$c!s,%dfD!w24E!w2>E!w2;E!w25g011^!{MDGfFf5!#?V%12iS3B!sY/f!#UW'fFO8!sK%4:S3CQ2R!sB%fF!#8[%15JS3D!w7%Mg016gS3E!sM'p!sM,86S3F!tY+fG!uX$g019CS3G!sz%g01:MS3H!us%3GfGg01;[S3I!#8m$Q2_O3!~j$v!ux$A!sr&0O1g01<nS3JQ1@O1S3KO3O1S3L!sP+fIf1O1Q!s?%!#3;&21x!x]$!x[&!s$'!tK$!v,1H!v,+G!v,$Q!v$%!s=$fG!zP%3DfG!u{$Q!uv%H!sV&!sC%!uq-!uV,!sf$Q!ug-HQ!ub4!u;/J!u;4!u65!|yGN!|y+K!|y6J!s>+!|y>K!|y+K!|yNP!|yN!wI2J!wI+I!wI/K!wI$J!wI+J!wI/K!sV$J!wI5K!w8+K!wI3K!wIAM!wIG!tl+L!tl$K!tl+K!tl/L!tl$K!tl5L!t[+L!tl3L!tlAN!tlD!y5GR!y5+O!y56N!s>+!y5>O!y5+O!y5NT!y5O!w#$N!w#$M!w#+N!w#/O!w#$N!w#5O!vn+O!w#3O!w#AQ!w#E!tW%O!tW/P!tW$O!tW5P!tF+P!tW3P!tWAR!tWB!xVGV!xV+S!xV6R!s>+!xV>S!xV+S!xVNX!xVODfQ!vj/!~b%R!vj5S!vY+S!vj3S!vjAU!vjC!tK+T!tK$S!tK5T!t:+T!tK3T!tKAV!tK@!x5GZ!x5+W!x56V!s>+!x5>W!x5+W!x5N\!x5O!v^$V!v^$U!v^5W!vM+W!v^3W!v^AY!v^A!t62X!s}+X!t63X!t6AZ!t6>!wlG^!wl+[!wl6Z!s>+!wl>[!wl+[!wlN`!wlO!vI-Z!v8+[!vI3[!vIA]!vI?!sh%\!sy3\!syA^!sy<!wBGb!wB+_!wB6^!s>+!wB>_!wB+_!wBNd!wBOGf^!v43_!v4Aa!v4=!sf%`!sfAb!sf:!vrGf!vr+c!vr6b!s>+!vr>c!vr+c!vrNh!vrQb!uyAe!uy:fN!#ORPefdQ2a!u?$2b!s,%c!s,%dfc!#OR%g01=PS3MQ2Rfeg01>YS3N!tj&!#\t%g01?gS3Og01@FS3P!s8$@eS3QQ1KQ2afd!#{F$1B=S3R!s:/O7!xb$!t'+CUS3S!t''TQ3O!s%$PO1O1S3TQ!sw&b!sc%Q!sr&b!sr9DaS3U!sr-!se+c!se1c!se-g01EmS3V!sj$Q!#`p&!v\&1SQ2d!sS$6!sQ%G>S3W!sQ$!sH$!sD'4!sD%HMS3X!sA23!sA%J0S3Y!wnNffe!sh'<g01KLS3Z!sL$!vg&!uz&!uB&!sQ'5!yx'O!#3xIk!|++h!|+6g!s>+!|+>h!|++h!|+Nm!|+O!xO$gQ!zC3!y@'!xT'aff!xT/!s5&!y;/hQ!z&0!yu-g!yu1g!s`6!yp:!s`0c!s`0!yk$h!yk9g!yk&Q!yf%h!yK+g!yf&Q3X!s<2!#6l$!y\Oifh!sc'<Q!yW-g!yW%!s,$!u%$!sL'!yW1!ut+i!vV<h!vV1h!vV3i!vV<!s`0c!s`0!vV$i!vV9h!vV1i!v@+h!vV-!s<1!vVUjfi!sc'!vV0h!vV%!s,$!u%$!sL'5!},Qo!},+l!},6k!s>+!},>l!},+l!},Nq!},Tk!xi<j!xi1j!xi3l!xi<k!xi1k!xi3l!xi9k!xi1l!xS+k!xi-!s<1!xiUmfl!sc'!xi0k!xi%!s,$!u%$!sL'5!|?7m!ur<l!ur1l!ur3m!ur9l!ur1m!u\+l!ur-!s<1!urUnfm!sc'!ur0l!ur%!s,$!u%$!sL'5!{[Os!{[+p!{[6o!s>+!{[>p!{[+p!{[Nu!{[To!x,<n!x,1n!x,3p!x,9o!x,1p!wo+o!x,-!s<1!x,Uqf!sc+!x,0o!x,%!s,$c!s,%!sL%5!zw0!u6$q!u69p!u61q!tx+p!u6-!s<1!u6Urfq!sc'!u60p!u6%!s,$c!s,%!sL%5!z;Mw!z;+t!z;6s!s>+!z;>t!z;+t!z;Ny!z;O!wI$s!wI9r!wI1t!w3+s!wI-!s<1!wIUuft!sc'!wI0s!wI%!s,$c!s,%!sL%5!yW-!tf$u!tP+t!tf-!s<1!tfUvfu!sc'!tf0t!tf%!s,$c!s,%!sL%5!y/K{!y/+x!y/6w!s>+!y/>x!y/+x!y/N}!y/O!vy$w!vc+v!vy-x!s<+w!vyXyfx!sc'!vy0w!vy%!s,$c!s,%!sL%5!x_+Xfy!tK+x!tKXzfy!sc'!tK0x!tK%!s,$c!s,%!sL%5!xDHp+01@!xG+|!xG6{!s>+!xG>|!xG+|!xGMp+01B!xJOXf{!vd+z!vdX}f|Q2df{!vd3{!vd%!s,$c!s,%!sL%5!x/&!t3O~f}Q2df|!t33|!t3%!s,$c!s,%!sL%5!woJD!wo'p+01A!wr5!x;$!sD/!wx=!sJ$!w{'!s3+!w~MF!w~O!v[N!tY$!zS&df~!va2!uW&Q2b!s0+c!s0+d!s0&O5g01Le!tBC!$Ca'ra!tO0,2HHO<Q1M!s%$Np,1K!sF$O2S3[!s7$2spQ1RQ!$VH%qO1S3\O2S3]O2O2S3^!sb+Q1Op,1SO2S3_!s5$!$Oy2!$9D338O1S3`!$8b2S3aO2S3bQ3]O2S3cO2S3d!t5'QQ1O!#UH'O2!t7%!#UY+2\Q1T!$,^,2S3eO2Q!t|'f!t|/!#L0'!sm,!#LA&!s[0g!s[1U!s[3U!tJ1f!tJ-h!sm-i!sm1!#`d%O2S3j!sp'!#`x,2S3k!sa+l!sa0!$>m'2S3m!sa&!s:'!w54UO1S3n!vu%oO1S3pO1S3qO2S3r!w#&sO2S3t!t1/g01NGS3!#=4$!ua/!s8'Q1}g01OSS3vg01P3S3wQ1Kg01PSS3xQ2d!uz'!ts$yO1S3zg01R4S3{!sD3|O2S3}!ub+~!tT/SWS40!tT-QQ1}Q!s8+!#HM$g01TbS41!s~/S42O2S43O2S44!t%'45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<!#5X%^Q4<!#4VII!#4V-F!#4V8E!sD/!#4V@F!#4V-F!#4VP!$7qN!uY%1MQ3dQ4;!ubJM!ub/J!ub9!sD0!ubAJ!ub/J!ubQO!ubO!uY$1MQ3fQ4:!ubJQ!ub/N!ub9M!sD/!ubAN!ub/N!ubQS!ubO!uY$1MQ3gQ49!ubJU!ub/R!ub9Q!sD/!ubAR!ub/R!ubQW!ubO!uY$1MQ3iQ48!ubJY!ub/V!ub9U!sD/!ubAV!ub/V!ubQ[!ubO!uY$1MQ3lQ47!ubJ]!ub/Z!ub9Y!sD/!ubAZ!ub/Z!ubQ_!ubO!uY$1MQ3tQ46!ubJa!ub/^!ub9]!sD/!ubA^!ub/^!ubQc!ubO!uY$1MQ3~Q4!#GBJe!ub/b!ub9a!sD/!ubAb!ub/b!ubQg!ubO~Q45g01VA!#F-eNQ1OQ1D!#@'%Dp,1KO!$Iv$W\!t,j!sO'O2S4=Q1N!s6'Q1S!$Zo$4>O2S4?!tD$Y;!tD^A!tD'g01ZX!$u%&!uJ%S4@!u[$!#HZ21!#Gg$4AO1S4BO2S4CO2S4D!t\$\2!t\cQ!vs+g01]O!uSdg01_2S4EQ4@!uN'FQ1MQ4Ep!$Lk$`JS4GO2S4H!s=%!#IL+3eO2S4I!s='!#Ht-S4J!s='!#HV&3!wv$K!s='!#G{/4L!s=&!#GW&g01aTS4MO2S4N!sV$!#Fb'3|O2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4U!#D^$4FQ4U!}rJn!}r/k!}r9j!sD/!}rAk!}r/k!}rP20!}rN!uY%1MQ4HQ4T!ubI22!ub/o!ub9n!sD/!ubAo!ub/o!ubQ4!ubO!uY$1MQ4IQ4S!ubJ6!ub-23!ub822!sD/!ub@23!ub-!s3%!ubM8!ubO!uY$1MQ4JQ4R!ubJ:!ub/7!ub96!sD/!ubA7!ub/7!ubQ<!ubO!uY$1MQ4KQ4Q!ubJ>!ub/;!ub9:!sD/!ubA;!ub/;!ubQ@!ubO!uY$1MQ4LQ4P!ubJB!ub/?!ub9>!sD/!ubA?!ub/?!ubQD!ubO!uY$1MQ4NQ4O!ubJF!ub/C!ub9B!sD/!ubAC!ub/C!ubQH!ubO!uY$1]g01bbS4Vp-0p-0Q1KQ28g01c>S4WO1g01cjS4XQ!s3&dJS4YQ!#Uw$S4Zg01dhS4[Q1K!sE$eFS4\g01ejS4]!s;'fUS4^g01g4S4_Q4_g01gTS4`g01h4S4aQ!sQ&Q4^Q!sG$Q!sB%XS4b!sB:i<S4c!sB7f3O6S4dg01i`S4e!se:jDS4f!#[9$joS4g!s1%kRS4hQ1KQ13O2S4ig01l5S4jQ1KQ3aO2S4kO3S4lg01lXS4mQ!sA%1tO2S4nO4g01m?S4oO7O7Q!u19Q!u+:4O6S4pQ!u#9Q!tz$Q4lQ4mg01m_S4q!s7$!tM%TO2S4rQ10Q4AO1O3S4sO4Q4oO7S4t!tZ$3JQ4_O1Q4tO8g01nB!t4,`O2S4ug01ndf0f2Q25Q32g01oVS4vO2S4wQ1J!s9$206f0f2O2Q4vO3dg020b!tN$Of1O3O4S4xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zY$6i274__p!s4%7i284__p!zu%8!zZ,1lQ1Mf1!#a~$f0!w^&y!wK$O2Q1Mf2Q1NQ4yQ!#FC$z!s=%!sT$1!sT&{!sB$!|3-6!s+$7!s+$8f0!sU$!%<Os!s%2!se2a!#i,,4|!#i@2!s$SS4}!#ja$Q3_p!$jz%i297__arith!wE$9i2:;liafast_de!wi%:Q1NQ3b!v?$Q1]Q!~u1!~c$Q!~k&Q4ZQ!~W&Q4\!zv9!~98!|%<d!{fBg!s+$i!{^&3qO2S4~O3S50Q4mQ4n!{\&!}3>!|pB!so&!|M+51!|M051O8Q4uQ4x!{G%!{;%!{2%!{&%!zz%!zrDqO2S52!zr352!w=$!zo1qO2!zlF4!#l#+O2Q3!$7J+f4O!to%9!xM-r!xM8!xP5g021AS53!w=$YQ1Kf2O2S54f!s@$_S55!vg$O4S56!xyrp!xyIg022=S57!s4$!#7a$!%K9%2S58!y?&2^O2S59O3O3S5:!yAK!#7N85O6S5;!y\B:!y\2<!y\1<!y\Ci2;4__x!#5R$;!yj:!ym'!yB'0Q2\f1!uc$O2S5=!yt-3!yt$=!yt52\f2!sX&!y{9;!z%8!#sy+Q3j!${}+!s>+f9O5!z34k!t0%+02DQ!%RsBp+02!$xo$g022`S5>p+02HO!${a$24>S5?Q2R!s;$p,1SQ4!$xm%!s=,!#UJ/!sB4S!sB>!#UT,!sB4!#UY,!sB3!#v7'4!$pT%!wk&N!#U_+f!zU$@!wE&!%0T$5AQ3}O2S5BQ1QQ1O!|q%Cg025RS5D!t,&Mf4f3O4!wf%S5E!#D8-i2<4len'!wk$<i2=2P!s2%=!vL%6eS5F!tu+1iQ1_!w,&O2S5!vW%g028<S5H!w,,!u5,!#u|'!t~%I!yc$AQ44O2S5JQ!t[1!tS%!tM/9_S5K!wY53!v]$K!vv5!s?1!#Y:-3!v@%Q43O2S5L!sK&I!#wm,43!#Fz&!#Ft&!s$5!#IKIN!#IK-K!#IK8J!sD/!#IK@K!#IK-K!#IKP!$~'N!|8%!$}S%!z\+K!|39K!|3>K!|3>K!|3>K!|3>K!|3;5@Q5BQ5CQ!{W+P!{W1M!yz>Q!{D+KQ1iQ!{8&Q!{3%K!{3/5IQ5JQ!ssBK!v853!s?0!zj9K!zj3!z_+L!z_S!vQ/L!x$9L!x$>L!x$>L!x$>L!x$>L!x$MQ!x$1N!x$HL!x$5L!x$6N!x$EL!x$;L!x$;L!x$<M!x$P!#3_IR!#3_-O!#3_8N!sD/!#3_@O!#3_-O!#3_P!%+UN!xy+N!zP9O!zP>O!zP>O!zP>O!zP>O!zPMT!zP1O!zPHO!zP5O!zP6O!zPEO!zP;O!zP;O!zP<P!zPQ!vO/P!wg>P!wg>P!wg>P!wg>P!wgMU!wg1P!wgHP!wg5P!wg6P!wgEP!wg;P!wg;P!wg<Q!wgN!#37IV!#37-S!#378R!sD/!#37@S!#37-S!#37PX!#37VR!z7>S!z7>S!z7>S!z7>S!z7MX!z71Q!z7HS!z75S!z76Q!z7ES!z7;S!z7;S!z7<T!z7O!vM/T!wI>T!wI>T!wI>T!wIMY!wI1R!wIHT!wI5T!wI6R!wIET!wI;T!wI;T!wI<U!wIL!~XJZ!~X/W!~X9V!sD/!~XAW!~X/W!~XQ\!~XWV!yq>W!yq>W!yq>W!yqM\!yq1S!yqHW!yq5W!yq6S!yqEW!yq;W!yq;W!yq<X!yqM!vK/X!w'>X!w'>X!w'M]!w'1T!w'HX!w'5X!w'6T!w'EX!w';X!w';X!w'<Y!w'J!}tJ^!}t/[!}t9Z!sD/!}tA[!}t/[!}tQ`!}tWZ!yS>[!yS>[!ySM`!yS1U!ySH[!yS5[!yS6U!ySE[!yS;[!yS;[!yS<\!ySK!vI/\!ve>\!veMa!ve1V!veH\!ve5\!ve6V!veE\!ve;\!ve;\!ve<]!veH!}8Jb!}8/_!}89^!sD/!}8A_!}8/_!}8Qd!}8W^!y5>_!y5Md!y51W!y5H_!y55_!y56W!y5E_!y5;_!y5;_!y5<`!y5I!vG/`!vGMe!vG1X!vGH`!vG5`!vG6X!vGE`!vG;`!vG;`!vG<a!vGF!|TJf!|T/c!|T9b!sD/!|TAc!|T/c!|TQh!|TWb!xoMh!xo1Y!xoHc!xo5c!xo6Y!xoEc!xo;c!xo;c!xo<d!xoFg02;:!sS$!#w5'+02cp+02IO5g02<[S5Z!#3L&!$pV-9!#xK$O!s%4TO1S5[O1S5\O1S5]O1S5^O1S5_O1S5!{/,!t,$=!t9$e!tK/dp+02JO5Q!tF+eQ22Q5`!yG&d!sa&?@p+02f!sa/ep+02K!sa/f!u%+{O2S5aQ5\g02@\!sT$!so&B<!sS&g!y=+!vU$!s^$!t]%f!{C$1cO7!t%,gQ!$oR73:O1O1S5bO1S5cO2Q5`g02CK!sp,!tE&DjS5d!$R$]HQ3P!%J='1]Q4Vg02FHS5eg02G3S5f!sG-O!$no$O!%Jv&O2S5gg02GKS5hg02H0S5i!zi$fQ3vQ1Qg02HOS5jQ3PQ1OQ25!{1$OO2S5k!tD,!%Kk%!sD&!t%,lO<!$2J3!$+Y%!$+T+!$'d?j!t>,mg02I1S5n!s<'!t6,o!$&?%!$&':Q5gf0!$#n$O4i2>7!$4[%!s9$>!vT%Q5e!ul$!%N#&OQ5`O1S5p!vR&!&3Z&S!&2r$5qO2S5rQ5hQ!vP1Q5j!v745lQ5pQ5q!v@&!sb%s!v;c5oQ!v'+!sy%t!u~Dr!u~,!us%O@g02IXS5ug02JeS5vQ1e!#4^$O2S5wQ3Pg02KA!$|u$1S!z='!z]-O6S5xQ1!$0C$K!yt$OO4S5yO4S5zQ5vQ5w!v1+5xQ!s?%{O2Q!{_e5]!x+1PQ5]!{K+4>O2S5|!wj:!{7$5kQ5]Q4>!w`&!sX%}!w`dm!w`,!sy%~!w`D|!w`3!uO05]Q!zH'4>!x\%60!uO9!uF%5}!z1&!y~f~Q5nQ!ysE60!u93S61O@Q5uQ!xu+5]!xp+62!xpi^!xp4^!#5=-2SO1S63O2S64!xxC^Q63!xx&!sX%5!xxo!sy%6!veD4!xxA^!xx+63!xx&7!xx:!uF$65!xxl66!xxJ7!xx58!xx3^!xx,9!xxf!#3f&]!#7u7!~t+!#78%!}L$6:!#7eL!|c&!#7Zh!~mE6:!xs4!|Z+{Q!|Ih!v8'^!vO9^!vO1!z{%;!vOM!z:&!vOi!|DF;!vO58!vO,!yxf5]!vJ3!s8$!#7;'!v@%<!#7;B!v6k~!v6J<!v6<62!v6$p+02l!&X%Op+02op+0!#OX$m!$s-$!&HWD!s],!&H]Tp+030!sg$!%?+$2nO!%?+%!s0%c!s0+d!s0&!&Bj0!sE+!&Bm8!sE+!&Bp5!sB+!&Hx3!#S<G35!#S<,32!#S<731!sD/!#S<?32!#S<,!s3%!#S<K37!#S<M!x>H3!u,$0!x>Y3!ui&a!ux&!x>%!s0%c!s0+d!s0&!x>4!sE%!x><!sE%!x>9!sB%!&N8bp+034!u?$!u:&2!u:+2!u:+2!u:+2!u:72!u:A2!u:>2O!&NSVp+039!zP/6!zP95!sD/!zPA6!zP/6!zPQ;!zPO!wbR6!u>$!wb&4!wb+4!wb+4!wb+4!wb'3M!#U,$36!#Yx+1!%w&9!vE&O!%w,+!s8+!%m3,!ss&S!ss'!%mp/!si4b!si>!%e~8!si4c!si3V!si+!#W~9!sT$!%_W+!sR$!sI$!sE-!xp$3X!sB8!zu$!%P3Q37!ta&!sl+!%P6135!wx+5!wx+5!wx+5O!%wi5!|h/6!|hA6!|h>6!|h\=!|h/:!|h99!sD/!|hA:!|h/:!|hQ?!|hK!|n+!z&+8!{bI7!{b47!zw69!{b?8!{b48!si9!{b=8!{b48!{b69!{b<8!{b49!{F/8!{b1!sB4!{bX:!ta&!sl+!{b38!{b+8!{b+8!{b+8O!&$M:!t'$!w7?9!w749!w76:!w7?9!w749!w76:!w7<9!w74:!vs/9!w71!sB4!w7X;!ta&!sl+!w739!w7+9!w7+9!w7+9O!%{C3!#3q-:!#3q@:!#3q=:!#3q[A!#3q->!#3q8=!sD/!#3q@>!#3q->!#3qPC!#3q\<!zk?;!zk4;!zk6=!zk?<!zk4<!zk6=!zk<<!zk4=!zO/<!zk1!sB4!zkX>!ta&!sl+!zk3<!zk+<!zk+<!zk+<O!&'08!t%$!vJ?=!vJ4=!vJ6>!vJ<=!vJ4>!v-/=!vJ1!sB4!vJX?!ta&!sl+!vJ3=!vJ+=!vJ+=!vJ+=O!%~Y1!~5/>!~5A>!~5>>!~5\E!~5/B!~59A!sD/!~5AB!~5/B!~5QG!~5]@!y~??!y~4?!y~6A!y~<@!y~4A!yb/@!y~1!sB4!y~XB!ta&!sl+!y~3!%o<'3!%o<'3!%o<'!sX$!&,Y4!t#$!u]<A!u]4B!uA/A!u]1!sB4!u]XC!ta&!sl+!u]3A!u]+A!u]+A!u]+AO!&%]/!|[/B!|[AB!|[>B!|[\!%i>-3!%i>83E!sD/!|[A!%i>-3!%i>P3K!|[U!y9'D!y9<C!y94E!xu/D!y91!sB4!y9XF!sq$!sl-!y93D!y9+D!y9+D!y9+DO!&/p4!s}%!tk-E!u/1!sB4!u/XG!sq$!sl-!u/3E!u/+E!u/+E!u/+EO!&+>,!{@/F!{@AF!{@>F!{@\!%nt-3!%nt83!sD0!{@A!%nt-3!%ntP3O!{@U!xc'H!xG/G!xc1I!sB/H!xc[J!sq$!sl-!xc3H!xc+H!xc+H!xc+H!xc/!tf%J!tf/I!tf[K!sq$!sl-!tf3I!tf+I!tf+I!tf+IO!&-X'!zI/J!zIAJ!zI>J!zI\!%s[-3!%s[83M!sD/!zIA!%s[-3!%s[P3S!zIU!xB$L!xB/K!xB[N!u`$!sl&L!xB6L!xB+L!xB+L!xB+LO!&3tWp+03O!v{&d!w2&!tH4M!tH+M!tH+M!tH+MO1O5!yb3N!ybAN!yb>N!yb\!%w[-3!%w[83Q!sD/!ybA!%w[-3!%w[P3W!ybU!w|RQp+03P!wJ&O!w|6P!w|+P!w|+P!w|+P!w|1!#`$-Q!#H0$e!w}/!#S_-!sF%!xL8!#Hw-!sM&f!sM2g02LZS6=Q4!tY'QO1O1Q42!so/1}Q3vQ3w!s{$x!sO/O2O1S6>Q!&/^$!s<'S6?O2!%6[%!%oq&!s9$1NQ3zQ6>!wD'O!#<r5R!zkAR!zk>R!zk\!%|d-3!%|d83U!sD/!zkA!%|d-3!%|dP3[!zkT!yK5S!yKBT!yKIT!yK9Q!yF/T!yFKT!yF,@!yF,!s<$S6A!yF5A!yF,@!yF9!uH/U!uHIU!uHFU!uHKU!uH,B!uH,!s<$S6C!uH5C!uH,B!{f=V!{fAV!{f>V!{f\!&&h-3!&&h83Y!sD/!{fA!&&h-3!&&hP3_!{fa!x|$W!x|IX!x|FX!x|KX!x|,D!x|,!s<$S6E!x|5E!x|,D!{D>c!wA&!twDY!twKY!tw,F!tw,!s<$S6G!tw5G!tw,F!zs;Z!zsAZ!zs>Z!zs\!&/y-3!&/y83]!sD/!zsA!&/y-3!&/yP3c!zsa!xS$[!xSF\!xSK\!xS,H!xS,!s<$S6I!xS5I!xS,H!xS2!tN/]!tNK]!tN,J!tN,!s<$S6K!tN5K!tN,J!yy9^!yyA^!yy>^!yy\!&48-3!&4883a!sD/!yyA!&48-3!&48P3g!yyW!x&/_!x&K`!x&,L!x&,!s<$S6M!x&5M!x&,L!x&3!t/8a!t/,N!t/,!s<$S6O!t/5O!t/,N!y17b!y1Ab!y1>b!y1\i!y1/f!y19e!sD/!y1Af!y1/f!y1Qk!#4+Y!wc8c!wc'!w`,!s9&!w]2!sE+d!sE&!wi%!sx5!sF&!s&$2!sf6e!sfBe!sf,!xh3f!xhAf!xh>f!xh\m!xh/j!xh9i!sD/!xhAj!xh/j!xhQo!xhU!wB1g!wBBh!wB=i!wBAi!wB>i!wB5!wY$Q!+9R9p+03kO5!u#$Q1M!$k8'3l!vX$cQ1SQ3oO1S6PO2S6QQ5`Q1}g02MnS6RQ!$k\2:O1S6SO2S6T!&?W/1!'|>$6UO2S6VO2S6W!%|v$6X!#TM$!tF71;O1S6YO2S6ZQ5`Q6T!sR>2Q12Q2zO1S6[O1S6\O1S6]O2S6^!u&%Q!t}$p!&b90wO1S6_O1S6`O1O2S6aQ!tm%b!tm&c!tA@20O1S6dO1S6eO2S6f!tu$a!tuC36!v+%gO1S6hO2S6iQ5`Q5!s_;5cO2S6j!u>,5!tu'k!tu&l!tAC!%{9$!$`5$mO1S6!&`i$6o!um%p!vB/!xA-{O2S6q!t;&r!t;&s!t;:3qO2S6t!uz$q!t_GV!tR%uO1S6v!tW%wQ5`!&Gd'!uJH18O1S6xO1S6yO1S6z!|f%S6{!uJ,22!u9&|!u9&}!$tf,!t#2!yP%~O1S70O2S71Q5!%$b+!$8`0O!#CU,!st+mQ!|4%!{@4mQ!{,:mQ!zb%!z'4mQ!yh:mQ!yH:mQ!y=%!y#4mQ!xR%!x'4mQ!wx:mQ!wS?mQ!v~%!vh1mQ!vME!#8YH43!#8Y,40!#8Y8o!sD/!#8Y?40!#8Y,!s3%!#8YK45!%%=N!v%'o!xu:40!xu:40!xu:40!xu:40!xu:40!xu:40!xu:40!xu:40!xu?40!xu740!xuG!sm/1!v2;1!v2;1!v2;1!v2;1!v2;1!v2;1!v2;1!v2@1!v281!v2D!|#J7!|#/4!|#843!sD/!|#A4!|#/4!|#Q9!|#V43!xZ;4!xZ;4!xZ;4!xZ;4!xZ;4!xZ;4!xZ;4!xZ@4!xZ84!xZE!sk/5!uo;5!uo;5!uo;5!uo;5!uo;5!uo;5!uo@5!uo85!uoB!{IJ;!{I/8!{I97!sD/!{IA8!{I/8!{IQ=!{IW7!x?;8!x?;8!x?;8!x?;8!x?;8!x?;8!x?@8!x?88!x?C!si/9!uT;9!uT;9!uT;9!uT;9!uT;9!uT@9!uT89!uT@!zkJ?!zk/<!zk9;!sD/!zkA<!zk/<!zkQA!zkW;!w|;<!w|;<!w|;<!w|;<!w|;<!w|@<!w|8<!w|A!sg/=!u9;=!u9;=!u9;=!u9;=!u9@=!u98=!u9>!z5JC!z5/@!z59?!sD/!z5A@!z5/@!z5QE!z5W?!wa;@!wa;@!wa;@!wa;@!wa@@!wa8@!wa?!se/A!tv;A!tv;A!tv;A!tv@A!tv8A!tv<!yWJG!yW/D!yW9C!sD/!yWAD!yW/D!yWQI!yWWC!wF;D!wF;D!wF;D!wF@D!wF8D!wF=!sc/E!t[;E!t[;E!t[@E!t[8E!t[:!xyJK!xy/H!xy9G!sD/!xyAH!xy/H!xyQM!xyWG!w';H!w';H!w'@H!w'8H!w';!sa/I!t@;I!t@@I!t@8I!t@8!xCJO!xC/L!xC9K!sD/!xCAL!xC/L!xCQQ!xCWK!vh;L!vh@L!vh8L!vh9!s_/M!s}@M!s}8M!s}6!weJS!we/P!we9O!sD/!weAP!we/P!weQU!weWO!vM@P!vM8P!vM7!s]/Q!s]8Q!s]4!w&JW!w&/T!w&9S!sD/!w&AT!w&/T!w&QY!w&WS!v,8T!v,4!vC%!,,#%!x@$!ut$!#s@$!s^+V!u3$i!#j^,!+m3&2S7!%^9%NKS73Q1<!u+&XQ2y!ts$5!sp>6v!sk'4Q5`Q!sf11|!sfD!#l8'!'P=$!tb,5!su6\Q15Q5q!+cX$76!t'D3p!st'7!st;1SQ2zO!+dz%78!t~M6mO1S79!u%/:!t36!v`Fo!sf';!sf535!t`J!+si,2S7<!tX6p!spD5b!sf'=!tX67!tXG!'YN'2S7>!sk69!v,E!#|%%S7?!sf6<!wgKn!v,/@!xl?U!xl+A!tkE!$&R%S7B!sy>6n!sy+!&e[$5!sv<`O1S7DO1S7EO2S7F!s|>79!s|+G!s|%!#3J&!s$1!#5uI\!#5u-Y!#5u8X!sD/!#5u@Y!#5u-Y!#5uP^!#5uVXQ72!vL3Z!#4`8YQ!#4K4[!#4K8YQ!#4#4[Q!#3q7YQ!#3\4[Q!#3I7YQ!~z5[!~z9YQ!~e5[!~e9YQ!~F5[!~F9YQ!~15[!~19YQ!}o5[!}o9YQ!}Z5[!}Z9YQ!};5[Q!}$8YQ!|k5[Q!|X5YQ!|=5[Q!|&B!t7/Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,9Z!y,6\!y,6Z!y,6\!y,@!#6/I`!#6/-]!#6/8\!sD/!#6/@]!#6/-]!#6/Pb!#6/V\!{U6^!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U9]!{U6_!{U6]!{U6_!{UA!t5/^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX9^!xX6`!xX6^!xX6`!xX>!#5,Id!#5,-a!#5,8`!sD/!#5,@a!#5,-a!#5,Pf!#5,V`!{$6b!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$9a!{$6c!{$6a!{$6c!{$?!t3/b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'9b!x'6d!x'6b!x'6d!x'<!#4'Ih!#4'-e!#4'8d!sD/!#4'@e!#4'-e!#4'Pj!#4'Vd!zS6f!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS9e!zS6g!zS6e!zS6g!zS=!t1/f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV9f!wV6h!wV6f!wV6h!wV:!#3%Il!#3%-i!#3%8h!sD/!#3%@i!#3%-i!#3%Pn!#3%Vh!y~6j!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~9i!y~6k!y~6i!y~6k!y~;!t//j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%9j!w%6l!w%6j!w%6l!w%8!~#I50!~#/m!~#9l!sD/!~#Am!~#/m!~#P52!~#Wl!yQ6n!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ9m!yQ6o!yQ6m!yQ6o!yQ9!t,/n!vT550!vT9n!vT550!vT9n!vT550!vT9n!vT550!vT9n!vT550!vT9n!vT550!vT6n!vT550!vT6!|}J4!|}-51!|}850!sD/!|}@51!|}-!s3%!|}M6!|}V50!x|62!x|851!x|63!x|851!x|63!x|851!x|63!x|851!x|63!x|851!x|63!x|551!x|63!x|7!t'/2!v#64!v#92!v#64!v#92!v#64!v#92!v#64!v#92!v#64!v#62!v#64!v#4!{{J8!{{/5!{{94!sD/!{{A5!{{/5!{{Q:!{{W4!xO66!xO95!xO67!xO95!xO67!xO95!xO67!xO95!xO67!xO65!xO67!xO5!t%/6!uR68!uR96!uR68!uR96!uR68!uR96!uR68!uR66!uR68!uR2!zyJ<!zy/9!zy98!sD/!zyA9!zy/9!zyQ>!zyW8!wz6:!wz99!wz6;!wz99!wz6;!wz99!wz6;!wz69!wz6;!wz3!t#/:!t}6<!t}9:!t}6<!t}9:!t}6<!t}6:!t}6<!t}0!ywJ@!yw/=!yw9<!sD/!ywA=!yw/=!ywQB!ywW<!wM6>!wM9=!wM6?!wM9=!wM6?!wM6=!wM6?!wM1!s}/>!tP6@!tP9>!tP6@!tP6>!tP6@!tP-!xuJ!+to-5!+to85@!sD/!xuA!+to-5!+toP5F!xuW@!vx6B!vx9A!vx6C!vx6A!vx6C!vx/!s{/B!s{6D!s{6B!s{6D!s{+!wsJH!ws/E!ws9D!sD/!wsAE!ws/E!wsQJ!wsWD!vK6F!vK6E!vK6G!vK+p!xe$!-QU,!sm$O3p,3HGXg02O5!%l_'Gp,1Ep,1Np,1C!-6P%6Q1!+wJ%p,1GO2S7HQ!%FM%}p,1GQ6eO2S7I!%?;%6YO2S7JO2S7KQ!%AT&g02PVS7L!sV$1{O2S7M!-7O$7N!y6,!tT+Q5\Q7Lg02Q6S7O!-8$+!t/%SO2S7PO2O5S7Q!t1$!+Y[$2RQ!%@g,WO1S7RO2S7SO1S7TQ!so,O2Q1Q!s6-Q7SO2O2S7U!tZ2!uX'1{!'->&RnS7V!sn+5S7W!tO+Q1OQ!sB-!t2%!s6+Q7J!t2%X!t2:34O2!un+TI!s^,!u`&Y!s^;;!tj$p,1EO5S7Z!t^/!s;$2Q1Qp,1E!tP+[!sp:6S!tP$g02UbS7\!u\/]!u\1\!u\2\!t|12S7^!t2:21!t|'NO5S7_!t|2N!t|'N!t|+`!t|;P!sp'CO5S7a!sp2C!sp'C!sp+b!xL;SQ6zO1S7cO2S7d!wK%Q!-?8,7PO2S7eO5S7!,#S,7T!sJ-O2S7gQ1Q!s]0!yl&h!+'D$WBg02Xa!sE'p,1Eg02Z=!v]/1SQ1r!st%i!ts%O4!sd%Z[S7jg02\:S7k!sj-N!sM&3Q!sE$]US7l!sE-C!sE'!tY%mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7!}v$|O2S7}O2S7~!#75I!++6-5!++685J!sD/!#75@K!#75-K!#75P!++6N7HQ7~Q1MQ7KQ7}!ubJ!'z9-5!'z985N!sD/!ubA!'z9-5!'z9P5!'z9N!uY%1MQ7NQ7|!ubJ!'pd-5!'pd85R!sD/!ubA!'pd-5!'pdP5!'pdN!uY%1MQ7QQ7{!ubJ!'gn-5!'gn85V!sD/!ubAW!ub/W!ubQ!'gnN!uY%1MQ7UQ7z!ubJ!'_\-5!'_\85Z!sD/!ubA!'_\-5!'_\P5!'_\N!uY%1MQ7WQ7y!ubJ!'X--5!'X-85^!sD/!ubA!'X--5!'X-P5!'X-N!uY%1MQ7XQ7x!ubJ!'Q<-5!'Q<85b!sD/!ubA!'Q<-5!'Q<P5!'Q<N!uY%1MQ7YQ7w!ubJj!ub/g!ub9f!sD/!ubAg!ub/g!ubQl!ubO!uY$1MQ7ZQ7v!ubJ!+t3-5!+t385j!sD/!ubA!+t3-5!+t3P6!+t3N!uY%1MQ7[Q7u!ubI6!+t3-5!+t385n!sD/!ubA!+t3-5!+t3P6!+t3N!uY%1MQ7]Q7t!ubJ!+t3-6!+t3862!sD/!ub@6!+t3-6!+t3P6!+t3N!uY%1MQ7^Q7s!ubJ!+t3-6!+t3866!sD/!ubA!+t3-6!+t3P6!+t3N!uY%1MQ7_Q7r!ubJ!+t3-6!+t386:!sD/!ubA!+t3-6!+t3P6!+t3N!uY%1MQ7`Q7q!ubJ!+t3-6!+t386>!sD/!ubA!+t3-6!+t3P6!+t3N!uY%1MQ7aQ7p!ubJ!+t3-6!+t386B!sD/!ubA!+t3-6!+t3P6!+t3N!uY%1MQ7bQ7o!ubJJ!ub/G!ub9F!sD/!ubAG!ub/G!ubQL!ubO!uY$1MQ7fQ7n!ubJ!#Qv-6!#Qv86J!sD/!ubA!#Qv-6!#QvP6!#QvO!uY$1MQ7hQ7m!ubJ!#Qv-6!#Qv86N!sD/!ubA!#Qv-6!#QvP6!#QvO!uY$1KQ5iQ26Q5w!'_<'f1Q3vf0O1O4g02_3S80O3S81g02`U!&Qa=p,1L!#[o%f2O2S82Q3vf1O1p,3HGAg02b8!seB!#e-9!,=s$KQ1K!ty4f0O4Q80O3g02cYS83g02di!t5BO7S84Q82f1!vK'i2?1w!vP$?i2@1o!s1$@S85!we$!->,$Kp,1EQ1OO3O1S86Q83Q84!#ae$i!sn'Q1MQ4X!'M_$1JQ1?!s4'O1S87Q!#\~+g02fLS88!sF'f0O2S89O3S8:!t$+!,[|$vg02fnf1O1O!'5{'O2S8;!u3,A1l!u$$A!tN287Q!#]z+Q!t,%<!t,+CQ!sj,!se&86Q1l!#i#'E!t=,Q!,A|-!#d[$!yc'!yw%S8=!t#%!xq'4O!xn$3O1O3f0Q85Q8=f1f7Q3vf6O1f5O3i2B2_H!zY$Bi2C2AG!s2$C!xE$2n20110!s#$12!s/&i2D1HpB212DO:i2E3Hin!sZ$E!s+$?!s+$@!{=&81Q!x~$hLp!'gx>Q!zg+!v'0?!xr%!z{$Sg02i^!#k<&3RNG!zh:7!#ba$k;S8>!sU3Q6eO4S8?Q1M!w-$QQ1OQ7iO2Q!sR4!yi$4!~O1!xG,8:!sX5NQ8;!sX-!xy28<!sX5C!sX586g02l[S8@!tX-1O!v5'!xW'A!#5pIX!#5p-U!#5p8T!sD/!#5p@U!#5p-U!#5pPZ!#5pM!wh%5Dg02mc!#px,!x,%B!xP%o3!s@13S8C!xG$@!x_13S8Dg030P!s=4EO2S8FO2S8GQ!vqL!%5C-6!%5C86X!sD/!vqA!%5C-6!%5CP6!%5CK!vw,BQ8G!vC$CQ8F!ukM!%%#-6!%%#86\!sD/!ukA!%%#-6!%%#P6b!ukU!ub$1MQ8DQ8E!ukM!$ue-6!$ue86`!sD/!ukA!$ue-6!$ueP6f!ukU!ub'1!,QW%GQ1}Q6e!#zo$8HO2S8IQ!#r{$6e!#z%%21!t`$2i!#>%&!s/'1!&>7&7Lf1Q6YO2Q1O!&>O-7Lf0!s>2Nf!/O:$2!t4&7If0O2g0322!w5%memf1Q1_f!#Yw$!/G1%O2i2F3RHI!uO$FO2i2G3RLO!s5$GO2O2S8J!sv%!,6i$8Kf6Q8IQ8Jg033GS8LQ1TQ6UO2S8!,vn&1TO2S8N!#xa%6UO!'s9&6VO2S8!+ed/S8P!sN&!s\%QQ4Vg033oS8!#}i$U!#@C$!#;S$H2Ha!ti$HS8SQ!sS$!t4'!t%$!+KR+!sI$Ug034SS8V!#45$!sI$W!#xV'GO2S8XQ8T!si'R!sM-Y!xR1S8ZQ8VQ1_Q7I!#?z-[!sU&\!sj&8[O2S8]!s{/Q!sK+^!sz3_Q1]i2I7__sat97pB212Ii2J!s7&8!s7$Ji2K!s7&!,'0$Ki2L8!s7$10!'hN$LS8`!,7k~!,7k]!s/%!'wJ$eO2S8a!+,9&!|$$bO3O3S8c!,8%i!so&!,1K&!,AM0!u#H8aO3S8d!,2:08e!,8ah!~g%f!,8a28f!,1k4!vK%g!,8dG!~W&8Xp,1G!+;a$!,1M+!#ED&M3WG'!s3$M!#EE<Q8Kg035Dp!&wSA!%\+$!'r'0p,2HAp+06dp+06cp+06b!#>=%!#7[$!zb$!z\Z!'~FEi!wt+h!xbI5m!xT$!s^,i!xTCS8!zy%QQ1O!#L/$k!~E%f!~k$l!wo/S8mf0p,1Gp+01KO2!wZ/!'u@%!+%4e8a!'tSB!#6x%eO2!'t[&!s+$>S8nf0f;OE!+B7'6c!#C}'g036]!s<&d!s<&g0389S8o!#9w$Q1}Q7MQ7L!#;++pO2!$4}$1K!#:F$f0!$7/$8qi2N1z!vb$NQ!sh%1O!sM+!st%f0Q!sh-OO3!sU&5kQ7Mp+01BO6Q7LQ7I!sI$g038W!th&Q1{O3O6!yw&8jQ!wA/L!wA28nf0O8!+EO'!uU+!uk$96p!'$5Hp+06fp+0!{B%dQ!$2:%!s4$cfDQ7cQ5\!/TE%!#Tn,Q1OQ2^O4!s7,7cQ3vQ5\O1S8rO4S8sO!/Tl&!s^0{Q1{O4Q8sO3S8t!sH634!t$%!sH%u!sH7;!sj/v!sH66S!sj/w!sH621!sj/x!sj7P!sH/y!sH67c!t4/z!/Vn$8!yY$|O2S8}O2S8~O2S90O2S91O2Q2@Q8tQ91!s/$uQ90!s/$vQ8~!s/$wQ8}!s/$xQ8|!s/$yQ8{Q1dQ!t,$Q25Q5wQ8sO!/WN'!/WV-!sA$Q80!/V|$!#4T]!#4#Q!,LW07cO2S92O3S93!#:]&!#4=B94Q1KQ!#43&!#9/$!sn%5O2S96!#4>/97!{{,M!{{3!#7Ay!#<7%!,Wn$rQ1<O3S98!#6o&99!#=3N93Q59O3S9:Q4mQ!sl+!vCC!z3$!#<n%6eO2S9;Q7JO2S9<!s>%Q95Q2^O2!s<$!vP/!vM,I!#7e2!s^$7dQ8r!s^&efJOC!$G]'6e!~o+O5g03:PS9=!$>50!#8Ql!v|,0Q1:O1O3S9>!#8dH7PO2S9?!#8g0!&ha-7!vO$@Q1QQ7e!$B`&9Ag03;7S9B!~/&!#8;&7eO3S9Ci2O1v!wC$OS9DQ7e!+=M%7eO2O4!#LU%9D!#Li'9D!#P1I!$$T-6!$$T86j!sD/!#P1@!$$T-6!$$TP7!$$TN1KQ9C!#;=%7e!x#$!y>'m!y>%f0O!zl%Nf6f1f0O6!sI,l!sI&1O5!sj0!wj'f0O2S9EQ1Qf0!wh+F!st+2f!'Q}%!sS%!sD$GQ1Qf2!sS&g03;Q!v|$!#;5'+06mp+06S!$Op,6n!&du&6!yK$HQ5`Q1L!sR$O1!{L$=!#Fr$!s:$nO1!u_/70Q!sX$!u_-!|k'6g!ud/o!sN%p,1G!sz%L!sd$!ti/op+06U!ti-70!ti'!$Kw%!xN&o!%yj%g03?5Q!/`U02g03?WS9I!sF%@:!sF3S9JO2Q9JQ32Q!sL$!z_F7:!/]c6!,aB-!s/'2!,a29S9K!%m@$9!un$!$$V$S9M!{M-32Q1=f2!t8H2}!t39N!t3&O!st%g03@W!vS%7!+,G-7!+,G,!t=3!/`74!s/-7D!tF7!tL'P!/^b$!/a->!&i,$!/`O5S9Q!sd$n0!#Kx%20000S9R!s701!v[,!~a@7!$+3-7!$+3P7!$+3;S9S!~d,f1Q2h!}o08qi2P4hc3!sJ%P!#G77!~&&!#G/1!zb,f0O6f;f:O6!#6|%;!#[Q$!#3$/!#qF'@O1S9TO1S9Ug03A4S9!'^>%78Q2>Q7dO1S9WQ5\O4Q88Q9Tg03B:S9X!#4J$2O!'$r%8lQ1Qf!$T9'9Y!tK&!#\v%!|0F?Q!{@%!&MH39O!s=,!wzA!&MA-7!&MAP7!&MAH12Di2Q5R!wj%112Qi2R3Chc!s3$!/cn$PQ1JQ9UQ!vh+7Q!v`0Q!v[$!#;:$2O3Q9A!xJ'e!vK$g03C7S9Zg03CXS9[g03DfS9\!st&:g03F2S9]p+07=g03G<Q1KQ27!#w=$S!s0%Q1c!s9'!#T@$!s=&!&,:&!sV+GQ28Q1KO1!#Fx+S9^g03GYS9_O3S9`g03HfS9ag03IoS9bO4S9cO3S9dg03K9S9eg03LGS9!+KN$!s%g5pO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9!sX$qO1S9rO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0Q1SQ1`O1S:1Q5`g03MUS:2Q9fQ!sL$:3g03NcS:4Q6PO1O2S:5O4S:6Q27Q9[Q!v/$P1S:7Q:5!#d0$:8Q1t!uS$PO1Q:4Q1OO1O4S:9!sZ%g03Q?S::Q4vg03RMS:;!sL'!sT/<!t0+Q:3Q6PQ5`Q!w=/!u6%=O1S:>O1S:?O1S:@O4S:A!s`&::Q3?Q:;Q:@!t#/B!sE/g03S?S:Cg03T1Q6UQ:@O2S:D!sW/E!tX-7Q:2!sv&7cO1O2!uj&F!uj:G!tZ1C!u`7H!t--@!#S;%!sE-I!sE-0Q70!v#&!ul%JO4S:K!sH06YQ5`!tu$JQ:4Q6S!w}%LO4S:M!sP1P!sP'7Q:L!#hr$:4!0,&$:NO2S:OO4S:P!s[1h!s['3!sS${!t,%QO4S:R!sP05c!t,-Q!t,&!s}$SO4S:T!v9'<Q28Q9[O1O3S:UO3S:VO3S:WO3S:XO3S:YO3S:ZO3S:[O3S:\O3S:]O3S:^O3S:_O3S:`O3S:aO3S:bg03U?S:c!#3K&Q1}Q1cQ:!tu$d!v\$HQ9Hp+01d!#8y%9H!#9m+9Hf0!#9e'!#OyG!#g&H!#f|$PO2S:eO3S:fg03VSS:gQ:f!#KoA!#O&,!tq$!#O,$!sq$hQ:hO3!#Ni,SO1!#Nd/7L!uT$!#pz$\Q1{Q3v!+mO$:iO2O2S:jO2g03W:S:kQ9HQ:j!#Rg_!#i%88i!vEBl!#S%00Q1q!x~%l!#S-&:mO7S:n!#S3+b!#dSW4m!w6,S:o!sVA:fQ5n!#Sl,!#SnHMQ9EQ!-&w$3]O2S:pO2S:q!#KF'!#iR%!x-$rO2S:sQ1QQ:r!$jg%!#T+3Sp+05cO2S:t!xI/O3O6O8Q2iQ9TQ9T!t,$!#<|0;Q2>Q1}g03W]S:uQ!#<7$>Q9`Q9aQ9bO4S:vQ:0O2S:w!|/$O1Q5`!#=T&f!s?$x!'5|&g03XgS:yf0O1Q:uQ:vQ:5O2O3O2i2S2bs!uy$SO2eQ!#=X+Q9cQ:6O4eQ9Z!~x$dQ:9Q:ag03YdS:z!sN'!#L$$a!}N%4\Q!#r%&!zDtdO7S:{!y\+!#ieD!s+$7S:|!#o5&MQ9Ef1O2S:}Q!#id0!#nU$S:~f0Q3c!x$,3!}H0!#XBlk!#X/H3a!#im2!~@`t!#]FI!~146u!~1$;0!#]KM4z!|X${!$yo+!sl$2S;1!|8:4h!#`eV!#3SU4i!#3S0;2!#3SF4!#5#&!#8=GMQ1Nf0Q:hO2S;3Q1QQ:hQ4y!#3,%!#8B9O:!~sF!}x'8O!-0k%!+MY'O4Q!~S,Q!~N1!#?|%2O3S;4!#JM%!~P79!~P1<Q:`Q5k!sy'u!sJ$!sr'S;5Q;5O3eS;6!sn3<O4eS;7!sq-AQ:_Q!#=s,!#Xx'p,1Gf:!#=g$p,1GQ!#;u&!s?$!#=iniQ:g!#v0+!#hlA;8!tW+f0!tU%1!s>$9!#[C$!#=E3!u2$:jO2Q:k!s2&!}e_!#h,-!#kwD!#=TYi!#;m1S;:O8!~=G9!-^2$Of!'I@%!#_|'!#;P0!#h\5^p+01b!#6Y0!#;XK!{5'3O2Q6P!#;=+!{^<@O2S;;O3!{Y>A!{Y1BQ:^!#pUhg03[@S;<!#4PW:gQ5m!#4P'=!v>$!w\D8!}`&f!0C3%;>Q24!wS?bO2S;?!{/0!$Lm&!~L'@O2!~D$O1!vX4B!vX1EQ:]p+01X!sg1D!sg&!se4E!se1GQ:\Q!#??/GQ6eQ7dfE!#{b-Q!t~28n!wt`e!#;[H!#ri$!#;HO1NQ9;!$9,$;@Q1NQ8gQ!#;C7GfI!#;@~!#;@3!#wH'S;A!sVA93Q5nQ8d!#;@U1}f0!#wt$;BO2S;CQ1QQ;BQ9;!#;J1G!#;J]F!#;J;!#;'?G!z71HQ:[Q!#:a4H!sL1IQ:Z!#:^-!#uy&Q1Of2!#c@3K!#oB$!#:Z%S;D!sH&!#kn,;D!xV,!s%/27Q4Wg03[dS;Eg03\PS;F!#I=$]9S;G!s1&b!s-%^C!$<|&;Hg03^aS;IQ1KQ5]O2S;JO3S;KQ!s9%3PO2S;LO3g03_JS;MO2S;N!t>%Q!s/]!za%!$$%3!#GF'3!t]$!s+/!#GX$f5Q!-HE-5O2S;Of5!sE'O4O4!sI+!sY,!sS%3O2S;P!sI$1!sI22!sY:4O2S;QO4O4O4S;R!~wC;=!#<mB!sHE!$?<:!#VvE!$,D$VO2S;SQ4kO3S;TQ4m!s?'~O2S;U!#@W'!swE;UQ4~O3S;VQ4mQ;S!#>0,W!u=|g03`6S;X!uH,3nO2S;Y!u='1!zz+ZO3S;[Q!s-%\!tr$!uUI!uG&[!uG-]!uGw!tc&S!tcIT!tc4^!tcD!vm@!$<h$bO2S;_Q5nQ;Z!#7j'`!$1,K!#F|-O8!s$,!#SNE;i2T4__x!#5#$Ti2U4__x4!s4$Ui2V4__x!sV%!#4~38qQ;>!$bF'f5!#R5$6!$Ct'6!'_&$;af5O2O2S;b!sS+Q1_f5!}p%cf4O2f7!s\+7!s\&dQ;c!s]%e!s]06!#3W$ff5!s]3aO2S;gQ;f!s]%hQ1QQ1bf6O2S;i!#7c+6!#pw,!s+A!-PW0T!s+$U!s+$Vf0!#o4'!$bo-!#8V-f6f:p+04@p+04Bp+04Dp+05FO;!#>Q/7eQ:k!$0S1!#Yb-!#983Q;EQ;F!zL$G!s+$H!#8U%5^O2S;jO3S;kQ;LO3Q!#8X$l!s^'!s/\!#8XA!#6sf!-WpP7O6S;m!#LrF!#cH/!u;%!#A&'!#8VB!#6?C!#4@D!~}E!~E/!#OS_>!#4C,n!~dS!~\%!~T%!~L%!s+$7!zC68qQ1Mf6!#|a%SO2O2Q;bQ;eQ;hQ;i!#e''!~h%Qf6!#}-%!}'e!s+$7f0Q7g!}4G]!}48<!#Ek/3!$HL%e!#kW/8r!#3I$oO2Q:kQ7eQ;o!#KS^;!#jC+;n!#T4GFQ9Y!#Jn0Q7ef3!#Jm0!#SdL;;Q7c!#S\$\!#GpGI!#GJ0KQ:Y!#GJ/!''z/!wS,+02V!#G7&!sC'1!#G_&!s8'!#[A3;8Q;9!#6P,O1S;p!#5{0!-O&,!#Z$%!s7/!#p-~!#p-9!-k4$!#os+;qO7S;r!xV,:!#nXO5!/X0$S;sO2S;tQ!$-T-!#nB5!w8/5OO2S;u!y/Y:wQ70!#YeEJ!#mm$!yF<K!yF1MQ:X!yF/!'dS&Q6Tp+037!y:&6T!y4,6T!#x4~SO2S;vO3S;wQ:gQ;w!#Cu'!#x/N!sl$xQ;x!#ak&Q!zf56T!z`+!s1$!#3>_r!#8jB!#DHB4m!ub/!#FY?w!#vXU!zh%!#vB-!vA$y!$j9$;y!z{6Q!zi^6Y!ziFL!ziBM!zi1PQ:W!zi0!'u?%Q6Xp+03;!zi'X!zi-X!zi-!,`J%XO2!xl$X!xl,XQ:jg03`YS;z!{Q${O2S;{!#_o+1{!#`\%|O1S;}!{o+Q1}!#:#%6R!s_,~!t0&!s6&<0!$8A+S<1Q9=!sA,!,bj'!s4$!$Lg,<0!w`%<0!sB$!w`'S<4g03a:S<5!sk,!%$i$!tq$2S<7!sk$!s7$!sk%N!sk$O!sk/8g03aaS<9!sk,:Q;|!uN&;~Q!%#j+S<;g03bGS<<!sS,=!sS,<0Q6T!sS,>!sd$!s=$1KQ;z!%h:3<?!vu,7P!vu%<@O1!#9q&!$G+,!vz$7PQ6R!sl5AO2!$:z$!tH+BQ!$RA2O2S<CQ9?Q9!1G\&<DQ<5!sK5EQ1Q!t[&!$tm$!s4$7e!v\%!$;w$!v\-FQ<9!sk5GQ<@!v2'A!v_0HQ<<!sV5I!sV,7e!sE-!s^,J!so$!#]j&;z!#qQ$!wG$KQ!zD'!s;%!zE,!sK-LO2Q7M!vB/MQ9=!sG-NQ!z1/7MO2S<O!ut$M!z42PQ<5!s_-QQ!y}/7!+Cv%!%uN$!s\-RQ<9!s\-S!yL-L!v@0TQ<<!sO-U!sO,7Mp,1G!sP,V!sa$K!t:$Kf5Q25g03bmS<Wg03cSS<X!|]'O2Q<3eS<YO1S<Z!#=W&Qf!|_'S<[f=Q25Q<WQ!s\%!#F|$Q9?eO1S<\!#GF+8O2S<]Q1Qf8!$EQ&<^fEQ!t&%_!sO,@O2S<`Q1Qf@!t4+a!/%85!#P9>IQ1KQ9iO2S<b!s:1hO2S<c!s:03TO2S<dg03d4S<e!#[8$d]!t%$!vi$fQ;LO3S<gO3S<hO3!#Pz&<i!tG:jO2S<j!#Qn2<cO3S<k!sQ1gO2S<l!s:'jQ!t3%m!#Q&%!t5%n!t5&!s/,i!s/4!sJF!tt+!ti+!t[25_O2S<o!tR$!tM-p!so'p!t%^pO2S<q!s:1`O2S<r!ur,!s/&J!tO+!tU-!t7E!t+,J!t51[O2S<s!vx&tO3S<u!t#5<i!#UO:!s$3!#g9>!s+-!#f,$6O2S<vf6!#g5+!s23!sS$;O!s=/!s?-!#f}&6Q!#gNI6Q!#gD'<w!#J+Y!#BEE!#d$%:O2S<x!#J4&<y!saA<xQ5nQ8b!#Ti+<z!#XxC!#DZ9!#z,U8b!#z,/O6S<{!#bSH!#hK';vO3Q:g!s7&!/4;$8bQ4iO3Q<xO3S<|!#bw'!#Yg~!#YgL!#hDE!%%Y+<}!suaT!su2~!#[UN!zam!-+F%}O2S=0!#i9/!u6BY!u61=1!#^uD!#Kp]!#m0&S=2!#a0:8O6S=3!tT~!#ly+S=4!tT;9O6S=5!tT/!#3>\!#Q`'nO3S=!,v\&S=!waB=6!#Nn3!s$3S=!#a6]i2W4__x!sF%W!s+$!/<v7!s%/!#@?&5O2S=9Q1Qf5!#@?&=:Q;|!$-3'S=;!#S_+6!&5^$!#ED&f!sU$<f7O2S==!#C&&!#bA+!#l^$9!/DL+!s8,a!s8+QQ1bf8!#HF%NQ4}Q1_f:f9O!%3S$f:!%3a%!u&,=O2S=>f?!s:%=>fA!sD-Q1}f;!+MD$=!sH$QQ=?!$5&8!s+JS=@!s;2!#d#BW!#d,$!s+$8f0Q3cQ3sfC!#d88fDf2fIp+04Xp+04Zp+04\p+05?p+05@p+05^p+05_p+05gp+06;OCS=A!#TI-i2X2H!#bO$Xi2Y2H!%<x$Yi2Z3H1!s?%Zi2[2r!$'o$[i2\2q!s2%\i2]3H1!/A@$]i2^3H1!z5%^i2_3H1!zH%_!sk'`3H1!s`%`i2a2r!$F[$ai2b2q!s2%bi2c3H1!s3%ci2d2H!tv%di2e2H!%>S$e!tp'f2H6!s2$!/T=$0i2g1q!s1$gi2h2H!tg%hi2i2H!tf%ii2j2H!te%j!s+$Xi2k2H!td%k!#WNP!$9xFO!#WNAP!#WN0RQ:V!#WN/!+,G%Q5ap+02k!#WN%5aQ!#WN'5a!#_9w8bO3S=BQ:gQ=B!#_-V1{O2S=CQ=CO!$X7A5a!#YE'!s1$!#_3^!$Vhg!ug-!#7C?B!#_3U!$VO3!vF%D!#3v%D!#_36!$V?Y!zc$h!zcFQ!zcBR!zc1TQ:U!zc0!+-S%Q6lp+02g!#_3&l!y$,6l!#_34l!#^%%l!#_3+lQ:jQ;z!{F$!v5$E!#WR'!s:$!#^p,!sI+F!sm%!s6+G!#W[,=HQ9=!sA,I!#WZ/=G!w:&G!#WW0=JQ<5!s[,K!#WV/!s[%N!s[$!#WV-=LQ<9!s[,M!#W++=F!#WU-=NQ<<!sN,O!sN-GQ5a!sN,P!s_$!s=$1KQ<?Q<BQ<CQ<DQ<EQ<FQ<GQ<HQ<IQ!#[11<KQ<MQ<NQ<PQ<QQ<RQ<SQ<TQ<UQ!#XO0Q<ZQ<[Q<\Q<^Q<_Q!#VkR!#V`'!#VU'<lQ!#U}$!#SI&=Q!#QuErQ!#QN/S=R!s[?!#Uy$!sP&S!sP&!t6+!s/,!sA+R!sA3!u7>!#Xf%!$?2%2S=T!#SD$=U!tC-V!t$4S!v9Fr!#TS9\O2!#UM/!t3&W!t&'W!uG=V!#ThS!#RxD!#QO[!#PaQSQ8b!#Pa$!#PH6=!$$`b!#FHH=:Q!#Ex-!#FD$Q!#Ed,!#CD`Q!#BG0!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!sJ-`!s+$a!s+$b!s+$c!s+$d!s+$e!sz-!#A?%!s+$g!s+$!/j$$i!s+$!#A$%!s+$!#@zP5c!#9=ES!#9=AT!$\L2!$sF%Q;7g03eFS=X!sB%O2O6!s$?g03egS=Y!t+/!$tC%6Q:bO3O4S=ZeQ=Zg03g4!s{$!tY';Q:v!1hs$!$tr%!s/%!$u+'!$ub&!$v='!$v{'!$wV'!$x%'!$xQ'!$x~+!$yk&!$zM+A!t:49!t{,!$v@'!s$?S=[f0O4Q!ug+;Q:vQ=[O4S=\eQ=\g03hHS=]!w\$=!%+]%?Q1^O2S=^Q2?!%dn+!sD-pO2S=_Q2DO3S=`!sG6yO2S=a!1|a,S=b!sM6|O2S=cQ2PO3S=dQ4VO2S=eO2S=fO2p+071Q=]Q=`Q=fp+070!s4$bQ=e!%;:$=]Q!s\$!%<V%]!#`T$!%/m$!t8%=^Q2>Q!$oo'?!$oo-=gQ:0O2O!+~r,=Q=_!sW&=gQ:N!sD4a!sD-3!sD4c!sD-!${t&21!#8^$h!sT&4VO!%0H%S=ieQ=ieg03hcQ=g!to%27!-c3$g03j1S=jO2S=k!%Ok%=jQ1TQ:0O4Q27Q!s=0oQ:N!s=6xQ:3!s=6{Q=hO4Q28Q=k!yY,S=lO3S=meQ=mQ=]Q1MQ3_!&`A$!0aW4!s%~!s%Q!/x^d!s$GS=nO1S=oO2S=p!#UO%!#HZ'cO2S=qQ1QQ1cQ!sJ%rO2S=s!sM&4=!vd$!%3r%63O2S=tO2S=u!sG&3mQ1Q!$3w+!si%vO2S=w!sH&8X!wO%G!wO4!%A[1!s%~!s%=r!v_E!s$cS=xO2S=yO2S=z!#30%{O2S=|O2S=}O2Q=]Q3_Q=p!#Oj%:|Q!$w=1fO!$gb/!$G+/!$7~k4dQ:mO7S=~!#@dI!$Dt$j!}Q$oO2S>!$aa&S>!/|@J!$zE&f1Q:pO2S>2!$8$$!sv%3!#?j37f0!0%1%!v56O4Q=]Q=sQ=}!s/$qQ=r!$JO2!#F32d!s/&=TQ;LO!#s-+!#E;&S>4!#rb2!#q3%1Q54O4S>5!$4YC!#inw!#ic%!$Vg$iQ;Z!$I5'Q4pO7S>6!x4I!#g@%!sn+_O3S>7!#Eu'!#EhM!$G8-QQ1bf1O2S>8!#3t%!#c-$1f2O2S>9O2f3O2S>:!#47&_f2!$UB$>;O2!#EW?7f0Q4D!%n>%!&yw$Ip+05J!/z;1!|2{!{zC!$A2-O7S><!wNI>7Q5nQ>!$k4J!|N51Nf0!0nH&>=!wI$_f1!vs&>!|`$!|]9[!vf+j!|^8uQ=|Q=]Q4=Q=t!#4Q14?!%ry'+05K!#4U~!#4U,!wIF!-lC'!%x^KiQ!-fA-!wFZ4>!#kA$Qf!-kk$!w884=!vS>!w;&wQ={Q=]Q3mQ=v!#8f2s!$Fc/R!w<~!w</;q!vj-!#80V;sO2Q!#7{:m!uJ?!v3&zQ4VQ=]Q8XQ=y!v3&!%r[1eO!%i^k!$u~J!#;N/xO2!yXJQ1KQ;@!#;5%x!yA1!$uz%!%tx1O4!#JH,!#JJ%!#CP%g03k?S>?!#JL%@!#JL->@Q9}O2S>A!#a1$>A!~k$!#D91>?Q>@Q9~O2S>B!sO&B!sO=:=O2S>!#t?%>C!{S$!sO9>O2S>!#fh%>D!sx>?O2S>!',9$Q>E!vi%2!#K<,O2S>FeQ>Feg03lIQ>@!#K9%5iQ1KO2S>GQ1!-rM&9}Q=oO4S>HQ27Q!s@0~!s@&I!s@3:=Q63O4S>J!s@4>!sZ&K!s@4?Q=xO4S>LQ28Q>GO1S>M!#Q|,>NO2S>OeQ>O!#bH$eQ4Veg03mX!wr&A!wr-Q>MO2S>PeQ>PQ=]g03ngS>Q!#R`%!xL'B!xL0RQ1hg0405S>SQ32g041AS>T!%Lb%7EO3S>UQ3?O4S>VO4S>WQ1MQ!s{-!sh$Q!sc$Q>TQ!%R1$1!,NM$sO1O1S>XO3S>Y!sk&ZO4S>[!skB3Q6PQ6YO3S>\!s^&]O4S>^!s^BFQ1tQ!t>%_!s^&`O4S>a!s^B@Q7cQ6]O3S>b!s^&cO4S>!#TI%>eO2S>fO2S>g!#H?$!z9%6Q!#iP$!%MM$7E!%r;%!#Dd2!#D3,!#Cvf!#BzP!#at$>7Q:eO3S>h!#Bza>8Q!#BU+}Q>;!#wz$!#BSSKp+05L!#BSo!#AbJ!v0+!%|7%EO2O3Q!%xrN!v30>=!xq&>>!xq,!#AbBl!#:@3!#S\+}Q:uQ>R!%K4$>i!w#&!t3'i!t3,O2eg042MS>jQ>RQ>UO2eQ32p-0g043XS>k!{I'VO3g0445S>l!{j-g045?S>m!sL-S>nO4Q!sv&nO2!%jE,101eQ>WeQ=]Q>[Q>g!{n,!,R]$9H!&?^$>o!$+?$>p!u+,oQ>X!u+&g045\S>q!,]@17>O1O1O2S>rO1S>s!t%&3vQ>!'9=$>tQ>qQ3yO1S>u!sD'zO2S>vQ8V!,T''>w!sB&22O2!&AN,|!zb1S>xQ8MQ8PQ8SQ8UQ!&E-$3\O2S>yQ!&D{'3\O!$UJ&3]!sh3z!&D@%!&Dh$3\!&Dh+!y7$HS>{!&Db/!sh0!sF$|!tF&6SO2S>}!tF,6SO2Q9?!t>1~!t>06S!t>4?0!t>07PO2S?1!tA0?2!tA&4BO2S?3!tA,4B!ua+!&>C/000S?4!tI04B!tI55!tI0!&?,1HS?6!tF&1YO2S?7!tF,1Y!tF+1Z!tF38!tF01Y!tF59!tF0!sh0!sF$:Q8VQ!,_W&?;!v~'a!y30b!tF3<g046AS?!$WI4?>!yv'!$UY+2Q?1Q9!#o`/S??!ug&7RO2S?@!ug,7R!ug+7S!tG3A!ug07R!ug5B!xR1S!ug3C!yj'!w/$D!yj-!w/,!#4Q/!tF$E!yr1!w/6F!tF1J!tF3GQ?!$WS,?HQ8X!w['!s7$IQ<!&NH0?JQ8WQ8ZQ8\Q8_!wm$!,a:%?K!u%'q!wm0r!u+3L!s\$T!s\&!#6@&6T!s\0W!s\3NQ8V!#4\&!sK&9HO2S?O!s\,>o!s\1Q8V!,d>'?!&PQ&5!y\1k!t73Q!#vF5!#:v2!$O;5!#[i%4!$Np&Qf4!$Np/!s4-!$Nc+4!sV+!sf,!$O/$O4!#NtC!s=:!#?DJ;S!#?D$?R!#\3&!#]IB!t$F!%#F-!,lI&O3S?S!t238iO8S?T!$LuD!tDC5n!$P{&4O2S?!$G['?V!#_iY!$H<<6O6!$H9[=4Q;m!sd-=7!%#w_!#~1=!}t%}f!%Oa%!{R$9G!{D'!/lT%Q5CQ1MQ=9f6O2S?X!s3&8!|j+1}f4!&Q9%!|,/!s+2!#~f<!$Bx1!$Bv11GQ>of2p+02@p+05mp+06AO!#~z$9i2l!&Wa%7!$BC$li2m!s8'!$@i$mi2n!s8'!#Bm$ni2o!s8&8!#~V$oi2p!s8'!$<:$pi2q!s8'!#Sm$qi2r!s8'!wD%ri2s!s8'!wP%si2t!s8'!#Fy$ti2u!s8'!$B7$ui2v!s8'!u&%vi2w!s8'!u&%wi2x!s8'!u&%xi2y!s8&9!u&%yi2z!s8'!u&%zi2{!s8'!u&%{i2|!s8'!u&%|i2}!s8'!u&%}i2~!s8'!u&%~i30!s8'!u&$30i31!s8'!u&$31i32!s8'!u&$32i33!s8'!u&$33i34!s8%20!u&$34i355cst!$E}$35i364cstr!s4$6Q;zQ9H!$,I$!$:B'9H!$:B/!sF&S?Y!$:B$!s6+Z!$:B+Q9=!sn+!$:<-?Z!#;g$?Z!$:</Q<5!sU,!$:6,!sU%N!sU$!$:6,Q<9!tt,!$9`&?Y!$:0,Q<<!sH6ZQ9H!sH+?Y!s:&1!$qL$!&Q^$S?[!uo,22!uo0!sI+\!uo%!s6+]!$=3,?^Q9=!sA,_!uu1!/Rv%?]!uu0S?`Q<5!s[,a!u{1]!u{&]!$=30?bQ<9!s[,c!u_-\!$=3-?dQ<<!sN,e!sN-]Q2!u0-f!s_$!s=$!v2%6q!sZ&g!v2,6q!v20!sI+h!$A-%!s6'i!v2/jQ9=!sA,k!v21i!v2&i!v22lQ<5!s[,m!v21i!v2&i!v22nQ<9!s[,o!ub-h!v20pQ<<!sN,q!sN-iQ6q!sN,r!s_$!s=$1KQ=EQ=HQ=IQ=JQ=KQ=LQ=MQ=NQ=OQ!$@i1;zQ6!$AE%?s!v\-!$Cu0!sI+t!v\&!s6'u!v\/v!v\$!sA'w!v\1u!v\&u!v\2x!v\$!s['y!v\1u!v\&u!v\2z!v\$!s['{!v4-t!v\0|!v\$!sN'}!sN-uQ6!$Cu+?~!s_$!s=$1KQ;{Q<1Q<2Q<4Q<6Q<8Q<:Q<;Q<=Q!${l1<ZQ<[f=!$sU$@0Q1MQ!$st&!u\%S@1!$Cd$fM!sK&!$X],HO2S@3Q1QfH!sU+4fU!sO&5!sO,PO2S@6Q1QfP!sO+7f]!sO&8!sO,X!w'$fX!sL+9Q!&n@%1{O2Q8XQ?I!wW&<L!#FT48[!sN&]!sN,!&m\$!wz/!sV&1!$;v$I!s+$JS@:!$F<No!$Bf&kQ<t!#{t'S@;!sP&@;!$B=-!$AyM!#A_9<yQ!$cXG!s=9!$B=J?R!$B2:!#`p:!$k2C!$j;D!$if}=5Q!$h\0!#_2D!%7u'>X!#_23S@<!$dk0!$E:~!s%$?X!$E:16P!$E:0!%Ql-4f3O2S@=f3!%S%+;aQ@=O!#_Z%;d!$d:';!&p,$!%Gr$f=Q1Nf8!$cu'!%RK%!#]}'!|E/!s+D!#F{<!$c%8!$%H$!'8A$Qf!}`%S@>f[!$c;9\f2fap+057p+05\p+05]p+06;p+06<O!%lN/!s+$!$G[/i373H1!#C^$7i383H22!s3$8i393H2!s@%9i3:2r!x;$3:i3;2q!s2%;i3<3H3!#CX$<i3=3H!t9%3=i3>3H2!#DM$>!sk'?3H2!#E+$?i3@2r!y;$3@i3A2q!s2%Ai3B3H25!s3$Bi3C3H!y[%3Ci3D3H!yn%3D!tr'E3H21!s3$Ei3F2r!u3%Fi3G2q!s2%Gi3H3H!$I;$3Hi3I3H1!tr%Ii3J3H1!tr%J!s+$7i3K3H1!tr%KpB!$Jp~!$JpC!#g_78O2S@?!&xE'!{R$@?!zZ,O2e!#fb&Y!#gZ'Q!#gU+ZO3Q!#gP/Q!#gK+ZO3S@@!#gK'@@!#gK5[!#gK$^Q>fQ=]Q?O!tR%p,1S!#\t$!#p43!$bTU!#7E+:o!#kwO:}Q:s!}147!$;9/hO!$%Ln!$:rK!%GC1YO2S@A!#n[_!#4H&1!w?,!uq9_!uq:!yx93O2S@B!#nY0@B!t2,!yx-\!yx7]!yx>]O3S@C!yx,C!yx6^!yx%aQ>e!#nE27d!#`4$@D!#nE$@E!tp,D!{j,Q>sQ>tQ>uQ>vQ>wQ!#l~1>yQ>zQ>{Q>|Q>}Q>~Q?0Q?2Q?3Q?4Q?5Q?6Q?7Q?8Q?9Q?:Q?;Q?<Q?>Q??Q?@Q?AQ?BQ?CQ?DQ?EQ?FQ?GQ?HQ!#cz+V!tw'!u3&7dO2S@F!#b,+@D!#C22\Q8_Q?KQ?LQ?MQ?NQ?PQ?Q!#;K/!#b<9!$>s+!#ac&3!sA23!#ac~!#ac/?UQ92O3S@G!#`W2!#`RF!#_r\4Q5;!#^t5!#?uQ!%__096Q!#^E1!#Ha$4O2f5O!#^?,3!#^?>!#><6!#4=,,1GQ@Df5!#]y&6AO7!}X-l!s+$m!s+$n!s+$o!s+$!%R_$!$wB$r!s+$s!s+$!$o?$!%OR$v!s+$w!s+$!uz%y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#=a%!#<@$!#<-$!#<_$!#<r$!#=,$6Q;zQ7d!#Jy$!#Pp'7d!#Pp/!sF&S@H!#Pp$!s6+I!#ZK0!sn'!#Pj-@I!#Pj$@I!#Kn/Q<5!sU,!#Pd,!sU%N!sU$!#ZK1!tt+!#P6&@H!#ZK1!sH5IQ7d!sH+@H!s:&1KQ?[Q?^Q?_Q?`Q?aQ?bQ?cQ?dQ?eQ!#Wi1?gQ?jQ?kQ?lQ?mQ?nQ?oQ?pQ?qQ!#U/[?sQ?vQ?wQ?xQ?yQ?zQ?{Q?|Q?}Q!#RM`Q@0Q!#R4&Q@2Q@4Q@5Q@7Q@8Q@9Q!#On&Q!#Ob;s!#Ob&!%E9'dO3Q!$lT,!#Oa+!#p%>!s+-;Pf3!#oo,!s2G!#5V0!#p`+!#Pn\!#3Y/!#Pnx@G!#PnQ!#?IE?UQ8a!#?>$!%9:'!s}+!#No&!#5p_1MQ9Gf3O2!#NJ/3Q7cO2Q1}Q=<f4!~C-!#@3$3Q6e!%3B03!#MgA!#69:@>f[p,1G!#Lh$f~!#60/!$m-93!#L6$!#Ia$!#It$!sP$3;!s+$<!s+$=!s+$>!sJ-?!s+$@!s+$A!s+$B!s+$C!s+$D!sz-E!s+$F!s+$G!s+$H!s+$I!s+$!#J{%!s+$!#Jt~!#Jt[FO2S@J!#Jt1J!#Jt7_!#Cz6`!#Cz=`O3S@K!#Cz+K!#Cz5a!#Cz$d!$HU%@F!#Jt'GQ6]!#Jt/Q94Q!'3F-gO!$Hfk!'2cP!#IB+]!$8tSQ!&I+%!#I6&]O!'2R>cO!$H|3!x15@O2S@L!%sy$!x1+L!t%,!x1-b!x17c!x1>cO3S@M!x1,M!x16de!$Jb/g0472!st/!$Gx$!sw$O2S@NQ>VQ27Q@NQ>Z!s/']!s/'`!s/'cQ28Q@N!$r2-S@OO4S@PeQ@PQ9ZQ1eQ1eQ=jQ1KO2S@QQ5iO2S@RQ@RQ1eQ!s7$p-0f0!sM+p-0f1g048AS@S!&yO%1hQ1=Q5i!&@b+!$G9$H!$G9,f1O2f0O2O1f2O4O2i3L1yi3M1si3N1kn200113L!'L4$13M13Ni3O1ai3P1n!sD&O!sD'L13PpB013OS@TQ1h!tw%Q1h!tr%Q:0Q:1O4Q5`O4S@U!v/$R!sN78Q1tO4!&BR+S@V!sS=3Q6P!s{+W!sN=F!s{4X!sS=@Q7cO4Q5\O4S@Y!sN=0Q70!tK+Z!sN?6Y!sN+[!sN@!uC,\!sN@h!sN+]!sN?5c!sN+^!z8$RO1S@_O3S@`O3S@aO3S@bO3S@!{y$dO3S@eO3S@fO3S@gO3S@hg049LS@i!yo&!22R$Q!&pB$:ig04:]S@j!%6u%:!zj$k!&cUgoQ4m!%W~+!#4/:!~y$!0]<&{!'NI3@l!$iO3!tc36!$[0Z!'Y$A;_Q4mQ5!&XO,@m!#77+!$i@U!$hJ'58O3S@n!$Lb/!#7b$:!&_m$@!0aQ+!#8GD@o!%0=$!st+@n!t0&p!u1+!$iTY!1e4&!'ib$2S@!%@,&>9Q!$Je$:1O2S@r!#81+r!#L-$1}Q>9f!sZ$s!#QD/!$N,4!#90%bO2!$N5/OO4S@!%@i0:Q!#5vCC!$V1-@u!$K`$@v!&on-O2S@weQ!s&'9ZQ@RQ@TQ@VQ@gQ!|7+1}!%oZ$S!#[&%xQ1t!uO%1_Q6RQ1_Q3b!'cw,@y!sO&zQ@xO2!'{v,>p!'#''3v!#4r'1S@{g04<@!}1&@{O2S@|!}1m!0h-D!}1/!t|'!}63}!%r}$!u|%!%v_+6VQ1OO3S@~O1SA!/1\%!%#l$}Q2\Q6V!u|%7L!va,A1!#Sr/!s|,8O!#?$+A!+ce%A1!sB$!#Ss,!sV,1Q!tN&2SA!%vU&6V!sa&NQA1!#T#2!sa,@~!#S^&x!#T$0!sI6A1p,1S!#T&+x!s;%!~%$z!$Bt'!us'!$2=+6VQ>oO!$22&!uq%3!$223!up53!up&3!up3!t:,!ud/3!ud&3!$226!u@1>o!$224!ub23!$22->o!s:&!ua%!{A&!ua,@y!xU-z!ua%!{f'A4!ua1!sc'!ua04!ua&4!ua4!t:+!ua/4!ua&4!ua4!sU'!xF,z!ua2!sH4A4Q@y!xD,z!s:&1!%Gn~<\Q<^fE!%xc/!up%Q8OeSA5O1SA6Q1MQ!%x3&!sD%SA7fMQ!sE%8Q1MQ!$'V&!sE'9fU!sE&:!sE$!$'L%!sE';!%I+A!s%/!#Y>2!%I/,!s/&q!#YP3oO3SA<!%Ez,!$&F$A=!st4r!$&y3!%u1'K!sf5>!sf&!s/,=!s/4!sJ~!$+K-!s$?!#\-C;Of:!#[\,:!sC0!%uc$:O2SA?!sM3!$MZ,2!s~6!sa%8O2!s^;!t9+!sP%7O2SA@!t#1!#]<-!s+-<v!sn04!#]w0!tX:9O2SAA!t[?!tF/!#C7Z!$Kg8<O6!#A]AhQ1KQ6[O2SABQ5nQ!$NW'SAC!#_;[!%vkV?S!%vk2AD!#U:H!#Dj%g!uF-xO2SAE!&a7$AFQ5o!%w+4?SQ;ZO3QABO3SAG!#`fL!%o1\!&`K&6xO1O2SAH!#FHGAH!w^0O7SAI!w^Z!vpK!vF%AEQ:e!vW858O3QAHO3SAJ!vW~!vW16yO2SAK!z]+L!{[;=!$TDG!v@aAE!v564iO3QAKO3SAM!v5M!&e'UAF!v5,36O2SAN!#M'MAN!&iJ$AOQ4mQAE!yo+!tyw!$\I%!&iB,19O2Q?UO3SAP!s-&Q!tW$!u:I!u+&P!u+~KQ!t`&E!t`IF!t`S!#4|?_!~M$!&l4'!#S\^=6!#RX+58!%|1$AR!yAOR!#6:$!sl+=6!x@0;Z!{[%5oO3!&a1,!$>c&SAS!$>rji3Q4__x7pB013Qi3R4__x8!s4$Ri3S4__x9!s4$Si3T5__x10!s5$!#o|&B!%}1@!s%/Mf:Q1Qf9!#E\&@~!%}/+AT!#pU&_Q;g!#R#,!#Ij&f4O2f;!#pb-!$#t&:O2Q1Qf:!s}'!sq,}f9!$@l$!sk+5O2SAUf<!sn7;O2f?!sf-f;!s^,!~j$Vf=!s^/!&mW&;!&mW$<!#W6&f<Q3q!t{&2!$B+/;!#BW$Wf:O2f=!sV+=!&#:$AW!sW4<f;O2SAX!tj$!sW0aO2QAX!sW%QQ1b!tM%!uA%}f:!$2:$AYQ!%~u$!sv$=?!vu1AY!t4+!va$!sB'!s$%!u\%!s+\!$C9G3Q!s+$R!s+$S!s+$!#u:%!s+$8f0Q1Qf!#Tx&Z!wn&EO2SA[fEfLfS!$CW9FfMfTf4fKf3fRf2fYp+04np+050p+052p+064OF!#[/-!s+$!#v3@!#u[~!#u[~!#u[8!#]o?@u!'Bo8O2SA\eQ!s&'!#]^+WQ@f!#]^'p!'MZ'!#fo'=dQ@kQ!#e0&Q!#tJA!#798!'FVB!#6?$:f!#by+!'FaQ;3!|9&:h!#b0$!'F_E!vcB!'=o1O2SA]eQ!s&'!v^,XQ@e!#a>/8Y!#a2-8^Q8Y!}[/Q@E!#`o'@{p,4FRgdQ@|Q!#^{&G!#Y50p!&Rw+6V!sr%!'Ch%!|k%^!#^e2G!#Y85!118%A^!#Y82!t>-!#Y9-!sV$NQA^!#^Z5G!#Xp18Y!#^Z3!sI3A^p!&R\,!sX$K!t'$K!$6L%!uh0!$6L+6VQ@D!$6A'!uf%_!$6A3!ue5_!ue&_!ue3!t:,!ud/_!ud&_!$6A6!u@1@D!$6A4!ub2_!$6A/D!s:&!ua%!+KI%!ua,8[!xJ-^!ua%!+Kn&A`!ua1!sc'!ua0`!ua&`!ua4!t:+!ua/`!ua&`!ua4!sU'!xF,^!ua2!sH4A`Q8[!xD,^!s:&!#^Z~!#^Z$QA6QA7QA8QA9QA:Q!#]PO!s%+27Q4Wg04?GSAa!#\_&j!#]^2!#]U+rO3Q;J!#Zj%!#]B+g!sO3!&VU%kO2SAbO3!t$4!&X]'kQ<!uz%fQ=TO3SAc!#[s,;M!#_{$d!#\V&a!t_4j!t',q!#^x,K!tq<Ab!sM-!s8%<!s|'jQ!tM8e!tM'!s/+d!s/4!sJ~!#_Bk<vf=!#\R,=!#],5<O2!sJ3!#_?AA?!sW;!t/8=O2f8!t/;!#_G9A@!s}0!#_GH;!u@=!'@W3=QAA!$-v&!$M9Y!&'7K!#RL$UO2SAf!&Tr6!#W|$_!$3X$!sS%WO2SAg!#M`+!#YK[!#Xh8?O6Q!#`e]!#_wVAf!$@2$!#_i&!#_PM!#]}~!#]}-fQ92!tk&!#]dc!#]+<@!#]+~!#]+&!y~$!#\kN!st@g!#eh/!sr+!#U'0O!$l{e3Q!#Tw$!#To$!#Tf$i3U5__x11!s5$Ui3V!s5$2!s5$Vi3W!s5$3!s5$W!#U;T!s%'!$FV&f5Q!&S$'=O2f9!#T%/f>Q1Qf<!#?\%!#Ti,_!$mF$6e!#Fs/1}QAUf>!#Tl0=!sj$=!sj5}f9!$Gw'AVf?!#UK6>O2fC!#UK97O2f@!s[/!sG$?Q1O!+U'%NQ1}f>!#UU$!#Sn'f?!#UU$>!#T|3>f<O2SAhf<!t#%!sV&@!#UU%h!sW4?f=O2SAi!vW$!sW0aO2QAiO!#UU+>O!#UU,<!#UU%j!#V'$!s3%k!sf'QAk!vq2j!s+$h!#UYq!#Uek3!sP$3!sP$3!$rJ2AZQA[f8!#Ue$f7!#Ug7G!#Uk,=!#Um12H!#Ur7K!#OM-!#S>,!#Ur~!#Ur~!#Urq!']?6O2SAleQ!s&'!#R:+YQ@d!#Ur-!'d5%Q5\Q8rp,3FRg!$3V%8rO2!$3Sm9!#eh'!$3SD2^!'z:X!#WQ9!'bgB:Q4m!'bgS;C!}x&;B!+X2$!'b[E!x7B@O2!'AY-O2SAmeQ!s&'!x2,ZQ@cQ!$Bo2!'AE$:iQ@j!#Z|-!$A-^!$@=a!$@/770O2O3SAn!#kgNn!#\4'!$?yc!$?h470O2SAo!#78+o!#\^$!$?^@Q!$?AK@v!'@m-O2SApeQ!s&'!xC,[Q@b!xC4!'@B$!xC~!xCc@AO3SAq!x;Oq!x;~!$y~$A!$D}+Ar!x;t!'>?,O2SAseQ!s&'!x;,\Q@a!x;5Q!x;~!x;^!%p7'!x,G>h!x,~!+:]$At!x,,t!x,u!#g#0ueQ!s&'!x,,]Q@`!x,5i!#6_~!#6_k6h!#6_$v!}JOv!xC~!t`$SAw!xC,w!xCuh!xC0xeQ!s&'!xC,^Q@_!xC5j!xC~!xCm5c!xC%y!xCOy!xC~!0Lp$Az!xC,z!xCt!&[\,O2SA{eQ!s&'=X!xC%!&Zh8g04@3SA|!t#&@uQ!$^`$@UQ@hO3SA}O3SA~eQA~Q25Q4X!$^U$B0QA}O2Q1JQB0g04A?Q2Rg04BLQ>MQ28!$eE%=j!td$27Q=j!+V9&!$T=$B1Q28Q=jO1!5E=%KQ9P!s/&1S!&NJ3!s%51Q6~!&LJ:!+\`&Q9Q!s/'N!t&4!t,C!5HY$SB2!t2B1!&PN4!+h]11Q!sk?!+^O2O3Q28g04CUO1O5SB3!+Yg+!s%b:?O1SB4!tY;!s$9SB5Q4vQ27Q32!s/,3?!s/<4vQ28Q32!$k}/B6!vL$?!x`$Q88Q=jQ:5!'@I$!s<2!+?{'B7!sD6@!sZ1!sJ1!sX8J!t48L!s<8O!s<8Q!s<8S!%$j$!s<&!#ki8SB8g04D`Q9KQ=lQ>N!&$k%9^O2Q@OO5SB9O7SB:Q!|v$B;dQB;g04F2p,2fxQ2RQB3QB5QB6QB8!si&@Op+07EQ9^Q9_!$_e$Q9K!+iG%BQ2mg04GCQ:4Q9NO1SB<Q!}6,P!}D+B!s/':0!sF,5[!}d/5\!s40]!s40^!s40_!s4+=h!s=-p!s=+!+_[&!s4&J!sK,9i!sp/9j!s40k!s40l!s40m!s40n!s40o!t9,3!s/'L!s/'N!s/'O!s/'Q!s/'S!sj-v!sx0w!s40x!s40y!s40z!s40{!s40|O!#5N,!s$aSB=!#3/$HRSB>O1QB4Q!&>E$!&?D'!&?3'!&>z'!&>i'>LQ!&>r13P!#4y%=!0_C$B?O4!sJ4!$'?%!sB8T!s=85[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9p!s=89g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9!u\:q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!&G&-!s$c!t2$SQ>U!s/'Y!s/'\!s/'_!s/'bQ28Q>S!~R/!#AZ%>SQ>S!#AZ$!sH%Q27Q1eQ@RQ=jO2SB@Q1h!s4%Q@^Q:S!uS%!s=0]Q:Q!s=6\Q:O!s=6[Q:L!s=6ZQ:J!s=6Y!+om+!sB4X!sB>WQ:@!s=6V!sY>UQ:5O4Q28QB@!#5t99SBAQ=[!#F&%25Q1eg04I^SBBQ4X!&we$2SBCQ1hQ!s9,Q!s[$O4SBD!#F0%Cg04Jm!#<L+4v!#<O%B9Q!&xU&8QBDO3dQ4wg04L4SBEQ16f0O1Q16f1O!2eI$JQ16f2O1f1f0!&|x'73f3f2O2!s/%!$yZ$BF!#I\$!sI,2f1!sI%!%,+$!sc%6f3O1f!,u6,SBGQBF!sB&4O1!t$$!sB&g04LR!616%3f0n20!%0e&12!s-%0i3X2b!#uw$Xi3Y2b!#v:$Y!s+$PSBHQ!uM4BGpB113X!s+$Y!s+$PSBIf0Q1<Q9LQ2>Q9KO1SBJ!#iq%9K!vt%!uM$!sK%!uO$Q1<QBJO2O3d!,Tx%kf6f5f4f3!+H5$B0QA}!s+$!#KD&!$yL$F!$yL-BK!'9d'Af1QB:f0O6ON!,'j-g04M6SBLQBKg04NAQBAO1SBM!wY%MQ1fQ1JQ32Q33f0g04OKg04PYQ=lg04QgO2QBMO2O2Q3?O3SBN!uC$!,'3,!-,85!tD%S0SBO!%4U%CQBKQBAO4!,,H:F!#C#%!-/T4>Q:u!u2%T:!u2&PO2O1g04UBSBQQBK!s_$g04VO!sG&RO!-:f&O!,+d/!,-z/BL!vp&G!vp0SQ!v:0!ug5I!ug8Q!ub+DQBS!ub@G!ub&D!ub:SQ!uX%QBQQBS!sy&!uI9!,1CFH!t=&E!,1C8!-i/E7!-i/-7!-i/P7!-i/Ef0!wY3I!wY0T!wYCK!wYBFQBT!wY@I!vB&F!wY:T!wY/T!sy&!wY3!u80J!u80UQBMf1!u852<!#5Z$!u>&L!u>BGQBU!u>@J!u>&!-6G11!u>'U!u>/U!sy&!u>1!yiGL!t5&I!yi9I!yiFI!yi/I!yiQN!yiH!wQ+L!&`;-BMf3!wN86!wN-O!wNBJ!t$&M!xS0V!wa@M!vR&!1n%14!wa'V!wa/V!sP%!wa3!u+57!u+-P!u+BK!u+&N!u+0W!u+@N!u+&!-:L15!u+'W!u+/W!sP%!u+0!yeGP!t3&M!ye9M!yeFM!ye/M!yeQRf1O2SBX!#4SD!wB19!wB$!s^3!w90N!w9&Q!w90Y!w9@Q!v+&!1lw18!w9'Y!w9/Y!sP%!w91!tP/O!tP&R!tP0Z!tP@R!tP&!-=M19!tP'Z!tP/Z!sP%!tP-!xaGT!t1&Q!xa9Q!xaFQ!xa/Q!xaQV!#3HH!vc'Q!vc&T!#3P/!v`>U!uU&!1kG1<Q!'=u-U!wY0[!vs/!uW$R!vs1!t89V!t8&!-j7$SB\!t;+=Q2>!#]z%]!sH,O4SB^f!&V]$2!s{0!sa3!tv+V!tv0_QB<!tv+_!t#&8QB>!#hz$!t{@W!t{&!0Nm1>Q!tp%!0Nf&!w]%ef0O1QB^QBHQ!#H0'OQB]!#H$&N!#H$2O!#H$+]!#H$/!xm&!,QB$9NQ!6>f%<!sj$dO3QB]!,Ml%=QB]!~=$!u79Y!u7&!1h\$SB`!u:+@f0!s?,O4i3Z1bpB013Zf1Q9Of0O6!s{;X!s{&!-8Z1?!{r&!-8S'9B!|eDZ!sq&W!|e9!-mhE7W!|e/W!|eQ!-mhCf@Q=]!z41!va-!tt&!1lY/!6:q1@O4SB!-}A$!#7,&@Q2rO2SBbQ2tO3SBc!uH3!1m,-7!1m,,!sk/BQ!6:+5BQ2yO2Q!68W$!uK%SBd!s/'e!uz02<fB!#<z,!1me5SBfO2SBgO2SBhO2f0Q=]QBaQBhQ!'L?,f@!'L<$Bi!'L<3f@!'L9$Bj!'L9$Bk!sD3yO2SBl!'L6-Bm!sJ3|O2SBn!'L3$Bo!sD235O2SBpQ2>Q6TO1SBqO3SBr!sL37O2SBs!sL$XO1SB!w>$u!sL39O2SBvQ2>Q5aO1SBwO3SBx!sI0<O2SBy!so$lO1SBzO3SB{O2SB!tu$}O2SB~O2SC0O2SC1O!+t/$=!w'&Y!vI$Q1=!sz%f0!vQ$!}+%p!#?q$if8Q1^Q25!#R@$!s2$!6=73!6;0$SC!zi&O6!w`$kQC1!t=3p!t=2D!t=/JQBjf8Q1p!t=-pQ!s|2mQC0!s|3y!s|2!x,+!t&,IQBlf8Q1y!t&-y!t&3oQB~!t&3|!t&2P!s|/HQBnf8Q1|!s|-|!s|3rQB}g04WXSC3Q1=Q!y5%!#8l'Y!#8l-C4g04X6SC5QB=!/eS&1QBqf<Q!2aq$5!si$qO2SC6O6QBr!#6u&q!tu/Bq!tu'QC6Q2<fA!ss$f0O6i3[1!$Gv$[!tm$uQB|Q!th&s!th&C4Q!tP&7!tP'tf<Q37!tP,tO2SC7O6QBu!tP't!tP0t!tP,7!tP&7!tP%!tK-xQB{!tK'v!tK49!tK'wf<Q!2Ws$!tK%wO2SC8O6QBx!tK'w!tK0w!tK,8!tK&9!tK0!tB&y!tB4<!tB'zf<Q!2QJ$!tB%zO2SC9O6QB{!tB'z!tB0z!tB,9!tB&<!tB/!%hO+O4O4QB!%mo$BcQBg!t]'b!t]32r!t]&2tf<Q2r!t]+2!wF$:O6QBc!zq'!wF02!wF-:!t]%2r!wF4eQBfQ2wg04Y@SC;QBdf0fQO1O2i3\2Hc!sh$\!#7O$f:f1g04Y_f1QC2Q3>Q4wf0O5O2i3]2Hr!sR$]pB0120!u^,i3^3Hms!tB$!$M}$ki3_4__rc!s:$_!s]$^i3`4Hinv!s4$`!-69&1!-69$1!-69+!t,$ki3a3Hf!t@%a!sSEb2H!$ZI$b!sRC!s+$1!-7`1!sL$122000i3c1e!u-$ci3d5Hacc!uQ%di3e4Hac!uK%ei3f4Hsok!s4$fi3g3Hfb!s3$gi3h3Hv!s3%hi3i5Hpin!sk%ii3j4Hsc!&-b$ji3k4Hsc!&-v$!ti%D!s+$Q!s+$Rf<f;f:f9f0O!$1;$Di3l2H!%2f$lf0O1Q2wQC;!#Jn;!,p@/9Rp!,l}-!,kd/0f4O1!s6%!t#%n10213Z12001021113c1113P!ty$!$SH$0i3m3C!t\&!-c|I7!-vh-7!-vh872!sD/!#Bj@!-vh-7!-vhP7!-vhKei3n3C!$6y$3ni3o3C5!|r%o!s+,2Q!s+$Ri3p5E!,o<&3p!sp$P!z-+0!z-3!sg$c!sg1q2S!$X4$q!s+%i3r3WG!yJ%ri3s3_H!#kN$si3t3_!wH&t!t9$B!t97!{g-Di3u2WG!sX$u!sRC!sL$q!sLC!|[7!sF'!zr%v2D!#:/$vi3w4_H!$db%wi3x3Rh!#42$x!t[G2R!t;?!uU%y4_H!$ez%y!sTEz4_H!%<G%z!sTE{3_H!%='${!sSE|3_H!%=f$|!sSE}3_H!%>I$}!sSE~3_H6!sS$~!sSD403_H5pB0140!sSE13_H4!sS$1!sSE23_H3!sS$2!sSE33_H!xe$43!sSC!uP$s!sLHt!sLG!{{-!tm<42G!wr$44!sRE52G!yv$45!sRE62G!s2$46!sR?!|5$474L1!&Vt$47i483F!$mW$48i493F!$Cu$49!sn'1!tB<:3F!$DP$4:!sSE;3F2!x`%;!sSE<3F2!x`%<!sSE=3F2!x`%=!sSE>3F2!vs%>!sSE?3F2!vt%?!sSE@3F1!}j$4@!sSEA3F1!xv%A!sSEB2F!t#%B!sREC2F!s~%C!sRED2F!v%%D!sR?!yJ%E4L14!x-%Ei4F4L13!y>%F!t6EG4L1!vf&G!{0EH4L1!#7_$4H!t&EI4L10!tf%I!sTEJ3L9!u,%J!sSEK3L8!vj%K!sSEL3L8!uY%L!sSEM3L7!uX%M!sSEN3L6!uW%N!sSEO3L5!uW%O!xBEP5HSPL!s5$4!&0u$w!s+$yi4Q2Ho!sm$Q!ww+!#=~:4R2E!sR%R!sRCp!#;EGp!#;>Gp!#;7Gp!#;0Gp!#;%0!u4>!#:z,!sL?1!sLH2!sLH!#:e~!#:e3!t`G!#;,+1!sL6!yq%S3A!#F9$4Si4T3A!&gT$4Ti4U3A!+N<$4Ui4V3A0!s@%Vi4W3A0!s@%Wi4X3A01!s3$Xi4Y3Z!'07$4Yi4Z2C!#:Z$Zi4[3C4!z~%[i4\3C!t5&\!vW%i4]3SST!s3$]!upCi4^3SPB!sS$^!w9~!w94!vq1!tm=_3SSS!tm$_!sSE`3RTC!sS$`!sS?!ws%a4B47p!vX$ai4b4B47z!s4$bi4c4B47S!s4$c!sv$2i4d3AS!#3k$d!yFCi4e3AS!#>c$e!{UR0!wB~!wB&i4f3AS!#;K$f!woe!vm%g3HFK!vP$gi4h3HHI!s3$hi4i3Hfl!s3$ii4j3HKF!s3$ji4k3HIN!tU$ki4l4HOU!zu%l!w#Em5Hstrm!sU$m!ugEn3H!{L&n!sSEo3HH!w]%o!sSEp3HPV!sS$p!sSEq2HW!sR$q!sREr2H!{_%r!sREs3Hsp!sS$s!wpC!sL$!s_$!#7Vy!wy<t2Zs!sR$t!{S~!{S4p!z~H!u`%i4u2MP!s2$u!w;Ev2M!wg%v!tRG!#NW~!#NW\w3Hs!#58$w!sS'!#Ap<x3HS!#Kf$xi4y3HRZ!s3$y!xiEz2H!}4%!#A='!#<3<{2P!#;0${i4|3P!&}$$4|i4}3P!&}g$4}i4~2P2!s2$~i503HpbpB0150i512H!{p$51i522EG!s2$2i534HR!s4&3i544H176!s4$4i554HSPL!s4$5i563HFR!s3$6i573HAF!s3$7i583HDI!s3$8i591Y!s1$9i5:1m!s1$:i5;2m1!s2$;i5<5regs!u{$5<i5=4reg!{h$5=o").
Qed.


End Walk.
End FXG.
