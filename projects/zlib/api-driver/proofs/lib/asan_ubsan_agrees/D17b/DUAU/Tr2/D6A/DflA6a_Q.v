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
Ltac2 kr_t_DflA6a_Q () := KReplay.lz_vm "#%<TC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#qflA6a_A3GCK!zb25Logic3and!z}4!sA%2eq00C8!zu[PropExec4getrK!|QD!}f>1Z!}_/!tp-4True01C9!trZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!tR_8DSLayout6p_strm!t7=div!sC=pow!x6:x00I!tn[4LibA5ExecF7mstepsF!#3mo6Segs6a8s6a_segs!z/fmkst!tpu7s6a_romC!#7ow:set_status!#9B;4bool00!z%_9!{U%Tac6reg_inK!t;<list!}-4!sF31K!t{A2!t{_7BitsLib2BR!#:vxFd!|\=mul!xXy>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#:g>0!w^~_!yf$!t-x<ds_hash!t1%!~2f6BR_out!#;}g;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mappe!#AQh8dsl_SIZE!sth=p!vP$ing_bufC!#G?7notK!#O<B2!vDf5cell!xyi8p!#7C%!u/<3na!#=k>!sE$1!{Zl6ZIface7arr_len!s~xget!#HJjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#GJn<DeflBlkApi6a:zsl_outA!#T,o!#@l+6RZmisc!t&x3CST!t#x<region_facts!#EM;2le!#Rf?1!s`>t!y5h6zp_out!t6<6of_natC!#5q;length!#M<ycs_out_!#DP{<cs_avail!#@'c!vn'5zp_in!t|y8cs!~$t!zp,5dsh_K!t%x9dsh_flush!#a1x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!#4/%s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#Cnd!}3'8z!#Dd%I!#au<0I4!#5A%9micromega:ZM!s1';!#5V$!tP$!#lV=!#X]$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#k972eq!#a'C1!t:A=!t:0!sR6!{z&4f!ze5!tS&or!|yB3!sD@!vpF5!#q<nRtCellsA9rt_c!s0$!#6~jShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#<214rwin!t%n4DS6a@ds6a!#W6/!#VSd4cell!tws<!tw/!#IWyds!t/+!u4r;!u4$!#pq$!#e[|!t-&!#TWkadler!#J\|!t,%!#IYv8apart_ij!#8/5;ZifyClasses;rew_iff_rev!#_o2Peano2lt!siB5mkrelI!#]k?0!#R/24Znat5Nat2Z6inj_lt!#=DH5!xJ_:FillWinMem5!v>$!uh,5Lists7ListDef3nth!#C$<prod!#xV]3D6S@D!#ZO+_free:zr_!#J@%K!tGA!#aVs3arrC!$+O?;bv_unsigne!#?},!vQ16Forall02I!#6=^!#{f$8sidecond!#|\`!st+c_deno!#VO_!#}P+3mkE!#Yu;3app!t5i6NoVa!#hg`!ss,2F!$$Ei3F0'K!xOo5!st_!$2\,4expr0:!stp3!stp2!stp1!wLp1K!$Cc?5Instr;branch_!sX$2!#:Tn!#Fq$Sym6sh0_rd!$3Kd3rdnC!w6i2ed!#t7C1!$GC:?!s<26BvBase=bytes_le_to_Z!#6QB1!#5[e9scs!#5\n=!tj%_of_rev!#Qb73and!u2a!t=,7pins_okI!|Ro!#Qz6!#\i:2!#@,C5Psatz!#Yl7!sO82!tLN!#S8E4!{Ukvv!wyi8vb_go!#:ak8f!sup7rg!su$!#@<e6!#C>$00K!srm1!#GV=9is_nonneg!#Hg59SatDivModCZ_div!sP&!sW'!#s]:>pow_pos!sNC:pow!sJC7div_mo!$=3<6modulo!sF<=mod!t[$bound!sMAneg!sM25!u~$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Iq;:comparison!#LA4!uw,!sL%e!~hK4!~<>3Pol!$MsA3!t6K5!sOK7!sO6!#fp27!#NnH1!#ax75False!#ITg7flat_ok!#Ha<snd!t6f6sok!t5@fst!#>DJ>Riscv!sE+8store_ok!#51h>symex_!s{'I!#U+8e!#TBEe!#UPA7!#V;%!sMB9and_morph!$7Q78!#V}$fl!smB6mkapp2!sLB3in!#XB68ZifyInst7Inj_Z_Z!#W{Dapp!#4q<to_na!#B&i8!#:&%!#:y\!$U<,6acc_in!sqg<rng_acc_litZC>!sw[!#kW4!$]m%Q3FXG4Walk4FRsd!t0~lk3FR!#>x_7!wt%F7accs!}ab!sr'8run_accs!#>we3cfg01!#@\e5aview!$WMj;entry!$iU$!vQg<symexF!#ux%!ude9sym!$kC%!v[g6s!uf$!#D9h!sr&!tfg!u]-!#<bf3run!$S,=N00!#b-@5bv_eq!#8[8eq_ind_r!#>Yfreg!}bc!wS+_reg!#KBjchang!$Mp`!st-sr_pi!$QD`!~Z'sr_i!#Acginv!w?i4s_pc!snf9mem!#XNd!vF+_log!#]<[7CatExec6wbytes!#\&RZ_to_le_!sc&!|w?4BvWf!#<F~k=DI_s!$iq&D!#~5x9AF_!vI&!w9cD!$F]$_!vb1!y$_!#~/$;sub_franges!$LGxGDo!tvfA!tv-_later!s{f@!s{/here!$4%9x!#cPa!t<&cell_write_other!#9>;tra!#5mg6s!$WNc!#7U+:!$qo$_sub!$#>y!$t9$r!$u@zcset!$$Gs!$W#/5rod!$Vzy8!$cZ$_i!x;\!#}T73ZRF!#pQS!#qyp3!z]i=!#V;$read_le!#R^;9mod_small!#O~~k4FRz!#O~~lk3FRf!t/~!t/$z!t/~lk<!#<p$!}H$D".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_Qh1 DflA6a_Qh2.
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
Lemma hc_stA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m ->
  GCK regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2474)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status Y 113) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x248c)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.
  ltac2:(KReplay.run1z (kr_t_DflA6a_Q ()) [] "#7<jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Df2f1f0O<g008JS1E!sY>Q1Df2O8g009eS1F!s>$f3f5O3g00;?S1G!sc,5flush!sI%4O5g00<X!t%-spf8O4g00>0S1Hg00>KS1I!uj%>eS1Jf9g00?lS1KQ!vw$@OS1L!ve/Mg00@mS1NO3S1OO2g00AIS1Pg00BSS1Q!t3$Q!sZ&2Q1;!s]%RO1S1SO2S1TO1S1UO3Q1HQ!tI$Q1Jf9Q!t?$!s^$1!s^$!xI$VO1S1WO1S1XQ!t@%YO2Q1P!t--!s%J1!s%O!ua&ZO1S1[O1S1\O1S1]O1!s$QS1^!s,%_O1S1`!uiA1Q!z`%aO1S1bO1S1c!ui&d!ui$p,1SO1!sj>!{A$e!sZ&f!sZ$g00C0S1gp,1S!vQ-!vt$hO1S1iO1S1jO2S1kO1S1l!t,>!sV$m!t,&n!wL&gg00CMS1op,1pO1!sO$!|g$pO2S1qO1S1r!sz>!w^%!xX$sO1S1tO1S1u!t2&v!t2-DYS1wQ1qg00E6S1xQ1M!vV'!wr&yO2S1zO2S1{Q1_O2S1|O1S1}!w;A!tD$~O1S20!tD%21!tD'!vR%eO2S22O1S23O3!u;<!yy+!t[%24O1S25O1S26O1S27!t&&8!t&'Q1wQ22Q!t~$29!t~%2:O1S2;O3O2!s$,!t@,:!t@-sO1S2<!s{&=!s{&!wI&O1S2>!~w$ESS2?Q!#5&$2?Q1B!s%$Hg00EmS2@g00G;S2Ap,3RNGg00HVS2Bp,2fxf=!t;$<!uU-!|+/!|\52!s/-aO1S2C!tW%D!{p+2E!s,%F!|242G!u?&Hf:g00I]S2IO5Q!tY'1!tY42!tA-2!tP7!s%%b!t+%JO1S2KO1!s$;S2L!tN&Mf0Q2IO5S2NO4!yK$!#7yJQ1Df;f0g00K7S2Of9!#4u,!s%%ZO1S2PO1S2QO1S2R!tH%SO2O<!t8$!#8LB0O8S2T!sQ$!#8M%0f<!{A&!#8K90O5S2U!{c01!yZ-VO1!un&VO2Q2>O3S2W!sT<3!sT+XO2!y37!s+-!xR7Y!sd&ZO3S2[!t53OO2Q1UO3S2\Q16Q1!|H$]Q1Ig00LXS2^g00M8S2_!w&$NES2`Q2]Q2XQ!s/&Vg00NeS2aQ2]O1O3O3S2bO2g00OES2cO3S2d!t@,3f1O2S2eQ1Jf?f1O2O3!#=k$i201rpB1120!};/O2O2i211MpB0121O2i221R!s3$2O2!sa%f0!t-,;!uH,!u`0<Q!#:\$`!s>5!#81=<Q!#7s$l!s>5nO2Q!#6^3<Q!#68$!#5P2<Q21O2Q!#4v0<Q28O2Q!#3}4!s_-=!u,:=!u,@=!u,:=!u,:=!u,:=!u,7=!u,7!sE,>Q2=!{;&Q!#5Y6Q2@Q!#5O&!#3o'AQ2Hf>!~`$Q!~`X?f0Q2Of=Q!~6,!}i3@!uS%!}M%!|}%!{t%2\!{-$!zc'!zZ%C!zZ/!zU9!zP'!zK=?!x+:@!x+@@!x+:@!x+:@!x+:@!x+7@!x+9!s]-A!tk@A!tk:A!tk:A!tk:A!tk7A!tk5!sC,B!yoWEQ2HfB!yo^C!yo%A!yo>D!yoPG!yogC!wj@D!wj:D!wj:D!wj:D!wj7D!wj7!s[-E!tK:E!tK:E!tK:E!tK7E!tK3!sA,F!y5WIQ2HfF!y5^G!y5%E!y5>H!y5PK!y5gG!wJ:H!wJ:H!wJ:H!wJ7H!wJ5!sY-I!t1:I!t1:I!t17I!t11!s?,J!xSWMQ2HfJ!xS^K!xS%I!xS>L!xSPO!xSgK!w0:L!w0:L!w07L!w03!sW-M!so:M!so7M!so/!s=,N!wwWQQ2HfN!ww^O!ww%M!ww>P!wwPS!wwgO!vn:P!vn7P!vn1!sU-Q!sU7Q!sU,!s;,R!wCWUQ2HfR!wC^S!wC%Q!wC>T!wCPW!wCgS!vT7T!vT7U!vT,fQ!uqQTfSfR!ui$g00OeS2fQ2A!#SD0!#SM1!#^[9!#Wf$g!#O02h!#OC2O1S2i!t/:!#Ov$hO1S2j!s\5k!te<!sT7lg00Pl!ut>O6S2m!vB1g00RDS2ng00RaS2o!sW$!#]=%7O1S2pO2S2qfTfSO;!vQ%TFS2r!w6NUfTg00U^S2sfSO1g00W>S2t!s2&X\S2u!s2&Z:S2vfSO1O?!|[%g00[XS2wg00\6S2xfSO1Q2x!ts&!}X+!sG$]VS2y!sG%y!sG-IQ2wQ2o!s?%!uU'!#;['!}#LZQ2HfW!}#^X!}#%V!}#>Y!}#P\!}#Uf0Q!{S%2iQ2kQ2lQ!x}3Q2qfVfU!xY$Q!xTPXfWQ2sfVO1Q2t!s,%u!s,%vfV!x@,!wT$x!s?%!x66Q2y!sB%!x17V!x18!twSYfXQ2sfW!tw%!s,$u!s,%vfW!tw4W!tw>W!tw;W!tw5!z$M^Q2Hf[!z$^\!z$%Z!z$>]!z$P`!z$Y!w[O[fZQ2sfY!w[%!s,$u!s,%vfY!w[4Z!w[>Z!w[;Z!w[5g00_9!{vD\f[f5!#8~&`DS2z!sY/f\!sR'f[O8!sK%aUS2{Q2A!sB%f[!x3$g00beS2|f[O1!s5%dBS2}!sM'p!sM,eQS2~!tY+f\!uX$g00f^S30!sz%g00ghS3!us&30f\g00i6S32p!#m}$2qO3!#tb$jIS3!#<#$A!sw&0O1g00jbS34Q1@O1S35O3O1S36Q!sP'f^f1O1Q!s?%!#a1&31x!xl$!#^G/!}8&!v21]!v2+\!v2$Q!v,%!s=$f\!{:%2|f\!v$$Q!u{%]!sV&!sC%!uv-]!u[+!sf$Q!ul-]Q!ug3Q!u;/_!u;4!u65!}OMcQ2Hf`!}O^a!}O%_!}O>b!}OPe!}OY!wr1_!wr+^!wr/`!wr$_!wr+_!wr/`!sV$_!wr5`!wa+`!wr3`!wrAb!wrG!tl+a!tl$`!tl+`!tl/a!tl$`!tl5a!t[+a!tl3a!tlAc!tlD!y^MgQ2Hfd!y^^e!y^%c!y^>f!y^Pi!y^Y!wP$c!wP$b!wP+c!wP/d!wP$c!wP5d!w?+d!wP3d!wPAf!wPE!tW%d!tW/e!tW$d!tW5e!tF+e!tW3e!tWAg!tWB!y#MkQ2Hfh!y#^i!y#%g!y#>j!y#Pm!y#Y|ff!w;/h!w;$g!w;5h!w&+h!w;3h!w;Aj!w;C!tK+i!tK$h!tK5i!t:+i!tK3i!tKAk!tK@!x^MoQ2Hfl!x^^m!x^%k!x^>n!x^Pq!x^Y!w/$k!w/$j!w/5l!vv+l!w/3l!w/An!w/A!t62m!s}+m!t63m!t6Ao!t6>!x=MsQ2Hfp!x=^q!x=%o!x=>r!x=Pu!x=Y!vr-o!va+p!vr3p!vrAr!vr?!sh%q!sy3q!syAs!sy<!wkMwQ2Hft!wk^u!wk%s!wk>v!wkPy!wkX30fs!v]3t!v]Av!v]=!sf%u!sfAw!sf:!wCM{Q2Hfx!wC^y!wC%w!wC>z!wCP}!wC[w!vJAz!vJ:fN!#RnPzfyQ2sfxO1Q2t!s,%u!s,%vfx!#Rn%g00kDS37Q2Afzg00lMS38!tj&!$3X%g00m[S39g00n:S3:!s8$nYS3;Q2wQ2sfyO1O2g0101S3<!s:/O7!y3$!t''11IS3=!t''MQ39!s%$:O1O1S3>Q!sw&t!sc%Q!sr&t!sr92US3?!sr-!se+u!se1u!se-g013aS3@!sj$!$<y'!v\&1SQ2v!sS$6!sQ%52S3A!sQ$!sH$!sD'4!sD%6AS3B!sA23!sA%7dS3!zWO{fz!sh'<g019@S3D!sL$!vg&!uz&!uB&!sQ'5!y~/!|ULp+01AQ2Hf}!|X^~!|X%|!|X=p+01!$0TOp+01C!|^Y!y%$|Q!zu3!yr'!y-'sf{!y-/!s5&!ym/}Q!z\0!zO-|!zO1|!s`6!zJ:!s`0u!s`0!zE$}!zE9|!zE&Q!z@%}!y}+|!z@&Q3B!s<2!#7o$!x5Q}!sc'<Q!z1-|!z1%!s,$!u%$!sL'!z11!ut+~!vV<}!vV1}!vV3~!vV<!s`0u!s`0!vV$~!vV9}!vV1~!v@+}!vV-!s<1!vVT!{B$f~!sf'!vY0}!vY%!s,$!u+$!sL'5!}bZEQ2Hp+01!$4G]!|i%0Q2O!~[&!}k?D!}kSG!}k]!t]%!yR:!#3H$!yU/!s8+!yX-!v9%!y[:!t-$!y^0!s8+!ya-!si%!yd7!sT'!yg,!sR$!yT'!sE'!ym&!sB8!ysXC!ta%!sl,!yy/!s:&!v-&!s0$!uM'!sX-5!}^6!t%$!vJ?B!vJ4B!vJ6C!vJ<B!vJ4C!v-/B!vJ1!sB4!vJX!vO%!sl-!vJ3B!vJ+B!vJ+B!vJ+B!vJ/!}OPI!}O&F!}OaG!}O+E!}OAH!}OSK!}OaE!y@?D!y@4D!y@6F!y@<E!y@4F!x|/E!y@1!sB4!y@XG!wt&!sl+!y@3E!y@+E!y@+E!y@+E!y@0!u]/G!u]<F!u]4G!uA/F!u]1!sB4!u]X!zS$G!sl-!u]3F!u]+F!u]+F!u]+F!u],!{uPM!{u&J!{uaK!{u+I!{uAL!{uSO!{uY!xS'I!xS<H!xS4J!x7/I!xS1!sB4!xSXK!w1&!sl+!xS3I!xS+I!xS+I!xS+I!xS-!u//K!tk/J!u/1!sB4!u/XL!sq$!sl-!u/3J!u/+J!u/+J!u/+J!u/'!zZPQ!zZ&N!zZaO!zZ+M!zZAP!zZSS!zZY!w}'M!wa/L!w}1N!sB/M!w}[O!v]&!sl+!w}3M!w}+M!w}+M!w}+M!w}+!tf+O!tf/N!tf[P!sq$!sl-!tf3N!tf+N!tf+N!tf+N!tf%!ycPU!yc&R!ycaS!yc+Q!ycAT!ycSW!ycY!w\$Q!w\/P!w\[S!v>&!sl$Q!w\6Q!w\+Q!w\+Q!w\+Q!w\&!tHVT!tM$!sn&R!tH6R!tH+R!tH+R!tH+RO1O5!x|PY!x|&V!x|aW!x|+U!x|AX!x|S[!x|Y!u6RV!u1&!vd$T!w>6U!w>+U!w>+U!w>+UO1O5g01:Y!tEC!$pH'ra!tR0,2HH!vS%1Hg01<;S3Ep,1K!sK$O2S3FQ3E!s3$Q!$z4+]O1S3GO2S3HO2O2S3I!sg%Q3Eg01<WS3Jp,1SO2S3KQ3EQ!$}73!$Hm-!s+%~O1S3L!$G<33MO2S3NQ3HO2S3OO2S3P!t{+=5S3QQ3J!#]X'O2!t<%!#]i+2nQ1M!$9d,2S3RO2Q!u-'S!u-+!sm$=!sm3!#Sh&!s[0T!s[1?!s[3?!tJ1y!tJ-U!sm-V!sm1!#iN%O2S3W!sp'!#ib,2S3X!sa+Y!sa0!${`'2S3Z!sa&!%$?/2Q2RO1S3[O1S3\O2S3]!vo&^O2S3_!st/g01=QS3`!yR$!uL/!s8'Q1gg01>]S3ag01?=S3bQ2wg01?]S3cQ2v!ue'!t^$dO1S3eg01A>S3f!sD/S3gO2S3hO2S3i!uP+j!tW/BaS3k!tW-Q!tW$!s8'!#Mn$g01ClS3l!t%1mO2S3nO2S3o!t%+!{4$!vg$rO2S3sO2S3tO2S3uO2S3vO2S3w!#6;%IQ3w!#4|O^!#4|%[!#4|`\!#4|'Z!#4|@]!#4|R!$D3X!v#%1HQ3PQ3v!v0Pb!v0&_!v0a`!v0+^!v0Aa!v0Sd!v0Y!v#$1HQ3SQ3u!v0Pf!v0&c!v0ad!v0+b!v0Ae!v0Sh!v0Y!v#$1HQ3TQ3t!v0Pj!v0&g!v0ah!v0+f!v0Ai!v0Sl!v0Y!v#$1HQ3VQ3s!v0Pn!v0&k!v0al!v0+j!v0Am!v0R20!v0Y!v#$1HQ3YQ3r!v0O22!v0&o!v0`20!v0+n!v0@21!v0S4!v0Y!v#$1HQ3_Q3q!v0P6!v0%23!v0a4!v0'22!v0A5!v0S8!v0Y!v#$1HQ3jQ3p!v0P:!v0&7!v0a8!v0+6!v0A9!v0S<!v0YjQ3pg01EKp!#ISc!#DX%D!#CV%Dp,1KO2O2g01Ff!t,j!sO'O2S3xQ3E!s6'Q1L!%FB$3yO2S3z!tD$HE!tD^A!tD'g01IbQ!%Mj%!uJ%S3{!u[$!s9$Q!%G0/~O1S3|O1S3}O2S3~O2S40!t\$K<!t\b3Q!vs+g01LY!uSdg01N<S41Q3{!uN&42Q1HQ41p,1Sg01OTS43O2S4!{R$41!#Lb+3RO2S45!s='!#L2-S46!s='!#Kl&3UO2S47!s='!#K9/48!s=&!#Jm&g01P^S49O2S4:!sV$!#J5'3hO2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4A!#H-$42Q4A!~@PC!~@&@!~@aA!~@+?!~@AB!~@SE!~@X!v#%1HQ44Q4@!v0PG!v0&D!v0aE!v0+C!v0AF!v0SI!v0Y!v#$1HQ45Q4?!v0PK!v0&H!v0aI!v0+G!v0AJ!v0SM!v0Y!v#$1HQ46Q4>!v0PO!v0&L!v0aM!v0+K!v0AN!v0SQ!v0Y!v#$1HQ47Q4=!v0PS!v0&P!v0aQ!v0+O!v0AR!v0SU!v0Y!v#$1HQ48Q4<!v0PW!v0&T!v0aU!v0+S!v0AV!v0SY!v0Y!v#$1HQ4:Q4;!v0P[!v0&X!v0aY!v0+W!v0AZ!v0S]!v0Y!v#$1Ng01QlS4Bp-0p-0Q2wQ2ag01RHS4CO1g01S4S4DQ!s3'TS4EQ2wf1O2S4Fg01T2S4GQ2w!sE$TPS4Hg01U4S4I!s;'U_S4Jg01V>S4KQ4Kg01V^S4Lg01W>S4MQ!sQ&Q4JQ!sG$Q!sB%bS4N!sB:XFS4O!sB7f3O6S4Pg01XjS4Q!se:YNS4R!#ac$Z9S4S!s1&\S4TQ2wQ13O2S4Ug01[?S4VQ2wQ3MO2S4WO3S4Xg01[bS4YQ!sA%1_O2S4ZO4g01\IS4[O7O7Q!u19Q!u+:4O6S4\Q!u#9Q!tz$Q4XQ4Yg01\iS4]!s7$!tM%!th$^Q10Q3|O1O3S4_O4Q4[O7S4`!tZ$34Q4KO1Q4`O8g01]L!t4,LO2S4ag01]nf0f2g01^`S4bQ2^g01_:S4cO2S4!z1$!s9%Zf0f2O2Q4cO3dg01`F!v=$Jf1O3O4S4ei244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zX$7i284__p!s4%8i294__p!zt%9!z_+g01`eS4fQ1Hf1!#h]$f0!wh&g!wU$O2Q1Hf2Q3EQ4gQ!#IO$h!s=$!sT%1!sT&i!sB$!|G-7!s+$8!s+$9f0!sU$!%pG~11!se4R!#oT,4!%7}3!s$SS4kp,1SO2Q3Kp,1SfGO4i2:7__arith!wJ$:i2;;liafast_de!wn%;Q3EQ3N!v?$Q1NQ!#3#0!~m$Q!~u&Q4FQ!~a&Q4H!{$9!~C8!|3<P!{pBS!s+$U!{h&3\O2S4lO3S4mQ4YQ4Z!{f&!}=>!|zC!so%!|W,n!|W1nO8Q4aQ4e!{L%!{@%!{7%!{/%!{#%!zw2Q!zr4!u0$o!zr4o!w=$!zo1\O2!zlF4k!#r],Q3Z!s4+f4O!tu%:!xM-]!xM9!xP4g01a?S4p!u:$EQ2wf2O2S4qf!s@$]S4r!vg$O4S4s!xyr\!xyIg01b;S4t!s4$!#7k$!%|p%2S4u!y?&2pO2S4vO3O3S4w!yAK!#7X85O6S4x!tkBw!y\2y!y\1y!y\Ci2<4__x!#5W$<!yj9!ym+!yB'0Q2nf1!uc$O2S4z!yt-3!y9$z!yt52nf2!sX&!y{9<!z%8!#zC+Q3W!%6M+!s>+f9O5!z34X!t0%+02Y!%q~Cp+02!%3:$g01b^S4{p+02]O!%61$1d<S4|Q2A!s;$p,1SQ43!#B|$!s=,!#XV/!sB4=!sB>!#X`,!sB4!#Xe,!sB3!#|Y'49!sB%!wk%3E!#Xk+!#At$}!wE&2!s5%~Q3iO2S50Q3QQ3J!|q$51g01ePS52!t,&bf4f3O4!wf%S5!#C{+000i2=4len'!wk$=i2>2P!s2%>!vL%fcS54!tu,!&,O&DO2S55!s6$!w:$O2S56!u0$g01h:S57!w:,!uB-k!uB/58!y$$~Q3oO2S59Q!th1!t`%!tZ/i]S5:!wf53Q1HQ!s?+!$ka0!s?-!#\S-3!vM%Q3nO2S5;!sK&^!#~V-n!#GC&!#G;0!s$/!#J0Oc!#J0%`!#J0`a!#J0'_!#J0@b!#J0R!%8XX!|k%!%8$%!{7+`!|f9`!|f>`!|f>`!|f>`!|f>`!|f;4}Q50Q51Q!|2+e!|21<!zH>Q!{w+`Q55Q!{^&Q!{Y%`!{Y/58Q59Q!ssB:!v853!s?0!{89`!{83!{,+a!{,S!vQ/a!x$9a!x$>a!x$>a!x$>a!x$>a!x$Mf!x$1=!x$Ha!x$5a!x$6=!x$Ea!x$;a!x$;a!x$<b!x$P!#4,Og!#4,%d!#4,`e!#4,'c!#4,@f!#4,R!%?#X!yG+c!zv9d!zv>d!zv>d!zv>d!zv>d!zvMi!zv1>!zvHd!zv5d!zv6>!zvEd!zv;d!zv;d!zv<e!zvQ!vO/e!wg>e!wg>e!wg>e!wg>e!wgMj!wg1?!wgHe!wg5e!wg6?!wgEe!wg;e!wg;e!wg<f!wgN!#3]Ok!#3]%h!#3]`i!#3]'g!#3]@j!#3]Rm!#3]`g!z]>h!z]>h!z]>h!z]>h!z]Mm!z]1@!z]Hh!z]5h!z]6@!z]Eh!z];h!z];h!z]<i!z]O!vM/i!wI>i!wI>i!wI>i!wIMn!wI1A!wIHi!wI5i!wI6A!wIEi!wI;i!wI;i!wI<j!wIL!~~Po!~~&l!~~am!~~+k!~~An!~~R31!~~ak!z?>l!z?>l!z?>l!z?L31!z?1B!z?Hl!z?5l!z?6B!z?El!z?;l!z?;l!z?<m!z?M!vK/m!w'>m!w'>m!w'M2!w'1C!w'Hm!w'5m!w'6C!w'Em!w';m!w';m!w'<n!w'J!~BO33!~B%30!~B`31!~B+o!~B@32!~BS5!~Bao!yy=30!yy=30!yyM5!yy1D!yyG30!yy430!yy6D!yyD30!yy:!uU2!s?1!yy931!yyK!vI/1!ve>1!veM6!ve1E!veH1!ve51!ve6E!veE1!ve;1!ve;1!ve<2!veH!}^P7!}^&4!}^a5!}^'33!}^A6!}^S9!}^`33!y[>4!y[M9!y[1F!y[H4!y[54!y[6F!y[E4!y[;4!y[;4!y[<5!y[I!vG/5!vGM:!vG1G!vGH5!vG55!vG6G!vGE5!vG;5!vG;5!vG<6!vGF!|zP;!|z&8!|za9!|z+7!|zA:!|zS=!|za7!y=M=!y=1H!y=H8!y=58!y=6H!y=E8!y=;8!y=;8!y=<9!y=Fg01k8!sS$!xM++038p+02IO5g01lYS5I!#3r&!$z4-9!#{Z$9!s%4>O1S5JO1S5KO1S5LO1S5MO1S5NO1S5O!u>+!t,$ma!x~$!tK/9p+02JO5Q!tF+:Q1kQ5Og01o>!sH$!sc%20_p+03;!sc/:p+02K!sc/;Q22Q5Kg022;!sH$!sc&3[!sG&<!y3+!{@&!%'[&3;O1p+01cO7!su,<!$xy512Q26O1O1S5PO1S5QO2!t}$24j!sp,!tE&6IS5Rp!$X9\HQ3:!%[t'1NQ4Bg027gS5Sg028RS5T!sG-!$xP$3J!%\U&O2S5Ug028jS5Vg029OS5W!z_$TQ3aQ3Qg029nS5X!sj$JQ4bQ2wQ3JO2S5Y!tD,!%]J%!sD%!t%-ZO<!$5O4!$/^$!$/Y+!$+|?V!t>,[g02:PS5\!$=[&!t6,]!$,D%!$,0:Q5Uf0!$&s$O4i2?7!$7`%!s9$?!vT%Q5S!ul$!%_^&9Q5OO1S5^!${|%!&tO&L!&yt$5_O2S5`Q5VQ!vP1Q5X!v745ZQ5^Q5_!v@&!sb%a!v;c5]Q!v'+!sy%b!u~D`!u~,!us%O@g02;7S5cg02<DS5dg02<`S5e!#4Y$O2S5fQ3:g02=@p,1K!z]%!zB%!zb-O6S5gg02>YS5h!#5<%3JQ3JO4S5iO4S5jQ5dQ5f!v;+5gQ!s?%kO2Q!{ie5L!x61:Q5L!{U+3yO2S5l!wt:!{A$5YQ5LQ3y!{J'!sX$m!wjd[!wj,!sy%n!wjDl!wj3!uO05LQ!zR'3y!xf&o!uO9!uF%5m!z;&!z0fnQ5\Q!y}Fo!u93S5pO@Q5cQ!xu+5L!xp,q!xpiM!xp4M!#5G-24O1S5rO2S5s!xxCMQ5r!}d'!sX$t!xxo!sy%u!veDs!xxAM!xx+5r!xx&v!xx:!uF$5t!xxmu!xxJv!xx5w!xx3M!xx,x!xxf!#3f&L!#8#7!~t'!%pw'!}L$y!#7oL!|c&!#7dh!~mFy!xs4!|Z+kQ!|Ih!v8'M!vO9M!vO1!z{%z!vOM!z:&!vOj!|DEz!vO5w!vO,!yxf5L!vJ3!s8$!#7;+!v@${!#7;B!v6kn!v6J{!v6=q!v6$p+03A!#OKS!s'$Cp+03B!#OF%!&^_C!s],!&^eTp+03E!sg$!%Hl$3CO!%Hl%!s0%u!s0+v!s0&!&XI0!sE+!&XL8!sE+!&XO5!sB+!&d3[p+03J!#Sb%G!#Sb`H!#Sb'F!#Sb@I!#SbRL!#SbW!xdIF!x,$!xdY!vT'!xd$!%g/'3!%g/'3!%g/'3F!xd7F!xdAF!xd>FO!&dfe!wS$!u?$!u:&G!u:+G!u:+G!u:+G!u:7G!u:AG!u:>GO!&e%\p+03N!zv&K!zvaL!zv+J!zvAM!zvSP!zvY!x0RK!u1&!x0$!%hx'3!%hx'3!%hx'3I!x0'!%tF&3K!#Zl+1!&1_9!t,$O!%tP,!s8,!%~y03K!&#d=!si1t!si>!%u~;!si1u!si3@!si+!#X|:J!%mr23!%kM-3!%ki0!sB5!xl$!%ZjQ3L!ta%!sl,!%Zj13!%ki'3!%ki'3!%ki'3JO!&2F5!}6/K!}6AK!}6>K!}6bR!}6&O!}6aP!}6+N!}6AQ!}6ST!}6U!sR%f!%}P+3M!|0IL!|04L!{E6N!|0?M!|04M!si9!|0=M!|04M!|06N!|0<M!|04!%oX-!sE$!|0-!sB4!|0X!xi'!sl+!|03!%ot'3!%ot'3!%ot'3MO!&;P:!t'$!w7?N!w74N!w76O!w7?N!w74N!w76O!w7<N!w74!%r%-!sE$!w7-!sB4!w7XP!ta%!sl,!w73!%rE'3!%rE'3!%rE'3NO!&5#3!#4?-O!#4?@O!#4?=O!#4?aV!#4?%S!#4?`T!#4?'R!#4?@U!#4?RX!#4?fQ!{9?P!{94P!{96R!{9?Q!{94Q!{96R!{9<Q!{94R!zu/Q!{91!sB4!{9XS!wt&!sl+!{93!%uz'3!%uz'3!%uz'3QO!&=:;3S!vJ?R!vJ4R!vJ6S!vJ<R!vJ4S!v-/R!vJ1!sB4!vJXT!ta%!sl,!vJ3!%w|'3!%w|'3!%w|'!sX$5!~[;S!~[AS!~[>S!~[bZ!~[&W!~[aX!~[+V!~[AY!~[S\!~[gU!zL?T!zL4T!zL6V!zL<U!zL4V!z0/U!zL1!sB4!zLXW!w1&!sl+!zL3!%{2'3!%{2'3!%{2'!sX$!&>F73W!u]<V!u]4W!uA/V!u]1!sB4!u]XX!ta%!sl,!u]3V!u]+V!u]+V!u]+VO!&8q/!}%/W!}%AW!}%>W!}%b!%u7%3!%u7`3!%u7'3!%u7@3!%u7R3`!}%_!y_'Y!y_<X!y_4Z!yC/Y!y_1!sB4!y_X[!vF&!sl+!y_3Y!y_+Y!y_+Y!y_+YO!&?R73[!tk/Z!u/1!sB4!u/X\!sq$!sl-!u/3Z!u/+Z!u/+Z!u/+ZO!&:S,!{f/[!{fA[!{f>[!{fb!%zm%3!%zm`3!%zm'3!%zm@3!%zmR3d!{f_!y1']!xm/\!y11^!sB/]!y1[_!ur&!sl+!y13]!y1+]!y1+]!y1+]O!&@^23_!tf/^!tf[`!sq$!sl-!tf3^!tf+^!tf+^!tf+^O!&<$'!zo/_!zoA_!zo>_!zob!&#T%3!&#T`3!&#T'3!&#T@3!&#TR3h!zo_!xh$a!xh/`!xh[c!uS&!sl$a!xh6a!xh+a!xh+a!xh+aO!&AjZ3d!wf&!sn$b!tH6b!tH+b!tH+b!tH+bO1O5!z03c!z0Ac!z0>c!z0b!&'T%3!&'T`3!&'T'3!&'T@3!&'TR3l!z0_!u<Rfp+03e!wp&d!xJ6e!xJ+e!xJ+e!xJ+e!xJ1!#b\-f!#Ip$R!xK/!#Um-!sF%!xr8!#J_-!sM&y!sM2g02?9S5|Q!&;X$!sO&1Q3m!so/1gQ3aQ3!$9c$c!sO/O2O1S5}Q!&=B$!s<'S5~O2!$IG$1!%z&&!s9%EQ3eQ5}!wJ/!{93g!{9Ag!{9>g!{9b!&0]%3!&0]`3!&0]'3!&0]@3!&0]R40!{9^!yq5h!yqBi!yqIi!yq9Q!yl/i!ylKi!yl+60!yl,!s<$S61!yl4!s9%!yl$60!yl9!uH/j!uHIj!uHFj!uHKj!uH,2!uH,!s<$S63!uH53!uH,!|4>k!|4Ak!|4>k!|4a4!&6a%3!&6a`4!&6a'3!&6a@41!|4S4!|4k!yJ$l!yJIm!yJFm!yJKm!yJ,4!yJ,!s<$S65!yJ55!yJ,4!{j>!tw$n!twFn!twKn!tw,6!tw,!s<$S67!tw57!tw,6!{A;o!{AAo!{A>o!{Ab!&;r%4!&;r`4!&;r'4!&;r@4!&;rR48!{Aku!}9$!xyE41!xyJ!sO%!xy%8!xy+!s<%S69!xy59!xy,8!xy2!tN/2!tNK2!tN,:!tN,!s<$S6;!tN5;!tN,:!zG843!zG@!sE%!zG9!sB%!zG^!&@1%4!&@1`4!&@1'4!&@1@4!&@1R4<!zGa!xP/4!xPK5!xP,<!xP,!s<$S6=!xP5=!xP,<!xP3!t/86!t/,>!t/,!$dL$6?!t/5?!t/,>!yW77!yWA7!yW>7!yWb>!yW&;!yWa<!yW+:!yWA=!yWS@!#4xc!x188!x1'!x-,!s9&!x'2!sE+9!sE'!x7$!sx5!sF&!s&$2!sf6:!sfB:!sf,!y63;!y6A;!y6>;!y6bB!y6&?!y6a@!y6+>!y6AA!y6SD!#Tl^!wh1<!whB=!wh=>!whA>!wh>>!wh5!x#$!+b?:!vm$O5!u#$Q1H!$ql'4AQ1gQ1TQ1L!&k^$6@O2S6AQ5OQ1|!#V5$!sR71;O1S6BO2S6C!sR$q!sR>!$rf$!+h4$6DO1S6EO2S6F!s_$gQ1w!$v<,2JO1O2S6G!+k6$6H!&/I$6I!t-AiO1S6JO1S6KO2S6LQ5OQ6G!tbC1t!tb%MO1S6NO2S6OQ5OQ22!s_:5QO2S6P!sJ$:!t'D!+;c$4O1S6QO1S6!+gn$6SO1S6TO2S6U!uw/!$v9,eO2S6V!uw&W!uw&X!t>:3\O2S6Y!ug$V!tbG[!tU%ZO1S6[O1S6!sg$]Q5O!&S:'!uPH!+|W$!s$%S6^O2S6_!uG-k!u6&`!u6&a!$yq,!sy2!y&%bO1S6cO2S6d!sm$!v,&!$<S0!s$'!to0BQ!zo:BQ!z\:BQ!z<%!ym4BQ!yR:BQ!y2:BQ!y#:BQ!xO%!x$4BQ!wu:BQ!wM?BQ!v~%!vh1BQ!vME!#7bOH!#7b%E!#7b`F!#7b'D!#7b@G!#7bRJ!$R<W!vO+D!yC;E!yC;E!yC;E!yC;E!yC;E!yC;E!yC;E!yC;E!yC@E!yC8E!yCG!sm/F!v2;F!v2;F!v2;F!v2;F!v2;F!v2;F!v2;F!v2@F!v28F!v2D!|MPL!|M&I!|MaJ!|M+H!|MAK!|MSN!|MaH!y$;I!y$;I!y$;I!y$;I!y$;I!y$;I!y$;I!y$@I!y$8I!y$E!sk/J!uo;J!uo;J!uo;J!uo;J!uo;J!uo;J!uo@J!uo8J!uoB!{oPP!{o&M!{oaN!{o+L!{oAO!{oSR!{oaL!xe;M!xe;M!xe;M!xe;M!xe;M!xe;M!xe@M!xe8M!xeC!si/N!uT;N!uT;N!uT;N!uT;N!uT;N!uT@N!uT8N!uT@!{9PT!{9&Q!{9aR!{9+P!{9AS!{9SV!{9aP!xJ;Q!xJ;Q!xJ;Q!xJ;Q!xJ;Q!xJ@Q!xJ8Q!xJA!sg/R!u9;R!u9;R!u9;R!u9;R!u9@R!u98R!u9>!z[PX!z[&U!z[aV!z[+T!z[AW!z[SZ!z[aT!x/;U!x/;U!x/;U!x/;U!x/@U!x/8U!x/?!se/V!tv;V!tv;V!tv;V!tv@V!tv8V!tv<!y}P\!y}&Y!y}aZ!y}+X!y}A[!y}S^!y}aX!wl;Y!wl;Y!wl;Y!wl@Y!wl8Y!wl=!sc/Z!t[;Z!t[;Z!t[@Z!t[8Z!t[:!yGP`!yG&]!yGa^!yG+\!yGA_!yGSb!yGa\!wQ;]!wQ;]!wQ@]!wQ8]!wQ;!sa/^!t@;^!t@@^!t@8^!t@8!xiPd!xi&a!xiab!xi+`!xiAc!xiSf!xia`!w6;a!w6@a!w68a!w69!s_/b!s}@b!s}8b!s}6!x3Ph!x3&e!x3af!x3+d!x3Ag!x3Sj!x3ad!vs@e!vs8e!vs7!s]/f!s]8f!s]4!wPPl!wP&i!wPaj!wP+h!wPAk!wPSn!wPah!vS8i!vS4!vi%!ty&!uH$!v<$!t|%!s^+kQ1gQ5!,`C1\!#no+eO2S6f!%gt$@MS6gQ1<!u>&mQ2X!t}$5!sx>6!#pV%hO2S6i!u-$!si01f!siD!#s'+PO1S6!&vn'S6kO2S6l!s{6KQ15Q5_!,YW$6m!t1D3!tt&nO2S6o!sw;1LQ2CO!,[;%6p!u/M!#u/$q!u/,rO2S6s!t66d!voES!si%tO2S6u!si6n!tfJ!,4u+S6vO2S6w!ss6Y!ssD5P!si%xO2S6y!si6v!t^G!'lu&S6zO2S6{!sn521!v9EM!si%|O2S6}!si68!wyKW!v9,~O2S70!y%?g!y%'7!tqFJ!s|$72O2S73!s|>6R!s|+!$D<$5!sy82KO1S75O2S76!st?q!st+7!st%!#3p&!s$1!#6gN51!#6g%n!#6g`o!#6g'm!#6g?50!#6gQ53!#6g`mQ6f!vr3o!#5J8nQ!#52350!#528nQ!#4`350Q!#4R7nQ!#4:350Q!#4#7nQ!#3U350!#3U8nQ!#3=350!#3=8nQ!~s450!~s9nQ!~[450!~[9nQ!~>450!~>9nQ!}~450!}~9nQ!}\450Q!}I8nQ!}1450Q!|v5nQ!|c450Q!|PB!t7/o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,9o!y,61!y,6o!y,61!y,@!#6UO5!#6U$52!#6U_53!#6U&51!#6U@4!#6UR7!#6U_51!{{63!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{852!{{64!{{552!{{64!{{A!t5/3!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX93!xX65!xX63!xX65!xX>!#5SO9!#5S%6!#5S`7!#5S'5!#5S@8!#5SR;!#5S`5!{N67!{N96!{N68!{N96!{N68!{N96!{N68!{N96!{N68!{N96!{N68!{N96!{N68!{N96!{N68!{N96!{N68!{N96!{N68!{N66!{N68!{N?!t3/7!x'69!x'97!x'69!x'97!x'69!x'97!x'69!x'97!x'69!x'97!x'69!x'97!x'69!x'97!x'69!x'97!x'69!x'67!x'69!x'<!#4QO=!#4Q%:!#4Q`;!#4Q'9!#4Q@<!#4QR?!#4Q`9!zy6;!zy9:!zy6<!zy9:!zy6<!zy9:!zy6<!zy9:!zy6<!zy9:!zy6<!zy9:!zy6<!zy9:!zy6<!zy9:!zy6<!zy6:!zy6<!zy=!t1/;!wV6=!wV9;!wV6=!wV9;!wV6=!wV9;!wV6=!wV9;!wV6=!wV9;!wV6=!wV9;!wV6=!wV9;!wV6=!wV6;!wV6=!wV:!#3OOA!#3O%>!#3O`?!#3O'=!#3O@!,2AR5C!#3O`=!zL6?!zL9>!zL6@!zL9>!zL6@!zL9>!zL6@!zL9>!zL6@!zL9>!zL6@!zL9>!zL6@!zL9>!zL6@!zL6>!zL6@!zL;!t//?!w%6A!w%9?!w%6A!w%9?!w%6A!w%9?!w%6A!w%9?!w%6A!w%9?!w%6A!w%9?!w%6A!w%6?!w%6A!w%8!~MP!,2{%5!,2{`5!,2{'5!,2{@5!,2{R5G!~MaA!yw6C!yw9B!yw6D!yw9B!yw6D!yw9B!yw6D!yw9B!yw6D!yw9B!yw6D!yw9B!yw6D!yw6B!yw6D!yw9!t,/C!vT6E!vT9C!vT6E!vT9C!vT6E!vT9C!vT6E!vT9C!vT6E!vT9C!vT6E!vT6C!vT6E!vT6!}KP!,2w%5!,2w`5!,2w'5!,2w@5!,2wR5K!}KaE!yJ6G!yJ9F!yJ6H!yJ9F!yJ6H!yJ9F!yJ6H!yJ9F!yJ6H!yJ9F!yJ6H!yJ6F!yJ6H!yJ7!t'/G!v#6I!v#9G!v#6I!v#9G!v#6I!v#9G!v#6I!v#9G!v#6I!v#6G!v#6I!v#4!|IP!,3K%5!,3K`5!,3K'5!,3K@5!,3KR5O!|IaI!xu6K!xu9J!xu6L!xu9J!xu6L!xu9J!xu6L!xu9J!xu6L!xu6J!xu6L!xu5!t%/K!uR6M!uR9K!uR6M!uR9K!uR6M!uR9K!uR6M!uR6K!uR6M!uR2!{GP!,48%5!,48`5!,48'5!,48@5!,48R5S!{GaM!xH6O!xH9N!xH6P!xH9N!xH6P!xH9N!xH6P!xH6N!xH6P!xH3!t#/O!t}6Q!t}9O!t}6Q!t}9O!t}6Q!t}6O!t}6Q!t}0!zEP!,4r%5!,4r`5!,4r'5!,4r@5!,4rR5W!zEaQ!ws6S!ws9R!ws6T!ws9R!ws6T!ws6R!ws6T!ws1!s}/S!tP6U!tP9S!tP6U!tP6S!tP6U!tP-!yCP!,59%5!,59`5!,59'5!,59@5!,59R5[!yCaU!wF6W!wF9V!wF6X!wF6V!wF6X!wF/!s{/W!s{6Y!s{6W!s{6Y!s{+!xAP]!xA&Z!xAa[!xA+Y!xAA\!xAS_!xAaY!vq6[!vq6Z!vq6\!vq+g02A7S78g02AXS79g02BfS7:!sc&[g02D2S7;p+05^g02E!&A=$`Q2wp,1S!s0%Q1T!s9'!$WM$!s='!$Rs%Q2aQ2wO1O3!s$%S7<g02EYS7=O3S7>g02FfS7?g02GoS7@O4S7AO3S7Bg02I9g02JGS7Cg02KUS7Dg02LcS7EQ39!s%f5^O1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]g02N1S7^Q1eO1O2S7_Q1yO2S7`Q1_!tl$:O1Q7^Q!&dr$S7aQ2`Q!wj$O?Q2cg02PM!sF'!sN/bQ2aQ79O1O3S7cg02Q?!x>'!w{$3MQ22p!'q>$!+Ev%!xD$!+KBT!+C^9!'/GA4YQ4U!+C@&7dQ4PO7S7e!+CD'7d!+IzHS7f!u1&!%VY&f0O2S7gf!vm$h!s:&!|O$!|s+!+IP%S7if0Q3O!~`$+03oO3!&{|$!s+$;!&~5%!'2%fW!&}HB!'9r%MO2!&}P&!&}N%!tR&!w`X`!+G2+!+XHCQ!+XC%^Q10Q6Z!}_$!+I2%!wNB!s]$!w-$4i!+xO+!si$2!w<1f0!w0'4O2!w07!u\A!z#V4U!uQ$!+R/01eO2S7jO3S7k!z@+l!soA7k!x6$X!+L>,!v2C!zN$f0!+JR$!tB%mO2S7nQ3QQ7mQ4g!v>&!v8+O1!v3/O:Q2?Q4D!-V4$7oQ7oQ1HQ1IQ1?Q7oO1g02R!'KO%5\!/E1&2SaS7pQ!#7T$_Q7>Q7?Q!#6M$qQ7`O2!+Kv$!&k1'O4g02TkS7rQ7of0O2O!%Y}%g02UMf0O1Q7pQ7q!#3b'2O3O2i2@2bs!ub$@O2eQ!#8{+Q7AQ7aO4eQ78Q79Q7BQ!#4:+Q5Y!t'%!sz$A!sz,S7sQ7sO3!sp4bO4eg02VJS7t!su%O2O6O6g02VkS7u!sS/2`!sH$aQ7cO3O4S7veQ7vg02X!tX%!t$'\Q7qO3!sU'b!s^,!#60'O3S7wf0O4Q!t0+\!uz$wO4S7xeQ7xg02YLS7y!#=h%!#<B$`Q1OO2S7z!/;s3!sD&YO2S7{Q1`O3S7|!sG6dO2S7}!/-D,S7~!sM6fO2S80Q1lO3S81!sG6nO2S8!-{P$S8!tX7vO2S84Q1}O3S85!sG521O2S86Q23O3S87!sG68O2S88Q2;O3S89!sG6=O2S8:!/Bj$8;Q4BO2S8<O2S8!s@$>O2S8?O2S8@O2S8AO2S8BO2p!#Jd$yQ7|Q8Bp!#Qf$yQ7~Q8!wO$LQ7yQ81Q8@p!#bp$yQ83Q8?p!#lx$yQ85Q8>p!#x&$yQ87Q8=p!$+6$yQ89Q8<p!$$$$yQ!tc$p+05:Q1NO4!s$3!uI,7zQ1PQ!|e+`!|e/8CQ!#?m$7\O1S8DO1S8EO2!%cu,1=Q7{!sg&8CQ7^Q1_O1S8F!sL4}!sL-]!sD380!sD-DQ7]!sp$j!|M$8G!sT42!sT1!#A`&!to%HO1S8IO1S8J!sl$p!sl%K!sl44!sl1CQ8KQ1yO2Q8FO2S8L!sW46!sW-_!sD48!su1`!sm&M!sO4:!sO,8J!sD&4B!#GB2O2S8NeQ8Neg02YgQ8C!z9&`Q5e!#4r$[5S8OO2S8PQ!'P{$8OQ1MQ8EO4Q2`Q!s=0XQ8F!s=6cQ7]!s=6eQ8G!s=6mQ8K!s=6uQ8L!s=520Q7_!s=67Q8M!s=6<Q8JO4Q2aQ8P!#Gq+!s$,S8QO3S8ReQ8RQ7yQ1HQ3KQ3Qp,!,Zm5!s%~!s%Q!+kMd!s$GS8SO1S8TO2S8U!#QQ$!%t;'1!s<$VQ3QQ1TQ!sJ%WO2S8X!sM'x!vd$!#LH%5rO2S8YO2S8Z!sG'Z!sc$!#L[&!si%[O2S8\!#5O%]O2S8^O2Q7yQ3KQ8U!#A'%7fQ!#E]042!#E]6!#HnsP!#DCR1]O1O3S8!+eF'8`O7S8a!#E;IU!'R2+!v<%!'Ow&S8c!+l]I!#I^&!+lQ$4g!,^T$8dO2S8eQ3Qf!w?'f!#Ib4f0!+qY%!w$6O4Q7yQ8XQ8^!s/$VQ8W!w<1wQ2`Q4Cg02\CS8gg02\oS8h!#3i$]XS8iQ2wQ3>O2S8jQ!s?$Q!s:&!'d|'!s6&:O2S8kO3O3g02^AS8lO2!xE'O3S8m!xJ,!+m#$!#K5$f1Q4qO4S8n!x_D!'dTD1SO2S8o!wX$!+l<$!/`z%2S8p!w]+q!xH,!#Oal!tO%4kO2Q4Yg02^mS8r!y7&8p!#K;'Q4\O7S8s!ysI!#P^$!sn,oO3S8t!#L-'!yuH<!y{02w!~-$Sf!v2$!,Y#$!+r]$Qf1f2O2O2f3O2S8v!#3I&Qf2!vv&w!#Ld,!zD1<!zJ+40p!,k|&p+03Up+03V!+l<1!~V~!~V>U!vi$!~C'O7S8x!wKI8tQ5\Q!~5+!~2Wf0!,f}&8y!wF$Qf1!vs&z!~9$!~69!%06+6!~78ZQ8]Q7yQ3xQ8Y!#6u2z!#7}&p+03W!#6y~!#6yK!wI$!'[5'!+u%-!#6`D!'U3'!wF[yO2O2!#6K$5r!w8;x!vS>!w;&\!w+$yQ3ZQ8[!w;3^!#;q'p+03^!w<~!w<Mm!{_2!w<+!#:>Z!,o2&Q!#:-:Z!u|?O4!#K[,!#@<-g02_PS8{!#KS%a!#KS/|Q7\O2S8}!x2$Q8}!|E$!#@}18{Q8|Q8DO2S8~!sO&~!sO>HO2S90!sO%90!y,$!sO9IO2S91!sO&1!sx'!#I-+S92eQ92eg02`ZQ8|!#Hw%5WQ2wO2S93Q5h!'^F%7\Q8TO4S94Q2`Q!s@/8D!s@&5!s@4HQ5rO4S96!s@4I!sZ&7Q2aQ93O1S98!#G\'99O2S9:eQ9:!z:%eQ4Beg02ai!w'&b!w'-Q98O2S9;eQ9;Q7yg02c8S9<!#U~%`!sX&c!w]/9=Q5hg02dFS9>Q2^g02eRS9?Q!#fe$1!,X>$!/|K$9@O3S9AQ2cO4S9BO4S9CQ1HQ!t0-!su$Q!sp$Q9?Q7]Q1eQ1L!/Fa$9DO3S9E!sf&FO4S9G!sf?EQ4!sP$HO4S9I!#F'$9J!#E~%!xK$2:!&7c$1gQ29Q9@O2!#`u%6!sR$KO2g02f^S9L!&8$15_O1O1O2S9MO1!&8d&aQ9!'G2$9LQ3dO1S9N!sA'eO2S9Og02gCS9P!&0/'9Q!#<R&k!&9<%J!s?&R!s4&6`!#<a0S9Sg02h4S9TQ1M!#jp$9U!#e;%1MO2S9V!so'yO!'rV'!sz$W!so1X!sN'!s\$Y!+%j$h\S9Z!t$%f1O3pB0000i2A2Ha!~i$AS9[Q!sS$Q9R!~Z-AS9\Q!tb%3GO2S9]Q!tW+3G!tW+3H!uE3^!st'!tD$3G!tD,!t>'_!sH&!ss&!sh/!sF$`!tF'}O2S9a!tF-}!tF,~!tF3b!tF1}!tF5c!tF1~!tF3dQ9PQ!&:J&9e!ww'GO2Q!x,,!uf4f!s\$!&8/%9g!sN'V!s\0W!s\3hQ9PQ1q!s\&i!x$'q!s\/1{!s\3jQ9P!0$L'9k!sN&22O2S9l!s_,29!s_3m!,7:0!#:J5!#I7$!s+5EQ2wf3O2S9nf3!#IX&O4!s2<!#J&23!s6'q!sM/O4O4!#;cC!#JRU!#qd%!#jc$!#JM$sO2S9oQ7jO3S9!#JP&!#JMC!t3F!#P~-!0,V&O3S9q!t237dO8O8!#Khv!tX&!u_%9O2S9r!#K['x!u\F!tA\9o!t6+!,:s86O6!#D;J!wz0UQ4ZO3S9s!#M$,!#M&Hi2B4__x3!s4$B!#@u%B!,;$32w!|l'gf!&B|%9tO2S9u!|N+f2!|M1!#>z'!{n%vf4!#?9$9vf6!#84+gf3!,;f%!sb/!#3h,!#Mn-B!#B8$!s+$9f0Q3O!#E?/,1SQ29f1p+03lp+04@O8!#BO$i2C8__sat14!uz%Ci2D!s8'6!s8$Di2E!s8'7!s8$Ei2F!s8'!sn%Fi2G!s8'9!s8$Gi2H!s8&5!#w}$Hi2I!s8'!#rL$Ii2J!s8'!#uk$Ji2K!s8'!#DA$Ki2L!s8'!wr%Li2M!s8'!u&%Mi2N5cstr!t7%Ni2O4cstr!s4$Og02i@S9!06e$eO2!-|3%2wQ1eQ3JO3S9xO1S9y!s<&22Q1gQ2nQ1e!07C&!xD$zO2g02iaS9{!s;,|!$-B+g02jAS9}!t6,!#<I$!sN$~!#D_+9|!#DT%|!sB$!xN'g02jhS:0!se/!to%2S:1!se$!s7$!se%EQ9|!sB$!se-kOS:2!se+9x!uF&9z!u\$!sM+l5S:3!sM6|Q2!uB+Q9z!s:'wQ9!&I#$!sT$!vC'1k!vC0!sF&S:4O2Q9{!s6,5!v>,Q9}!sn,!v--:5!uc%:5!v-0Q:0!sU+!uv/!sU%EQ:5!uv0Q:2!t+,!uJ':4!uq-Q:3!sH65Q1k!sH,4!s:&!ul%6V!ul26V!ul0!sF&S:6!ul%!s6+7!ul1!sn+!ul/7!ul&7!ul4!sU'!ul0!&n}%:7!ul4!t++!uJ+6!ul2!sH57Q6V!sH,6!s:&!ul&G!ul3G!ul1!sF%S:8!ul&!s6'9!ul2G!ul69!ul&9!ul5G!ul6!&kp%:9!ul5G!uJ38!ul3!sH49Q6G!sH,8!s:&!{H&q!ul21q!{H1!sF%S::!{H&!s6';!{H2q!ul6;!ul&;!ul4!sU'!ul0!&m6%:;!{H5q!uJ3:!{H3!sH4;Q1q!sH,:!s:&2wf5Q4bg02l[S:<g02mAS:=!#4`&!u8$eS:>O!tg$7gQ3Q!$'R%O2f=Q!s?'!#:f$8O2S:?Q3Qf8!sI'E!sI2@O2S:@Q3Qf@!sI'M!sI2H!vD$fH!sF'U!sF2P!sF%P!to'!#Xz&!#E_0!s%+`Q4CQ8g!#ha/5NO2S:AQ!#i6&mbS:B!s1%nK!s-&l!#g6&:C!s\'MO2S:DO3!sr1JO2S:Eg02oJ!sa$303Q!$02%Q8kO3S:F!#Sl$Q8lO2S:G!tb&:G!#ik+O3!#GYI5O2S:Hf6!#GA,!s22!sS$9n!s=/!#Gf-!s+/!#Gr%6!t&&6O2S:I!sx22!tM04O2!t#1!#H>E!#EWa2gO2S:J!#DGA8!#DG0!#IqNg030\S:K!tuU7jg031@S:LQ5[!#E0&6!#EuH9pQ:L!#Eu&t!st%Q4UO3Q:J!$9/-!uICM!u,U!tC%!#mB%!#I[$VO2S:MQ8pO3S:N!s-$Q4YQ!#In,!swE9rQ4lO3S:OQ4YQ:N!#f;5!#M+U!st%!,]9'!sr`!tv&oQ4W!uV%!s}L!#rh\!zm99O6!umBM!tn0!#ixK!$=>09@O2!u`&!#Pe'<O3S:P!#Lv/!s$'!#s&KBi2P4__x4!s4$Pi2Q4__x5!s4$Qi2R4__x!s\%R!#MH>!s%+!#8&'5O2S:Qf6O2Q9xg031gS:!#\,%!#<~&gf!#DO$!#=,'f2O2f!#BI-4fQ!-[Z%Qf4f3O2S:Sf3O2!#Mm&1gf6!,h}$:SO2!s:+7!,i9+!s8,MO2S:T!s;&QQ1S!sk$1Hf=Q3Ef8!,c/%!sV+9@O2Q9K!#Nk9!s+;!#O'6P!s+$Q!s+$R!#O=2!,cb${!#;O$!0]&$f!'r#-1!+[{'KfTf2fYp+03;p!'V5&ap+04?!#Og$?!xQ$!#k8%i2S2H!#MT$Si2T2H!xo%Ti2U3H1!s?%Ui2V3H1!s@%Vi2W3H2!s@%Wi2X2r!#Nn$Xi2Y2q!s2%Yi2Z3H2!s3%Zi2[3H2!#ON$[i2\3H2!#Om$\!sk']3H1!#PL$]i2^2r!sR%^i2_2q!s2%_i2`3H1!#Q'$`i2a3H1!#QJ$ai2b3H1!#Qi$b!tr'c3H1!{8%ci2d2r!t?%di2e2q!s2%ei2f3H1!tr%fi2g3H1!t:%gi2h3H1!sM%!,t>$Ui2i2H!tq%ii2j2!#Q$%ji2k2q!s2%ki2l2H!tp%li2m2H!to%mi2n2H!tn%n!s+$Ti2o2H!tm%o!s+$0i2p1q!s1$pi2q2H!te%qi2r2H!td%ri2s2H!tc%s!s+$Si2t1H!s1$t!#p=$!#V@&Q7pQ9=Q7`O2S:U!,k4&!|1%:U!zr,O2eg032DS:VQ9=Q9AO2eQ2^p-0g033OS:W!#jP&BO3g033lS:X!#jq,g0356S:Y!sL-S:ZO4Q!sv%:ZO2n010!s#$20101eQ9CeQ7yQ9GQ9J!s/$l!tf%p,1SQ9D!tg&S:[!#uha!$Ru,!#?_E!$LC+:\!$SJI:]!tj&7hQ9u!~848S:^!$4P/4O!#uA/S:_!uXb!$3LK!#8p1DO2S:`!#8s$!#8e'S:a!#x?O8e!#5X%1!w{/b!u}5!$3J/4O3S:c!u}/!zv9]O2S:d!#M~%e!zy,d!t;,O2S:fe!z#&9E!zw+Q!zr,FO3Q!zm0Q!zh,FO3S:g!zh,g!zh6G!zh%I!#}k%1HQ9lQ:[!#`B$3EQ1e!vk&hQ1!-,b$35SS:i!t@+23Q5KO4Q4cO3S:j!#L$&!x]Y!#?U97dQ8`!#>k-!sM9:\Q:a!$W>H!#O\$8d!#bz%uQ:b!#:|,!$W9-4!$W927yQ:hQ:j!$[Lf7j!z_$`!#Ef'!$[L9:h!$[D0g036S!wI,2Q5KQ!|z~!|z77kQ4vO3S:k!|r0!#3_Jl!|r2Q9tQ2p!#?M2!#3o,mQ!|c1!wE&5Sg037hS:n!$dC'5K!|[&!+D&%2pO2S:!+oF,:nQ3aQ3Eg038B!s]+1!+bM,KQ2p!+l%%!sd%p!+bXe4YQ4v!xXD!+o]'S:q!+ky+=!}E&22!$kr$f0O2S:r!#Yp%rQ1gQ22Q3aQ5KO1S:sO2S:tO2!'51$^f1g038d!sj31O2S:uO2S:v!sm$uQ:tO2S:!-v=%!s<+!t'%!-$5$O2S:xg039KQ:vQ:w!sL4wf!#y9$3Q2pO1S:yO2S:zO2g03:4S:{Q:vO1Q5!-+G$wQ3Q!sY/!s4$!wi${Q3Qf1f0O2O1i2u1y!sH$u!sN&:uQ:u!wg&:uO2Q:tQ:zg03:RQ!#HV5g!te0!s18!sJ$Q2w!s{%g03;8!s7%g03;[Q1g!t[&4O2i2v1m!s]$vi2w1n!s1$w!us$2!yK'!vF$|Q:sQ:yg03<?!z9&!uk&aQ3a!tW:5W!+y4&af0O!$r>&3!zR&:pO<OBO<O6f0O4Q:xQ!$&{4b!$&{%:}!$&{-:!/[W$9NQ9OQ9QQ9SQ9UQ9XQ9[Q9\Q9]Q9^Q9_Q9`Q9aQ9bQ9cQ9dQ9eQ9fQ9gQ9hQ9iQ9jQ9kQ9m!uB'!{y3s!#Y-v7k!|J$u!#TdHuQ5\Q:k!#Pq5!$gN\!tIO!$g2,!#Q2H!vj&!}S%7mf!$5~$f1Q1gQ7m!#4/%!#NO$!sJ$!$E>$Q3Qf2Q4iO2!#6-5<f0!~B&@O2p,1Sf>!#Bx/C!s+$D!s+$E!s+$F!s+$G!s+$!#H=$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Oi2x3Hx!#4`$xO2i2y2Hx!uM$!}g%3O8!$:E&:f!s+$!#?-%Q!#?%,1PQ:eO1g03<dQ1QQ9D!#d3$1!#?=%O2O2e!#@t19EO4!#AD4H!#AD=HO3S;0!#AD';0!#AD5Ie!$<J'g03=D!sp/!$:1$!ss$O2S;1Q9BQ2`Q;1Q9F!s/'HQ2aQ;1!$Yy&S;2O4S;3eQ;3Q78Q5eQ5eQ8OQ2wO2S;4Q5WO2S;5Q;5Q5eQ!s7$p-0f0!sM+p-0f1g03>SS;6!%$V%5hQ1=Q5W!101%!$b\'i!$9P,f1O2!#6;$f!#4b%z1si2{1kn200112u00012112z12{i2|1a!s?&|!s?'u12w!x2$|S;7Q5h!tm%Q5h!th%!$:A$O4!$mF+S;8!u~$5!sS7]Q1eO4Q5KO4S;9!vE$5O1S;:O3S;;g03?^S;<!uX&1gQ1!%#%$1zO2S;=Q1_!#Xi$1QQ1wQ1QQ3N!#=G&O2S;>!sO&?Q;=O2!s@,Q2!,:6+3a!ty+1S;@g03@o!#6i%;@!#F5+!#={d!,8YD!#@',!ty+!$x,19!uv,!#}i,!#{3$S;AO1S;B!s<%!sN%!#[|$z!uv%9{!v[-C!#qy/!s|,9W!#K\+;C!#?0$;C!sB$!#qz,!tT-Q!tN&2S;DQ!#r-%z!sa&EQ;C!#r-2!sa,;A!u7&;=!#r/0!sI7Cp,1S!sJ+;=!s;%Q!#tw$!$75%Q!us'!$$^,zQ29!#tl$!$7Z&;E!#tl0!sc'!up0E!up&E!up3!t:,!ud/E!ud&E!#tl3!sU+!u@'29!#tl1!sH4;E!$#|-29!s:'!ua$!{;&!ua,;>!xU-?!ua%!{`+F!ua1!sc'!ua0F!ua&F!ua4!t:+!ua/F!ua&F!ua4!sU+!u?+?!ua2!sH5FQ;>!xD,?!s:&!#wO%Q:<Q!#wE%!th$Q9WeS;G!#wE1!sA$f=Q!s?'!#w;'!s?%E!s?,!#w1&!ss%!#vIA!s%/!#vU67GO2!s71F!s725^!s7+:B!s+$CQ:AO3Q!#uz&!#u|&;H!#w`9O!sg,!#wf%Q:D!sy3!sR&LO2S;I!t+7J!t+&!s/,H!s/4!sJ~!#xG-!s$?!#xc>!#wc%:!s625!#wP%9O2O4!#wf-!#wl,7O2S;Kf:!#x5,:!#x|>!t%&4!#y-9:!t9&3!to;!sL$8O2S;L!t93O!#y6[!#pg8<!#pgB!#uG$6jO2S;MQ5\Q!$AO'!#y6ZQ!#y1V9qQ!#y+0S;N!#VSH!#w^%!$Dz,6QO2S;OQ4WO3S;PQ5]O3!#yS29q!#w{$;M!#ySN!#}Qb!tg$Q!#J1G;Q!wSi!veK!v;%;OQ7j!vL84uO3Q;Q!vL~!vL36qO2S;R!vL+!{G9=!$$w\!v:L;O!v/7UO3Q;R!$$&~2wQ;P!yU-CO2S;S!#P`H!x=%S!$#i$;TQ4YQ;O!yc+S;U!t|w!$&$425O2!$&3&4O2S;VO3S;WQ!s-%X!te$!uHI!u:&W!u:-Y!w8xX!vJ0!weG!tc0Z!tcD!#4|?oQ5\Q;V!sw&S;[!#W+_9sQ!$Ns+u!$Ns$;\!yXO\!#6=$!sl+9s!xT08p!{o%5]O3!{q,!$%~1!$&+R!s+$P!s+$Q!s+$Ri2}4__x!sL%}i2~4__x!$%|$~i304__x9pB0130i315__x10!s5$!-s^%!s+$9!#COG1Hf:Q3Qf9!#D2&;AQ!$&Q&S;]!#Mf&QQ:T!#P<,!#H,&f4O2f!$@I-!$'P':!#Yo$:!s}+!sq+gf9!$'G/zf5O2f<!sk7;O2f?!sc-f;!s[,6O2f=!$'|5f;!%I;$<!#s/&f<Q3\!tu&2!$+K/;f:O2S;^f:!sr%!sV&=!$+7$;^!sW4<f;O2S;_!tg$!sW0MO2Q;!#|G%QQ1S!tM$!#rw%gf:!'n^$;`!tn%!s3%a!sf'Q;a!vy1!sN$!t>%:!#TS-!s$%!uf%!s+\!$,CH}!s+$~pB113!s\$31!#mv$!s+$9f0Q3Qf!#Rb$Q:Qf5f<fC!$,W96f=fDf4f;f3fBf2fIp+02jp+02lp+02np+040OF!#U',;!s+$S!s+$T!s+$U!s+$d!s+$!|a%!-|m$g!s+$h!sJ-i!s+$j!s+$k!s+$l!s+$m!s+$n!sz-!$&J%!s+$!-xa$!$&Q$!$UF$!$&3%!s+$tO:Q!#\CCd!$nm-;b!%I`8O2S;ceQ!s&'78Q;5Q;7Q;9Q;:Q!#Zu&p!%Uu'Q5KQ:sg03BQ!#l3&s!#Yx':!t~%!%QXI!#y#9!%N4A!#tc$!#f$'S;dO!%N7H7nQ3EQ:~Q4gO2S;e!zv$!%M~<!v}>;bQ7]O!$Vf$!#tc$!ve$feQ!s&'7t!ve%!%K_&3D2S;g!sw&;bQ!#_R$;8Q;;O3S;hO3S;ieQ;iQ4bQ4D!#_G%jQ;hO2Q1IQ;jg03E>Q2Ag03FKQ98Q2a!#bH%8O!tT$2`Q8O!%CZ&:O1!%_E$8OO1!%LF$2wQ2L!s/&!%>5+!/%F7!sA'6bO!%<%;!sp7!1<]12Q!1j0$!sa:2G!sj4!t_C!1k3$S;k!s}7O!td7!tj5!/+3&!sk?!%bu0O3O3Q2ag03GTO1O5S;lQ39!s%l8IO1S;m!t\;!s$;S;nQ4c!ug$^Q2c!u'$^O1O3S;oQ2`Q1?!xk$Q7r!y-$!%S\&Q2a!sA'!sS%pg03H_Q2GQ8QQ99!#t@%7<O2Q;2O5S;qO7S;rQ!zc%sdQ;sg03J1p,2fxQ2AQ;lQ;nQ;oQ;p!si&;2p+05fQ7<Q7=!#40$Q!/L\&5cQ2Ig03KBQ7^Q2LO1S;t!z{-:!{1,^Q2Y!s4+8E!sK,5J!{V/5K!s40L!s40M!s40N!su,G!s=-^!s=,J!s/37EQ7H!sk/7I!s40!tY07!tY07!tY07!tY07!tY,7]!tB'K!s/'F!s/'L!sJ'_!s8'M!sj-U!sx0V!s40W!s40X!s40Y!s40Z!s40[O!#3>,!s$aS;uQ2`g03LQS;vg03M]!%$f%5K!xL$SO1!%L$$;v!zJ%wQ;mQ!%'m$!%+R'!%+A'!%+0'97Q!%+913:!~Q&8!'<<$;xO!%,933!#mb%!sB8>!s=85J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9^!s=87F!s=9G!s=9H!s=9I!s=9!us97!us97!us97!us97!us97!us97P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!%4I+!s$c!t0$>Q9A!s/'E!s/-aQ9>!}B%y!sR%a!#|$%9>O2O1Q;yQ!#|;$;5Q8OO2S;zQ5h!s4%Q;8!%st+!~5$zO1O3O9S;{Q7w!#A4%4bQ5eg03NiS;|Q4D!%e5$2S;}!so$!s9+Q!s[$O4S;~!#A:%}g03P8!#9i+4c!#9l%;qQ!%e}&8Q;~O3dQ4dg03Q?S<0Q16f0O1Q16f!-K_%1IQ16f2O1f1f0!%iQ&Q6gf3f2O2!s/%1O2O3S<!0sI%!sI,2f1!sI%2!%j6+16f3O1!sA$!#Oa%S<2Q<1!sB&4O1!t$$!sB&g03Q]!2:w%3f0n20!$$X&12!s-%0i322b2pB0132i332b1!s2$!$}H$wS<3Q!uM4<2pB113!s+%3pB1!sO$4f0Q1<Q2HQ1PQ2GO1S<5!$4U&G!vt%!uM$!sK%O!$8k%Q<5O2O3d!$9y%tf6f5f4f3f2g03RAS<6Q;jQ;h!s+$!#FS&!#K9$g!#K9-<7f0O3i341l!u6$4f1Q;rf0O6ON!&'9+1Hg03R_S<8Q<7g03SjQ;{O1S<9f!'DP&!#Sr$^Q!2%S$3U4g03VBQ8Qg03WPO2Q<9O2O2Q2cO3S<:Q!%hB&!/7M%<;!%hN%!-{k5!tM%XYS<!%;Q&dQ<7Q;{O4!&+o:!-~J%5!-~J&!s@%f!%e`&!u;$Yc!u;&=O2O1g03ZkS<>Q<7!s_$g03\8!sG&?O!+c_$O4O!&'a+2!&3m-1HQ<8!v~&h!v~0@Q!vC0!up+!ug+j!ug8Q!ub+eQ<@!ub@!'^E%5e!ub:@Q!uX%Q<>Q<@!sy&!uI9!&0sO!,$W%5!,$W$S<A!&0v[!,$Z'5!,$Z@5!,$ZR5l!ys%B!v~1O!%h[1!us$!&0y0!xB2j!xB0C!xB=!t93!x90gQ<C!x95<A!wz5C!wz/C!sb&!wz3!tp0k!tp0DQ<9f1!tp5!v7+m!z4BhQ<D!z4@!-{]%5h!z411!u8'D!u8/!xT%!u83!z+P!,#J%5!,#J$S<E!z+\!,#M'5!,#M@5!,#MR60!z+%F!z+T!x4+m!%Kv-<9f3!x151Jf6f1O2Q!t63!x-0k!sw&n!y,0G!z<6E!x&+!%s:&<G!x&/G!su%!x&3!td57!td$!v$%1!yuBl!tm&o!tm0H!z0@!-vg%5l!z015!u+'H!u+/!sP&!u+0!z-O6!+}D%5!+}D$S<I!z-[6!+}G'5!+}G@61!z-S!05&X!w}29!w}-3!w}Bo!w}%62!w}0J!yl6I!wf+!%y1&<J!wf/J!su%!wf1!t9-60!t9&3!t90K!y8?6!-q]%60!y819!tP'K!tP/K!sP%!tP-!y6P!+{9%6!sc%S<L!y6\!+{<'6!+{<@6!+{<R6!080X!wI+2!wI&5!#4C-!xY5L!w/+<!w/&!s]%6!x$0M!wB/M!vX%!wB0!w,9!-l@%6!-l@$S<N!t;+=Q1P!#]2$<Og03]AS<P!sP&3g03^IQ5!/|6$S<Q!t5+S<R!$U'+!u;/!s~2!u;+7!u;0SQ;t!u;+S!t<%;w!u;D8!u;&5!zV1>Q<OQ!u'%5Q23Q!tv-!wy%ef0O1Q<RQ<3Q!#JF'MQ<O!#J>&L!#J>2M!#J>+O!#J>/!~N'K!sM$LQ1Ng03_F!s4%O2dO3Q<OO3Q<6Q1=Q<O!y^$!uD9!+|R%67!uD1@f0!uC&7!uC'S<!/{5$O4i351bpB0135f1Q2Mf0O6!t-;!'KV%66!t-1?!uq$P!s@&!vL0g03_i!w/$!tM$!sI&S!&Fg$65Q:|O7!}MT8Q<T!}N&!+~C&g03aT!slC!%j~%!09%7!$[H$67O1!y,&2Q<Q!tr%!#qS%]Q!$qi1LO!%k&0<6Q5WQ5KQ5!0\m&22!$\z'S<U!$ew%!#Q;$V!s}'lQ:m!$ol/!s}33EQ:t!$pP$<WeQ3bQ1@Q<QO2S<Xg03c4!|\,YO6!tT/g03dJS<Zg03eYS<[!vxA!ux&8O1O8!u0-!#S=%g03g2Q!-[c+{!-j?$2`Q5f!s=+p,!/L5&!s>1!/?n1!sC3=!sC?!/%4/!sC3!-vq/!sC2!&+h'49!s`6!-k'+!+v;267O1O1!$Y;%2aQ5f!#fJ0S<\O3Q22!#wn$h!#x'$43Q<\!s;%!#wdG7l!#vsD7n!#v`<Q3E!tF$22O2S<]eQ<]e!tGH;d!tGE;e!tG@Q:tQ3NO2e!s2&!$}4%4!$\\$O7O5Q<ZQ!z,J7!z,':sO3eQ<XQ!{+$!uA,!s%8!$J$0!$If';IQ!&+6$!$IL$<^!sP&!s/]!$He8!$HUE8Q:H!$H<3;Kf8!$H2,8!$H2G:I!$Gq-!t,+!sx&L!sl1!$GgG!$?gJ1~O2S<!%;pm4UQ<_!$B</u!%>a$<`!t3J!$=MD!$;[D!$:@D!$9k-!uL@UQ4YQ!u3+!$8;j!s+$}!s+$~Q!{j;!$5g$7!#?M'1gf1f8O2Q1gf2f3O2O3!$4Y%:T!s>$!$4$$8!$5R$7O!$4y27f6O2S<af6O2f9!sV+9!$5R$<a!sW48f7O2S<bf7!sW3MO2Q<bO!$5R+!tM%f6Q1gf7f8O!$4cL!$4KOf!,R~+69O1O1!$4/8Q3g!,/\76!,5-'p+01mp+021p+02ip+02kp+02m!&]%$>!#5g-OE!/wzC!#AR%8!#AR&O8g03i[S<c!#LCL!,:\%6!,:\`6!,:\'6!,:\@6!,:\R6!,:\SfBQ<c!unD!'\N%6:!#EI0CQ!2p['!v#Y!'\_'6!'\_@6!'\_/!#TI'CQ2VO2S<d!2K>$!sA2XO2S<eQ!0@#&!sA-!2k}+!vc/1JfE!#UB,!']IK!yo&9!#IL+fQ7y!vi;<!vi&9!vi1BQ2MQ<f!vj^:!se$!vk$8!vk&S<g!sp$!|$DfO8S<h!w<-Q<f!wf$O3S<i!s>$!,8k8Q<fO5S<j!w#0B!w]&k!&X1$<l!sD3!w`$m!w`$S<n!sD21OO2S<o!2s/$<p!wi3D!wi->!wi5S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2S<wO2f2Q7yQ<gQ<wf1!s1$hQ<vf0!s1$iQ<uQ7y!&s%$Q<fQ!,3t$6eO2S<x!&s216;!+69%S<y!&xx,!s]-hO2S<z!s]5!+#A$S<{O5S<|!s`7kO2S<}!s`5!'qN$S<~O5S=0!s`7nO2S=1!s`6!00h$=2O5S=3!s`7rO2S=4!t|6d!s`%5O5S=6!s`7tO2S=7!s`6n!s`%8O5S=9!s`7vO2S=:!s`6Y!s`%;O5S=<!s`7xO2S==!s`6v!s`%>O5S=?!s`7zO2S=@!x;61!s`%AO5S=B!s`7|O2S=C!s`68!s`%DO5S=E!s`7~O2S=F!s`5!'#N$S=GO5S=H!s`67!sE$I!s`64!s`%JO5S=K!s]45O2S=L!s]67!s]%MO5S=NO2S=OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2g03j5S=Y!#^E%9Q!|#%<y!#T^$f{!%<w0wQ!&Nz,!&NeD!%Z3D!&LlP!$U~%t!%GA%6eO2O3S=Z!#D],!#DUK!&Lt,8uQ!&LR+gQ8!t$%S=[!#B43!#At0!&LS440p+041O5S=\!#OK/!%@]a!&KeI!v>%=Z!&-s$=]Q!%@]T!%@Z&y!#En&gQ8z!v-$!%nm%!%@b7!&Kh0QO3S=^!#RC21gQ<xQ3a!/8W$=_O2S=`!sv$e!#[X;M!#ZY0S=a!#Z,+!#[8=!s]2Q<W!#Rg'S=b!#\F/!#HO$=`!#UO$=cQ3EQ<UQ<x!#>S'w!#SB3!#S31E!$v>&j!#S3-!#RI+S=d!#R>79nf2!#Qs,!%'g'O4S=e!#Q&C!$d{bU!#QJ&7O2S=fO3S=gQ=f!$`$%u!$``M4u!%f,'=g!$c>+=h!$c>e=f!$Rv&=i!su,!urV!{s%!u#+!|/%j!u\N=j!%JC$=k!u_$Z!$bx/!#QSLQ!y]+!#Oa-0f!z<$lf2O!$78$!'#P$=l!#8-$m!#O]%3O2S=n!s`,=[!$`v&f3!%T+$=o!$^2'=o!%<^$=pQ=[O2!#4zABf!#4w%!#O>&!$\#+5S=q!|]04fQ!|7%:t!|7&!|m+O=Q7yQ<|Q=XQ!#9L-zQ5OQ<{!#9L%w!#9L~!#9Lch!#9L$r!#9LthO2S=s!#9LBQ!#92~!#92Br!|%&t!#92lh!#92@Q!#8y8zQ!#8q$u!#8q%=aQ!#7a8u!#7a%v!#7a&z!#7a<!#70,!#6aD!#4oD!#4Bb!w'$!#44I!#3~%r!#3~c=mQ!#3J/s!wc%!#3@&=pQ=s!#35DQ!~r6v!~r'z!~r6=0Q=W!~r0}!~r$~!~r&s!~r~!~rek!~r%w!~rukO2S=x!~r~!~rew!~r&y!~rmk!~rX}!~r&z!~rCz!~r&{!~r'}!~r~!~rqy!~rUw!~rtx!~r5x!~rY{!~r'}!~r73Q=V!~r/!#X:$=2!~r&o!~r~!~ren!~r%|!~runO2S=}!~r~!~re|!~r&~!~rmn!~rW=1!~r%>0!~rB>0!~r%>1!~r&=1!~r~!~rq~!~rU|!~rt}!~r5}!~rX!wH%:t!wH&!~r36Q=U!~r04!~r$5!~r&k!~r~!~rer!~r$>2!~rurO2S>3!~r~!~rd>2!~r%>4!~rmr!~rX4!~r&5!~rC5!~r&6!~r'4!~r~!~rp!w'%!~rP!zT,!~rk>3!~r4>3!~rY6!~r'4!~r79Q=T!~r07!~r$!$>T%fg!~r~!~ret!~r%7!~rutO2S>8!~r~!~re7!~r&9!~rmt!~rX7!~r&:!~rC:!~r&;!~r'7!~r~!~rq9!~rU7!~rt8!~r58!~rY!$@j&!wH%!~r3<Q=S!~r0:!~r$;!~r&c!~r~!~rev!~r%<!~ruvO2S>=!~r~!~re<!~r&>!~rmv!~rX:!~r&?!~rC?!~r&@!~r':!~r~!~rq>!~rU<!~rt=!~r5=!~rY@!~r':!~r7?Q=R!~r0=!~r$>!~r&_!~r~!~rex!~r%A!~ruxO2S>B!~r~!~reA!~r&C!~rmx!~rX=!~r&D!~rCD!~r&E!~r'=!~r~!~rqC!~rUA!~rtB!~r5B!~rYE!~r'=!~r7BQ=Q!~r0@!~r$A!~r&[!~r~!~rez!~r%F!~ruzO2S>G!~r~!~reF!~r&H!~rmz!~rX@!~r&I!~rCI!~r&J!~r'@!~r~!~rqH!~rUF!~rtG!~r5G!~rYJ!~r'@!~r7EQ=P!~r0C!~r$D!~r&W!~r~!~re|!~r%K!~ru|O2S>L!~r~!~reK!~r&M!~rm|!~rXC!~r&N!~rCN!~r&O!~r'C!~r~!~rqM!~rUK!~rtL!~r5L!~rYO!~r'C!~r7HQ=O!~r0F!~r$G!~r&S!~r~!~re~!~r%P!~ru~O2S>Q!~r~!~reP!~r&R!~rm~!~rXF!~r&S!~rC!$xv%>T!~r'F!~r~!~rqR!~rUP!~rtQ!~r5Q!~rYT!~r'F!~r7KQ=N!~r0I!~r$J!~r&O!~r~!~rd72!~r%U!~rt7!zz$V!~r~!~reU!~r&W!~rl72!~rXI!~r&X!~rCX!~r&Y!~r'I!~r~!~rqW!~rUU!~rtV!~r5V!~rYY!~r'I!~r3!~i/L!~i$M!~i&N!~i~!~ie5!~i%!$cot75O2S>[!~i~!~ie!$cU%>\!~im5!~iXL!~i&]!~iC]!~i&^!~i'L!~i~!~iq\!~iUZ!~it[!~i5[!~iY^!~i'L!~i2O4!s$9Q<ieQ7yQ<jQ<t!$y4/!-~o5!s=$!-u_'S>_!s@1!-m0'S>`!s@1!-e7'S>a!s@1!-]t'S>b!s@1!-W7'S>c!s@1!-Q0'S>d!s@1!-K_'S>e!s@1!-Fl0S>f!sE1!-Ba'S>g!s=-!-Bb1S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>oO2S>pO2!#6{-!vj'Q!%IL&1e!#N]~!#N]c@!#6~$q!#N]t@O2S>r!#6~~!#6~cq!#6~%s!#N]l@!#6~V6A!#6~%t!#6~Bt!#6~%u!#6~%6A!#6~~!#6~os!#6~Tq!#6~sr!#6~4r!#6~Xu!#6~%!wH%!#N]1>_Q>p!~u0!#6J%!~u,a!~u~!~ueB!~u%v!~uuBO2S>w!~u~!~uev!~u&x!~umB!~uX!#fH&y!~uCy!~u&z!~u'!#fH~!#fHpx!~uUv!~utw!~u5w!~uYz!~u'!#fH6>`Q>o!~u0!#B#%!~u,]!~u~!~ueE!~u%{!~uuEO2S>|!~u~!~ue{!~u&}!~umE!~uX!#fK&~!~uC~!~u%?0!~u'!#fK~!#fKp}!~uU{!~ut|!~u5|!~uX!wH%:t!wH&!~u3aQ>n!~u0!#M\%!~u,Y!~u~!~ueK!~u$?1!~uuKO2S?2!~u~!~ud?1!~u%?3!~umK!~uX!#Zc%?4!~uB?4!~u&5!~u'!#Zc~!#Zco!w'%!~uP!zT,!~uk?2!~u4?2!~uY5!~u'L!~u7bQ>m!~u0!#Y9%!~u,U!~u~!~ueN!~u%6!~uuNO2S?7!~u~!~ue6!~u&8!~umN!~uXO!~u&9!~uC9!~u&:!~u'O!~u~!~uq8!~uU6!~ut7!~u57!~uY:!~u'O!~u7cQ>l!~u0!#dn%!~u,Q!~u~!~ud5Q!~u%;!~ut5QO2S?<!~u~!~ue;!~u&=!~ul5Q!~uXP!~u&>!~uC>!~u&?!~u'P!~u~!~uq=!~uU;!~ut<!~u5<!~uY?!~u'P!~u7dQ>k!~u0!#pK%!~u,M!#>l~!#>lcT!~u%@!#>ltTO2S?A!~u~!~ue@!~u&B!#>llT!~uXU!~u&C!~uCC!~u&D!~u'U!~u~!~uqB!~uU@!~utA!~u5A!~uYD!~u'U!~u7eQ>j!~u0!#|$%!~u,I!~u~!~u_lO3S?E!~mt3\O2S?F!~m~!~meE!~m&G!~ml3\!~mXY!~m&H!~mCH!~m&I!~m'Y!~m~!~mqG!~mUE!~mtF!~m5F!~mYI!~m'Y!~m7fQ>i!~m0!$/U-!~r,E!#>i~!#>ic\!#>i$J!#>it!~z$K!~z~!~zeJ!~z&L!#>il!~zY]!~z&M!~zCM!~z&N!~z']!~z~!~zqL!~zUJ!~ztK!~z5K!~zYN!~z']!~z7gQ>h!~z0!$;2%!~u,A!~u~!~ue^!~u%O!~uu^O2S?P!~u~!~ue!'l|$S?Q!~um^!~uX_!~u&R!~uCR!~u&S!~u'_!~u~!~uqQ!~uUO!~utP!~u5P!~uYS!~u'_O!$Um<!$Fa0!~r,@!~r~!~rec!~r%T!~rucO2S?U!~r~!~reT!~r&V!~rmc!~rXd!~r&W!~rCW!~r&X!~r'd!~r~!~rqV!~rUT!~rtU!~r5U!~rYX!~r'dO!$UvDQ<j!$Ur$lQ<sg03kIS?YQ1=Q<k!&{O/<!&{O-?Zg03kgS?[Q;uQ2VO2!'b}$>f>Q2VO1Q4bQ1=Q2>O2S?\O6!t+$6!s9%Q1=!&RL$f0Q2>!&rX$35Q?\Q<df0O6i361ApB2136!tf$nQ<rQ!ta&m!ta&?ZQ!tI&!/`h$1Q1PQ2YO1S?]f>Q2X!tQ+?]O2O6!&Se%<mQ?]!&{''?]!tY0Z!tY+!&|\,?]Q2Z!&|\&YO!&|\0?]!&|\'2ZO!&|\/<ef0O6!u<-pQ<q!tF&!&Ko$<!&ZD%!tP,1U!tP'p!',p$of:Q1!&~&$^Q2_Q1OQ2b!uf$2O6!&V6$f<f1g03m1f1Q2bQ2bQ4df0O5O2i372Hr!sv$!z?%0!xl7i382G1!tv$8i392D!s2%9i3:3Hms!s3$!yq%ti3;4__rc!s:$;!t#$:i3<4Hinv!s4$<!+Y9$n211100001012!s/$0!'&P$ti3=3Hf!tb%=!sSE>2HR!sR$>!sRC!s+$2!sL'0!sL-123000i3?1!}T$3?i3@5Hacc!uQ%@i3A4Hac!uK%Ai3B4Hsok!s4$Bi3C3Hfb!s3$Ci3D3Hv!s3%Di3E5Hpin!sk%Ei3F4Hsc!vY%Fi3G4Hsc0!s4$Gi3H3F!~a%3Hi3I3F!~t%3I!uwEJ3F25!sS$J!sSEK3F24!sS$K!sSEL3F2!z&%L!sSEM3F22!sS$M!sSEN3F2!'R$$N!sSEO3F2!+#$$O!sSEP3F1!+#d$P!sSEQ3F18!sS$Q!sSER2F!t#%R!sRES2F!s~%S!sRET2F!v%%T!sR?!|j%U4L14!x-%Ui3V4L13!y>%V!t6EW4L1!vf&W!{k7!sT1X4L11!x>%X!t&EY4L10!tf%Y!sTEZ3L9!u,%Z!sSE[3L8!vj%[!sSE\3L8!uY%\!sSE]3L7!uX%]!sSE^3L6!uW%^!sSE_3L5!uW%_!xBE`5HSPL!~g%`i3a4_H!w?&ai3b4_H1!y5%bi3c2Ho!s2$c!x/+0!tR;d2E!sR%d!sREe4_H!+0s%e!y1Ef3_H!{p%f!sSEg3_H!x,%g!sSEh3_H!#5[$h!sSEi3_H!w'%i!uXEj3_H!#5{$j!sSEk3_H!xZ%k!sSEl3_H!#5{$l!sSEm3_H!xJ%m!uWEn3_H!xi%n!sSEo3_H!x0%o!sSC!tuEp2_H!sr$p!z}+!sR6!z}%q3A5!#@Q$qi3r3A!,3e$3ri3s3A!,5`$3si3t3A0!s@%ti3u3A0!s@%ui3v3A0!#;[$vi3w3Z9!sM%wi3x2C8!s2$xi3y3C4!|2%yi3z3C!t5&z!vk%i3{3SST!s3${!vKE|3SPB!sS$|!sSC!wFI!w?I!vq1!tm=}3SSS!sS$}!sSE~3RTC!sS$~!sS?!ws$404B47ppB2140i414B47z!s4$1i424B47S!s4$!za%li433AS!|r$43!yLD443AS!|r$44!sSCp!{i10!wB~!wB&i453AS!|]$45!woe!vm%63HFK!vP$6i473HHI!s3$7i483Hfl!s3$8i493HKF!s3$9i4:3HIN!tU$:i4;4HOU!zu$4;!w#E<5Hstrm!sU$<!ugE=3H!{L%4=!sSE>3HHD!sS$>!sSE?3HPV!sS$?!sSE@2HW!sR$@!sREA2H!{_$4A!sREB3Hsp!sS$B!wpCpB013j!s+$k!z3Hl!{#ii4C2Zs!tr$C!{S~!{S4p!z~H!u`%i4D2MP!tr$D!w;EE2M!wg%E!tRHm!sLH!#6]~!#6]44F3Hsc!u;$F!sS'!#B|;4G3HS3!sS$Gi4H3HRZ!s3$H!xiEI2H!}4%!#O&+!#<3:4J3P!#Cl$4Ji4K3P!#Nb$4Ki4L3P!#NB$4L!uPEM3P!#NB$4!#NBD4N3P!#J,$4N!t$EO2P8!sR$O!sREP3P!#NA$4P!sSEQ3P!#Op$4!#NAD4R2P!uU%R!t#ES4HSPL!sT$Si4T3HFR!s3$Ti4U3HAF!s3$Ui4V3HDI!s3$Vi4W1Y!s1$W!sl$vi4X2m!tl%Xi4Y5regs!vQ%Yi4Z4reg!~;%Zo").
Qed.

(** * crc32(0, Z_NULL, 0) from deflate()'s frame (unit-d's DGzA_1.crc0_call in this kit): the call writes only its
    144-byte frame below SP, so DI and AF hold across it and every cell at or above SP is kept *)
Lemma crc0_callH : forall R m1 m X (r : word),
  DI m1 m X -> AF m -> getr R 1 = r -> ret_ok r -> getr R 2 = zw SP -> getr R 11 = zw 0 ->
  exists R' M,
    mstepsF s6a_segs RNG (mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) : word) m s6a_rom) (mkst R' r M s6a_rom)
    /\ DI m1 M X /\ AF M /\ agree_out [(SP - Ck6aStmt.CRC_FR6A, Ck6aStmt.CRC_FR6A)] m M
    /\ getr R' 10 = zw 0 /\ getr R' 2 = zw SP
    /\ (forall r' : reg, reg_in r' Ck6aStmt.ck_clob6a = false -> getr R' r' = getr R r').
Proof using CRCNF HF HH HK96.
  intros R m1 m X r HDI HAF P1 Hret P2 P11.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HAF as (RTC & _ & _ & _ & _ & _ & _ & _ & HSZ & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  unfold mapped in MF. unfold HIGHMEM_LO, DEFL_FR6a in *.
  assert (HZ0 : stk_shz0 s6a_segs m SP Ck6aStmt.CRC_FR6A).
  { unfold stk_shz0, Ck6aStmt.CRC_FR6A in *. eapply DeflKitA6a.shz0_sub; [exact HSZ | lia | lia | lia | lia]. }
  replace ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) : word) with (zw Ck6aStmt.A6A_CRC32) by (apply bv_eq; reflexivity).
  destruct (CRCNF RNG m R SP r ltac:(unfold HIGHMEM_LO, Ck6aStmt.CRC_FR6A; lia) ltac:(lia)
              ltac:(unfold Ck6aStmt.CRC_FR6A; intros x Hx; apply MF; lia) HMI HZ0 Hret P1 P2 P11
              FRi ltac:(unfold Ck6aStmt.CRC_FR6A; eapply rng_sub; [exact FRf | lia | lia]))
    as (R' & M & Hms & A10 & A2 & Hfr & Hag & HG & _ & HZ1).
  assert (Hag' : agree_out [(SP - Ck6aStmt.CRC_FR6A, Ck6aStmt.CRC_FR6A)] m M).
  { apply (stk_out_tighten m M SP Ck6aStmt.CRC_FR6A Hag HZ0 HZ1); unfold Ck6aStmt.CRC_FR6A; lia. }
  exists R', M. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 m M X _ HDI Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold Ck6aStmt.CRC_FR6A, DEFL_FR6a in *. lia.
    - intros x [Hx|[]]. cbn in Hx. apply MF. unfold Ck6aStmt.CRC_FR6A in Hx. lia.
    - exact HG. }
  split.
  { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m M HAF Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO, Ck6aStmt.CRC_FR6A in *. lia.
    - intros x [Hx|[]]. cbn in Hx. unfold IMG6A_LO, IMG6A_HI, Ck6aStmt.CRC_FR6A in *. lia. }
  split; [exact Hag'|]. split; [exact A10|]. split; [exact A2 | exact Hfr].
Qed.

(** * crc32's return (+0x2450): strm->adler := a0 (0); s4, s6, s7, s8 and a1 = strm back from the frame
    (l.101849-      ); on to +0x2474 with the both GCK *)
Lemma hc_crcretA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2450)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2474)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) 0)) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M
    /\ GCK R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11; 20; 22; 23; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.
  ltac2:(KReplay.run1z (kr_t_DflA6a_Q ()) [] "#9dap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Df2f1f0O<g008JS1E!sY>Q1Df2O8g009eS1F!s>$f3f5O3g00;?S1G!sc,5flush!sI%4O5g00>KS1H!uL%>eS1If8g00?lS1JQ!vY$@OS1K!vG$!vl$LO1S1Mg00@mS1Ng03_FS1OQ15Q1MO2dO3O2g00AIS1Pg01<WS1QO1O3Q!t2$Q1If9Q!t$$Q!s{&1Q!w@%RO1S1SO1S1TQ1NQ!sy&T!sy&Q1Pg00C0S1Ug00CMS1Vp,1pO1!sm'!s%/1!xB+WO1S1XO1S1Y!s7%ZO1S1[O2S1\O1S1]!tg/:!tg1!u_$^O1S1_!t_-_!t_,Q!tZ$DYS1`Q1\g00E6S1a!se'!tP&b!s6$!t`,cO2S1dO2S1e!u17!s%A1!s%O!t?&fO1S1gO1S1hO1S1iO1!s$QS1j!s,%kO2S1lO1S1m!vT/;!vT'b!vD-b!w}0BSS1n!z1$!ui-;!s|%oO1S1pO2S1qO1S1r!t%/<!wW-1!wW&sO1S1t!t9-t!wW/kO1S1u!sj/=!sj1!y|$vO1S1w!sj-w!sj,p,1S!zn1>!sh-!~}$x!s`-x!x}0p,1S!uY'!yP$yO1S1zO2S1{O1S1|O3f:Q!~iLQ1Df=f<f;!~d$>0S1}g00OeS1~g00G;S20!yZ:1!yH@XO1S2!xU322!xj623!zc=1Q22O1S24!s\55!te<!sT76g00Pl!u~>O6S27!vL1g00RDS28g00RaS29!sW$!~l&7O1S2:O2S2;f=f<O;Q!vV$TFS2<!w@N>f=g00U^S2=f<O1g00W>S2>!s2&X\S2?!s2&Z:S2@f<O1O?Q1}Q1Hg00[XS2Ag00\6S2Bf<O1Q2B!ts&O3!sL%Q!sG$]VS2C!sG%C!sG-HQ2AQ29!s?%!uU'O3O2O2O2g00ESS2DQ!#:0$2DQ1B!s%$}g00EmS2EQ20p,3RNGg00HVS2Fp,2fxfC!{2$<!we11!yF=!s8+S!wq%G!w|,H!s/'I!x>3JQ1NO3S2Kf@g00I]S2LO5Q!tQ'1!tQ4!t?-!ss5M!ss&Nf0Q2LO5S2OO4!v^$!|TOAf0g03nBS2Pf?g03oaS2QQ2@f?O1Q1Q!vt$<!s|$!#<VB0O8S2R!sQ$!#<W%0fB!x@&!#<U90O5S2S!wc%<XS2T!t1-spf1O4S2U!y%&!#3y$1!#4c04O1S2VO1!v%&W!#3u%!#;H%O1S2XO3S2YQ16Q15O1S2Z!zC%LXS2[g00M8S2\f0g00NES2]Q2ZQ2WQ!s/%!t8&_!t'&^!s=1!wk$2VO1S2_!tO+`!sJ41!sJ&a!sJ+b!sJ4Y!sB+cg00NeS2dQ2Z!{;$!s$&S2e!{B$OES2fO3S2g!v1,3f1O2S2hQ1IfE!s2%iO3!#BK$i201rpB1120!|-%!s$'i211MpB0121O2i221R!s3$2O2f0Q1~Q20Q23Q25Q26Q!#3h2Q2;f?f>O;Q1}Q!#3?OAf@Q2=!yq$2>!s,%?!s,%!z-$!#3'&!~?$B!s?%!~y6Q2C!sB%!~t7?!~t7!twTBfAQ2=f@!tw%!s,$?!s,%@f@!tw4@!tw>@!tw;@!tw5Q!#4f6Q!#4a,!#31'GQ2KfD!~U$Q!~UXEf0Q2PfCQ!~K%C!~K2!}~3F!uL%!}b$Q!}I%2Y!|;$!zG'!z>%If1O2!z;'!z67!z1'!z+-!w_PDfCQ2=fB!w_%!s,$?!s,%@fB!w_4C!w_>C!w_;C!w_5g00_9!{zDEfDf5!v^$g00`DS2j!sY/f!#6>'fDO8!sK%aUS2kQ20!sB%fD!x7$g00beS2lfDO1!s5%dBS2m!sM'p!sM,eQS2n!tY+fE!uX$g00f^S2o!sz%g00ghS2p!x-&ofEg00i6S2q!#5y$Q2;O3!#LQ$jIS2r!x<$A!sw&0O1g00jbS2sQ1@O1S2tO3O1S2uQ!sP'fGf1O1Q!s?%!#3z&31x!xj$3!xj1!tP$!v21F!v2+E!v2$Q!v,%!s=$fE!{>%2lfE!v$$Q!u{%F!sV&!sC%!uv-!zc'o!sf%Q!ul-FQ!ug3Q!u;/H!u;4!u65!}SMLQ2KfI!}S^J!}S%H!}S&H!}SBK!}SJN!}SW!wv1H!wv+G!wv/I!wv$H!wv+H!wv/I!sV$H!wv5I!we+I!wv3I!wvAK!wvG!tl+J!tl$I!tl+I!tl/J!tl$I!tl5J!t[+J!tl3J!tlAL!tlD!ybMPQ2KfM!yb^N!yb%L!yb&L!ybBO!ybJR!ybW!wT$L!wT$K!wT+L!wT/M!wT$L!wT5M!wC+M!wT3M!wTAO!wTE!tW%M!tW/N!tW$M!tW5N!tF+N!tW3N!tWAP!tWB!y'MTQ2KfQ!y'^R!y'%P!y'&P!y'BS!y'JV!y'WlfO!w?/Q!w?$P!w?5Q!w-+Q!w?3Q!w?AS!w?C!tK+R!tK$Q!tK5R!t:+R!tK3R!tKAT!tK@!xbMXQ2KfU!xb^V!xb%T!xb&T!xbBW!xbJZ!xbW!w3$T!w3$S!w35U!vz+U!w33U!w3AW!w3A!t62V!s}+V!t63V!t6AX!t6>!xAM\Q2KfY!xA^Z!xA%X!xA&X!xAB[!xAJ^!xAW!vv-X!ve+Y!vv3Y!vvA[!vv?!sh%Z!sy3Z!syA\!sy<!woM`Q2Kf]!wo^^!wo%\!wo&\!woB_!woJb!woWof\!va3]!vaA_!va=!sf%^!sfA`!sf:!wGMdQ2Kfa!wG^b!wG%`!wG&`!wGBc!wGJf!wGY`!vNAc!vN:fN!#S2PcfbQ2=faO1Q2>!s,%?!s,%@fa!#S2%g00kDS2vQ20fcg00lMS2w!tj&1KQ13O1g00m[S2xg00n:S2y!s8$nYS2zQ2AQ2=fbO1O2g0101S2{!s:/O7!vX$!t''11IS2|!t''bQ2x!s%$y!#`7$}Q!sw&>!sc%Q!sr&>!sr92US2~!sr-!se+?!se1?!se-g013aS30!sj$!#a\'!v\&1SQ2@!sS$6!sQ%52S31!sQ$!sH$!sD'4!sD%6AS32!sA23!sA%7dS33!wnNdfc!sh'<g019@S34!sL$!vg&!uz&!uB&!sQ'5!y~/!|YMiQ2Kff!|Y^g!|Y%e!|Y&e!|YBh!|YJk!|YW!x|$eQ!zp3!ym'!y%'=fd!y%/!s5&!yh/fQ!zW0!zJ-e!zJ1e!s`6!zE:!s`0?!s`/!z@%f!z@9e!z@&Q!z;%f!yx+e!z;&Q32!s<2!w$$!z1Pgff!sc'<Q!z+-e!z+%!s,$!u%$!sL'!z+1!ut+g!vV<f!vV1f!vV3g!vV<!s`0?!s`/!vV%g!vV9f!vV1g!v@+f!vV-!s<1!vVUhfg!sc'!vV0f!vV%!s,$!u%$!sL'5!}ZWmQ2Kfj!}Z^k!}Z%i!}Z&i!}ZBl!}ZJo!}Z\i!y><h!y>1h!y>3j!y><i!y>1i!y>3j!y>9i!y>1j!y$+i!y>-!s<1!y>Ukfj!sc'!y>0i!y>%!s,$!u%$!sL'5!|l7k!ur<j!ur1j!ur3k!ur9j!ur1k!u\+j!ur-!s<1!urUlfk!sc'!ur0j!ur%!s,$!u%$!sL'5!|0UqQ2Kfn!|0^o!|0%m!|0&m!|0Bp!|0Js!|0\m!xZ<l!xZ1l!xZ3n!xZ9m!xZ1n!xD+m!xZ-!s<1!xZUofn!sc'!xZ0m!xZ%!s,$?!s,%!sL%5!{L/!u6%o!u69n!u61o!tx+n!u6-!s<1!u6Upfo!sc'!u60n!u6%!s,$?!s,%!sL%5!zhSuQ2Kfr!zh^s!zh%q!zh&q!zhBt!zhJw!zhV!wv%q!wv9p!wv1r!w`+q!wv-!s<1!wvUsfr!sc'!wv0q!wv%!s,$?!s,%!sL%5!z+-!tf$s!tP+r!tf-!s<1!tfUtfs!sc'!tf0r!tf%!s,$?!s,%!sL%5!y\QyQ2Kfv!y\^w!y\%u!y\&u!y\Bx!y\J{!y\W!wN$u!w8+t!wN-v!s<+u!wNXwfv!sc'!wN0u!wN%!s,$?!s,%!sL%5!y4+2fw!tK+v!tKXxfw!sc'!tK0v!tK%!s,$?!s,%!sL%5!xqO}Q2Kfz!xq^{!xq%y!xq&y!xqB|!xqIp+01@!xtW2fy!w6+x!w6X{fz!u?&!w61y!w6%!s,$?!s,%!sL%5!xY&!t3O|f{Q2@fz!t33z!t3%!s,$?!s,%!sL%5!xALp+01BQ2Kf~!xD]!wE%!xG$}!xG&}!xGAp+01A!xJMD!xJW!w#O~f}Q2@f|!w#3}!w#%!s,$?!s,%!uR$O5g01:Y!t0C!$>e'ra!vN0,2HH!v6%1}g01<;S35p,1K!sK$O2S36Q35!s3$Q1aQ!$Ps%iO1S37O2S38O2O2S39!sg%Q35Q1Qp,1SO2S3:!s5$!$Kq/!$D8-!s+'2aO1S3;!$Bm0O1S3<O2S3=Q38O2S3>O2S3?!tv+=5S3@Q1Q!#X:'O2!t<%!#XK+28Q1b!$4],2S3AO2Q!u%'B!u%/!#NM'!sm,!#N^&!s[0C!s[1~!s[3~!tJ1C!tJ-D!sm-E!sm1!#d'%O2S3F!sp'!#d?,2S3G!sa+H!sa0!$Bx'2S3I!sa&!$WV;fO1S3JO1S3KO1S3LO1S3MO1S3NO2S3O!w/&PO2S3Q!t4/g01=QS3R!ye$!ud-!s8+Q1Ug01>]S3Sg01?=S3TQ2Ag01?]S3UQ2@!u}'!tv$VO1S3Wg01A>S3X!sD/S3YO2S3ZO2S3[!uh+\!tW/BaS3]!tW-@!tW$!s8'!#JC$g01ClS3^!t%1_O2S3`O2S3a!t%+bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3i!#5z%9Q3i!#4xOGQ2Kp+01D!#4{`!$??$p+01!$?B%!s1$!#5%DF!#5%L!$?KV!v-%1}Q3?Q3h!v7PK!v7&H!v7aI!v7+G!v7,G!v7EJ!v7MM!v7W!v-$1}Q3BQ3g!v7PO!v7&L!v7aM!v7+K!v7,K!v7EN!v7MQ!v7W!v-$1}Q3CQ3f!v7PS!v7&P!v7aQ!v7+O!v7,O!v7ER!v7MU!v7W!v-$1}Q3EQ3e!v7PW!v7&T!v7aU!v7+S!v7,S!v7EV!v7MY!v7W!v-$1}Q3HQ3d!v7P[!v7&X!v7aY!v7+W!v7,W!v7EZ!v7M]!v7W!v-$1}Q3QQ3c!v7P_!v7&\!v7a]!v7+[!v7,[!v7E^!v7Ma!v7W!v-$1}Q3\Q3b!v7Pc!v7&`!v7aa!v7+_!v7,_!v7Eb!v7Me!v7W\Q3bg01EKp!#JFc!#EP%D!#D6%Dp,1KO2O2g01Ff!t,j!sO'O2S3jQ35!s6'Q1K!$c'$3kO2S3l!tD$HE!tD^A!tD'g01IbQ!$sD%!uJ%S3m!u[$!s9$!#Lm,1!#Kz%nO1S3oO2S3pO2S3q!t\$K<!t\b3@!vs+g01LY!uSdg01N<S3rQ3m!uN's!uj$rp,1Sg01OTS3tO2S3u!s=%!#MZ+3AO2S3v!s='!#M&-S3w!s='!#Ld&3DO2S3x!s='!#L10y!s=&!#Ke&g01P^S3zO2S3{Q3r!#Jm,!#Ix$|O2S3}O2S3~O2S40O2S41O2S42O2S4!$6+%3sQ43!~GPl!~G&i!~Gaj!~G+h!~G,h!~GEk!~GMn!~GW!v-$1}Q3uQ42!v7O20!v7&m!v7an!v7+l!v7,l!v7Eo!v7L22!v7W!v-$1}Q3vQ41!v7P4!v7%21!v7`22!v7'20!v7+20!v7D23!v7M6!v7W!v-$1}Q3wQ40!v7P8!v7&5!v7a6!v7+4!v7,4!v7E7!v7M:!v7W!v-$1}Q3xQ3~!v7P<!v7&9!v7a:!v7+8!v7,8!v7E;!v7M>!v7W!v-$1}Q3yQ3}!v7P@!v7&=!v7a>!v7+<!v7,<!v7E?!v7MB!v7W!v-$1}Q3{Q3|!v7PD!v7&A!v7aB!v7+@!v7,@!v7EC!v7MF!v7W!v-$1Ng01QlS44p-0p-0Q2AQ2dg01RHS45O1g01S4S46Q!s3'TS47Q2Af1O2S48g01T2S49Q2A!sE$TPS4:g01U4S4;!s;'U_S4<g01V>S4=Q4=g01V^S4>g01W>S4?Q!sQ&Q4<Q!sG$Q!sB%bS4@!sB:XFS4A!sB7f3O6S4Bg01XjS4C!se:YNS4D!#bt$Z9S4E!s1&\S4FQ2AQ13O2S4Gg01[?S4HQ2AQ3<O2S4IO3S4Jg01[bS4KQ!sA%1kO2S4LO4g01\IS4MO7O7Q!u19Q!u+:4O6S4NQ!u#9Q!tz$Q4JQ4Kg01\iS4O!s7$!tM%bO2S4PQ10Q3nO1O3S4QO4Q4MO7S4R!tZ$2sQ4=O1Q4RO8g01]L!t4,>O2S4Sg01]nf0f2g01^`S4TQ2[g01_:S4UO2S4VQ1H!s9&Zf0f2O2Q4UO3dg01`!vP%Qf1O3O4S4Wi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zX$7i284__p!s4%8i294__p!zt%9!z_+g01`eS4XQ1}f1!#in$f0!wh&Y!wU$O2Q1}f2Q35Q4YQ3p!{k%!sQ&1!sQ$!s<$!|?-7!s+$8!s+$9f0!sR$!%B?~11!se4o!#pw,4Z!#q22!s$SS4[p,1SO2Q3:p,1SfGO4i2:7__arith!wD$:i2;;liafast_de!wh%;Q35Q3=!v?$Q1NQ!~y1!~g$Q!~o&Q48Q!~[&Q4:!zz9!~=8!|,<B!{jBE!s+$G!{b&3NO2S4\O3S4]Q4KQ4L!{`&!}7>!|tC!so%!|Q,^!|Q1^O8Q4SQ4W!{F%!{:%!{1%!{%%!zy%!zq2Q!zl4!u0$_!zl4_!w=$S4`!zo1!sT$a!zrF4[!#t-,Q3I!s4+f4O!t{%:!xS-O!xS9!xV4g01a?S4b!u@$7Q2Af2O2S4cf!s@$]S4d!vm$O4S4e!y#rN!y#Ig01b;S4f!s4$!#4A$!%M\%2S4g!yE&2:O2O3O3S4h!yDK!#7U85O6S4i!thBh!y_2j!y_1j!y_Ci2<4__x!#5T$<!ym9!yp+!yB'0Q28f1!u`%2S4k!yw-3!y6$k!#5e428f2!sX&!yx9<!y~8!#{i+Q3F!%2l+!s>+f9O5!z04G!t0%+02B!%AdCp+02!%/Y$g01b^S4lp+02FO!%2P$1d<S4mQ20!s;$p,1SQ3t!#C$$!s=,!#Y+/!sB4|!sB>!#Y6,!sB4!#Y;,!sB3!#~#'3z!sB%!wk%35!#YA+!#Aq$n!wE&2!s5%oQ3[O2S4pQ3@Q1Q!|n%qg01ePS4r!t,&Kf4f3O4!wf%S4s!wo+000i2=4len'!wk$=i2>2P!s2%>!vL%fcS4t!tu,!%SW&DO2S4u!s6$!w:$O2S4v!u0$g01h:S4w!w:,!uB-]!uB0x!y$$oQ3aO2S4yQ!th1!t`%!tZ/i]S4z!wf53!vj$z!w'5!s?0!#]%/3!vM%Q3`O2S4{!sK&G!$#d,3`!#G>&!#G80!s$/!#J4OL!#J4%I!#J4`J!#J4'H!#J4+H!#J4DK!#J4L!%4zV!|r%!%4J%!{>+I!|m9I!|m>I!|m>I!|m>I!|m>I!|m;4nQ4pQ4qQ!|9+N!|91|!zO>Q!{~+IQ4uQ!{e&Q!{`%I!{`/4xQ4yQ!ssBz!v853!s?0!{?9I!{?3!{4+J!{4S!vQ/J!x$9J!x$>J!x$>J!x$>J!x$>J!x$MO!x$1}!x$HJ!x$5J!x$6}!x$EJ!x$;J!x$;J!x$<K!x$P!#44OP!#44%M!#44`N!#44'L!#44+L!#44DO!#44L!%;LV!yN+L!z}9M!z}>M!z}>M!z}>M!z}>M!z}MR!z}1~!z}HM!z}5M!z}6~!z}EM!z};M!z};M!z}<N!z}Q!vO/N!wg>N!wg>N!wg>N!wg>N!wgMS!wg050!wgHN!wg5N!wg5!ssBz!v853!s?0!wg9N!wg<O!wgN!#3dOT!#3d%Q!#3d`R!#3d'P!#3d+P!#3dDS!#3dLV!#3d^P!zd>Q!zd>Q!zd>Q!zd>Q!zdMV!zd11!zdHQ!zd5Q!zd61!zdEQ!zd;Q!zd;Q!zd<R!zdO!vM/R!wI>R!wI>R!wI>R!wIMW!wI12!wIHR!wI5R!wI62!wIER!wI;R!wI;R!wI<S!wIL!#3,OX!#3,%U!#3,`V!#3,'T!#3,+T!#3,DW!#3,LZ!#3,^T!zF>U!zF>U!zF>U!zFMZ!zF13!zFHU!zF5U!zF63!zFEU!zF;U!zF;U!zF<V!zFM!vK/V!w'>V!w'>V!w'M[!w'14!w'HV!w'5V!w'64!w'EV!w';V!w';V!w'<W!w'J!~IP\!~I&Y!~IaZ!~I+X!~I,X!~IE[!~IM^!~I_X!z$>Y!z$>Y!z$M^!z$15!z$HY!z$5Y!z$65!z$EY!z$;Y!z$;Y!z$<Z!z$K!vI/Z!ve>Z!veM_!ve16!veHZ!ve5Z!ve66!veEZ!ve;Z!ve;Z!ve<[!veH!}eP`!}e&]!}ea^!}e+\!}e,\!}eE_!}eMb!}e_\!yb>]!ybMb!yb17!ybH]!yb5]!yb67!ybE]!yb;]!yb;]!yb<^!ybI!vG/^!vGMc!vG18!vGH^!vG5^!vG68!vGE^!vG;^!vG;^!vG<_!vGF!}%Pd!}%&a!}%ab!}%+`!}%,`!}%Ec!}%Mf!}%_`!yDMf!yD19!yDHa!yD5a!yD69!yDEa!yD;a!yD;a!yD<b!yDFg01k8!sS$!xT++02ap+02IO5g01lYS5:!#3y&!$|3-9!%@L$x!s%4}O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@!u>+!t,$m!t9$c!tK/bp+02JO5Q!tF+cQ1{Q5@g01o>!sH$!sc%20_p+02d!sc/cp+02K!sc/d!u'+xO2S5AQ5<g022;!sT$!so&3[!sS&e!y?+!{S&1S!{4&dO1p+01cO7!t%,eQ1\!tf$24j!sM,!sz&6IS5Bp!$Y%\HQ2y!%X>'1NQ44g027gS5Cg028RS5D!sG-!$yx%Q!%Xw&O2S5Eg028jS5Fg029OS5GQ2AQ5DQ3SQ3@g029nS5!t3$1QQ4TQ2A!}d$S5I!tD,!%Yl%!sD&!t%,JO<!$5l4!$/u$!$/p+!$,>?H!t>,Kg02:PS5L!s<'!t6,M!$,^%!$,J:Q5Ef0!$'5$O4i2?7!$7}%!s9$?!vT%Q5CQ5D!%\$+xQ5@O1S5N!vR&!uZ&1K!&RH$5OO2S5PQ5FQ!vP1Q5H!v745JQ5NQ5O!v@&!sb%Q!v;c5MQ!v'+!sy%R!u~DP!u~,!us%O@g02;7S5Sg02<DS5Tg02<`S5U!#4B$O2S5VQ2yg02=@p,1K!z]%!zB%!zb-O6S5Wg02>YS5X!#4}%1QQ1QO4S5YO4S5ZQ5TQ5V!v;+5WQ!s?%[O2Q!{ie5=!x61yQ5=!{U+3kO2S5\!wt:!{A$5IQ5=Q3k!wj&!sX%]!wjdK!wj,!sy%^!wjD\!wj3!uO05=Q!zR'3k!xf&_!uO9!uF%5]!z;&!z0f^Q5LQ!y}F_!u93S5`O@Q5SQ!xu+5=!xp,a!xpi>!xp4>!#5G/WO1S5bO2S5c!xxC>Q5b!}d'!sX$d!xxo!sy%e!veDc!xxA>!xx+5b!xx&f!xx:!uF$5d!xxme!xxJf!xx5g!xx3>!xx,h!xxf!#3f&=!#8#7!~t+!#7B%!}L%i!#7oL!|c&!#7dh!~mFi!xs4!|Z+[Q!|Ih!v8'>!vO9>!vO1!z{%j!vOM!z:&!vOj!|DEj!vO5g!vO,!yxf5=!vJ3!s8$!#7;+!v@$k!#7;B!v6k^!v6Jk!v6=a!v6$p+02j!#O;Smp+02lp+02k!#O#$!&[DD!s],!&[JTp+02n!sg$Q2=!sj%1Q2>!s0+?!s0+@!s0&!&U&0!sE+!&U,8!sE+!&U05!sB+!&[e3!#SRM33!#SR$30!#SR_31!#SR'o!#SR+o!#SRC32!#SRK35!#SRU!xkIo!x4$!xkX31!v[&=!ug'!xk%o!xk+o!xk+o!xk7o!xkAo!xk>oO!&aRe!wK$!u?$!u:%30!u:'!s0%?!s0+@!s0&!u:4!sE%!u:<!sE%!u:9!sB%!&amYp+037!z}&4!z}a5!z}'33!z}+33!z}E6!z}M9!z}V!x7S4!u8&!x7$2!x7+2!x7+2!x7+2!x7'2v!#Un$34!#Zc+1!&-79!v4&!%r^+!s8,!%{k,!ss&!%|P8!si4>!si>!%t18!si4?!si230!si+!#Xg9!sT$!%m5+!sR$!sI$!sE-!y_$!|&%!sB4!xd$!%\FNp+035!uL&!sl+!%\O-!s:&!v-,!uM,!sX-!&-v3!}=/4!}=A4!}=>4!}=b;!}=&8!}=a9!}=+7!}=,7!}=E:!}=M=!}=S!sP%f0!zW,6!|7I5!|745!{L67!|7?6!|746!si9!|7=6!|746!|767!|7<6!|747!{s/6!|71!sB4!|7X8!uL&!sl+!|736!|7+6!|7+6!|7+6O!&8/:!t'$!w7?7!w747!w768!w7?7!w747!w768!w7<7!w748!vs/7!w71!sB4!w7X9!uL&!sl+!w737!w7+7!w7+7!w7+7O!&2P3!#4F-8!#4F@8!#4F=8!#4Fa?!#4F%<!#4F`=!#4F';!#4F+;!#4FD>!#4FLA!#4Fd:!{@?9!{@49!{@6;!{@?:!{@4:!{@6;!{@<:!{@4;!z|/:!{@1!sB4!{@X<!uL&!sl+!{@3:!{@+:!{@+:!{@+:O!&:j8!t%$!vJ?;!vJ4;!vJ6<!vJ<;!vJ4<!v-/;!vJ1!sB4!vJX=!uL&!sl+!vJ3;!vJ+;!vJ+;!vJ+;O!&5f1!~b/<!~bA<!~b><!~bbC!~b&@!~baA!~b+?!~b,?!~bEB!~bME!~be>!zS?=!zS4=!zS6?!zS<>!zS4?!z7/>!zS1!sB4!zSX!w,%!sl-!zS3>!zS+>!zS+>!zS+>O!&=;6!t#$!u]<?!u]4@!uA/?!u]1!sB4!u]XA!ta%!sl,!u]3?!u]+?!u]+?!u]+?O!&8j/!}0/@!}0A@!}0>@!}0b!%w&%3!%w&`3!%w&'3!%w&+3!%w&D3!%w&L3I!}0\!yf+B!yf<A!yf4C!yJ/B!yf1!sB4!yfXD!vM&!sl+!yf3B!yf+B!yf+B!yf+BO!&?R4!s}%!tk-C!u/1!sB4!u/XE!sq$!sl-!u/3C!u/+C!u/+C!u/+CO!&;K,!{m/D!{mAD!{m>D!{mb!%|`%3!%|``3!%|`'3!%|`+3!%|`D3!%|`L3M!{m]!y8'F!xt/E!y81G!sB/F!y8[H!uy&!sl+!y83F!y8+F!y8+F!y8+F!y8/!tf%H!tf/G!tf[!v`$H!sl-!tf3G!tf+G!tf+G!tf+GO!&=h'!zv/H!zvAH!zv>H!zvb!&%G%3!&%G`3!&%G'3!&%G+3!&%GD3!&%GL3Q!zv]!xo$J!xo/I!xo[L!uZ&!sl$J!xo6J!xo+J!xo+J!xo+JO!&CYW!w%$!wm&!vy'!tH4K!tH+K!tH+K!tH+KO1O5!z73L!z7AL!z7>L!z7b!&,G%3!&,G`3!&,G'3!&,G+3!&,GD3!&,GL3U!z7]!xQROp+03N!u;&M!xQ6N!xQ+N!xQ+N!xQ+N!xQ2!#c-,OO1O2!$HF'!sF0>!sF,!xy9!#J{,!sM&C!sM2g02?9S5lQ!&=g$!sO&1Q3_!so/1UQ3SQ3!$:J$U!sO/O2O1S5mQ!&?Q$!s<'S5nO2!$Io$1!%{Y&!s9%5Q3WQ5m!wJ/!{@3P!{@AP!{@>P!{@b!&2P%3!&2P`3!&2P'3!&2P+3!&2PD3!&2PL3Y!{@\!yx5Q!yxBR!yxIR!yx9Q!ys/R!ysKR!ys,o!ys,!s<$S5p!ys5p!ys,o!ys:!uH-S!uHIS!uHFS!uHKS!uH,q!uH,!'kV$5r!uH5r!uH,qO!|;<T!|;AT!|;>T!|;b!&8T%3!&8T`3!&8T'3!&8T+3!&8TD!vL'!|;G]!|;i!yQ$U!yQIV!yQFV!yQKV!yQ,s!yQ,!s<$S5t!yQ5t!yQ,s!{q>?!w0&!twDW!twKW!tw,u!tw,!s<$S5v!tw5v!tw,u!{H;X!{HAX!{H>X!{Hb!&=e%3!&=e`3!&=e'3!&=e+3!&=eD3!&=eL3a!{Hi!y$$Y!y$FZ!y$KZ!y$,w!y$,!s<$S5x!y$5x!y$,w!y$2!tN/[!tNK[!tN,y!tN,!s<$S5z!tN5z!tN,y!zN9\!zNA\!zN>\!zNb!&A|%3!&A|`3!&A|'3!&A|+3!&A|D3!&A|L3e!zN_!xW/]!xWK^!xW,{!xW,!s<$S5|!xW5|!xW,{!xW3!t/8_!t/,}!t/,!s<$S5~!t/5~!t/,}!y^7`!y^A`!y^>`!y^bg!y^&d!y^ae!y^+c!y^,c!y^Ef!y^Mi!#5-a!x88a!x8'!x5,!s9&!x22!sE+b!sE'!x>$!sx5!sF&!s&$2!sf6c!sfBc!sf,!y=3d!y=Ad!y=>d!y=bk!y=&h!y=ai!y=+g!y=,g!y=Ej!y=Mm!#U>\!wo1e!woBf!wo=g!woAg!wo>g!wo5!x-$!+3P:!vt$O5!u#$Q1}!$rZ'3jQ1UQ1qQ1KQ3LO1S60O2S61Q5@!s?$`!&o#3:O1S62O2S63Q1dO2S64!&/l$65!#W6$!t%71;O1S66O2S67Q5@Q63!sR>!&&/$!#LU$68O1S69O2S6:!tb/p!&tr0v!sS%;O1O2S6<!tg&=!tg&>!t;AyO1S6?O1S6@O2S6A!to$<!toC2!#7n$6BO1S6CO2S6DQ5@Q5A!s_;[O2S6E!u;,5A!tu&F!tu&G!v2D!&,}$WO1S6HO1S6I!tQ%JO1S6KO2S6L!w~:xO2S6M!t>&N!t>&O!t>:3NO2S6P!u}$M!tbGg!tU%QO1S6RO1S6SO2S6TQ5@!&V5'!uPI8!|:$!s$$S6UO2S6V!uG-{!u6&W!u6&X!${e,!sy2!yM%YO1S6ZO2S6[!sm$!v,&!$>I0!s$'!to0kQ!{i%!{:4kQ!{#:kQ!z_%!z'4kQ!yh:kQ!yH:kQ!y=%!y#4kQ!xO%!x$4kQ!wu:kQ!wM?kQ!v~%!vh1kQ!vME!#8cN41!#8c%n!#8c`o!#8c'm!#8c+m!#8cC40!#8cK43!$T@U!vV+m!yJ;n!yJ;n!yJ;n!yJ;n!yJ;n!yJ;n!yJ;n!yJ;n!yJ@n!yJ8n!yJG!sm/o!v2;o!v2;o!v2;o!v2;o!v2;o!v2;o!v2;o!v2@o!v28o!v2D!|TP5!|T%42!|T`43!|T'41!|T+41!|TE4!|TM7!|T^41!y/:42!y/:42!y/:42!y/:42!y/:42!y/:42!y/:42!y/?42!y/742!y/E!sk/3!uo;3!uo;3!uo;3!uo;3!uo;3!uo;3!uo@3!uo83!uoB!{vP9!{v&6!{va7!{v+5!{v,5!{vE8!{vM;!{v_5!xl;6!xl;6!xl;6!xl;6!xl;6!xl;6!xl@6!xl86!xlC!si/7!uT;7!uT;7!uT;7!uT;7!uT;7!uT@7!uT87!uT@!{@P=!{@&:!{@a;!{@+9!{@,9!{@E<!{@M?!{@_9!xQ;:!xQ;:!xQ;:!xQ;:!xQ;:!xQ@:!xQ8:!xQA!sg/;!u9;;!u9;;!u9;;!u9;;!u9@;!u98;!u9>!zbPA!zb&>!zba?!zb+=!zb,=!zbE@!zbMC!zb_=!x6;>!x6;>!x6;>!x6;>!x6@>!x68>!x6?!se/?!tv;?!tv;?!tv;?!tv@?!tv8?!tv<!z+PE!z+&B!z+aC!z++A!z+,A!z+ED!z+MG!z+_A!ws;B!ws;B!ws;B!ws@B!ws8B!ws=!sc/C!t[;C!t[;C!t[@C!t[8C!t[:!yNPI!yN&F!yNaG!yN+E!yN,E!yNEH!yNMK!yN_E!wX;F!wX;F!wX@F!wX8F!wX;!sa/G!t@;G!t@@G!t@8G!t@8!xpPM!xp&J!xpaK!xp+I!xp,I!xpEL!xpMO!xp_I!w=;J!w=@J!w=8J!w=9!s_/K!s}@K!s}8K!s}6!x:PQ!x:&N!x:aO!x:+M!x:,M!x:EP!x:MS!x:_M!vz@N!vz8N!vz7!s]/O!s]8O!s]4!wWPU!wW&R!wWaS!wW+Q!wW,Q!wWET!wWMW!wW_Q!vZ8R!vZ4!vp%!tq&!uO$!vC$!tt%!s^+TQ1UQ4u!#ob0h!#o]+\O2S6]!%jm$@MS6^Q1<!u<&V!,%I,3O!,%I%6_!u8$5!t3>6!$FC$6`O2S6a!uA$!s|7x!sw&b!swD!#qh'3JO1S6c!u4,dO2S6e!t1;5O!t1&f!t1D3M!sw%gO2S6h!u&<T!sw&i!u&M!#v9$j!u&,kO2S6l!t1<w!t1&m!w-EJ!sw%nO2S6o!sw52^!ttJ!,;h+S6pO2S6q!tl<t!tl&r!t%E!$;I$6sO2S6t!tl6`!tlG!'r6&S6uO2S6v!sn6!yVE6B!si%wO2S6x!si6c!x=Ks!vG,yO2S6z!vG<K!vt$!vL&{!tqE?!s|%|O2S6}!s|>6I!s|+~!s|&!sy;;O1S70O1S71O2S72!s|?j!s|'7!%NE$!#p_5O!#ACRZ!#7V%W!#7V`X!#7V'V!#7V+V!#7VDY!#7VL\!#7V^VQ6]!vy3XQ!#5~7WQ!#5f4YQ!#5X7WQ!#5-4YQ!#4x7WQ!#4`4YQ!#4R7WQ!#4$4YQ!#3r7WQ!#3Z4Y!#3Z8WQ!#384YQ!#3&7WQ!~j5Y!~j9WQ!~M5Y!~M9WQ!~55Y!~59WQ!}k5YQ!}X8WQ!}@5YQ!},5WQ!|j5YQ!|WB!t7/X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,6X!y,6Z!y,@!#6\O^!#6\%[!#6\`\!#6\'Z!#6\+Z!#6\D]!#6\L`!#6\^Z!|&6\!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&9[!|&6]!|&6[!|&6]!|&A!t5/\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX6\!xX6^!xX>!#5ZOb!#5Z%_!#5Z``!#5Z'^!#5Z+^!#5ZDa!#5ZLd!#5Z^^!{U6`!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U9_!{U6a!{U6_!{U6a!{U?!t3/`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'6`!x'6b!x'<!#4XOf!#4X%c!#4X`d!#4X'b!#4X+b!#4XDe!#4XLh!#4X^b!{$6d!{$9c!{$6e!{$9c!{$6e!{$9c!{$6e!{$9c!{$6e!{$9c!{$6e!{$9c!{$6e!{$9c!{$6e!{$9c!{$6e!{$6c!{$6e!{$=!t1/d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV6d!wV6f!wV:!#3VOj!#3V%g!#3V`h!#3V'f!#3V+f!#3VDi!#3VLl!#3V^f!zS6h!zS9g!zS6i!zS9g!zS6i!zS9g!zS6i!zS9g!zS6i!zS9g!zS6i!zS9g!zS6i!zS9g!zS6i!zS6g!zS6i!zS;!t//h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%6h!w%6j!w%8!~TPn!~T&k!~Tal!~T+j!~T,j!~TEm!~TL50!~T_j!y~6l!y~9k!y~6m!y~9k!y~6m!y~9k!y~6m!y~9k!y~6m!y~9k!y~6m!y~9k!y~6m!y~6k!y~6m!y~9!t,/l!vT6n!vT9l!vT6n!vT9l!vT6n!vT9l!vT6n!vT9l!vT6n!vT9l!vT6n!vT6l!vT6n!vT6!}RO52!}R&o!}R`50!}R+n!}R,n!}RD51!}RM4!}R_n!yQ550!yQ9o!yQ551!yQ9o!yQ551!yQ9o!yQ551!yQ9o!yQ551!yQ9o!yQ551!yQ6o!yQ551!yQ7!t'-50!v#62!v#850!v#62!v#850!v#62!v#850!v#62!v#850!v#62!v#550!v#62!v#4!|PP6!|P%53!|Pa4!|P'52!|P+52!|PE5!|PM8!|P^52!x|64!x|93!x|65!x|93!x|65!x|93!x|65!x|93!x|65!x|63!x|65!x|5!t%/4!uR66!uR94!uR66!uR94!uR66!uR94!uR66!uR64!uR66!uR2!{NP:!{N&7!{Na8!{N+6!{N,6!{NE9!{NM<!{N_6!xO68!xO97!xO69!xO97!xO69!xO97!xO69!xO67!xO69!xO3!t#/8!t}6:!t}98!t}6:!t}98!t}6:!t}68!t}6:!t}0!zLP>!zL&;!zLa<!zL+:!zL,:!zLE=!zLM@!zL_:!wz6<!wz9;!wz6=!wz9;!wz6=!wz6;!wz6=!wz1!s}/<!tP6>!tP9<!tP6>!tP6<!tP6>!tP-!yJPB!yJ&?!yJa@!yJ+>!yJ,>!yJEA!yJMD!yJ_>!wM6@!wM9?!wM6A!wM6?!wM6A!wM/!s{/@!s{6B!s{6@!s{6B!s{+!xHPF!xH&C!xHaD!xH+B!xH,B!xHEE!xHMH!xH_B!vx6D!vx6C!vx6E!vx+!sp%!v:SE!t;$!t+$!u~%!&qZG!s]&!&qZW5F!u-%2=!sj%!%|V%!s0%?!s0+@!s0&!&oF35!&92@5!&92=5!&925!#3sQ!&94%5!&94`5!&94'5!&94+5!&94D5!&94L5!,6nV!xkIGp+05F!xkY!|<%!xk&!&7%'5!&7%'5!&7%'5G!xk7G!xkAG!xk>G!xk8!u:VJ!u?$!u:&H!u:+H!u:+H!u:+H!u:7!&9;@5!&9;=5!&9;a5!&9;%5!&9;`5!&9;'5!&9;+5!&9;D5!&9;L5!,;\V!x7SL!u8&!x7$!&8]'5!&8]'5!&8]'5J!x77K!x7AK!x7>K!x75f1!u7TN!wS$!u7&L!u7+L!u7+L!u7+L!&yX25N!&pGG5MO1O!&pG/!s8%!&c105N!&ct=!si1>!si>!&X{;!si1?!si2!&O\&5!+4<+!vR&!&O\&!sT$!&O\/5N!sI$!sE-!{p$32!sB8!xJ$!&8sQ5O!uL&!sl+!&8s15M!wx+M!wx+M!wx+M!%:g^5!+3P%5!+3P`5!+3P'5!+3P+5!+3PD5!+3PL5!-NWW!yK'P!{'IO!{'4O!z@6Q!{'?P!{'4P!si9!{'=P!{'4P!{'6Q!{'<P!{'4Q!zg/P!{'1!sB4!{'XR!uL&!sl+!{'3P!{'+P!{'+P!{'+P!%=A6!vL+R!w7?Q!w74Q!w76R!w7?Q!w74Q!w76R!w7<Q!w74R!vs/Q!w71!sB4!w7XS!uL&!sl+!w73Q!w7+Q!w7+Q!w7+Q!%??\5!+3]%5!+3]`5!+3]'5!+3]+5!+3]D5!+3]L5Z!#3:^T!z4?S!z44S!z46U!z4?T!z44T!z46U!z4<T!z44U!yp/T!z41!sB4!z4XV!uL&!sl+!z43T!z4+T!z4+T!z4+T!%A=4!vJ+V!vJ?U!vJ4U!vJ6V!vJ<U!vJ4V!v-/U!vJ1!sB4!vJXW!uL&!sl+!vJ3U!vJ+U!vJ+U!vJ+U!%BiZ5!+2j%5!+2j`5!+2j'5!+2j+5!+2jD5!+2jL5^!}V_X!yG?W!yG4W!yG6Y!yG<X!yG4Y!y'/X!yG1!sB4!yGXZ!w{&!sl+!yG3X!yG+X!yG+X!yG+X!%D=2!u]+Z!u]<Y!u]4Z!uA/Y!u]1!sB4!u]X[!ta%!sl,!u]3Y!u]+Y!u]+Y!u]+Y!%E?X5!+1%%5!+1%`5!+1%'5!+1%+5!+1%D5!+1%L5!+1%V!xZ+\!xZ<[!xZ4]!x>/\!xZ1!sB4!xZX^!w8&!sl+!xZ3\!xZ+\!xZ+\!xZ+\!%FA0!u/+^!tk/]!u/1!sB4!u/X_!sq$!sl-!u/3]!u/+]!u/+]!u/+]!%G0V5!+-a%5!+-a`5!+-a'5!+-a+5!+-aD5!+-aL5!+-aV!x++`!wh/_!x+1a!sB/`!x+[b!vd&!sl+!x+3`!x++`!x++`!x++`!%Gw-!tf%b!tf/a!tf[c!sq$!sl-!tf3a!tf+a!tf+a!tf+a!%H`T5h!yj&e!yjaf!yj+d!yj,d!yjEg!yjMj!yjW!wc$d!wc/c!wc[f!vE&!uQ'!wc4d!wc+d!wc+d!wc+d!%II+!tHSg!tM$!sn&e!tH6e!tH+e!tH+e!tH+e!%J4R5!,_v%5!,_v`5!,_v'5!,_v+5!,_vD5!,_vL5!,_vW!wERi!u8&!u5$g!wE$1}g041BS74!sG$O1Q1}!s{&!s6+Q2ng03eYS75!t2A!v7,O8!vU$!sj%!uz%o!wN%!,gM%!-pV2!vL$!-~O@!y@1i!y@+i!y@+i!y@+i!y@S6!,c#%5!,c#`5!,c#'5!,c#+5!,c#D5!,c#L6!,c#S!sP%f0Q!xS%k!xS2l!xS'Q!xNJk!xN'm!se%!xN-l!xN?n!/'wB!tb,m!tbSl!tb'n!se%!tb-m!tb?o!/$S>!z01m!z0+m!z0+m!z0+m!z0T!,fx%6!,fx`62!z0'6!,fx+6!,fxD6!,fxL66!z0[!x?,o!x?So!x?&61!uF%!x?,60!x?>!|+$!/,l?!tPK60!tP'2!tU$!tP/1!tP?3!/&`<!yg061!yg'!s0%?!s0+@!s0&!ygR!,jP%6!,jP`6!,jP'6!,jP+6!,jPD6!,jPL6:!#4q[!x,M2!x,'4p!{T-!x,$4!x,?6!//gA!w$%!sg>7!//h:!xl15!xl+5!xl+5!xl+5!xlT!,m,%6!,m,`6!,m,'6!,m,+6!,m,D6!,m,L6>!xl]!wD$7!wD?:!wDI8!wD+8!wD+8!wD+8O1O5g042`!v[C!%j6$!+4&:>!+>B3@O!+>B&1xO2S76!+>BB@Q1x!+Nk&!sX$7!+>Mh!+NV%!sy$8!+4=B76!+KQ3>Q2o!v5%g0356S79Q2A!t,$!+>f%g044>p!+KK>!+?,$7:O3g033OS7;!si&7:O!}f$=Q1!&gr$!#[/%!$=@$f0O2S7<!vg%7<Q3OO2O2S7=f4f1!0+]%2O2i2@2Hx!yY$@!s+$!sw$7=!yD0=!yD1!sQ$1123g02A7S7>g02AXS7?g02BfS7@!#U/$6<g02D2S7!sj$?g02E<!u1$]Q2Ap,1S!s0%Q1q!s9'!y=%!s='!uE'2!,\\%!/lf&7Bg02EYS7CO3S7Dg02FfS7Eg02GoS7FO4S7GO3S7Hg02I9S7Ig02JGS7Jg02KUS7Kg02LcS7LQ2x!s%o5NO1S7MO1S7!s0$OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gg02N1S7hQ1[O1O2S7iQ1cO2S7jQ1k!t{$yO1Q7hQ1QO1O4S7kQ2]Q7?Q7IQ7LQ!sv%lQ66Q5@Q7KQ7gQ7hQ62!ss%mO4S7n!sX-lQ60!sP'JQ7m!t;$!t,$kO1S7oO2S7pO4S7q!s[1C!s['LQ!u>%r!s[$x!t5%sO4S7t!sX01[!t5-s!t5&!t,$uO4S7v!sS%g02O?Q4Ug045P!u\'!ud/w!sN'46Bg02eRS7x!u<&71O3S7yQ7xQ7gQ1[Q6KO3S7zO2S7{!u41Z!tZ$gO4S7|Q2dQ7?O!sc$}O3S7~O3S80O3S81O3S82O3S83O3S84g02Q?!|-'!{J,3NQ1\p+03L!,et'!|9$!,kFT!,c_9!+O-A4KQ4G!,cA&85Q4BO7S86!,cE'85!,i~HS87!u1&!#4B%Qf0O2S88f1O2S89!s:&!s3$:!#9o,!,iQ%S8;f0Q3!/zM+p+04SO3!#6T$!s+$;!#8{%!+Qpf\!#7xB!+Ya%NO2!#8$&!+E=%!tR&!whX^!,g;+!,nXE!,xI$PQ10Q6QO1O3!,i;&!wVB!s]$`Q35Q4a!-A-+!si$!#>j'!wA%f0!w5/3kO2!w57!uaA!z4V4G!uV$!,r@01[O2S8<O3S8=!zM+!soB8=!x;$]!,lL,!v7C!z[$f0!,j`$!tB%?O2S8@Q3@Q8?Q4_!vC&!v=1O1S8A!v;/O:Q2DQ46!/ri$8BQ8BQ1}Q1HQ1?Q8BO1S8Cg02R[S8D!~S&=!0=b&2SaS8EQ!#;d$@Q7DQ7EQ7FO4S8FQ7jO2!,l:$!$9P'O4g02TkS8GQ8B!|d%HO!$Ce%g02UMS8If0O1Q8EQ8F!#5G'2O3O2i2A2bs!uv$AO2eQ!#=9+Q7GQ7kO4eQ7>Q7?Q7HQ7nQ83g047PS8J!sN+!&`2&Q63p+02;g03RAS8KQ2AQ63!vs$!x0$63f0O3i2B1z!t>$B!yWI!y@@!y:162O2S8LO3S8Mg031@S8NQ8!+jOB!xk-!z$%Uf0!sq&OQ8OO3!x\%Q!xO1g02iaS8PQ63!|S&28Q1xQ3S!+jj$8QO!si$RO2g048dS8SQ63Q8R!#3$_!|\985!#37R1iO1O3S8T!|Y+UO7S8V!#4/+!#8|[!w6-!}R@!+l?$!tb+!~8$W!}`+!#4sF1}Q88Q!,{s%8O2S8XO2S8Y!#9X'!,u+$!x9%Z!#Fn$8Z!wt&66O2S8[!#5I@4SO2S8\!~703O6O8Q2DQ!~3/8CQ!}~3!||'lO2S8]!t>$O1Q5@O4Q!}U,Q!}P1m!}K%!}E<n!}E1qQ82Q!}@/!&sz%Q65p+02?Q!};&5!{C,65f0O3!}6&!#M,$65O2Q8PQ65Q8RO2Q8S!s1%g02i@S8^!{H$xO2S8_!#Ir%2AQ1xQ1QO3S8`O1S8a!~A+Q1U!{o&1`!s_,b!t0&!s6'c!#Qv+S8dg02jAS8e!sF,f!+i?&!s4$g!x?,8c!x5&c!sB$!x&'S8hg02jhS8i!sk,j!sk$!tv$2S8k!sk$!s7$!sk%5!sk$Q!sk/lg02kOS8m!sk,nQ8`!wq'b!ui$!sS'og02l5S8p!sS,q!sS-cQ63!sS,rQ8b!s=&2Af5Q4Tg02l[S8sg02mAS8t!ue'O2Q8geS8uO1S8v!{J'@f0!sD&S8w!#D7'!-',,!s%/]Q45g02\CS8xg02\oS8y!#8Y$]XS8zQ2AQ7OO2S8{Q!s?$Q!s:&NO2S8|!s:02}O2S8}g02oJ!si$30!#7x$xO2!sI'yO2S8~O3S90O3S91O3O3g02^AS92O2S93!t`%Q8x!t=1PO2S94Q!tj'mbS95!s1%nK!s-&l!+{<&96Q8|O3S97!sj1MO2S98!s:05>O2S99Q!t\%:!#P%$Q!tY%;!tY&!s/,3!s/4!sJF!u@+!u5'Q!tf25?O2S9<!tR$!tM-=!so'=!t%^NO2S9>!s:1@O2S9?!sW'9!sC1=O2S9@!tZ+!t`-!tBE!t7+9@!s{1;O2S9A!s{&S9B!s|593!#;#&!tF/!s$7!#;G+!-2v$!s+57!|D$O2S9Cf6!#IG&O4!s23!sS-3O2S9D!sG/O4f!t08!sF%f6!s_&6O2S9E!t&22!t&04O2S9F!t&1O4S9G!#NA}FQ2AQ2!{q$H!#=J&9I!saA9HQ5LQ!#]4'O7S9J!#=w+!tq:!s=8g030\S9K!u5U78Q8NQ5K!tR'6S9L!#LTI!#Cb$!-7%$9O2S9MQ8LO3Q8N!sB'f!t0&4GO3Q9HO3S9N!#Ls+!u`C?!uDU!tb/2VO2S9OQ4IO3S9PQ4KQ9!#A1H!sl%9MQ4\O3S9Q!sa$O!#Kk+!u/{g02^mS9R!vv-LO2S9S!s4'1!#6m'TO3S9UQ!s-%V!uRN!uD&U!uD~AQ!t`&O!t`IP!t`2S9W!tcD!uYE!-<~+9X!suaP!su2Y!su`!#S4%pO2S9ZQ5LQ9!#IZ'9[!t$D@!t?[4[O2S9\!w10!unBS!un2]!yCF!#6?[!z}+S9^!-Bk:8O6S9_!tT~!zq,S9`!tT;9O6S9a!tT/!#9+\!#R}'LO3S9b!tK+c!waBbQ5LQ!#NL/!s$3S9dO8!#a0G<i2C4__x!#K;$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__x!sd%F!#an$!s+$9!#Fk;!#b''5O2S9eQ3@f5!#GP&9fQ8`g031gS9g!#HX%9h!#U<+6Q62O2!#Kx'f2O2f7O2S9!0Zp'Q4X!t,$Uf5!-Um$9jf6O!-Fo&6!#a6$!$CG$!sP'Q1nf5!#>a$kf4!sx%!sV&7!'L|$9lQ9k!sZ46!u8%mf5!sZ3!tF$nQ9m!sZ$!s=%9!sq&o!-N6$!s;+!sR$p!s;&@Q1pf8O2S9q!vF&4[Q1nf:f9!sq&f:!-I;%!vf,=O2S9rf?!s:%9rfA!sD-Q1Uf;!'MH$9s!t1%9sQ!#SL1!s+PS9t!s;2!-JJ0C!s+$D!s+$E!s+$F!#g7$!s+$9f0Q3>Q3Pf3!$QD,!#v,+Kf4f2f!+3<$p+03Np+03Pp+043p+044p+04Rp!&`+&[p+04oOCS9u!#UH-i2G2H!#fc$G!s+$0i2H1q!s1$Hi2I2H!#hT$Ii2J2H!#dQ$Ji2K2H1!s2$K!sa%i2L1H!s1$L!#VBM]Q60!#V7Ep!#V7Aq!#V70tQ81!#V7/!'$g%Q5Ap+01o!#V7%5!|q%!t>$5A!#V7,!#`Gl78O3S9vQ8NQ9v!#9-'!#`7M1xO2S9wQ9w!#`7&f0p,1SO1!x2/Q8PQ5A!#X-'!s1$!#_o~!#_o:JQ4KQ!#_\+9x!#86g!vX-!#7}?v!#7}3!#_KNY!#_K$9y!~o2!'[Y%9z!~o&zQ!#_=6!}M$+04g!#m[0!{qQC!{qFs!{qBt!{q1vQ80!{q0!'&T%Q6Gp+01k!#_&&G!z6,6G!#_&4G!#]x%G!#_&+GQ8RQ8^Q5!$+U%9{Q!#^g'5A!#^g/!sI+|!sm%!s6+}!#^g,9~Q8e!sA+:0Q!#^W-9}!wD&}!#^W0:1Q8i!s[,2Q!#^G-!s[%5!s[$!#^G-:3Q8m!s[,4!#]m+9|!#^B-:5Q8p!sN,6!sN-}Q5A!sN,7Q9|!s=&2AQ8vQ!#][H!#[y,!#]A'!#]6&98Q!#\Y$!#YT&:8!#WuE?Q!#WQ/S:9!s[?!#\+$!sP&:!sP&!t6+!s/,!sA+9!sA3!u7>!#^|%!#qy%2S:;!#[u1:<!s}4:!v6F?!#ZP9<O2S:=!#^U$:>!#Yr'!t9%?!t0'?!uJ=<!#ZnS!#X`D!#W7ZQ!#VDP9OQ78!#V9$!#Ux6!#FJL!#FB$!#F:$!#F2$!#F&M9fQ!#EU-!#E~$Q!#ED,!#AB`Q!#@E0!s+$!#@?%!s+$!#?c$I!s+$J!s+$K!sJ-!#?{P1[!#70Eu!#70Av!#700wQ7~Q5I!sq'E!sJ$!#zJ&S:@Q:@O3!sk4w!sk1{Q7}!#=o,!#3U9!|&+9A!|3'}Q8~O3S:AO3S:B!#dO9:=Q:A!|C+C!|$'!s//!|11!#ca79Df2!#ar+S:D!#bw+!#bk%4!sP'Ff4!#bD0!#@#C!#YEV!#W$$g!#?'G!#C@%g!#]S$:E!#]S~!#]S-Q!#]N%G!#]C&7O2S:FO3S:GQ!s-%H!u=N!u/%:!$4H&O7S:I!u2w!tc%!#]AO!tc-!#\G`ZQ5LQ:F!#EC&:!#6j,!wLe9ZO3S:!/-9&71O2O3S:L!#Vu,gQ8<O3S:M!ynR!#BB$KO2S:NO3!sw,!t;+60!t;%O!#WF3!#7iRQ!#3&-!#UB'3Q3<O2f!+&g%4af3!#T\31f3O2S:Pf3O2f!#TE+2Q3NO2Q:P!sW42f4O2S:Qf4!#V0$Q35Q9jQ:Q!#T8$@Q1p!s=$!sZ/4!#`U$:R!v}$!#9%%[!#U\,5!vE$Q1UQ:R!v4%!#T6@!#9E7!#Hi%,1K!$}g-!+'l$Dp+03Fp!+j5%4JO8!#9X-!t{,!#7S%lO2S:S!t|'!s<'gO2S:T!u00Q:T!u1,S!u1+!#8'3{!#8'0!$AE'!#I#/!'68/!$'D-1Z!#I3%!$Ig+!#PI'!s8&!#R2oGQ8N!$@{+!#Q|If0!tR%!$3%5Q8!$@=+!#Ju'!s7-!#Qw^!$1aD!#R&CG!#P\U!$0k$8:Q3@f1!#P65Q!$0;[]Q6Z!#?zEg!#?zA|O4eg02VJS:U!z5%O2O6!s$1g02VkS:V!s_/!$I8%kQ84O3O4S:WeQ:Wg02X8!s?$!t4'=Q8FO3!sU'|!s/'!$Iy'!$Ja%Q!$K:&Q!$Kp+!$LS'!$M9'k!$J=+!s$1S:Xf0O4Q!tr+=Q8FQ:XO4S:YeQ:Yg02YLS:ZQ!$[a$!$[^$A!'39&b!'34$:[O2S:\Q!1R+$}!sR26rO2S:]Q1uO3S:^!sG6mO2S:_!1QC,S:`!sM6bO2S:aQ1|O3S:b!sG6iO2S:cQ1]O3S:d!sG5!u+&!1H1$O2S:e!y'$Q!tA%f!sW52^O2S:gQ1mO3S:hQ44O2S:!t5$jO2S:kO2S:lO2S:mO2p+065Q:ZQ:^Q:mp+064!s4$`Q:lp+063!s4$bQ:kp+062!s4$dQ:jp+067!s4$fQ:ip+068!s4$hQ44p+066Q1N!#CZ$!s$'!tw,:\Q1PQ!$CJ'A!$CJ-:nQ7lO2O1!w[/:]!sW&:nQ7o!sD4_!sD-r!sD4a!sD-KQ!$S3%z!#HD$!sr5c!sT-i!sD4e!sD-!$DV'!sI1g!t=1j!$Sp$:p!sO&44O!$bk/S:qeQ:qeg02YgQ:n!x1&]Q5U!#zr$[5S:!zJ$sQ!-&+$:rQ1bQ7lO4Q2]Q!s=0tQ7o!s=6wQ7r!s=6xQ:!sT7TQ7i!s=6M!$Ua+!sB4_Q:pO4Q2dQ:s!}e3S:tO3S:ueQ:uQ:ZQ1}Q3:Q3@p,!0515!s%~!s%Q!/DFd!s$GS:vO1S:wO2S:x!#bV$!#bY+qO2S:yQ3@Q1qQ!sJ%zO2S:{!sM'j!vd$!$a2%5bO2S:|O2S:}!sG'IQ!,<W,!si&~O2S;0!~r%;1O2S;2O!~4$3:Q:x!#<b%87Q!$VO$>!#c^&j!$VJ6!$YcsBQ!#gY0!#=7D!#GY$!uQ$;!$U8&S;4!/DkI!$Yh&f1Q9yO2!#=M$!ss%5!#E,38f0!/IY%!v/6O!#64${Q;!#5y$yQ:z!vC1!#a'4}!#S}&;Q8~O!$8n+!#Sj&S;6!#Sg2!#SG%1Q4cO4S;7!#\oC!$%Jw!$%?%!#MB'T!$YS'Q4NO7S;8!x1I!#lM$:!$5T'!#LQN8!vv,!#J}$!{2$9Q!#xX-1f2O2S;:O2f3O2S;;!|i'nf2!#KC$;<!#Jp3!/Bk1f0Q3qp!0C[&p+04Mp+04N!/BR1!{v{!{iC!#p~-O7S;=!w@I:KQ5LQ;!$^RJ!|=535f0!0>I&;>!wI$nf1!vs&?!|R$!|O96!vf+n!|P8}Q;1Q:ZQ3jQ:|!#4=2l!$uh'+04O!#4A~!#4A,!wIF!-11'!#4kP!-'/'!wF[!$&F$3@f!-0Y$!w89j!vS>!w;%;0Q4!s/$3IQ:~!w;3!$g{0V!w<~!w</8UO7S;@!vm+!#7zV8XO2S;AQ!#7s:I!uP?O4!#F@,!#=0-g02_PS;B!#F<%B!#F<-;CQ7cO2S;D!#XE$;D!{q$!#=q1;BQ;CQ7dO2S;E!sO&E!sO>eO2S;F!sO&F!xY$!sO9fO2S;G!sO&G!sx'!#EI+S;HeQ;Heg02`ZQ;C!#E>%5GQ2AO2S;IQ5X!$~m%7cQ:wO4S;JQ2]Q!s@0d!s@&K!s@4eQ5bO4S;L!s@4f!sZ&MQ2dQ;IO1S;N!#DP';OO2S;PeQ;P!yf%eQ44eg02ai!w'&C!w'-Q;NO2S;QeQ;QQ:Zg02c8S;R!#Oq%A!sX&D!w]0SQ5Xg02dFS;TQ2[Q7xQ!$w{$1!1l&$!1|'$;UO3S;VQ2fO4S;WO4S;XQ1}Q!t'-!sp$Q!sk&y!sP&YO4S;Z!sP?z!sP&[O4S;\!sPA4UO4S;]O4S;^!#C-%_O2S;`!#C-%!#:a$l!#\['1eQ;UO2Q8[O2g02f^S;a!+dH16@O1O1O2S;bO!/^Z$QQ3SQ;!14L$;aQ3VO1S;c!sA'WO2S;dg02gCS;e!+[U';f!tL'{!tL&Q!s?&g!s4&6W!#<>0S;hg02h4S;iQ1b!$|<$;!$\h$Q!/jp$;k!so'!$]R%!sz+l!so1m!sN'!s\$n!-WC$h\S;o!t$%f1O3pB0000i2M2Ha!~m$MS;pQ!sS$Q;g!~c-MS;qQ!tb%37O2S;rQ!tW+37!tW+38!uE3s!st'!tD$37!tD,!t>'t!sH&!ss&!sh/!sF$uQ;eQ1\!u[&v!uL'\O2S;wQ!vh+1e!tI3x!u#'oO2S;y!u#-o!u#,p!s\3z!u#1o!u#5{!u#1p!u#3|Q;eQ!+fg&;!#3x&6<O2!t|,6=!tF3~!s\$!+d6%<!+l9&6M!s\0N!s\2<1!s\$!+id%<!yz'63!s\04!s\33Q;e!+fb'<!u@'5A!s\0F!s\35!#zh3!#:]2!$Yf99Df3!$XL,!s2;!#I'23!s6'c!sM/!#uLG!#p,U!$Fa-9M!#nj$<6!#Hu&!#q/^!t$&!$p=-!246&O3S<7!t2385O8!$VnE!#>H89^Q4i!$K:[!$Je<6O6!s|-9c!#poW!$%H9!}w&Uf2!#m+&!zD'f!#o#1!#=W'f3O2S<8f4!#=n$<8!$Gn'!so$3!/h,%!sb/!}[-!#o]4!$D-1!$D+/Q1ef7p+04ep+059!#o[&i2N8__sat14!ul%Ni2O!s8'6!s8$Oi2P!s8'7!s8$Pi2Q!s8'!sn%Qi2R!s8'9!s8$Ri2S!s8&5!$'1$Si2T!s8'!$?n$Ti2U!s8'!$;G$Ui2V!s8'!#Bv$Vi2W!s8'!wd%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z5cstr!tI%Zi2[4cstr!s4$[Q8^Q1\!$kv%!$9t&1\!$9t/!sF&S<9!$9t$!s6+:!$9t+Q8e!sn,!$9n,<:!#7A$<:!$9n/Q8i!sU,!$9h,!sU%5!sU$!$9h,Q8m!sU,!$9:&<9!$9b,Q8p!sH6:Q1\!sH+<9!s:&2A!ul${!ul3{!ul1!sF%S<;!ul&!s6'<!ul2{!ul6!%A4%<<!ul5{!ul6<!ul&<!ul5{!uJ3;!ul3!sH4<Q1{!ul,;!s:&!ul%6M!ul26M!ul0!sF&S<=!ul%!s6+>!ul1!sn+!ul/!-Td%<>!ul4!sU+!ul/>!ul&>!ul4!sU+!uJ+=!ul2!sH5>Q6M!ul,=!s:&2AQ9{Q9~Q:0Q:1Q:2Q:3Q:4Q:5Q:6Q!$?_2^Q6<!v>3<!v>1!sF%S<?!v>&!s6'@!v>2<!v>6!%J{%<@!v>5<!v>6@!v>&@!v>5<!ut3?!v>3!sH4@Q6<!v>,?!s:&2AQ8_Q8dQ8fQ8hQ8jQ8lQ8nQ8oQ8qQ!$z60!$Bw$f=Q8u!%[t$!#7`$8O2S<AQ3@f8!uN&fE!sI2@O2S<BQ3@f!uq'fM!sI2H!v:$fH!sF'U!sF2P!sF%P!sF']!sF2X!sF%X!sF&!$DmP9<!s/'5!s+$6Q99O3Q!$A=$!$7t$<!$7k&<!$7k/!$@ZM!#=9:IQ!$b3G!#cf9!$@vI<6!$@k:!t#;!$i{C!$iND!$hyD!#eu[9aQ!$g70!$3BE!%7m&;UO2!$3?$!$$l+!$cC/!$Cp~!s%$1}Q9ef6O2!$Cw/6Q1[!$Cw0!$2L/!#AY$Df3!$3$/<DO!$0E%9l!$`{'9n!$`q-6O2Q1}f=Q35f8!$`_&3!$au%!#S@'!tA%!s+J!$EOOf!0'O&!0^P$@f[!}[$f[!$_z9\f2fap+04=p+04`p+04ap+05?p+05@O?!wS$!$FD/i2\2H!wk%\i2]3H1!#@{$]i2^3H1!s@%^i2_3H!$Fk%_i2`3H!xG&`i2a2r!xY%ai2b2q!s2%bi2c3H2!#C^$ci2d3H2!#C}$di2e3H2!#B@$e!sk'f3H!yG&fi2g2r!#C=$gi2h2q!s2%hi2i3H2!s3%ii2j3H2!#Cu$ji2k3H2!#D<$k!tr'l3H1!#Ds$li2m2r!sR%mi2n2q!s2%ni2o3H1!tr%oi2p3H1!tr%pi2q3H1!tr%!$bm$^i2r3H1!tr%ri2s2r!t?%si2t2q!s2%ti2u3H1!tr%ui2v3H1!t:%vi2w3H1!sM%w!s+$]i2x2H!tq%xi2y2!#E=%yi2z2q!s2%zi2{2H!tp%{i2|2H!to%|i2}2H!tn%}!s+$\i2~2H!tm%~!s+$!$KaH4!#<S+!$9N$;SQ7jO2S<E!03^&!|V%<E!{W,O2eg032DS<FQ;SQ;VO2eQ2[p-0Q7;!#\|%;W!%^;$lS<G!#]E-79!sG-S<HO4Q!sl%<HO2n010!s#$20101eQ;XeQ:ZQ;ZQ;`!#]W+61!td+1qQ71O2S<I!tg$!#v52!#u\,!#uGf!#tKQO!#tKWS<J!u7-9Q!#t%+UQ;<Q60O2S<K!#3|3!#t&1S<L!#t,4Op+04P!#t,o!#s<KL!#9+1!#kWM;>!x\&;?!x\&M!#6v0!#s+850O!#k\3!{R5lO2S<N!$A_%!{R'N!$BH$!{R&!z_&7y!{M7YO3Q!{H;YO3S<O!{H,O!{H6Z!{H%\Q;_!s/$w!{@'!$&Z&6K!tX&S<P!wsb!%[c,!z~F!%T|+<Q!wvIS<R!tj&!%[|&!$i<%!u4$SO2S<T!w{5S<U!#s24X!x&1S<V!zgc@!#A$Q!$M9&!zr+S<W!zuQ!#Zm$Uf!x20X!zt9I!ut3S<Y!z{EgO2S<Z!v~&[!z~,Z!t@,O2S<\!{%+z!{%7[!{%>[O3S<]!{%,]!{%6\!{%%^!#xX%1}Q;wQ<P!$o3+[!$Q'$<^Q1!0Vb$35SS<_!t@+1]!$E2$4UO3S<`!#7n&!{KZ!$HNC<QQ<W!$G|N<TQ<X!#3v0!%QD1!sD$!#6S,:ZQ<^Q<`!u?'!u<3!%d#N8<Q4KQ:!#KG&!u';Q<^!%cw0g036S!w&,\Q5@Q!|U~!|U78=!$y}$<a!#8LUS<b!|X2Q<!/LF$!#8L9S<cQ!|D1!wE&5Cg037hS<d!%pX'!%zM$!+`3,xO2S<e!%zR+<dQ3SQ35g038B!s]+1!/2o,@Q1xQ!%zSeMQ4KQ!%zHD<e!xM'S<f!/<8+!%y@'\Q!%y0,1UQ1\Q8QO2S<gO2O2f7f1g038d!sU,!%yi$1O2S<hO2S<iQ3@Q<hQ<gO2S<j!#gu%!s<'!sx%!#Uy$O2S<kg039KQ<iQ<j!sL32Af!#s%$3Q1xO1S<lO2S<mO2g03:4S<nQ<iO1Q5!%C4$AQ3@!sY/!s4$!wI$nQ3@!%{;%1i301ypB013!sN'<hQ<h!$xt%<hO2Q<gQ<mg03:RQ!#PG5U!t2/!s191!/JL%!s{%g03;8!s7%g03;[Q1U!t[&4O2i311m!t]$1i321n!s1$2!vA$\!&$c&\O2S<oQ8QQ<lg03<?!yq&!uk&SQ3S!tW:5G!/I6&Sf0O!&+^&3!z2-OBO<O6f0O4Q<kQ!#}L4C!#}L%<p!#}L-<p!#}L$cQ;dQ;fQ;hQ;jQ;mQ;pQ;qQ;rQ;sQ;tQ;uQ;yQ;zQ;{Q;|Q;vQ;xQ;}Q;~Q<0Q<1Q<2Q<3Q<4Q<5!uH'!{j3e!$17Z!#5b?=Q!$joMgQ5LQ<a!$5w5!tIV!%ob%!tIO!%oF,!#IxH!vj&!}Y%8?!$dW$@f1Q1UQ8?!#4S%q!#`4$}Q35!$?M$Q3@f2Q4aO2!#5l5<f0!~H&AO2!$`++?!#B>/N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!uC%X!s+$!#6u$Z!s+$[i333Hx0pB213!$[Y&!&-$%O8!$5&&<\!s+$!#>R%Q!#>M-PQ<[O1g03<dQ1nQ6K!$ul%!#>a%!#Hc%!#@@0zO4!#@h4]!#@h=]O3S<r!#@h+r!#@h5^e!$7/,g03=D!sr/!$4p$!su$O2S<sQ;WQ2]Q<sQ;Y!s/'[!s/']Q2dQ<!$QY,S<tO4S<ueQ<uQ7>Q5UQ5UQ:rQ2AO2S<vQ5GO2S<wQ<wQ5UQ!s7$p-0f0!sM+p-0f1g03>SS<x!&;=%5XQ1=Q5G!%i`+!$4B$J!$4B,f1O2!#6S$f!#4z%41si351kn2001130000121134135i361a!s?&6!s?'013!xE$36S<yQ5X!tm%Q5X!th%!$58$O4!%u^+S<z!v$$w!sS7lQ66O4Q5@O4S<{!sN@0!sN+|!sN@C!sN+}!sN?1[!sN+~!sN=g!sN-=0!tF@Z!sN+1!x_$wO1S=2O3S=3O3S=4O3S=5O3S=6O3S=7O3S=8g03?^S=9!x1&!,i~%!$k='dO2S=:Q1k!$lD$1n!sE$nQ3O!#?u&O2S=;!sO&<Q=:O2!s@,Q1l!#@L'3S!wW+1S==g049!#9_&==!#HD+!#@\d!/cQD!#BY-!ty'!&'618^!u{1!%oI,dQ1QO3S=>O1S=?!s<'!sS+!#s|$d!v$%!$lY-!vA%!#sw1!t31;l!#N#+=!#s}%=@!sB$!#z'/!s[03@!tb&2S=!#7e$!s7$!sf%5!sf$!#z<2!sf0=>!u:&=:!#zB2!sN:!,$`,!sT'=:!s@&!#}<%!$86$Q!v>,!$$&'dQ1eO!$#w'!v2$B!$#w4!v+4B!v+&B!v+5!t:'!us/B!us&B!$#w7!uE01e!$#w5!ug1B!$#w-1e!s:&!ua%!{c&!ua,=;!xs-<!ua%!|0+C!ua1!sc'!ua0C!ua&C!ua4!t:+!ua/C!ua&C!ua4!sU+!u?+<!ua2!sH5CQ=;!xD,<!s:&!%tL%Q8sQ!%tB%!th$Q;leS=!2{j$!%t?+!sA$f=Q!s?'!#y\'!s?%E!s?,!#yR&!ss%!#xJA!s%/!$\@1!%><,!s/&>!#xh3<O3!%oS,!#xl$=E!#yI3?!#yR39!sq4@!sq7F!sq&!s/,E!s/4!sJ~!#z|-!s$?!$=|>!$=G%:!s625!%oG%9O2O4!%o]-!s+%!sB$7O2S=Gf:!$>F,!s2-!%ps4!%5$1!s6'!%p}&:!t9&3!to;!sL$8O2S=H!t93O4!#IsZ!$;y8<O6!#H>AFQ2AQ6cO2S=IQ5LQ!$>J'!#~^\!%pbU<7!%pb2=J!#X~H!$cX%!%o+,1SO2S=K!%7t$=LQ5M!%pp4<7Q9TO3Q=I!&>b-!#~VX!#g8E!tg%3KO2S=!%3BH=M!wSi!veK!v;%=KQ8<!vL84gO3Q=M!vL~!vL36jO2S=!#`K+!{G9=!$DB/!v:y=K!v/7GO3Q=N!v/O!%wDa6HO2S=!%wD%=PQ4KQ=K!ycIL!sS$!%9S+S=Q!t|}!%w4/XO2!s1'4O2S=RO3S=SQ!s-%T!u:US!u:-U!u:w!tc&!%@lH!wL&!tc/V!tcD!#4|?ZQ5LQ=!/vV&S=W!#Yq_9bQ!%@K-4LO3S=X!uQH!~o&X!#6=$!$QM+b!xT09T!{o%5MO3!{q,!%pk5!$4P`i374__x!sL$37i384__x8!s4$8i394__x9!s4$9i3:5__x10!s5$:!se$!$51B!s%/1}f:Q3@f9!#C_&=>Q!%px'=Y!#HE&nQ1Uf8!%np$=Z!#PC-!#Gd%f4O2f;!#GW,!$>4'!$J|$f:!t/+!s{+Uf:!$6M$!sk+5O2f<!sk7;O2f?!sc-f!$Cy'df6O2f=!s[-!%D3';!%D3$!$I0%1Uf<!%rL$;!tV$!$7_-;f:O2S=[f:!sr%!sV&=!%D:$=[!sW4<f;O2S=\!tg$!sW0<O2Q=\!sW$!$8%$<!#u5+!ug$kO2S=]Q!%q3$!sv$9s!vo1=]!t4+!#TP/O!%DKB!s+G!$8eG3!sJ$38!s+$9!s+$:!#pI$!s+$9f0Q3@f!#Lb$Q9ef5f<fC!$8y96f=fDf4f;f3fBf2fIp+03bp+03dp+03fp+04hOF!#U$,!%XF-!%?2$]!s+$s!s+$!09|$!%Xv$v!s+$w!sJ-x!s+$y!s+$z!s+${!s+$|!s+$}!sz-!$4kN:Q!#^vCE!$l:-=^!&TS8O2S=_eQ!s&'7>Q<wQ<yQ<{Q=7Q!#Zw'!&qR$!&S\%8Qg04:iS=`!#Yx%8QO2S=a!#Y{%<!1R{$?S=b!$4C2!#k0lN!#7lC!#ih-O7S=c!#7n`!%V#'gO3S=dQ!%PP56O2O3S=e!#8+Ne!#y\$=f!sw,=d!t3&!u4,!%'hX!1G_'pf!}b$S=!285$5Q;:Q!$3Z$66O2S=i!~W+=i!#kp$=j!sG$:f!s]$!$_+0!$6m1f!$ht&1pO2!$6r/SO4S=l!tv$!$+9&!zu@=^!$4B$=m!&QO-O2S=neQ!s&'!z`,|Q=6!z`51!z`%Q=`Q=aQ!zAg!yPb!yB%:O!y+N:!%h$$S=oQ4KQ!xvd!xe60O2S=!&'k'Q=p!xe&qQ!x[AQ!x>L=m!&#K-O2S=reQ!s&'!x3,}Q=5!x35D!x3~!x3^!~O3C!~O%s!~OOs!xI&t!xI{CO2S=u!xI,u!xI&v!xIpC!xI0weQ!s&'!xI,~Q=4!xI5E!xI~!xIg8<O3S=x!xAOx!xA&y!xAz1[O2S=z!xA,z!xA&{!xAo!%q4,O2S=|eQ!s&'!xA+=0Q=3!xA,!#lO'3N!$6b%8Qg04<J!xH/!xB8!&qAC!&pSB!$6T$!$$3'S=}O!&pVH8@Q35Q<qQ4_O2S=~!v[$!%^d4!#:GDgO2!vQ2>0eQ!s&'!vQ,1Q=2!{l5[!#57~!#57lZO2O3S>1!{tN>1!{t%>2!#57zZO2S>3!{t+>!&co%>4!#57oZ!xI05eQ!s&':U!xI%!%`Q2g03D2S>6!sy&=^Q!#|[$<zQ=!v/$7O3S>8eQ>8Q4TQ46!#|P$>9Q>7O2Q1HQ>9g03E>Q20g03FKQ;NQ2d!$%i%:r!#I-$]Q:rQ!'2&%!#{S$>:Q2dQ:!2uL$!'3R%!-hD1!s+/!s/-70O!%S&;!sp4!1r27!sA'6Y!spQ2!ss-!2e$$H!sa>2M!uN:!t_=!4&k$S>;!s}7O!td7!tj5!1tw&!sk?!#mN%!#p0-2dg03GTO1O5S><Q2x!s%l7fO1S>=!t\;!s$;S>>Q4U!ug$[!s/$dQ2[O1O3S>?Q2]Q1?!yT$Q8G!yr$!%_G&!sA6m!s<8p!s<8s!s<8u!s<8g!%T-$!s<&!vn1S>@g03H_Q2JQ:tQ;O!$>,%7BO2Q<tO5S>AO7S>BQ!|o%CdQ>Cg03J1p,2fxQ20Q><Q>>Q>?Q>@!si&<tp+06GQ7BQ7C!#S&$Q2J!'GR%DQ2Lg03KBQ7hQ2MO1S>D!}/-y!}=+>:!s='l!sF,5;!}]/5<!s40=!s40>!s40?!s4+:o!s=-N!sK,!'8&%!s4&g!sK,7O!sp/7P!s40Q!s40R!s40S!s40T!s4,i!s/'r!s/'m!s/'!tk+p!s/'s!s/'u!ss-\!t%0]!s40^!s40_!s40`!s40a!s40bO1!#5B+!s$aS>EQ2]g03LQS>Fg03M]!';J%5@!%eI-dQ>F!|:%GQ>=Q!%H/$!%Hl'!%H['!%HJ';MQ!%HS12y!#3l%:!-}Z$>H!%fI$!sJ0!$4T%!sB8}!s=85;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9N!s=87M!s=9!sT:O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!%Pc+!s$c!t0$TQ;V!s/&7y!s/'z!s/-dQ;T!}K%I!s],!$Ef$;TO2S>JQ!%OA$!sh%7zO!~$%JO1O3Q>I!sU&<wQ:rO2S>KQ5X!s4%Q=1Q7g!u`%!s=/<~Q7u!s=6}Q7s!s=6|Q7p!s=6{Q7m!s=6z!#3w1K!#5519S>LQ:X!#E/%4TQ5Ug03NiS>MQ46!%}B$2S>NQ5XQ!s9,Q!s[$O4S>O!#E5%Ng03P8!#;X+4U!#;[%>AQ!%~2&8Q>OO3dQ4Vg03Q?S>PQ16f0O1Q1!'^B$!%vq%6f2O1f1f0!&%I'6^f3f2O2!s/%!&6y$>Q!#oh%!sI+!&4p$!s/$0O2!sc%16f3O1!sA$!#p@%S>RQ>Q!sB&4O1!t$$!sB&g03Q]!'U$%3f0n20!$L%&12!s-%0i3;2b!$Hs$;i3<2b1!s2$<!s+$2S>SQ!uM4>RpB113;!s+$<!s+$2S>Tf0Q1<Q2KQ1PQ2JO1S>U!#ij%2J!vt%!uM$!sK%!uO$Q1<Q>UO2O3d!$]@%Lf6f5f4f3f2Q8KQ>9Q>7!s+$!#JI&!#ku$H!#ku->Vf0O3i3=1l!u'$=f1Q>Bf0O6ON!'a7+1}g03R_S>WQ>Vg03SjQ>LO1S>Xf!'j:&Z!tr$[Q!4Ey$3U4g03VBQ:tg03WPO2Q>XO2O2Q2fO3S>YQ!&$b&!2'@%>Z!&$n%J!'`,4!tM%XYS>!1/{%6EQ>VQ>LO4!'bm:H!#BA%E!'bm%!s@%f0!%}S%!u;$Yc!u;&\O2O1g03ZkS>]Q>V!s_$g03\8!sG&^O!,8F$O!%_P%pB!'aP$!v?/Q>W!v~&I!v~0_Q!vC0!up+!ug+K!ug8Q!ub+FQ>_!ub@!-Z9%6F!ub:_Q!uX%Q>]Q>_!sy&!uI9!'fqO!+pK%6!+pK$S>`!'ft[!+pN'6!+pN+6!+pND6!+pNL6M!y|%a!w/1O!&'2/!uz$!+pQ1!xI1K!xI0b!xI=!t73!x@0HQ>b!x@5>`!x%5b!x%/b!sb&!x%3!tp0L!tp0cQ>Xf1!tp5!v5+N!z;BIQ>c!z;@!21=%6I!z;11!u8'c!u8/c!sy&!u81!z3P!+oY%6!+oY$S>d!z3\!+o\'6!+o\+6!+o\D6!+o\L6!'Z/$>e!z3R!x;+N!%j5->Xf3!x851If6f1O2Q!t43!x50L!sw&O!y40f!zC6d!x1+4!x1'f!x1/f!su%!x13!td57!td$!u~%R!y|BM!tm&P!tm0g!z7@!2'@%6M!z715!u+'g!u+/g!sP%!u+0!z5P!0%l%6!0%l$S>h!z5\!0%o'6!0%o+6!0%oD6!0%oL6!308V!x+29!x+-T!x+BP!x+&S!x+0i!ys6h!wm+8!wm'i!wm/i!su%!wm1!t9/Q!t9&T!t90j!y?@!+pI%6Q!y?19!tP'j!tP/j!sP%!tP-!y=P!0#i%6!0#i$S>k!y=\!0#l'6!0#l+6!0#lD6!0#lL6!33>V!wP+S!wP&V!#4Q/!x`4k!w6+<Q!&CZ-W!x/0l!wI/l!v_%!wI0!w49!+iW%6!+iW$S>m!t;+=Q1P!#_8%ng03]AS>o!sP%1]g03^IQ5!$ae$S>p!t5+S>q!$xv+!u;/!s~2!u;+X!u;0rQ>D!u;+r!t<%>G!u;DY!u;&V!z]1>Q>nQ!u'%VQ1]Q!tv-!ww%ef0O1Q>qQ>SQ!#J]'NQ>n!#JU&M!#JU2N!#JU+n!#JU/!~U'J!sM$MQ!4uo%<!sj$dO3Q>nO3Q8KQ1=Q>n!yZ$!uB9!0#;%6X!uB1@f0!uA&X!uA'S>s!uD&i3>1bpB013>f1Q2Nf0O6!t-;!-Yl%6W!t-1?!uo$!t/$W!vJ2g04=k!w,$!tM$!sI&Q!'rs$6VQ<o!$kWJ!$QY[5!$K{H!'pI$!&VO,!$lE;!$dp'1Q!$A`%Q!%9<%!$lK0O8!#3|SYQ>s!#3}%!0'V+6!0'V-g03aTp!+,m\A!sz&XO1!t?%1\Q>p!{M&!$=+$RQ!%?S5!%DW2Q8KQ5GQ5@Q5G!#wF%1\!%'Q'S>t!%4-%!#T6$u!t&'bQ<c!%=a3!t&435Q<g!%>J$>veQ3TQ1@Q>pO2S>wg03c4!#3E+xO6!tY/g03dJS>y!+85JYO1O8!u0-3!u$%g03g2S>zQ!1R?'3m!1`\$2]Q5V!s=+p,!2Bu%S>{!sA2!26R0S>|!sF4!2&k-S>}!sF4!1wh-S>~!sF4!1mI-S?0!sF3!$';+z!u-4!1aW-!/km26XO1!&S>%!}M$5VO1O3S?!s'$2O3S?3O3S?4O3S?5O3S?6O3Q1\Q8QQ>zQ>{Q?6!s5-|Q?5!s5-}Q?4!s5-~Q?!sb-?0Q?2!s5%g03h!$,N-zQ?1!sO&!$,CF8>!%@EE!+1c$!&c}33!+38,1\O2S?7eQ?7e!tGH=}!tGE=~!tG<<gQ3OO2e!s2&1!20,02O2eO7O5!s$,Q!{PMX!{P'8QO3eQ>wQ!|J$!uK,!s%8!$nt1!$nb'@!&M%-S?!',G&!s/]!$ml8!$m\E8Q9C!$mC3=Gf8!$m9,8!$m9G9E!$lx-!t,+!sx&H!sl1!$lnG!#:;D!'Z'%aO2S?9!#:F&!$]+^!$\/%GQ?9!$gC/g!'X\$?:!t3J!$bTD!$`bD!$_GD!$^r-!uL@GQ4KQ!u3+!%jln3!$]@$!%@S%!s%635Q1Qf7!#CT'1Uf1f8O2Q1Uf2f3O2O3!$YV%9n!s>$35Q=Zf7O!$Yo27f6O2S?;f6O2f9!sO%9oQ?!$Zr48f7O2S?<f7!sP-pQ?<!sP$9qQ35f6Q1Uf7f8O!$YNL!$Y6Of0!/}o'6!09g$!$Xr7Q3Y!/~'76!09r'p+02ep+02ip+03ap+03cp+03ep+04gO>!#5Z-OE!2otC!#E?%Y!#E?&O8g03i[S?=!#P5L!0?A%6!0?A`6!0?A'6!0?A+6!0?AD6!0?AL6!0?AQfBQ?=!uuD!-lM%6[!#I=0CQ!58-'!v-Y!-l^'6!-l^+6!-l^D6!-l^0!57?1C!&nX-1IfCQ2WO2S?>Q2XO3!vT1i!vT&!-m+I!ya&Z!#M''??Q:Z!vT;]!vT&Z!vT1BQ2NQ??!vU^[!se$!vV$Y!vV,Y!vV-S?@!t#$!|%C??O8S?A!w#-Q??!w`$O3S?!&z_$!0/;8Q??O5S?C!wH7BO4S?D!wK0B!wK&E!wK$S?F!wN01IfD!#]V,_!wT5S?GO2S?HO2S?IO2S?JO2S?KO2S?LO2f2Q:ZQ?@Q?Lf1!s1$AQ?Kf0!s1$BQ?JQ:Z!,e^$Q??Q!%oH$6\O2S?MQ!,eg06\!/%c%S?N!,k\,!s]-`O2S?O!s]6b!s]%PO5S?Q!s`7dO2S?R!s`6f!s`%SO5S?T!s`7gO2S?U!s`6i!s`%VO5S?W!s`7kO2S?X!s`6m!s`%YO5S?Z!s`7nO2S?[!s`5!-A0$S?\O5S?]!s`7pO2S?^!tB6r!s`%_O5S?`!s`7sO2S?a!tB6`!s`%bO5S?c!s`7uO2S?d!s`6!w\&eO5S?f!s`7wO2S?g!s`6c!s`%hO5S?i!s`7yO2S?j!u^6{!s`%kO5S?l!s`7|O2S?m!s`6~!s`%nO5S?o!s],<I!sR5!,mN$S?pO5S?qO2S?rO2S?!va$tO2S?!v1$vO2S?!uY$xO2S?!u%$zO2S?{O2g03j5S?|!#aW%ZQ!{t%?N!#U9'24!$PL2!%xJ~!%xJC!$PR2\O2O3S?}!#Ck,!$OoV!%x]5!~z$~!#A^3!$hn5!%xZ0hp+04iO5S@!#Zw-!%x]~!%x]-!v>%?}!$S,$@1Q!%xkd!$Rw%\O2!%gJ>!%xp0IO3S@2!#Q`21UQ?M!$r-$@3!sn$e!#\-@1!#[&0S@4!#ZV+!#[fB!sb2Q>v!#Qw'S@5!#\y/!#Gm$@3!#Ti$@6Q35Q>tQ?M!#>5&32!#RR3!#RC&:B!&x02@7!#Q81!'L\$!#Om&S@!x[D!'HfD!'FWa!y-%!'E}O:M!yi&9Q4KQ!}#,!}%QC!v`,!#L&-0f2O2S@:f2!'E[-Q@!3<8$@;!%#A%3O2S@<!s`,?~!zP%!&ST$[O2S@!%$&'Q@=!$ZX$@>Q?~O2!~#BCf0!#AG$!#Kv'!{0%3d!$}F$5S@!&7K/Q4XQ!y?%<g!y?&!yu+O=Q:ZQ?QQ?{Q!#6Y-OQ5@Q?P!#6Y+0!#6Y~!#6Yc`O2O3S@@!#6Yt`O2S@A!#6YBQ!#6?~!#6?A@@!{T&B!#6?l`!#6?@Q!#6-8O!#6-%C!#6-%@4Q!#4l8C!#4l%D!#4l&O!#4l<!#4Q,!#4<~!#4<JB!#4<M!#4-$!zT,!#4-[@;Q!#3R-@!+Hp%!#3H&@>Q@A!#3=DQ!~u6D!~u'O!~u7TQ?z!~u0R!~u$S!~u+1l!~u~!~ued!~u%E!~uudO2S@F!~u~!~ueE!~u&G!~umd!~uXR!~u&H!~uCH!~u&I!~u'R!~u~!~uqG!~uUE!~utF!~u5F!~uYI!~u'R!~u7WQ?y!~u0U!~u$V!~u,h!~u~!~ueg!~u%J!~uugO2S@K!~u~!~ueJ!~u&L!~umg!~uXU!~u&M!~uCM!~u&N!~u'U!~u~!~uqL!~uUJ!~utK!~u5K!~uYN!~u'U!~u7ZQ?x!~u0X!~u$!$0Q+1d!~u~!~uek!~u%O!~uukO2S@P!~u~!~ue!%A_%@Q!~umk!~uXX!~u&R!~uCR!~u&S!~u'X!~u~!~uqQ!~uUO!~utP!~u5P!~uYS!~u'X!~u7]Q?w!~u0[!~u$\!~u,`!~u~!~uen!~u%T!~uunO2S@U!~u~!~ueT!~u&V!~umn!~uX[!~u&W!~uCW!~u&X!~u'[!~u~!~uqV!~uUT!~utU!~u5U!~uYX!~u'[!~u7`Q?v!~u0^!~u$_!~u,\!~u~!~uep!~u%Y!~uupO2S@Z!~u~!~ueY!~u&[!~ump!~uX^!~u&\!~uC\!~u&]!~u'^!~u~!~uq[!~uUY!~utZ!~u5Z!~uY]!~u'^!~u7cQ?u!~u0a!~u$b!~u,X!~u~!~ues!~u%^!~uusO2S@_!~u~!~ue^!~u&`!~ums!~uXa!~u&a!~uCa!~u&b!~u'a!~u~!~uq`!~uU^!~ut_!~u5_!~uYb!~u'a!~u7fQ?t!~u0d!~u$e!~u,T!~u~!~ueu!~u%c!~uuuO2S@d!~u~!~uec!~u&e!~umu!~uXd!~u&f!~uCf!~u&g!~u'd!~u~!~uqe!~uUc!~utd!~u5d!~uYg!~u'd!~u7iQ?s!~u0g!~u$h!~u,P!~u~!~uew!~u%h!~uuwO2S@i!~u~!~ueh!~u&j!~umw!~uXg!~u&k!~uCk!~u&l!~u'g!~u~!~uqj!~uUh!~uti!~u5i!~uYl!~u'g!~u7lQ?r!~u0j!~u$k!~u,L!~u~!~uey!~u%m!~uuyO2S@n!~u~!~uem!~u&o!~umy!~uXj!~u&p!~uCp!~u&q!~u'j!~u~!~uqo!~uUm!~utn!~u5n!~uYq!~u'j!~u7oQ?q!~u0m!~u$n!~u,H!~u~!~ue|!~u%r!~uu|O2S@s!~u~!~uer!~u&t!~um|!~uXm!~u&u!~uCu!~u&v!~u'm!~u~!~uqt!~uUr!~uts!~u5s!~uYv!~u'm!~u3!~l-!$bT$?p!~l,G!~l~!~lU:L!~Vt71O2S@w!~V~!~Vd:L!~V&x!~Vf<M!~NU<I!~N&y!~NCy!~N&z!~N&<I!~N~!~Nqx!~NT!zL,!~Nlw!~N5w!~NYz!~N&!wH%!~N-O4!s$9Q?BeQ:ZQ?CQ?I!$v</!1pw5!s=$!1g`'S@{!s@1!1_&'S@|!s@1!1W&'S@}!s@1!1O`'S@~!s@1!1Ht'SA0!s@1!1Bf'SA1!s@1!1=6'SA2!s@1!18<0SA3!sE1!14&'SA4!s=-!14'1SA5O2SA6O2SA7O2SA8O2SA9O2SA:O2SA;O2SA<O2SA=O2!#6`-!-#g'!$aL']!{~&<JQ<L!#3m~!#3m<=!#K-c=q!#3WO61!#3W$A>!#3WAA>!#3W$A?!#3W%61!#3W~!#3Wn=!#JvT:!$:@s<!$F74<!$F7X!wH%<g!wH&!#Jv1@{QA!#?0/!-:Q'!{N+Y!#?0~!#?0S!&dG'!#J`m!~l$@!#?0~!#?0\!&fR$!~A`j!~AQ7!~A&A!~AC!'Z@%AB!~A'7!~A~!~Aqf!~AT!z6,!~AkA@!~A4A@!~AYB!~A'7!~A7|QA<!~A0!#=|%!~A,U!#V9~!#V9c9O2O3SAC!~Wu9O2SAD!#Ja~!#JabAC!#Ja$AE!#V9l9!#V9V6:!~u&F!~uCF!~u&G!~u':!~u~!~up!w'%!~uP!zT,!~ulD!~u5D!~uYG!~u':!~u7}QA;!~u0!#IY%!~u,Q!~u~!~ue@!~u%H!~uu@O2SAI!~u~!~ueH!~u&J!~um@!~uX!''>%AK!~uCK!~u&L!~u'A!~u~!~uqJ!~uUH!~utI!~u5I!~uYL!~u'A!~u7~QA:!~u0!,|/&!~u+M!#J/~!#J/Ts!~_uCO2SAM!#J/~!#J/]!#m[c=v!~AQD!~A&N!~ACN!~A&O!~A'D!#J/~!#J/o!#mKT!z6,!~AlM!~A5M!~AYO!~A'D!~A6A0QA9!~A0!,~W&!~A+I!~A~!~AVx!~At1[O2SA!$tE~!$tE]!'+2$!~A`{!~AQE!~A&Q!~AC!,$|%AR!~A'E!~A~!~Aqy!~AUx!~At!$t#4A!$t#X!wH%<g!wH&!~A31QA8!~A0!#k8%!~A,E!#IS~!#IS\:NO3SAS!#=jtKO2SAT!#IK~!#IKcS!#IK%U!#IKlK!#IKWL!~m&V!~mCV!~m&W!~m'L!#IK~!#IKoU!#IKTS!~mtT!~m5T!~mYW!~m'L!~m72QA7!~m0!#ve%!~m,A!#UB~!#UB]\O3SAX!~mt3NO2SAY!~m~!~meX!~m&Z!~ml3N!~mXP!~m&[!~mC[!~m&\!~m'P!~m~!~mqZ!~mUX!~mtY!~m5Y!~mY\!~m'P!~m73QA6!~m0!$&:-!~r,=!#a6~!#a6cS!#a6$]!#>itSO2SA^!~z~!~ze]!~z&_!#>ilS!~zXT!~z&`!~zC`!~z&a!~z'T!~z~!~zq_!~zU]!~zt^!~z5^!~zYa!~z'T!~z74QA5!~z0!$5o%!~u,9!~u~!~ueU!~u%b!~uuUO2SAc!~u~!~ueb!~u&d!~umU!~uXV!~u&e!~uCe!~u&f!~u'V!~u~!~uqd!~uUb!~utc!~u5c!~uYf!~u'VO!$P7<!-?92!~r'8!~r~!~rU!'[r'!~\nZO2SAg!~\~!~\^!']}$!~N_>4!~>Q!%Jq%Ah!~>Ch!~>&i!~>'!%Jq~!%Jqo!vs%!~>P!z6,!~>lg!~>5g!~>Yi!~>'!%Jq2!$O{8C!$O{$DQ?HQ!-AD,fBQ:[O2SAj!-A33fB!-A0$Ak!-A0$Al!sD3mO2SAm!-A,-An!sJ3bO2SAo!-A&$Ap!sD22^O2SAqQ1PQ63O1SArO3SAs!sL3`O2SAt!sL$5O1SA!t\$v!sL3!t8$wQ1PQ5AO1SAxO3SAy!sI0cO2SAz!so$GO1SA{O3SA|O2SA}O2SA~O2SB0O2SB1O2SB2O2Q!&vH$!&BX$]!vI$!s6$HQ1=f0!vQ$!{b$>p+06QQAjf:Q:[Q4T!'AU$Q:[Q2eO!&PX$6Q:ZQAlQB!s|36r!s|2u!s|/PQAkf:Q6r!s|,6r!s|3nQB1!s|3m!s|2!wl+!t&,OQAmf:Q6m!t&-m!t&3pQB0!t&3b!t&2|!s|/NQAof:Q6b!s|-b!s|3sQA~g03kISB3Q1=Q!xt%!&}F']!&}F-B4g03kgSB5Q>E!1eW&1QArf>Q2^O1Q4T!si$rO2SB6O6QAs!u#&Ar!tu/A!wu+QB6!&Uw%^O2f0O6i3?1ApB213?!tm$vQA}Q!th&t!th&B4Q!tP&`!tP'uf>Q2`!tP,uO2SB7O6QAv!tP'u!tP0!xI+QB7!tP&`!tP%!tK-yQA|!tK'w!tK4b!tK'xf>Q2b!tK,xO2SB8O6QAy!tK'x!tK0x!tK,8!tK&b!tK0!tB&z!tB4c!tB'{f>Q2c!tB,{O2SB9O6QA|!tB'{!tB0{!tB,9!tB&c!tB/!#4V2D!#4V$FQ?G!t]&?E!t]4W!t]&2Xf>Q2W!t]+2XO2SB:O6Q?F!t]&2X!t]/2X!t],:Q?>!ur-2ZQ2gf<f1g03m1f1Q2eQ2eQ4Vf0O5O2i3@2Hr!sb$!+vy$0!#6d4i3A2G1!sv$Ai3B2D!s2%Bi3C3Hms!s3$CpB212Li3D4__rc!s:$D!s}$Ci3E4Hinv!s4$E!,%R$n211100001012!s/$0!'-v$Li3F3Hf!t`%F!sSEG2HR!sR$G!sRC!s+$!0$k%n20!sL-123000i3H1e!u-$Hi3I5Hacc!uQ%Ii3J4Hac!uK%Ji3K4Hsok!s4$Ki3L3Hfb!s3$Li3M3Hv!s3%Mi3N5Hpin!sk%Ni3O4Hsc!vY%Oi3P4Hsc0!s4$Pi3Q3MZm!s3$Qi3R2T!x+%Ri3S3_H!+Ic$Si3T4HGR!,+}$Ti3U3_H!+J4$U!uL7!vF1V3_H7!sS$V!sSEW3_H6!sS$W!sSEX3_H5!sS$X!sSC!sF+0!ss;Y3_H4!ss$Y!sSEZ3_H!{]%Z!sSE[3_H!#CW$[!sSE\3_H!'XV$\!uwE]3_H!+N?$]!sSE^2_H!sR$^!sR?2!zn&3]i3_4HRZ'!s4$_!u0C!t$110!t$9i3`3F!#C`$3`i3a3F!#Cs$3a!|~Eb3F2!x\%b!sSEc3F2!x<%c!sSEd3F2!x<%d!sSEe3F2!x<%e!sSEf3F2!x<%f!sSEg3F2!x<%g!sSEh3F1!}T%h!sSEi3F1!}f%i!sSEj2F!t#%j!sREk2F!s~%k!sREl2F!v%%l!sR?!y<%m4L14!x-%mi3n4L13!y>%n!t6Eo4L1!vf&o!{P?!sT%p4L11!x>%p!t&Eq4L10!tf%q!sTEr3L9!u,%r!sSEs3L8!vj%s!sSEt3L8!uY%t!sSEu3L7!uX%u!sSEv3L6!uW%v!sSEw3L5!uW%w!xBEx5HSPL!#9n$xi3y4_H!w?&yi3z4_H1!y5%zi3{2Ho!s2${!x/+!#6/;|2E!sR%|!sRE}4_H!+]H%}!y1C!sL$S!sLHU!sLHV!sLHW!u<C!sL$X!sLHY!sLHZ!sLH[!u4H\!sLH!#:KC!t`H!#9cE~3A!--h$3~i403A!,ig$40i413A!,li$41i423A0!s@%2i433A0!s@%3i443A01!s3$4i453Z9!sM%5i462C8!s2$6i473C4!tB$47i483C!t5&!~+%[i493SSTpB0149!upCi4:3SPB!sS$:!w9~!w94!vq1!tm=;3SSS!tm$;!sSE<3RTC!sS$<!sS?!ws$4=4B47p!vX$=i4>4B47z!s4$>i4?4B47S!s4$?!tx$Zi4@3AS6!t'$@!yFCi4A3AS5!sS$A!{UR0!wB~!wB&i4B3AS1!tm$B!woe!vm%C3HFK!vP$Ci4D3HHI!s3$Di4E3Hfl!s3$Ei4F3HKF!s3$Fi4G3HIN!tU$Gi4H4HOU!zu%H!w#EI5Hstrm!sU$I!ugEJ3H!{L&J!sSEK3HHD!sS$K!sSEL3HPV!sS$L!sSEM2HW!sR$M!sREN2H!{_%N!sREO3Hsp!sS$O!wpCpB013Xp!#7V|!wy<P2Zs!tr$P!{S~!{S4pB!#KIKZi4Q2MP!tr$Q!w;ER2M!wg%R!tRH!#:p~!#:p3!ulE!u:%S3Hsc!u;$!#?a'!#B0;4T3HS3!sS$Ti4U3HRZ!s3$U!xiEV2H!}4%!#?{'!#<3;4W2P8!sR$Wi4X3P!#K<$4Xi4Y3P!#LK$4Yi4Z2P2!s2$Zi4[3P!#HO$4[i4\3P!#KB$4\i4]3P!#B^$4]i4^4HSP!v8$4^i4_3HFR!s3$_i4`3HAF!s3$`i4a3HDI!s3$ai4b1Y!s1$!'^4$1i4c2m!tS%ci4d5regs!t/%di4e4reg!{I%eo").
Qed.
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

Lemma hc_testA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dregA S p flush sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_HCRC Y regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 62 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 62 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_HCRC) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (hc_pc Y) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GCK R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + 2 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x230c)) : word))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 20; 22; 23; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRg FRgd HF HGA HH.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL H176 HREG EG Hp Hpb.
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0|H0].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_Qh1.hc_testA_c1 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K) (L := L) (G := G) (E := E) (N := N) (C := C) (gzh := gzh); eassumption.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_Qh2.hc_testA_c2 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K) (L := L) (G := G) (E := E) (N := N) (C := C) (gzh := gzh); eassumption.
Qed.

End Walk.
End FXG.
