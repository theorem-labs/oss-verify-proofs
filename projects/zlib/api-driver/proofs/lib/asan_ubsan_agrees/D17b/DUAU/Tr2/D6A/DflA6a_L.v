(*                      (                  ;            D6A/DflA6a_[3567GHIJKLMNOPQRSU]): the AU port of the 11-15 Both
   text (     ), from              's hand-over draft                                  (bundle                    port_r4 +            ,
   retarget_r5 +            , counted     edits, comment addresses as function + offset, decscan r17 0). My edits, proof
   only: the zify line #[local]; the text-local LiaFastL lia; Proof using pins from the pre-speed build's Suggest Proof
   Using (           ); further speed edits are marked inline `             `. *)
(* RETARGET     (                               ,                         ): R1 x1 R2 x1 RX1 x5 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b4 (seat of             ): deflate() on the both image, the gzip trailer's second half, the mid point f + 0x2a1c to the flush_pending call, and the whole gzip trailer (tr_gz2A, tr_gzA), made by                            from the ASan text and the run's file of                   What the both code changes (both-patched.dis l.102088-      , l.102368-      ): the code points; the second half starts at f + 0x2a1c with a1 = strm + 16; pending is read through s0 = x8; GZMID's eight registers; UBSan's pointer checks take 0 < pending_buf from the kit's UBT. The other comments are the ASan text's. *)
(* reloc14 2beaaa10a57d778530393ee4caa32d08 *)
(*                    (ASan deflate() G5, footprint form): the trailer, part 3: the gzip trailer's second half, +0x290c -> the flush_pending call (+0x2b54, ra +0x2b58): four put_byte of total_in, LSB first (tr_gz2A); and the whole gzip trailer, D_TRL -> the call, the state RefDeflateTrl1.tb_post (tr_gzA). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_L () := KReplay.lz_vm "#%I&C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPLD!yb25Logic2eq00C8!yZ[PropExec4getrK!{6D!|K>1Z!|D/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!to_8DSLayout6p_strm!t7=sub!xY83and00!s^<2le!wd@1C!#3pw;cs_total_in!t0y7ds!vPA2lt!tHy:ds_pending!wu=mul!tLy>ds_lit_bufsize!z;_7BitsLib2BR!#4Mm6Segs6a8s6a_segs!#9[xFd!s~yRZ!w}y9ds_window!{u}prev!t+}headI!#3Q>0!vX~_!{R$!t-x<ds_hash!t1$!#<<9x00I!|w[4LibA5ExecF7mstepsF!#=2gmkst!}mu7s6a_romC>!t$l8DflA6a_L3FXG4Walk8gz2_po!u6p!t4'H5TCALL!#5nf6BR_out!#=vg;dsl_scalars!swh:dsl_arrays!{~l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#?L&_bufC!#D&7notK!#PZB2!vDf5cell!xyi8p!#;N%!u/<3nat!#JT3!sE2!#F5l6ZIface7arr_len!s~xget!#JCjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#8pn<DeflBlkApi6a:zsl_outA!#UKo!#Dw+6RZmisc!t&x3CST!t#x<region_fact!x7i6zp_out!#M>;6of_natC!#4s;length!#O/ycs_out_!#G]{<cs_avail!#?,c!vn'5zp!#SX{8cs!}&t!yr,5dsh_K!t%x9dsh_flush!#aQx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!#31%s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#Bpd!}3'8z!#Cf%I!#cX<0!#@F;4list01I4!#5a%9micromega:ZM!s1';!#5v$!tp$!#m>=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#m<72eq01!yR=bool!}$?!sF$1!tZA=!tZ0!sR6!|B&4f!{,5!ts&or!}AB3!sD@!w8F5!#XwnRtCellsA9rt_c!s0$!#7fjShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#<r14rwin!t%n4DS6a@ds6a!#Vx/!#V=d4cell!tws<!tw/!t's9!t'$wrap!#jo|!t+$!#S4kadler!#J7|!t,%!t|g<zsl!#xj+!#J-v8apart_ij!#7t5;ZifyClasses;rew_iff_rev!#_F2Peano2lt!siB5mkrelI!#]B?!#}334Znat5Nat2Z6inj_lt!#=QH5!wF_:FillWinMem5!v>$!uh,5Lists7ListDef3nth!#<a<prod00!#Hg_@!#Y~,_free:zr_!#Jm%K!tGA!#a,s3arr!$,Z@;bv_unsigne!#yix5UBT_dI!t%m7TrApi6a3UBT!$7Jo!t#'6ubt_S8!#Zs<modulo!tH|1!t$v7ubt_pb!t%w8ubt_win!t&w9ubt_strm!t'~rm8K!#3296Forall02I!#>c^!$6c$8sidecon!#3e^!st/c_deno!#_]_9!sr%Tac3mkE!#c';3app!#UMA2!tUi6NoVa!#q?`!ss,2F0!v;jF0'K!xoo5!st_!$=J,4expr0:!stp3!stp2!stp1!wLp1K!$MY?5Instr;branch_!sX'!#T9?2!sxT!xxq8!stp=!w4p3!stf6!#A|$!x$V!zFq;!#A_n!#UW$Sym6sh0_rd!$5Qd3rdnC!ufi2ed!$&_C1!$W1:?!s<26BvBase=bytes_le_to_Z!#7Ih=symex_read_le!$+{78eq_ind_r!#C^;9mod_small!sI<7div_mo!$L|<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#LI;:comparison!$L~=7!sL%eK!#b3?!#l5/2!#ODC5Psatz!#i87!sO8!sxL4!#b9=3Pol!$T%A3!t6K5!sOK7!vVN1!sRN!#k{F7!#SlH!#eeE4!#g-75False!yR>4lxo!|l=3ltb!}O85proj2!#N+<ltb_ge!sFAlt!#79w<sh_!#Yc$sub!|B=ad!}5$!#JdB1!#Ine9scs!#Ion=!tj%_of_rev!#nc73and!u2a!t=,7pins_okI!#<}n0!#;3jvv!u\i8vb_go!#L7k8f!sup7rg!su$I!#Bol!#a9>9is_nonneg!#bJ59SatDivModCZ_div!sP&!sWJmod!sW2!}Y;>pow_pos!sNC:pow!sJ'!v=e7flat_ok!#S`<snd!t6f6sok!t5@fst!#C'J>Riscv!sE+8store_ok!z:i>!#C-$!s{'!#9^2!#hd%e!#gzEe!#i0A7!#is%!sMB9and_morph!#Dc8!#j]$fl!smB6mkapp2!sLB3in!#kz68ZifyInst7Inj_Z_Z!#k[Dapp!#;W<to_na!#8ni8!#33%!#4&\!$Z~,6acc_in!sqg<rng_acc_litZ!$Z'~k4FRzd!t0~!t0$s!t0~alk3FRf!t/~!t/$s!t/~!t/$z!wK~!wK$p!wK~!wK%p!#IiM!#LJC2!sGC3!~a_7!~a%F7accs!#8Na!sr'8run_accs!#[Re3cfg01!#@Re5aview0!#gRi;entry!%+o$!vQg<symexF!$8R%!ude9sym!%-]%!v[g6s!uf$00K!srm!tfg!u]-!#p|f3run!$r:=N00!#|S@5bv_eq!#E$freg!}Dc!w5+_reg!#Jri6reg!#=p^!#Kg0chang!$hC`!st-sr_pi!$ko`!#31&sr_i!#I#ginv!x4i4s_pc!snf9mem!#VVd!vF+_log!#i?[7CatExec6wbytes!#h,RZ_to_le_!sc&!#IL56!#g1$!$Dcn!$v\&9DI_pbyteT!$9byput!uP$!u3w<!$@e&putT!v<xAF!v<'!u5wframe!t/&!$MF9x01!#m4;tra!#3,g6s!$o9c!#4m+:!#6X$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*            #[local] (           ) *)
Unset Lia Cache. Unset Nia Cache.
(*               (proof only): the text-local LiaFastL lia (as            's ASan editions) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_H. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateTrl1.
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
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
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
Proof using HL.   (*            pinned (           ), the Section names this proof uses *)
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
(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runC_open = runC with symexF_open; runC_tail = runC's own tail *)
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
(*             (    speed,       sdcp1b): ob_acc / ob_sc cut after their symex_cbn (which makes the goals) *)
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
(*               (proof only): run_cfg with symexF left open (its six obligations closed at the call sites) and its
   post step run afterwards on each goal (dfl_post): the same tactics in the same order; each wrapper W gets W_open
   right after its own definition (its cfg may be defined between run_cfg and W) *)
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
Proof using .   (*            pinned (           ), the Section names this proof uses *)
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
Proof using .   (*            pinned (           ), the Section names this proof uses *)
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
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.   (*            pinned (           ), the Section names this proof uses *)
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
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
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
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Abbreviation TREG := (DflA6a_H.TREG S p flush sp).
Local Abbreviation TCALL := (DflA6a_H.TCALL S p sp).

Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TR" g; fail end.

(* from the mid point: DflA6a_I.GZMID's eight registers *)
Local Ltac tr_run3 dirs rds vbx pvx :=
  run_cfg DflA6a_H.dfCA8
    [(10, EAdd (EVar 32%nat) (ELit 16)); (13, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
     (11, EAdd (EVar 35%nat) (ELit 16)); (2, EVar 33%nat); (21, ELit 2147450880);
     (8, EAdd (EVar 32%nat) (ELit 40));
     (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880)); (18, EAdd (EVar 32%nat) (ELit 48))]
    300%nat dirs rds vbx pvx.
Local Ltac tr_run3_open dirs rds vbx pvx :=
  run_cfg_open DflA6a_H.dfCA8
    [(10, EAdd (EVar 32%nat) (ELit 16)); (13, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
     (11, EAdd (EVar 35%nat) (ELit 16)); (2, EVar 33%nat); (21, ELit 2147450880);
     (8, EAdd (EVar 32%nat) (ELit 40));
     (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880)); (18, EAdd (EVar 32%nat) (ELit 48))]
    300%nat dirs rds vbx pvx.

Local Ltac open_t HDI HAF :=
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
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C48 := fresh "C48" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (ds6a_wrap _ _ _ _ Hsc) as C48;
  let Z96 := fresh "Z96" in let Z16 := fresh "Z16" in
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96; pose proof (zsl_total_in s6a_segs _ _ _ _ _ Zs) as Z16;
  unfold cell in C16, C40, C48, Z96, Z16;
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

Local Ltac pb_step D D' Pk c v :=
  pose proof (DflA6a_H.DI_pbyteT ROM mem S p zp ds flush ra sp K HA _ _ _ Pk c v D
                ltac:(rewrite ?DflA6a_H.pending_putT; lia) ltac:(rewrite ?DflA6a_H.pending_putT; lia)
                ltac:(rewrite ?DflA6a_H.pending_putT; lia)) as D'.
Local Ltac af_step G G' Y Pk c v :=
  pose proof (DflA6a_H.AF_pbyteT ROM mem S p zp ds flush ra sp K HA _ (ds_strm Y) Pk v c G
                ltac:(lia) ltac:(lia) ltac:(lia)) as G'.
Local Ltac fr_step Fr Sp Fr' Sp' Pk c v :=
  destruct (DflA6a_H.frame_pbyteT ROM mem S p zp ds flush ra sp K HA _ Pk v c _ ltac:(lia) ltac:(lia) Fr Sp)
    as (Fr' & Sp').

(* total_in's four bytes (the second half of RefDeflateTrl1.tb_post) *)
Definition gz2_post (Y : deflate_state) : deflate_state :=
  let t := cs_total_in (ds_strm Y) in put_byte (put_byte (put_byte (put_byte Y t) (t / 2 ^ 8)) (t / 2 ^ 16)) (t / 2 ^ 24).

(** * +0x2a1c: t, >> 8, >> 16, >> 24, to the flush_pending call *)
Lemma tr_gz2A : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 48) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 48) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + 4 <= PBL ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2a1c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (gz2_post Y) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ TCALL R regs.
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses *)
  ltac2:(KReplay.run1z (kr_t_DflA6a_L ()) [] "#GAXp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Df2f1f0O<g008JS1E!sY>Q1Df2O8g009eS1F!s>$f3f5O3g00;?S1G!sc,5flush!sI%4O5g00<XS1H!uL%=2S1If8g00>9S1JQ!vY$>\S1K!vG$!vl$LO1S1Mg00?:S1Ng00?VS1OQ15Q1MO2dO3O2g00@9S1Pg00ACS1Qp,1SQ1KQ!vw%RO2S1SO1S1TO3Q!tI$Q1If9Q!t?$!sN$1!t=$1!wa+UO1S1VO1S1WQ1NQ!t=&W!t=&Q1PQ1Qg00A`S1XQ1Sg00B=S1YQ!u-&!sl&Z!t&'!s6&[O2S1\O2S1]!sP'!s%M1!s%O!t?&^O1S1_O1S1`O1S1aO1!s$5S1b!s=7!sE,c!s,%dO2S1eO1S1f!vd/:!vd1!wx$gO1S1h!vW-h!vW3BZS1ip,1pO1Q!wf%jO1S1k!t$/;!t$'Z!sp-Z!sp,g00CfS1l!yq$!vn-;!t~%mO1S1nO2S1oO1S1p!t%/<!u'1!yx$qO1S1r!t9-r!u'/dO1S1s!sj/=!sj-!}{$t!sb-t!ug0!zM+!to%!t=$uO1S1vO1S1wO2S1xO1S1y!t-/>!tr1!vr$zO1S1{!t6-{!t60Q1X!t<52Q!{4%|O1S1}O1S1~O1S20O2S21Q!zM$22Q1dO2O1S23!tQ/?!tQ-!z@%7O1S24O1S25O1S26!tY,26!tY-21O1S27!~m$DCS28g00D^S29g00E:S2:g00EXS2;g00G:S2<f<!w{$2=!~&$HXS2>Q2=Q1YQ!|S&;O1S2?O2S2@O2O2Q29Q!sl$I4S2Af=O1!s:%1QQ2Af>O1!s[$!t|$B!sy$JUS2Cg00K2S2Dp,2dsO1Q2BO2S2EO2f>Q!#6,KQ1DfAf@f?O<Q!uO$LWS2Fg00M^S2G!~6:1!}|@|O1S2H!}-22IO!}C52J!#3?<1Q2IO1S2K!s\5L!te<!sT7Mg00O9!uy>O6S2N!vG1Q2EfAf@O;!v2%PQS2O!voNBfAg00QiS2Pf@O1g00SIS2Q!s2&TgS2Rf@O1Q2<f@O1O?Q28Q1Hg00VES2Sg00VcS2T!sI%T!xM&O3!sL%Q!sG$XCS2U!sG%U!sG,!sD$Q2D!s?%!y/'O3O2O2!yN$YfS2VQ!#<v$2VQ1BQ1B!uY%Z@S2WQ2Gp,3RNGg00[NS2Xp,2fxfG!|G$<!w<-!xo22!s+4!s%$25!wN/Y!wa3!s?'ZQ1NO3S2[fDg00\US2\O5Q!tK'1!tK4!t<8!s//!x|+!~9$]!t4%^O1S2_!tR9!sH%`!tV&af0Q2\O5S2bO4!w;$!|[OEf0g00]oS2cfCO1!|e$Q!#?eC0O8S2d!sQ$!#?f%0fF!xa&!#?d90O5S2eg00_US2f!t--spf1fGO5!xd%O2O2i201MpB0120O2i211R!s3$1O2f0Q2FQ2GQ2JQ2LQ2MQ!{q7CfB!{q$Q!{lPEfDQ2PfCO1Q2Q!s,%R!s,%<!v8$?!{7+Q2T!s?%!{S6Q2U!sB%!{N7C!{N7!twTFfEQ2PfD!tw%!s,$R!s,%<fD!tw4D!tw>D!tw;D!tw5Q!}@7Q!};-!{i+KQ2[fH!zR$Q!zRXIf0Q2cfG!zM'!z$3J!u=%2eQ!y_5K!y_/!yZ'!yU/!w0OHfGQ2PfF!w0%!s,$R!s,%<fF!w04G!w0>G!w0;G!w05g00`o!{KDIfHf5!#;L&b:S2g!sY/fI!sR'fHO8!sK%cKS2hQ2G!sB%fH!w`$g00d[S2ifHO1!s5%f8S2j!sM'p!sM,gGS2k!tY+fI!uX$g00hTS2l!sz%g00i^S2m!wf&lfIg00jlS2np!#ED$2EO3!#KB$l?S2oQ1HQ1A!sw&0O1g00lXS2pQ1@O1S2qO3O1S2rQ!sP'fKf1O1Q!s?%!#N8$i221xpB112!xd+!|e-!v21J!v2+I!v2$Q!v,%!s=$fI!zg%2ifI!v$$Q!u{%J!sV&!sC%!uv-!zC'l!sf%Q!ul-JQ!ug3Q!u;/L!u;4!u65!||MPQ2[fM!||^N!||%L!||;O!||>P!||C!wG1L!wG+K!wG/M!wG$L!wG+L!wG/M!sV$L!wG5M!w6+M!wG3M!wGAO!wGH!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!y3MTQ2[fQ!y3^R!y3%P!y3;S!y3>T!y3C!v}$P!v}$O!v}+P!v}/Q!v}$P!v}5Q!vl+Q!v}3Q!v}AS!v}F!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!xTMXQ2[fU!xT^V!xT%T!xT;W!xT>X!xTCifS!vh/U!vh$T!vh5U!vW+U!vh3U!vhAW!vhD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!x3M\Q2[fY!x3^Z!x3%X!x3;[!x3>\!x3C!v\$X!v\$W!v\5Y!vK+Y!v\3Y!v\A[!v\B!t61Z!s}+Z!t63Z!t6A\!t6>!wjM`Q2[f]!wj^^!wj%\!wj;_!wj>`!wjC!vG-\!v6+]!vG3]!vGA_!vG@!sh$^!sy3^!syA`!sy<!w@MdQ2[fa!w@^b!w@%`!w@;c!w@>d!w@Clf`!v23a!v2Ac!v2>!sf$b!sfAd!sf:!vpMhQ2[fe!vp^f!vp%d!vp;g!vp>h!vpEd!uwAg!uw:fN!#OIPgffQ2PfeO1Q2Q!s,%R!s,%<fe!#OI%g00m:S2sQ2Gfgg00nCS2t!tj&1KQ13O1g00oQS2ug0100S2vO1g010OS2wQ2SQ2PffO1O2g011gS2x!s:/O7!vD$!t''13?S2y!t''ZQ2u!s%$v!#[:$zQ!sw&Q!sc%Q!sr&Q!sr94KS2{!sr-!se+R!se1R!se-g015WS2|!sj$Q!#m>&!v\&1SQ2<!sS$6!sQ%6hS2}!sQ$!sH$!sD'4!sD%87S2~!sA23!sA%9ZS30!wnNhfg!sh'<g01;6S31!sL$!vg&!uz&!uB&!sQ'!y|-!#3tNmQ2[fj!|&^k!|&%i!|&;l!|&>m!|&C!xM$iQ!zA3!y>'!xR'Pfh!xR/!s5&!y9/jQ!z$0!ys-i!ys1i!s`6!yn:!s`0R!s`0!yi$j!yi9i!yi&Q!yd%j!yI+i!yd&Q2~!s<2!v`$!yZPkfj!sc'<Q!yU-i!yU%!s,$!u%$!sL'!yU2!ut'k!vV<j!vV1j!vV3k!vV<!s`0R!s`0!vV$k!vV9j!vV1k!v@+j!vV-!s<1!vVUlfk!sc'!vV0j!vV%!s,$!u%$!sL'5!}'WqQ2[fn!}'^o!}'%m!}';p!}'>q!}'Hm!xg<l!xg1l!xg3n!xg<m!xg1m!xg3n!xg9m!xg1n!xQ+m!xg-!s<1!xgUofn!sc'!xg0m!xg%!s,$!u%$!sL'5!|=7o!ur<n!ur1n!ur3o!ur9n!ur1o!u\+n!ur-!s<1!urUpfo!sc'!ur0n!ur%!s,$!u%$!sL'5!{YUuQ2[fr!{Y^s!{Y%q!{Y;t!{Y>u!{YHq!x'<p!x'1p!x'3r!x'9q!x'1r!wm+q!x'-!s<1!x'Usfr!sc'!x'0q!x'%!s,$R!s,%!sL%5!zu0!u6$s!u69r!u61s!tx+r!u6-!s<1!u6Utfs!sc'!u60r!u6%!s,$R!s,%!sL%5!z9SyQ2[fv!z9^w!z9%u!z9;x!z9>y!z9C!wG$u!wG9t!wG1v!w1+u!wG-!s<1!wGUwfv!sc'!wG0u!wG%!s,$R!s,%!sL%5!yU-!tf$w!tP+v!tf-!s<1!tfUxfw!sc'!tf0v!tf%!s,$R!s,%!sL%5!y,Q}Q2[fz!y,^{!y,%y!y,;|!y,>}!y,C!vw$y!va+x!vw-z!s<+y!vwX{fz!sc'!vw0y!vw%!s,$R!s,%!sL%5!x]+~f{!tK+z!tKX|f{!sc'!tK0z!tK%!s,$R!s,%!sL%5!xBNp+01BQ2[f~!xE]p+01@!xH%}!xH:p+01A!xK=!tT$!xNC~f}!vh+|!vhW!tv%~Q2<!tv&!vk-}!vk%!s,$R!s,%!sL%!vk$!t6UA!t;$Q2<f~!t93~!t9%!s,$R!s,%!sL%5!w|PFQ2[p+01C!x#aD!x#$!wG%!x&=E!x&AF!x&B!v\SC!zU&<!yN%!v_1!tz&Q2Q!s0+R!s0+<!u@'5g01<!#[2C!$3J'ra!tR0,2HH!v'&8Q29p,1K!sF$O2S32!s7$2sp!$@R,aO1S33O2S34O2O2S35!sb+Q2:p,1SO2S36!$@V$p,!$CL2!$7l1zO1S37!$7;338O2S39Q34O2S3:O2S3;!t5'>Q2:!#UK'O2S3<!$Aj&!#U_&2CQ1Z!$,Y,2S3=O2Q!u#'>!u#/!#L8'O!$BY'!#LI&!s[0?!s[1{!s[3{!tJ1U!tJ-@!sm-A!sm1n!u<,B!sp'!#`|,2S3C!uz&DO2S3E!sd0!#>T&O2S3F!sd&!$KV+!w;2^O1S3GO1S3HO1S3IO1S3JO1S3KO2S3L!t4&MO2S3N!t4/g01>1S3O!ya$!ug-!s8+Q1Qg01?=S3Pg01?]S3QQ2Sg01@=S3RQ2<!v$'!tv$SO1S3Tg01A^S3U!sD/S3VO2S3WO2S3X!vN+Y!tW/CAS3Z!tW->!tW$!s8'!#H`$g01DLS3[!t%1\O2S3]O2S3^!t%+_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3f!#5h%5Q3f!#4`OK!#4`%H!#4``I!#4`'G!#4`=J!#4`@!$7pB!uT&8Q3;Q3e!u]PO!u]&L!u]aM!u]+K!u]>N!u]AO!u]C!uT%8Q3>Q3d!u]PS!u]&P!u]aQ!u]+O!u]>R!u]AS!u]C!uT%8Q3?Q3c!u]PW!u]&T!u]aU!u]+S!u]>V!u]AW!u]C!uT%8Q3AQ3b!u]P[!u]&X!u]aY!u]+W!u]>Z!u]A[!u]C!uT%8Q3EQ3a!u]P_!u]&\!u]a]!u]+[!u]>^!u]A_!u]C!uT%8Q3NQ3`!u]Pc!u]&`!u]aa!u]+_!u]>b!u]Ac!u]C!uT%8Q3YQ3_!u]Pg!u]&d!u]ae!u]+c!u]>f!u]Ag!u]CYQ3_g01Ekp!#Ejd!#@x$D!#?^%Dp,1KO2O2g01GF!t,j!sO'O2S3gQ29!s6'Q1K!$g1$3!sA$i!tD$He!tD^A!tD'g01JBQ!$ft%!uJ%S3jO!#H>61!#GK%kO1S3lO2S3mO2S3n!t\$K\!t\c>!vs+g01M9!uSdg01N\S3oQ3j!uN'p!{Y$op,1Sg01P4S3qO2S3r!s=%!#I,+3=O2S3s!s='!#HU-S3t!s='!#H7&3@O2S3u!s='!#G\0v!s=&!#G5&g01Q>S3wO2S3xQ3o!#F=,!#EH$yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40!#D6%pQ40!}mO20!}m&m!}man!}m+l!}m>o!}m@20!}mC!uT%8Q3rQ3~!u]P4!u]%21!u]`22!u]'20!u]=23!u]A4!u]C!uT%8Q3sQ3}!u]P8!u]&5!u]a6!u]+4!u]>7!u]A8!u]C!uT%8Q3tQ3|!u]P<!u]&9!u]a:!u]+8!u]>;!u]A<!u]C!uT%8Q3uQ3{!u]P@!u]&=!u]a>!u]+<!u]>?!u]A@!u]C!uT%8Q3vQ3z!u]PD!u]&A!u]aB!u]+@!u]>C!u]AD!u]C!uT%8Q3xQ3y!u]PH!u]&E!u]aF!u]+D!u]>G!u]AH!u]C!uT$1Ng01RLS41p-0p-0!#Wc$RhS42g01SHS43O1g01T4S44Q!s3'TS45Q2Sf1O2S46g01U2S47Q2S!sE$UPS48g01V4S49!s;'V_S4:g01W>S4;Q4;g01W^S4<g01X>S4=Q!sQ&Q4:Q!sG$Q!sB%bS4>!sB:YFS4?!sB7f3O6S4@g01YjS4A!se:ZNS4B!uf%[9S4C!s1&\S4DQ2SQ13O2S4Eg01\?S4FQ2SQ38O2S4GO3S4Hg01\bS4IQ!sA%1dO2S4JO4g01]IS4KO7O7Q!u19Q!u+:4O6S4LQ!u#9Q!tz$Q4HQ4Ig01]iS4M!s7$!tM%ZO2S4NQ10Q3kO1O3S4OO4Q4KO7S4P!tZ$2pQ4;O1Q4PO8g01^L!t4,<O2S4Qg01^nf0f2g01_`S4Rg01`:S4Sg01`ZS4TO2S4UQ1HQ!s9$a:f0f2O2Q4TO3dg01afQ2SQ2:f1O3O4S4Vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zb$6i274__p!s4%7i284__p!z~%8!zi/bES4WQ28f1!#aJ$f0!wm&X!%&g$2Q28f2Q29Q4XQ3mO2S4Y!s=%!sT$1!sT&Z!sB$!$ER,6!s+$7!s+$8f0!sU$!%3-~11!se4m!#hZ,4[!#hm2!s$SS4\p,1SO2Q36p,1SfGO4i297__arith!wJ$9i2:;liafast_de!wn%:Q29Q39!v?$Q1NQ!#31,Q42!~r$Q!~z&Q46Q!~f&Q48!{,9!~H8!|8<@!{uBC!s+$E!{m&3KO2S4]O3S4^Q4IQ4J!{k&!}B>!}#C!so%!|\,_!|\1_O8Q4QQ4V!{L%!{@%!{7%!{/%!{#%!zw2Q!zr4!u0$`!zr4`!zr&a!zr1!sT$b!zrF4\!#kh,Q3F!s4+f4O!tu%9!xS-L!xS8!xV5g01b_S4c!sA$5Q2Sf2O2S4df1g01c=S4e!vm$O4S4f!y#rL!y#Ig01c[S4g!s4$!#7v$!%>K%2S4h!yE&2BO2S4iO3S4jO3S4k!yJK!#7f85O6S4l!tnBk!ye2m!ye1m!yeCi2;4__x!#5`$;!ys9!yv+!yH'0Q2Cf!%6c%4nO2S4o!z$-3!y?$o!z$&p!z$02Cf2!s^&qO2S4r!z29;!z88!#s`+Q3B!${_+!s>+f9O5!zB4C!t0%+02F!%-9Cp+02!$xL$g01d>S4sp+02JO!${C$1e\S4tQ2G!s;$p,1SQ3q!#Bp$!s=,!#UP/!sB4y!sB>!#UZ,!sB4!#U_,!sB3!#us'3w!sB%!ww%29!#Ue+!#B6$u!wK&2!s5%vQ3XO2S4w!#ys$!}$%xg01g0S4y!t,&Of4f3O4!wf%S4z!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%hCS4{!tu,!%CS&DO2S4|!s6$!w:$O2S4}!u0$g01iZS4~!w:,!uB-Z!uB/5!y$%vQ3^O2S51Q!th1!t`%!tZ/k=S52!wf53Q28Q!s?+!$\@/!s?-!#YM/3!#}B%3]O2S53!sK&K!#wX,3]O3!tV%!#GV+!s$3!#I|OP!#I|%M!#I|`N!#I|'L!#I|=O!#I|@!$}jB!|@%!$}:%!zd+M!|;9M!|;>M!|;>M!|;>M!|;>M!|;;4uQ4wQ4xQ!{_+R!{_054!yu>Q!{L+MQ4|Q!{3&Q!{-%M!{-/50Q51Q!ssA!yf%M!ze;M!ze;M!ze3!zZ+N!zZT!vQ-N!x$9N!x$>N!x$>N!x$>N!x$>N!x$MS!x$15!x$HN!x$5N!x$65!x$EN!x$;N!x$;N!x$<O!x$P!#3ZOT!#3Z%Q!#3Z`R!#3Z'P!#3Z=S!#3Z@!%+9B!xt+P!zK9Q!zK>Q!zK>Q!zK>Q!zK>Q!zKMV!zK16!zKHQ!zK5Q!zK66!zKEQ!zK;Q!zK;Q!zK<R!zKR!vO-R!wg>R!wg>R!wg>R!wg>R!wgMW!wg17!wgHR!wg5R!wg67!wgER!wg;R!wg;R!wg<S!wgN!#32OX!#32%U!#32`V!#32'T!#32=W!#32@X!#32JT!z2>U!z2>U!z2>U!z2>U!z2MZ!z218!z2HU!z25U!z268!z2EU!z2;U!z2;U!z2<V!z2P!vM-V!wI>V!wI>V!wI>V!wIM[!wI19!wIHV!wI5V!wI69!wIEV!wI;V!wI;V!wI<W!wIL!~SP\!~S&Y!~SaZ!~S+X!~S>[!~SA\!~SKX!yl>Y!yl>Y!yl>Y!ylM^!yl1:!ylHY!yl5Y!yl6:!ylEY!yl;Y!yl;Y!yl<Z!ylN!vK-Z!w'>Z!w'>Z!w'M_!w'1;!w'HZ!w'5Z!w'6;!w'EZ!w';Z!w';Z!w'<[!w'J!}oP`!}o&]!}oa^!}o+\!}o>_!}oA`!}oK\!yN>]!yN>]!yNMb!yN1<!yNH]!yN5]!yN6<!yNE]!yN;]!yN;]!yN<^!yNL!vI-^!ve>^!veMc!ve1=!veH^!ve5^!ve6=!veE^!ve;^!ve;^!ve<_!veH!}3Pd!}3&a!}3ab!}3+`!}3>c!}3Ad!}3K`!y0>a!y0Mf!y01>!y0Ha!y05a!y06>!y0Ea!y0;a!y0;a!y0<b!y0J!vG-b!vGMg!vG1?!vGHb!vG5b!vG6?!vGEb!vG;b!vG;b!vG<c!vGF!|OPh!|O&e!|Oaf!|O+d!|O>g!|OAh!|OKd!xjMj!xj1@!xjHe!xj5e!xj6@!xjEe!xj;e!xj;e!xj<f!xjFg01lX!sS$!v~++02ep+02IO5g01n9S5A!#3G&Q1S!%KY&!s%/zO1S5BO1S5CO1S5DO1S5EO1S5FO1S5G!u0+!sw$oA!xH$!t=/fp+02JO5Q!t8+gQ1xQ5GQ2!sS$f!sa%20^p+02h!sa/gp+02K!sa/hQ21Q5Cg0228!sH$!sc&3V!sG&i!x{+!z]&1S!$tE$2hO!$X_%7!su,i!$n^6~O1S5HO1S5IO2Q5Gg024e!sk,!t@&6D!yj'!t@<i!t@%d!t@/jQ1j!ur$;!sK,!sx&7VS5Jp!$RK\HQ2v!%JG'1NQ41g0294S5Kg029_S5L!sG-O2!#vH%1K!$&#&5Mg02:7S5Ng02:\S5O!{D$LQ3PQ2>g02;;S5P!sj$:Q4R!{d$:O2S5Q!tD,!%Ku%!sD%!t%-RO<!$2|4!$,,$!$,$+!$&H?F!t>,Sg02;]S5T!$;5&!t6,U!$&h%!$&T:Q5Mf0!$$3$O4i2>7!$55%!s9$>!vT%Q5KQ5L!%N1+uQ5GO1S5V!vR%!uZ'1K!&1L$5WO2S5XQ5NQ!vP1Q5P!v745RQ5VQ5W!v@&!sb%Y!v;c5UQ!v'+!sy%Z!u~DX!u~,!us%O@g02<DS5[g02=QS5\g02=mS5]!#5>$O2S5^Q2vg02>Mp,1K!z]%!zB%!zb-O6S5_g02?fS5`!#5y%2:Q2:O4S5aO4S5bQ5\Q5^!v;+5_Q!s?%cO2Q!{ie5D!x61vQ5D!{U+3hO2S5d!wt:!{A$5QQ5DQ3h!wj&!sX%e!wjdS!wj,!sy%f!wjDd!wj3!uO05DQ!zR'3h!xf&g!uO9!uF%5e!z;&!z0ffQ5TQ!y}Fg!u93S5hO@Q5[Q!xu+5D!xp,i!xpiE!xp4E!#5G/UO1S5jO2S5k!xxCEQ5j!}d'!sX$l!xxo!sy%m!veDk!xxAE!xx+5j!xx&n!xx:!uF$5l!xxmm!xxJn!xx5o!xx3E!xx,p!xxf!#3f&D!#8#7!~t'!#7B&!}L%q!#7oL!|c&!#7dh!~mFq!xs4!|Z+cQ!|Ih!v8'E!vO9E!vO1!z{%r!vOM!z:&!vOj!|DEr!vO5o!vO,!yxf5D!vJ3!s8$!#7;+!v@$s!#7;B!v6kf!v6Js!v6=i!v6$p+02o!#O]R32p+031p+030!#O[%!&H^C!s],!&HdTp+033!sg$!%?=$31O!%?=%!s0%R!s0+<!s0&!&Bs0!sE+!&Bv8!sE+!&By5!sB+!&I#4!#StL3!$l&%3!$l&`3!$l&'3!$l&=3!$l&@3!$l&B!x9I4!wZ$!x9Y6!v%&P!u@&!x9&4!x9+4!x9+4!x974!x9A4!x9>4O!&N:e!w'$!u?$!u:&5!u:+5!u:+5!u:+5!u:75!u:A5!u:>5O!&NU\p+03!$pp%3!$pp`3!$pp'3!$pp=3!$pp@3!$ppB!w]S9!t^$!w]&7!w]+7!w]+7!w]+7!w]'2s!#T`$39!#ZS+1!%w49!ue'!%w7+!s8+!%m?,!ss&!%m|8!si4Q!si>!%f48!si4R!si3|!si+!#WY9!sT$!%_g+!sR$!sI$!sE-!#_G$~!sB8!xD$!%P=Q3:!uL&!sl+!%P=138!wx+8!wx+8!wx+8O!%ws5!|c/9!|cA9!|c>9!|cb!$wv%3!$wv`3!$wv'3!$wv=3!$wv@3!$wv?!#at$f0!y},;!{]I:!{]4:!zr6<!{]?;!{]4;!si9!{]=;!{]4;!{]6<!{]<;!{]4<!{A/;!{]1!sB4!{]X=!uL&!sl+!{]3;!{]+;!{]+;!{]+;O!&$R:!t'$!w7?<!w74<!w76=!w7?<!w74<!w76=!w7<<!w74=!vs/<!w71!sB4!w7X>!uL&!sl+!w73<!w7+<!w7+<!w7+<O!%{J3!#3l-=!#3l@=!#3l==!#3la!%&,%3!%&,`3!%&,'3!%&,=3!%&,@3D!#3lP?!zf?>!zf4>!zf6@!zf??!zf4?!zf6@!zf<?!zf4@!zJ/?!zf1!sB4!zfXA!uL&!sl+!zf3?!zf+?!zf+?!zf+?O!&'28!t%$!vJ?@!vJ4@!vJ6A!vJ<@!vJ4A!v-/@!vJ1!sB4!vJXB!uL&!sl+!vJ3@!vJ+@!vJ+@!vJ+@O!%~]1!~0/A!~0AA!~0>A!~0b!%2X%3!%2X`3!%2X'3!%2X=3!%2X@3H!~0QC!yy?B!yy4B!yy6D!yy<C!yy4D!y]/C!yy1!sB4!yyXE!ta%!sl,!yy3C!yy+C!yy+C!yy+CO!&,X6!t#$!u]<D!u]4E!uA/D!u]1!sB4!u]XF!ta%!sl,!u]3D!u]+D!u]+D!u]+DO!&%^/!|V/E!|VAE!|V>E!|VbL!|V&I!|VaJ!|V+H!|V>K!|VAL!|VI!y4'G!y4<F!y44H!xp/G!y41!sB4!y4XI!sq$!sl-!y43G!y4+G!y4+G!y4+GO!&/l4!s}%!tk-H!u/1!sB4!u/XJ!sq$!sl-!u/3H!u/+H!u/+H!u/+HO!&+<,!{;/I!{;AI!{;>I!{;b!$yG%3!$yG`3!$yG'3!$yG=3!$yG@3P!{;I!x^'K!xB/J!x^1L!sB/K!x^[M!sq$!sl-!x^3K!x^+K!x^+K!x^+K!x^/!tf%M!tf/L!tf[N!sq$!sl-!tf3L!tf+L!tf+L!tf+LO!&-J'!zD/M!zDAM!zD>M!zDb!$t1%3!$t1`3!$t1'3!$t1=3!$t1@3T!zDI!x=$O!x=/N!x=[!wo$P!sl&O!x=6O!x=+O!x=+O!x=+OO!&3aZ3R!w;&<!vR,!tH1P!tH+P!tH+P!tH+PO1O5!y]3Q!y]AQ!y]>Q!y]b!$n\%3!$n\`3!$n\'3!$n\=3!$n\@3X!y]H!wwS!w$$!#=R&R!ww6S!ww+S!ww+S!ww+S!ww2!#_b,TO1O2!$D8'!sF0Q!sF,!xG9!#Hc,!sM&U!sM2g02@FS5tQ!&,O$!sO&1Q3\!so/1QQ3PQ3QQ2SQ!&/A$!sO'O2O1S5uQ!&/9$!s<'S5vO2Q!wP+9Q2:Q!s9$29Q3TQ5u!wH,!#5E4U!zfAU!zf>U!zfb!$jo%3!$jo`3!$jo'3!$jo=3!$jo@3\!zfH!yF5V!yFBW!yFIW!yF9Q!yA/W!yAKW!yA,w!yA,!s<$S5x!yA5x!yA,w!yA:!uH-X!uHIX!uHFX!uHKX!uH,y!uH,!s<$S5z!uH5z!uH,y!{a=Y!{aAY!{a>Y!{ab!$ha%3!$ha`3!$ha'3!$ha=3!$ha@3`!{aU!xw$Z!xwI[!xwF[!xwK[!xw,{!xw,!s<$S5|!xw5|!xw,{!{?>R!va'!twC\!twK\!tw,}!tw,!s<$S5~!tw5~!tw,}!zn;]!znA]!zn>]!znb!$fD%3!$fD`3!$fD'3!$fD=3!$fD@3d!znU!xN$^!xNF_!xNK_!xN+60!xN,!s<$S61!xN4!s9$!xN%60!xN2!tN/`!tNK`!tN,2!tN,!s<$S63!tN53!tN,!yt:a!ytAa!yt>a!ytb!$ci%3!$ci`3!$ci'3!$ci=3!$ci@3h!ytK!w}/b!w}Kc!w},4!w},!'s;$65!w}55!w},4!w}3!t/8d!t/,6!t/,!s<$S67!t/57!t/,6!y+7e!y+Ae!y+>e!y+bl!y+&i!y+aj!y++h!y+>k!y+Al!#3zM!w^8f!w^'!w[,!s9&!wX2!sE+g!sE&!wd%!sx5!sF&!s&$2!sf6h!sfBh!sf,!xc3i!xcAi!xc>i!xca4!&4x%3!&4x`3!&4x'3!&4x=3!&4x@40!#XQH!w=1j!w=Bk!w==l!w=Al!w=>l!w=5!wT$!'lM:!vB$O5!u#$Q28!$j&'3oQ1QQ1oQ1KQ3IO1S68O2S69Q5GQ!'{y&!$kc0:O1O2S6:!'{c$6;!%|V$6<!#Sg$!s~42?O2S6=Q5GQ6:!sJ:1!%wl&25O1S6>O1S6?!t5%@!tW/p!&a+%2^!sC%A!tR&B!tR&C!t-AvO1S6D!sa%E!t_$A!t_C12!+#B$6F!#6O$G!sd%H!td%!t^%tO2S6I!sp:5IO2S6J!u<,6I!u'&K!u'&L!tRGVO1S6M!tR%N!tR%O!wi:!t]$P!t3&Q!t3&R!t3:3KO2S6S!v'$P!tWG_O1S6TO1S6UO1S6V!tZ%WQ5G!&Fl'!slF1!++C$6XO1S6!'wo%S6ZO2S6[!uM-x!u<&\!u<&]!$t4,!t#2!yF$1S6^O2S6_!sj$!v0&!~2/!s$,!tr/40Q!{W%!{'340Q!zx940Q!zX%!z1340Q!yq940Q!yL%!y@340Q!y5%!xw340Q!xR%!x'340Q!wx940Q!wP>40Q!v{%!ve040Q!vME!#7wO6!#7w$43!#7w_44!#7w&42!#7w<45!#7w@6!#7w>f0!u|,2!xp;3!xp;3!xp;3!xp;3!xp;3!xp;3!xp;3!xp;3!xp@3!xp83!xpH!sm-4!v2;4!v2;4!v2;4!v2;4!v2;4!v2;4!v2;4!v2@4!v284!v2D!{zP:!{z&7!{za8!{z+6!{z>9!{zA:!{zK6!xU;7!xU;7!xU;7!xU;7!xU;7!xU;7!xU;7!xU@7!xU87!xUF!sk-8!uo;8!uo;8!uo;8!uo;8!uo;8!uo;8!uo@8!uo88!uoB!{DP>!{D&;!{Da<!{D+:!{D>=!{DA>!{DK:!x:;;!x:;;!x:;;!x:;;!x:;;!x:;;!x:@;!x:8;!x:D!si-<!uT;<!uT;<!uT;<!uT;<!uT;<!uT@<!uT8<!uT@!zfPB!zf&?!zfa@!zf+>!zf>!'6i@4B!zfK>!ww;?!ww;?!ww;?!ww;?!ww;?!ww@?!ww8?!wwB!sg-@!u9;@!u9;@!u9;@!u9;@!u9@@!u98@!u9>!z0P!'8o%4!'8o`4!'8o'4!'8o=4!'8o@4F!z0KB!w\;C!w\;C!w\;C!w\;C!w\@C!w\8C!w\@!se-D!tv;D!tv;D!tv;D!tv@D!tv8D!tv<!yRPJ!yR&G!yRaH!yR+F!yR>I!yRAJ!yRKF!wA;G!wA;G!wA;G!wA@G!wA8G!wA>!sc-H!t[;H!t[;H!t[@H!t[8H!t[:!xtPN!xt&K!xtaL!xt+J!xt>M!xtAN!xtKJ!v~;K!v~;K!v~@K!v~8K!v~<!sa-L!t@;L!t@@L!t@8L!t@8!x>PR!x>&O!x>aP!x>+N!x>>Q!x>AR!x>KN!vc;O!vc@O!vc8O!vc:!s_-P!s}@P!s}8P!s}6!w`PV!w`&S!w`aT!w`+R!w`>U!w`AV!w`KR!vH@S!vH8S!vH8!s]-T!s]8T!s]4!v}PZ!v}&W!v}aX!v}+V!v}>Y!v}AZ!v}KV!v$8W!v$4!v>%!tQ&!tu$!t5%3!vv0YQ1QQ4|!#j%0`O1S6!$'c$1O2S6a!%]C$AZS6bQ1<Q1Ip+04[!+mB,3O1!+aP$6c!u8$5!t3>6V!s~'d!u>$!sy7t!st&e!stD!#l+'3GO1S6!#zn$!t-&g!t-;5W!t-&h!t-D3JO1S6i!sw%j!sw;26!sw&k!u#M!#pO$l!u#/m!v/<KQ2]!w&+n!w&EN!sy'o!sy>1u!sy+p!u-J2HO1S6q!u%,r!t-<r!t%&s!t%D5H!st't!t|>6F!t|+u!t|G!'Xy'2S6v!s~<{!sy&w!vrEG!st'x!vr?}O1S6y!s|&z!x}K!vp$S6{!t1'|!xx?H!v#+}!u+ED!sy'~!vz?M!sy'7!$8$$5!sv82_O1S71O2S72!st?l!st+!%A&$!#Su/!s$,!#7SO!'Hr%4!'Hr`4!'Hr'4!'Hr=4!'Hr@4_!#7SJ[Q6a!vG3]Q!#5{7\Q!#5f4^Q!#5X7\Q!#514^Q!#4{7\Q!#4c4^Q!#4U7\Q!#4-4^Q!#3s7\Q!#3^4^Q!#3K7\Q!#3%4^Q!~s8\Q!~^5^Q!~K8\Q!~15^Q!}{8\Q!}f5^Q!}P8\Q!}-5^Q!|s8\Q!|^5^Q!|K5\Q!|85^Q!{}C!t7-]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,9]!y,6_!y,6]!y,6_!y,@!#6&O!'U?%4!'U?`4!'U?'4!'U?=4!'U?@4c!#6&J_!{P6a!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P9`!{P6b!{P6`!{P6b!{PB!t5-a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX9a!xX6c!xX6a!xX6c!xX>!#5$O!'`b%4!'`b`4!'`b'4!'`b=4!'`b@4g!#5$Jc!z{6e!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{9d!z{6f!z{6d!z{6f!z{@!t3-e!x'6g!x'9e!x'6g!x'9e!x'6g!x'9e!x'6g!x'9e!x'6g!x'9e!x'6g!x'9e!x'6g!x'9e!x'6g!x'9e!x'6g!x'6e!x'6g!x'<!#3~Ok!#3~%h!#3~`i!#3~'g!#3~=j!#3~@k!#3~Jg!zN6i!zN9h!zN6j!zN9h!zN6j!zN9h!zN6j!zN9h!zN6j!zN9h!zN6j!zN9h!zN6j!zN9h!zN6j!zN9h!zN6j!zN6h!zN6j!zN>!t1-i!wV6k!wV9i!wV6k!wV9i!wV6k!wV9i!wV6k!wV9i!wV6k!wV9i!wV6k!wV9i!wV6k!wV9i!wV6k!wV6i!wV6k!wV:!~|Po!~|&l!~|am!~|+k!~|>n!~|Ao!~|Kk!yy6m!yy9l!yy6n!yy9l!yy6n!yy9l!yy6n!yy9l!yy6n!yy9l!yy6n!yy9l!yy6n!yy9l!yy6n!yy6l!yy6n!yy<!t/-m!w%6o!w%9m!w%6o!w%9m!w%6o!w%9m!w%6o!w%9m!w%6o!w%9m!w%6o!w%9m!w%6o!w%6m!w%6o!w%8!}zO53!}z%50!}z`51!}z+o!}z=52!}z@53!}zKo!yL551!yL850!yL552!yL850!yL552!yL850!yL552!yL850!yL552!yL850!yL552!yL850!yL552!yL550!yL552!yL:!t,-1!vT63!vT91!vT63!vT91!vT63!vT91!vT63!vT91!vT63!vT91!vT63!vT61!vT63!vT6!|xP7!|x&4!|xa5!|x'53!|x>6!|xA7!|xJ53!xw65!xw94!xw66!xw94!xw66!xw94!xw66!xw94!xw66!xw94!xw66!xw64!xw66!xw8!t'-5!v#67!v#95!v#67!v#95!v#67!v#95!v#67!v#95!v#67!v#65!v#67!v#4!{vP;!{v&8!{va9!{v+7!{v>:!{vA;!{vK7!xJ69!xJ98!xJ6:!xJ98!xJ6:!xJ98!xJ6:!xJ98!xJ6:!xJ68!xJ6:!xJ6!t%-9!uR6;!uR99!uR6;!uR99!uR6;!uR99!uR6;!uR69!uR6;!uR2!ztP?!zt&<!zta=!zt+;!zt>>!ztA?!ztK;!wu6=!wu9<!wu6>!wu9<!wu6>!wu9<!wu6>!wu6<!wu6>!wu4!t#-=!t}6?!t}9=!t}6?!t}9=!t}6?!t}6=!t}6?!t}0!yrPC!yr&@!yraA!yr+?!yr>B!yrAC!yrK?!wH6A!wH9@!wH6B!wH9@!wH6B!wH6@!wH6B!wH2!s}-A!tP6C!tP9A!tP6C!tP6A!tP6C!tP-!xpPG!xp&D!xpaE!xp+C!xp>F!xpAG!xpKC!vs6E!vs9D!vs6F!vs6D!vs6F!vs0!s{-E!s{6G!s{6E!s{6G!s{+!wnP!+k;%5!+k;`5!+k;'5!+k;=5!+k;@5K!wnKG!vF6I!vF6H!vF6J!vF+g02BD!u]C!$Qr$!+X]:g02C_!s]'O2g02E8!s5'f0!%@e&g02FRS74p!%<A'75Q2:O3g02G2!sV+1O!'y3%p,1S!ss$H!,tb+2!sC'!'/5+2S76g02I!'/3'f3O3Q3<g02KC!s:+4!s_+!$Oy'2g02L`!sH+5!%B]'74!sK+!tv&7!tv'N=S78g02N^S79g02OlS7:!w,&Pg02Q8S7;p+05Sg02RBS7<!uo%R_S7=Q2S!ur$!s0$Q1o!s/%!v{'!s='!tH'!s5%2Ap+05O!s6,n!sE1!'-]%5OO1O1S7>Q42Q2SO1O3!s$/g02S?S7?!s0$TLS7@g02UUS7AO4S7BO3S7Cg02V_S7Dg02WmS7Eg02Y;S7Fg02ZIS7GQ2u!s%o5VO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7!sq$WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bg02[WS7cQ1!t%$dO2S7eQ1[O2S7fQ1d!t~$vO1Q7cQ2:O1O4S7gQ7=Q!xo$\eS7hQ4Tg02^3S7i!sL'!sT/j!sT%Q7DQ7EQ7FQ7GQ!tZ%kQ!t>%l!t>&m!t>:n!sh'!sq/GQ!uB%oQ6ZQ5G!t#$!t,%kQ7cQ1w!|'%p!t&&q!s;$dO1S7rO2S7sO4S7t!sv-q!tK:u!tK7kQ1w!tC$!y-$!vi%vO1S7wO4S7x!sP1R!sP-!sK$yO1S7zO4S7{!sP-b!sP1!sK$|O1S7}O4S7~!sP'hg02^eS80g02_ES81!uj$zQ7wO2S82Q!t#$83!sU+Q80Q7ig02`7S84g02aES85!wo,zO2S86Q85Q82!vB$!'4U%1S87O2O2S88!v,-89!t#2!tI$!sE,:!y1+bSS8;g02caS8<Q7EQ82!wQ%8=Q1d!t5$1Q!-P'%8>O3S8?Q8<!vO&20O3S8@O2S8A!vA,!s`%!wj58B!tc/g02dm!zG68C!sL&8;!t7$!{D$!tH%DQ8<Q82Q2:Q2BO3S8EO2S8F!sV-DQ!t\%G!x|3!ss&m!ss,HQ!se%I!sH-H!se&J!se:!{'$71O3S8K!se&L!sH-K!se&M!s\1q!tC,N!s\&O!sH-N!s\&P!tC7@!sW&Q!sy1!zC$6yO3S8R!sH&S!sH-R!sy&T!w7/Q!zB%82Q87O2S8U!zB&V!sK07iQ84Q!z$&UQ!ys'W!wh/X!t9':!td1EQ8U!yS&Y!uj,Z!t[&[!sS-Z!u'&\!tJ'DQ!sY%!yL6]!s^'C!v?3!s/6!u_&g02e_S8^Q2?!uj&7cQ1ZO1S8_!uG%`!ut&a!ut=`!vG&bO2S8c!ta/d!uw=`!uw&e!uw,f!uw&g!sS-f!uw&h!uw-e!uw:i!uwVQ!ur3[O1S8j!ur%k!ur&l!ur=k!ur&mO2S8n!t\/o!ur=k!ur&p!ur,q!ur&r!sS-q!ur&s!ur-p!ur:t!ur4D!}=$^Q5GQ7bO4S8uQ42Q79O!}M$vO3S8wO3S8xO3S8!|0$zO3S8{O3S8|O3S8}O3S8~O3S90O3S91O3S92O3S93O3S94O3S95O3S96O3S97O3S98O3S99O3S9:O3S9;O3S9<O3S9=O3S9>O3S9?O3S9@O3S9AO3S9BO3S9CO3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_g02fmS9`!#D5&!#CI+3KQ1jp+02\!+N['Q2!+T,W!+L@9!':]A4IQ4E!+Kz&9aQ4@O7S9b!+K~'9a!+ReHS9c!+Kj&!%ha%f0O2S9df1O2S9e!s:&!s3$f!'S_,!+R8%S9gf0Q3!+>V+p!%x_$!'/B$!s+$:!'1S%!'=Gf]!'0fB!'E8%KO2!'0n&!'0l%!tR%!whY_!+Ot+!+W?E!+a;$NQ10Q6U!|n$9h!+Qw&!wYB!s`$aQ29Q4b!+~&+!sl$2S9iO!+OM/f0!w;0;O2!w;6!ugB!z:V4E!u\$!+[,01RO2S9jO3S9k!zS+!+T#A9k!xA$^!+U3,!v:C!za$f0!+SG$!tB%mO2S9nQ2>Q9mQ4`!#S^$!v=2O1S9o!v;/S9pO:Q2VQ44!-L:$9qQ9qQ28Q1HQ1?Q9qO1S9rg02hIS9!&_}%5Q!-kh&2iOS9tQ!#Ot$TQ7<Q2!#O`%!#OjYP!#OjCP!u<%u!#Oj8Q7?O3Q7@Q7AO4S9vQ7fO!-i,&!#8n&O4g02jYS9wQ9q!~B%x!#Tm,k;S9yf0O1Q9tQ9v!#9D'2O3S9zO2i2?2bs!wQ$?O2eQ!#Ry+Q7BQ7gO4eQ78Q79Q7CQ7jQ9^Q5Q!#S{%9t!sJ$!sx'S9{Q9{O3eS9|!sn3jO4eS9}!sq-nQ9]Q!#7$+!w$$38Q1Sp+030!{M&9cQ!#47$:p,!s@$47!#420S9~!#45mG!#45I8!#452S:0!#48_P!#48IHQ4IQ!#3}PYQ29Q4ZQ!#3m4!vq&3<!#3h0S:1!#3k^!~}JH!~}Q!~i,X!~i/p,1SO1!u412!~a%!~Y/9rQ!~L3!{u'm!|_6Q!|P$9z!#`Q%!{~7n!{~4\Q!{E0tQ9[g02l8S:3!s`+!%-u&Q6]fig02mLS:4Q2SQ6]Q2S!|d&6]f0O3i2@1z!tM$@!'S%%6]O2Q74Q6]!#99%2CQ1tQ3P!'_&$:5O2O2S:6O2g02mjS:7Q6]Q:6g02nMS:8Q1x!#^Y$:9!-7v%2SQ1tQ2:O3S::O1S:;!s<'xQ1Q!t-&!%rP%!s_$<!tP%!s6+=O2!'j<&S:>g02nnS:?!sF,@!#`N&!s4$A!#?q'Q:=O2Q2>Q:=!sB$!zX'S:Bg02oUS:C!sk,DQ2>!tv&2S:!,Wz$!s7$!sk%9Q:=!sB$!sk,Fg030<S:G!sk,HQ::!uS&:<!ui$!sS'Ig030bS:J!sS,K!sS-=Q1x!sS,L!sd$!s=$2SQ:8!#bS1:MQ!vb,!s@+!vh/!sU1NO2Q77!vc/OQ:?!sL3PQ!vY/77O2S:QQ2>Q77!v\2RQ:C!sd3SQ!vR/7!&3/%!#dM$!sa-TQ:G!sa3U!u~-N!vS0VQ:J!sT3W!sT,77!#=:+!sZ+X!sk$!sC$!vZ$!#gz+:Y!vU+!s;%!vP,!sK-ZO2Q75!vK/[Q:?!sG-\!vF15O2S:]!vF$5!vF2^Q:C!s_-_!vA1!&7S%!#i`$!s\-`Q:G!s\-a!v<-Z!v<0bQ:J!sO-c!v7-5p,1S!sP,d!sa$S!t:$Sf5Q4Rg031HS:eg031nS:f!|M'O2Q:AeS:gO1S:hQ28Q9dQ2>f0!sD&S:if=Q!sE%j!#Ij+8O2S:kQ2>f8!sO+lfE!sO&m!sO,@O2S:nQ2>f@!sO+o!#Lq'!+oU+!s%>7=Q43g032OS:pg033;S:qQ2Sg033dS:r!sJ$SO2S:sQ!s?'4MS:t!s1%56S:u!s1&WS:v!'n7&:wQ!sb&QO2S:xO3S:y!sg%!s?'IO2S:z!s:05FO2S:{!s:1DO2S:|g0365S:}!t:%6^S:~Q2!ws&;0!sR&2vO2S;1O3S;2O3S;!#k^,37GS;4O2S;5!uj+83S;6!t;'t!s+$!u,+TO2S;7O3S;8!u,1RO2S;9!s:'x!s_4OO2S;:O3S;;!tJ%S;<Q:p!sW&;2!st1UO2S;=!s:1PO2S;>!s:1NO2S;?!s:'|Q!v#$Q!uo,!#;L%2S;@O3S;A!#Ee,;!,d:$;B!un%Q!s/+!tc+!xI'Q!wi25GO2S;CQ;2!sq-S;D!so'D!sx3!s/,5!s/4!sJ5!sn~!sn~!sn36Q!xN8!xC+!x825CO2S;EQ!wi,!wg+F!syZ7JO2S;G!sC'C!sC'{!t3-!t70H!uh=!sA+F!uh=F!sS4!sn~!sn'!v2SMO2S;I!s:1KO2S;J!vF6!wg0BO2S;K!s:02zO2S;L!vn$S;M!vs/!vw0N!uc=N!vS~!vS<!t^~!t^X!sn~!sn'!#3m~!#3m~!#3mB!sn[!#Or%!zq3!s$~!s$~!s$]!#Rj+!,6T$!s+55Q2Sf7O2S;Of;!#W/&O4f3!sG'!s8%f6!sQ&:O2S;PO4O4f;!sp1!sO&4!sO&9O2S;Q!sM/!sG&;!sG&;O2S;RO4S;S!su$1!tm<8O2S;T!tm0!s2/2!sS05O2S;U!sG/O4O4!#W|C!s=8g038_S;V!#c$U!#bq$tO2S;Wg039CS;XQ5S!#VH&6S;Y!#Y>I!,9^$|O2S;ZQ;X!#c}&gQ2SQ;W!sF&6TO2S;[O3!s6'MO2S;\O3!#Yu+!t<+!#lrs!t@$3HO2S;!#j;&S;^!saA;]Q5TQ;W!#YQ+!tnC!s=9!veL!vT$;Z!w`'wO2S;_O3S;`!vs7EO3S;aQ;]O3S;b!vc+S;c!tvD!#`JE!xA%!|0$d!vO+e!t$`;\Q!yw/!srD=!{:V!va%dQ!,A7/7O2S;fQ4iO3S;gO3S;h!y',6XO2S;i!#c1'!t,FiQ4!w;$jQ4IQ!v=+O7S;k!uK~ZQ4GO3S;l!tD$!u#I!tq&Z!tq-m!tqw!tc&!y@,n!sVBh!tf4o!vY|g039jS;p!y$-gO2S;q!s4'LO2S;rO3S;sQ!s-%t!w&Us!uB-u!w&xt!w&2v!w&H!tf/w!tf~Z!vKIl!tc4x!#3[`!~%%!,Jv';y!suaj!su2z!sual!su2{!su`!#8g%nO2S;|Q5TQ;r!t$+}!#<+v!t?%4\O2S;~!x$0S<0!uqBq!uq1<1O7S<2!#=z|!}e+S<3!,Q`:=O6!#9oE!tQ]!{k'S<4!tQ;>!tQH!#5'C!#4j&!/k/%2S<5!#;#$<6!tX$g!tX+7!#>Mb4IQ<5!su+!#C+,!#Bm\!$%M'JO3S<9!t'+:!sdA<9Q5T!$+i,<O3S<;!#3R'O8!s$I!$1gE;i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x!sV%Ci2D4__x!s^%Di2E4__x!,WA$Ei2F4__x8!s4$Fi2G4__x9!s4$Gi2H5__x10!s5$Hi2I!s5$!,fw$I!s+$!,X/6!s%>::g03:MS<!+s,%S<=!#jG$f6!#ls'f;O2f9!#le+!#i%+:O2S<>Q2>f!#jA'!sf'Q1Qf8Q1wO2!sn,3O2S<?f<!sq/>Q2:f9O2!tD&!#rx$Q4WQ!,U#$;Q2Cf7!,YL$<@O2S<Af<O!,Yj&<!&k-$<Bf;!tK$!s]-38O2S<Cf=!sS+=!sS&D!sS3<!sS&E!sS02Cf9!tF&FO2!u'$!sZ,Q1lf<f;O2S<G!s,%Hf?!sc+?!t8&IQ<G!s]4=f<O2S<J!s,%K!s]02Cf;!tB&LO2Q<J!sd4>f=O2S<Mf=O2!t@1!u9$NQ<M!sZ$!s=%AQ2Cf=!sx&OO2!,c9$!sB%C!ts$!s8/B!sk&P!s;&>Q1nfAO2S<Q!xa&4\Q1lfCf!sv$R!s_$f!,\r$!$b'$!y+%GO2fK!s7/FO2fM!tG-2BO2Q2CfD!s0$!s?%2:fDO2S<!$;4+Q1QfD!&n_$<T!t^%<TQ!/pW$!yT%!s+~!s+=!,`U0A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!$=3$!s+$8f0Q3:Q3Mf6fCf5!#wt+!$3q&!$^d$!$a/&!&z4'!$4I%iO1fDf;f2fIfMfOp+02jp+02kp+02lp+02mp+02np+02op!'Sc&Sp!'Nt%42p+043p+04;p+04Op+05Zp+05[OQ!$'V-i2J2H!$0:$Ji2K2H!,bf$Ki2L3H1!s?%Li2M2r!$+5$Mi2N2q!s2%Ni2O3H1!#61$Oi2P3H1!$-i$Pi2Q3H1!sM%Q!sk'R2H!tD%Ri2S2r!t'%Si2T2q!s2%Ti2U2H8!s2$Ui2V2H7!s2$Vi2W2H6!s2$W!tn'X2H!#7M$Xi2Y1r!s1$Yi2Z1q!s1$Zi2[2H!tj%[i2\2H!ti%\i2]2H!th%]!s+$Ji2^1H!s1$^O3O6O8!$-^MoO2S<UQ6ZO2O1Q5G!$-\&!$7$%!$8%/sO2O3!$-s=t!$-s0uQ9Z!$7$6x!$7$$9~Q:0Q!$2k`!#?=@!$?X0;_O3S<V!#=1'W!#=1AV!$3NV!$?M,wO2S<XO2S<Y!~|$X!$3bD<Z!$3bOq!$3bXu!$3b3Y!$3b0xQ9XQ!$3],!+rQ,5O!~@+OO1p+02YQ!$3i$!sE-!$3p&!$@3'f0O!#?^$@!x[I!xDB;X!$L2+!w\AS<[!t]+f0!tU%1!s>$\f0!tn&QO1!wM1Q74!uD-:6O2Q:7!s80!u<,2!$$t8!#{7,!#rn$LO2S<]!s:1HO2S<^!#s&&E!s/'LQ;1O3S<_O3O3S<`!#{S&<a!t&&!s/5!t<+!su,!#sy3;KQ<!{h$b!#hu%!s{%c!sr'c!t+<!t55!$&&'!t>+!#u#%VO2S<d!tR,!t;%S<e!t@-f!s}'f!s}3!#vC+!t-;EO2S<g!u?&hO3S<i!t$-j!t$'!s/>c!s83!tL,JQ<i!sr+k!sW4k!s/F!sS5!vl=!wAY!vB+;GQ<`!us-l!sY'!s/a!t7,GQ<e!t++m!sN'!s/+!v,Y!wN=!s/?!tL5!udd!#t[~!#t[M!#s3C;Of7!#pe+S<n!s51of7!#q@/!ws$p!sJ1q!#rG4!sR$3O2S<r!sR1s!#r8';Uf7!sO&6O2S<tO4S<uO4O4S<v!#r9B!#jwa!#ky/_O2S<w!#=M'x!t$f;q!su+y!#e|{Q<w!#k|%!#Wp'zO3S<{!#c|/!soG;d!#kf$<|Q4IQ!v&-}O7S<~!u8};q!#ki$=0!u&N!tt%!w%+O7S=1!tqw!tc%!v+,=2!tfB{!tf43!vY~p!s+$r!{+&24O2S=4O3S=5Q!s-%6!vrT=5!u2-!#suw!tc%!vr-8!vrG!tf09!tf}!x&+!y/G!tc0:!#3;_!u\%!#fx+=;!sua|!su2<!su`!ue%!su-=!su`!#kN$=4!su+>!#fZfE!#5X$=?!yv$z!t'+@!t'C9a!#euB9a!tPBEQ5TQ!#e+'S=AO7S=B!#e$d!s+$A!s+$B!s+$C!s+$D!s+$EQ!#J<7!#b0$6O2S=CQ!s%%!#`x'8Q2Cf4!#^N$=DO2S=Ef9!#]/'9!#`E$=Ff8O2S=GO2S=H!sc/3!s>$If:!sY+!$o7$S=Jf8O2O2S=K!sV,9!sV&Lf:O2S=M!sY+2Cf6!#^8%S=Nf9!s/%O!#`v/9!tR%P!s,%Q!#cz&<BQ=P!sV%R!sV0:f9O2S=!$3g$=Tf<O2S=U!tA&<Q2Cf8!tA+VQ=S!s0%W!sj0;!tw%X!s,%Y!tB+EQ=X!sV%Z!sw&>Q2Cf:!vf&[O2S=\!-@`$=]!sH&@!v7&^!s>&_!sp$N!s4&`!#b;%>O2S=a!sY&!#c-%=bQ2Cf>!s3&cO2S=dQ!#aW$!sU$e!#b6+?O2S=fQ2>f?!#aN~!#aN&!#a0I!$oE,!#`XIQO1f3f5f6p+02Rp+02Sp+02Tp+02Up+02Vp+02Wp!+l}&;p+03<p+03Zp+05Bp+05COF!#Sh-!#]<SkO2S=gQ1w!#]<Ew!#]<Ax!#XM0{Q9W!#X;/SQ!,LH,!vB,+02Z!#X9&!sC+!#X8'!s8&!#X73<[Q!#Vi$!%E1&!#Vh4!ss'!#Vg'!s7,!$XnD!#L>$!#Ns+!#UM&;L!s/'@!#VM$=hO3S=!#R>'=!#Mr&!s/\!#MW9!#L?=<nf3Q<tO4S=kf7Q!#K^0!$?O%!#KD0!#K^'=lO4O4S=m!$>RC!#?C8!$15B!#F2%!$15,=n!#@VY!$-DB!t9&!$+_,=!$2HC!$,%a!#d1+gO3S=p!#>n1q!t'C!#@/D!$+5D!$'U\!$#\89O6S=rQ<1O7S=s!t&Z9a!t,;:O6S=t!$$fD!$#sD!$#F,!#?[:!#?Sd!s+$!#|KE!#>='5!#>=%uf6!#>m'6!#;\%vf5O2S=wO2S=x!#<r/5f4O2S=yf4O2f7!s_+7!s_&zQ=y!#<y${!s]06!sw%|!s,%}!s`1!tU$~Q=|!s`$>!-e6$Qf3Q2Cf5!#<V$>1O2S>!#x\$S>3Q29Q=J!s4&4!sV&!${|$S>5!s>&6!#=[%9O2S>7Q28f>Q29f;!#x^%S>8Q28Q:kf@!#Ae,2BO2Q<LO2S>9!#=\%;O2S>:Q28Q>:Q2>f;!#=bn!#wTN!#w<,DQ!#{4$3jO2S>;!%1E+!#=^B!#:l/S!#=W'!#=R:3[p+03g!#=\,D!#=\X=gQ1R!#=QEz!#=QA{!#=Q0~Q9V!#=Q/jQ5GQ7>Q7>p+02V!#=E%7>Q!#=?'9u!#=9<!%/Z&QO1O1S><!#=B47>!#=<'!s1$!%&r^=B!~v0!%$4H!$qI%2@O2S>=!$$T$9fQ2>f1!s;&>O2S>?!yx/f0Q>!uN$DO2!#Bc_bO2S>@!x8I}!x8B~!x8083Q9U!#pc/!vn4!-gdD!#;H>!$6d%!%-W&S>A!#7]+!#PJA!$7D/hO3S>B!sl+C!#7bHS>!#[J$S!wr$9f1Q1Qf1f2O2S>EO2!~m5S>F!#tM-!}m/5CO3S>G!x7/S>HQ29!%5D&zO2S>I!s4&8!t2$J!wG583!wG19Q9TQ:4Q4SQ4TQ4S!%'H'g03:jS>K!s:$Sf0!%Wq&Q2:n010!s#$20000S>L!sJ%g03;HS>MQ!/[D/!#xY&O2S>N!%X^'2S>O!sx<O2Q!zd$1i2_1b!vi$_!tr&80!tr/Q>K!sk+>L!s]+!sX%S>P!%7$I!$[zV5U!$Tq/O6!%7A;!$9-%!ub+O3Q!$:5&!%Da1!uM72:!uM+eS>QQ!v}8O!vp%R!v}/!wU$eS>TQ1HQ4SQ>SQ80O3Q29!vQ,N!zB'!s<0R!$:U$4SQ>O!sZ$!sJ%g03<@S>UQ!t6/!#Ko'Q!#KlF<^Q=h!#KP&>V!sE&!s/b!#z;4;C!t5$S>W!t:+X!s\'!s/[!#s=I!#Lt7=kf2!#Ld87Q!#LO%>Y!#ph~!#ph+!%O$'>Z!suf!$I\+>[!#MLY!#ch@p!#jIS!uX-\O7S>]!#LRC!#OVC!#Nef!#Lt[<0Q=rO7S>^!wv`!#:h%h!#ed$>_Q!$M0/>`!t'C!#;~J5UQ4IQ!#;p'!#Le~27!#3};=C!#eF%1O2S>a!s3&7O2S>b!#Kg%>2!#J@$cQ29Q=Ff3!#J;$dQ4WQ!#dC$=J!#d2%>e!sZ&=Qf;!#JS';!#Lj$>f!#d%&>g!sM'T!sM'<C!#cZ&>h!#K]%:O2S>i!$EO+<GO2S>jf?O2Q>9Q>:!#71-1Qf;!$Hq$!#K<~!#K<8f0Q3n!#K$U!#ai6!#K3+!#J|'!#Jw&C!#Ep/4O6!#;L74!xE$>S!#?k=k!#;n+Q>M!%}l1>lQ!#;O+lQ4TO3S>mQ7!-eg%Q76Q>m!#;,+`!se1!#Id^!#6f,>Z!#IdG>!%^Q&>nQ>a!x'/!#b,,f5O2S>!%Vb/O4S>p!v^2!vV&l!vV>qQ!vY0!sd+!#Dv%8O2Q9{!sB%!#Dx19!#Dx0:Q9S!vHj!$wkWE!#Bo1!w3G>n!ud%f!#Bw1!w</Q!w,1!v~-I!v8;:O4eS>r!v;-AQ9Rg03=@S>s!#CD,E!$FZ&>RQ1SQ21p+03@p+03P!$>i2!vo4!#?/$df1Q<rO4S>t!#M?_!#8a$!#wG+>u!#8aN!#:Z8>C!tBBBQ5T!#M{+<zO3S>v!#dN'!#8yP!vH,!#7F$!/4Z$Q4qO2S>w!#Zs%2O2S>x!$H>%2Q1Qf2f3O2S>yO2S>zQ2>Q>y!s=$Q=DO2S>{!#6{5!#6E1f0!#YhB!#5B&5S>|!ya/S>}!|?H9l!{0E9n!#3&&!$J=5>~!$Gee!#Rj'!-6T$0O2S?0O3S?1Q4I!$L^+!#58E!wf$0!si$Q4X!$LG??2O<!#b1+!#4B%=O2S?3Q8>!$_l$!#R^%kO2S?4!%e|$?!%MA%1QQ?4!tz&6!s4$3!/:T%!#Rx5A!#4~0BQ9Q!$Q<,!}l/Q>Rp+02`!vt&!%aC'D!xd/3gO3!uB17!$IuG=i!#Kz$?8!s:&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#Qb'S?9!#QgB!s$~!#Rm-!$D$D!$Aee!$33&?:O3S?;!#PJ0<}!#r3D!$?V[!$?%B!t[&!$?%+!tXD!$=<Z!$<gB!tX%!$;&,!tXD!$;IC!$87a!$wM$?:!wo'!srB!$vu-!#WHD!s}+!#Q<v!#7o8!#vi,2Cf0!$4N%f6O2Q=w!$o^'=u!#ud&=zf!&VJ$!s_+6!#u%$?<f7O2S?=!s=&7Q4q!so%!sl,}!$87&=F!#vH%!#w#/7f6O2S?>!s,%?f9O2S?@!sv&9Q=DO2Q?>!s]48!tG%A!s,%B!s]%C!t5$LQ?AO2O2S?!%iu$nf!ty$E!sz&!$75$Q<!#v[%!$u[$S?F!#LE$Q<F!#R%]!$4Wl!#C'+!#C?&!$4QD!$4B-@!#=n0G!#o$bm!{9I!/UP$!%vdK!{%%!td'pQ29Q4r!%vm3!vq%!#FC0!#@S,:!#@S2HQ>}!$h;N8=!$h;W8B!#Bl0CQ9PQ!%}U38CO4eS?I!sO-FQ9O!#xN%>R!}F/Q1XQ1j!+fa$?JQ8>O2S?Kf0!#DX'>N!$#\$?LQ1QQ?J!$wK$?MO!&XI&@Q>!0g'+Q3K!#DA/1jQ>R!sm$R!sm&N!#|B'@Q9pQ>H!#O9B!#O%D!#NT-!#;_D>B!#;V%OQ4IQ!#Mp+!#MlW!#MZ$1QQ>E!~B%!/Z{&3!ue&PO2S?Q!ys7!#M>L!-?B%!z'+RO<!vq':O2S?Sg03>bS?TQ>RO1S?UO6!#J<27fO2S?V!xN&W!se$J!se&X!xZ,J!u+&Y!xZ$V!xZ&Z!#J77F!zI1GQ9N!xx2!$tQ'j!#Tu+!xh$P!xh$~Q!#L6,?WQ!#Ke&?6Q!tA:G!$py3M!$py/8IQ9L!{M:]!ur&[!{B'?LQ1e!{+0!t~'!{#0!sp$!zt%!,pU$Q:2Q>HQ!wL$?SQ!w48mO2S?\!t@&]Q!w%'!vv&!+pX%?^!u[8I!vv1JQ9K!tj,!vq+S!vq,!,RJ$!te$!vq1]!vq0!t<9J!vq4J!vq1LQ9I!vq:oQ71O2S?_!vq-6[!vq-!#O?F!$BH1:|!s8'!$qx'K!$BQ$?`O3S?aO3S?b!#tp&?c!so3<gQ!sJ%d!sH&e!sH6!$C[';@O3S?fO3S?g!sV&h!#JP&c!s/4!sA+e!sA4e!s/4h!s/Fe!s/F!snYc!sn=!uNP!snk!v>~!v>~!v>>!$oW~!$oWh<nf7Q<t!%aT$!%a`'!sP'<pf3!#|U&?i!#Q=|4h!%Xz0!|r$j!#<p%kO3S?l!#zlT!$4#'?mO7S?!#zJD!$KDZ!t[@!%N;%h!u0H!u]&Z!#PpK!$jJb4EQ;qO3S?o!s-&!#~tT?o!t|+S?q!u#w!tc%!x>-r!vdG!tf-!tc}!%VoO!t`O!st@|!$vN0?s!#VCf!&O2'?t!#VFN!z?f|O3S?u!#j;%7!&KM$?vQ!$>C+hQ<5O3S?w!w3H!s[%?w!#3E%x!so,!t3+6Z!t3%y!wW+!#X2~!#X26?Q!$Ok&=vf1!#Ul$zQ4WQ!#WY$=z!#WR0~f!,OK%>2f7!#Vr33!#Vk${f7!%Mm$!sY$FQ?{!s~%|!sS04!#Vt$}!s,%~f!#l]'f5Q<@O2S@0Q?}!t245f9O2S@1!s,%2!$ih&>5Q@!,E|$>i!sm&!%LR$Q=[O2S@3Q<>!sn09!%\$$@4!#DE$@5Q1Qf!$OY$@!$Ru'Q@!$j,$S@7!s4$4!wx$S@8O2!#XS~!#XS3!#XJ$!$O>B,2sp!#XS]!#J>;oO2S@9!vF&:!#J>1@9!v2&;!#I$7L!#J>0MQ9H!#H7M!#H--;1O!%4_'@<!sP&!s/~!s/~!s/~!#Cpi!$fHB!%}c/!#C567Q!%2N$!#mI~Q?kO3S@=Q!#m;S!#DP`GO3S@>!tD1?m!tDy!t6%<!#9hH!v%%!#@/'!t`E!#A^~!u&P!#A[d!#BkB!vg%!t6N!#@\a!#?C%!%|W$!#@g/!s}`!%jy%f!sr4!wnW!#@j09jO3S@?!#@jM4hQ?0O3S@@!uW$!#@T~!#@T@1Qf5Q?P!#qY41Qf2!#q@$@A!#qc,2!#?=/f3!&dd$!$hi->1O2!$D?$Q!#@F'?~!%&q/<@O2!#@00@2!#B'&?<!#?u,!#?c-!#?N%!$_/$!sr':!$/n$!#?=~!#?=7!#pj-!#?B7!#q&+!#?=]!uo&:!#`n-!#>l9M!#>l0OQ9G!#`\86!#c5%@B!#`\-]O!#dOCx!#dO3<Z!#dOCqO2S@C!t@&D!#A72C!#dO$@E!uI8O!uI1PQ9F!#dO5x!#dO3<Z!#dO1@D!v_0!t<9P!#dO3E!#dO0QQ9D!vq621!#h7-SO!#dDY?`O3S@F!#C'%G!#?}&!s/a!#d:+!%Us&!&L9+|Q;E!#@@%!tB%H!s[4gQ!#eX+@I!u'7fO3S@J!sH&K!tM'!sp'!s8,!s/+I!sAX!sSGG!s/~!s/W!uNk!sAGH!sS=!sA+!uNd!#d8~!#d8V!#cTD?!#aEw!&wT$!#F>+>\!#G\yHQ!#bUR!$`M+@L!#bX~!#bX$;Z!#bP$@M!s-&NQ!#bXR@M!#F;b!#F8@N!vaT!t`-S@O!tc~!wq,P!xvG!vHN!#HMD!#aV~!vj%1Q4IQ!#`|I!#`n$!'3P+@Q!#G,~!#G,2!#`B$29Q4Z!#Fe,1!#Er-A!#`I,!#F~'!$7x%F!$7x%!sR&=Q!#_t&@0!$ca&@!%Hd&=Tf5O2S@S!s3$u!$cd%!#Ff2!#_f$0O2Q!#_4&@7!s;%1RO2S@TO2S@U!#_'~!#_'5!%/DG!',O$!#_'i?6!#D\-?5!#C;7Q!#DQ0SQ9C!$$R9!#I-&6yO2S@V!#C:-j!#C:W<^Q?f!#AT'W!#;n&!s/~!s/~!s/~!s/$!#E_-@F!vT+!$xp&!#ER4!#E~'!$'L+E!#EE%YO!#F2+Z!sg'Z!sg3!$,?'!sg+!$,H8LO3O3S@[!#?C%!s}%\!s}'X!s/<!tx/?d!s`+]!sN']!up4^Q?!%yK'@^!sN'^!u83!uA>!#I3-!u}%!sv&!ss3!w50J!tC+_!sN'_!tC<!#D^+_!sr6!t^;<gQ!v`'!t`2H!s/4]!up4\!t\=!vE-!$&g~!$&gh!%#}+!$&l;!sO14Q;OO4S@`!$'%'!#frY@!0|2H!#|m'@a!#fg~!$+0%VO2S@b!#fr%c!#A&1d!u#G@b!#DL~Q!tc&!#DLO!t`d!#CtC^!#CtQ!#E{~!ue+!vgG!#G`/e!#E{~!#E{i!$kZ16yO2O3S@f!#F90!#Ed~!#Ed4!#A2%Q!#@-&4`f1O2S@g!$#/-!-?g%4b!$#//=I!#E},8!s?-?B!s?'!#f/$KO2!#F3&@RQ>h!#EW76y!#EW&!#EB~!#EB+!%%YL!#El+!#}GubO2S@h!#DT%i!#c62h!#HQ%j!#Ec7S!#Ec0TQ9B!$X%b!#uM[!&<W+!#8:0!swW!{w$!#oDI!#o6$!#O2'!$Y]R!#NG&0O2Q!{Z-1Qf!#I0&k!#nW$!wN%l!{=+2!#MH$!sO$!sB%mO2!$ZI8p,1S!yZ0S!$ZC0!#O\&i!#g[/!xa9T!xa1VQ9A!xab!%M9V>BQ5UO3S@n!#<N'o!%M9I@p!tx&!%M9+Q>E!%FH,@q!vd7S@rQ!%L|0Q29Q!%Ln+U!vL8V!vL1XQ9@!%Lk7Q>KQ!%LE&!%HA%!%L'/@s!s3/t!%L8D!uc$!%L3,>PQ!%IC'!%I-/@u!s3/v!%4e+@v!%I63@sO!%I65@u!%I6'@t!%I6,Q>UQ!t+/!%I1>!#HG'>W!#I0%w!#G-&!s/[!#Gd9S@x!#FO>!$,i$tf6!#FI,6Q;U!'+x,<r!sD/!%H356!$-X+!sO0O4S@y!%HEd!%GpD!%GCD!%E[~!%E[h!%jM98O6O7S@!&rzC!%DnP!#3M'!#A,u!%Dd:>Q2:!#^[${Q>a!&&~+=~f8O2S@|!#86%8!%C~$@}!#A1$S@~Q4WQ!$qK$=F!$qD%SA0Q?DQ?E!%Co+=SO2f=O2SA1Q?F!}g/1QQ1Qf9f:O2SA2!~]-A3!#A-~!s+$!%Cm@!%Cc=!%C^;CO@SA!$g,/!%C\A@v!%@+<A5O!%C\,lQ!%@o3>qQ!sJ0!%@M2W!%@M<X!%@M3?Q!%=J/[Q9>Q!%=E8@u!%=ER!$m2P!|SE!}_9@o!#ASAnQ5TQ!%<Re>wQ!%<6/Q>y!zw/6O2SA7Q2>QA6Q!%<3FQ!%;`1A8!$%x1!%8L+YO2SA9!$'W$A!$,o/1QQA9!$'W$A!$,z8[!xb1\Q9=!$sr;@s!$sr$A<!t:$!#f--QQA<!%9>'!v9$@!y?2!s20@u!$-7+!yD$@QA8!$-79A!$H2/!u=:\!u=1]Q9<!%:H:@up+02`Q?7Q?GQ?HQA8!$xLOY!$xLX]!$xL3;Q!$x5-7jQ9:!&as0jQ99!s848!$/$0aQ97!ww&!#Ao%ZO2SA!'zY$9!#4U+!+Q[&@SA>!#G5~!#G5<4NO3SA!#Ky&SA@!#G5IA!|s'!#G51!u^$B!#G07AC!#G0274QA=!%rv$ADQ:7!s4%!$2,NGQ<!%f#'AE!sE4?!%fF,A!'Q`&!s/,E!s/3!#hR-!#j&4=hO3O3SAG!sy+!#f&&!s/,!sy4!sJH!ti=!uB,!'X{&!&ar4!#l#-!&e+%AI!#e[%!tv%J!st4:!s}3;G!%h[$AK!s^-L!s^4!']q&<dQAG!sP-M!u/'!t95C!tc$!sN&N!v5=N!s/4!sJ=!wo5<dQ!uk%!t7&O!sY'!th+L!t7<!tz,IQAK!si+P!si4O!tqN!sJH!tt5P!sJ4!y<F!z+Q!zPa!zY6!yc'<]!|2&!v_&Q!sY'Q!t7=!sJ~!sJ'N!sJ=O!sJFN!sJOO!sna!t^tJ!sJ=!sA+!wR~!wR4!sJ@!#th~!#thM!s$~!s$HSAR!#H^+Y!#UP~!#UPL!%tOf!#e&V;!$<]0!sSA=!$sn0O7SAS!#WWd!u,Xt!u,U!&GX,AT!#Y<d!&Fu~!&FuN!'IxD!%w}P!'EZ[!#Fd,U!sVAA?!&_8/!'E>D!#u;z=CQ>aQ>bQ>dQ!%x,'>5!$;@+f:!#Ze$VQ4WQ!&\`$<B!%ws&A!&\O&=Y!$[~/<FO2!&\C&AX!sJ&<H!'BK08O2!'A6%SAY!s=&9Q<L!'?[%SAZQ!&\E$!&\]$8O2SA[!sA&\!%N1%?O2SA]Q!'?d-Af@O2SA^!t9$fA!&F+&A!sq'?!$ug$2Cf@!$u+$A`O2SAaQ:nQ!'?A,!tD$fAO2SAb!#K;%cO2SAdQ2>QAc!'?N~!'?N0!$=yV!%zA^!&]+I!%zZ/GSAe!#^#/3SAfO6Q!#nG/`!#Tp7a!#R~0dQ96!#R6%!#R'%!#]z0!#nG&!&<5+O2!#n3I@SAg!#oJN!xb$h!#Zk-i!#oE]A=!sp/j!#o5+Aj!#o53Ah!#o56A=!#o5'Ai!#o51!t+/!#o5>!#mz,!#l`~!#l`~!#l`z!#l%r!#8['!#7su!#l%9!#kw'@~Q!#k>'!#k+6A2!{E&k!#jv~!#jv$Q!#izOAj!#iz=l!#izE!sJ/ADQ!#45$!#j&1c!#j&<d!#j&35!#j&0gQ94!#4O/!#dX,f0!#dW%m!#ek%nQ1S!#;9$2!w>%m!#ek%o!#d^+SAp!#jz9A=!#jz~!#jz\A@!#@kF!#jzz!zv$qO2SArQ2>QAq!#juXs!#ju'!y<'!#j}2eO2SAt!x8&u!#j}2t!x8&v!#:t7!+_;08hQ93!#j};74QAhQ2@O2!yT&w!#k,6w!#k,2!zB5AnQ>N!s[+!yz1x!#k]>A=!#k]4s!#k]'!v>'!#ke1u!#ke/!u}9h!u}1iQ92!#=s0!#kD<R!4Nz'f!4NM$!#kC9!~7&!&Y1$!~W$!#kR'!ur'y!#m%:A=!#m%2sO:!#3<+!#m1Ke!#m1Xi!#m131!#m130!#lw28~!s84}!#m10lQ8|!#m10[O2SAzQ!#lp~!#lp?!'si$!tT${O3SA|!#M='}!#l{J~!u'&!#l{1[O2SB0!#l{7B1!#l{6z!#l{$B2Q:7!s4%!#l{>!#Xu~!#Xu~!#XuA!#WZf!#V?~!#V?~!#V?~!#V?d!|$+B3!#<RA|!#V?~!#V?\AVQAWQAXQAYQ!#To$A\QA]QA_Q!#Si4Ab!}x&4O2SB5Q2>QB4!#S`~!#S`WQ!#R:3B6!#R:2k!#;E7l!#8/0oQ8{!#;E&zQ!#QCP!vE$7!#PQ,B8!#QC^z!sp/9!#QC+B9!#QC3B7!#QC7z!#QC'B8!#QC2z!#QC~!#QC~!#QC~!#QC~!#QCD|!#QC~!#QCd!{E$:!#QC~!#QCVB9!#QC<B;!#QCD!sJ0B2Q!#3>$!#QC1n!#QC<o!#QC28z!#QC0rQ8y!#3X,!#PW;z!#PW~!#PW]}!#;'F!#PWz!z2$<O2SB=Q2>QB<!#PWWB>!#PW'!xP'!#PW2pO2SB?!#PW$B@!#PW1B?!#PW$BA!#997r!xq1sQ8x!#PW>B7!#PW,BB!#PW5BB!#PW9zQ!#P3Az!#P33B>!#P3'!ur'!#P30B@!#P3-!uY:s!uY1tQ8w!tb-!#N{<z!#N{1B>O:!|t,!#N{Kp!#N{Xt!#N{28v!#N{/!,H5+!'0--!/4-0!s/+fh!#No&!%Jr'!'0=&!sI+!'0C7Q!,:|0!,ck/!'06&!s7-!~U,!#Oc3!,F+Z!'URC!,AQ31aO1O3SBC!#Fj'D!$c],!'1@O!2qK$4O2SBEO2Q!'1+3!$aQ,3cO!'12Y<UQ6^!'1#>>@!'0w>8uO4eg03?CSBF!y3%O2O6!s$~!s$:g03?dSBG!tk/!,P2%gQ9_O3O4SBHeQBHg03A1!s?$!u@'QQ9vO!,_c&8!,ar&!,\i+!,Q,'!,QZ&!,Qw+!,RU'!,Rg'!,SM'j!s/<!t$,!,T{'h!s/'g!t$4!,V]'a!t$O!,Xv'!,YK&!,Yh+!t$+!,ZX'!,[;&!,[i'!,\-+Q!t14!,]0&!,]M+!,]x'L!sS4!,^z&!,_?'!sA,G!s/'F!s/'!u3+!x%'!,a~'!u&,!,cQ&!,d[+!,e;'!,en'x!t:3!,g6+t!sA4!,hv4g!#52&!$31D!s$uSBIf0O4Q!{0+QQ9vQBIO4SBJeQBJg03BESBKQ1!51$%p+05U!/6x&M!/6s$BLO2SBMQ1T!,w^$!sR8!/A8%BNO2SBOQ1fO3SBP!sU<h!sU&QO2SBRQ1kO3SBS!sU<!5$>%BTO2SBUQ1pO3SBV!sU56sO2SBWQ1sO3SBX!sG6eO2SBYQ1yO3SBZ!sG6wO2SB[Q2!v]$\!sG6kO2SB]Q27O3SB^Q41O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2p+05LQBKQBPQBdp+05K!s4$SQBcp+05J!s4$VQBbp+05I!s4$XQBap+05H!s4$ZQB`p+05G!s4$\QB_p+05F!s4$^Q41p+05EQ1N!$h0$!s$,!u4,BMQ1PQ9!,NN&U!,NNeQ!,NN:><Q!,N?EBeQ7lO2O1!yk/BO!tu&BeQ7FQ7mQ7rO2SBf!sO4R!sO-e!sD4U!sD-o!sD4W!sD-r!sD4Y!sD-p!sD4[!to1!,sv,20!#Uz$gQ1[O2!u/&h!sg4]!sg,Bg!sD&41O2!s$1SBieQBieg03B`QBe!w{&=Q5]!'@D$CnSBjO2SBkQ!1z\$BjQ1MQ7lO4Q7=Q!s=0WQBf!s=6hQ7e!s=6ZQ7o!s=6rQ7r!s=6tQ7p!s=6{QBh!s=526QBgO4Q42QBk!$qN5BlO3SBmeQBmQBKQ28Q36Q2>!$zZ$!/F]-!s%~!s%T!3:B$SBn!/J=%!s$xSBoO1SBpO1SBqO1SB!yt$sO!+OA$!#a_'oO2SBtQ2>Q1oQ!sJ%uO2SBv!sM&3g!vm$!~;&5!yW$wO2SBx!sG'F!sc$!~N'!si%yO2SBz!t80!~a%R!{X%{Q2>!s8,!s[&|O2SB}!s}'B!sI$n!s}0~O2SC0!s}1!'R5&R!uk$C1O2SC2Q2>QC!24e&B!/LI$C3O2SC4O2SC5!#7&$C6O2SC7O2SC8O2SC9O2SC:O2QBKQ36QBs!#II%!,XU4!&\^1!#_o/!#Itk!3=jCHQ4IQ!#Ia+C;O7SC<!#]QH!'y,$!#sD$!v{$C=!sn+>!#U_G!#]1'!3=5%4!3~F$SC?O2SC@!'Td$!t%%A!#UG37f0!3B=%!vm6O4QBKQBvQC:!s/$tQBu!#cr2?9!$}#8!'k/14d!%DN-!$|e$!'k='CB!#dGC!+k+w!+jy%!&=+'r!,%J'Q4LO7SCC!#b]ISQ4IQ?u!#b],!#Z_K!#b7->Q1nf!{w$DQ!$C4-!'Tr$CE!%y^$SCF!#3;&lf2!&9R$CG!#ZqA!$w`$p!43m&p+03]p+03^!3:o1!|O~!|O>E!|O0O7SCH!w@I?uQ5TQ!|A+!|>Wf0!4-Z&CI!wI$lf1!vs&J!|E$!|B92!vf'4>!|C8xQC9QBKQ3gQBw!#4n2i!-?='!0t~$!wI~!wIP!2+P'!%<1-!#4lD!1~N'!wF[hO2O2!#4W$5j!w8;g!vS>!w;&zQC8!w;$FQBy!w;3!,wk0f!w<~!w</BDO7SCK!vm+!#7{VBEO2SCLQ!#7f:F!uP?!v9&}QC7!s/${QB|p+0!23x'2S!s%6!$aB$!$o\4!%Xb+K!$q>&CM!$h7&C!$cu&!s/5!%YK4!%YB-=i!#K,%!sm%!$eT&!s/,!t#G^!tq4!%ZU,=iO3SCPO3SCQ!t8-R!su'R!su4]!s~<:|!uq+S!sr-T!sr'!s/>O!s83!$r0-CS!sr+U!sW4U!s/F!sS5!vV=!w'Z!+[a'zQCM!us-!'^\&!s/b!t7+:zQCQ!t++!%e+&!s/,!v,Y!wN=!s/?!tL5!udd!%`j~!%`jV!+S0f!+RPD!+Q{D!+P3D!'62D!+MDD!'5DD!+J<D!'4VE!+HLC!$7^D!+GJD!'5dD!+F:,C>O8!s$=!$5S}!s%&HQ=KQ=OQ=RQ=WQ=ZQ=]Q=_Q=`Q=aQ=dQ2>f>!#BQ0!s+q!$4zI!+?bTTO1f6f8f9!$aM42Xp+02Yp+02Zp!1}&&>p+03?!#HS&5EOE!#=H4C0QC6QBKQ3BQB~!#@[2!'Ir0j!#@[=!#=s=CP!#6_%!%rC&!s/\!#5#9!#3g'!+;XD!$3[~!$3[+!$B'~!$B'N!+8YD!+7XO!~79!~/e!#Ea0!~85xQ={Q>0Q>3Q>4Q>6Q>7Q>8!%e3%2>f:!~+g!}lJ!#G5'!+3pKTO!+3p0V!}e+!}`;3^!}e$p+05FOB!}j65Q41!s/$2QC4!}j22>!#^c+!1Q_$CY!$-G$CYp+05G!#KX~!#KX,=A!#ODP!#]2$C3O2!#OL[!+2b$>f1!sm$!xH47f!1,N&CY!v,;O4!#p43!#b^-g03E<SCZ!#p4%V!#p4eR!#p4:C1!#p4FC[Q7^O2SC\!ur$QC\!{s$!#fv1CZQC[Q7_O2SC]!sO&]!sO>`O2SC^!sO&^Q5j!sO;aO2SC_!sO&_!sx>vO2SC`!sO&`!sO>yO2SCa!sO&a!sO>|O2SCb!sO&b!yP%2!#p83SCceQCceg03FF!s^$=Q5]!2W'$O2SCdQ5`!2W9%7^QBrO4SCeQ7=Q!s@0_!s@&f!s@4`Q5jO4SCg!s@4a!sZ&h!s@4v!s@&i!s@4y!s@&j!s@4|QC3O4SCkQ42QCdO1SCl!y-1SCmO2SCneQCn!~4%eQ41eg03GU!zn&W!znfS!-GLCSO1O!zzGQClO2SCoeQCoQBKg03HdSCp!$#p%!u&'X!u&fT!|r<Y!|rHqQ5`g03J2SCrQ4SQ8DQ80O4SCsO4SCtQ28Q!u--!sU$Q!sP&H!sP&uO4SCv!sP?K!sP&wO4SCx!sP?N!sP&yO4SCz!sP?@!sP&{O4SC|!sP?R!sP&}O4SC~!sP??!sP%D!s'$1!sP?E!sP&2O4SD3!sP?Z!sP&4O4SD5!sP?f!sP&6O4SD7!sP?q!sP&8O4SD9!sP?!-m%$w!-m%$D:Q4TO4SD;O4SD<!s^A!-l?$!$Sh&3SD=!sc&>O4SD?!scD!$N9'ZO3SD@!sc&AO4SDB!scEZQ1[O3SDC!s^&DO4SDE!s^E[Q2BO3SDF!s^&GO4SDH!#u{$DIO2SDJO2SDKO2SDLO2SDMO2SDNO2SDOO2SDPO2SDQO2SDRO2SDSO2SDTO2SDUO2SDV!#vP$!#7R$?!,J&%?KQ2@O2g03K>SDW!1B~1!#@7$O2SDXO1SDY!sc&3PQDX!s>%ZQDWQ3SO1SD[!sD'!tA$\g03KcSD]!1:H'D^!#nv&xO2SD_!s4'!sB$`!s4&6\!#D_0SDag03LTSD!3;G,1tO2SDcQ3!#op'!s7$dQ:Q!sb1eg03MESDf!wZ&2SDgQ!-Gs%ZO2SDh!sg'[!#:N$!t^+i!so1j!sN'!s\$kQ41g03MmSDl!t$%f1O3pB0000i2`2HapB012`SDmQ!sS$QD`!#A+,`SDnQD]!'Uv&!t%'jO2SDoQ!v%+?J!v%1QDb!$&-$!uc$pQ36QDdQ:]!tx1qQ!ud%33O2SDrQ!uY+33!uY+34!w'3s!tv'!uF$33!uF,!u@'t!sH&!ss&!sh/!sF$u!tF'lO2SDv!tF-l!tF,m!tF3w!tF1l!tF5x!tF1m!tF3yQD]Q!1Fk&Dz!y]'AO2!vh,6B!tF3{!wF$S!s\&|!wI'!|@$}!s_,1]!s_3~!u]&2?O2SE0!u],2?!u]+2@O2SE1!s_0E2!u`02?!u`4E3!u`0!sk%4!uc0E5!uc$!1F>%E6!uU'P!uc0Q!u&2E7!s\$!{@&E!#C4&6:!s\0;!s\39QD]Q!6Hu&E:!te'1!s\/2!$Ua1SE;!t:$!1I=%E<!t+'I!t:0K!s\3=!+aD2!#L_3!&Dl;3Q4dO4SE>!'+Z/!'+}7r!sI0!s2:O4SE?!#MtC!s=:!#~dD!&aG%i!&{J$E@!$#W&!#UCA!t$G!$PM-!6T6&O3SEA!t239aO8SEB!-'?[<3Q4l!u&F!sd:!,k%;6O6SEC!t#-<:O8O8SED!#WsS!+h3:!z>$@l!zL%>x!z>'E!s/%!#L9'f3O2SEFf4!#LP$EF!&|\&2:!&>S$!$[e$!{'1G!}b-!#WY4!,\]1!#WJ/Q?Jf>!,[K+O!,YQ$9i2a8__sat14!$'+$ai2b!s8'!,Y]$bi2c!s8'!,Y{$ci2d!s8'!sn%di2e!s8'!#ST$ei2f!s8&5!+U'$fi2g!s8'!+/:$gi2h!s8'!$Uk$hi2i!s8'!wJ%ii2j!s8'!wV%ji2k!s8'!u&%ki2l!s8'!u&%li2m!s8'!u&%mi2n!s8'!u&%ni2o!s8'!u&%oi2p!s8&6!u&%pi2q!s8'!u&%qi2r!s8'!u&%ri2s5cst!,]\%si2t4cst!,\u$tQ:!'ds$tO2!-\`,jQ!-\Z/!sF%SEH!-`D%!s6'I!,j`,:?!sn,!-Y3,EI!#8b$EI!,k`%!sU'C!sU,!-Y%,!sU%9QEIQ!-Y%-Q:G!sU,!-XQ&EHQ2!-Xz'Q:J!sH6IQ1j!sH+E!s:'2SQ:9Q:>Q:@Q:BQ:DQ:FQ:HQ:IQ:KQ!-`%46P!uf&J!vA,6P!vA0!sI+K!-e1%!s6'L!-\U,EMQ:?!sA,N!vG1L!vG&L!vG0SEOQ:C!s[,P!vM1L!vM&L!vM0SEQQ:G!s[,R!v1-K!vS-SESQ:J!sN,T!sN-LQ6P!sN,U!s_$!s=$!v2&!x>%SEV!v2-I!v21!sI'W!v2&!s6'X!v2/Y!v2$!sA'Z!v21X!v2&X!v22[!v2$!s['\!v21!$gp%EX!v22]!v2$!s['^!ub-W!v20_!v2$!sN'`!sN-XQ6I!sN,a!s_$!s=$!v2&A!sZ&b!v2-A!v21!sI'c!v2&!s6'd!v2/e!v2$!sA'f!v21d!v2&d!v22g!v2$!s['h!v21d!v2&d!v22i!v2$!s['j!ub-c!v20k!v2$!sN'l!sN-dQ6A!sN,m!s_$!s=$!v2&!#K`%En!v2-:!v21!sI'o!v2&!s6'p!v2/q!v2$!sA'r!v21p!v2&p!v22s!v2$!s['t!v21p!v2&p!v22u!v2$!s['v!ub-o!v20w!v2$!sN'x!sN-pQ6!sN-y!s_$!s=$!v2%2!#N}%Ez!v2,2!-lM0!sI+{!v2%!s6+|!v2/}Q:?!sA,~!v21|!v2&|!v21F0Q:C!s[+F1!v21!2/E%E|!v21F2Q:G!s[,3!ub-{!v2/F4Q:J!sN,5!sN-|Q2!-l1+F6!s_$!s=%!-oe$!#O;%F7!#9},!-l//!sI,8!#9}%!s6'!,~R,SF:Q:?!sA,;!v20F9!v2%F9!v22<Q:C!s[,=!v20!s[%9QF9!v22>Q:G!s[,?!ub,F8!v20@Q:J!sN,A!sN-9Q!-l1,FB!s_$!s=$2SQ:MQ:OQ:PQ:RQ:SQ:TQ:UQ:VQ:WQ!-og2YQ:[Q:\Q:^Q:_Q:`Q:aQ:bQ:cQ!-m,0Q:hQ:iQ:jQ:lQ:mQ:ofM!-l-$FC!#C~+HO2SFDQ2>fH!vD&SFEfU!sO&F!sO,PO2SFGQ2>fP!sO+Hf]!sO&I!sO,XO2SFJQ2>f!#7n&SFKfe!sO&L!sO,!#kJ$f`!sL+Mfm!sL&N!sL,h!sL%h!sL+Ofu!sL&P!sL,!~q%f!~p'SFQf}!sL&R!sL,x!sL%x!sL+S!#s{'!#xB;!s%%!$#%'!$9t'!$6v%!-kA'zO3SFT!$=:+!-i$0F!$6R&!s/\!$#XB!&N\:;Of9!#O_0!&N<1;QO4O4f9!&NE+9!&Nn8!s{/T!s{0!s2/!,>$,9!&O51FV!#wkY;^!#MX:;O6SFWO7SFX!#N\C!$$J9!-QkIE@Q;XQ!-Q6,!$%KC!$'ED!-E}C!%8DE!$8rC!-C`D!,=|~!,=|8<O6SFY!,=|$F!%<PC!$+IO!#}w@!&l@08>O2!'UX$!,VE+F[!$,'0SF\!$,8sF!s+$G!#Tg?!s%58Q:kf9O2SF]!-:O+@T!#;|'f2O2f:O2SF^!#9]&Q4WQ!&Ry$=E!&lz+!+E9,>1!+E9+?DQ29Q<!%u3$SF!,SC$D!s4&`!s4$E!s4&aQ!$Yr$;O2SFbQ28fCQ29f=!%un&Fc!t0&;!%un'<!%un$FdO2SF!/I}&<O2SFf!sR&!&I?$Q2@!#Vf0!s+ASFg!sMD!$/wN!-5S-!#Wh+>;Q2>f{!#=k%hf{!$;7Q6fO1f|f2p+01Bp+03ip+03kp+03l!-4u&4Pp+04Qp+04op+050p+06Wp+06XO!%Vq/!s+$J!s+$K!s+$Li2u3H1!#V}$ui2v3H2!#UU$vi2w3H2!s@%wi2x3H3!s@%xi2y3H3!s@%yi2z3H4!s@%zi2{3H!#Yw%{i2|2r!#WI$|i2}2q!s2%}i2~3H!#Yf%~i303H!#Z,$30i313H!#ZL$3!#WL${i323H4!|:$32i332r!sR%3i342q!s2%4i353H4!|e$35i363H42!s3$6i373H4!sr$3!#Y6$zi383H3!v/$38i392r!t?%9i3:2q!s2%:i3;3H3!tr$3;i3<3H!se%3<i3=3H3!sM%=!sx$yi3>3H3!tr%>i3?2r!ux$3?i3@2q!s2%@i3A3H3!tr%Ai3B3H3!tr%Bi3C3H!uf%3!+v3$xi3D3H!w{%3Di3E2r!t+%Ei3F2q!s2%Fi3G3H2!tr%Gi3H3H2!tr%Hi3I3H2!tr%I!sx$wi3J3H!#3z$3Ji3K2r!tY%Ki3L2q!s2%Li3M3H!#4M$3Mi3N3H2!tr%Ni3O3H2!tr%O!sx$vi3P3H1!tr%Pi3Q2r!sR%Qi3R2q!s2%Ri3S3H1!tr%Si3T3H1!tr%Ti3U3H1!tr%U!sx$ui3V3H1!tr%!#6$$M!s+$N!s+$!tE%P!s+$!-<-%!s+$R!s+$S!s+$T!s+$!su%!sh%!-;b%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!-;@%!s+$^!$5H%9!#cK$Q9tQCq!+EW$Fi!#cW%!#4%$QFi!#4&+O2eg03NQSFjQCqQ8DO2eQ4Sp-0g03O\SFk!#zb%CsO3g03P9SFl!#{',g03QCSFm!sL-SFnO4Q!sv%FnO2!%Il,101eQCteQBKQCvQDV!#zP+1e!tn%?[!$;<$DYQDZQD[QD\QD^QDaQDcQDeQDgQDjQDmQDnQDpQDqQDrQDsQDtQDuQDvQDwQDxQDyQD|QD~QDzQD{QE0QE2QE3QE5QE6QE7QE8QE9QE:QE;QE<Q!#nbD!#mM~!#mM%Z!#mM$Fo!#lA2!#l</!#jNsmO2SFpQ!#jE'!#ia^1]f8p+04:p+04N!#ia&!s+$a!s+$b!s+$c!s+$d!s+$!%[a$!5;]$g!s+$!56|$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$!%CA$!57?$!-D`$s!s+$tQF7QF:QF;QF<QF=QF>QF?QF@QFAQ!#QD2!#d^KEJQEMQENQEOQEPQEQQERQESQETQ!#a|1EVQEYQEZQE[QE\QE]QE^QE_QE`Q!#_B1EbQEeQEfQEgQEhQEiQEjQEkQElQ!#\`1EnQEqQErQEsQEtQEuQEvQEwQExQ!#Y~1EzQE}QE~QF0QF1QF2QF3QF4QF5Q!#WD2!#T8~!#T8&QFCQFEQFFQFHQFIQFKQFLQFMQFNQFOQFPQFQ!#QQbFTQ;!#Q8-q!#PZ&!s/[!#Q89SFr!~p+!#OHD!#Nf~B!um$o!#NfR!-tzC!-oMD!#O0,!#JM&SFs!#JP~!#JPF!#JF-1Qf7Q1RO2Q!#J<,!,y_'??!+6k&=J!&uz&Ft!sC'B!sC+N!'7~&!#HD6SFu!#HGysQ1tO2!6Hq,!#HDI^O1ftf2fyp+03_p+03bp+03cp+04Gp+04Hp+04Ip+04gp+04hp+06Op+06POGSFv!wq$!#HD;!s+$u!s+$!sP%w!s+$x!s+$y!s+$zpB21!#D^%!#AI$!#Dw$!#Ah$7!sJ-!#B<$!#Bg$!t:$3;!s+$<!s+$=!sz,3>!s+$?!s+$@!s+$A!s+$B!s+$!#ER%!s2$D!s+$E!s+$F!s+$G!s+$H!s+$!#E&%!s2$!uN$3!uN$3!uN$3M!s+$N!s+$!#DZ%!s2$P!s+$Q!s+$R!s+$S!s+$T!s+$!#D2%!s2$!#D'~!#D'[mO2SFw!#D'1w!#D'/!#C-%8H!#C~'Q!#Cy+uO3Q!#Ct/Q!#Co+uO3SFx!#Co+x!#Co5v!#Co$xQDU!#Co+6[!#Co%_!%_N%!%2P;!%1of!%0sQy!%0saCDQ!%0N+QQCG!+G@$2!#31?!%0L5!}u$`!%0Lo!%/[Kv!#[i/!$ZmOCI!y|&CJQ71!#X,2!$Zo-!%/H,@O!$Zi2!{16oO2SFy!vl&!{1'y!t3,!{1-K!{17w!{1>wO3SFz!{1,z!{16x!{1%zQDT!{1-]!tZ%@B!#KzkzQD{!#L$%!#KzH!z7&!$;XL2Q4d!'YF4!s2'!#LR|;`!#LD?!#e@P<4Q4L!$8Y3!%;]W!z#&f1!-c3$F{O2SF|Q!$8C->x!'OY&!sQ%2!$8/5!~49:p,1SQ6\fA!#L~$!~//!#L~~!#L~4!#LT~!#LT~!#LTf!#OrM!#L~~!#L~v!#KUq!/DT,!#IH~!#IHZw!#IH0!#HQrQ!#G'~!#G'~!#G'~!#G'~!#G'~!#G'&qO2SF}!#G'1}!#G'7N!#>x6y!#>x=yO3SF~!#>x+~!#>x5z!#>x$|QDSQBKQD}!tp$!-$x%G0!#C\a!0?[,!#<rE!'\8+!#C\GSG!tg'9eQFp!#CO4SG2!%Y#/<O3SG!#CT/!#F3b!%X6I!+/H$!#zv+G4!#F6P!#xr&1!'^7$!wb%5!#F886!ud06!ud/!z@9kO2SG7!+M@/QG7!t8/8!zC-@!zC7{!zC>{O3SG9!zC+G9!zC6|!zC%~QDR!zC$oQ29Q@V!#N@,QG1Q!x<%!%L80hO!x>pK!x>I!'dT$!#KKYL!uS$k!#KC=F!uY?!x39bO2SG!+RM0QG:!'lG$!#3M1R!x07}!x0>}O3SG;!x0,;!x06~!x0$D1QDQ!#pC,!3$Q&!&1L+!$v7&O2SG<!$_N$G=!#5T0G=!#5T+!#Kz<]!s~6!$lD$G>!$hg-G>!$`K-!t]8Z!s]%?!s]$!#G]0!#M2~0!-PBN!'@B'^Q;@!#go+G@!sP&!s/\!#go:GA!$:+C<t!-Of-f7!'ab$7Q<s!+hr-o!-&o%O4SGB!#tR~!vF$d!+y1$GC!#O4W!t5B5T!/Nn,GD!#F+C!&KWD!&K5C!/^8D!#j/E!&K5e!-%JE!$eE;=tO7SGE!sg[4QFWO!$9+N<:O8SGFO!%>R3O8SGG!%>YmB0128i3W4__p3pB013W!~5B!#TR'5f1O2SGHO2!#Ty+>b!s%&!-g&'?B!-$m&>f!+Di3!+}$+!+Di$Q>!41]$!'d1$X!/Hl&8Q=ffA!s0&efCO2Q!$7L$!tW%<!#V'8!s+VSGI!#:m3!%@EG!#LL$pB113W!#}M'!'dX,!#mw:Ap!/EZ$!#7|8!2K2$GJQ1\O2f@fKfMfNp!/Et&mp!/Ej%!/E[7[!-d9/!#XX~!#XX+!$fT$!#X^'8QG<Q1!$fZ0!uZ4!0[C$GKQ!$Ss-GK!$M%%Q74!s3,!#QL':?!s;'!0@y04!t-6!3=Z$G!$c^$SGMO2Q2>QGM!sz&!sx'CQ!sI&!0A:0!sx7W!sx%N!sx&O!{&%GO!$gZ3!sI&!$Sy+1XQG>!s:%!$gb0!s<'!0AW+!tG7Y!tG%!$RN$QG!$dO'!s~$!s<&!sb%G?!s4+!#]+~!#]+~!#]+~!#]+~!#]+bFRQ!$U][!0D&+!$U]&<^O3SGQ!$U]+!#Bj%@Q;2O3SGRO!$'Y,G!sw'!s/\!#Bh;T!$'Y~!$'YRGC!$'YR!#@P~!#@P+!$SA~!$SAM!$R_O!$QU2!#@0$UO!#c_~!#c_T8f3O2SGVQ!$QA0!'}F$!,>|'!$QH%FtQ?DQF_QF`QFaQFbQFcQ!$P1$1Qf;!$O|V!#?J0W!s;2!#e&a!$-U$!$Olfhp+03j!$OlEOFSG!#am$!#fGc2{!s+$!&bN$}!s+$~pB21!$O~$!$Np&!s2$!$Iu$!#fw~!#fw~!#fw~!#fw~!#fw<8=O2SGY!#XI1Y!#fw7?!#ZP5D0!#ZP<D0O3SGZ!#ZP+Z!#ZP4D1!#ZP$3QDP!&b9%G<!~_$!&^w&1QQGK!$[9%!&|_%012@!#Z}+G<O2SG[!sR'<!sR,SG\!%kM>!&w}~!&w}~!&w}~!&w}tSQ!-U5-SG]!#9c4!#9\c!&x$W2:QA!#Q$^!#8AH!+6,EV!#8;,f8f:f;!%i{/2\!$4Z+p+05HO@SG^!v@$!#7`%SG_!%suJ!#Ds'!'}d+G`!#D'&!s/[!#Da;a!|o+!'9LD!%t'~!%t'~!%t'z!'70-!#r3?O!#r31b!|ov!%t4]!#7=$A2!#7=+!}$~B!%t4X!}8/!}26?p!&yA&A!}A1GOASGc!}A/O4!#9{&:O2SGdQ?TQG<O1SGe!4_t%!#<n12O2SGf!sU&gO2SGh!#:h&f!#:h-i!#<w,E!#<w62!#<w=2O3SGj!#<w+j!#<w53!#<w$5QDO!#pI5G<!'6G,Gk!#pA%l!#>v1l!#pAF!#o1-]!s]$?!t&/m!#pE/m!#pE4!#YK4\!s`%n!sm/o!#pU7!#pI~!#pI1!#nx,!#n/~!#n/$GC!+YD$Gp!#n/?!#hEtp!#h=NQGH!wi,!#hA-!#f1~!#f1EGJ!yP/q!#f%$>!#f%~!#f%yk!#f%4GK!uR/rQ!#ey/r!#ey-r!#ey6r!#ey:GL!s~/!$YD$SGt!#eq%t!#eq4s!#eq:G!+^e-Gu!sp&!4UC%Gv!#ei4u!#ei41QQG>!sm/w!#ey7w!#ey7GP!s`/!%70$QGx!#eq/x!#eq/m!#eq~!#eq~!#eq~!#eq~!#eq~!#eq<!#cy~!#cyUp!#cy:!#`:~!#`:VQGV!|`,!#`>-!#^urQ!#]X~!#]X~!#]X~!#]X~!#]X~!#]XZYO2SGy!#E`1y!#]X7Z!#G_64!#G_=4O3SG!$]K+G!$]K5D5!#G_$7QDN!#G_2!#9V%<!%zQ$G{!#IB%|!#Ge%!$GV1G}!#GeR!#FMKDb!#G`8a!#;:$~!to%H!/Ie$!u9&H0O2QE4!#>4/!sh5c!sh$H1!sh$!#`0'!#HB-]!sb<b!sb%2!sb,SH3!#Iu-H3!#Iu1!sp;d!sp%4!sp,!#Iu6!#IKd!#IN0!$9H=8!$9H,8!$9H$8!sD'r!sD/!%L<:O!si2!%L<4<p!sy+!$bT&8Q;T!&B8&SH5!#K<}!,;5$`O2SH6!#Vx&H!#K<0SH8!#;XY!#LeN4N!&x?+!t<C!s}E!#Y='!sr+H7O8SH9!#yWD!$<7~!$<7~!$<7X!$;+:0Q!/cQF!$<S<!$;jF!$<P=Y!sd-!$<%9H:!#Acs!#RjO!#Rm%f7!#R_,SH;!#9-,Qf6f2O2SH!#9-$!#7+$<!6LL%SH!6R_%Q!+yv$8O2SH>Q!s%%!#{V%L!$<]+!/?7$Q=!,;:&28Q>j!$<6&:nfCO!$<J&E!#6t&f=O2SH?!t_+f=!$<JlH!6EU4!#D/R!#UK;!#8j:j!#8j$A!#;&%!$sL$SHC!#U|Hj!#U|$HC!#Ul$7f8fLfN!0[l$lp!0[]%30!#Ui'4p+04<!#|d&5\O!0X<$!#Un~!#Un3i3X!%|p&!#E~$!#BB$!#V$-|!#V$1!#@8%K!vC&D!vC&EQ!#V--HE!#V-,!s3+!#V--!s;&!#V-2!#V1+!t+$F!t+&G!#UB$HHO2Q2>QHH!#V43!sI&!#V42!#V7+!#>w+!%v,%HJ!{-%HJ!#V73!sI&!#V7/!sp&>!sp/K!#V:6!s<'!#V:-!#V=+!sc,!$?$%HL!#V=-!s<'!s]0?!#@;-!#VM~!#VM~!#VM~!#VM<8!~H86L!~H%M!vw-!'nC'2@!x?$SHNO1SHO!#Qb+!sm5M!sm%!xE%SH!sI%CQ2@!x9$Q!#Fc%!{j$!s3'!{j0!s;%QE1!#^r2!t95!4^$$H!+z4%HS!y[&!0kl%H!0kl0!{w$!sI%Q2>!uH&2SHU!|&&2@!t6<!/`=$HV!t6&W!t6&!&$7%HX!|:5!sI%QHN!#_K/!t$5!/e>$HY!t$&Z!tm&!|J1Z!ss2!tu;Q!ss%[!ss&\!s]&\!|Z0!s<&!sm>!'FW$H]!xv/!#\s~:jQ:lfEQ4RQ:eQ!1c/$!y;&E1eO1SH^!#<]$Q2>f@!sA&SH_!#]HLp+01FQ:gO!yj,p+01A!xx$!s0$!#7@&!#]q7!#~=1!1T6'!011'!$D[';@O3!%s-0!#}t+!%-uE3QE>!&Bu1!'DB8!%rR23Q<rO4!&CL2!#L/C!%lP9!1vvA!1DK$!+2r,!#EHY!#M?K6fO2SH!%0i'!&AV/!#M1P!#acJ;]!1EM+;aQH`!1Hy6!$C?&!%WNi8f3Q>>O!&BL&5!1$S,f!}`$<?f!1ns,!#XD$f3!$B'A!#DP6!7ZR,!{d$D!#</%9Q2:fKO2!s:$fKp+01Ef:!$@l$J!%X5/!#ab_i3Y3H!&BS$3Yi3Z2r!#`s$Zi3[2q!s2%[i3\3H!&BB$3\i3]3H!&Ba$3]i3^3H!&C$$3^!sk'_3H!&C_$3_!t3$!#biGSHa!s/$!#bl~!#bl~!#bl~!#bl~!#bl=eO2SHb!#`g0Hb!#bl7f!#bl66!#bl=6O3SHc!#bl'Hc!#bl57!#bl$9QDM!#bl<[O2SHd!#>C%e!#bl$Hf!u'2f!#bl~1QQG~!tW&g!#=9%!#a%$g!#bT4H1!&`j%!#b<=H2!sJ,SHh!#a|/h!#a|7H4!sX,!#ad~!#ad&!#_vD!#^o~!#^o'A{!#^o4!#]v/!#Xo~!#XoH!#X\-H!zm%O2Q!#XG'!#VC~!#VC$HA!zY&i!yf&j!#V'Pj!#V'~!#V'qpB!#Uw6He!#Uw;!v7$!%'~$SHlQ!#Uw/l!#Uw-l!#Uw6l!#UwA!t+$m!t+&n!#U&%oO!#L~$o!#Uw4n!#UwA!~r,!&<7$SHq!~w%Hq!#Lc4p!#Uw>!sp,r!#Uw7r!#Uw>!sc,!$/-%Hs!#LC/s!#Uw8!#4N+!#Uw~!#Uw~!#Uw~!#UwAHM!v_-!#UI-H!wW%SHtQ!#U1/t!#9X%!z|$!s3'!z|0!s;%!#U15H!+at%Hu!xU&v!zq&v!#:T/!zq$!sI%Q!#Tf4HV!sk&w!sk&!5\u%Hx!zi5!sI%!#TN2HY!sh&y!sE%!za2y!s[2!tE&[!s[&!+a&$QHz!zY0!s<&!sU,]!vu-2SQ!#EZ~!#EZ~!#EZ~!#EZ~!#EZDpO2SH{!#CU1{!#EZ7q!#EZ68!#EZ=8O3SH|!#EZ+|!#EZ59!#EZ$<QDLQ!'~G$D_QG0O!1KP&!'+<$2SH}Q!8<G%3Q`SH~!t@+1y!+?%$4TO3SI0O!0%F_!#Tk99aQC;!#T6-!#U:[!1BG+I1QG4O!2P[G!$b~$C!%-Z%F|QG5!#EV,!2Pc-4!2Pc1QBKQH}QI!2S,&!v04!#Y6$!v5,!#U~?_Q4IQ?0!#D@&!u-:QH}!0D$0g03R`SI2!wy,xQ5G!%M=lI1!%D|O9eQF|!#D>37Q!%LU~!%LU;!#H9$<VQ;WO3SI3!%GK]!%L`%QF!&C-$!}t$!u]76!u]5Q5Kg03T5SI4!2of'5G!~n&!'50&tO2SI5!6rW+I4Q3PQ29g03TOSI6!s`+!sX'5R!xU$t!75R&!sg$7!6v%e4I!1}D+!zD<I5!zD'SI8!7#J+=!#3^&x!37K$f0O2SI!&^i%I!v_$1xQ:5O2SI!#<6$+04ff1g03U1SI;!se31O2SI<O2SI=!sh$<QI:O2SI!#]r%!s<+!s~%!#Fc%2SI?g03UXSI@QI=QI>!sO32Sf!'+V$2Q1tO1SIAO2SIBO2g03VASICQI=O1Q5NQ!#Lx%>!sY/!s4$!wj$CQ2>f1f0O2O1i3`1ypB013`!sN%SID!u#$<!wh&!u>%EQI:QIBg03V_SIFQ!#N241Q!t;0!s18!sJ$Q2S!t%%g03W!'`}%g03WhQ1Q!td&4O2i3a1m!tf$ai3b1n!s1$bSI!2VF$x!yU'xO2Q:5QIAg03XLSIH!zF&!s%%3P!zL$!tZ85O!74g&Pf0O1O2!uu'I!z_&I7O<OBO<O6f0O4QI?Q!':x4!5xe%SIJO1SI!#X|&3PQIJ!s>%L!#XB6!#X6$!#XH-!$[Wh!v{'!|X3f!#i}Z!}%?<VQ4!-I?K4hQ5TQI3!#jO5!tIV!,%+%!-Mp'IM!tLG!1WE,!#WDH!y^'!~:$<X!-D0$>!,%I$<!&fF$SIN!#AY$8Q29!+01$Q2>f2Q4!%~N0!#V_'f0!#3%%FO2SIOp,1SfDO!#9[-!%s6~!%s63i3c3Hx!#g?$cO2i3d2Hx!|y$d!{u%O8!'Xs2Q1QQG!%kk$SIPO2QG8!uw%!#Bk&Q!#Bf-PQIPO1g03Y1SIQQ1lQ2!1[5$!%y|$T!5_>$e!#D\1D:O4!#E+4;!#E+=;O3SIR!#E+'IR!#E+5<!#E+$?QDK!$~$2!$~''Gr!#O%&!uf,!$Z9'IS!uX3VQ1Pf0O1Q!uR%!#;'&2:O2O1SIT!uZ-!vn$!$~t$8Q!$~l$Gk!t;-!t'5!v]$G<O!+d]-!#FO$U!#FO-!s%5!,/s~!,/s~!,/s~!,/s~!,/s~!,/s~!,/sGG]!#6[@@n!$xM0IVO!,/I~!,/IxAb!#RF'Ab!~P/W!#Yt/!s+~B!#hSJ!,\,K!%'\8!'yE52[!$y_Ep+05HOGSI!$^//QBKQISQIU!#PYf!#Rk$!7WBDIS!0m[1!#PT,G<!#K8'!%,jC!%+L~!%+L~!%+L~!%+LVIV!~@w!s+$!%'wZA3!#RH0!}Bz!s+$7Q!%&`0!#SD'Q!#S?,!2l8'!#SD/!#3n+Y!#SI4Q!#SD8!s95!#SCh!}-FY!#SC+Z!7QT'I[!#SF+GKQ!#S<0GK!uB$!us&1SI\!#RI$p+04bf1Q!#SA'GL!#Pw%]!#RP+GLQI\O2SI^O2SI_!#A]%!sG'Gs!#S:$`QI@QI]QI_Q!sc2!#Q/-!w0&1SIaO2SIbO2QICQI]!#S5?!#Rh'IEQI^QIbQ!#RX^IGQGLQGL!#Q,%GLO2QI\QIaQ!#QlMII!xo8SIc!#Qa-`QIKQ!#Q2~!#Q24!#}$A!$>?2G!-7o,Id!sE4J!%=u,I!/}o&!s/,d!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ'!%J+9!s$~!s$~!s$]SIf!$N/E8!/0FC!$sU$T!$sI/!/0S$!$NC';U!$t@0O4SIg!#c;v!':J'?jO3SIh!#cIS!sg%Ih!%@<$IiO!$O$K!-8HU>vQ4!2b$Q!-8u'!t`y!/,K$!t`P!/14ed!vEG!/3~~2!/0j&!upQ!/S-c!/3~B!up&!/3~M!/2Ae!&3H[!#USE!/4j+!$w-G!~IE!0?t&I!wX$!0~&'!t$`!&ls%j!#^0'!&{s,!up9!#n_H!,SE1!s$5SIl!$G>y!$x~A!#z|$Qf0f3O2SIm!#oq/Im!#R#-nO2!/4r+Qf8!#RP$@}!/TK/=If9O2Q=G!s8,Lf3O2Q>cO2Q!18d$!/Sw$@0!/Sw&=ZQFbQ!$xy$@O!$y'&B!t-%=bQFdO2Q!1sZ&f<!-?h$>f=!&6[$=!5Kj$!#`VeSIo!#U}W!$In/!'5+7!$IC2kO!0f+,QIO!#`\+Dp!2U/90p!7sa%!$IP$=p!%v6%5\p+05]OFSIp!#WR,!#sr~!#sr3p!#sk%p!#se4GdQ!%\M'8Q!%\/-!yp-q!#p;EgO1Q!#q+/!#s`3=!#s`6>!#s`=>O3SIr!#s`+r!#s`5?!#s`$BQDJ!#r?%!#g}$Gk!z]%!%<#%!#s\'!#[G'ZO2SIs!uB9k!#rW5t!#rW~!#rW~!#rW~!#rW~!#rW~!#rW~!#rWe!#=EF!/:Z'Iu!sVAA?!#s+/!#s%~!#s%yIW!~&%!-Ox~!-OxYQ!#qK5sQIt!#qKgUQ4IQ4N!#Fv'!#gC:s!#qK=k!#c;+!&$\~!&$\~!&$\~!&$\pIu!|\v!&$/[!/76~!/76%Q!&#30!#xD~!#xD~!#xD~!#xDu!#N;E@n!#Xu%!'8:2!#8;t!zc?!%}uG3!%a#,!#y1~!#y1@!#vK/r!#vK2rQ!#v><s!#v>%w!#uY,s!#v>%xO2SIy!#G`%!sG1!uk+!#vK$zQI@QIwQIy!sO3!#v6${!#v6%w!#v6LxQI{!#v6csQGs!#v6&s!#v6+!#uK/z!#uK~!#uKW!#do,!#cUxIi!#cGZi!}P$!#[~4!#V`~!#V`CIn!#VW0n!z]1Q!#T$fQ!#R_~!#R_[!$GF-I!$r~%!#R_%ZO2SI|!#RZ-!#P>8Iq!$Du+Z!vW-!$GN?@!#Rl6A!#Rl=AO3SI}!#Rl+}!#Rl5B!#Rl$EQDI!#Rl0{!uO%!%+#%!#Rl+!+dD%I~!#Rg8{!#Rg4J0!#Rg~!#Rg~!#Rg~!#Rg~!#Rg~!#Rg~!#Rge!-}yC|!#R:~!#R:~8QAdQ29!-NJ~!-NJ[!#R25~QJ!$n2g4NQ4IQA{!#R2C~!#R2={!#R2~!#R2~!#R2~!#R2zAU!|Tv!#R2[k!#R2~!#R2~!#R2~!#R2~!#R2~!#R2QA?!#R2$J1!#R2~!#R2hk!#R2~!#R2WHD!#R21HD!#R2<HF!#R2$J2!#Q@+HF!#R2$J3O2SJ!+p$%!sG2!#R20J5QI@QJ2QJ4!sO3IaO2SJ6!#R2$J2!#R2KJ3QJ6!#R2bHFQHF!#R2%HF!#R28J5!#R2~!#R2~!#R2\!$5x'4NO3SJ7!#R@YJ7!#R@~!#R@Z!$%e%ZO2SJ8!#RK/J8!#RK~!#RK~!#RK`|!#RK/[O2SJ9!#RK-!#Oz8I|!#RK+!%k3$!#RF@C!#RF6D!#RF=DO3SJ:!#RF'J:!#RF5E!#RF$HQ!,S5$!uJ+HdO2QG\!#R>+[!+M}$J;!uB8Hd!#R>5<!#R>~!#R>~!#R>~!#R>~!#R>~!#R>~!#R>eB3QGb!#Ql~!#QlsB5!#@q&b!&{_0!#@nY!s+M!#Qt\J;QJ<!#QtfA!3;$$i!#QtBJ;!#Qt<Hd!#Qt~!#Qt~!#Qt~!#QtzB3!|\v!#QtZ!-v{~!-v{'!#Qt~!#Qt~!#Qt~!#Qt~!#QtK|!#Qt%=!#Qt~!#QtgB:!#Qt~!#QtXk!#Qt2k!#Qt=m!#Qt%>!#Q&,m!#Qt%?O2SJ!$KL%!sG2!#Qt1AQI@QJ>QJ@!sO3!#Qt$B!#Qt%>!#QtL?QJB!#QtcmQHm!#Qt&m!#Qt9A!#Qt~!#Qt~!#QteA{O3SJC!#QtZC!#Qt~!#Qta[O2SJD!#Qt0D!#Qt~!#Qt~!#Qt_J9O2QGi!}~&!#OE8J9!#Qa'2B!v[$!#Qa@F!#Qa6G!#Qa=GO3SJE!#Qa+E!#Qa5He!-j}5!s$3g03YQ!t2/!,t{$!t5$O2SJFQCsQ7=QJFQCu!s/'w!s/'y!s/'{!s/'}!s/&D0!s/'2!s/'4!s/'6!s/'8!s/';!s/'>!s/'A!s/'D!s/'GQ42QJF!$prDSJGO4SJHeQJHQ78Q5]Q5]QBjQ2!uH$IQ5OO2SJJQJJQ5]Q!s7$p-0f0!sM+p-0f1g03Z`SJK!5mO%5`Q1=Q5OQ!/,5'!,sS$^!,sSeZ!,uWCZ!,uWIf1!/20$O1f!%Wx%e1si3f1kn200113`00012113e13fi3g1a!s?&g!s?'`13b!{i$gSJLQ5`!v?%Q5`!v:%!5\1$O!%3l'O4SJM!wj$J!sS7m!sS4N!sS=oQ6ZO4Q5!x-$O!sN=q!s{4P!sS=kQ1w!s{+Q!sN@R!sN+R!sN=b!sN/S!sN&!t#>8=!t|4T!sS=2Q!++T$!sS,U!t1'!w+'!v`+!vA+!uu+!tU+!u7+!tpHY!tp4V!tp?!#8D&!sX0W!tu~!tu&e!tu4X!tu@Z!sS1Y!tp~!tp&p!tp4Z!tp@[!sS1[!sS<7oQ6^!z4+\Q42QJJO1SJ]O3SJ^O3SJ_O3SJ`O3SJaO3SJbO3SJcO3SJdO3SJeO3SJfO3SJgO3SJhO3SJiO3SJjO3SJkO3SJlO3SJmO3SJnO3SJoO3SJpO3SJqO3SJrO3SJsO3SJtO3SJuO3SJvO3SJwO3SJxO3SJyO3SJzO3SJ{O3SJ|O3SJ}O3SJ~O3SK0O3SK1O3SK2O3SK3O3SK4O3SK5O3SK6g03[kSK7!#6m%!&=S$!#6+'1\O2SK8Q1dO2!sB$l!sE$lQ3!'6P-K9!sO&:QK8O!0`q,Q?M!#XJ'I\g03]!%h8'!sV$;!#ZB%I!%zX$>SK<!5=30\O!&YL,1\!&YL$K=O1SK>!s<'!sS+!&2z$\!tR%74!u<3?!,_e1!t30Di!#?P+K!,qO%K!+4L0!5=:0!-6c%!tb%2SK@!sf$!s7$!sf%9QK?!&&h3!sf1K!'-D&K8!&&[1!sN;!u,,!sT+K8!s@&!&-I%!,xq%!v>,!,b|'\Q?J!,bq+!v2$A!,bq4!v+4!&UN$QKA!v+5!t:'!us/A!us&A!us5j!uE2?JQ!,bq4!ug1A!,bq-?J!s:&!ua%!z5&!ua,K9!xs-:!ua%!zZ+B!ua1!sc'!ua0B!ua&B!ua4!t:+!ua/!$u#%KB!ua4!sU+!u?+:!ua2!sH5BQK9!xD,:!s:&!&\:~!&\:7!up%QDieSKCO1SKDQ!&\=,!sD%SKEfMQ!sE%FQ28Q!,R`'!sE&GfU!sE&H!sE$!,RV&!sE&I!#]<'!#Lw?!s%7!%7`$!0PR4!5;`'!4;3+!&\U'J!&\U,!%E@&K!0L5&!5>=4;>O3SK!&]M&!-ba';JQGQ!si&!tN,!5=c'x!sM,!sv3GO3SK!&^<'zQ!5=26K!0Tx&!s/,J!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ'!%Fx~!%Fx~!%FxrKN!%Fx>!s+/5Q2Sf>O2SKOf?!%F_,!s2-SKPf?!%GL'!%G:-Q!sY05!%H$3!t+%<O2SKQO4SKRO!58V;!t\-?O2SKS!t\;f4!t527Q;!s~%3!tk1P!sh3!s\0?!t;&=O2SKTO4O4SKUO!59?[Q!58<P2]O2SKV!58<;11!=d$$KWO2SKXO3!&n>9!#hGQ!,_^8AO6!u&G1:O2SKYQ5TQ!-5c'SKZO7SK!3U_D!vS:!3CzUEA!3Cz1SK\!wAI!/9Y%!w6$KV!4GL$K]Q5UO3!wO3EA!+UU$K^QKYO3SK_!wBcH!#l'AH6!vw0O7SK`!vtZ!v-K!v$+9j!ux84hO3SKaQH6O3SKb!z<d!tZ?!,%r%[!yn+c!zl;BO6O7SKd!v;~!v5&!v06EO3Q;[O3SKe!v,M!xe@`!{40SKf!suD!1^`a25O2SKg!2c~0UO2SK!3[o%K!s'$jQ4IQKV!#t#GK]!sS$g!zz-k!u=~!u=$3GO2SKl!1`w$Km!t|Ul!t|-n!t|w!tc&g!tcIj!tc4o!va}!#5`$@bQ;ZO3SKp!s-&q!vdUp!u#-r!vdxq!vdU!tc/s!tc~l!tcIm!tc4t!#3:_!2e]%!3kN'Ku!su`!%VX$K!+h^'Kv!suC!%V-D!t?@<9Q4!2KM,4JO3SK!2e9NKw!#=K$!sl+<9!{?0<5!#7P$5UO3!$%:,O8O8SKx!$3n0SKy!$4%y!'l5-H!s+$Ii3h5__x1!#~U$hi3i!s5$!+fq$ii3j!s5$4!s5$ji3k!s5$!tF$3kp!$&KM!s%7!'2g':!#b-&tf?O2f;O2SK!&h~+28f@Q2>f>!#]n'{QK=!3^c'SK|!#eY&lQ<B!#j4,!#c'&f5O2SK}f@O2SK~!s~-Q!4LN&!t#&L0Q!ss,Qf>!,W/$!sm+6O2SL1fAO2SL!'4`,8Q:nfEO2SL3!se+f@!s],7O2fBO2SL4!&kI+!sJ$AQ2!56M/@QFdO2SL5!'T:$!s:$A!6Bs$!$US$!0V;%[!%ZA&!52u$KO2SL6!sI0!s_%8!tG%!sP+=cO2SL7f!+k3-1QQA^!v8$L8f!<C^&QfD!1j<$A^!sQ11lfB!uv%9fAO2!sW0A`O2QL9!sW1<RfB!sN2!0ti$!+}c%>Q1!'Vn%!tr&!,|u&!546$SL!+lx%2:!'W<&!uT'1!vI$;!s\%!s3%!59q'QL<!xu1!sN$Q1lfC!vy$!$1N/!$M:`SL=!sYP!$2XT!54O33h!s+$i!s+$j!s+$kpB!';H1f!-d1%L>!v]&!z_$?f?fEfLfSf>!'%3C!+Uj1?O1fFfMfTfDf4fKf3fRf2fYf`!&@,0Bp+03Cp+03Dp!9z`%4Hp+060p+061O!&p@$!$?0%!s+$!'<^?!&r8~!&r8~!&r89:Q!$0?CY!$0?eU!$0?CU!$0?ISL@!6G;8O2SLAeQ!s&&SLBQ78QJJQJLQJNQK5Q!#{10!u?$!zO%!2WR%LD!#{/09!#{/,LE!sR&FQLC!}f/SLGQ1e!#{20^^SLHQK;QK<!65L'!sc$I!#t`'!s;%!#ta&!sy$!6vr&!sP$J!-H9,LK!65L'!sB$L!#ti/LJ!#4d$LJ!#ti/SLM!65I'!s\$N!#tp/!s\%9QL!'\n0SLO!65I'!s\$P!#tU+LC!#tw,SLQ!65I'!sO$R!sO-!s>$!sP,!sa%S!t:$!-KJ'!#zH0!v&-1]!-K<+!t$$T!#zH1!sc&!uz0!'W0%LT!uz0!-K3&!#we2!sU%9QLT!#zH4!sU'!++U']!#zH2!sH3LT!-J|,!sV$!s:$!ua%!yN+U!ud,LE!xh-F!ud%!sN+V!xg/WQ:?!sA,X!uj1!:nb%LV!xf2YQ:C!s[,Z!up1V!up&V!xe2[Q:G!s[,\!uT-F!xd0]Q:J!sN,^!sN-VQLE!sN,_!s_$!s=$!#zf~!#zf$QKDQKEQKFQKGQKHQ!#y\^!#g;?KP!#dQ36!#e/&2!sV7S!-Ho/!#g-0!#fg1@`f3Q!#e4$SL`!#e7~2SQKl!#e+;6YO2SLaO3Q;]!#d|,SLb!#L`B!#ch[!#bzPKm!#bl'!#bP,SL!5tBC!#ab~!#ab-l!#ab'!#aFM!#`:~!#`:$!xa$!#_yj!'ZW$!#_y+L!u5,!#P:&SLe!#P=~!#P=&pB013h!s+$i!s+$jp!#Oqp8Q!#O`+SLfQK{!#NQ,lQ>5!#IO,!#O2+SLgQ!#N{1<!#N{$!#Ng,!#N]->Q!#NL,!#I90SLh!s5/!s+8!#I<~!#I<+L>QL?f8!#I$%7!#I$\=!#I$/e!#I$QSL!$V6$!#I'~!#I'~!#I'~QL@!6]z8O2SLjeQ!s&&SLk!#GF,OQK4!#GF+!<k`$!6]R%:5g03`@SLl!$B_%:5O2SLm!$B_&!'c5$>SLn!$mW2!'#HlL!#`zC!$`O-O7SLo!#_c_!006'4hO3SLpQ!,}e-!#8RF?yQ;W!#_c-Lp!sr&!3{0+!#5kM!$kg-!<Dh&n!3E/%Lr!#DB%CEQ!,{s$6ZO2SLs!#Vy+!'Nt%1QQCEf!sZ$t!#Vc/!#3B0!/X1+1nO2!-#0/cO4SL!|e%!}1&!zIEoO2SLv!5]e-O2SLweQ!s&&SLx!zG-PQK3!zG,LDQLGQ6]!#Mu,Q!#Mp'LIQLKQLLQLMQLNQLOQLPQLQQLRQ!#K95x!#K92!6cw'\Q6\!#K9%!/D+%Ly!#K91x!#K95y!#HM%y!#K94x!#K95y!#HG%y!#K94x!#Jo16\!#K92!sH3Ly!6c&,!sV$!s:$2SQLUQLWQLXQLYQLZQL[QL\QL]QL^Q!#Hb~!#Hb~!#Hb/!#G@D!#E~f!#Dz~!#DzR;_!#Dz<!#B@~!#B@~!#B@$!#B&$!#A^7w!#A^1!#A6~!#A6KQ!#?\~!#?\~!#?\~!#?\-q!#?\9zeQ!s&&SL{!#8;,QQK2!#8;'p,!37\'!#?\&aaSL|QLmQ!#?B&Q2!'M#@!#>%8!5mnB!'Li$!5mnR<YQ29QIN!5mZC!vVEkO2SL}!5<:-O2SL~eQ!s&&SM0!vT-RQK1!vT5S!vT%Q!vOg!6}gB!#4J$9k!'PH$M1!v]W9n!#@+%9!+m|$SM2!vh_L}!4|4-O2SM3eQ!s&&SM4!v]-SQK0!#g1,!#L/&3KQ!5${$!z8$cB!vd~!vd&!vV&^!vVWM2!758/!0y,1!z0EbO2!vN35eQ!s&&SM6!}[0J~Q!z?0TQJ}!#jk1!#lD+1\O2SM7!#jp$M8!#jp0C!#jV,M!$_E%M:QM7!#jp/M!#uq$!,^Z$\!#3Z%!#k$0dcSM<!#k$'!tL3=!#Cm+!s@,!#Cs&!t;$!5Cl-!sZ%>!#eN,M?Q:?!sG3@!#D,/M>!#D,$M>!#D,/SMAQ:C!sa3B!#D9/!sa%9QM>!#eZ0MCQ:G!sa3D!#C{+M7!#e`-MEQ:J!sT3F!sT-!0]`+!sZ,G!sk$!sC%SQ:8QGn!#E0%!#G='!+Pf3]!wZ%H!v`,1XQM!$`?&Q74!s3,!#GZ-!s;&!vS0!'k_$!t-2!9~A$M!/Y}%M!#o4%M!#o40Q:CQ!sI&!vj0!sx8_!sx%!yS%SM!/HI%ML!#HH3!sI&!#l[,!,hi6`!su%M!sR%!#Hh0!s<'!sh+74QG~!s:%G!$'^+1X!s<+!sJ%H2!s4+:8Q!{q+N!wO,M9!zq-!$h`%!sN+O!zk/P!w5$!sA'Q!ze1O!vm&O!vm0SMR!vp$!s['S!z_1!,ff%M!,ff0SMT!vS$!s['U!z'-!$hr-SMV!v9$!sN'W!sN-OQM!$hx'SMX!s_$!s=$!#KW~!#KWn!$XS$!$fC+!$gb3!$fs'!$f5';L!$gi,!$gk&MY!sq4!2@f,!$fn'!s/%GQQ!,cE&!sf+!3%~&!s/,Y!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ'!$fs~!$fs~!$fsrM[!$fsIKTf=!#~-,!s21!$ff8=!$ff?!$#N$!#~p2!si0P!tA3!si0=QKQ!%D4&SM\!#kSZ!$[x8?O6QKZO7SM]!#^X~!#~D+j!%X2$M^!#~G2M_!#`K~!#`KNg!'2_$M`!#~JQ!w@:!$`=<@!6`?G!uJaKg!#~~1SMa!#~21SMb!#bl~!#bl8!#b`Y8f=Q2>f!-El$O2SMc!#}l/=N!$N464O2f!#P7/dQ28QH?!'#%%!sp&e!#cT0f7O2SMfQ1QQK}f?O2SMg!#J8'!-7M$BO2!#~G-1QQL1f@!#Mg,!'%5%\!6Yy&<If!4h'0f>!2@`$Mh!5^}&=^!sI0<N!s?'L5f?O!$Lr2?f>O2SMif>!$Mx+L6QMi!sP4@!u9%jf?!sP-7QMj!sP-L8!s@'<P!$N0&<Q!tx&@!$M$'A!s0$!sO%2:!+}E&!sL%!1XU%Mk!sY%!s3%!323'QMl!wf1!sN$!2C5$?!$L}p!xY'm!sG>!#hKq!$&O3EfLfS!$&K\!$&I,!$&GPNSMn!#\G-!s+$!#ii~!#ii~!#iiv!4kJ7O2SMoeQ!s&'!#^w+UQJ!2&h&GKQ2S!t'8!2-7$!sr,pB012@!#_V+!#WD+E!sl$!#^U-fESMp!#^U%!&,-1!#cF2!1fP~!1fP+!59_B!'r5$!':1'SMqO!1fSd>zQ29!2{fJ!4j[5W!|q/+05Hp+05IO5SM!,\9$!#e<+!'bZ$2:O2Q?TQGKO1O6!yHC2O2SMs!#YP$!yK2teQ!s&'!yK,MQJ{Q!$QC1JzQ!$151JyQ!$%~1JxQ!#p{1Jw!#fF0RQJvQ!#j:1JuQ!#f|2t!s\1VQJs!zL,M8Q!#f,+r!#]k$!#f,1Q!#f$'M=QM?QM@QMAQMBQMCQMDQMEQMFQ!#by5!,hi$!#by/M!,dG,SMuQ!#bq/u!#<o%Q74!s3,!#bq/!s;%!#bq5MI!s~/v!#]O%w!#^z%w!#^z/Q:CQ!sI&!#bi5M!,a~-M!$+~%M!$+'%M!$+'4M!$'a2!#ba$MM!sm/z!sJ%!#bY1z!s`2!+YE%~!s`/{!sJ%M{!#bi-!s<'!sZ+H!%S?-!sA'MNQMPQMQQMRQMSQMTQMUQMVQMWQ!#`G~!#`Gz!#Nv,!#LiD!#L2D!#K'~!#K'OM`!$L<+!#K$5!#H`~!#H`pMcQMdQ!#Gc0QM!'Bz,Q!#G],!#Bl~!#Bl:Q!#AB~!#AB~!#AB~!#AB-Y!#AB9|eQ!s&'!#9=+WQJr!#@c9r!#93/!#@^~!#@^S!3=]B!'-B$!#@^,}!#@^eA7!#Lc%A6!{t-!2$'G!#@@3!x1;M!''k-!x-2~eQ!s&'!#?}/q!#?}3p!#?}3o!#?}3n!#?}3m!#?}3l!#?}3k!#?}3j!s\1XQJi!#?}8HE!#?}n!#<T%n!,El-!#@5/!#>F%H!,Fl,N0!#@8/N0!#@8,!s3+!#@8-!s;&!#@82!#@;+!t%,!#~9%N!$yr%N2!#@;3!sI&!#@;2!#@>+!ss,!,b4$SN4!#@>$N4!#@>3!sI&!#@>/!sp&!,D~,SN5!#@A6!s<'!#@A-74Q!,d~%SN6!sE%N6!#@<-!s<'!#|#%3!#@/V8Q!,R-%Q!,FQ?5kO1O2SN7!&Yr$N8!w}&!+pF$N8!&Vp&74!s3,!w}0!s;%!,FQF5l!t9%9!t9&!0^C%N;!x5&!6:30!x5$!sI%Q!,FFE5m!t'%!,jo%N!3?X%N!$,O%N>!xE5!sI%!,FFC5n!t$%!,NS$SN!,C+$!xU3@!ss2!tu;o!ss%!,Vq%N!wi&NB!xm0!s<&!sm=6!1nQ$NC!,FF~!,FF3QH^QH_!#El-f]!%hG$NDQ28Q!0;N'!#aK$NE!$L,\!s%27=!8##$gfSNFg03hRSNGQ2SQ11Q6XO1SNHg03i3SN!0R`$u!sB$tO2Q13!s4&:v!>$'3!?{h01!@&$@!s%D!@4Z?!s$'SNJ!s;7KO1SNL!s8+2O4O3SNM!%ip6!8%41aO2SNNO3SNO!sQ';!$&&2:{Q:|!#r-+!$&+$NPQNFQ!vd&`Q!vW0!@9m'!v-22!s>-!vL22!sV12!s84!w98!sY21!s/4!wf5!w<1!::g%!s$~!s$6!yl22!uA41!uk7!vR~!vRK!@&^$!s$~!s$9!{5$!z+,KW!z+3B!5{_$NQ!vw1`!sb+!%s=+!{\%yO2SNR!s:1^O2SNS!|5:\O2SNTO3SNU!sH'xQ;?!{y,!t/2vO2SNV!s:1[O2SNW!s4'ZO2SNXO!%tN0A!}e4}!s+$~Q!1;j%SNYQ;LO3SNZ!sQ'K!sQ0;0Q;EO3SN[!s=&!~6+!tF&_O2SN\!sC'!uf4NWO3SN]Q:{!#}_4!%uT%O2SN^!-ru,!tF$NY!5Cu$N_!t%'!t2+X!tO1YO2SN`!s:1XO2SNa!tZ3!sC&VO2SNbO3SNc!uj'E!ud-K!tu8SNd!w]/!wR3]O2SNe!sC'!%y''>Q;IO!xB5!wK-1K!|q4!s%M!sYC!#8'6O1SNf!s=7!s$:2SNg!wQ$!we1g!yM$!uG:1!s%R!u>-!tj%SNhO1SNi!tlD1SN!,pC$NkQNN!t_,!xa%!}p'!sJ%QN\!u$>!2&5%2QNS!ub3kQNTO3!s4,!#:[-!xH';1!xN,!|Q+NN!s/'W!s/'X!zS3NaO3SNl!s=&<g!8=0,!t52SNm!t83!z<%2!9'1&7|O1SNnO1SNoO1SNpO!~V'!zn,!{s2`O2SNq!uh+;=Q;!5o}'!}J3!vM,!$Ig$Nr!y/6k!,`#$!v$2!sC&r!~f$QNVO!|j/!s$0!u_$s!$4c%!|~,U!v_3!~Q+!~F+Nc!4If%!vM't!vM3!#4M'!sc5;9!~X-!s^&!#8p>!v~$uO2SNv!#8s+!#Tm+4O3SNw!v_9!s]%x!#56%y!vI-|!v1+!#3p5NeQN]!uO%z!#81,1!w$1x!,dF%L!v|/3!v|'SN{!vx&!s/,!u[:!#8l$|!#F/92QN!@G5-!#;\1!#7R+a!y~'WO2SN}!u5%~!#Dv6!#8D'@O3SO0!s='!|5+SO3SO!uc'!xt,!|G'!$HI4!1ph-!4or&!s$/!&0J&O2!t],!#9d+e!u8-!s/%}!s/'b!s~'8Q!8=a0!#8w$!uZ$!29I$!v}8!vr3!|Z%O5!va2!#3A'T!v%4XO3SO!#3s':Q<]!tP+!vw5!vi6V!}V+Nq!sL'1!t=3!#4a'!&4z+d!vfA7Q!uq%8!}s,!}9+!u}A1K!#8U0!#E;4!#F$=!s%G1!s%B!:bl,!s$jSO9!s1&!~k%O:!y|-!~R+@!#3{%!yP&;!xn-q!wN-!x$+`O3SO<!xXC!sb0!s/%!|>'!$RB+!1xw-|!xB<=!#3B$SO>!xC&!s/+!#7J'!s/+!sJ5!xy+!{u,!#3}&!u5+!&;h+!/S8,<g!tV-SO?!t94?!s/3!sv6!$T;6?!t#$SO!/T@,OA!ts4!#5i9Br!#N%1Nh!#5R-N~!x,-!#D:-z!ww2!#Hd3!#HK'!xX,!#@9+!sq,!}Q4O<!x&=O2SOB!}H&C!wh=!vg+!sJ>C!v?3!zd5!$Y;'!3r~/!tj+SOD!#<z2!#3x=!#8+-!#3x-SOE!#3U+!|_;!#<3,SOF!w^$z!|;@!#LG&!#AP1NoO2!wJ,!#<s,!u+2!8Z}+xQ:{O3SOG!wX:SOH!#<x,OI!vk,!#@84;1!#H-$!#@O2!#Pr&NbQ;=!t&%!uW2!ysF!uW&nO2SOJ!uZG!#<T+9Q!uU5O!#CL4SOK!yS4!s/'!~a+!ux+!yn+!zCH!zgO!t1+!tC,!tU+s!sA3!sJ,!se+8!t:<!#5UX!#4x+{!sn<!#;}L5W!#4'%!#9//!x5';=Q;7!y9'!sB&!#?;,O6O!#4DS!#CR%|O2SO!#Od+!#@94!~$+!#4~+}!#J2+9!#8,'!yZ8SOM!#9k&!21H&!s/,!w`5!sJ4!w`6!sn5!w`5!sn=!vA,IQO@!#3b'O!t+=!{65!sJ5C!sJO4!sna!t^P?!t^a!#=B4!t^>!x4~!x4,!$^5~!$^5~!$^5q!&F#O@O2fD!$\v,!s22!sV4D!sV27!$]>%!%^Q7!sY%BO2f:!t1:!$^x29QKO!$^x1!s};A!u0>!&FP28Q!&Eh$!$_j1!su/CO2!8Xq/6!v#7!su&DQKS!$`''OP!%`N~!%`NA!0|H$!%`K0OQ!$:kY!t_L!&H5<NH!t_$!&H&/SOR!$_'Y!&CiH!'wM,SOS!ur[!&G_U<;Q!&G_1OT!$>MQ4NO!&DW3<;QLaO3!&DT$OU!$bhb!tW@!&DT$KX!t3&!xfBX!&Gx1!$Ak~2SQ!$gU$!$ev%^QKX!8`&~!8`&'KY!v''KZ!uY~!uY%H6!uY-aQKY!uYeKc!$kYA[!x4R!$ga,!ud;!&H2D!w>B5T!&A],!srfg!srnl!srJL!%lDC!&I;D!&G_D!&FDD!&DeD!&CJD!&B/aK!8W]0!sra]!srnm!srP!&D6E!%bOV~Q!&F=-!sSA@b!u$0!uvF!$xXOFO6!sXRG!&]rB;qQ;XQK!%ew+!u&-!&DZ2!s$CSO!,J#'!%XA~!%XA8i3l5__x1!t'$3li3m!s5$7!s5$mi3n!s5$!->@$ni3o!s5$9!s5$oi3p5__x20!s5$ppB!%Y4`!s%2!%t]'!%>v'tfDO2SOW!8R^-SOX!sP,<Q1QQOW!$uh/OYQH_QHN!&Eb+OZ!$BP-f=f7O2SO!'qE$!$B>'fE!&D@%O\!$uq-<SQ2>fD!$GU&!$wG-1Qf?Q=[!$rJ-!u/'\f8O2fF!$Bz,28QL?Q2>fE!$<~&O]!$vo+F!s_,9O2fG!s_-!sM/C!sM,:!sM2!sn'2:!:+o&fEO2SO^Q!s%%!sF%IQ!&F[0HQL:O2f!1j$%1QfI!&FX$HO!$x$/H!&F5$J!sM+J!sM8I!sM52Cf!6Ui$!t4%!$wo1IfHO2SO_fHO2fL!s]+L!&Ff$O_!sW4JfIO2SO`fI!sW22CfG!$wq&O`!s^4KfJO2SOafJ!t738O2QO!?:]-NQ2CfI!sr'3!8UB+P!8UT3O!se%3!8UQ+NO!$y6&!2xZ$PfO!t%&f!8Uy$!sF$f^Q28f_!wZ&OfN!#[w$!tO,!$z;%O!$z;0OO!$z;,M!$z-$Ob!sY%!s3%c!sk'QOc!zS1!sN$Q1lfOfM!$z;v!s+wSOd!sG>!%d\}3l!s+$m!s+$n!s+$o!s+$ppB!${a/!~i%2Up+06!A649T!sB+!<R{+f9f@fGfMfTfFf[f?f8!$|GE!sm'!$|Q1GO1fNfUf\f>fEf5fLf4fSf3fZf2fafhfifkflfmp+03Hp!=<g&Jp+03Kp+03Lp!=5:%40p+041p!/RT&!/y@'5op+068p+069OcSO!3mP/!$`+,!$b`9!-=h%!->4~!->4~!->4b!$c8Ce!$c88OfeQ!s&'!$\P+YQJh!$c88HD!$c8~!$c8`!45sB!+?H$!$c8+Og!$c8fr!#5`%Aq!$c8~!+1H$!x%1heQ!s&'!$c3/g!$c33f!$c33e!$c33d!$c33c!$c33b!$c33a!$c33`!s\1ZQJ_!$c39l!$]v$!$c3r!-`P/!$c36!-T$'OiQ!$c3-Oi!#B\&74!s3,!$^4-!s;&!$c3<!t%,!'I3%Ok!#=J$O!/iW$!$]|-O!'Hg5!$c3/!ss,!vH%SO!#>Q%Om!$]l3!sI&!$c39!sp,!%cK%!$]\0!s<'!$c32!-e]$SO!%$,%Oo!$]D-!s<'!sU%!-e6'!$c3R!-_6$!$c3/N7!'jq$OpQ!$bs-Op!$a_%!we$!s3'!we0!s;%!$bs5N9!sy&!,:R$SOr!w]&!-,4&!w]-!sI%!$b[5N!-jF%Os!sk&!-sh%Ot!wU5!sI%!$bC2N!-Z_$SO!-UG%!wM2u!s[2!tE&!-bY%O!-V7$QOv!wM0!s<&!sU,C!sU&w!s?+!$aV~!$aV7QNDQ!$a=rQNFQNMQ!$]VD!$:w=!$:24!sP+2!sb~!sb5!;u8'!s$~!s$4!$dD4!$=U4!vR~!vRW!<rh%!s$~!s$4!$]L:!$Hr4!<$Q%!sW&^Q!$Wa0!$JP+tQ2SQO5!$RP5rQNTO3SOx!s=4WO3!se4aO!$R{'r!$DQ1!$/-G:vQ1g!$Jd4O!$=W&!$E|4:sQ;>!t2+!$M|768O2SOy!$QX4!$Yn5!s%~!s%o6!$X^E!s$z2!$U+-!$WH'!$[I3OyQ:|!yc5!$33-SQOx!y814O2!$NB1Nm!s>'!$;v$3O3SOz!#6m&!$QyE!$TC-:vQNL!yt+O2!$AJ%!scDw!sV%!$LD&|!sV&!$LDP_O1SO}!$7M+!$Gw+~!$-h&!s/+z!s/4!sJ5!tT'O!$:S4?!se4!$GK3!$Fi+!ut>!}O1Ni!vY,!$D}%P0!tn=!t8'!sJ>!sA,!tS';6Q!$DN-!$Cl-!tk3Q!v}0O9!tk,FQ!$B=/P1!t4'K!tF3!s/+!vZ+!sS,{!u6N!uZP!t1+N!t15!{@=!se+!xg,!yNj!$?p4!sn5!{Q3w!{$$!$=4&P!5~D&!s/+!t|5!sJ6!t44!sJ6!t|4!sn?O!sJ=!w14!sJ5!x<5!sJ>!t^>!snG!t^P!|Y,!t^X!~m5!t^>!wv~!wv-!$<v~!$<v~!$<vz!$8pD!$7YD!$6BD!$5Q[!$4cSA{!$4c$!$4J6!#x?~!#x?B!s+$l!s+$!-ff$!-fa$op!#wjvOXQ!#v~$!#vr-O!/$E$Q!#vX,!#lI~!#lIdQ!#i\~!#i\~!#i\~!#i\^p!#i\8P3eQ!s&'!#by+[QJ^!#i\9k!#i\~!#i\a!4NxA!+W0$!#i\+P4!#i\eB!7`N%QB<!#i\~!+IC$!x%15eQ!s&'!x%,\QJ]!&pS4_!&TG&l!&Pa-!&p4^!&oCa!&o5$!&nf%!75J'^O2O3SP6!$40G!sc%P6!&oK'!&o=c!&o+5^O2SP!5>D'QP!:L%$Q!&nz@Q!&n]KLv!4I=-O2SP8eQ!s&'BF!xC%!4Hhvg03iTSP9!te&L@Q!+@4'K6O3SP:O3SP;eQP;Q4RQ44!+>7$P<QP:O2Q1HQP<g03j`SP=Q2Gg03kmQClQ42!+L=%Bj!uM$7=QBj!;&E%!zx$1Q42QB!AVX$!'BI%!#XW1!#^83!BAS$SP>!#Um4!si&2`!sr71Q!#Wn:11!=Nt$!s$<!'CI0Q42g03m6O1O5SP?!%-m+!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%KNp!|S?!s$~!s$~!s$~!s$~!s$~!s$FSP@Q4!3wg$S!s/?80!s/E!se~!se~Q42Q4S!#VZ\SPAQ7=Q1?QBjO1Q9wQBj!:tQ,PB!sD/!s41!sR&sO2!sJDw!sJ1!s<&z!s<8}!sv?!s4M!st&bO2Q42!s<'!vF=SPCg03nASPDQ2ZQBlQCm!/9@%!'ZX^V!'ZXCVO!'ZX;O2QJGO5O7Q!#AL$EdQPEg03oSp,2fxQ2GQP?QP@QPAQPC!u&&JGp+05[!u+`W!u+DW!u+=SPFQ7?!'\_$Q2!<{w%5XQ2\g040d!ys$`O1SPGQ!#C'+v!#C9+c!#B',1!#B401Q!#Bj6SPH!sd,o!s{,5B!#D6-5C!s4+8b!s=-E!sK0F!s4,p!s=-V!s=,!sb+EQ7}!6N:$PI!u2,!;D~$!t5%n!s/'m!sZ01RO2SPJ!sZ9c!s/&Bg!tM,7Q!tr/7R!s4,r!s=-T!s=+Bh!s=-V!sb0W!s40X!s40Y!s40Z!s40[!s40\!s40]!#H&-!s$aSPKQ7=g0423SPLg043?SPM!3Y%&!#UV%PI!${<$PLQPM!;M},FQ7w!vm$!>fG$!sJ-!3ZI$!sf+J!sf>8j!sa5!#Sd$!sf+!x4&t!sO1!sn3_!sn42:!si,}!sa?7!sa$42QPL!vq5SPNQN!yp$CdQ!3jG'!3j6'!3i}'!3il'!3i['!3iJ'CkQ!3iS12vQC3!ta%!s=0!t}&!sB8z!s=85B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9V!s=87H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9!vw:W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!3qV2!s$c!t6$rQ8D!s/'H!s/'K!s/'N!s/'@!s/'R!s/'?!s/'E!s/'Z!s/'f!s/'q!s/&D:!s/'=!s/'!sw'DC!s/'FQ42QCr!#3%-SPO!u1=!,$v$CrO2SPPQ!3ha$!tC%8E!vc%!s=3@!s=6f!sT9f!sT9Z!sT9Z!sT9R!s=<!sk7@!s=9N!sk9N!sT9K!sT9K!sT9H!sT9H!sT9D!sT9D!sT9?!sT%42QPP!#<8HQPOQ!xF%JJQBjO2SPQQ5`!s4%QJ\Q7b!t6&!s=/Z!;R@+!sB4X!sB>V!sB>T!sB>S!#;4+!s=/RQ7z!s=6QQ7w!s=6P!t/>OQ7s!s=6N!sY>M!sB-42QPQ!w7>9SPRQBI!#c7%4RQ5]g044KSPSQ44!4~7$2SPTQ5`Q!s9,Q!s[$O4SPU!#c=%Tg045Z!#I'+4T!#I-%!#K84PF!#Iq%SPVQ!5#C&8QPUO3dQ4Ug046aSPWQ16f0O1Q16!BJD$!4t/$6f2O1f1!;s[+Q6bf3f2O2!s/%1!#ib$X!$K7&!sI'2f1!sI%!,/x$3!ss&3O1!sA$!$p2&PYQPX!sB&4O1!t$$!sB&g047?!C=8%3f0n20!,6b&12!s-%0i3q2b!+9R$qi3r2b1!s2$r!s+$bSPZQ!uM4PYpB113q!s+$r!s+$bSP[f0Q1<Q2[Q1PQ2ZO1SP\!'_I%2Z!w8%!uM$!sK%!uO$Q1<QP\O2O3d!/;`%^f6f5f4f3f2Q:4QP<QP:!s+$!#hm&!+'I$\!+'IeX!s6,!#Mi9XO!+'IIP!;@?$3s1!#}q$sf1QP=!yo7VO7f0O6ON!;~#,8g047cSP^QP]g048nQPRO1SP_!yG$28Q16Q15O1SP`Q!/w_%4:8SPaf0g04;Eg04<SQBlg04=aO2QP!$py$80O3SPbQ!5&$&!@x'%Pc!5&4%^!z6%!#nx,Y!tZ%>jSPd!,<@%YQP]QPRO4!<#j:!>d%%5!>d%&!s@%f0Q!4|_$!uH$@4!uH&eO2O1g04A<SPfQP]!s_$g04BI!sG&gO!>0l$O!%MV%pB!<##$!vL/QP^!xt&]!xtfY!xtDY!xtLhQ!wz,P`Q!wB+!w9+_!w98Q!w4+ZQPh!w4@]!w4&Z!w4:hQ!w&%QPfQPh!sy&!vs9Q!<,@N!=BV%5!=BV$SPi!<,C[!=BY'5!=BY=5!=BY@5!=BYB!y>2_!y>f[!y>D[!y>Lj!y>Ca!y>B\QPj!y>5Pi!y#5j!y#/j!sb&!y#3!vK0`!vKf\!vKD\!vKLkQP_!<0,$!vK11I!#<$$!vQ&b!vQB]QPk!|i@!>i?%5]!|i11!vh'k!vh/k!sy&!vh1!|aP!==5%5!==5$SPl!|a\!==8'5!==8=5!==8@5!==8B!y6+b!y6f^!y6D^!y6JQP_f3!y386!y3-e!y3B`!uR&c!uRf_!uRD_!{bLm!~C6l!zY+4!zY'm!zY/m!uG%!zY4!v?47!v?-f!v?Ba!v?&d!v?f`!v?D`!v?Ln!~1@!>lZ%5a!~115!vV'n!vV/n!sP%!vV0!~/P!=:<%5!=:<$SPo!~/\!=:?'5!=:?=5!=:?@5!=:?B!x|29!x|-h!x|Bd!x|&g!x|fc!x|Dc!x|Lp!|=6o!xe+8!xe'p!xe/p!uG%!xe2!uc-e!uc&h!ucfd!ucDd!ucLq!{a@!>nG%5e!{a19!uz'q!uz/q!sP%!uz-!{_P!=5u%5!=5u$SPr!{_\!=5x'5!=5x=5!=5x@5!=5xB!xH+g!xH&j!xHff!xHDf!#:pK!{&4r!x-+<Q!5Ow-k!u/fg!u/Dg!zQLs!yk/s!y%%!yk0!yV9!>p,%5!>p,$SPt!ue+=Q1P!#z9%ug04CRSPvQ!s%7!se%1yg04DZSPwQ5GQ1Q!uY&hO1!%@r/3!$Ah%!&a74h!#\#$!0Tf%1QPw!#q#'!v,+h!#{#$y!so%yQ!t;7Z!t60Px!tM-!s{01XQPy!<%E&tO2SPz!s`'!t#9[!t#4Z!sz@RO2SP{!sz@!%E+$!sz0[!sz?!#|N$|!s[&!xH%SP}!,vs+!zx/!x92!zx+l!zxfh!zx;Py!zlH~QPG!zl+~!yX%PN!zlDm!zl&!B}<$SQ0!uY+>QPuQ!z_>j!wH6i!zZ3SQ1!wP&G!8z'%Q!zH;i!zH$Q3O2SQ4!xN8i!zK+SQ5!xQ%GqO1SQ6!xL2Q3Q!z9%SQ7!sp=!z<$SQ8!yC+GJ!z?&SQ9!sx6!8Z0$Q:!sx<!z:%SQ;!sx0!z=$SQ<!sx6!:'I$Q=!wl+!#@2$ef0O1QP}g04!0c~$Q2!y-$!x09n!x0&k!#;b0?!x,Bk!u;6j!#3a5!tZ%!wv6j!wv%>!}C:j!#3@4HA!#3@=Q>Q!#35=j!#351HB!sg8{!sg@!~z/Hi!sg8!~g1!~b$@f0QGJQ?TQGJ!?b+$!wN-!|>H!{j%GJO1Q!{@'!z~$Q6Q!z^'!zD$Q9Q!yt'!yZ$Q<Q!y2-QPZQ!#hd'aQPu!#h\&`!#h\2a!#h\+uO!#h\-!#GF&J!sM$`Q!Ctf%<!sj$dO3QPuO3Q:4Q1=QPuQ1=!z2:6!>~L%5m!z21Af0!z1?m!w^6l!z1/SQ?!wf'N9!z5:l!z5%@!#3d$A!sy;!z81N9!z8?@!z8?l!z82N:!sg8{!sg@!z8/Oq!sg8!z86_f1Q2af0!z22!~Z-!=H{%5l!wN1@!y7$!wO=l!tu6k!~Z6QN7!wL:k!wL%B!uj:k!wI67!wI?B!wI?k!wI38!sg8{!sg@!wI0p!sg8!wI1g04F3SQ!#IjC!#=q$!<ju0p,2H!tH$n!{^$!w:%N9QQ@QQ?!t`$!+4%H!$`tD4E!'e?$QDQ;XQQD!$aW'!+3sB!$oh&!6pi-SQEQQ!+lU$!9jU%!u;%O!:M]2!$iL-!$dP>!u6?>BQ;X!2G:+!$buF!t@&!u1,f!u'$FQQF!u''!$bL$!u1/!#B-'O2!u:X!%tcU!:_\$4!/gC'QG!$l2B!:_\j!tB+!$l/L!uy&!%eQ$!9N5$SQHQ4nO2SQIQ9fQ28Q>xQ2>f2Q?PO!$l,=!'T\5n!'TS$_p+05`!9@50OE!#SXSnQQAg04GQSQJ!|c%Q@O2O<Q!}]bo!#5r+n!#3F5m!#:C0K!#47'<!#5u9m!#5u$L!#:C$MQ!t|%mQQLO2SQNQ!%O@%!sy,OQ1XQQLQPzO2SQP!tI2ZO2SQQf0!']4%QK!{l/!{P-!sO%R!}z&0!;1uh!#3m&!&4g0QD!#3~%S!#3xW!%tL%Q!7no-QT!#4$3o!#4$32AQQNO1SQUg04I0SQV!vx/WO6!vB9N!2B<-Q!+8V/f0O2SQY!vP5!#52]@n!&81,E!s/'!/~o%QZ!5kd,!#5KSQQ!-us,!vl&Qf!z^0[O2!#5e9o!#5e<QUQ!v]4!:G$-EO!#\n&@SQ\!#6<a!#5gf!wG@!&8#$!#;U,!sS?QD!#69`!#5|'!+e-%Qf!+Fn-Q!5;T%Q]!#6<To!#6<$`p+05a!#6<0!ww'!#6DU!#5D%QQM!#5B+QQ!#5'&QO!#5'0QP!s@$QJQQN!s3%!#6mb60!#Eg2o!#6s5n!#6s0^!#6s'?!#6s9n!#6s$_!#D30QR!uO+X!#C|4_!#6p%`!#7P$a!u]$J!#8V$Q_O2SQbQQ`O2SQcQN@!sY'{O2SQd!ty2[O2SQe!#7K'!sC$QQbO1SQ!/tq-QgQ!#7c4o!sg+h!#7c-!}B&^!sX,QhQ!#5}$!#8'q!%8/&!#8'%S!#4X%i!#8'W[!#8'%T!um/j!#8'260!#8'3QfQ!#7v$!wC'kO6!vd$cO1SQlQQVQ!wV+m!#4Z+!vp-NBQ!#7q,!v^5NB!#8I-QQEO2SQn!#8JoA?!#8J5QZ!vp&o!#8JcZ!#8E+QQ[!w%/p!#8F:60!#8F=fQ!w,$QlQ!vr1Q\!v^0!#55'Q!@vq%QE!#8c1q!#8c~!#8cmS!#8cHS!#8cqQQ]!ws/!%l|%Qr!#8dS60!#8d$ap+05b!#8d2!x=1!#8lT!#7C'Qa!#6C,e!#6|'@!#8l1d!#8l'c!s3%!#8lc1!#W[760!#8r5o!#8r0s!tt+A!#8r9o!#8r$t!#V#9o!#W^5!#c;?t!#96%u!#9k1h!tX+B!s[8{O2SQv!#9k$w!#9k$!#9n%oQQtO2SQxQQuO2SQyQQvO2SQzQOv!sd'|O2SQ{!u,1!#Nv$|!#9v2yO1SQ}!vC/~Q!#9v3!~~%BO2SR0!#9v4!sp&xO1SR!w5/R2!sp,R0!#:6-!#3>%s!sF1j!#:Vl=!#6b,Q!/cM/!#:HJQH!}I$j!xK-!#:>21!#:>3R1!#:>%!wk&R3O6QQ}QQVQ!wv'R4!#:Q%zO1SR5!sA$!x1&R6!#6]+!wK-Ow!#:Q4!vy/OwQ!#:@,!vy5Ow!#:q0!,M#%!#:nl|!#:n6o!,g@0!#:kZ[!#:k-p!wS-!#:h:1!#:h<R1Q!wW'!wL$R5Q!w91!#:p'R2QQq!vi0!#:|+!,P:%QT!#:|/!#:y~!#:ym!0JxHQi!#:ysr!~v/7!va%R7!#:yT1!#:y$bp+05c!#:y1!xN:!#;%U!#9X&Qw!#7Y,|!#7Y&Ov!#;%1{!#;%'z!s3%<g04JQSR8!#;-a2<!#6{&NC!#730!vl-9!#:\'!#GX$SR:!#GI$!zQ%>DQ!:n{+62O!+530dO3!vb0!%P]nMq!%OHNSR!#bH'!9{[&@qQ!9{?>SR<!y86!uX3!y<3!uX2!s%;7=Q!3JO7<^!9RS/R=!sP&!s/~!s/~!s/~!s/~!s/~!s/~!s/24!%j1~!%j1L!#:C+!&{L3;Sf;!+]A9!&{]-5!2YE%!+]/?!<V59O!-CSF!#:vD!-5x%}O2SR>!#;%&!%iqB!#XFGR>!#XF$!8ft+!s}B!&l?~!&l?~!&l?6!&icD!--FP!#tMA!8j{-O!&f{7!%mW|SR?Q!#8bC<!+Eb+f1f;O2Q>y!&aH'=N!2VN,:O!&_++>5!;SU+!s?0<C!s?'=V!<83/=Yf!'~&%!+Zx$K!7uU'!s`'H!sG'=\!<7[0<K!s@'Mh!<77&!&_E$!7v'+!3I2%<OO2QH?!;<3$1Q!0]d$O!&]fh!#=@1!s+$!%o+MSR@f!@AT+62O1O1!+XNR2O1Q3V!@0Z7!sw%O2!39}$8p+0!s=$!AQ7$4p+035p!AL3&7p+038p!3-E%5c!#Ak$!;R[0D!Bo4C!#WL+1!#E$+R9!#U['C!#E$0R:O2O3O8Q!#Dp]!tA,2!#Wo461O!$I[8!$IX06!vE$SR!#X|9!#R`$SRBO2O3SRC!s<,Q1QQR!#Xg,SRD!tJ2ZO2SREQ1XQR!$1R$SRFf!/}O&@pQ@r!#F2'3!#CX1e!#F2~}!#F2PG!tF,!:Bg'@!&Y+-!#F?@H!#F?5!ue3d!#F?7R?Q!|313!|3W3!|3>3!|3/9p+02=!|-?39p!21]%5d!wl%!|3YQRC!|1-E!zZ'RD!|12F!|1k!|7,!#a$562!|7I2!{L%I!|7:2!|7%JO!#b57!t3%!#b50RI!#b5=RJ!$:m'SRK!t2,!s_'!|k$L!t-2[O2SRM!se'{O2SRN!}$+AAQAC!}$+4!zA2f!}$~Og!}$QO!}$6AB!}$LP!}$6!ue3e!}$I4!}$W4!}$>4!}$/:p+02>!|{?3:!0q5&5e!wl%!}$[K!}$-M!}$+L!}$2N!}$q!}-,4!{y63!}-I!#9T%Q!}-:3!}-%R!}-:3!}-6Q!}-?R!$Du=!st%[!st4Z!so:!$D}%SRS!t{,!sZ'!}b$T!t%1!#kF$U!se'|O2SRV!}w,~QB1!}w+5!{82g!}w~P4!}wQW!}w6B0!}wLX!}w6!ue3f!}wI5!}wW5!}w>5!}w/;p+02?!}r?3;p+04>!u$$!wl%!}w[S!}w-U!}w+T!}w2V!}w%g04KoSRY!#b{_5!}C64!}C%Z!zv,4!}|/SR[!}P,4!}P%\p+067!#c176!xC2!4N|7QR;Q!#a=7!sd3g!y%1p+06!wl$7OD!$p@,!#4B+5!vp-[!vp+Z!vp2\!}x%]!u<$O3!@S<:QR]!>?g&!t746!#3P55!#5SH5!#4S4!v~+!zI'3SR^p+068!tl?^!>@XP6!Amv%6!Amv`6!Amv'6!Amv=6!Amv@6!AmvB!w748!w767!w7I7!w7>7!w7'!uP$!w4>!tW+9!tW68!tWI8!tW>8!tW'O5Q!~C^!tv,:!tv69!tvI!%P%$R_!ty:9!~c%!$;c$RaQ1QQR_!#37-b!t@2ZO2SRcQ1XQR`!#PD%d!xs$!#PG7;!~b2m!#3H8GQ!#NF7!sd3l!#3H0f1f0!#3B5QR!$/=,Rc!#3@'b!#3@1d!uj%e!u4$!}R?e!#3@7!wd,;!wd6:!wdI!%{$$Rf!wd::!wd%gO!#@}8:!#As5f!#As>g!#K{,hp+06=!un?h!#4BQA!#4B%>!#4B`?!#4B'=!#4B=@!#4B@A!#4BN!x9,=!w+6<!x9I<!x9%i!x9:!E`G$Rj!x9:<!x96i!x9?j!x9+!vR$!#5DB!uY,>!tL6=!uYI=!uY%k!uY:=!uY%l!uY:=!uY6k!uY?l!uY+!#6Ff!ux,?!tk6>!uxI>!ux%m!ux:>!ux%n!ux:>!ux6m!ux?n!}f-o!sU'ZO2SRp!s|2[O2SRq!s['{O2SRrp!}J$!#V\6@!#6W062!#7=8OQ!#T[7!sd31!#7=I!$Oi,Rq!uz'Rp!#7=1r!ue%s!u4$!#4M>s!#7==!x[,@!wN6?!x[I!@nw$Rt!x[:!@hv$Ru!x[:?!x[6t!x[?u!#R8>?O!#R84t!#R89u!#R8,!uz$B!ve?v!#84Q!@G0%6!@G0`6!@G0'6!@G0=6!@G0@6F!#84T!y0,B!w,6A!y0IA!y0%w!y0:A!y0%x!x::A!y06w!y0?x!y0?A!y06w!y0:x!y0+!wI$O!#9'G!vP,C!tM6B!vPIB!vP%y!vP:B!vP%z!uZ:B!vP6y!vP?z!vP?B!vP6y!vP:z!vP+!#9zl!vo,D!tl6C!voIC!vo%{!vo:C!vo%|!uy:C!vo6{!vo?|!vo?C!vo6{!vo:|!#4K,}!sP'[O2SR~!sw12BO2SS0!s['|O2SS!~S%!#_V7E!#:317!#:q8WQ!#]U7!sd36!#:qI}!v+,S!%t`%PQR~!um1S1!ue$S2!u4$!}'>S2!#:qC!yR,E!wO6D!yRI!A%p$S3!yR:D!yR$S4!x\:D!yR5S3!yR>S4!yR?D!yR5S3!yR9S4!%+0=!so$!%Ca1S3!t%%!so7!%+8%SS5p+06G!w\?5!#;hQ!>sl%6!>sl`6!>sl'6!>sl=6!>sl@6K!#;hZ!z#,G!w36F!z#IF!z#%6!z#:!A0Y$S7!x@:F!z#66!z#?7!z#?F!z#66!z#:7!z#?F!z#66!z#:7!z#+!x@$O!#<_M!wG,H!tS6G!wGI!A4T$S8!wG:G!wG%9!u`:G!wG68!wG?9!wG?G!wG68!wG:9!wG?G!wG68!wG:9!wG+O5g04MPSS:!~$M!@ZR%6!@ZR`6!@ZR'6!@ZR=6!@ZR@6!@ZR=f]QS:!uCDM!uC&J!%>H0^Q!F,n'!uTYK!uT+I!uT>L!uT<^!us%!uT4!{y?I!y,6H!{yIH!{y%;!{y:H!{y%<!z::H!{y6;!{y?<!#dS$S=!sw?[!sw4Z!sr:{O2SS>!sr>!|#3;!|#:<!#B1%?O2O3SS!2ah$!yO9!B1m%6I!yO1]Q2aQS@!yP^J!se$c!w='<SSA!sm$!#vqBS@O8SSB!yz-QS@!zI$O3SSC!s>$!#=c:@O5SSD!zC4]!zb%5SSEO2SSFO2SSGO2SSHO2fLQBKQSAQSHfH!u[Y!$lm&!$lp$6HQS<O2QS=O2QS>O2Q!wM$<eQSAe!t:$BQSGfD!s1$CQSFf1!s1$DQSEf0Q!8:g,f]QBLO2SSI!x^$!#|6%O1SSJO3SSK!v%$!sR,6cO2SSL!%OE%PH!89f$SMO3SSN!sR2BTO2SSO!89|$SP!sp3wO2SSQ!897$SR!sD3kO2SSS!894$STQ!&7-&QPaf0Q7=QP`Q6c!s/&!8;C$3!8;r%SU!s=05j!s=$!s:&BL!s/'Q!sL01KQ1|O!@MT%SV!sK'N!sK33G!sK+W!sB0O}!s=&X!sY1R!s=&Y!sp36X!sp+Z!uG'k!s/'p!s/'u!s/'wQ42QP`O1SS[!$T|@SS\!&:%&S]!vr,_!%t\+6N!%t\4SS^O2SS_O2SS`O2SSaO2g04MjSSbQ1=Q!y6%!%bl&6L!%bld6H!%bl:S!8;_GScg04NHSSdQPK!{'$O2O1QSJfYQBLO1Q4R!u/$JO2SSeO6QSKQ!%Vu$SJ!v2$HQ1=f0QSJ!$oq%_QSeQ1If^!ss$f0O6i3t1!3<<$t!|M$NQSaQ!v-&L!v-&ScQ!tP%!@Pl%1Q1PQPHO1SSffYQ6c!tX,fO2O6!wX&SLQSf!%XW'Sf!t`0M!t`+!%Z-,SfQSM!%Z-%PH!%Z-1Sf!%Z-'SMO!%Z-0If^!tk$f0O6!uC-PQS`!tM&!y+%L!}h$!tW/1p!tW'p+06@QSOfUQBTQ4R!}A%QBTQ!}B2!}4+!|x5!|e5!|R+!|D+!|6+SZQ!{O9SSg!#=|%6!u=$RQS_!u=26w!u=123!u=/=QSQfU!|`$!u='6wQ!s|2TQS^!s|3k!s|27!s|/<QSSfUQ6k!s|-k!s|/P`QS]fWf1g04ORf1QSgQS\Q4Uf0O5O2i3u2H!&Ix$u!s|$Y!+[Q&O4QSEeO!0Yx/i3v3Sp!/\o$vi3w3Fr!s3%w!3,o$n211100001012!s/$0!2|&$gi3x3S!5ES%xi3y3Fr!s3%y!s`Ez3S!DSj$3zi3{3Fr!s3%{!s`E|3S!DTZ$3|i3}3Fr!s3%}!s`E~2G!{/$3~i402!3:D$40i412G2!s2$1i422G1!s2$2i432D!sV$43i442D!sV%4i452D!sV%5i462D!sV%6i473Hms!s3$!3HM$^!s2%i484__rc!s4$8pB0!s:$94Hinv!s4$9!u1?012^i4:3Hf!x@$4:!sSE;2HR!sR$;!sRC!s+$1!sL'0!sL-122000i4<1e!u-$<i4=5Hacc!uW%=i4>4Hac!uK%>i4?4Hsok!s4$?i4@3Hfb!s3$@i4A3Hv!s3%Ai4B5Hpin!sk%Bi4C4Hsc!v_%Ci4D4Hsc!wu$4Di4E6USTRM8!s6$Ei4F!s6%!sT%Fi4G5UWIN!s5%Gi4H4UPB!s4%Hi4I3US!s3%Ii4J3US!sm%Ji4K3HUB!s3$Ki4L3F!'N0$4Li4M3F!$?C$4M!w'EN3F!$?v$4N!sSEO3F2!|c$4O!sSEP3F2!|V$4P!sSEQ3F2!|I$4Q!sSER3F2!|<$4R!sSES3F!+J;$4S!sSET3F!+Jw$4T!sSEU3F!+K[$4U!sSEV2F!t#%V!sREW2F!s~%W!sREX2F!v%%X!#3?@2^i4Y4L14!x-%Yi4Z4L13!y>%Z!t6E[4L1!vf&[!|w7!sT1\4L1!/mA$4\!t&E]4L10!tf%]!sTE^3L9!u,%^!sSE_3L8!vj%_!sSE`3L8!uY%`!sSEa3L7!uX%a!sSEb3L6!uW%b!sSEc3L5!uW%c!xBEd5HSPL!#3s$di4e4_H!w?&ei4f4_H!>#>$4fi4g2Ho!s2$g!x/+0!tR;h2E!sR%h!sREi4_H!>$[$4i!y1Ej3_H!{p%j!sSEk3_H!x,%k!sSEl3_H!#5[$l!sSEm3_H!w'%m!uXEn3_H!#5{$n!sSEo3_H!xZ%o!sSEp3_H!#5{$p!sSEq3_H!xJ%q!uWEr3_H!xi%r!sSEs3_H!x0%s!sSC!tuEt2_H!sr$t!z}+!sR6!z}%u3A!7C[$4ui4v3A!6dj$4vi4w3A!6l0$4wi4x3A0!s@%xi4y3A0!s@%yi4z3A0!#;g$zi4{3Z!sg&{i4|3Z9!s3%|i4}3C!6kc$4}i4~3C!6lJ$4~i503C!sZ%5!uw%qi513SSTpB0151!vYD523SPB!sS$2!sSC!wTI!wMI!w#1!tm=33SSS!tm$3!sSE43RTC!sS$4!sS?!x%$554B47p!vX$5i564B47z!s4$6i574B47S!s4$!}H%pi583AS!}$$58!yZD593AS!}$$59!sSCp!{w10!wB~!wB&i5:3AS!|k$5:!woe!vm%;3HFK!vP$;i5<3HHI!s3$<i5=3Hfl!s3$=i5>3HKF!s3$>i5?3HIN!tU$?i5@4HOU!zu%@!w#EA5Hstrm!sU$A!ugEB3H!{L&B!sSEC3HHD!sS$C!sSED3HPV!sS$D!sSEE2HW!sR$E!sREF2H!{_%F!sREG3Hsp!sS$G!wpCpB014np!#8-Gp!#8#Gp!{#Hi5H2Zs!tr$H!{S~!{S4p!z~H!u`%i5I2MP!tr$I!w;EJ2M!wg%J!tRHq!sLH!#6]~!#6]5K3Hsc!u;$K!sS'!#C2;5L3HS3!sS$Li5M3HRZ!s3$M!xiEN2H!}4%!#Nc+!#<A:5O3H!#XU$5Oi5P3Hp!sl$5Pi5Q3Hti!s3$Qi5R3P!#L+$5Ri5S3P!#Nj$5Si5T2P!s?%Ti5U3P!#N%$5Ui5V2P2!s2$Vi5W3P!#E0$5Wi5X3P!07p$5Xi5Y3P!#D<$5Yi5Z4HSPL!s4$Zi5[3HFR!s3$[i5\3HAF!s3$\i5]3HDI!s3$]i5^1Y!s1$!wL$3ai5_2m!t:%_i5`5regs!t/%`i5a4reg!{}%ao").
Qed.

Lemma strm_putT : forall Y c, ds_strm (put_byte Y c) = ds_strm Y.
Proof using . intros [] c. reflexivity. Qed.

(** * FINISH, wrap 2: the whole gzip trailer, to the flush_pending call, the state tb_post X *)
Lemma tr_gzA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> TREG regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  flush = 4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 2 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X + 8 <= PBL ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_TRL) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflateTrl1.tb_post X) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ TCALL R regs.
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses *)
  intros regs regs0 m1 m X HDI HAF HFR HSPL HTR P8 F4 W2 Had Hti Hp0 Hp8.
  destruct (DflA6a_I.tr_gz1A ROM mem S p zp ds flush ra sp RNG K HA HF regs regs0 m1 m X HDI HAF HFR HSPL HTR P8 F4 W2
              Had Hp0 Hp8)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & (A10 & A13 & A11 & A2 & A21 & A8 & A23 & A18 & Hfr1)).
  assert (E1 : ds_strm (DflA6a_I.gz1_post X) = ds_strm X) by (unfold DflA6a_I.gz1_post; cbv zeta; rewrite !strm_putT; reflexivity).
  assert (P1 : ds_pending (DflA6a_I.gz1_post X) = ds_pending X + 4)
    by (unfold DflA6a_I.gz1_post; cbv zeta; rewrite !DflA6a_H.pending_putT; lia).
  destruct (tr_gz2A R1 regs0 m1 M1 (DflA6a_I.gz1_post X) HDI1 HAF1 HFR1 HSPL1 A10 A13 A11 A2 A21 A8 A23 A18
              ltac:(rewrite E1; exact Hti) ltac:(rewrite P1; lia) ltac:(rewrite P1; lia))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & (B10 & B1 & B2 & B23 & B18 & Hfr2)).
  exists R2, M2.
  split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split.
  { replace (tb_post X) with (gz2_post (DflA6a_I.gz1_post X)); [exact HDI2|].
    unfold gz2_post. rewrite E1. unfold tb_post, DflA6a_I.gz1_post. cbv zeta. reflexivity. }
  split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|].
  unfold DflA6a_H.TCALL. split; [exact B10|]. split; [exact B1|]. split; [exact B2|]. split; [exact B23|].
  split; [exact B18|].
  intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
