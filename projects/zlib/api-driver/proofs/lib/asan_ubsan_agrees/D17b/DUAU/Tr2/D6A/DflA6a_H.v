(*                      (                  ;            D6A/DflA6a_[3567GHIJKLMNOPQRSU]): the AU port of the 11-15 Both
   text (     ), from              's hand-over draft                                  (bundle                    port_r4 +            ,
   retarget_r5 +            , counted     edits, comment addresses as function + offset, decscan r17 0). My edits, proof
   only: the text-local LiaFastL lia; Proof using pins from the pre-speed build's Suggest Proof
   Using (           ); further speed edits are marked inline `             `. *)
(* RETARGET     (                               ,                         ): R1 x1 R2 x1 RX1 x14 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b4 (seat of             ): deflate() on the both image, the trailer from D_TRL (f + 0x2814), part 1, made by                          from the ASan text and the runs' files of                   What the both code changes (both-patched.dis l.102088-      , l.102357-      ): the code points; the shadow base in x21, S in x19, strm in x12; wrap's address and shadow byte in x18 / x23; THE ZLIB TRAILER CALLS putShortMSB TWICE (ra f + 0x2c5c, f + 0x2c74) where the ASan image has four put_byte inline: tr_zlA keeps its statement; its proof is three runs (tr_zl1T, tr_zl2T, tr_zl3T) and two uses of call_psmT (the callee at the kit's DI level, over Both/D6A/PutShortMsbB6a's theorem; DflA6a_D's call_taA with the contract changed). The other comments are the ASan text's. *)
(* reloc14 8aa9c8540a14ce30e265538f63ba8b0e *)
(*                    (ASan deflate() G5, footprint form): the trailer from D_TRL (+0x27c4), part 1: the FINISH test (flush <> Z_FINISH: Z_OK through the epilogue) (tr_okA); the wrap test (wrap <= 0: Z_STREAM_END) (tr_seA); the zlib trailer, four put_byte of the adler MSB first, to the flush_pending call at +0x2b54 (ra +0x2b58) (tr_zlA). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_H () := KReplay.lz_vm "#%NMC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6aC>!u/nflA6a_H3FXG4Walk4TREG!xi25Logic3and!y+4!sA%2eq00C8!x|[PropExec4getrK!zXD!{m>1Z!{f/!tp-4True01C9!trZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!t5_8DSLayout6p_strmI!uc?0!tU<2le!vE@3C!}sx7ds_wr!#5C?Z01!y[:x00I!vX[4LibA5ExecF7mstepsF!#3Ao6Segs6a8s6a_segs!{Tfmkst!#43v7dstg_pcK!t&v5dstgA0;!vxu7s6a_rom!v0xpc_epiA!#:q;4bool00!}n_9!~}%Tac6reg_inK!t;<list!#4V3!sF31K!t{A2!t{_7BitsLib2BR!#<MxFd!#5w<mul!#4'x>ds_lit_bufsize!uPyRZ!u3y9ds_window!#7@|prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1%!}lf6BR_out!#?Lg;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#JI7notK!#PMB2!vDf5cell!xyi8p!#6}%!u/<3na!#=M>!sE$1!{Zl6ZIface7arr_len!s~xget!#Kqjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#I/n<DeflBlkApi6a:zsl_outA!#VAo!#@N+6RZmisc!t&x3CST!t#x<region_facts!#E/<po!#TE=ad!#Ei<2lt!y5h6zp_out!t6<6of_natC!#5q;length!#?mx:cs_out_!#D2{<cs_avail!#@'c!vn'5zp_in!t|y8cs!~$t!zp,5dsh_K!t%x9dsh_flush!#bBx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!#4/%s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#Cnd!}3'8z!#Dd%I!#e#<0I4!#5A%9micromega:ZM!s1';!#5V$!tP$!#mg=!#X?$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#nC72eq!#`eC1!t:A=!t:0!sR6!{z&4f!ze5!tS&or!|yB3!sD@!vpF5!#fBnRtCellsA9rt_c!s0$!#6~jShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#<214rwin!t%n4DS6a@ds6a!#W6/!#VSd4cell!tws<!tw/!#IWyds!t/+!u4r9!u4$wrap!#SMladler!#IR|!t,%!t|g<zsl_total!#KS{;cs!t0,!#JSv8apart_ij!#9%5;ZifyClasses;rew_iff_rev!#`i2Peano2lt!siB5mkrelI!#^e?!$$F34Znat5Nat2Z6inj_lt!#>>H5!xP_:FillWinMem5!v>$!uh,5Lists7ListDef3nth!#Cz<prod!#y2]3D6S@D!#[I+_free:zr_!#K:%K!tGA!#A_I1!#f#76eq_ind!$$[d3rdn!#fpC1!$;5:?!s<26BvBase=Z_to_le_byte!u~-!wc16Forall02I!#8I^!#}T$8sidecond!#~J`!st+c_deno!#X[_!$#>+3mkE!#\%;3app!t5i6NoVa!#js`!ss,2F!$&3i3F0'K!xOo1K!$BZ?5Instr;branch_!sX$2!tN_!$8L,4e!#Lr$!sto1!v:p5!tjp:!stp3!w~T4C!tNi2ed!#=2n!#JI$Sym6sh0_rd!#5sRbytes_le_to_Z!|si=symex_read_le!#9$78!#9$$_r!#i[<modulo!sF<9mod_small!t/,7!#>z%?Relation!#?u+flexivity!sTEBPreOrder_R!s]&e!tT<;le_preorder!#9PB1!#8Ze9scs!#8[n=!tj%_of_rev!#Vm73and!u2a!t=,7pins_okI!~%o!#W,6!#at:2!#@uC5Psatz!#^w7!sO82!tLN!#XCE!#3lkvv!wyi8vb_go!#=`k8f!sup7rg!su$!#C;e6!#GO$00K!srm1!#y?<div!#L+=9is_nonneg!sh<>pow_po!sND:pow!sJ'!z=59SatDivModCZ_div!sP&!s{C7div_mo!#{R<=mod!tl$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#N#;:comparison!$Qo=7!sL%e!~eK4!~9>3Pol!#MwE!sp&5!sOK7!sO6!#kZ27!#f;75False!#Kcg7flat_ok!#Jp<snd!t6f6sok!t5@fs!#;Yi8!#3Y%!#4P\!$U[,6acc_in!sqg<rng_acc_litZ!$_c~k4FRsd!t0~lk3FR!#8O_7!wt%F7accs_ok!srg8run_accs!#8Ne3cfg01!#:3e5aview!$Uij;entry!$iH$!vQg<symexF!#tZ%!ude9sym!$k6%!v[g6s!uf$!$`]]!ti8!#65f3run!$e%=N00C!$hO?;bv_unsigned!sPA5bv_eq!#88freg!|zc!w_+_reg!#D1jchang!$Kj`!st-sr_pi!$O>`!}r'sr_i!#;Bginv!w?i4s_pc!snf9mem!#Q=d!vF+_log!{+A4BvWf!$%D9x!#hd98eq_tra!x:h6s!$Kmc!yz,:!$ep$_sub!#jQ[5Hoare6ret_ok!#\>m7Tr!$Iw$FB_FRAME6a!$Y6l!#tZ%Lz;putShortMSB!u3n>P!s}'sbB6a:PSM_CLOB!${Nz7Fbits!t+p!$ND/5rod!$N?y3GDo!$T{r3ar!#{q\!#tn'Slow6_1_free6wf_lbs!~=85proj1!$0@q9shbase_ok!$0Fp6uar_o!#I~\3Lib4Step8rw!$4-$!$53v8A_UARGOTI!tv_5!ss$4cell!#YC]!sp31!#8o@7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!$IP$!#5RuF6a8dkf_ope!#R:g3r!$33o9CalleeF6a<win_shad_!t0r!#6G'5BRH_!#Cl_!$p^&3BRH!#@9_!$9-$;sub_franges!suf@!su-_here!szfA!sz/late!$S6oTrees!#@S$call_frame!#?L|;PSM!#Aa'!t4|Gput_short_msb_run6aF!#J3^!#<^14_free7BR_self!|8yUBT!|8^!%5q-rng_sub!#50ywsr_shzK!vzuback!|Nf:in!~@+!#`5~:psm_keepsT!%GKx5cstrm!%GCy8RZ!sL%!w8f<disj!w:+!#Jkw8AF!sM%".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*               (proof only): the text-local LiaFastL lia (as            's ASan editions) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require PutShortMsbB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_4_free.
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



(* the trailer's exits: the epilogue, flush_pending's entry and (the both code) putShortMSB's entry *)
Definition dfCA8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_putShortMSB] [].

Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TR" g; fail end.

Local Ltac open_regs :=
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI; unfold DEFL_FR6a in HFK, HKF;
  let Hfl2 := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl2.

(* the registers at D_TRL (dreg_of D_TRL; the both image: the shadow base is s5, S is s3, strm is a2) *)
Definition TREG (R : bvmap 5 word) : Prop :=
  getr R 2 = zw SP /\ getr R 21 = zw 2147450880 /\ getr R 19 = zw S /\ getr R 12 = zw strm /\ getr R 11 = zw flush.

Lemma TREG_of_dreg : forall X R, dregA S p flush sp D_TRL X R -> TREG R.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros X R H. unfold TREG. unfold dregA, dreg_of in H. cbv zeta in H.
  repeat split; apply H; cbn [app In]; repeat (first [left; reflexivity | right]).
Qed.

Local Ltac tr_run pins dirs rds vbx pvx :=
  run_cfg dfCA8 ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (12, EVar 35%nat); (11, EVar 34%nat)]
                  ++ pins)
    120%nat dirs rds vbx pvx.
Local Ltac tr_run_open pins dirs rds vbx pvx :=
  run_cfg_open dfCA8 ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (12, EVar 35%nat); (11, EVar 34%nat)]
                  ++ pins)
    120%nat dirs rds vbx pvx.

(** * flush <> Z_FINISH: a0 = Z_OK, to the epilogue *)
Lemma tr_okA : forall regs m, TREG regs -> flush <> 4 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs (dstg_pc D_TRL) m s6a_rom) (mkst R pc_epiA m s6a_rom)
    /\ getr R 10 = zw 0 /\ getr R 2 = zw SP /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros regs m (P2 & P21 & P19 & P12 & P11) F4. open_regs. unfold dstg_pc, pc_epiA.
  tr_run (@nil (Z * expr)) [true] (@nil (option expr)) (@nil (nat * Z)) (@nil Z); gd_fin.
  exists R. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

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

(** * FINISH, wrap <= 0: a0 = Z_STREAM_END, to the epilogue *)
Lemma tr_seA : forall regs m1 m X, DI m1 m X -> AF m -> TREG regs -> flush = 4 -> -2 <= ds_wrap X <= 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs (dstg_pc D_TRL) m s6a_rom) (mkst R pc_epiA m s6a_rom)
    /\ getr R 10 = zw 1 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 18; 23]%bv = false -> getr R r = getr regs r).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  ltac2:(KReplay.run1z (kr_t_DflA6a_H ()) [] "#/D{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Df2f1f0O<g008JS1E!sY>Q1Df2O8g009ef5O1g00;GS1Fg00;bS1G!u%%<<S1Hf6g00=CS1IQ!v3$=fS1J!uy/Kg00>DS1LO3S1MO2g00>`S1Ng00?jS1O!tC$Q!sZ&2Q1;!s]%PO1S1QO2S1RO1S1SO3Q1FQ!tI$Q1Hf6Q!t?$!s^$1!s^$!w]$T!sc%UQ!t=%VO2Q1N!t'-!s%J1!s%O!u^&WO1S1X!s2%YO1!s$5S1Z!s=7!sE,[!s,%\O1S1]!ufA1Q!yq%^O1S1_O1S1`!ui&a!ui$p,1SO1!sj>!u^+!u4&bO1S1cO1S1d!so&e!so$g00@GS1fp,1p!sP%gO3!te<!wJ$hO1S1i!sl&j!t]&5flushO1O3O2O2O2Q1Gg00ASS1k!sC'!sk$!uL$lO3S1mQ!z-$B1S1ng00BMS1o!u'$!u$&pg00BkS1qf5O1O2Q1nQ!s2%g00DIS1rO2!z'$DgS1sQ1>!s%$Fg00EAS1tg00FOS1up,3RNGg00GjS1vp,2fxf:g00I1S1wg00JMS1xO1f8g00KiS1yO5Q!sN'0g00MCS1zf8Q1yO5O4!w500!v:-TO1!v/&{!zQ,!u?&|O3S1}!sa3MO2Q1SO3S1~!~t$5O1S20!vU%N_S21g00O?S22!tU$PLS23Q20Q1{Q!s/&!xY/^O1S24!tR&!sG41Q!wz$25!sG&g00PlS26Q20!ww$3O3S27!vk$QLS28O3S29!t{,2f1O2S2:Q1Hf<f1O2O3!#4a$i201rpB1120!xc%i211RpB0121O2!sJ%!s+%f0!su,8!ur,!v209Q!~,%]!s>5!{Z>9Q!{/%!zt09Q!zV>!sc-:!tA::!tA@:!tA7:!tA;Q!{O$!z|$pQ1qf9!{3-9O1Q!{-%Q!{%-Q1tQ!zw'!zJ+>Q1wQ!zh$<Q!zc1Q1z!s:&!z^&!z%%~Q20Q!x5+!x+%@!x+/!x#/!wzC<!vG:=!vG@=!vG7=!vG=!sa->!t#@>!t#7>!t#9!wF3=!wF-=!wFMB!wF+@!wF6@!wFID!wF[@!v,@A!v,7A!v,;!s_-B!s_7B!s_7!vd3A!vd-A!vdMF!vd+D!vd6D!vdIH!vd[D!ue7E!ueGD!ue-D!ue+fDQ!#C'KQ1DfGfFfEO<!#:D$QlS2;Q1u!#@K91!#@9?cO1S2<!#?F12=O!#?[42>!#AT<1Q2=O1S2?!s\5@!te<!sT7Ag00S3!ut>O6S2B!vB1g00TKS2Cg00ThS2D!sW$O1Q1lO2S2EfGfFO;!vI%VMS2F!w-NHfGg00WeS2GfFO1g00YES2H!s2&ZcS2I!s2&\AS2JfFO1O?!|#'kg00]_S2KfFO1Q2K!tf&!}%,kg00_?S2L!sG%L!sG-GQ1kQ2D!s?%!uH'!#9p+!|'BK!|'+I!|'6I!|'IM!|'Cf0Q!z6%2>Q2@Q2AQ!w`3Q2EfIfH!wD$Q!w?PKfJQ2GfIO1Q2H!s,%I!s,%JfI!w'0Q2K!s?%!v~6Q2L!sB%!vy7I!vy9!twRLfKQ2GfJ!tw%!s,$I!s,%JfJ!tw4J!tw>J!tw;J!tw5!xpDO!xp+M!xp6M!xpIQ!xpG!vKONfMQ2GfL!vK%!s,$I!s,%JfL!vK4M!vK>M!vK;M!vK5g00`b!zfDOfNf5!#6Q&amS2M!sY/fO!sR'fNO8!sK%c>S2NQ1u!sB%fN!vn$g00dNS2OfNO1!s5%ekS2P!sM'p!sM,g:S2Q!tY+fO!uX$g00hGS2R!sz%g00iQS2!#F^%2RfOg00j_S2T!#M{$Q2EO3!#Sh$l2S2U!u}$A!sw&0O1g00lKS2VQ1@O1S2WO3O1S2XQ!sP'!xP$1Q!s?%!#HX&21x!xZ$!xX$!s$,!tP$!v21P!v2+O!v2$Q!v,%!s=$fO!yu%2OfO!v$$Q!u{%P!sV&!sC%!uv-P!u[+!sf$Q!ul-PQ!ug3Q!u;/R!u;4!u65!|?DT!|?+R!|?6R!|?IV!|?G!vb1R!vb+Q!vb/S!vb$R!vb+R!vb/!sV%R!vb5!vQ,S!vb3S!vbAU!vbH!tl'T!tl$S!tl+S!tl/!t5$!sC+!tl-T!t[+T!tl3T!tlAV!tlD!xNDX!xN+V!xN6V!xNIZ!xNG!v@$V!v@$U!v@+V!v@/W!v@$V!v@5W!v/+W!v@3W!v@AY!v@F!tW$W!tW/X!tW$W!tW5X!tF+X!tW3X!tWAZ!tWB!woD\!wo+Z!wo6Z!woI^!woGOfY!v'/[!v'$Z!v'5[!ur+[!v'3[!v'A]!v'D!tK'\!tK$[!tK5\!t:+\!tK3\!tKA^!tK@!wND`!wN+^!wN6^!wNIb!wNG!uw$^!uw$]!uw5_!uf+_!uw3_!uwAa!uwB!t61`!s}+`!t63`!t6Ab!t6>!w,Dd!w,+b!w,6b!w,If!w,G!ub-b!uQ+c!ub3c!ubAe!ub@!sh$d!sy3d!syAf!sy<!v[Dh!v[+f!v[6f!v[Ij!v[GRff!uM3g!uMAi!uM>!sf$h!sfAj!sf:!v3Dl!v3+j!v36j!v3In!v3Ij!u:Am!u::fN!#JVPmflQ2GfkO1Q2H!s,%I!s,%Jfk!#JV%g00lmS2YQ1ufmg00n6S2Z!tj&!#ja%g00oDS2[g00ocS2\O1g010BS2]Q1kQ2GflO1O2g011ZS2^!s:/O7!w{$!t''132S2_!t''KQ2[!s%$\!#Wj$`Q!sw&H!sc%Q!sr&H!sr94>S2a!sr-!se+I!se1I!se-g015JS2b!sj$Q!#q&&!v\&1SQ2J!sS$6!sQ%6[S2c!sQ$!sH$!sD'4!sD%7jS2d!sA23!sA%9MS2e!wnNnfm!sh'<g01:iS2f!sL$!vg&!uz&!uB&!sQ'5O!#;W'!~RFq!{E+o!{E6o!{EIs!{EG!wh$oQ!y\3!xY'!wm'Gfn!wm/!s5&!xT/pQ!yC0!y6-o!y61o!s`6!y1:!s`0I!s`0!y+$p!y+9o!y+&Q!y#%p!xd+o!y#&Q2d!s<2!#5F$!xuOqf!sc+<Q!xp-o!xp%!s,$!u%$!sL'!xp2!ut'q!vV<p!vV1p!vV3q!vV<!s`0I!s`0!vV$q!vV9p!vV1q!v@+p!vV-!s<1!vVUrfq!sc'!vV0p!vV%!s,$!u%$!sL'5!|FNu!|F+s!|F6s!|FIw!|FLs!x&<r!x&1r!x&3t!x&<s!x&1s!x&3t!x&9s!x&1t!wl+s!x&-!s<1!x&U!u-$!sc%!x&0s!x&%!s,$!u%$!sL'5!{X7u!ur<t!ur1t!ur3u!ur9t!ur1u!u\+t!ur-!s<1!urUvfu!sc'!ur0t!ur%!s,$!u%$!sL'5!ztLy!zt+w!zt6w!ztI{!ztLw!wF<v!wF1v!wF3x!wF9w!wF1x!w0+w!wF-!s<1!wFUyfx!sc'!wF0w!wF%!s,$I!s,%!sL%5!z80!u6$y!u69x!u61y!tx+x!u6-!s<1!u6Uzfy!sc'!u60x!u6%!s,$I!s,%!sL%5!yTJ}!yT+{!yT6{!yTHp+01@!yWG!ve${!ve9z!ve1|!vO+{!ve-!s<1!veU}f|!sc'!ve0{!ve%!s,$I!s,%!sL%5!xs-!tf$}!tP+|!tf-!s<1!tfU~f}!sc'!tf0|!tf%!s,$I!s,%!sL%5!xKGp+01!$&%'!wk$!xQ5!s=,!xTGD!xTGcQ1u!s}$!v3+~!vI,p+01A!s?'!sL$!vOW!uP$!sq$!sl-!vX/!s:&Q2H!s0+I!s0+!sX+5!xJ+!tf$B!tf/A!tf[C!sq$!sl-!tf3A!tf+A!tf+A!tf+A!tf%!xJGF!xJ/D!xJ9D!xJLH!xJG!vF$D!vF/C!vF[Fp+01E!sl&D!vF6D!vF+D!vF+D!vF+D!vF'!tHU!t+$F!sn&E!tH6E!tH+E!tH+E!tH+EO1O5!wfGJ!wf/H!wf9H!wfLL!wfG!v$R!uP$H!uN&G!v$6H!v$+H!v$+H!v$+HO1O5g01<B!tEC!$1d$p,2ra!tR0,2HHO<!um$FQ1np,1K!sF$O2S2g!s7$2spg01=dS2hQ1KQ1JQ1YO1S2iO2S2jO2O2S2k!sg+Q1rp,1SO2S2lQ1ng01>AS2!ta$!$0331!s+,25!$062O1S2nO2S2oQ2jO2S2!ta$q!t7%g01>^S2rQ1r!#RZ'O2Q1nQ2m!#Rk+2CQ1K!#}5,2S2sO2Q!u''t!u'/!#J%'!sm,!#J:&!s[0u!s[1a!s[3a!tJ1L!tJ-v!sm-w!sm1!#]7%O2S2x!sp'!#]K,2S2y!sa+z!sa0!$KR'2S2{!sa&!s:'!w74WO1S2|!v~,}O2S2~!v~%30O2S31!t'/g01?:S32!y^$!u[-!s8+Q2mg01@FS33g01@fS34Q1kg01A!~;$!uq&1O2S35O1S36g01Bg!sA37O2S38!uV'39!tN/DJS3:!tN,2r!tN$!s8'!#Fy$g01EU!s{3;O2S3<!s{+=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3D!#4z%kQ3D!#3cFO!#3c-M!#3c8M!#3cK!$-FG!ti%FQ2qQ3C!trGS!tr/Q!tr9Q!trLU!trG!ti%FQ2tQ3B!trGW!tr/U!tr9U!trLY!trG!ti%FQ2uQ3A!trG[!tr/Y!tr9Y!trL]!trG!ti%FQ2wQ3@!trG_!tr/]!tr9]!trLa!trG!ti%FQ2zQ3?!trGc!tr/a!tr9a!trLe!trG!ti%FQ31Q3>!trGg!tr/e!tr9e!trLi!trF!ti&FQ39Q3=!trGk!tr/i!tr9i!trLm!trG9Q3=g01G4!#?Pe!#:X$D!#9G$1Dp,1KO2O2g01HO!t,j!$Kf'2S3EQ1n!$_=/4O1S3FO2S3G!tD$In!tD^A!tD'g01KKQ!$fA%!uJ%S3H!u[$!s9$Q!#Aw+1Q25O1S3IO1S3JO2S3!sS$L!t\$Le!t\b2r!vs+g01NB!uSdg01OeS3MQ3H!uN'N!zn$Mp,1Sg01Q=S3OO2S3P!s=%!#Bb,sO2S3Q!s='!#B2-S3R!s='!#Al'vO2S3S!s='!#A9/3T!s=&!#@m&g01RGS3UO2S3VQ3M!#?~,!#?:$WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]!#>-$3NQ3]!}&F24!}&-22!}&8!s=&!}&F26!}&G!ti%FQ3PQ3\!trG8!tr/6!tr96!trL:!trG!ti%FQ3QQ3[!trG<!tr/:!tr9:!trL>!trG!ti%FQ3RQ3Z!trG@!tr/>!tr9>!trLB!trG!ti%FQ3SQ3Y!trGD!tr/B!tr9B!trLF!trG!ti%FQ3TQ3X!trGH!tr/F!tr9F!trLJ!trG!ti%FQ3VQ3W!trGL!tr/J!tr9J!trLN!trG!ti%Lg01SUS3^p-0p-0Q1kQ26g01T1S3_O1g01T]S3`Q!s3&U=S3aQ1kf1O2S3bg01U[S3cQ1k!sE$V9S3dg01V]S3e!s;'WHS3fg01WgS3gQ3gg01XGS3hg01XgS3iQ!sQ&Q3fQ!sG$Q!sB$YKS3j!sB;oS3k!sB7f3O6S3lg01ZSS3m!se:[7S3n!#Ns$[bS3o!s1%\ES3pQ1kQ13O2S3qg01\hS3r!v2$nO2S3sO3S3tg01]KS3uQ!sA%1\O2S3vO4g01^2S3wO7O7Q!u19Q!u+:4O6S3xQ!u#9Q!tz$Q3tQ3ug01^RS3y!s7$!tM%KO2S3zQ10Q3IO1O3S3{O4Q3wO7S3|!tZ$2VQ3gO1Q3|O8g01_5!t4,hO2S3}g01_Wf0f2g01`IS3~Q21g01`cS40O2S41Q1G!s9%aCf0f2O2Q40O!xX$ao!tS$rf1O3O4S42i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zX$6i274__p!s4%7i284__p!zt%8!z_+g01bNS43Q1Ff1!#Ud$f0!wh%44!wU$O2Q1Ff2Q1nQ44Q3KO2S4!#fd%!sT$1!sT&6!sB$!|5-6!s+$7!s+$8f0Q1n!$ea<!s%;1!s%R!se2P!#\j,47O1!s$aS48!#^H$Q2lp,1SfGO4i297__arith!wJ$9i2:;liafast_de!wn%:!vI$o!v?$Q1LQ!#3#0!~m$Q!~u&Q3bQ!~a&Q3d!{$9!~C8!|3<l!{pB!z2$3q!{h&2}O2S49O3S4:Q3uQ3v!{f&!}=>!|zB!so&!|W+4;!|W04;O8Q3}Q42!{L%!{@%!{7%!{/%!{#%!zw2Q!zr4!u0$<!zr4<!w=$!zo1}O2!zlF48!#_s,Q2!#vd+f4O!to%9!xM-~!xM8!xP5g01bhS4=!w=$aQ1kf2O2S4>f1g01cFS4?!vg$O4!xvrx!xvIg01cdS4@!s4$!#7h$!%,j%2S4A!#5~&lO2S4BO3O3S4C!y>K!#7U85O6!yVBC!yV2D!yV1D!yVCi2;4__x!#5Q$;!yd9!yg+2!yg,Cf!$qE$O2S4E!yn-3!y3$E!yn6Cf2!sX&!yu9;!y{8!#gS+Q2x!$g-+!s>+f9O5!z,4y!t0%!#@}$E!#nVC2!$cs$g01dGS4Fp+02PO!$fj$1eeS4GQ1u!s;$p,1SQ3!$cq%!s=,!#Of/!sB4_!sB>!#Op,!sB4!#Ou,!sB3!#ii'3!$\~%!wk%1n!#O{+f!zR$H!wE&!%0u$4IQ38O2S4JQ2rQ1r!|k%Kg01g9S4L!t,&Uf4f3O4!wf%S4M!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%hLS4N!tu,!%=6&DO2S4O!s6$!w:$O2S4P!u0$g01icS4Q!w:,!uB-:!uB0R!y$$IQ3<O2S4SQ!th1!t`%!tZ/kFS4T!wf53!vj$T!w'5!s?0!#Sc/3!vM%Q3;O2S4U!sK&Q!#k`,3;!#G'&!{\%!s$7!#HlFT!#Hl-R!#Hl8R!#HlK!$i3F!{U%!$h[%!yy+S!{P9S!{P>S!{P>S!{P>S!{P>S!{P;4HQ4JQ4KQ!zt+X!zt1V!y2>Q!za+SQ4OQ!zH&Q!zC%S!zC/4RQ4SQ!ssBT!v853!s?0!yz9S!yz3!yo+T!yoT!vQ-T!x$9T!x$>T!x$>T!x$>T!x$>T!x$MY!x$1W!x$HT!x$5T!x$6W!x$ET!x$;T!x$;T!x$<U!x$P!~oGX!~o/V!~o9V!~oL!$oTF!x1+V!y`9W!y`>W!y`>W!y`>W!y`>W!y`M\!y`1X!y`HW!y`5W!y`6X!y`EW!y`;W!y`;W!y`<X!y`R!vO-X!wg>X!wg>X!wg>X!wg>X!wgM]!wg1Y!wgHX!wg5X!wg6Y!wgEX!wg;X!wg;X!wg<Y!wgN!~GG\!~G/Z!~G9Z!~GL^!~GOZ!yG>[!yG>[!yG>[!yG>[!yGM`!yG1Z!yGH[!yG5[!yG6Z!yGE[!yG;[!yG;[!yG<\!yGP!vM-\!wI>\!wI>\!wI>\!wIMa!wI1[!wIH\!wI5\!wI6[!wIE\!wI;\!wI;\!wI<]!wIL!}hG`!}h/^!}h9^!}hLb!}hO^!y%>_!y%>_!y%>_!y%Md!y%1\!y%H_!y%5_!y%6\!y%E_!y%;_!y%;_!y%<`!y%N!vK-`!w'>`!w'>`!w'Me!w'1]!w'H`!w'5`!w'6]!w'E`!w';`!w';`!w'<a!w'J!}+Gd!}+/b!}+9b!}+Lf!}+Ob!xc>c!xc>c!xcMh!xc1^!xcHc!xc5c!xc6^!xcEc!xc;c!xc;c!xc<d!xcL!vI-d!ve>d!veMi!ve1_!veHd!ve5d!ve6_!veEd!ve;d!ve;d!ve<e!veH!|HGh!|H/f!|H9f!|HLj!|HOf!xE>g!xEMl!xE1`!xEHg!xE5g!xE6`!xEEg!xE;g!xE;g!xE<h!xEJ!vG-h!vGMm!vG1a!vGHh!vG5h!vG6a!vGEh!vG;h!vG;h!vG<i!vGF!{dGl!{d/j!{d9j!{dLn!{dOj!x#L30!x#1b!x#Hk!x#5k!x#6b!x#Ek!x#;k!x#;k!x#<l!x#Fg01la!sS$!#qZ'+02kp+02IO5g01nBS4!$kf%2lQ!$^W,9O1S4dO2!%6g&!s%/`O1S4eO1S4fO1S4gO1S4hO1S4iO1S4!%:?+!t0$oJp+02m!tN/lp+02JO5Q!tI+mQ!$_z3T!$%/%2Q4jg020g!s`$!s{%22!y;%!s{/mp+02K!s{/n!s{5c!$&$$kO1S4lO2S4mQ4fQ1q!sg$!t&&3b!sf&o!ym+!w,$!sq$2!uD$n!$LX$cO7!t<,o!$^%54k!u9/51!se,!t:&6P!zV'!t:<o!t:%d!t:-30!t:0!wm$!t0$7b!s[,!t0&9DS4!$Jm^HQ2\!%6}'1LQ3^g02:bS4og02;MS4p!sG-!$^Q$1r!%7^&O2S4qg02;eS4rg02<JS4s!|@$pQ33Q2!s:$iS4tQ2\Q1rQ3~!|`$rO2S4u!tD,!%8S%!sD&!t%,vO<!$-@3!$$O%!$$M+!$#]?r!t>,wg02=KS4x!s<'!t6,y!#~;%!#~#:Q4qf0!#{j$O4i2>7!$0Q%!s9$>!vT%Q4oQ4p!%:g+[Q4jO1S4z!vR&!uZ&1J!&+>$4{O2S4|Q4rQ!vP1Q4t!v744vQ4zQ4{!v@&!sb%}!v;c4yQ!v'+!sy%~!u~D|!u~,!us%O@g02>2S50g02??S51g02?[S52!#6:$O2S53Q2\g02@;!$l\$1S!zB'!zb-O6S54g02ATS55!#6u%1rQ1rO4S56O4S57Q51Q53!v;+54Q!s?%8O2Q!{ie4g!x61\Q4g!{U+3FO2S59!wt:!{A$4uQ4gQ3F!wj&!sX%:!wjdw!wj,!sy%;!wjC59!wj3!uO04gQ!zR'3F!xf%5<!uO9!uF%5:!z;&!z0e5;Q4xQ!y}E5<!u93S5=O@Q50Q!xu+4g!xp,>!xpih!xp4h!#5G/bO1S5?O2S5@!xxChQ5?!xx&!sX%A!xxo!sy%B!veD@!xxAh!xx+5?!xx&C!xx:!uF$5A!xxmB!xxJC!xx5D!xx3h!xx,E!xxf!#3f%!~o3!s=+!#7w0!}L%F!#7oL!|c&!#7dh!~mFF!xs4!|Z+8Q!|Ih!v8'h!vO9h!vO1!z{%G!vOM!z:&!vOj!|DEG!vO5D!vO,!yxf4g!vJ3!s8$!#7;'!v@%H!#7;B!v6j!#7;$!v6FH!v6=>!v6%!uI%!$JUX!$Bt9!#CdEpO2S5IQ3uQ3q!u;+!s^@qQ3uQ4w!$DB+!$S='i!tTVqg02B4S5J!sy,!soZQ5J!uK'o!#Es&5K!uJK5JQ5I!uJ+O7!$EOB!t6$!&;M%f0O2Q1nf0!&>&&4!&+-%f1Q1rO3!s60!tj&!s8-p!&+D$!#Rx,6f0!#N5$38!#V0$cO!tW%!$DT&!sw'!sL&6O!t72!s>/!t?1!s@/!tG&!s\37!st:7!st<7!st+!#XZE3<Q1IQ1<!#Q/,!$U:-1!s8-!sD124!$T\'5LO!$Tu7O1S5M!&P|$5Np+03!$i%4!tI22!tC1!t=-!t2?O!t2&P!t2,!#ZVE3!$ivF!vv/8!wP&g02B[S5Q!s@,9O1!s3$GQ1?Q3`!&/v$5RO1S5Sg02C7S5T!#Rm%;Q1NQ4mO1S5UQ4fO4g02D=S5VQ5Rg02D_S5WQ4ff!tY$S5XO3i2?1z!ta$?f;Q1rf0O6Q1GQ5SQ!s|+:Q!st&Q!so$Q!sj$!{f&!u#$E\S5Yg02F=S5Zg02GKS5[!ta'g02HWS5\p+03=g02IaQ1kQ23Q1k!#U3$3!uT$R!s9'!$x]%!s=&!#U1&!}<$O!&TU%O3S5]g02J>S5^O3S5_g02KKS5`g02LTS5aO4S5bO3S5cg02M^S5dQ28g02NlS5eg02O^S5fQ2[!s%l4zO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5!w^$nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5!t2${O1S5|O1S5}O1S5~O1S60O1S61g02PlS62Q1lO1S63O4S64Q23Q!w[$R:S65g02SHg02TVS66Q5fQ!sk$67Q62Q4lO1O2S68!|A$!&^r'69O2S6:Q1!#XL+62Q1rO1O4S6;!t-%Q!w#$Q5e!sB'!sJ/<!sJ&65Q67Q4lQ4f!sE/=!si,40g02UdS6>!sn7?Q26Q5ZO1O3S6@O3S6AO3S6BO3S6Cp!#mj$GQ1kg02VVS6DQ5bQ61O2Q!s1&3O2O3eQ!zY,!s<$4O4eQ5Y!tP$cQ6;Q6Bg02W`S6E!sN'!zf%nQ4mfT!$[`'Q!#=U~!#=U/4w!#=J/S6FQ3lO7S6G!#<~'6F!$_dHS6H!$Xx&!%&n%f0O2S6If!xi$J!s:&1!$_:6S6Kf0Q2pp,1Sp+01\O3!#:G/!#@c$!#Nzfs!#BAB!%DO%nO2!#BI&!#BG$S6L!#B:_|!#@o+!#?&?t!wW$!$n0$z!&p%,!&j6$6MO1O3!#?G&!w^BS6N!up$5Q1nQ46!%,b+!sl$!#>j1S6Of0p,1Sf`!#>d1!ulH!#DiVq!ua$!$h+04lO2S6PO3S6Q!zS+R!soA6Q!xI$t!#Dz+!#BRHf0!$`U$!tB%SO2S6TQ2rQ6SQ44!v>&126!v5%O1!v3/S6UO:Q1sQ5RQ5R!su$!#:w0<Q1NQ2m!~~$\p+03>Q5_Q5`Q5aO4S6VQ6:O2!$ah$!%vx'!#;L&!|F%W!#AT&g02Y<S6Xf0O1Q6DQ6V!#4h'2O3S6YO2i2@2bs!uU$@O2!#463;!#460<Q6AQ4u!#>b%!#4p%!sx'S6ZQ6Z!#4{5<!sk1=Q6@g02Z9S6!sN,!#lY%r!~[$g02[MS6\!w6$!#Gx$!#?{$rf0O3!#>W$!~8j!#In0!~8:!tL'Q1rO3!~;1g02[kS6]!~Y$!|4$2CQ1JQ18O1S6^Q33Q4fO1S6_O2O2S6`O2g02\KQ1rQ6`!u;K!#7F[!uR-!#59E!#3B-:!#35-!v9>!%<O'r!#_T'!%9p+:!#34$!#5h2O3O6O8!{kJ6VQ67O2!|z$O1!#Cy$!{I$6Y!#F6%!zw7=!z21!#=<'g02\!ui$1ng02]\!s1+^QO3Q1rO4Q1nQ!{0%!s|5?O4eg02_6S6a!t%%O2O6!s$'g02_WS6b!sY/!#?K%4Q6CO3O4S6ceQ6cg02`dS6d!sj$!t1'<Q6V!&s$$5Z!u$$!s/%!#?p&!#@@+;!s|,!#?b'O3O3S6e!s,%ff0O4Q!tW+<!vb$fO4S6geQ6gg02b8S6h!#J<%!#J9$?Q1MO2S6i!&r\3!sD&VO2S6jQ1]O3S6k!sG6aO2S6l!&j#,S6m!sM6eO2S6nQ1gO3S6o!sG6jO2S6p!&ft1S6qQ3^O2S6rO2S6sO2S6tO2p+036Q6hQ6kQ6tp+032!s4$mQ6s!#y[$6hQ6oQ6rp+02j!s4$qQ3^p+02iQ1LO4!s$'!tW,6iQ1N!#6}+?!#6}/uQ5fQ!#F^$vO2!%d;&!s_&j!s_&6uQ62Q1\O1S6w!sL4l!sL-7!sD4n!sD,!#J'$!#Gn$xO1S6y!sT4p!sr-1O2S6z!sG$3^!$#K+S6{eQ6{eg02bSS6|Q6!y'$!yv%2!#8t$caS6}O2S6~Q!#qv$6}Q1KQ6vO4Q23Q!s=0UQ6w!s=6`Q67!s=6dQ6y!s=6iQ61O!z}$6~!#MW+O3S70O3S71eQ71Q6hQ1FQ2lQ2rp!%``6!s%~!s%Q!%+,d!s$GS72O1S73O2S74O2S7!#6|$!#7#'RO2S76Q2rQ1RQ!sM%7O2S78!sM&3E!vg$!#R%%5?O2S79O2S7:!sG&2{!sc$!#R<&!si%;O2S7<!}2%7=O2S7>O2S7?Q6hQ2lQ74!#:b%6HQ!#HY1_!#HY6!#Kjsl!#G<SYO1O3S7@!#:{'S7A!#H1Iq!#q|+!v<%!#eN&S7C!#LZI7D!#LZ'!%,7$44!%an&7EQ2rf!w?'F!#L[57Gf0!%2?%!w$6O4Q6hQ78Q7>!s/$6Q77!w<0!#X1$3_g02doS7Hg02e[S7I!~c%fDS7J!sJ$`O2Q!s<$Q!s7&!$+n'!s6&\O2S7KO3O3g02fmS7LO2!xB'O3!#@V+=Q1k!s+'!#@b$f2!s6'>f2!s;'O4O4f!#A,'O!%,tD!#g~EQO2S7M!wv$!%,@$TO2S7N!wv+O!xa,!#iJr48O2Q3ug02gYS7P!s?$qQ7N!#B-'Q3x!#i,-!#CMD!sk,MO3S7!#LN&O8!z3H!%,m%S7R!xv-rQ!%g+$!#3G%48Q1Of1f!#C4$3O2!#3\&Of2!vk$O2!$;F3!%,N/S7Sf0Q3Lp!%r2&p!%}K&C!%,82!~f~!~f=q!vf$!~S,!wEI7QQ4xQ!~E+!~BKT!~B1f0!~A&!w=$Of1!vp$!~F$!~C7Uf0Q2g!vc+c!~D8:Q7=Q6hQ3EQ79!#7&13G!#tr'+01D!#Xa7!wCY!#o'D4!#t9'!#6QM5!w#KS7VQ!#Ou&f0Q1lO3!#62$5?!#W;17Wf0!u|-2k!#WB0!vd&<!vU$hQ2{Q7;!vd3!$=L,+01K!#:m~!#:mJ!%@>$!{,7!#9wLX!#9w2!%tg&Q!#9j8Yf0!%?G-!v&6O4!#Gq,!#?{-g02h<S7Z!#Gq%@!#Gq-7[Q5}O2S7\!{~%7\!{w$!#4@%!#@d&7ZQ7[Q5~O2S7]!sO&]!sO=60O2S7^!sO&^!y,$!sO9xO2S7_!sO&_!sx'!#G_+S7`eQ7`eg02iFS7aQ7[!#GX%4sQ1kO2S7bQ55!#}z%5}Q73O4S7cQ23Q!s@0~!s@&d!s@360Q5?O4S7e!s@4x!sZ&fQ26Q7bO1S7g!#GI+hO2S7ieQ7i!zC%eQ3^eS7jg02jUS7k!w4&A!w40lQ7gO2S7meQ7mQ6hg02kdS7n!#P2%@!s[&B!s[0oQ55g02m2S7pQ21g02n>S7qQ!#k@$!#kX%!'Li$7rO3S7sQ28O4S7tO4S7uQ1FQ!t0-!su$Q!sp$Q7q!#k=%!#w'/!u`$vO1S7w!s{%xO3S7y!s{&zO4S7{!wj$Q6h!x=&2mg02oJS7|Q4m!#Vy%69O2S7!ys$~!%Te$80O2S8!%H_%Q7~Q7rO2!#WO,;O1O2S82O2S83g02ogQ35O1S84!t5&36O2S85g030LS86!t4+87!#XC%1KO2S88!sU&69!#X\'!tV$89!#<+-S8:!#<M&!s\$;Q3^g0314S8<!t$%f1O3pB0000i2A2Ha!}r$AS8=Q!sS$!{1'!t%$>!}k-AS8?Q!tm%2iO2S8@Q!tb+2i!#Z@+j!#=e0S8A!t#&!tO%2i!tO,!tI'B!tI0!sh0!sF$C!tF&3JO2S8D!tF,3J!tF+!%EO/!tF$E!tF03J!tF5F!tF0!%F91AS8Gg031XQ4m!v,&H!sP&4mO2S8IQ8>!vL'~!tK3J!%Lw;!#F90!#F?2>O4!#F;-!#F9O!#<GU!#py%!#ie$!#FK$cO2S8KQ6PO3S8L!#<`3!t3]!#M?-!#vl&O3S8M!t236FO8O8!#Gkv!tX%8K!#GSZ!#m-+vO3S8N!#GSX8O!y3,!#3p&f1!#bd$2S8P!yn+f!s6$Q!yp/Q1FQ8Q!#Gl,2mf!#ky%!#GlB8R!#SJ'Q7~f1p+01h!#Gg&i2B7__sat97!s7$Bi2C!s7&8!s7$Ci2D!s7&!#=1$Di2E8!s7$10!#eY$Ei2F!s8'!#nW$Fi2G!s8'!v:%Gi2H!s8'!vF%Hi2I4cstr!s4$Ig032IS8SQ4mQ6^O2S8T!&nb&kQ6^Q1rO3S8UO1!s9&4mQ2mQ2CQ6^Q!#7O$!s\%VO2Q6]!s6,W!$,t+S8Xg032jS8Y!sF,Z!#3N%!s4%[!#=k+8W!#3j$8W!sB$!w,'S8\g033QS8!t3-^Q2r!ts&!&6B$!s4$!sh$1nQ8W!$+s%!sh'_g0348S8`!sh,aQ8!uc'8V!uc$!sS'bg034^S8c!sS,d!sS-WQ4m!sS,e!sd$!s=$1kf5Q3~g035DS8fg035jS8g!ub'O2Q8[eO1S8hQ1FQ6IQ2rf0!sA&S8i!#Ec'!zr-!s%-23Q3_Q7H!#U'/4iO2S8j!s:%g036KS8k!s1%74!s_$!$9|'8l!sZ'hO2S8mO3!sp1eO2g037U!sd%8>Q!xt$O2Q7KO3S8n!#@G$Q7LO2S8o!t]&8o!#V0+!#V2:!#6w/6!%]%%4O2S8pO4f6!#VI+6!#VI2!sl4!sb%5O2S8q!sU/!s23!sS-3O2!s826O2S8r!t<1O4!#8DE!$&?\pQ1kQ2!u-$!$#h+!%]D88O6!#8SE!s=8g038gS8t!tuU!#XA$!{Q%u!#vM/O6!#7\H8LQ5J!#7\%!%`j$8uQ3qO3Q8s!$$@-!uOC!$BSV!tC$!#YT%!#<H$!{H$vQ7NO3S8w!s-$!wN,11!'r>$2S8x!wS+!t/E8xQ49O3S8yQ3uQ8!$EQ6!#=HU!st%!%bZ'!sr`!tv&KQ3s!uf&!s}K!#_/\!{'99!%eIB8v!tn0!#VgK!$+\07rO2!u`&!#A%'<O3S8z!#>m,!s$,!#>wFi2J4__x!$$-$Ji2K4__x4!s4$Ki2L4__x!sV%Li2M4__x!s^%M!#?W$!s+$8S8{!#7l;!#;3&!#4s$|f6O2Q8Ug039KS8}!#?`&GQ1kQ2mf5Q4lO2!#<e'f2O2f7!#<M+Q43Q!&N>%Of4f3O2S8~!#5H$O!%g[&6!%nK$8~!#SJ$!s:$7!%n_+!s8,nO2S90!s;%!#b7$!sk$Ff=Q1nf8!%h[%!sV+7rO2Q8!#AB4!s+A!#A`0J!s+$K!s+$L!s+$M!#Ax$!s+$8S91!%i9'3HO2S92Q2rf3!#4W$93f3!$qH,!$ha+Kf4f2f9fFflfmp+01Lp+01MO?!#B^$!s+$:i2N2H!#B'$N!s+$0i2O1q!s1$Oi2P2H!y9%Pi2Q2H!yK%Qi2R2H!#BN$R!sa%i2S1H!s1$!'Hh%!#DY&Q6DQ7oQ6:O2S9!%{-+!ws$94!v\,O2eg039hS95Q7oQ7sO2eQ21p-0g03;3S96!#Sr&tO3S97g03;PS98!#T>,g03<ZS99!sO0:O4Q!sy%9:O2n010!s#$20101eQ7ueQ6hQ7{!#^x%8I!ti%!#F0$x!tj&S9;!#^_a!$>F,!#;mE!$7Y'!#^CI9<!tg&6JQ8P!yz47S9=!#tz/aO3S9>!xt/!uUb!#syK!#4e1x!#4e&!#4W,!uhI?!tz&7E!}?&1!wu,!uw7@!#sq/!uw$A!uw/!zs97O2S9B!#M=%!zs'B!t8,O2e!ys&7y!zn+Q!zi,zO3S9CQ!zd0Q!z_,!sE$D!z_,D!z_6{e!#bl%g03=7S9E!sq/!#`Q$!st$O2S9FQ7tQ23Q9FQ7zQ26Q9F!#Ef$S9GO4S9HeQ9HQ5YQ52Q52Q6}Q1kO2S9IQ4sO2S9JQ9JQ52Q!s7$p-0f0!sM+p-0f1g03>FS9K!$VC%55Q1=Q4s!$=92H!#_\-9Lf1O2f0O2O1f2O4O2i2T1yi2U1si2V1kn200112T00012112U12Vi2W1ai2X1n!sD&W!sD'T12X!xr$WS9MQ55!tz%Q55!tu%!#`Z$O4!$>I+S9N!v1$J!sS77Q4lO4Q4fO4S9O!vP$JO1S9PO3S9Qg03?QS9R!ue&2mQ7|!~w%}O2S9S!#_s$9T!#9n$Q7|Q1OQ2o!$fo&O2S9U!sR&VQ9SO2!s@/WQ80!$Nl'3!$xY'O1S9Xg03@bS9Y!$q+%9XO2S9Z!$=zgyQ3uQ!$~cD1n!$i,'!u&+!$I>19[Q8S!v,-\!#S:+7}!#S:$9]O1S9^!s<%!$N`$mQ2CQ7}!v,%6]!sf-_!#S4,9`Q8Y!sB-aQ8!&by+Q9!#i_%9_!sE$!#R;'9bQ8!sx/cQ2r!tZ&2S9d!#R|%7}!sg%1nQ9_!#R|09eQ8`!sg-fQ9]!uI&9S!#Rx-9gQ8c!sO-h!sO-_p,1S!sP,i!sa$k!t:$kQ!#Vc$!s[%jQ!v9'!#VP+7}Q7~!#VE'!sN%k!v7/lQ!#V@$!sA%m!v61k!v6&k!v62nQ8!sv-oQ!v&0k!v&&k!v&2pQ!#U{$!s[%q!uX,7~!v%0rQ!#Uv$!sN%s!v$-k!#Uv-9t!s_$!s=$!v#%!|'+u!v#,9U!y9-!#YF%!sN+v!v#/wQ8Y!sA,x!v#1v!v#&v!v#2yQ8!sv-z!v#1v!v#&v!v#2{Q8`!s[,|!uW-!#X|/9}Q8c!sN,~!sN-vQ9U!sN+:0!s_$!s=$!#Xw%Q8fQ!#Xm$!t}%Q89eS:1O1S:2!#Xp-!sD%S:3f=Q!sE%!#:T+f8!uj$f8!sL+5fE!sL&6!sL,@!sL%@!sL+7!#YdA1!#YpB5h!$0-15g!s724z!s7+8!xk%lQ8jO3Q!#YB&!#YD&:8!#Z{9j!sg,!#[%%Q8m!sy3!sR&gO2!t%79!t%&!s/,8!s/4!sJ~!#[d-!s$?!#\$E:Q8p!#ky$!sC8!#Zz$9O2O4f:Q8r!#\2;!sY38!sY'qO4f3!#\]57O2!sS+:!sS&!#\%/!#\#Z!#SB8<!#SBB!#Wl'7vO1O2S::Q4xQ!#lK'!#\+ZQ!#\#V8M!#[t1S:;!#G:H!#ZN%!#ov,2|O2S:<Q3sO3S:=Q4yO3!#\C3M!#Zc,!#?9$:>O3Q::!#\SN!#`Wa7wO2S:?!#\&G:?!wci!vuK!vK%:<Q6P!v\84AO3Q:?!vL~!vL32<O2S:!$-k&!{\;=!#c}\!v:L:<!ye7qO3Q:@!#c&~1kQ:=!#b^,_O2S:A!yUH!x=&A!#bY$:BQ3uQ:<!ycM!#d}g7vO2Q8KO3S:C!s-&D!tW$!u:I!u+&C!u+~kQ!t`&<!t`I=!t`S!#4x?M!~A$!#{1'!sr+!|GV8NQ!#{C'4A!#{C$:E!yAOE!#66$!sl+8N!x@0:>!{X%4yO3!$`i,!#dW0!#d]L!#dU$!#dM$!#dE$!#d=$i2Y4__x!#d?$Yi2Z4__x8!s4$Zi2[4__x9!s4$[i2\5__x1!$+Y$\!#X7$!s+$8S:F!#B~G1Ff:Q2rf9!#Dv&9]Q!#dz&S:G!#Ee%1OQ90!#O=+!#H?'f4O2f;!#e',!#Dc':!#Dc$:!s}'!sq+2mf9!#ep-7}f5O2f<!sk7;O2f?!sc-f;!s[,6O2f=!#fM5f;!$sH$<!#eF'<Q2}!tu&2!#ft/;f:O2S:Hf:!sr%!sV&=!#f`$:H!sW4<f;O2S:I!tg$!sW0nO2Q:IO!$Ex&Q!tM%F!sG&:!#UM$:J!tn%!s3%!#gg'Q:K!vy1!sN$!t>%:!#UX-!s$%!uf%!s+\!#glHY!s+$Z!s+$[!s+$\!#h+/:Lf0Q2rfC!#L%$:MQ8|f5f<fC!#g}96f=fDf4f;f3fBf2fIfUfWfYp+01]OF!#_=-!s+$Ni2]2H!$'|$]i2^3H1!#VI$^i2_2r!#gn$_i2`2q!s2%`i2a3H1!|{%ai2b3H1!}6%bi2c3H1!sM%c!sk'd2H!t>%di2e2r!t'%ei2f2q!s2%fi2g2H!$,+$gi2h2H!$,I$hi2i2H6!s2$i!tn'j2H!~?%j!s+$!sh%O!s+$P!s+$Q!s+$!#io%!s+$SO:Q!#^UCC!#^U-:N!$th8O2S:OeQ!s&'5YQ9JQ9MQ9OQ9PQ!#\z&p!%$|'Q4fQ6_g03BD!#[t%6_O2!#[qm!%ABC!#[q-l!#[l2!$MuH!#8n8!$zMB!#7t$6QQ4B!#86%!$zXQ6T!}j&6S!u1$!$zLCO:S:P!xW?:N!$qT3O2S:QeQ!s&'6a!x?%!$p8$g03CeS:!#b@&:!#c1&9NQ9QO3S:SO3S:TeQ:TQ3~Q3`!#b~$:UQ:SO2S:VQ1GQ:Ug03E1S:WQ1ug03F>Q7gQ26!#f:%6}!yx%3Q6}!$jc%!#bG%:XQ26Q6}O1!$pw$1kQ5O!s/&!$h+/!%=a7!&l51_!sy%!+mF7!s$'!t&=!s%81Q!suC!%9$-Q26g03GGO1O5S:ZQ2[!s%~!s%~!s%j6xO1S:[!v^?!s$~!s$TS:\Q40Q23Q21Q28!s/340Q26Q21!x['S:]!yc$?!z}$Q5V!{P$!%&Z':^!sD/:^!y@$!s4%O1S:_!si%`g03HRQ5MQ70Q7hQ34!{i$]O2Q9GO5S:aO7S:bQ!}<%cdQ:cg03IdS:dp,2fxQ1uQ:ZQ:\Q:]Q:`!sl&9Gp+03EQ5]Q5^!#8>$Q5MQ!%F?$CQ1yg03K5S:eQ62Q5OO1S:f!}T-\!}b+:X!s/&6v!sF,4e!~&/4f!s40g!s40h!s40i!s40j!s40z!s4+6!#@0+!s9+!s/+y!sY,5!sg05k!s40l!s40m!s40n!s~,8!s/'7!sF-q!sF,w!s=-s!s=,6Q6:Q6wO2!sE-u!t20v!s40w!s40x!s40y!s40z!s40{!s40|O1!#6'+!s$aS:g!#4Z$LDS:hO1Q:[Q!$XA$!$X~'!$Xm'!$X\'7fQ!$Xe12!$Vq$2Q72!{<%i!$yP$!sJ0!#sf%!sB8`!s=84e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9z!s=85!tA95!tA95!tA95!tA95k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9!x::{!s=9|!s=%!$`u+!s$cS:j!t3$pQ7s!s/'yQ26Q7p!$%X%:k!#Ai%7pQ7pO2O1S:l!sH'Q!$&G$9JQ6}O2S:mQ55!s4%Q9O!%L-+Q23Q!sB0N!sB/6Q:mO1O3S:nO3O9S:oQ6f!#D$%3~Q52g03MPS:pQ3`!%46$2S:qQ55Q!s9,Q!s[$O4S:rO2Q1GQ:qg03N_S:s!#:++40!#:/%:aQ!%5%&8Q:rO3dQ41g03OfS:tQ16f0O1Q16f1O!&1W$GQ16f2O1f1f0!%A++3PDS:uf3f2O2Q!s/$!%A#$:v!#U9&GQ1kQ:u!&x#$!s/%0O2!sh&6f3O1!sA$!#uX'wQ:v!sB&4O1!t$$!sB&g03Pn!,7E%3f0n20!$/6&12!s-%0i2k2b!%:I$ki2l2b!'5M$l!s+$XS:xQ!uR4:wpB112k!s+$l!s+$XS:yf0Q1<Q5NQ1NQ5MO1S:z!%tV&M!v|%!uM$!sK%!uO$Q1<Q:zO2O3d!%fw%SS:{f6f5f4f3f2Q6\Q:UQ:S!s+$!#IM&!#Oe$F!#Oe/|f0O3i2m1!u-%mf1Q:bf0O6ON!%_[-g03QRS:}Q:|g03R]S:~Q:oO1S;0!wi%FQ2!wG$21Q!,/g$3SgS;1g03U5Q70g03VCO2S;2Q;0!#Wx$8O3S;!wa%!%]b,!'to5!tM%WLS;4!$3:%DQ:|Q:oO4!%aB:F!#@u%!'vN4NQ6D!u;%XVS;5!u;&6O2O1g03Y^S;7Q:|!sb$g03ZkS;8!sJ&9O3!%_x%O!%_C/!%bz/:}!w+&G!w+/;:Q!vF0!um5I!um8Q!uh+EQ;:!uh@G!uh&E!uh9;:Q!u[%Q;7Q;:!sy&!uI9!%eCFH!t=&!'HG$S;;!t@-!%cE$!'HaK3!'Ha%S;<!uu/O!%cH3!w#1I!w#0=!w#CK!t3'>!w&<GQ;=!w&@I!uk&G!uk&?!w,5=!w,/=!s|&!w,3!u>0J!u>0@Q;0f1!u>51H!#5E$S;A!uG&L!s5%B!yK>HQ;@!uG@J!uG&!'z^$S;C!uG+1!uG'@!uG/@!s|&!uG1!yFGL!t8&!'Ls$S;D!yF4!'M5K3N!up%E!up1!yF4!w$+L!w$0FQ;0f3!w$86!t#%G!t6&O!}JBK!t-&M!t-0H!w8@!#N>&K!}]14!w5'H!w5/!zw%!w55!u/47!u/%I!u/&P!s5%J!u2>L!u2&N!u20K!u2@N!u2&L!x2&L!u5+5!u5'K!u5/K!sS%!u50!yBGP!t6&N!t6&M!yB4N!yBLR!v%%N!yBB!vn29!s\%OQ!s_3!vb0O!vb&Q!vb0P!vb@Q!uR&O!xn18!v_'P!v_/!ub$O!v_3!tP-P!tP&R!tP0Q!tP@R!tP&P!v|&R!tS+9!tS'Q!tS/Q!sS%!tS-!x2GT!t4&!'6U$S;S!x24!'6oK3!'6oF!v1+R!v1&T!v10T!v1@U!t{&S!w[1<Q!%P?-U!sw0U!vA/U!sc%!vA0!t89V!t8&T!v5&V!t;+=Q1N!#Y|$;W!sH,O4S;Xf!#w0$2!s{0!sa3!tv+V!tv0YQ:f!tv+Y!t#%26Q:!,;z%!t{@W!t{&!'|#$S;Z!t@+>Q!ts%!'|A&!wa%ef0O1Q;XQ:xQ!#FS'PQ;W!#FK&O!#FK2P!#FK';W!#FK0;[!}D'I!sP$OQ1Lg03\4!s4%O2dO3Q;WO3S;\Q6\Q1=Q;W!sV$!uB9Y!uB&W!uB&]!uB+@f0!s?,O4i2n1b!w6$nf1Q5P!%zC$!s{9X!s{&!'31$S;^!s{+?!{K&!'3K&g03\WS;_!|FDZ!sy&X!sy&`!|F4X!|FL\!|FAf@Q6h!yj1!v4-!t<&W!t</!#5u&@Q1{O2S;aQ1|O3S;b!sD3MO2S;c!,S3$;d!tl01HfB!#6\$e!tu&[!tu5S;fO2S;g!~9$6hQ;bQ;gg03]1S;h!xZ$a!{Z0Y!{Z-g03]OQ:g!tr&i!{d$1|f<Q1{O1S;j!zL$=Q1|O2S;kO6Q;b!yX&1|!s+$GQ1=f0!uR$!xw%Q;kQ!,Hn${O2f0O6S;li2o1!$Yo$o!tp$dQ;f!sm'!uM$Y!,S;%!sw-S!sw'S;mp!#6T$cf8Q1MQ3~!#MO$Q1MQ27!wl%S;nO6!vZ%f:f1g03^Yf1Q27Q27Q41f0O5O2i2p2Hr!s|$p!s+$0S;o!$uV&i2q3Hms!tt$!$d7$Si2r4__r!#zP$!s^%qi2s4Hinv!s4$sf1f0O2n211100001012!#RX%!sF$Si2t3Hf!sa%t!sSEu2H!,V^$u!sRC!zT&!sL&0!sL-122000i2v1e!u-$vi2w5Hacc!uQ%wi2x4Hac!uK%xi2y4Hsok!s4$yi2z3Hfb!s3$zi2{3Hv!s3%{i2|5Hpin!sk%|i2}4Hsc!#vf$}i2~4Hsc!#y:$~i303C48pB2130i311EpB0131f0O1!&4=28!&4=;8!&4=+!sZ29!sZ<9!sZ&!#<bF>!#3B%!,Vm3!~%%<!#3?K!+TuF!ts/:!u50!&2n-;!&2n'!%lu-=!&1[+X!{y&?S;pf=!sl'!&286<!s['S;q!&2;0o!$-H+3!%m3&!%kD&=Q6uO3S;rQ!&,u&!%k/,!&+[:!,fO'!s%M!,gn?O1S;s!s,%tO1S;uO4S;vQ!&,a,Q!&,\1!uI&1S;wO4S;x!#^}'3S;yO3S;zO3S;{O3S;|p!&ol$!wV$6zQ!%g]%!&,W2=!s<$4O4eS;}!vD&;rQ6;Q;{Q!&,U'=!$'W+fV!%a9;^O!%MJ0!&%@'6NQ!%~t'bO!%NX/Q!%{gB>!$$L+7[!%{T9!%{J+Q!%{E+7[!%{E-O!%sC6!us%;!us$~!us-<Q;z!%{?/!%lQ%!#wc$<0Q<0!vc6<O4eS<1!sn,;vQ;yQ!%{='=!$/5%!x4&Q;tf0!$/:&]!s<+6`!zp$8!v2N!%v-6S<2!v07;u!v'A;v!%vH+;rQ!yx,!$1$f5KQ!%zC0!$1$=!v+&1r!$1$4n!wX&;wO2Q<0!u;6xO4eQ!%wZ$;rO2S<3!%w]+!%v#+!sR$!%vZ';|O3O4S<4eQ<4Q!%wS1>Q7[O3S<5!sV&;x!s/'vQ!%w,%<6!%w,0>Q7[Q<6O4S<7eQ<7Q!%w$1A!#AE$<8!%w$7A!%w$$<9!%w$$<:!sG6aO2S<;!%w$-<<!sM6eO2S<=!%w$$<>!sG6jO2S<?!%w$2<@!%lt$<AO2S<BO2S<C!%w$$8Q6hQ<:Q<Cp+034!s4$<Q<Bp+030!s4$>Q<Ap+02l!s4$@!%w$%k!%w$9<!#RD&7lQ!%ve4<9!sD-!%v]3!uv$!sD'!%v]3<=!sD-!%vM3!uj$!sD'1!sD&!%vJ/<DeQ<DeQ6|Q7l!vL%70O3S<EeS<FQ<EQ6hQ75Q!%p-9Q!$yz6Q7DQ7GQ!$wD3!%l:9Q7RQ!%eB6Dp+01E!%eB6Q7TQ!%b32eO3!t=6!%b3LF!#8$1!t7&VQ!%_^2mO!%_^aM!t89XQ!%]/6M!uM4!%]/8Q7ZQ7o!%\o$<G!$Fu$<G!%\F:o!%\o$<H!sO&H!sO=60O2S<I!sO&I!%\o:o!%\o$<!%Ry%<J!%\o5<KeQ<KeQ7aQ7oQ7hO2S<LeS<MQ<LQ7jQ7kQ:N!%Zt$<NeS<OQ<N!v{$!%Yh&B!#Lc%D!#U?-<PQ7tO4S<QQ!%Z<-BQ<PQ7zO4S<R!%YX'81Q83Q84Q85Q87Q8:Q8=Q8?Q8@Q8AQ8BQ8CQ8DQ8EQ8FQ8GQ8HQ8JQ8OQ!%L46j!zY0B!s+$C!s+$D!s+$E!s+$!$Gr$G!s+$!%0+$IQ8TQ8XQ8ZQ8\Q8^Q8_Q8aQ8bQ8dQ!%Gj0Q8hQ!%G3&Q8{Q91f0Q92Q!%2NCHfnfop+01Np+01O!%2N0!s+$!%2H%!s+$!$G@B!%&73<P!%2+$<S!%2+0<S!%2+/Q95!wL$!%2#+Q97!%&%+!wi$!%1T&!s1%!%%s3<QeQ6hQ!x2$!x0$IQ!%1@&Q9<Q!%/<1c!|i89?Q!%+k1!%n@4!uW67O2S<T!%+h0<T!%+h3<P!%+h0C!uW3D!uW,!%+L5<R!%+L&Q!%+G'!s^%GO4S<UeS<VQ<U!$Je&!%'c?!$FV>;@f!%'K1!%'<6!%'2=<W!$FR$!$L0'Q9TQ!%%:09XQ9YQ9ZQ9[Q9\Q9`Q9aQ9bQ9cQ9eQ9fQ9gQ9hQ!$|?19jQ9lQ9mQ9nQ9oQ9pQ9qQ9rQ9sQ!$yh19uQ9wQ9xQ9yQ9zQ9{Q9|Q9}Q9~Q!$w90Q:2Q:3Q:4Q:5Q:6Q!$uy&Q:FQ:Lf0Q!$S#VWfYf[p+01_!$S#6!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#T+$c!sJ-d!s+$!#U1$!+9-$g!s+$!+4M$i!sz-!$R#qE!#6@/X!$R#;<YeQ!s&'!z@%<W!$R#%!$M]@<X!$M]6<ZeQ!s&'!$M]$<W!$M]$!$'1+<X!$C4$<[eS<\Q<[Q!$M:&Q:W!$002!$DQ1!$D}2;uO2Q!$DZ%<]Q:aO7S<^!t-&_dQ<_Q!$D76<]!$D7/G!$D78EQ1yQ:eQ:fQ:g!#h%&Q:[Q:jQ:kQ!$4%0!$3v1;uO4Q!$3K%<`Q<6!us&3~Q!$363!sF$O4S<a!#gk$:qQ!$314!uT$!$31,<a!$31$Q!$/BD9L!&Jc'mS<bf1Q<^!$/,4Q:}Q9LQ:~Q<`O1S<c!$-{7Q;1Q;2Q<cO!$-g'<dQ!$$m0Q!#q~-FQ9LQ<`!#kQ1!$&3/!#F@$9LQ;5!tJ&e!#lF&9L!sj%;8!s@&fO!$-$H;=Q!u80<dQ!$%UB!ts5!$%;7!tk,!$%;&!tc:!#]n;!$#r,!#]W&!+{lF!$%F2!uw1S<g!$+w4K!~d0h!v141!#^[0!,}E%S<i!vH<IQ<h!vH5!#`8,K!|K&!,~`$S<j!vb4<h!vb-<h!s|&!vb3!x6'FQ<c!$+d,!u'+;AQ;EO3S<k!tz<J!sd$!xD4!$&~+!$+8'F!xD/F!sb%!t`2!x<=L!x<4L!x<GJ!x<Al!$'m$;KQ<c!$'Z,!uv,!$'Q&!+u0%S<m!v#<M!x}&O!x}0n!x6@O!x6&!+va$S<o!u\+!$'W&<n!x6/n!sS%!vT4!u+2IQ;NO3S<p!t{<N!t{&P!t{0q!x76!$%s+!$''&<q!ta/q!su%!ta0!x5=R!x54P!#g|KTf!wz$r!xAAs!$&l$!v',OQ<rO3S<t!v'<Q!v'&S!v'0u!x$@S!x$&!+yo$S<v!uO+!#WK&<u!vE/!t7&!vE2!tS-RQ;T!wE6!$%-+!$&<'T!|V/T!sb%!s~-!wC=V!wC4T!wCLX!#lABS<w!$%}-TQ;Y!uE6!#~A+!$%S0W!wA0x!vX/!$&@%!uX0!sy/!#{{+=!$#<%!#{{&S<y!$%18!sY/!tT/X!tT0z!$%1,<z!t#%!$%1?!#{E,!$$o&!#{E&!$$o-<yQ;[Q!$#]H[!y}&!+}-$S<{!t0+!$#]%!+}G&!u]$!$#X9!#~C,?!#~C2!$#9E\!tR&!+%53!sq%!+%5K3^!$#6R!ue/!t<&!,$/-!#~v$!#~^1!#~U'!,$/5S<|O2S<}!#~U,<}Q!#~P7[!xy-Q!#~C'Q;jQ!#~1&;lpB!#}T,<|!#}T/[!#}T$!#}>$RQ;cQ;nO6Q!#|J+!sc$!#|C%!s+$rS<~!v#$q!s+$s!#{5Gt!sLH!#|%c!to$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!t0$!#{0%1!#xB2p!#x=5!#wn$p!#wi,!#wV2p!yL$3!#q>,!#wAO2Q!#vK%=0O1S=1O4S=2!#vK>pO1S=3O4S=!&dH,S=5O3S=6O3S=7O3S=8Q!#un1=7Q!#s31=6Q!#rU-=2Q=5!#rU5pQ=0!#rP/p!#rK8!#qp8=!#tuA=2!#qp/!uJ,!#qpgI!#qpLp!#qk?=3!#qk9=4O4eQ!#q`F=8O!w|$9eQ=9!#q`%!#qP'=!yJ'=2!#qP&=:!#qP5=:O4S=;eQ=;Q!#l9$!#e@$!#e-$!#\D$!#Sgb=1!#Sg+=<!#Sg$==!#Sg$=>dQ=>!#Sg7=<!#Sg~Q9OQ=1!#Sg+=?Q=:!#7?%!#Sg6!sF$O4S=@!#Sg=!uT$!#Sg,=@!#Sg?<bf1Q==!#SN>=?O1S=A!#SN>=AO!#SN'=B!#SNC=?O!#SNI!tJ%C!#SN5!s@%D!#SNL!u80=B!#SNC!ts5!#SN7!tk,!#SN&!tc:Q!#R80<h!t`4!#QfB!t`4!#QL8!t`,!#QL&!t`4!v4'FQ=A!#QL,=BQ!#Q>B!v45!#Q>7!v4-!#Q>%!tR2Q!#P$,=A!#P$,=BQ!#Oi?<n!u~6!#O<7!u~-!#O<%!tR3!t@,!#O-><q!ul6!#Ns7!t@-!#Ns%!t@0Q!#MQ&=BQ!#MC?<u!uZ6!#Ln7!t@-!sb&!t@1!#Ln3!u@5!#Ln7!x--!#Ln%!s~-Q!#KO5!s~5!#KO4<x!t~/!#K<%!s~0!#B}~!#B}~!#B}I!$mz'102!t1$!s'$!tP%!sF?213!$f1G:!'~&,38!#Jk21z!s=,!#JkF<!#QGBei323A56!to$2i333A1!s3%3i343A15!s3$4i353A0!s@%5i363A0!s@%6i373A!&FL$37i383Z!sg&8i393Z9!s3%9!vf%i3:3C4!v,%:i3;3C!sS&;i3<3_H!tf$3<i3=3SST!s3$=!x@7!xf/i3>3SPB!sS$>!sSE?3_H1!sS$?!sSE@3_H!xk%@!sSEA2_H!sR$A!sREB3SS!zp$3B!sSEC3RTC!sS$C!sS?2!sS$D4B47p!vs$Di3E4B47!{C$3Ei3F4B47S!s4$Fi3G3_H3!s}$Gi3H3AS6!s3$H!t2+0!t_;I3AS5!sS$I!sSC!sL$<!sLH!wVD!wOKJ3AS!xQ%J!syHA!vtEK3HFK!vW$Ki3L3HHI!s3$Li3M3Hfl!s3$Mi3N3HKF!s3$Ni3O3HIN!t/$Oi3P4HOU!{8%P!w#EQ5Hstrm!sU$Q!ugER3H!{g&R!sSES3HHD!sS$S!sSET3HPV!sS$T!sSEU2HW!sR$U!sREV2H!wC%V!sREW3Hsp!sS$W!wpEX3_H!zZ%Xi3Y3_H4!s3$Y!zAHG!{5ii3Z2Zs!sR$Z!{a~!{a4!sL$!{4D!u`%i3[2MP!s2$[!wIE\2M!s^%\!tRH<!sLH!ul~!ul1!u:%]3Hsc!sS$]!sS'1!y]<^3HS!#5s$^i3_3HRZ!s3$_!xiE`2H!}B%`!t4+0!t4;a2Hw!sR$ai3b2F!zi%bi3c3P1!#4p$ci3d3P1!#;_$d!tLEe3P19!sS$e!v0Ef3P2!t5%f!v0?!sS%g2P!tT%g!t#Eh3HAF!sS$hi3i3HDI!s3$ii3j1X!s1$ji3k1!#57$ki3l2m!tV%li3m4reg!|K%mo").
Qed.

(** * One put_byte as the walk makes it: pending := pending + 1 at S + 40, then the byte at PB + pending *)
Lemma pending_putT : forall Y c, ds_pending (put_byte Y c) = ds_pending Y + 1.
Proof using . intros [] c. reflexivity. Qed.

Lemma DI_pbyteT : forall m1 m Y (a c v : Z), DI m1 m Y -> v = ds_pending Y + 1 -> a = PB + ds_pending Y ->
  0 <= ds_pending Y < PBL ->
  DI m1 (wbytes (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (zw a) (Z_to_le_bytes 1 c)) (put_byte Y c).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m1 m Y a c v HDI -> Ea Hp.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m Y (ds_pending Y + 1) (S + 40) HDI eq_refl) as D1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_pb _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ a (ds_pending Y) c c D1 Ea Hp eq_refl) as D2.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_eqst; [exact D2|]. destruct Y; reflexivity.
Qed.

Lemma AF_pbyteT : forall m st (a v c : Z), AF m -> PB <= a -> a + 1 <= PB + PBL ->
  Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  AF (wbytes (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (zw a) (Z_to_le_bytes 1 c)).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m st a v c HAF Ha0 Ha1 Hle.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & _).
  assert (H1 : AF (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v))).
  { apply (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA st m (S + 40) (Z_to_le_bytes 8 v) HAF);
      rewrite ?length_Z_to_le_bytes; [lia | cbn; lia | | exact Hle].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo. apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE; cbn; lia. }
  apply (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA st _ a (Z_to_le_bytes 1 c) H1);
    rewrite ?length_Z_to_le_bytes; [lia | cbn; lia | | exact Hle].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo. do 5 apply sub_franges_later; apply sub_franges_here; cbn; lia.
Qed.

(* deflate()'s frame and spill cells across one put_byte (both stores lie outside [SP, sp)) *)
Lemma frame_pbyteT : forall (m : word -> option byte) (a v c : Z) (regs0 : bvmap 5 word),
  PB <= a -> a + 1 <= PB + PBL -> FRMSD sp m regs0 -> SPLD S p flush sp m ->
  FRMSD sp (wbytes (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (zw a) (Z_to_le_bytes 1 c)) regs0
  /\ SPLD S p flush sp (wbytes (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (zw a) (Z_to_le_bytes 1 c)).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m a v c regs0 Ha0 Ha1 HFR HSPL.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold DEFL_FR6a in HFK, HKF.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  assert (Hag : agree_out [(S + 40, 8); (a, 1)] m
                  (wbytes (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (zw a) (Z_to_le_bytes 1 c))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
        [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]
      | lia | lia | apply sub_franges_later; apply sub_franges_here; lia ]. }
  unfold FRMSD, SPLD, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split; repeat split;
    (eapply cell_agree_out;
       [exact Hag | intros x Hx Hin; cbn [in_franges] in Hin; cbn in Hx; lia | lia | lia | eassumption]).
Qed.

(* the registers at the flush_pending call: a0 = strm, ra = +0x2c7c, s7 / s2 = wrap's shadow byte / wrap's address
   (the both code makes them at l.102090-       and reads them again behind flush_pending's return) *)
Definition TCALL (R regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c7c)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 48) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 48)
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 5; 6; 10; 11; 12; 13; 14; 15; 16; 17; 18; 20; 22; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).

(** * putShortMSB at the kit's DI level (the both code calls it; DflA6a_D's call_taA with the contract changed) *)
Lemma psm_keepsT : forall X b,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head X
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize X.
Proof using . intros X b. unfold putShortMSB, put_byte. cbv zeta. destruct X; repeat split; reflexivity. Qed.

Lemma pending_psmT : forall Y b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB Y b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + 2.
Proof using . intros Y b. unfold putShortMSB. cbv zeta. rewrite !pending_putT. lia. Qed.

Lemma call_psmT : forall regs m1 m X (ra' : word) (spc b : Z),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X + 2 <= PBL -> 0 <= b < 2 ^ 16 ->
  sp - K + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.FB_FRAME6a <= spc <= sp - FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_putShortMSB) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.putShortMSB X b) /\ AF m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.PutShortMsbB6a.PSM_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.Fbits6a S p ds spc) m m'.
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses *)
  ltac2:(KReplay.run1z (kr_t_DflA6a_H ()) [] "#6+mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8!sM%>O1S1?pB1000S1@Q1@g003n!sT%ASS1AQ1Ag005TS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Cf5f4f3O<g008JS1D!sY>Q1Cf5O8g03_jf4O1g00B1S1Eg00DIS1Fg020gS1Gf6O1O2Q1Eg01>AS1HQ1Gf7!sV$=fS1I!v1/JO2g00TKS!t`$ThS1L!tC$O1Q1IQ!vP%MO2S1N!sO$;GS1OQ1EQ1Ff5O2S1Pg01>^S1Qf5g01=dS1RQ1J!sb$9O1S1SO2S1TO2O2Q!s_&Hg00?jS1U!uN+O2S1Vg03a0S1WO2f7!u3$f7Q!sJ&Q1CO2S1XO2!tR%bS1Y!wB%<<S1Zf=g00=CS1[Q15Q!uU&!y,$\O1S1]g00>DS1^g03\4S1_!sL$]O2dO3!sv$>`S1`p,1SO1O3Q!t%$Q1Zf>Q!sw,1!sw&aO1S1bQ1^Q!sm&b!sm&Q1`f8!sf1?!sf-3O1!s[-!s7%!s`&f;!s[/@!s['J!sV-J!t3-;O1O3f:Q!y~LQ1Cf@f?f>O<Q1Og00QlS1cg00FOS1d!vM'!s%21!s/-!s%5!sA+!yZ&eO1S1fO1S1gO1!s$/S1h!s71!s;%i!tD:!s{%hO1S1j!s\5k!tz=!sT6lg00S3!v6>O6S1m!v\1Q1Nf@f?O;!vG%VMS1n!w+NAf@g00WeS1of?!||$YES1p!s2&ZcS1q!s2&\AS1rf?O1O?!{|$Y!#3E$]_S1sf?O1Q1s!};&O3!sG/_?S1t!sG%t!sG-YQ1AQ1L!s?%!}u'O3O2!|?&DgS1uQ1=!s%$uQ1@!s%$Og00EAS1vQ1dp,3RNGg00GjS1wp,2fxfE!zI$;!w<11!w~:!yJ57O1S1xO1S1y!wd3!wt5zQ1^O3S1{fCg00KiS1|O5Q!tX'1fAf0Q1|O5O4!v,$!{bODf0g03bNS1}fBf?O2!{n$Q!#6gC0O8S1~!sQ$6Q15O1S20Q1Yg00N_S21g00O?!t%$cm!w'$QLO3S22!~%,3f1O2S23Q1ZfGf1O2O3!#98$i201rpB1120g00g:S24g03eRS25!tb-dsf@O4fCf0!x8'O2i212m'pB0121O2i221R!s3$2O2f0Q1cQ1dQ1iQ1kQ1lQ!{D7BfA!{D$Q!{?PDfCQ1ofBO1Q1p!s,%q!s,%rfB!{'0Q1s!s?%!z~6Q1t!sB%!zy7B!zy7!twTEfDQ1ofC!tw%!s,$q!s,%rfC!tw4C!tw>C!tw;C!tw5Q!|k7Q!|f-!{/+IQ1{fGQ!{C2E!{C]Hf0Q1}fFfC!{>+!zq$20Q!zI+!z@%K!z@/!z;%Q24Q!z13DO4fG!z1/!z''!y~/!wYOGfFQ1ofE!wY%!s,$q!s,%rfE!wY4F!wY>F!wY;F!wY7!s{-G!s{>G!s{;G!s{3!xTMMQ1{fK!xT3I!xT]L!xT%JfG!xTCO!xTIHO4fK!xTC!v]'I!v]>J!v];J!v]5!s]-K!s];K!s]1!w:MQQ1{fO!w:3M!w:]P!w:%NfK!w:CS!w:ILO4fO!w:ItfM!v?;N!v?1g00`bS26!#8GCPfOf=!#D0&amS27!sY/fP!sR'fOO8!sK%c>S28Q1d!sB%fO!vb$g00dNS29fOO1!s5%ekS2:!sM'p!sM&Q24!tT+fP!yJ$g00hGS2;!su%g00iQS2<O3S2=!sW$;fPg00j_S2>p,1pO1Q1NO3S2?!#I_$l2S2@!u}$?!s}&0O1g00lKS2AQ1>O1S2BO3O1S2CQ!sP'fRf1O1Q!s?'D!#<m&31x!wn$!wQ+O!#9e'!v62Q!v6+P!v6$Q!v1%!s=$fP!ub&9fP!v+$Q!v#%Q!sV&!v#4Q!|K%2;!sf%Q!uu%E!s:'Q!up2F!yy$!uD-S!uD0G!z/-!u?0!|CMVQ1{fT!|C3R!|C]U!|C%SfP!|CCX!|CIQO4fT!|CB!wy2S!wy+R!wy/T!wy$S!wy+S!wy/T!sV$S!wy5T!wy+T!wy-H!s:'!wy3I!wy3V!wy0J!wy=!tu'U!tu$T!tu+T!tu/U!tu$T!tu5U!tu+U!tu-K!s:'!tu3L!tu3W!tu0M!tu9!ynMZQ1{fX!yn3V!yn]Y!yn%WfT!ynC\!ynIUO4fX!ynC!wW$W!wW$V!wW+W!wW/X!wW$W!wW5X!wW+X!wW+!s7'!wT3N!wT3Z!wT0O!wT;!t]$X!t]/Y!t]$X!t]5Y!tL+Y!t]3Y!t]3P!t]3[!t]0Q!t]7!y1M^Q1{f\!y13Z!y1]]!y1%[fX!y1C`!y1IYO4f\!y1C9fZ!w?/\!w?$[!w?5\!w-+\!w?3\!w?1!w<3^!w<0R!w<9!tN']!tN$\!tN5]!t=+]!tN3]!tNA_!tN-!tK5!x_MbQ1{f`!x_3^!x_]a!x_%_f\!x_Cd!x_I]O4f`!x_C!w,$_!w,$^!w,5`!vt+`!w,3`!w,Ab!w,B!t61a!s}+a!t63a!t6Ac!t6>!x;MfQ1{fd!x;3b!x;]e!x;%cf`!x;Ch!x;IaO4fd!x;C!vp-c!v_+d!vp3d!vpAf!vp@!sh$e!sy3e!syAg!sy<!wiMjQ1{fh!wi3f!wi]i!wi%gfd!wiCl!wiIeO4fh!wiC;fg!v[3h!v[Aj!v[>!sf$i!sfAk!sf:!wAMnQ1{fl!wA3j!wA]m!wA%kfh!wACp!wAIiO4fl!wAEk!vHAn!vH:fV!#[aPnfmQ1oflO1Q1p!s,%q!s,%rfl!#[a%g00lmS2SQ1dfng00n6S2T!tj'!#pV$g00oDS2Ug00ocS2VO1g010BS2WQ1AQ1ofmO1O2g011ZS2X!s:/O7!vl$!t''132S2Y!t''JQ2U!s%$VO1O1S2ZQ!sw&p!sc%Q!sr&p!sr94>S2[!sr-!se+q!se1q!se-g015JS2\!uc'@GS2]!sj%!va&1SQ1r!sX$6!sV%6[S2^!sV$!sH$!sD'4!sD%7jS2_!sA23!sA%9MS2`!wsNofn!sh'<g01:iS2a!sL$!vl&!v#&!uG&!sQ'5!z#'!#9^PsQ1{fq!|X3o!|X]r!|X%pfm!|XCu!|XInO4fq!|XC!x{$pQ!zo3!yl'!y$'ofo!y$/!s5&!yg/qQ!zV0!zI-p!zI1p!s`6!zD:!s`0q!s`0\!s`&!z:7p!z:&Q!z5%q!yr+p!z5&Q2_!s<2!#7g$!z'Orfq!sc'<Q!y~-!u=$!u\$!u%&!sL'!y~2!ut'r!vV<q!vV1q!vV3r!vV<!s`0q!s`0\!s`&!vV7q!vV1r!v@+q!vV-!s<1!vVUsfr!sc'!vV0q!vV%!s,$!u%$!sL'5!}TWwQ1{fu!}T3s!}T]v!}T%tfq!}TCy!}TIrO4fu!}THt!y8<s!y81s!y83u!y8<t!y81t!y83u!y89t!y81u!xz+t!y8-!s<1!y8Uvfu!sc'!y80t!y8%!s,$!u%$!sL'5!|f7v!ur<u!ur1u!ur3v!ur9u!ur1v!u\+u!ur-!s<1!urUwfv!sc'!ur0u!ur%!s,$!u%$!sL'5!|&U{Q1{fy!|&3w!|&]z!|&%xfu!|&C}!$#V$b!|,EvO4fy!|,Hx!xW<w!xW1w!xW3y!xW9x!xW1y!xA+x!xW-!s<1!xWUzfy!sc'!xW0x!xW%!s,$q!s,%!sL%5!{I0!u6$z!u69y!u61z!tx+y!u6-!s<1!u6U{fz!sc'!u60y!u6%!s,$q!s,%!sL%5!zeRp+01@Q1{f}!zh3{!zh]~!zh%|fy!zhBp+01B!#7oHzO4f}!zhC!wv$|!wv9{!wv1}!w`+|!wv-!s<1!wvU~f}!sc'!wv0|!wv%!s,$q!s,%!sL%5!z+-!tf$~!tP+}!tf-!s<1!tfT!xT$f~!sf'!ti0}!ti%!s,$q!s,%!sL%5!y_TDQ1{!xA$!yb2!tM%!ye[p+01C!yh$p+01Af}!ykFF!ykI~O4!zA%!ynB^Q1d!tK$!wM'!uH$!wf,!sk$!sB/A!wl[C!v^&!sl+!wr/!s:&Q1p!s0+q!s0+!sX+5!yg+!tf$C!tf/B!tf[D!sq$!sl-!tf3B!tf+B!tf+B!tf+B!tf%!ydPH!yd&F!yd6D!yd`G!yd+E!tk%!ygEJ!ygH!vC$!yj%F!yjC!wc$E!wc/D!wc[G!vE&!sl$E!wc6E!wc+E!wc+E!wc+E!wc'!tHUH!tM$!sn&F!tH6F!tH+F!tH+F!tH+FO1O5!y'PL!y'&J!y'6H!y'`K!y'+I!ti%!y'EN!y'LG!y'%J!y'C!wERJ!t}$!vk&H!wE$1Og03g0S2c!sG$O1Q1O!s{&!s6+Q24g03hNS2d!t2A!t$&IO1O8!vB$!sj%!#e^%!wN&Vp,1K!#aR3p+01L!#o9@!y@1J!y@+J!y@+J!y@+J!y@TP!y@&N!y@6L!y@`O!y@+!vr&!y@ER!y@LK!y@%N!y@?!sm%f0Q!xS%L!xS2M!xS'Q!xNJL!xN'N!se%!xN-M!xN?O!#taB!tb,N!tbSM!tb'O!se%!tb-N!tb?P!#qC>!z01N!z0+N!z0+N!z0+N!z0TT!z0&R!z06P!z0`S!z0+Q!ti%!z0EV!z0LO!z0%R!z0G!x?,P!x?SP!x?'R!u>$!x?/Q!x??S!#v\B!tPLQ!tP'S!tU$!tP/R!tP?T!#sV<!yg1R!yg+R!yg+R!yg+R!ygTX!yg&V!yg6T!yg`W!yg+U!ti%!ygEZ!ygLS!yg%V!#4qH!x,LS!x,'!u%$T!x,/U!x,?W!#x]A!w$&!sg=X!#x^:!xl1V!xl+V!xl+V!xl+V!xlT\!xl&Z!xl6X!xl`[!xl+Y!ti%!xlE^!xlLW!xl%Z!xlI!wD$X!wD?[!wDIY!wD+Y!wD+Y!wD+YO1O5f0!sZ2Z!sZ+Z!sZ+Z!sZ+Z!wx%!$P{&!#qY&!tb$O1O2Q1KQ1J!$R/,2S2e!zT%!sX0p!sX-!sR+!sM5q!sM-t!sM2g03igS2fg01EUS2g!tp&[O!v9$!s5$!sW&1S2h!t'/1Hg01@FS2ig01@fS2jQ1Ag01AFS2k!sm/O2O1S2lg01BgS2m!sA/S2nO2Q1HQ2iQ!sf$Q!sa%!tA'O2S2oO1S2pQ!s_%!tZ,qO2S2r!t_&EQ1FQ!sr%EQ2pQ2l!y6'O!#VhRa!|&&_!|&6]!|&``!|&+^!uw%!|&Ec!|&L\!|&%_!#I}A!z/5]!#e:$!yu<^!yuI^!yu9Q2fQ!yk+^!yk%!y\2!xj3!sO'!yM%sQ!yH+!s<$S2tO2Q!xg2t!xg,s!xg1!uH7_!uHI_!uHF_!uHK_!uH,u!uH,!s<$S2v!uH5v!uH,u!{/Ze!{/&c!{/6a!{/`d!{/+b!u<%!{/Eg!{/L`!{/%c!{/O!xE$a!xEIb!xEFb!xEKb!xE,w!xE,!s<$S2x!xE5x!xE,w!ze>!tw$c!twFc!twKc!tw,y!tw,!s<$S2z!tw5z!tw,y!z<Xi!z<&g!z<6e!z<`h!z<+f!u:%!z<Ek!z<Ld!z<%g!z<O!wt$e!wtFf!wtKf!wt,{!wt,!s<$S2|!wt5|!wt,{!yk2!tN/g!tNKg!tN,}!tN,!s<$S2~!tN5~!tN,}!yBVm!yB&k!yB6i!yB`l!yB+j!u8%!yBEo!yBLh!yB%k!yBE!wK/i!wKKj!wK+30!wK,!s<$S31!wK4!s9$!wK%30!#3^2!t/8k!t/,2!t/,!s<$S33!t/53!t/,!xRT21!xR&o!xR6m!xR_20!xR+n!u6%!xRD23!xRLl!xR%o!~nH!w+8m!w+'!w%,!s9&!|T3!sE'n!sE&!|`&!sx4!sF&!s&$2!sf6o!sfBo!sf,!x1P5!x1%23!x1521!x1`4!x1'22!to%!x1E7!x1K20!x1$23!x1C!vc021!vcA22!vc,g01<!ugD5flushp,2ra!ut0,2HH!uc&OQ1Ep,1K!sF$!tI$!s0$Q!%?S+!%:A1!%:8$34!tY$1S35O1S36O2S37O2S38O2S39!t%+Q1Fp,1SO2S3:!s5$Hp,1S!%9f31!s+1aO1S3;O1S3<!t5%!s$,S3=O2S3>Q!t=%?O2S3@!t='Q!vl$!$E'%!vf%1H!$E<+2eO2S3A!sa$O2S3B!tu/!$;5'!s^,Y!s^0C!s^+D!s^1[!s^3!$2w'!#SW$!#=5'2S3EO2S3F!sp+G!sp1>!sp3!$P{,2S3H!uk&IO2S3J!sa1]!sa3!s7&!w13!x#%S3K!vm'LO2S3M!t`+N!s}/g01?:S3O!yj$!t'-!s8+Q2rO2S3P!se+Q!sb/DJS3R!sb-Q!sb$!s8'!#@X%2hO2S3!y8$T!sm+UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\!#45$39Q3\!#3XO:!#3X%8!#3X56!#3X_9!#3X'7p+024!#3XE<!#3XK5!#3X$8!#3XA!v-&OQ3@Q3[!v7P>!v7&<!v76:!v7`=!v7+;!u:$!v7F@!v7L9!v7%<!v7C!v-%OQ3BQ3Z!v7PB!v7&@!v76>!v7`A!v7+?!u:$!v7FD!v7L=!v7%@!v7C!v-%OQ3DQ3Y!v7PF!v7&D!v76B!v7`E!v7+!s5$@!v7FH!v7LA!v7%D!v7C!v-%OQ3GQ3X!v7PJ!v7&H!v76F!v7`I!v7+G!u:$!v7FL!v7LE!v7%H!v7C!v-%OQ3JQ3W!v7PN!v7&L!v76J!v7`M!v7+K!u:$!v7FP!v7LI!v7%L!v7C!v-%OQ3NQ3V!v7PR!v7&P!v76N!v7`Q!v7+O!u:$!v7FT!v7LM!v7%P!v7C!v-%OQ3QQ3U!v7PV!v7&T!v76R!v7`U!v7+S!u:$!v7FX!v7LQ!v7%!%6aB!v-$g01N!#IB^A!u-$g01OeS3]!#t'&2S3^!w9$]p,1Sg01Q=S3_O2S3`!s=%!#G?2a!s='!#Fv0b!s='!#FU&!#FC$c!s='!#Ez0d!s='!#EV%g01RGS3!sp$fQ3]!#Dj3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3m!#Cl%^Q3m!yMP[!yM&Y!yM6W!yM`Z!yM+X!y\$!yMF]!yMLV!yM%Y!yMC!v-%OQ3`Q3l!v7P_!v7&]!v76[!v7`^!v7+\!u:$!v7Fa!v7LZ!v7%]!v7C!v-%OQ3aQ3k!v7Pc!v7&a!v76_!v7`b!v7+`!u:$!v7Fe!v7L^!v7%a!v7C!v-%OQ3bQ3j!v7Pg!v7&e!v76c!v7`f!v7+d!u:$!v7Fi!v7Lb!v7%e!v7C!v-%OQ3cQ3i!v7Pk!v7&i!v76g!v7`j!v7+h!u:$!v7Fm!v7Lf!v7%i!v7C!v-%OQ3dQ3h!v7Po!v7&m!v76k!v7`n!v7+l!u:$!v7E31!v7Lj!v7%m!v7C!v-%OQ3fQ3g!v7O33!v7%31!v76o!v7_32!v7'30!u:$!v7F5!v7Ln!v7$31!v7CfQ3gg01G4!#@[]!#bw&EQ1FQ1C!#\b%C!#@a&nO2g01In!#Aec!%}[$KKS3oQ1VO2S3p!#d'7!#bf$qO1S3rO2S3sO2S3tO2g03k;!t;&3HWF!#j4+!%z4&!%\;'!#^9$!%~<+T!v^$!|6%D!xIE5!%\#%1dGS3up+036O!%[j$1eeS3!z$$+036p,1SQ3_!yV%!s=,!#Cm/!sB4Y!sB>!#Cw,!sB4!#C|,!sB4!#bY&3!sz&1A!s%$E!#D&+f1O2S3w!#b,$f2!s5%xQ3PO2S3y!#fG$f2O2S3zg01g9S3{!t,&;f4f3O4!zs%S3|!z|+000i244len'!{2$4i252P!s2%5!vL%hLS3}!tu+1XQ1U!w,&O2S3~!t{$g01icS40!w,,!u5-R!u5/41!s:$xQ3TO2S42Q!t[1!tS%!tM/kFS43!wY53Q1OQ!s?+!%8m0!s?,!#G]/3!#ia%3SO2S44!sK&7!#e2,3S!~7'!}f'!s$5!#4hO;!#4h%9!#4h437!#4h_:!#4h'8p!{T$!#4hD=!#4hJ36!#4h$9!#4hB!|e$8!x^%!{1+9!|`99!|`>9!|`>9!|`>9!|`>9!|`;3wQ3yQ3zQ!|++>!|+045!zO>Q!{q+9Q1XQ!{e&Q!{`%9!{`/41Q42Q!ssA!z@%9!{?;9!{?;9!{?3!{4+:!{4T!vQ-:!x$9:!x$>:!x$>:!x$>:!x$>:!x$M?!x$16!x$H:!x$5:!x$66!x$E:!x$;:!x$;:!x$<;!x$P!#44O?!#44%=!#445;!#44_>!#44'<p!{g$!#44DA!#44K:!#44$=!#44B!yN'<!z}9=!z}>=!z}>=!z}>=!z}>=!z}MB!z}17!z}H=!z}5=!z}67!z}E=!z};=!z};=!z}<>!z}R!vO->!wg>>!wg>>!wg>>!wg>>!wgMC!wg18!wgH>!wg5>!wg68!wgE>!wg;>!wg;>!wg<?!wgN!#3dOC!#3d%A!#3d5?!#3d_B!#3d'@p!{L$!#3dDE!#3dK>!#3d$A!#3dJ@!zd>A!zd>A!zd>A!zd>A!zdMF!zd19!zdHA!zd5A!zd69!zdEA!zd;A!zd;A!zd<B!zdP!vM-B!wI>B!wI>B!wI>B!wIMG!wI1:!wIHB!wI5B!wI6:!wIEB!wI;B!wI;B!wI<C!wIL!#3,OG!#3,%E!#3,5C!#3,_F!#3,'Dp!{+$!#3,DI!#3,KB!#3,$E!#3,JD!zF>E!zF>E!zF>E!zFMJ!zF1;!zFHE!zF5E!zF6;!zFEE!zF;E!zF;E!zF<F!zFN!vK-F!w'>F!w'>F!w'MK!w'1<!w'HF!w'5F!w'6<!w'EF!w';F!w';F!w'<G!w'J!~IPK!~I&I!~I6G!~I`J!~I+Hp!zd$!~IEM!~ILF!~I%I!~IKH!z$>I!z$>I!z$MN!z$1=!z$HI!z$5I!z$6=!z$EI!z$;I!z$;I!z$<J!z$L!vI-J!ve>J!veMO!ve1>!veHJ!ve5J!ve6>!veEJ!ve;J!ve;J!ve<K!veH!}ePO!}e&M!}e6K!}e`N!}e+L!y3$!}eFQ!}eLJ!}e%M!}eKL!yb>M!ybMR!yb1?!ybHM!yb5M!yb6?!ybEM!yb;M!yb;M!yb<N!ybJ!vG-N!vGMS!vG1@!vGHN!vG5N!vG6@!vGEN!vG;N!vG;N!vG<O!vGF!}%PS!}%&Q!}%6O!}%`R!}%+P!xk$!}%FU!}%LN!}%%Q!}%KP!yDMV!yD1A!yDHQ!yD5Q!yD6A!yDEQ!yD;Q!yD;Q!yD<R!yDH!v%=W!v%1B!v%HR!v%5R!v%6B!v%ER!v%;R!v%;R!v%<S!v%D!|EPW!|E&U!|E6S!|E`V!|E+T!xK$!|EFY!|ELR!|E%U!|EB!x~;Y!x~/!x{HU!x{5U!x{5!t2/Z!t2K!xF%U!y:;U!y:;U!y:<V!y:F!uR-V!uR5V!uRA[!uRQV!uR;V!uR;V!uR<W!uRB!{dP!$H'%3!$H'53!$H'_3!$H''3X!wr$!{dF!$H'K3!$H'$3!$H'C!xO'X!xO5Y!xOA^!xOQY!xO;Y!xO;Y!xO<Z!xOBg03lPg03lk!|w'O2S4C!%^_$nD!s;,!s8%oY!s8'g040dg00PLS4Dg042AS4Eg043Kg044UQ1;g045;O2O1g00PlS4FQ4EO1O3!vW$g046O!t%%1g047o!s2&!td%fQO3Q4Cg049N!y4>!zA%p,2HF!$5c%4:mS4G!zY'!'-s:!s%+:!$sL14H!s1,IQ1U!siF!s%%1!$tU,!s2+fO1S4J!t11!s$;Q4IO2O3S4K!xD$!u9+!%Ih%S4L!s>/!#y?&3S4M!sV0!yO0S4N!sC1Y!sC0O!sC1!#V%,3S4P!sC1!z5/S4Q!sC1!#Ay,3S4R!sC0!zV1S4S!wm%<5S4T!uB4U!sa$T!uB9V!sC1!uB1W!sC1!uB1X!sC1!uB1Y!sC1!uB/!s@0!|o21O!|r$!u]+!|s6!sG$T!sG>!{R%S4!}%$[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4g!#9y$4KQ4!$EOP!%J?%3!%J?53!%J?_3!%J?'3^p+03!%J?E3!%J?K3!%J?$3!%J?B!v-&OQ4LQ4f!v7P!%EG%3!%EG53!%EG_3!%EG'3b!u:$!v7F!%EGK3!%EG$3!%EGB!v-&OQ4MQ4e!v7P!%AB%3!%AB53!%AB_3!%AB'3f!u:$!v7F!%ABK3!%AB$3!%ABB!v-&OQ4NQ4d!v7P!%>7%3!%>753!%>7_3!%>7'3j!u:$!v7F!%>7K3!%>7$3!%>7B!v-&OQ4OQ4c!v7O4!%;t%3!%;t53!%;t_4!%;t'3n!u:$!v7E4!%;tK3!%;t$3!%;tB!v-&OQ4PQ4b!v7P!%9z%4!%9z54!%9z_4!%9z'42!u:$!v7F!%9zK4!%9z$4!%9zB!v-&OQ4QQ4a!v7P9!v7&7!v765!v7`8!v7+6!u:$!v7F;!v7L4!v7%7!v7C!v-%OQ4RQ4`!v7P=!v7&;!v769!v7`<!v7+:!u:$!v7F?!v7L8!v7%;!v7C!v-%OQ4SQ4_!v7PA!v7&?!v76=!v7`@!v7+>!u:$!v7FC!v7L<!v7%?!v7C!v-%OQ4UQ4^!v7PE!v7&C!v76A!v7`D!v7+B!u:$!v7FG!v7L@!v7%C!v7C!v-%OQ4VQ4]!v7PI!v7&G!v76E!v7`H!v7+F!u:$!v7FK!v7LD!v7%!'IhB!v-&OQ4WQ4!%@VO4M!v7&K!v76I!v7`L!v7+J!u:$!v7FO!v7LH!v7%!'GKB!v-&OQ4XQ4!%@VO4Q!v7&O!v76M!v7`P!v7+N!u:$!v7FS!v7LL!v7%!'FHB!v-&OQ4YQ4!%@VO4U!v7&S!v76Q!v7`T!v7+R!u:$!v7FW!v7LP!v7%S!v7CYQ4Zg029DS4h!u5C!$o#>Q2V!&nG'1^g01SUS4ig02:bS4jg02;MS4k!sL-O!$m7$F!'hN+S4lg02;eS4mg02<JS4nQ1AQ4kQ2iQ1Qg02<iS4oQ2V!%M@$`IS4pQ1AQ1FO2S4q!tN,!$nK%!sD&!t-,rO<Q4Fg01T1S4sO1g01T]S4tQ!s3&cFS4uQ1A!s3$U[S4v!s3'ZSS4wg01V]S4x!s;'WHS4yg01WgS4zQ4zg01XGS4{g01[7S4|!%|T$\hS4}!tu,~g02=KS50Q!s<&!tm+51O4g01^2S52O7g01_5Q!t;&Q4{O2S53g01_Wf0f2Q4pQ21g01`cS54O!y?$!s6$aCf0f2O2Q54O3dg01ao!tJ%f1O3O4S55i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4lf0i297__arith!s<$9O4i2:7liafas!sO%:Q1^Q4iQ4j!wx$!&tB&U!s%7ZO1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<!y6&!$s^&IQ1xO1S5=O2S5>Q4mQ!y41Q4o!xn5rQ5<Q5=!xw&!sb%?!xr$!x`$Q!xh&Q!xc&Q!x^&Q4w!w?,yQ!xJ$Q4{Q!x@$Q51Q!x'+!sy%@O4Q52O7Q53Q55!vv%!vj%!va&5>f0!vV'!vK%O@g02>2S5Ag02??S5Bg02?[!#k&$O2S5CQ2Vg02@;p,1K!}C%!}$%!}H-O6S5Dg02ATS5E!#ke%1FQ1FO4S5!s'$GQ5BQ5C!v8+5DQ!s?%HO2Q!~Oe58!xc1VQ58!~604O1S5IO2S5J!wy:VQ1FQ4qQ58Q5I!wo'!sX$K!woc4~!wo-!sy$L!woDJ!wo3!uW058Q!zW'5I!xk&M!uO9!uF%5K!z@&!z5fLQ50Q!z&FM!u93S5NO@Q5AQ!x}+58!xx,OO2g04=W!xz_O<g04?2S5PQ1!sc+!$7M'1OQ!%cN/2<O2S5Q!%]N&5R!sH$J!$x~$bNS5SQ1EQ5!$+%+O2Q1EQ3!sd$!sY%T!#k-$@:S5UQ1m!%dP4\O1S5!'09$5WO2S5X!sC$8O1S5!'KE%!s`:!#oX0!%dz+S5Z!s1,[O2S5\Q!&Q}&!sq:1Q!sZ/]O2S5^Q1MO3!sW&!#kr/!#=9$S5_O2S5`O2S5aQ5P!#=q6UO4S5b!w,0f0Q5RQ5!%Ec$JQ5`!sa:YO4S5c!sa3!sX%1OQ5TQ5_!sa:]O4S5d!tD4TQ5_g02b8S5eQ!x9-Q!wj$Q5UQ4D!z1$!#4O%p!$lS&S5f!sA2!$=w0S5g!sF31Up+04`Q1WO2Q1WO4Q4FQ5CO1S5hO3S5iO3S5jO3S5kQ5XQ!xW-5kQ!wu15kQ!wR-5k!wR9lO2S5mO2f9Q5e!vE$mf5Q5e!um$lf1!s1$!uX9=O4S5nQ!t]%o!t]3o!t]'S5p!s:-!t`%S5q!s7&!#r'05rO2S5s!}f$AIS5t!t8&Q5j!t-%!#4Z%1A!#3p2g01U=S5uQ1Af1O2S5v!#3zGg01\ES5w!uN$3O2S5xg01]KS5yg01[bS5zQ1AQ5x!#6c&WO2O3S5{!#4RAi2;4__x1pB012;!t+$Ef0Q1Hf0!sj$S5|O2pB112;f0!~S$1!#5$$i2<;!#?Z%_de!#@>$<!ul<Q!u]JQ!u=&{!u='YO2S5}O3Q5yQ!uY23=O2S5~O3S60!u\B!uT/Q1HQ5|!t$$!u]%!sn$61!u]9!uN%O7!yu$pQ5sQ!xZ1\!+0^%!ulbx!uV65[!x1$62!uSN!x%+[O2S63!uJ?!wrk62!#Gd&JO2S64!wr%!wYT63!sg$Q!wOHqQ5r!wO2^Q1M!wO{]!wO%5!wOW]O2S66!wO~!wO,5!wO'MO2S67!wO[6!sg$!wODg04B]S68Q5nQ5j!#5v-Q5t!s51!'Mv/!wklx!wUPf0!uE,!#@\+!wO:!#7]7bhS69!tN$uQ1Af2O2S6:f!#Di'O4S6;!#5;Oxg01cdS6<!s4$!#8%$!+Au%2S6=Q67O3S6>O3S6?!x9$?!uhHi2=4__x!#VY$=!uE&!%@7$0Q1Kf1!y7&@O2S6AQ6A!v7'!s+$=f0!%Cq,!#C}+!xk1O5O4O4O4Q5le!s0'!#@97`O4!#@6/ei2>2_H!tj$>i2?3Ap3!s3$?f1f0O2n20110!s#$12!s/&i2@1!sX%@i2A3Ap!uQ%A!sX=!sS'B3Ap!#:y$B!sS?212@!u6:S!u62Q5eQ1!%GM$Sp+04TO2Q1E!s0$!#Gk%!#BI0!#B7'!#Ax9TQ1SO2S6BQ1SO4Q5hO3S6CO3S6DO3Q!s=%3S6!'xY%p+04W!s<,F!t:$SQ1EQ3>Q6B!tZ,p!#Hm&6G!sG'H!sG0!xH-O2S6HO2S6IO2S6JO2!{n%p-0!s%/!u+'!s%44DQ4sg02doS6Kg02e[S6LQ1Ag02fDS6M!{C$8O2S6NQ!s?$Q!s:&7O2S6O!s4&2VO2S6PO3O3g02fmS6QO2!t&%Q6K!s_1<O2S6R!s:1;O2S6S!s:16O2S6TQ6PO3S6UO3O3Q!s|%!~9%!s7$!#4&&!~8%!s+5!~;&f8!~T&!u?$VO4f8Q!~k/!uB$Wf8!~k,O4f2!sC&5O2S6XO4f1!sZ04O2S6Yf3!s5&!t|$Z!|Y$!#^&+V9S6[!#3P6g01YKS6\!sB;oS6]!sB7f:O6S6^!#4NA!#4:$!to$_Q5yg01^RS6`!v5$4Q10Q3qO1O3S6a!#4@%S6bO7Q2AQ4zO1Q!u%9Q!t|9!#V7Dy!t_&3!t_$c!tA+dQ!uZ:;O6S6e!t_~!t_&4JO2S6f!#7<&!t\:<O6S6g!t\~!t\&5!|Q$h!v=+i!t_;=O6S6j!t_y!yQ&eO2S6kQ5yQ6_!v=B>O6S6l!t\zz!#47$gYS6m!z|$_Q6kO3S6n!#Ab&SO2S6o!#K#%!#?9&S6p!#?iF!sz,cO3!sa+q!uBE!#CTF=Q64O3S6r!t8$!#>b-1!#>b'sQ67!tH+!tC`!y_%6=!u<+t!su,!w?V6o!#C%0!vkG!#3e-5!$N=%52O7O7O8!s$1!#A6@!#A-$i2C4__x!#?C$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__x6!s4$Fi2G4__x7!s4$Gi2H4__x!t$%Hi2I4__!#?8%Ii2J4__!#?s%Ji2K4__!#@[%Ki2L4__p!t>%Li2M4__p!t>%M!#<GJ1Of8Q1Ef3Q3sO2S6uO!&K>+!#8|$vf:!s:/9O2S6wf<!s:%6wf>!sD'f8f7O2f@!sT,HQ1Uf8!sY%x!{l$f5O2Q1Ef5!s@%:O2S6y!#@_$EQ1Hf7!#N^$1Kf8Q1M!s?+Ff8!s|,S!s3%Ef8!#AC%!#ut'!s+M!#E_'!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mf0Q38Q3?Q3IQ3nQ3p!#A+'p,1SQ!%ek$p,2sp!%cd-Gp+04XO1p+04Vp+01!s'$Wp+02>p+02Np+02Rp!#|3&Pp+04QOE!#Jh/5eQ6EQ6JQ68Q5fQ6D!#C;$!s5$gQ6C!s5&5t!s/'h!s/&!#M3c!#4B$5xQ6oO3S6z!|i$zO!#OjNUf0!#5n%{Q6{!#Ol,+04V!#Qryz!t~&|!t~$|O!#QjQ{!u#&}Q6}!u#@O7O5O5!wf$FQ6IQ1<!zz'Up!$#H$!sn$~g03PDS70Q1;f0O2S7!#{k%71!t>$~!sN$!{H$!%qX$!#GZ'!}|3!#FA2O!s/'T!#F'/!#|x'S72!#F0$73O3S74O3S75Q!#G47!#Gv02ZO2S76!sc&7!#FkQXf5!#R#,78f2!s5,!#F6'!#G3&3Q6YO4S79!#F&+!#=Ln!#<E%c!y%%7:!y%$s!#9AG6sQ50!yj&7:!sg$!#9<'!#B^~Q1AQ18O2S7;!#<0&7<!#A$:7O6S7=O7S7>!#A'{!~f-=O3S7?!vk&@!vk$c!vkIc!#@s+5xQ7;!vk8!tpV7?!xA0S7A!xDN?!uH&B!tZ+S7C!#>VL!#>N$!#>F$!#>>$!#=d$S7D!#<{6!~z&f3!~w%7Ef2!~g$f2Q1HQ7E!~f+!sQ$Pf6O2S7F!#<T/2f3O2S7G!sh&H!#<W/2f6!sf-!t9%f4O2S7I!sN%Qf5!t8$I!s<%J!#<D;!#;~BIS7Kf0Q3n!$4a%XQ!#54$!tk$L!#;P'f2p!'2f%4PO9!#69/2i2N2Hx!vN$N!s+$3Q6FeQ5eQ6GQ6H!#5ZK!#4g'TQ72!#TF,!sM;OQ77!#Tm7S7M!#5'778!#T''!uU$N!#4s55Q6Y!#St-Q!#So;XgS7O!}>a6kQ6cO3S7P!s-$!#K307Q!{eB0Q5yQ7P!#4xK!#3^~7P!#3P%R!#JO/!u8B=!#ME,kQ7;O3S7S!uF5!w,W!v<%!t&&=!#8A-!tbG!wL+!#K+&!#3J^!{a6!#_c$1HQ7G!zI%Tf0!#G`$61Q7G!~X$!#3614f5O2S7!#?q%7Vf!&ra$f3!sC%!#36&!t$'f3Q3=O2!sC$!sY&W!sW%4f3!#34\!#31'!~w'!#G5$,1Sf4!#G6&4N!#3$0!~_<1AQ!}`:!s+&Zf6!#?V,2!}Q$!#?]6X!}hF!y\;!|uD?!|uR!|S:!#>7<8O6S7X!#?px!}F&!#A]LyQ!}8l?!}8-s!~}&Y!tWN!};oF!}A<!}D+7J!}:+AQ7I!#<l&6v!,2=$!}A-5f6O2!#R|$4!|b&!s=%7!};51Kf4!#ph$7Z!}E%5!#>[%Q1Ef5!}B^F!}H?!#qc5f3!}W-:!#=Y/4!s$%g04D2!#oU6T!$K1$Wp,1S!#w[-!sB$g04ESS7[O7S7\eQ7\g04G9!$Mt$!$N&$5bp+04X!s'%!#pE+!sy%!#SU%4Zp+04!#oc$!$N9%g04Hk!+n#1Q5b!$:_0!sn&X!ss+EO=p!#T-&Op+04Ng04JA!$;C`fmp+01Lf{p+01lp!'N5$!#xe-!#@2076Q!#Nf$]!#@&1S7^!#5F+;!#4`B!|2A!#a8-x!#xd$7!#e+'!#3QB!#`V+!t3@!$B?$!s}+!};K!|i'!{j$1!#[h'0!{o&`O!#[k&!#G\$Q1FQ1Kf2!sE&a!{w4!#y|/Gp+04YO!&?0,!yD$p+04R!$AG%!{>&S7bf0!#te-!~Q,!wN/!#r653Q7NO4S7c!#9d'6:f3!#Ri-d!#RCx!$P@+2!s%O1!s%Q!%2E+!s$[S7eO2S7f!zB$n!z4'!#;#95O6S7!#oQ\6p!t#;6O6S7h!t#-!#F$FfQ!#lG3!#9SUI!s+$J!#f'3OQ1EQ7eQ1Uf1f2O2S7iO2f!,#v&EQ7Hf1!#e+'Q1H!sR$SO2f2!{\=!#8O,!#c[%f0!#}H%WQ1XO2S7jQ3t!#8P/W!#8;'OO7!#Bl0!tE$3oQ7[O2p+04UO2e!#}s1!uG,!#N<2TQ7]O3S7k!#501!|]2!|W'!|M07N!#C-F!#Av:gQ!#yD]6dQ7hO7S7l!#CEZ=Q!#qy/!z$A!#ny$a!yu-!yw\B012K!#m,6Of3Q1Ef1Q3s!#V$-F!#Jo$m!yy%Of7Q1Ef2!#@_&6u!#?RK!#j^/!z/$Q1HQ1V!zm$!yy$O2S7n!#ja%1C!z951X!z>%!#J+/p+04Lp+04Kp!$jh&Ifig04K\!$eq&V!#<k$!#eQ%7[O2S7oQ7[fe!#Ji5!#h02!z-+1!z-$!#7Kv!#^m%!#G{'!#52/!s`A!#Jk$!#G+&!y'V!#3s4!#Ej$0f1!#Ej&2!#3w&EQ7iQ7E!#3_,!xV8f0Q7j!x#%!#3H-OO5!#3>3VQ7o!#341!t]-!#<E6!wN$!#g8E!}O_!}BG!#U_'c!#c56!#BH@|Q!$CD'!sn,sO3!s'$!#99\D!#9??!xM$7m!#K$$Of6!~J%1Uf2f4!#aR&!#b&'!xg$!s'%7J!#9?GD!#9E1!~#%!#Je1!}{/8!#9;5!}L$O2!~v%p!&\y$7pO2eO8fag04LhS7q!~4%!#JY$!#Ub0!#r{=!#B1n~!#>&/S7r!#?5:3O6!#RR-r!x@HIS7s!x$'!#7$&0O2f!'=m&Ff1!}76IS7tf0Q3?p,1Sp+02OO3!w#1^Q4i!v@4!$dLU5~!#4U&!uB:!&Y'&=O2!$b6&!s+$:!'D#&<O2efEO6fQQ!x<'!$HH57sQ!uI%!%yq+p+02?!uN27bf5O6O!'/EO4\Q1`Q1zO1S7up+04!'uB54!'uB1!,Pi0!#R25!'t/$4Z!#PW,!$wT'Yp+04VO2O;!$wK8!'u=5O!$v|5!uZP]Q!uR%[!uR6Y!uRRX!uR%[!uR7!$y\$!uR=_!uRG!uPP^!$|N%\!uP6!,0W\!vR$!uL+[!um%!$|ND!,0c95c!tp$!%g#B!ufH_!x8&!'#154[!x8R!&}v$4]!x87\p+04Y!x8=a!x8A!uAG`!uA&^!uA12!vK&!uAP[!uA%^!uA7]!ub%!uA31Zf4!#6G$!uG$b!uG?!zQPb!zQ&`!wi6^!zQ`a!uJ+_!vC$O2S7v!zTDdf1O2S7w!zW6d!tv$!zWC!ucA!x3%!uc24!uc6!x31!tJ&!ww17v!wk56!wk$!u53!#K\'!te9c!te&!',/15!vZ$f1!yrP!''t$4a!ty/1!wN&`p+04]!yr77!yr-!',05!#7gQf!yj&d!yj6b!yj`e!yj+c!uG$O2S7x!yjDh!yj%y!%2kGaO4S7z!u5$!z%C!ut9e!x<&!%[w17!t'$f3!x<=!tD&!x$/4Q7x!wt5:!y{%y!wk5!y8G!'-u$4e!t6/5!vt&!{M$a!y87;!y8-!'016!y6Oj!y6&h!y66f!y6`i!y6+g!uE$!#;MEl!y3%{!y3He!vZ%!,5ZB!wKE!%\t$4g!wK/7!u1&fp+04c!wK7>!xg%!tz2g03OfS7|Q16f0O1Q16f1O!%t4$YQ16f2O1f1f0O!,\z&70f3f2O2!s/%!x9$S7}!sx%!sI,!#I-$!s/$0O2!sc&6f3O1!sA$!tP&S7~Q7}!sB&4O1!t$$!sB&g03Pnf2!tJ%f0n2001!$aQ&!s-%0i2O2b!vX%Oi2P2b!$Iq$Pi2Q1n!s1$QQ!uO47~!un$O!s+$P!s+$Qf0Q1;Q1{Q7u!%:i&zO2!uD+!sC%!uF$Q1;Q7uO2O3d!#jB%@!w#'!,v2$zQ!,}U%;!sj$dO3Q7uO3g02[MS80Q1<Q7u!sV$!{D9m!$AN$!%a41?!z]%!%T^$O4i2R1b!uW$Rf6Q1{f0O6!sw;l!|=&j!sx1>!zH%:!sx&g04NG!#s&2!z86hO4S81!#sA7kf;!t6&!zF$j!z`$O2S82p+04Xf3Q1Ag04O]S83!$eVJi!#T?'!$eS$O3O3f0!#xh%O!'m2$S!#3b$Qf1!%,-&3_O2S84O2O2S85Q!t=,!t4:j!t44!sy$83Q1mf!}J&!t;+!s{$6!$9Z$!t2'7!#Zg5!#_69!#Zl&!$CG-2Q5v!#_Hx!$A1%7O2S88Q!$C/X88Q5~O3S89!#[6'S8:!$$aB!#Uq94O6S8;!s[;8:Q7g!$$6$!#[JK!#[>7OQ1E!$mi$S8<Q1!~?$Hf1Q3=O!$#@&f3!y[+!'2@%8=!y\'f2!sP+!#[k$!#6/,!#[I-!#[=%S8>f0!st+!%yf'!$>`+3A!y>%?!sK-Y!sK4C!sK%@!sK-[!sK4F!sK%A!sK->!sK4H!sK%B!sK-]!sK3!'q;-3eO2S8!tN&D!s\,!%zJ'f5O2S8E!t,&PO!&'w$9KS8F!#:g&!sc%!'s8$EQ1V!sY%H!sY%7p!sE%I!|Q$5f2!#dB1!t@+1Vf3O2S8JQ1Qf3!s^&!~L1!sF$K!sF%!}7'L!wD63!u`%3!wD+M!wD6!sK,!ut&N!wD6!sK,!wD&O!wD6!sK,!wD&P!wD6!sK+!w3'Q!w37!uX$R!st&!w3$Q!w-1O2O2e!#5-,!#4}'!#as$4!#6]3!%8F'!&%A,4S8S!sF4!&ei-S8T!sF4!&Zf-S8U!#6W;!&FM/S8V!sF3!&%</!#8&+!s$,S8Wf3!u\&1m!s1$!~G$Nf0O1!#7yDk!#7y4!y_&8P!vW7U!#;q%!s[0!wu$!tN%4!#8T+!xa,4!x<%4!xa+X!$wB7!#puF!$%l2dO4f3!#xR97N!$%y-!#xY]!#91F\O2S8Y!#91ZY!$j90aO2S8Z!$02$8[O3S8\!#9J,]!#9JB7g!s@<h!s@<=!s@<X!#:ZQ9O6S8^!#:Z;]Q6^O7!s$-!#zH`B012L!s+$Mi2S4__p!$iy$S!yt?1OQ!#;6/7aO!#;6'4Q5Sf5Q5Sf6Q5Sf7Q5Sf8!#4,%!#;A/1Kf3!$2a$8_!se%f9!#4$-!#;S9!#{45!s+$!$fl%!s+$SS8`!#;q/!#5o&7!|Y%7!#5o'a!#5o67O2S8b!sO%!#5o/S8c!#7[2!sx+!#7[&d!#8J2!sH,!tB&e!#992!sH,!#99%f!#9~,!t[$g!sF&>!sF%hQ!#:e'!sE$i!sE%!#;E&j!$>M67f2!$>E0Q5SQ8I!#;;0!#=M'!#;8&kQ8GO!#8U&8Wf5!#6&+5!#6&:!#5D0m!#5D24!#<X,!sJ&n!sJ$S8l!#>v/8!#6#$!wF%3Q5h!#>&$m!tN&6!#6&,!sm%o!sm&n!$C7$Qf6!sm$n!sm,!%-RO!$/u5!$e|&5<O1S8oO2S8p!%,E0:O2S8q!$Wc+76O3S8r!$W_'S8s!s|3!si,!%-M&!sg/!$XL'!%-;$S8t!#:X$!st&u!tr4!%/:'S!st4!tq%9O2S8v!tq-5!t#%w!t#-!up<8oO1S8xO2S8y!t74vQ72O3S8z!to-{!ue4y!sU-!v<$|!sS+}!uD<!u;+!u0/!v:,!s/%T!$[i%!uF%~!tT,90!t#&!s/+!t9+!s/+!sJ?!wz'!w5+!s/,s!s/O}!s/j{!s/4!t:/!$^Y+!s$_!$TX=!#>i&4!s6&!$_K$9O2S91f9!%4m1!s_&X!s?2!$UX7W!sK/!s203!sO1V!$V%/9!#@6~!#@6$!$iw%!#?G$yO2S92!$RB$93!#@DY93!$nX0S94!$/zB!$TFV7BQ5yQ8!$T8H8\Q5yQ7!%DQ&!$bCE!t`]8!t`I9!t`R!$>P:iQ!%7sz!$8n$9!%Sh&S95!sVA92Q!$p`-6h!$tMM!#Gr@z!zb-1!-gD$2S96!%2b$97!w=$[!w='!t8_!$0s$96!ui+8!#G{CC!#Z+>!#GG9!#HW;6j!s@<l!#G`>!#H@8?O6S99!#G{0O!%30Q!#H/,!$\w4G!s+$Hi2T4__x9!s4$T!#H[@!#@3M!#A9&f7!#A6$9:!$tM/9:!#A6+5!$hW'if2O2S9;!$Ka+f5Q1Kf!%Tf$S9<O2Q7i!s[-7T!sQ03=O2!$i1&!tO&Ff;O2S9=!%3B&1EQ7Vf;!s[$f;!$i-$<!#Bg&!sm$;!$V&':!tE&>!sB&Ff<O2S9!#]`,1Uf7f8O2S9@!#9`$AQ1Qf9!uX$@!s?%BO!#Zd-f:f9!u}%9Q1Hf:!%`1$9C!sK&fAQ5SfBQ5SfC!sZ,;!t&%D!s]+;Q1Kf<!%4Z%O2O2fDO!#Kk6!s+G!$=/<!%4C:T!#L[@!#LR7!uk+!#LR%9E!#LR6!u]$F!sO%!#LR/!#LO2!su+!#LO%9G!#LO2!sH,!t?&H!#LO2!sH,!#LO$9I!$yx'52!$[%$54!$[%-!%6a/f9!$z6,fOfPp+023!#lk'lp+04m!%692SQ8j!#Q+&!#MT%!#LB%9J!sD$f!s+$e!s+$dQ!#_O4!#NS+!#Yl$9KQ8c!xi/!#M%&7!#M%+7!#M%35hf6O2S9LQ8F!sK&8O2f0n!#sl&!%Vd%f0O1!#t&,2110!s3&!sF?1!sF31!sF;!s+$3Q1AQ83!#q#6iO4S9Mf0!#\x'!$@T03eO!#3n$!-fAD;Q82O;Q24Q81!#qf%O!$X^&!sdE<!#r5%kp+04h!#yU$4Q9M!xW$f<O3!#}ZN5!&T:%4!&T:54!&T:_5!&T:'4n!t}$!#}ZD5!&T:K4lO4S9N!u/$!#}ZP!vp7>!tv&m!|?$!vp+!t,&?O3Q!-Z=1!t_6mO4S9O!un$!t%/@!t%&o!u'%2S9Pf8!u~%!-RS1@!s]+9!-WO/!s>$Q9!-WP'Q9!-WQ/@!sY'!sE%4Q!tS&f@!%vx$2;!sh&!-7,,@!$F'-O!,8J$!,8G+51!}P$!,8G$!-39+B!,K:?!s$'!uO6A!v-,}!v>%!vM$2S9Q!u^/!%y:$9Q!u^,Q!u^/A!u^%!sE'!y'8!+,T$51fA!ua+A!ur3A!urA2!ur8C!urF!}+P6!}+%54!}+552!}+`5!}+'53!w3$O2S9R!}/D8!}/K51O4S9S!u2$!}/B!xu2C!xu22!{}$O2!xr/D!xr%R!xr,R!xr/D!xr%R!{R,!tW&D!xM+D!x^3D!x^A5!x^8F!x^H!u+'E!tB$!uL%!z?%O2S9!-[G'Q9!-[H/E!u;%T!{/>52!{/%5fE!u>+E!uO3E!uOA6!uO8G!uOD!{,P!+iX%5!+iX55!+iX_5!+iX'57!vu$O2S9U!{,D!+i[K55O4S9V!u2$!{,C!xR$G!xR-6p+053O2!xO,U!xO/H!xO%U!zd,!t6&H!x&+H!x;3H!x;A9!x;8J!x;F!tn$!u,%8!un%2S9!-^?/I!t}%W!zN?!+/C$59fI!u$+I!u93I!u9A:!u98K!u9B!zLP!+mm%5!+mm55!+mm_5!+mm'5;!vh$O2S9X!zLD!+mpK59O4S9Y!u2$!zLC!x<':p+057O2!x9/L!x9%!-at+!sz'L!wl+L!w}3L!w}A=!w}8N!w}D!ta'Mp!#8@+<!ua%2!z$?!+%7$5=f!,d;'!si$!u%0M!u%A>!u%8!,daB!y~N!+q\%5!+q\55!+q\_5!+q\'5!u@$!+q\E5!+q\K5=O4S9!zW&!y{B!x%$O!x%->p+05;!x%-!so'!-xh$Q!-xP%?!wR3A!wR0D!w?7!xx;!'zK$5A!-vr'!%}1$F!t13B!t10!-vQ3!xHP!+sm%5!+sm55!+sm_5!+sm'5!s5$!+smE5!+smK5!+sm$5!+smB!sc9!&jw$5CfS!w-&!-uq$I!w-3E!w-0!-u^3!s[$!-t]$L!sa3F!sa0!-tJ1!wgP!+uE%5!+uE55!+uE_5!+uE'5G!vj$!wgF!+uEK5!+uE$5!+uEB2;!-tZ$!#5C+N!vi3I!vi0!-s_1!sY$P!sY3J!sY0!-r[/!wBP!+vP%5!+vP55!+vP_5!+vP'5K!vE$!wBF!+vPK5!+vP$5L!wBE[!#9N@M!vf0!-r,/!#[{%!$=B2!$:p85K!$Ly=!$LSE5L!$LS;!,l?H5OO1O8!$L}%!$L`M!#zq&2Q6;!#y8y_!#xwY6_!$LH$9[!#xz,\!#q#B!$L,<9\!$L,[Q!$Ja&!$JB$!$I{$!$I\$!$I=$!$He'!$HT&!,:F0!,B&25RO1O1O2O1S9]!#;{%!$Hz19^!su$H!su+1VQ3~O2S9_!sF%`p!$H{>!$Hq&!sT%!tq$L!s+$M!s+$N!s+$O!s+$P!s+$!$Fi&!$FX&!u7BP!u7,a!u78O!$G';Q3~O4S9b!|i3!$Fn'!$FW'!$F@4!$F%>9aO!$F%6!$E~'!|WJP!|W$!$FPQ5M!$FPU5N!$FP9!txJQ!tx$!$Fz$!$F[b7c!$F4-!$F[57d!$,9z8Z!$F>ZZ!$F>0fO2!$F;$9cO3S9d!#3=,e!$F;~!$F;N!$Ex<9e!$Ex{!s+$SQ!$Cc&!$CD'!$C3&!~JBT!~J,f!~J0S9gQ8dQ8eQ8fQ!$B<$!$B2&!#4T&h!$B2K9`!tj$kQ9^!#3B1!#31u]!#3185!#31PR!}7$!$CWH5O!$CWD5P!$$X%i!$CW/9i!$CW,m!tnNS!tn$!$Cw35Q!t5&j!$Cw/9j!$Cw=!#3L+!s%5!$<0$!$@7-8r!$?$'k!sE6!s/&!$CF'SQ!$B|09l!s[4!$Cr36SQ!$BXIxO1S9mO2S9n!sk,!$BJ-9o!sc39nQ!$B<+9p!t\=SQ!$Ae/q!sP&!s/,p!s/4!sJ>!vJ'!uv+!s/,k!s/Op!s/jo!s/4!t:/!$Ae~!$Ae2WO4!&/{7!$@k1!$A0-5!$A<;91!$A<^!$?U~8Z!#;KG9d!$?U~!$?U/!&J`+!t`A[!$?Uh!$<+E!$A7J!$p_$=!t`c!$?|Q88!$?|j!$?^$9!&34'!srB!$?1D!%P$:!&2^Q!%OA&!u`$!ub-!#N4=!t^:e!s@<!$@OU9eQ6lO!$?r~B012!&d8$!$?j<!$?aR8!#<x%r!$?a0r!$?a29;!#=A$EQ1Hf6Q1Kf7!&I~&!$?T2!sN/!$=Q$s!$?W,6vQ1Ef6!$v6$!tV&7V!$?a$Ef<!$?T$!%wG&!sm%<!$?T';!&KB0=!#@O'!$?;/Q!&L$$!sC,!$>T-!t`%t!sE&f@!$?8/!t^%f<!$?g/<Q1Kf=!$?0-CO!#Pr,!#ZQ'!s+G!$?0m!#Gq$!$>c'!$>R&!#GqAV!#Gq&O!#Gn-Q9GQ9HQ9Ip+05T!$=o%VO!$=o:Q1C!$=r0qfrp+02!#\7$p+05Np+05OOD!#H23h!s+$!$=`99KQ9g!vz/!#HR~Q9f!#HR87!#HRPTO1O8!$?$2!$>v'!skJU!sk$!$?H~!$?HZ5KO4!$?E&!uCJN!uC$!$?o1S9ueQ9ug04Pkp+05Mp+05J!~a&YQ2fQ1o!#f-%!sA'S9vO1!-A%$5M!-1V01pQ!sC%p!sC7q!sC&q!sC2g04RSS9wQ1r!sH&r!se31AQ1s!sC&s!sC7t!sC&t!sC-!s@%L!s@&L!s@+!{1/!u^6!|3$KO2S9x!u^+N!u^5x!u^+N!u^5x!u^+!sC/!uY&x!uY+N!uY5x!uY+N!uY5x!uY+N!uY2x!uY+N!uY1!#leO!-^[%5!-^[55!-^[_5!-^['5Q!ts%2S9y!#lhC!-^^K5!-^^$5R!$CgB!xY1Pp!y&$2!xV+P!xV5y!xV+Q!xV5y!xV+Q!xV5y!xV+Q!xV5y!xV+Q!xV5y!xV+Q!xV2y!xV+Q!xV3!u'-!uT%R!v7%2S9z!u:+R!u:5z!u:+R!u:5z!u:+R!u:5z!u:+R!u:5z!u:+R!u:2z!u:+R!u:/!zhP!-_\%5!-_\55!-_\_5!-_\'5U!tq%2S9{!zhD!-__K5!-__$5V!zhI!x:'Tp!xa$2!x7+T!x75{!x7+U!x75{!x7+U!x75{!x7+U!x75{!x7+U!x72{!x7+U!x71!td-!u5%V!up%2S9|!ts+V!ts5|!ts+V!ts5|!ts+V!ts5|!ts+V!ts2|!ts+V!ts,!z&P!-`r%5!%jV55!-`r_5!-`r'5Y!to%2S9}!z&D!-`uK5!%kl$5Z!z&I!ws'Xp!x@$2!wp+X!wp5}!wp+Y!wp5}!wp+Y!wp5}!wp+Y!wp2}!wp+Y!wp/!tE-!tn%!u{$WO2S9~!tT+Z!tT5~!tT+Z!tT5~!tT+Z!tT2~!tT+Z!tT'!yDP`!yD&^!yD6\!yD`_!yD+]!tm%2S:0!yDDb!yDL!%h1$5^!yDE!wT/\p!ww$2!wQ+\!wQ4:0!wQ+]!wQ4!sC%t!sC-!wQ'!s@%L!s@+!x}-!s~%!tO%^!u2%2S:1!t5+^!t551!t5+^!t521!t5+!s@$!x^Rd!x^&b!x^6`!x^`c!x^+a!tk%2S:!$/TDf!x^L_!x^%b!x^E!w5/`!wV%2!w2+`!w252!w2+a!w222!w2+a!w2'!s_-!t0%b!tk%2S:3!sn+b!sn23!sn+!s@&!wxNh!wx&f!wx6d!wx`g!wx+e!ti%2S:4!wxDj!wxLc!wx%f!wxI!vn'd!w5%!w[,d!vk24!vk+eO1O3g03\WS:5!vpM!,n2%5!,n255!,n2_5!,n2'5h!tn%!{gE!,n2K5!,n2$5!,n2=f{Q:5!uuD!%hj%5!%hj1|!wr&!uu^!%hj'5g!x#%2S:6!ux;1Zf~f!%k8'5l!u~LeO4S:7!u8$!v%5fwQ5e!up;!+H^%5!+H^1!s:$efw!up^hfw!up&fp!{`$2S:8O<S:!-NE$!0Z,BwO8S::!y:4b!v:&!+I15S:;!v=:dO4S:<!u]$fwO3S:=O2S:>O2S:?O2flQ5eQ:9Q:?!vG$!$mYDwQ:8!0YMT!v3+oQ:8O1S:@Q1p!s1&AQ1q!s1&BQ1r!s1&CO?S:!-O=$!#<x'!s?$E!-lJ81t!sF&FQ!0Jk6!sC&GQ!0SC1S:HO2fh!u|$DQ:HQ80!#Sk$!x'$O1!s3$!u_Rifxf0!uV$6O1!uS$6O1S:I!uS$!s1$JO?i2U1a!zc$U!tB'p!tBa!u'&gO1f0Q:IQ:JO?!t/1q!t/k!tz&!t9&!t609w!#B$%fO1!s3$!t6i!u3&!t@$O?i2V1c!tB$Vg04T1!t1C!&`0>p!#7E&g!z^$!u1'!wT,!vU,!uO,!|`%PfgfIQ1<Q!$G9Le!$G95Q71!$/\,p,1S!&|7%1O2S:KO2Q1QQ:K!%$B%!$<eDf!t24Q!sl$!$IZ-jf2!$IZ'f0!tH4!|$$L!tH&L!tH&p+053f3!']N$!$>DLg!t]4S:MQ!t+$!%&H3Q7!tC&7L!%&J%!$3A;h!s}2!sa%!uZ/lf4!uZ4!t8-!u_$4O2S:N!u_&N!tB&p+051f5!u_<!tW1!%rO2S:OQ!sy$!$4v1!$3P$S:P!tI&5O2S:Q!tI&QQ1HQ:P!$5&,3Q5hQ!sF$!uJ/nf6!uJ5!t-%!%av$S:R!t-&6O2S:S!t-&S!t-$R!t-+p+04Gf!$M%%Q7DQ!''Q/5n!sj&9O2p!''N/2!|/&!&TF/!vE35hQ!tG$8F!u2/60f8!u2-!#nR81!#n2B!#nRL0!#nR8!}d$:7!}'%!vy/i!$dg9e!+/2c!+4]&Z!&Hi&!+4t0Z!wj%!+4<'JO2S:T!+44K2ZQ1J!%~B&!sb$U!+44h64!$',&!&Iu::T!+/8?2Z!+/8'1J!+/8$:V!uN:!u;$:U!+/8k64!+/8H:V!+/83:W!+/8%H!+57&Z!+/8':X!+52eZ!+523Z!+52+J!+3U$:Y!vGC!+2b%!vGj!+4lC:Y!xZ4!+2Y&:XQ5O!+8Bg!|13V!|+,F!{C&Z!+8:A!v?'!+8/h!{jFZ!v64!yW+GQ!yF$1!$/C&!%@S'0!uK$f0!%@S%!#9R,n!#<<+:OO!$^1%S:[!#9D%!&'M&!%f<%:\!#<n>!#9F$!$T&-S:]Q8F!#9/$!%z/&!sq'^g02ogS:_!$'f2!-y_%S:`O1S:a!$/O$Q2iQ:`!s>%bQ:_Q2oO1S:c!sD'pO2S:dg030LS:eQ1JQ36O2S:fQ:Z!sJ&36!xI+37O!$-s/S:g!sK&!xc%hQ4ig0314S:i!sr%!&6P$0000i2W2H!#Gq$WS:jQ!sS$!t1'!s~/!sF$kQ!t\&rO2S:l!t\-r!t\,s!t\3m!s|&!tL&r!tL,!tF'n!tF1s!tF3o!tF&!#=:$p!tF,!#>{$!{G%T!tF3q!tF01S!tF5r!tF0!sh0!sF$s!$6wE!s%$!$FB$!$JI49mO1S:tO2S:u!$Ia+8qO!$IX':v!sc3!sP/!$Ki2!%e@76O3S:wO3S:xO3S:y!#G?%!t,%z!t,&!s/+!$MM@!s8&!%fb?7kO3S:{O3S:|!$0u+!t>&!%g_3!$M:'8y!uo1~!th3!s/,~!s/4!sJ>v!sJ=v!s/O~!s/j}!t:@!$LR-S;0O3!s$[S;1!$LX=!$L^0;!%g?%:O2S;2!$L,-Vf;!$Ks-S;3f2Q6XO4S;!$M&9!s+$!su%;O2S;5!sh/S;6f7!s5/7!%hi'91!sO18O4f;Q!'uy$S;9!$m?whQ!'T}+1Q19O1O2S;:!$IeG;:!$mO,h!$mO$;!'Ue&O7S;<!$KXv!t{,\!t{%=Q5yQ!u%V;=!$cQ%64!s{'xO2O3S;>O3S;!$Mn+S;@!$OSv!&qm-88Q6_O3S;A!s-&B!uK$!'K3H;?!sS$A!u#-C!u#w!t6%!'xM+!uTGfQ6!vl$D!uF0O7S;E!tqx;!vVT!'y7'O7S;F!tcxB!vVN!vH&!x;/G!tc~h!tcI;!tc4H!~:Z6dQ!'|y{!~5%A!'5\'6k!uTH!'}N%!}?+!&|v-S;I!$VP_!%oN%xQ!+Cn'>!t&&S;J!xFDr!sH,l!$S`-S;K!s1,L!$Spri2X5__x1!#D3$Xi2Y!s5$!&Ua$Y!s+$!&~Y=!s%8OQ1Ef7!'wd$Qf:Q1Hf7!&JY+!sE%9!#;t$MQ1Qf;Q1Hf9!/;V$!$Ry$S;N!sR$5!%m,'Uf5O2S;O!#=J$P!s=%f:!s[&8!s[%QQ7U!s^0f;!sG&9!sG%R!$T6%!$RU$7ZO2S;Sf;!sZ-9t!sI0!sd%:O2O2!sM1Bf!%m$&Hf>Q9<O2Q9@!t3%T!u,,6xf9O2S;Uf=!sT+=!%na$6x!v+'9?fB!v6'Q!'&#$:!%n\$SO2!$V7/:f!vc&S;V!st&9!$V:$9>O2S;W!#I0$!vB%XfG!#Iv-!#J&/;Y!sA;!sM1Z!#Iv,!$U/XX!s+$Y!s+$!&OU&;[f0Q8FQ3nf!-CG,!#R-&p,1S!#qM+!#az$65p!'zj:67O1f9f<f>f?f@p!/{6&Tp+036p+05mp+05op+060OH!#Sc$i2Z7__sat!|O&Zi2[!s7&!|Z%[i2\!s7&!',F$\i2]!s7&!#c-$]i2^!s7%3!#T`$^i2_!s7&!'w9$_i2`5cstr!sF%`i2a4cstr!s4$ai2b3Hi!&_L$b!#irB!#eB$!#T&'3O2S;\Q5SQ8X!#gp;!&H[34O2S;!#T`%8BQ!#TI360!#TI%;^O1S;_!#Ol%2iQ;^!s>%`Q:cQ:dQ:fQ:gQ:jQ:kQ:lQ:mQ:nQ:oQ:pQ:qQ:rQ!#P7I!#I|$!$t178vO!#M0';a!sP&!s/+!#Nr4!&8b5O!'Ch$;b!#J>$!sr&c!si?!#N~$!sP&d!tD'c!s/4!t_I!u:0e!ud?!tF0f!tF=!ta5e!s/Od!sA=f!s84a!s/Fd!sJ@!$tmhS;g!#O>K:Q91!&7A-Wf:!#My-hO4S;if1!'}v$;jf:!sx<;2!sa1k!$u#-S;l!#P@-!sO0mO4f:!'fHI!#O&Wf!#LoS;D!#@o,n!#?mB!#LmD!#K6D!#IeD!#HJD!#G/D!#El_!'TuE!#D;-j!#B`+o!$oZ~2X!#BPTOQ1E!+:K$!$lA'8Q7`!#BM/!+:P$;p!#Bo'8!#@i%!'p~%!$oF+J!#@@$qQ1EQ;N!'N-&!sC%;Q!&/\%!#B9$8_O2!#AR$!#AL&C!sF';R!s?0!#@d$6f7O2S;r!s,%s!#AJ/1Kf5!&09$;tO2Q;r!#BK0<O2S;u!sT&<!$oK$;v!#BQ%Q1OQ9=fA!#A{19!#EX$S!#CA$!&1b'9!&1b&fD!#@{0w!#AJF!#AGi!#AA'x!#AA'?!#AAI7!#AA5f9f>f@fAfBp!08@&Vp!-q%%5o!&,Y/Z!#@o$!#@d$!#@Y$!#@N$!#@C$!#@:$!#@2$!#@'7!#?L0!&Rc35O2S;y!$$=2!&Rf%;z!%4~/;z!$#%'S;{!$mj$!$#n1!&RX%;|!&-u+1HQ;|!s_-}!#@Y5!/d8%S;~O1S<0!#@Y,~!s>$<1!#@Yq!#@\4!#i,4!&R[/T!#:~&!#>4$<2!sfE6R!s]+!s[&3!s[3!#i:5!&S<4vQ:{!#<N+!sq&4!sq&!tW+!s8,!s/+3!s/X2!sAF!utG!&T;-4!u425!sf3!#k+-!v#3O!#m9$<6!si07!tc47!s{E!xA/!sv'!sx+8!so'!s/+5!t%3!sJ6!tV=!sA0!#B;&S<9O3!s$_S<:!#B>'!#hEy!+2B'oO3S<;!#f@Y<;!&Pe1<!#h@+!#Xet!#<{,!#XS\Q7W!#XT-Q7W!#4}$<=O2O2S<>Q!#Shy<?!#9M'A!#9MI9!#Sh<;O1f9f@fBfCfD!'dC/3:p+061p+063p+064!#Sh&!#9a`5hf7!$7Y$8F!$7C8S<@!$~r~Q2@Q:[O1S<A!%%+%!s+$3g04UOS<BQ!$&?':MO3S<C!,{'0eQ<B!$Ln6gO4S<D!sR2i2c4Ap0!+sI$ci2d4Ap2!{-%di2e4Ap1!sB%!$8Jk56!$8J75!$%y&!,E`,!/wx'<EO2S<F!,EeL6Q<E!$8W%!sb%G!,Een!sy%H!#3K&!$/v:<F!,@t@6!$8b'<E!$8b$<I!,@t9!uF$<G!$8bk<H!$8bH<I!$8b3<J!$8b156!$8b'<K!$5Rd56!$8b2!s8$!vG,IO2S<L!vGC!$8bi!vG&!$8bC<L!$8b;<K!$8bj!|I3V!|D,F!zS&M!,IvB!v?&!$8bh!{jF!,GM3Q!yW+GQ!yF$!#:N'!&RY'!$8b+!&VU$!$8B$:\Q!$7Z&:^Q:aQ:b!#Gnt!$'N9!$&h$!#[5/5Q;8!&k95;7f4!#Z1+!$&3+<N!#@lB!$$R~12Q!0IE$S<O!#A8ZOQ;>O3S<!+Bc+S<Q!#s^C!#x~[<O!tqH<P!#x~2<R!tcw!t6%!#|HO!u8+O7S<S!vHx;!vHT!$#j-<T!#FB+!#x4+<U!#FM~!#FM-Q!#qB9Y!#qB~!#qB1f!#pE%!u]%fi2g!s7&!uh%gi2h!s7&!#qB$hi2i!s7&!#E>$ii2j!s7%4!#5@$ji2k!s7&!#qB$k!s+$!#EB4!#pT'!#p#,;_Q!#oPs!#i:9!#h[$!#5&/4Q;mO4!#gk$!sP/l!%r\/!#h0J!#fmD!#3FD!~'E!|hE!{M/!#dn~!#dn1Q!#_E9Y!#_E|!,h;$g!zg%!z\%!zQ%!zFAyQ5SQ!#^B,;}Q<0Q!#]=v!#UE,!#;WD!#Si,!#4B~!#4B1!#Qt9Y!#Qt~!#Qt4!x8Y!#QN~2@Q!#QF1Q<BQ<C!-Ls0e!s;$!/1U03ei2l4Ap0!+$S$li2m4Ap3!x9%mi2n4Ap1!sB%n!#Ptk7!#Pt87!#Pt1MO2S<V!#PgL7Q1M!$b@&!sb$W!$b@i7!#GpCV!#P\@7!$b@+M!#P\%X!#M;9!u;$<W!$b@l7!#P\IX!#P\4Y!#P\27!#P\+Z!#P\e7!#P\37!$b@+M!#P\%[!vGC!$b@j7!#P\I[!#P\<Z!#P\k7!#P\3!|+'F!{C&\!#P\B!v?&!$b@i!{jE\!#P\4Y!#P\+Z!#P\/[!#P\3F!#P\~!#P\G!$T69;6!$SU-!#PO-S<]f;!sR'Wf6!#Q'%O4S<^!#P_~!#P_B3;O2S<_!#PZZ_!$R-+8Z!#lw$`!#K^,a!#Pe}!%zPH<`!#Pe3b!#Pew`!#PeT_!tc-c!#Pe}!vHO!#Pe/d!#Pe7e!#Pe~!#PeF[!#CI-t!#Pe~i2o!#Oh%!u]%oi2p!s7&!uh%pi2q!s7&!#Pe$qi2r!s7&!#D/$ri2s!s7%5!#5I$si2t!s7&!#Pe$!-2-$!#Pe~!#PeQ!$:29;k!$9[-!+f?/<f!sX,Zf5!#Q4%!#Phg!#3IC!~-E!|kE!{P/!#Ph~!#PhI!{G?!#Phao!zu%!zj%!z_%!zT%!zIA!#Ph~!#Ph<^!#PhNe!#Ph~!#PhF!w|?!#Phu!x8Y!#Ph~!#Ph<!-v@-!#Ph'!s;0i2u4Ap0!#D<$ui2v4Ap4!x9%vi2w4Ap1!sB%w!#Phk9!#Ph89!#z^4eO1S<gO2S<h!#PpL9Q<g!#zY&!sb$i!#zYo!sy$j!#H7Ch!#P{@9!#zY+g!#P{%k!#MZ9!uF$<i!#zYlj!#P{Ik!#P{4l!#P{29!#P{+m!#P{e8!y43!s8$!vG%5I!wC&n!-?pB!vP&!-?ph!xZFn!#Mk4!vG'OQ!v6g2V!|D4V!|?,F!v6&o!#P{B!v6j!#zY%!v6Eo!v6=G!v6%1!#P{']!#P{3M!#P{mQ!#;B@!$>$1!%-/':t!#xA$p!$>8,SO3S<q!$=}'r!$=+&!s/=!$@e49n!sn$!sk+!'pJ3!t@0!s/%!s8+!%,[,:wO3S<tO3S<u!$=f$!sw&!%&B&!s/,s!s/4!sJ>r!s/js!s/N!ur>!'p<@7k!$@_-!uw$!t<=!u+A!$]Jh!#s37!s+/!#s4&:Q6VO4S<wf3Q;h!$]Q$X!&SD9;k!$]v&4!#sP0!$%T%x!$%T~!$%TCgO2S<y!#WsZy!-?[&LO2O3S<!,eh&!&S?x!#Wm%y!#TKHz!#Wm1!t`xD!t`T!#X?'!t`z;!t`Uh!t`L!$`k~d!tzA!,`E%_!tzM!$~RC!$}rPg!#RD+!s$,S<{!#RS~!$a|J6f9O2S<|!$b#$9!,0_,!$_4&!$au%9!}a%!$`2%!$|~,3LO2!$|t3:Q7Z!$_l$S<}!s:&;!sQ$!$au2<O2S<~!$`v+!sI0!$a7,!$|_-=0!$b}&U!$}R&;v!$|N%S=1!$|Q$!&Qm$!sq%;VQ;WQ;XfE!$a$O!s+2S=2!$aCjf0Q8Ff!0B-,!&P[1!#_EmF!#Bn$i2x!#^H%!yz%xi2y!s7&!#_4$yi2z!s7&!#RS$zi2{!s7%6!#CZ${i2|!s7&!#_4$|i2}!s7&!$Kw$}!s+$!#_Ez!{7B!#?:>RO!#A_'=!$\{&=3!#?mD!$`Y-<t!#>+'!so%4!#@UE!$zD,!#C6&!sf+!$[c&!so+!s/,!tr=!#E#/!uM/6!sP3!$_/7!#Ay'6O!t\0!tY=!tt56!s/O5!sSO3!s/F5!sJ@!#CUq!#BBE!#e,+!#7x~!#7xL7!$rv/7Q6@!#7]%!#4lr?!#4l?7!#4l<9!#dtB!#_q'2!#4l&!#4a$!#4V$!#4K$!#4@$!#45$!#4&@!#d~g!wAB!z?%!~gHv!$ly3=7!sfE8p!$ly1=!$gf&!s/,7!s84!s/b7!sAF!u24!#4O/!u2'!+C}$!u2+9!s[E!+D077]!}Z-!sq%:!t`4:!s/49!s/3!#Q/I!$n42=;!so';!t%<!tV,9!sS47!#4N~!#4N9!#k}-!#4N~!#4NJQ7W!#4O+!$j5$!#4HsA!#4H?!#m6i!#4Hd!#m6~!#m6<!+a^'L!#m6,!s;0i2~4Ap0!y6%~i304Ap5!s4$30i314Ap1!s4%1!#m6k;!#m68;!#m605YO2S=<!#m-L;Q5Y!/&W&!sb$=!#m-h5}!#d7B=<!#l{@;!/&L+Y!#l{$=!/1p9!u;%==!/&Ll}!#l{H=!/1P3S=?!#l{2;!#l{'=@!#l{h;!#l{3;!#l{'!x3%A!#l{B!vP&!#l{h!xZFA!xZ4!vG+OQ!v6g2V!|14V!|+,F!v6&B!#l{B!v6j!,Mu%!v6EB!v6=G!v6%!#8d'!/p4'!#l|,T!$>y~!$>y6!#==$!%oRP!%q2j!s/b!%q2jvQ!%pa_=C!#j$K;Q6V!%pW-Wf;Q;2O4!#j24!$Bm-!si291O4!%H7-O4O4S=D!#j7~!#j7C!,sr$eO1S=EO1O2S=F!#jDY=F!$D$&KO2O3S=G!#cJ'S=H!#jG|=F!tyH=G!$C62=I!#jJ|!tcP!#jJ,S=J!#jM|!tcQ!$C6,=K!tc+!$C6,=!%4D~!%4D\f6!#g1+!#gI+!%ea-f:O2S=M!#gE4f;O2S=N!#gG,!#g6+f<O2S=O!#fm+!#g-+f=!#g,'=0Q=1Q!%b^I=P!#Jhi!%5t/!$FX,!0C~/!#f3|!$93-!#Jo5i32!#eN%3pB2132i33!s7&4!s7$!$`h$!$E~~!$E~@!#9D$!%[}5!%]0=!%]9=!%[k'!%^%Oa!s/O!%]0=f!s84!%^zae!$#]~!$#]:W!%]~-Z!$#@%!#<T$Y!$t+,!$J=,<w!'Sx-!$JBh!#:UD!#9:D!#7wD!#6\-!%Yt~!%YtY!#vm&1Hf6!%Yn/!%Ye-f9O2S=Q!#6Q'qQ1EQ=M!%YV01Hf9!%YL'!sG$N!%th$!sF/3=!%Ww'Q=O!sF0;s!%Z>/!%Y@7!sG&9t!%Y3&!%XF~!%XF:!$N:,!#7%B!$N4a!#Z^932!#6W@!$N4~!$N40!#3K$!%S+G3!s/j!%T@N!%RdF!#j+-!%p}&!#e;'R!sx3!s8,!%R[=5!s/4!%S#F5Q!%Rlc=S!#7+'!#K?D!#ed,!#Cr~!#CrX<>Q!#Av~3nfA!}sD!$T'u!~/Y!#es~!#es;!0Ib0!#et&!s<2i344Ap08!u5$4i354Ap!$'J$35i364Ap1!s4%6!#euk!/o#85:O!$T,234O1S=TO2S=U!#e}L:Q=T!#e}%!sb%V!$T,n!sy%W!#]DCU!#f0@:!#f0'=T!#f0%!$~&:!uF$=V!#f0k=W!#f0I!$~&4=!$~&3:!#f0+Z!#f0h!/lw4:!#f0'!wC%[!#f0B!vP&!#f0h!xZF!$~&4!vG+OQ!v6g2V!|D4V!|?,F!v6&!$~&C!v6j!#f0$!v6F\!v6=G!v6%1!#f0'O!#f04P!#f0~!#f061AQ!#bQM<Q!&T&/91f<!#LN-!#M5+!s+%Wf<Q;5!'yn0O!&TCD<O2!s~/!s20!$NG-<!sh1V!sO0!#cZ3]!#cZ~!#cZC2Q!#cR&^!#cRZ^!,6S02Q1xO1O2Q92!#A}$!$H-L!#c_]^!#`=H_!$O$~!$O$/!t`P!$O$~!$O$'!t`Q!$O$~!$O$N!/KxF!$NVq99!$NV7=`!#IN~i375__x12pB013!/G<$!#fQR!&1x+!#y8$!#fB$8!&MG2;!$M2$Qf<!#Us$1H!,9,$O!&1t-;O!&L+/=Q!$O32;S!&1+/=M!&K$$!sF,v!&LF/=N!sF+!&LE';U!sI0!&L;4C!$Na-H!#WCO!s+2S=a!#Lon37!#Lu7!1gR/!#Lr-2qQ2p!#gppI!#=f$!s+$!$3g?!#L~$!#gZ~!#gZA!s%%!#V:1!&']/!$iv,=b!#Us&b!sY@!$=&1vQ:x!#Th&!so&c!sfE!$gj-!&r<$S=d!si-!#fW&!sr+!s/,!tu=9nQ!$m&+=f!sE6!#Y''!t;0g!t;=!tV5f!s/Oe!sA=g!s84b!s/Fe!sJ@!#iyq!#AXE!#hl+!#7K~!#Ys$!#7B^!&];/!$N>+!#4I~!#4I&?!#4IF!$NZi!#4Ie!#eL~!#eL01AQ!#`x-]!#`xN!z'~!z'e!$Gy$!#>H'!$Gy&!z'~!z'+A!z'G!#aHi!z'e!#aH~!#aH<!-&U-!#aH+!s<1i384Ap0!yi$38i394Ap!$e}$39i3:4Ap1!s4%:fJOOQ:Cf9O6Q:Bf=O6Q:AfAO6Q:@fEO6Q8!yN%!'_J%1!y:'YQ1Af0!'Vz<6O!4zd8!s@&!w~'O3S=hO2O2i3;1z!zx$;!tA't!tA6!tW&gO!5#~/S=i!tc0!tF-!t+%!t#1L!t#1!sc-!tC&g!u37f!0&U,!'X{$!s|&5e!tj0fO!5%j;!sE+!t&,S=j!v:+!sE+!v</k!'N>$LQ5eQ=jQ=kp+05Hp+05GO4O4Q:Gf0O6Q:Ff1O6Q:Ef5O6!s?$5eQ::Q:>g04V_!#]Q]AQ:<!'UA+!v=$fwp+05a!'UE$^Q!/6z'!s%%!-th8!#Yo0!,n11Y!#XV/4!$#JP!#^#C!,gg,!#O4B!#XI@!&vZ&92O3g02B4!'#\&!-ts$S=l!t53!svAxQ5yQ!s[+!$#wV!w?1m!ya'Hf!-4I%H!/X'$O3Q1Ef!s6$3!-@]1!#7y=f!3AW+5hO1O1!#7,%!+F14h!+F1&p+03gp+03kO6!#6^,<OD!zN$;Q:=fnfg!xG%!s$%i3<3Klb!|[$<i3=3Khs!s3$=!020'!#6B$10!02]23>3Kw!sS%>!sSE?2K!sR%?!sRE@2Kh!sR$@!sREA2Kp!sR$!04^2!sR6B2Kw!sR$B!sR?212Ui3C2FGpB213Ci3D4HGR'!s`$Di3E3_H5!s3$E!tAEF3_H4!sS$F!sSEG3_H3!sS$G!sSEH3_H!#5[$H!sSEI3_H1!sS$I!sSEJ3_H!s3$3J!sSC!s+$!xl+1!vl9@i3K3Hag!sy$Ki3L3HB!u0%L!s`+0!wN;M3Hms!wO$M!ss'N3Hfr!sf$Ni3O3HB!wa%O!ss?!t{'3M!uIH1!sL7123!sL12!sL=i3P1e!u,$Pi3Q3HCF!s3$Qi3R3HLc!s3$Ri3S4Ap05!s4$Si3T4Ap01!s4$Ti3U3_H7!u&$Ui3V3FP!zz%V!x/EW3_H6!sS$W!udG!{-Ep!{#JX3FS!tt%X!syHG!sLH!{FFY2FP!sR$Y!sxHI!sLH!{dR!tl=Z2FS!sx$Z!sRE[2FK!sR$[!sRE\2FI!sR$\!sR'!}8=]2SB!yp$]!u+%i3^2H8!sd$^!t8E_2!zI&_!sRE`2!z;&`!sREa2!#6I%a!sREb2!#6H%b!sREc2!#6G%c!sREd2!#6F%d!sREe2!#6E%e!sREf3RTC!sS$f!sS?!we%g4Wlb!#5>$gi3h3HHI!s3$hi3i3HK!#3D$ii3j2A!wO%ji3k2A!w/%k!t-+!#;m;l2A!w/%l!sREm2A!w/%m!sREn2A!w/%n!v/Eo2A!w/%o!sREp2A!w/%p!sREq2A!s2$3q!w-Er3HIN!sS$ri3s4HOUT!s4$s!uaEt5Hstrm!sU$t!tdEu3HPB!sS$u!sSEv3HHD!sS$v!sSEw3HPV!sS$w!sSEx2HW!sR$x!sREy2H!#4V$y!sREz3Hs!#BW$z!w<E{3Hol!sS${i3|3Hao!s3$|!w;E}4Eout!sT$}!sTE~3E!'5i$3~!u8D402LhpB0140!sRE12L!uc$41!sRE22Lw!sR$2!v7D432HC!sR$3i443HGR!s3$4i452MF!s2$5!t?E63HAG!sS$6!sSE73HR!z$$47!sSE83HR!tn%8!sSC!wcD492Z!xe$49!sRE:2Zi!sR$:!sRE;2Zs!sR$;!sRE<2C!xb%<!usE=2C!xb%=!sRE>2C!xb%>!xbE?4HGR!s`$4?i4@2MP!s2$@!t4EA2M!}V$4!#LZD4B4Hag!yY%B!sTEC5Hpend!sU$C!sUED5Hlen!w<%D!sUEE3Har!sS$!#MHD4F3Hsc!sS$!#EG'!#@d;4G4Elb!tV%Gi4H3E!#Qt$4H!xyEI3E!#Qt$4I!sSEJ2H!}Q%J!sREK2HB!sR$K!u6+0!u6;L2P2!sR$Li4M2P1!s2$Mi4N3P!'MX$4Ni4O3P!'Mt$4Oi4P4Hsp!v>%Pi4Q2Hb!s2$Qi4R5Hroom!s5$Ri4S3HBI!s3$Si4T4Hret!s4$Ti4U3HA!y1%Ui4V3HD!sN%V!u8$Ri4W3!t1'Wi4X3ra'!s3$Xi4Y1X!s1$Yi4Z1!t9%Zi4[2m!t{%[i4\4reg!vv%\o").
Qed.

(** * Two DI facts over the same m1, and deflate()'s frame across a change outside it (DflA6a_E's) *)
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD S p zp ds sp K FR).
Lemma di_agreeT : forall m1 m M X X', DI m1 m X -> DI m1 M X' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GD m M.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros m1 m M X X' HDI HDI'.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & (_ & _ & _ & _ & Eo & Ho & _)) & _).
  pose proof HDI' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG' & _ & _) & (_ & _ & _ & _ & Eo' & Ho' & _)) & _).
  intros x Hx. rewrite (HAG' x); [| intros Hin; apply Hx; exact (GDo_GD _ _ _ _ _ _ _ _ _ Hin ltac:(lia))].
  symmetry. apply HAG. intros Hin. apply Hx. exact (GDo_GD _ _ _ _ _ _ _ _ _ Hin ltac:(lia)).
Qed.

Lemma gd_frameT : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges GD x -> ~ (SP <= x < sp).
Proof using HH. intros x Hx. exact (out_GD _ _ _ _ _ _ _ _ _ _ _ HH x Hx). Qed.

Lemma frame_keepT : forall (m M : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (regs0 : bvmap 5 word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m M -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ (SP <= x < sp)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M.
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m M F regs0 Hag HFo HFR HSPL.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold DEFL_FR6a, HIGHMEM_LO in *. unfold FRMSD, SPLD, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split; repeat split;
    (eapply cell_agree_out; [exact Hag | intros x Hx Hin; apply (HFo x Hin); cbn in Hx; lia | lia | lia | eassumption]).
Qed.

(** * The both code's zlib trailer: putShortMSB twice (l.102361, l.102367), then flush_pending *)
(* the registers between the trailer's runs: sp, the shadow base, S, and the four the code keeps across the calls
   (s2 = wrap's address, s7 = its shadow byte, s6 = adler's address, s4 = its shadow byte) *)
Definition TMID (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 48) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 48) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880).

Local Ltac tm_run dirs rds vbx pvx :=
  run_cfg dfCA8 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat);
                 (18, EAdd (EVar 32%nat) (ELit 48));
                 (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880));
                 (22, EAdd (EVar 35%nat) (ELit 96));
                 (20, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880))]
    120%nat dirs rds vbx pvx.
Local Ltac tm_run_open dirs rds vbx pvx :=
  run_cfg_open dfCA8 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat);
                 (18, EAdd (EVar 32%nat) (ELit 48));
                 (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880));
                 (22, EAdd (EVar 35%nat) (ELit 96));
                 (20, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880))]
    120%nat dirs rds vbx pvx.

Local Ltac tmid_via HM Hfr :=
  let Q2 := fresh "Q2" in let Q21 := fresh "Q21" in let Q19 := fresh "Q19" in let Q18 := fresh "Q18" in
  let Q23 := fresh "Q23" in let Q22 := fresh "Q22" in let Q20 := fresh "Q20" in
  pose proof HM as (Q2 & Q21 & Q19 & Q18 & Q23 & Q22 & Q20); unfold TMID;
  repeat split; [rewrite (Hfr 2%bv eq_refl); exact Q2 | rewrite (Hfr 21%bv eq_refl); exact Q21
                | rewrite (Hfr 19%bv eq_refl); exact Q19 | rewrite (Hfr 18%bv eq_refl); exact Q18
                | rewrite (Hfr 23%bv eq_refl); exact Q23 | rewrite (Hfr 22%bv eq_refl); exact Q22
                | rewrite (Hfr 20%bv eq_refl); exact Q20].

(* D_TRL -> the first call: putShortMSB(s, adler >> 16), ra = +0x2c5c *)
Lemma tr_zl1T : forall regs m1 m X, DI m1 m X -> AF m -> TREG regs -> flush = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 1 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_TRL) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_putShortMSB) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ TMID R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) / 2 ^ 16)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c5c)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 18; 20; 22; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  intros regs m1 m X HDI HAF (P2 & P21 & P19 & P12 & P11) F4 W1 Had. open_t HDI HAF.
  assert (Hb1 : 0 <= cs_adler (ds_strm X) / 2 ^ 16 < 2 ^ 16)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite W1 in C48. unfold dstg_pc.
  tr_run_open (@nil (Z * expr)) [false; false; false; true; true]
    [RVal (ELit 0); RVal (ELit 1); RVal (ELit 0); RVal (EVar 36%nat)]
    [(36%nat, 2 ^ 32)] [cs_adler (ds_strm X)].
  (*               (proof only): the open-assert obligations, then run_cfg's post step one sentence per goal (3) *)
  6: ob_acc. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: dfl_post. 2: dfl_post. 1: dfl_post.
  all: gd_fin.
  exists R. split; [exact Hms|].
  split; [unfold TMID; repeat split; reg1 HR Hfr|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* the first call's return -> the second call: putShortMSB(s, adler & 0xffff), ra = +0x2c74 *)
Lemma tr_zl2T : forall regs m1 m X, DI m1 m X -> AF m -> TMID regs ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c5c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_putShortMSB) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ TMID R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) mod 2 ^ 16)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c74)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  intros regs m1 m X HDI HAF (P2 & P21 & P19 & P18 & P23 & P22 & P20). open_t HDI HAF.
  assert (Hb2 : 0 <= cs_adler (ds_strm X) mod 2 ^ 16 < 2 ^ 16) by (apply Z.mod_pos_bound; lia).
  assert (Z96l : rdn s6a_segs m (zw (strm + 96)) 2 = Some (Z_to_le_bytes 2 (cs_adler (ds_strm X))))
    by exact (rdn_firstn s6a_segs m 8 (zw (strm + 96)) _ 2 Z96 ltac:(lia)).
  tm_run_open [true] [RVal (ELit 0); RVal (EVar 36%nat)] [(36%nat, 2 ^ 16)] [cs_adler (ds_strm X) mod 2 ^ 16].
  (*               (proof only): the open-assert obligations, then run_cfg's post step one sentence per goal (3) *)
  6: ob_acc. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: dfl_post. 2: dfl_post. 1: dfl_post.
  all: try solve [eapply symex_read_le; [exact Z96l | reflexivity]].
  all: gd_fin.
  exists R. split; [exact Hms|].
  split; [unfold TMID; repeat split; reg1 HR Hfr|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* the second call's return -> flush_pending(strm), ra = +0x2c7c *)
Lemma tr_zl3T : forall regs m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> TMID regs ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c74)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ TMID R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c7c)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  intros regs m HSPL (P2 & P21 & P19 & P18 & P23 & P22 & P20). open_regs.
  unfold SPLD, DEFL_FR6a in HSPL.
  pose proof HSPL as (L56 & L64 & L72 & L80 & L88 & L96 & L104 & L112 & L120 & L136 & L144).
  unfold cell in L56, L64, L72, L80, L88, L96, L104, L112, L120, L136, L144.
  tm_run (@nil bool) [RVal (EVar 35%nat)] (@nil (nat * Z)) (@nil Z).
  all: try solve [spill_rd].
  all: gd_fin.
  exists R. split; [exact Hms|].
  split; [unfold TMID; repeat split; reg1 HR Hfr|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(** * FINISH, wrap 1: the zlib trailer (putShortMSB(adler >> 16), putShortMSB(adler & 0xffff)), to the flush_pending call *)
Lemma tr_zlA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> TREG regs -> flush = 4 ->
  ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending X -> ds_pending X + 4 <= PBL ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs (dstg_pc D_TRL) m s6a_rom) (mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M s6a_rom)
    /\ DI m1 M (ta_post X) /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ TCALL R regs.
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses *)
  intros regs regs0 m1 m X HDI HAF HFR HSPL HT F4 W1 Had Hp0 Hp4.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AK & _).
  (* the callee's 16 bytes below deflate()'s frame: K and the frame are multiples of 16 and the frame is below K *)
  assert (Hroom : sp - K + FB_FRAME6a <= SP <= sp - FR).
  { pose proof (Z.div_mod K 16 ltac:(lia)) as EK. rewrite AK in EK. unfold FB_FRAME6a, DEFL_FR6a in *. lia. }
  assert (Hb1 : 0 <= cs_adler (ds_strm X) / 2 ^ 16 < 2 ^ 16)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hb2 : 0 <= cs_adler (ds_strm X) mod 2 ^ 16 < 2 ^ 16) by (apply Z.mod_pos_bound; lia).
  (* the first run and the first call *)
  destruct (tr_zl1T regs m1 m X HDI HAF HT F4 W1 Had) as (R1 & Hms1 & HM1 & A10 & A11 & A1 & Hfr1).
  pose proof HM1 as (Q2 & _).
  destruct (call_psmT R1 m1 m X ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c5c)) : word) SP (cs_adler (ds_strm X) / 2 ^ 16)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) Hp0 ltac:(lia) Hb1 Hroom A10 A11 A1 Q2)
    as (R2 & m2 & Hms2 & HDI2 & HAF2 & Hfr2 & _).
  destruct (frame_keepT m m2 GD regs0 (di_agreeT m1 m m2 X _ HDI HDI2) gd_frameT HFR HSPL) as (HFR2 & HSPL2).
  assert (HM2 : TMID R2) by (tmid_via HM1 Hfr2).
  (* the second run and the second call *)
  destruct (tr_zl2T R2 m1 m2 _ HDI2 HAF2 HM2) as (R3 & Hms3 & HM3 & B10 & B11 & B1 & Hfr3).
  destruct (psm_keepsT X (cs_adler (ds_strm X) / 2 ^ 16)) as (_ & _ & _ & Ks & _).
  rewrite Ks in B11.
  pose proof HM3 as (Q2' & _).
  destruct (call_psmT R3 m1 m2 _ ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c74)) : word) SP (cs_adler (ds_strm X) mod 2 ^ 16)
              HDI2 HAF2 ltac:(apply ret_ok_even; reflexivity)
              ltac:(rewrite pending_psmT; lia) ltac:(rewrite pending_psmT; lia) Hb2 Hroom B10 B11 B1 Q2')
    as (R4 & m4 & Hms4 & HDI4 & HAF4 & Hfr4 & _).
  destruct (frame_keepT m2 m4 GD regs0 (di_agreeT m1 m2 m4 _ _ HDI2 HDI4) gd_frameT HFR2 HSPL2) as (HFR4 & HSPL4).
  assert (HM4 : TMID R4) by (tmid_via HM3 Hfr4).
  (* the third run *)
  destruct (tr_zl3T R4 m4 HSPL4 HM4) as (R5 & Hms5 & HM5 & C10 & C1 & Hfr5).
  assert (Eta : putShortMSB (putShortMSB X (cs_adler (ds_strm X) / 2 ^ 16)) (cs_adler (ds_strm X) mod 2 ^ 16) = ta_post X).
  { rewrite <- (ta_post_eq X Had). unfold wrap32. rewrite Z.shiftr_div_pow2 by lia.
    change 4294967295 with (Z.ones 32). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
    rewrite (Z.mod_small (cs_adler (ds_strm X) / 2 ^ 16)) by lia. reflexivity. }
  rewrite Eta in HDI4.
  exists R5, m4.
  split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans;
            [exact Hms3 | eapply mstepsF_trans; [exact Hms4 | exact Hms5]]]]|].
  split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
  pose proof HM5 as (T2 & _ & _ & T18 & T23 & _).
  unfold TCALL. split; [exact C10|]. split; [exact C1|]. split; [exact T2|]. split; [exact T23|]. split; [exact T18|].
  intros r Hr.
  transitivity (getr R4 r); [apply Hfr5; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  transitivity (getr R3 r); [apply Hfr4; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  transitivity (getr R2 r); [apply Hfr3; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  transitivity (getr R1 r); [apply Hfr2; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
