(* The second helper module of DStA6a_U. fc2A_b1 .. fc2A_b7 are the seven cases of DStA6a_U.fc2A (the tests from
   deflate_stored+0xdbc: left >= min_block, flush == 0, left == 0 && flush != 4, avail_in != 0), each with fc2A's
   statement word for word plus the case's premises; DStA6a_U proves fc2A from them. The head (Requires, Section preamble,
   small lemmas, Ltacs, the open-assert block), the Definitions m6_hA, FLEFTA, FCONDA and the fc2 Definitions, lemma and
   Ltacs are DStA6a_U's, word for word. *)
(* zlib 1.4 walk (frame 320, DStA6a_1's 1.4 SPLA / HREGSA) *)
(* walked on the both image (frame 240, HREGF): f0A +0xd08 -> +0xd38, fbA -> +0xd80, fc1A -> +0xdbc, fc2A -> +0xe2c / +0xf24, fdA -> _tr_stored_block (ret +0xec4). *)
(* (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the fin's walks before the stored block: high_water (+0xf8c -> +0xfbc, f0A), have = MIN(pending_buf_size - ((bi_valid + 42) >> 3), MAX_STORED) and min_block (+0xfbc -> +0x102c, fbA), the block test (+0x102c -> +0x10a4 or the epilogue +0x1268 with a0 = 0, fcA), and len / last into the _tr_stored_block call (+0x10a4 -> _tr_stored_block, ret +0x1114, fdA); deflate_stored_fin through names (FIN2A). U: DeflStored6u_7 / _9. Kit: DStA6a_1's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (* open-assert closers, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (* keep_arith (prune_arith_ctx), no lia override *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_Uh2 () := KReplay.lz_vm "#%QxC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DStA6a_1?DSTORED_FRAME6a!t2w<!t2,!t/p:!v;&A6a4AF!u2y4SPLA!t#vP5HREGF!zq25Logic2eq00C8!zi[PropExec4getrK!|ED!}Z>1Z!}S/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!}rk:!}r&Blk3MINC>!zOn!xK%Uh23FXG4Walk5m6_hAC!#4#w9ds_w_size!u;~Walk6FLEFTA!zl83and00C56Stdlib6ZArith6BinInt1Z2le!yw@1!s`>t!sB<3pow!vry;cs_avail_in!t0y7ds_strmC!vl8notI!vN?!w0=8ltb_spec!#;N;8BoolSpec!sl>3ltb!sg<4bool00K!xv<!x<=>pow_pos_nonnegI!#3]<!tj=:pow!sf&K!#67:1!u3<:comparison!t2>7!sL%eK!uz<list01I4!sg&9micromega:ZM!s1';!s|%!yJ$!#@#=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!uvG3!sj<!#FE&2!t~I3!x:<8B!t;&C!{'@CZ!sT$Checker_soundK!~yA1!sxA=!sx0C!{?<4find!{|@3!sD@!#45<3add!sC=div!sC=sub!#C59x00I!#@vZ4LibA5ExecF7mstepsF!#J`o6Segs6a8s6a_segs!#E-emkst!tpu7s6a_rom!#Bn~alk5fc_pc!#Af~alk6FCONDA!|;B2!#GC^9!#GC$Tac6reg_in!#:OA!t;`7BitsLib2BR!#R;xF!}K>mul!#Bgx>ds_lit_bufsize!uPyRZ!#Ir}ind!#G-z7ds_prev!t+}head!t+y<ds_hash!#M1$!{^f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_buf!uaf5cell!x>i8p!#44%!#9u;3nat!#G?=!sE$1!zwl6ZIface7arr_len!s~xge!~hi6p!#6`$!srjhea!z|aZ!#4P&z!#4Pq6p!#X?$!tkg9zsl_inpu!#EYn<DeflBlkApi6a:zsl_outA!#gxo!#>Q+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_ou!#bx<6of_natC!#Ts;length!#A/x:cs_out_!#C>{<!#dL'!#AEb!vn'5zp!#e@{8cs!#31s!yr,5dsh_K!t%x9dsh_flush!#v,x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#D'd!|-'8z!#Dy&!#y{mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#tX75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!$'sA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T_e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!vg_!$2j,6szwrap!#EIxCds!#ZK-_!#h#{5UBT_dI!t%m7TrApi6a3UBT!#t0o!t#'6ubt_S1!t$|8!#NR<modulo!tHv9ubt_strm1!t'~m8!t'v7ubt_pb!u-w8ubt_win1!#Gq_@DeflSlow6_1_free6wf_wsz!s{ulbs!}Yx8apart_ij!$$w5;ZifyClasses;rew_iff_rev!#BI2Peano2lt!siB5mkrelI!#e;?!$4b34Znat5Nat2Z6inj_!$;v4!sH-9i!$6y&!tY69SatDivModCZ_div!sP&!sWJmod!sW2!#87^FillWinMem5!wF$!vp,5Lists7ListDef3nth!$4=<prod00!z&e!#^{%!z&$:zr_!#Qx%K!tGA1!$,?8or!$5x7!$3K13!sIE7!{Vn4DS6a9ds6a!$?|<6eq_in!#}z<7add_0_r!#S8g<zsl!$Ba+!t]78!t]%_r!$@T=eb!sC=eqb!#`n;4and!sD>negb!#Me<2!v@=eqb_neq!#;&<eqb_!sF?leb_gt!$-w~alk:fcond_specK!}-:6Forall02I!#G>^!#CU$8sidecon!}a_!st/c_deno!#c__!$0f+3mkE!xw<3app!t5i6NoVa!#wt`!ss,2F0!usjF0'K!xOo1K!$bX?5Instr;branch_!sX$6K!#JNh4e!$By%!tNR1!tNp!uvU2!tNp!vlq=!stp;!stp3!$Vn?3!{<p5!u0p:!stp<!z0T5!#TPi2ed!$LWE6!$L5H!$IB<4la!#?z=8eq!$X]A7reflec!$SKH7!#CY75Fals!$laq!#Y$$Sym6sh0_rd!$I$d3rdn!$PdC1!$ry:?!s<26BvBase=bytes_le_to_Z!#9lh=symex_read_le!xI<9mod_small!#MmA9and_morph!sOB6eq_iff!#ED8!#OA$f!t;C6mkapp2!sLB3in!#P^68ZifyInst7Inj_Z_Z!#P?D!#?ha!}f-<!#_8$!vq%!#KDD6!#H$<opp!sf6!$^W:!$WoD5Psatz!#31E!sO&2!tLN1!#F`B1!#Eje9scs!#Ekn=!tj%_o!#Vl$!szh7pins_okI!#9tn!#RGE4!#9ejv!v#j8vb_go!#H[k8f!sup7rg!su$!#N6e6!#Wm$!#se]!sr5!#=><7div_mo!#=A<=mod_pos_boun!sMBneg!sM25!#6?$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3eJ4!{;>3Pol!$gqE!sp&5!sOK7!|VE5!#4Ve7flat_ok!#RO<snd!t6f6sok!t5@fs!#6$i8!|=&!}4]!$eq,6acc_in!sqg<rng_acc_litZ!#Zm~alk4FRsd!t2~Walk3FRs!u=~!u=&zd!#=pM3!ui~!ui&z!t1~!t1&!$U@_7!{n%F7accs_ok!srg8run_accs!#9+e3cfg01!#:ie5aview0!#^5i;entry!%<w$!vQg<symexF!$v:%!ude9sym!%>e%!v[g6s!uf$!$tm]!ti8!#fKf3run!%//=N00!$4?@;bv_unsigned!sPA5bv_eq!#<2freg!|zc!w_+_reg!#Dgjchang!$ca`!st-sr_pi!$g5`!}r'sr_i!#?<ginv!w?i4s_pc!snf9mem!#O^d!vF+_lo!%4a:x01!#u{;tra!woh6s!$c|$!t679False_in!yvj:!$zm$_sub!sw_!$#-,!#X,%32_u64".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_O. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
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
Local Abbreviation SP := (sp - 240).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4480) 4480.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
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

(* keep only the Z-arithmetic facts before a whole-context div_mod_to_equations / lia; the port's
   tactic stays the fallback *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | ~ ?A => is_arithZ A
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith := LiaFastL.prune_arith_ctx.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

Local Ltac side_closer :=
  try solve [ assumption
            (* shadow-address divisions first, over the Z-arithmetic context *)
            | lazymatch goal with |- ex _ => fail | |- context [_ / 2 ^ 3] => div_lia0 end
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
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

(* the disjunctive facts hidden while symexF
   runs (unhidden right after) *)
Local Definition fp_hid (P : Prop) : Prop := P.
Local Ltac fp_hide :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | fp_hid _ => fail
             | context [_ \/ _] => change (fp_hid P) in H
             end
         end.
Local Ltac fp_unhide := unfold fp_hid in *.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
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

Lemma cell_write_same_eq : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4 by lia; reflexivity
        | rewrite mod8_off by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | lazymatch goal with |- context [ds_pending_buf_size ds - 5 <? ds_w_size ds] =>
            destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds));
            repeat (rewrite (szwrap_small 32) by lia); lia end
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 240, HB1 : sp - 240 + 240 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSTORED_FRAME6a in H.

Lemma wbytes_localA : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FR6a, DSTORED_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSTORED_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localA; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Abbreviation FRMSA := (DStA6a_1.FRMSA sp).
Local Abbreviation SPLA := (DStA6a_1.SPLA S ds flush sp).
Local Abbreviation HREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.HREGSA S sp).

(* the facts a run reads: DI and AF on the run's memory, the frame's spills, the loop's registers *)
Local Ltac open_m HDI HAF HSPL HRG :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L48 & L56 & L32 & L24 & L40 & L72 & L120 & L88 & L128 & L16 & L64 & L96 & L104 & L8
                      & L80);
  unfold cell in *;
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2);
  let U := fresh "U" in pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U;
  pose proof (ubt_S1 _ _ U) as US1; pose proof (ubt_S8 _ _ U) as US8; pose proof (ubt_strm1 _ _ U) as UT1;
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; pose proof (ubt_win1 _ _ U) as UW1;
  clear U;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

(* a lw-loaded value compared unsigned: for values >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.


(* both: the fin's stops: have (+0xd38), the block test (+0xd80), min_block's join (+0xdbc),
   len (+0xe2c), _tr_stored_block's return (+0xec4), flush_pending's return (+0xf00), the epilogue (+0xf24), and the
   callees *)
Definition dsCAu : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd38)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd80));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xe2c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xec4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf00));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Ltac run_genu pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAu in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the open-assert block of the placed ASan InitBlk6a, word for word *)
(* the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as Lib/L1SymSplitE1 does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open_genu pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAu in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac u_norm := rewrite ?DStA6a_I.szw_m64l, ?DStA6a_I.szw_m64r, ?DStA6a_I.szw_szl, ?DStA6a_I.szw_szr, ?DStA6a_I.szw64_m32.

Local Ltac shd_close :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with H1 : amem_rng ?a ?n, H2 : amem_rng ?b ?k |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n b k x lo hi H1 H2); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end
            | match goal with H1 : amem_rng ?a ?n |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n a n x lo hi H1 H1); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end ]
  end.
Local Ltac open_amem :=
  let AS1 := fresh "AS1" in let AS6 := fresh "AS6" in
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).

Local Ltac m_side :=
  try u_norm;
  first [ repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | rewrite !Z.mod_small by lia; lia
        | change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
        | u64_side ].

(* ubsan's signed-overflow test on a 64-bit add / sub: the two 0 / 1 flags agree *)
Local Ltac ovf_side :=
  lazymatch goal with
  | |- (if _ <? _ then 1 else 0) = (if _ <? _ then 1 else 0) =>
      rewrite ?(szwrap_small 64) by lia;
      repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
      first [reflexivity | exfalso; lia]
  end.

Local Ltac regM HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; try u_norm;
            first [ f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; repeat (rewrite (szwrap_small 32) by lia);
                    rewrite ?Z.mod_small by lia; lia
                  | f_equal; change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity] ] end ].

(* a register whose value is a 0 / 1 test of two known Z's *)
Local Ltac reg_bit HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; try u_norm; f_equal;
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
    first [reflexivity | exfalso; repeat (rewrite (szwrap_small 32) in * by lia); rewrite ?Z.mod_small in * by lia; lia]
  end.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Abbreviation HREGF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_P.HREGF S sp).

(* the fin's registers (HREGF) as the facts open_m reads *)
Local Ltac f_open HDI HAF HSPL HRF regs :=
  let P8 := fresh "P8" in let P24 := fresh "P24" in let P18 := fresh "P18" in let P9 := fresh "P9" in
  let P20 := fresh "P20" in let P26 := fresh "P26" in let P2 := fresh "P2" in let P21 := fresh "P21" in
  let P22 := fresh "P22" in let P19 := fresh "P19" in
  pose proof HRF as (P8 & P24 & P18 & P9 & P20 & P26 & P2 & P21 & P22 & P19);
  let HRG0 := fresh "HRG0" in
  assert (HRG0 : getr regs 8 = zw S /\ getr regs 24 = zw 2147450880 /\ getr regs 18 = zw (S / 2 ^ 3 + 2147450880)
                 /\ getr regs 9 = zw (S + 152) /\ getr regs 20 = zw ((S + 152) / 2 ^ 3 + 2147450880)
                 /\ getr regs 22 = zw (S + 5952) /\ getr regs 26 = zw (S + 40)
                 /\ getr regs 19 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr regs 2 = zw SP)
    by (split; [exact P8|]; split; [exact P24|]; split; [exact P18|]; split; [exact P9|]; split; [exact P20|];
        split; [exact P22|]; split; [exact P26|]; split; [exact P19 | exact P2]);
  open_m HDI HAF HSPL HRG0.

Local Ltac f_fin tag :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    split; [unfold DStA6a_P.HREGF; repeat split; regM HR Hfr|];
                    repeat (split; [first [regM HR Hfr | reg_bit HR]|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U-MS" tag g end;
            match goal with |- ?g => idtac "FIN-U" tag g end; fail ]
  end.

(* the Definitions fc2A's statement and its cases name, as in DStA6a_U *)
Definition m6_hA (s : deflate_state) : Z := MIN (ds_pending_buf_size s - Z.shiftr (ds_bi_valid s + 42) 3) MAX_STORED.
Definition FLEFTA (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCONDA (s : deflate_state) : bool :=
  (MIN (m6_hA s) (ds_w_size s) <=? FLEFTA s)
  || ((negb (FLEFTA s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFTA s <=? m6_hA s)).

(** * +0xdbc (both): left >= min_block ? +0xe2c (the block, `+0xdc0 bgeu`) : flush == 0 ? return need_more
    (`+0xdc8 beqz a7`) : (left == 0 && flush != 4) ? return need_more (`+0xde0`) : avail_in != 0 ? return need_more
    (`+0xe18`, with ubsan's null / alignment tests on strm) : have < left ? return need_more (`+0xe28`) : +0xe2c.
    The returns reach the epilogue +0xf24 with a0 = 0 *)
Definition fc_pc (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if FCONDA X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xe2c)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24)) : word).

(* FCONDA by the code's order of tests (a small context: no memory facts) *)
Lemma fcond_spec : forall X,
  0 <= FLEFTA X -> MIN (m6_hA X) (ds_w_size X) <= m6_hA X ->
  FCONDA X = if MIN (m6_hA X) (ds_w_size X) <=? FLEFTA X then true
             else if flush =? 0 then false
             else if (FLEFTA X =? 0) && negb (flush =? 4) then false
             else (cs_avail_in (ds_strm X) =? 0).
Proof using .
  intros X H0 H1. unfold FCONDA.
  destruct (Z.leb_spec (MIN (m6_hA X) (ds_w_size X)) (FLEFTA X)); destruct (Z.eqb_spec flush 0);
  destruct (Z.eqb_spec (FLEFTA X) 0); destruct (Z.eqb_spec flush 4); destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0);
  destruct (Z.leb_spec (FLEFTA X) (m6_hA X)); cbn [orb andb negb]; first [reflexivity | exfalso; lia].
Qed.

(* the test at +0xde0: (flush != 4) & (left == 0), from a7 - 4 and a seqz *)
Local Ltac land_side :=
  lazymatch goal with
  | |- context [Z.land (if 0 <? ?v then 1 else 0) (if ?a <? 1 then 1 else 0)] =>
      let E1 := fresh "E1" in
      assert (E1 : (0 <? v) = negb (flush =? 4))
        by (let E := fresh "E" in
            assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia;
            destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity);
      rewrite E1;
      destruct (Z.ltb_spec a 1); destruct (Z.eqb_spec flush 4); cbn;
      first [reflexivity | discriminate | lia | exfalso; lia]
  end.

Local Ltac fc2_run X dirs rds :=
  run_genu (DStA6a_O.PHQ ++ [(10, EVar 36%nat); (11, EVar 37%nat); (13, EVar 38%nat); (17, EVar 34%nat)]) 40%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)]
    [MIN (m6_hA X) (ds_w_size X); m6_hA X; FLEFTA X; cs_avail_in (ds_strm X)];
  try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
Local Ltac fc2_run_open X dirs rds :=
  run_open_genu (DStA6a_O.PHQ ++ [(10, EVar 36%nat); (11, EVar 37%nat); (13, EVar 38%nat); (17, EVar 34%nat)]) 40%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)]
    [MIN (m6_hA X) (ds_w_size X); m6_hA X; FLEFTA X; cs_avail_in (ds_strm X)].

(* FCONDA X in one case of fc2A: fcond_spec, then the case's facts *)
Local Ltac fc_bool X Hl Hmb :=
  rewrite (fcond_spec X (proj1 Hl) (proj2 Hmb));
  repeat first
    [ match goal with H : ?a <= ?b |- context [?a <=? ?b] => rewrite (proj2 (Z.leb_le a b) H) end
    | match goal with H : ?b < ?a |- context [?a <=? ?b] => rewrite (proj2 (Z.leb_gt a b) H) end
    | match goal with H : ?a = ?b |- context [?a =? ?b] => rewrite (proj2 (Z.eqb_eq a b) H) end
    | match goal with H : ?a <> ?b |- context [?a =? ?b] => rewrite (proj2 (Z.eqb_neq a b) H) end ];
  cbn [negb andb orb]; reflexivity.

Local Ltac fc_fin tag :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    split; [unfold DStA6a_P.HREGF; repeat split; regM HR Hfr|];
                    split; [first [intros Hx; discriminate Hx | intros _; repeat split; regM HR Hfr]|];
                    split; [first [intros Hx; discriminate Hx | intros _; regM HR Hfr]|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-FC" tag g end;
            let t := type of HR in idtac "HRVAL" tag t; fail ]
  end.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b1 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) <= FLEFTA X ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
    assert (Hc : FCONDA X = true) by fc_bool X Hl Hmb.
    rewrite Hc. cbv beta iota.
    fc2_run_open X [true] (@nil (option expr)).
    (* the six open asserts, one sentence each *)
    6: (fp_hide; obF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    (* sc: 1 goals, in goal ranges *)
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    1: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2A" g; fail end.
    fc_fin 1.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b2 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
      assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
      rewrite Hc. cbv beta iota.
      fc2_run_open X [false; true] (@nil (option expr)).
      (* the six open asserts, one sentence each *)
      6: (fp_hide; obF_acc; try fp_unhide; scm).
      5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
      4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
      3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
      2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
      (* sc: 2 goals, in goal ranges *)
      1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
      1-2: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2B" g; fail end.
      fc_fin 2.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b3 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X = 0 ->
  flush = 4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p FF_p AZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof FF_p as FF. clear FF_p.
  pose proof AZ_p as AZ. clear AZ_p.
          assert (Hc : FCONDA X = true) by fc_bool X Hl Hmb.
           rewrite Hc. cbv beta iota.
           fc2_run_open X [false; false; false; false; false; false; false; false; false]
             [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat)].
           (* the six open asserts, one sentence each *)
           6: (fp_hide; obF_acc; try fp_unhide; scm).
           5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
           4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
           3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
           2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
           (* sc: 14 goals, in goal ranges *)
           1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
           12-14: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           1-11: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2C" g; fail end.
           fc_fin 3.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b4 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X = 0 ->
  flush = 4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <> 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p FF_p AZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof FF_p as FF. clear FF_p.
  pose proof AZ_p as AZ. clear AZ_p.
          assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
           rewrite Hc. cbv beta iota.
           fc2_run_open X [false; false; false; false; false; false; false; true]
             [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           (* the six open asserts, one sentence each *)
           6: (fp_hide; obF_acc; try fp_unhide; scm).
           5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
           4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
           3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
           2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
           (* sc: 12 goals, in goal ranges *)
           1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
           12: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           1-11: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2D" g; fail end.
           fc_fin 4.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b5 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X = 0 ->
  flush <> 4 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p FF_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof FF_p as FF. clear FF_p.
        (* left == 0, flush != 4: return *)
        assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
        rewrite Hc. cbv beta iota.
        fc2_run_open X [false; false; true] (@nil (option expr)).
        (* the six open asserts, one sentence each *)
        6: (fp_hide; obF_acc; try fp_unhide; scm).
        5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
        4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
        3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
        2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
        (* sc: 3 goals, in goal ranges *)
        1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
        1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
        all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2E" g; fail end.
        fc_fin 5.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b6 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  ltac2:(KReplay.run1z (kr_t_DStA6a_Uh2 ()) [] "#97%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008PS1Ef2f1f0O<g00:1S1F!s]:Q1DQ1Ef2O8g00;LS1G!sO%!sF$5flush!sN$f3O5g00<eS1H!sH&spf6O3g00>?S1I!uR%>YS1Jf7g00?`S1KQ!v\$@CS1L!vJ$!vo$MO1S1Ng00@aS1Og00A=S1PQ15Q1NO2dO3O2g00A`S1Qg00BjS1Rg00DBS1Sf4O1g00EgS1Tf4O1O2O1O3Q!tL$Q1Jf8Q!tB$Q1LQ11!t=&UO1S1VQ1OQ!t3&V!t3&Q1QQ1Sf5O1!sk19!sk12!s+$!xT&WO1S1XO1S1Y!sx-Y!sx,g00GGS1Zf6!s}3:!s}1!yA$[O1S1\!sp-\!sp,!wE'O1!w'$HmS1]g00IHS1^g00IdS1_Q1Zf8O1!vO$JBS1`!s7&g00J^S1aQ!w>&!u4&b!tK'!s%+!s?&cO1S1dO1S1eO1S1fO2S1gO2O2Q1]Q1^!s]$3O1Q1Sf9O1O2!s:$!s2$!sx4!s%8!s|$h!v0$!s$0S1iO1S1jO1S1k!t>/_g00K;S1lg00L]S1mf:!sV%nO2Q1`Q1nQ1aQ!uG&!|z$oO2S1p!sj+`Q1_Q1Tf;!t}%`!s2&Q!uM'!vH$<O1Q1RQ1S!s0%Tf<!yi$2g00N;S1qQ1Ig00NTS1r!wT'Q1_O3S1sO1S1tQ!sI$Q1rQ1Zf>O1!sC$O1!s:'lQ1mf?O1!s?&g00O2S1uQ1Tf@!vk%@!x&&OTS1v!tt&!sA/!w-&!s9$T!sT+P8S1w!sQ3O3Q!s;%A!s;%A!sS'US1xQ!t++B!sD%B!t+-!s9$T!s9'!wF&Q1xQ1rf!s@$D!sZ%DO1n010!s#$20000S1y!sk&y!sF&O2O2f1!t9&C!s]%C!tW&Q5S1z!t''!s{$!sc&!t//!sP%PS1{!xK$!xC$|!x<'bO2S1}!si'o!x5&_Q1pO2!#69&~!s/&20!sN'bO2S21g00R8S22g00RTS23!t,%f1O3pB0000i202HapB0120S24Q21Q22!si'!t-+pB1!sF$5Q!to&fO2S26Q!td,f!td,g!td+27!s/'8!t#&!tO&f!tO,!tI'9!tI1g!tI3:f1g00S8S2;g00SRS2<g00T8S2=!ue'O2Q1}eS2>O1S2?Q27f4Q!s3%@Q1~p-0Q1rg00TYS2Ag00U9S2BO1g00UeS2CQ!s3&VES2D!xr$O2S2Eg00VcS2FQ1r!sE$WAS2Gg00WeS2H!s;'XPS2Ig00XoS2JQ2Jg00YOS2Kg00YoS2LQ!sQ&Q2IQ!sG$Q!sB$ZSS2M!sB:[7S2N!u#%[bS2O!|h$_O2S2Pg00\ES2Qg00\lS2R!sA$3O2S2SO4g00]OS2TO7S2Ug00]oS2V!t27f3O6S2WO7g00^SS2XQ2JO1Q!t_9Q!tZ$Q!tJ$_5S2YQ2SO4Q!t5%ZO8g00_\!s_,KO2S2[g00`>f0f2Q2;Q1xg00a0S2\O2S2]Q1I!s9&Pf0f2O2Q2\O3dg00b<!ua%f1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yo$4i254__p!s4%5!xr%!#6#'f0O2S2_f!}H'!s0$S2`!z8-4!s+$5f0!~;&K!#6J%!s2&f?O3i267__arith!tP$6i277__sat21!s7$7i28!s7%19!s7$8i29!s7&8!s7$!s=+:!s_&0!s7$:!se%Q1|Q20Q24Q25Q26Q28Q29Q2:Q!{K$Q!{D$!uM$rQ2A!{,$Q!{5,b[S2a!sA$!{;$2O2S2b!|Z$c9S2c!ww$O4Q!{G&Q2G!xm9!y+@SQ2QQ!zF&!#<d%2S2d!y7&Q!yqISQ2YQ!s[+S2eO8Q2[Q2^!xf%!xZ%!xQ%!xI';4__x2!s4$;!uw&1`f0!x>&f1f2!#3L/!x:%;f0Q1S!x7%!x2%7O3!x#%!w5%!wR%!w^/!wS/O4i2<1T!tC$<f0O1!#9D%C!sv%C!#8,$!#8?'S!#8?,S!#8?/!xDG!zn&!xD2Q2E!wvDL!x5V!#3j$L!x/+fQ!~F/Q2W!x:/Z!weC!}$%S2g!}'-!#B0'f0O2!wm$!|{7S2hf!#:e$!wm&kO2!s2&fA!wrO!|GK!v~?!zrF!#5`+i!v1A!u}$^f0!#3~$j!uj%!zM+O1!uPMO4!z?,i2=1bn200212=!#@5%11000!s'$i2>2b!#3U$>!s+$=!#@z,RQ!#BD1S2!w2$^Q2kQ!#B@'2S2leQ2lf=Q!#Ls-DO3!sq$!#I_&E!#I_,8O1S2mQ1OO3S2nO!#IN$1S!#J8$!sZ:!#Pe$WO1S2oO1S2pO1S2q!sj&r!sj$!sN-!s%Jj!#HK4!#HU,2s!s,%tO1S2u!tjA1Q17O1S2vO1S2wO1S2x!tj&yO!#Lp%cWS2zg00d4S2{p,1S!#H{,!#K;'2|O2S2}O2S2~Q2tO2S30O1S3!v9>!tB$32!t=%3!#O%%2z!t0%!v0/1!sQ&4O1S35O1S36O1S37O1S38O2S39O1S3:!u_AMO1S3;O1S3<!t@&=!t@'Q2{Q39Q!u4$3>!u4$O1S3?!swAXO1S3@O1S3A!sw&B!u96!tA%CO1S3D!s}%E!s};b!sm&F!w?'dQS3G!#U-%!y82dO1S3HO1S3IO1S3J!wJ$3KO2S3LO1S3M!u2>1!v'&NO1S3O!tC&P!wE?!s+,!s/%UO1S3QO1S3R!tG%S!z>03TO2S3!sK$V!vbA!sJ$WO1S3X!tV&Y!tV=!t_-!tF'Z!tF1[O2S3\O1S3]!#TZ-!tC-!yZ%^!t;&_!xp0\!xp&`!xp+aO3O2!s$1g00dnS3bQ1>!s%$]g00eHS3cg00fVS3dp,3RNGg00h1S3ep,2fxfG!tO$<!uE-!vl/1!w%-!s%'36!uL,fO1S3gO1S3!#Sz3S3i!uA&jfEg00i8S3kO5Q!tG'0g00jRS3lfDO1fEQ3kO5O4!wX$!#5I,0O3S3m!wn'xg00l7S3nfDO1Q2\!x021!x01cO1S3oO1!tU&pO2S3qQ1QQ1ZfE!ts$3!sb6\!sU&!#5V$!#Xj-S3s!#@l&!t_+Q!tZ%g00m]S3t!sx8N!sx&u!#6P%_!ss%v!sq'6Q15O1S3w!uZ+n=S3!v@%oJS3yQ3wQ3uQ!s/&p!s/&!ub,d!uZ+z!sB49O1S3{!sE&|!sj'rQ2AQ3wO1S3}O3!s$'S3~O2Q3tO3S40!u?,2f1O2S41Q1JfIf1O2O3!u1%i2?1rpB112?!zB'i2@1RpB012@O2f!sk-GQ!#:4>HQ2rO2Q!#8`3HQ2yO2Q!#7Q3HQ33O2Q!#6W3HQ3=O2Q!#5v3HQ3BO2Q!#573HQ3FO2Q!#4B3HQ3PO2Q!#3&3HQ!~d$!}z1HQ!}d$!}I7!sc0I!u[:I!u[:I!u[:I!u[:I!u[:I!u[:I!u[:I!u[7I!u[;Q!#3w,Q3cQ!#3m&!~G+KQ3jfIQ!~[1Q3lfHO1!s>&!~V%!~F-Q3nfH!~A4!}t+I!}t&!}G:HO1!{+$Q!|r+3wQ!{8+!{/%M!{//!{&1!z}7K!x&:L!x&:L!x&:L!x&:L!x&:L!x&:L!x&:L!x&7L!x&<!sa/M!uA:M!uA:M!uA:M!uA:M!uA:M!uA:M!uA7M!uA9!zCDOQ3jfM!zC6LO1!s>&!zC8L!zC=M!zCAL!zCFQ!zCQO!wh:P!wh:P!wh:P!wh:P!wh:P!wh:P!wh7P!wh:!s_/Q!u#:Q!u#:Q!u#:Q!u#:Q!u#:Q!u#7Q!u#7!ygDSQ3jfQ!yg6PO1!s>&!yg8P!yg=Q!ygAP!ygFU!ygQS!wN:T!wN:T!wN:T!wN:T!wN:T!wN7T!wN8!s]/U!te:U!te:U!te:U!te:U!te7U!te5!y3DWQ3jfU!y36TO1!s>&!y38T!y3=U!y3AT!y3FY!y3QW!w4:X!w4:X!w4:X!w4:X!w47X!w46!s[/Y!tK:Y!tK:Y!tK:Y!tK7Y!tK3!xWD[Q3jfY!xW6XO1!s>&!xW8X!xW=Y!xWAX!xWF]!xWQ[!vr:\!vr:\!vr:\!vr7\!vr4!sY/]!t1:]!t1:]!t17]!t11!w{D_Q3jf]!w{6\O1!s>&!w{8\!w{=]!w{A\!w{Fa!w{Q_!vX:`!vX:`!vX7`!vX2!sW/a!so:a!so7a!so/!wGDcQ3jfa!wG6`O1!s>&!wG8`!wG=a!wGA`!wGFe!wGQc!v>:d!v>7d!v>0!sU/e!sU7e!sU,!vkDgQ3jfe!vk6dO1!s>&!vk8d!vk=e!vkAd!vkFi!vkQg!u|7h!u|-1z!s>,i!#VI?i!#Nh+S42!sA3!#Gf&S4!s\3!#A@'S44!sA3!#;N&S45!sA3!u,'S46!sA3!#6S&S47!sA3!uN'S48!s>0!~1'S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2fQQ1zQ42Q4?fM!s1$3Q4>fI!s1$4Q4=fE!s1$5Q4<fA!s1$6Q4;f1!s1$7Q4:f=!s1$8Q49f0f9O4!s$1!u&2!#\A$2m!$8R+2m!$8R-!wQ8!s[&q!s[-q!s['!#SR3!sU+x!sU-x!sU'3!t+;32!sU,32!sU+:!sU;<!sU-<!sU+?!sU;X!sU-X!sU+]!sU;A!sU-A!sU+E!sU;^!sU-^!sU+a!{m/!sR'1b!$<m,b!sR+MO!#\d3ffQ!$BhG!$B1%ifhfgO<!#gW$ojS4@Q3d!#iV;!#gC2!s%-2oO1S4A!#g-14B!s71!s;%C!t/:!t%$4BO1S4D!s\5E!te<!sT7Fg0111!us=O6S4G!v@1g012IS4Hg012fS4I!sV$O!$>{$7O1S4JO2S4KfifhO;!vP$14KS4L!w4Mjfig015cS4MfhO1g017CS4N!s2&8aS4OfhO1Q1mfhO1O?!yN'rQ1T!s?%T!tc&!yj,rg01:?S4P!sG$4P!sG-!s`$4I!s?%!uE'!#F^KmQ3jfk!#9S5jO1!s>&!#9S7j!#9S<k!wd$!#9S;j!#9SEo!#9SG!{,%4CQ4EQ4FQ!xX3Q4Kfkfj!x4$Q!x/OmflQ4MfkO1Q4N!s,%O!s,$1m!uS$!wx1k!wx:Q4P!sb%!ws7k!ws8!tvRnfmQ4Mfl!tv%!s,$O!s,$1mfl!tv4l!tv>l!tv;l!tv5!yiDqQ3jfo!yi6nO1!s>&!yi8n!yi=o!yiAn!yiFs!yiI!wENpfoQ4M!tK$4N!s,%O!s,$1mfn!wE4o!wE>o!wE;o!wE6!s{/p!s{>p!s{;p!s{3!x@DuQ3jfs!x@6rO1!s>&!x@8r!x@=s!x@Ar!x@Fw!#EXK!vJ$r!vJ>s!vJ;s!vJ4!s]/t!s];t!s]1!w#DyQ3jfw!w#6vO1!s>&!w#8v!w#=w!w#Av!w#F{!w#N4P!sy$!v+8w!v+1g01;b!#7`Cyfxf=!#@B%1<mS4Q!sY/fy!sR'fxO8!sK%>>S4RQ3d!sB%fx!vP$g01?NS4SfxO1!s5%@kS4T!sM'p!sM,B:S4U!tY+fy!vt$g01CGS4V!sz%g01DQS4W!w7%4Vfyg01E_S4Xp,1!|e$KO3Q1=!$T;&A!sr&0O1Q2XQ1@O1S4YO3O1S4Z!sK+!w-$1Q!s?%!w3%i2A1x!w8$AO!#D#/!tF$!v$1z!v$+y!v$$Q!u{%!s=$fy!yM%4Sfy!uv$Q!uq%z!sV&!sC%!ul-z!uQ+!$/&$!ub-zQ!u]4!u;/|!u;4!u65!{nD~Q3jf|!{n6{O1!s>&!{n8{!{n=|!{nA{!{nEp+01A!#94H!w`1|!w`+{!w`/}!w`$|!w`+|!w`/}!sV$|!w`5}!wO+}!w`3}!w`@p+01@!wcG!to+~!to$}!to+}!to/~!to$}!to5~!t^+~!to3~!toDA!toD!yRCp+01CQ3j!st$!yX5!u|$O1!sD,!y^7!sK&!ya:!sb$!yd@!sf'!ygFE!ygIRQ3d!tF$!ya$!t,$!w\&!t\&!w_+p+01Bp,1p!s?%!we3!sE$!wW'!sR'!wk/!s:$!wnDD!wnE!tl+B!tl2C!tl'B!tl8C!tX/C!tl6C!tlDE!tlB!yZGG!yZ&E!yZ9D!yZ%E!yZ@D!yZ@E!yZDD!yZII!yZIS!sy'!wS/F!wS'E!wS8F!w?/F!wS6F!wSDH!wSC!t]/G!t]'F!t]8G!tI/G!t]6G!t]DI!t]@!y0GK!y0&I!y09H!y0%I!y0@H!y0@I!y0DH!y0I!$4jH!wD+I!wD'H!wD8J!w0/J!wD6J!wDDL!wDA!tB5K!t-/K!tB6K!tBDM!tB>!x^GO!x^&M!x^9L!x^%M!x^@L!x^@M!x^DL!x^I!$3,H!w%2M!vm/N!w%6N!w%DP!w%?!sn+O!t&6O!t&DQ!t&<!x'GS!x'&Q!x'9P!x'%Q!x'@P!x'@Q!x'DP!x'I!$1IH!vU%Q!vi6R!viDT!vi=!sl+S!slDU!sl:!wUGW!wU&U!wU9T!wU%U!wU@T!wU@U!wUDT!wUIY!wUNU!vSDX!vS:fV!#\ZN!sp$!vf%4Mp+01VO1Q4N!s0+O!s0'1m!s0&O?!#Qt$G2S4[!#85%Xg01H;S4\!u%&1!$fw$g01IIS4]g01IhS4^!s8$JGS4_Q1r!t>&W!${V$1K_S4`!s=2O7!y\$!t4/M7S4a!t4'bQ4]!s%$^!#k{$bQ!t$&N!si+Q!s{&N!s{?NCS4c!s{-!sn+O!sn4O!sn1g01OOS4d!ss-P`S4e!ss%!w8&1S!v\&WO1O6!s\%QlS4f!s\'!sN$!sJ-4!sJ%S;S4g!sG83!sG%T^S4h!xYPY!su$!sp-<g01V:S4i!sT$!wC,!vP,!uj,!s]-5!zw'!#;9J\!}]&Z!}]9Y!}]%Z!}]@Y!}]@Z!}]DY!}]I^!}]I!yW'ZQ!{]3!zQ'Q!{N/Y!y\/!s8,!zL2[Q!{D0!{71Z!{74Z!si9!{2=Z!{24!si/d!si,!{$:Z!{$&Q!z{+[!zZ/Z!z{&Q!zv%!sB4!#9R$!zqQ\!t`%!sk,<Q!zl1Z!zl+Z!zl+Z!zl+Z!zl4!vK/\!w6?[!w64[!w66\!w6?[!w64[!w66\!w6<[!w64\!vr/[!w61!sB4!w6W]!t`%!sk,!w63[!w6+[!w6+[!w6+[!w61!~zG`!~z&^!~z9]!~z%^!~z@]!~z@^!~zD]!~zIb!~zQ^!yu?]!yu4]!yu6_!yu?^!yu4^!yu6_!yu<^!yu4_!yY/^!yu1!sB4!yuW`!t`%!sk,!yu3^!yu+^!yu+^!yu+^!yu2!vI/`!vI?_!vI4_!vI6`!vI<_!vI4`!v,/_!vI1!sB4!vIWa!t`%!sk,!vI3_!vI+_!vI+_!vI+_!vI/!}>Gd!}>&b!}>9a!}>%b!}>@a!}>@b!}>Da!}>If!}>Qb!y0?a!y04a!y06c!y0<b!y04c!xl/b!y01!sB4!y0W!t`&!sk,!y03b!y0+b!y0+b!y0+b!y00!u\/d!u\<c!u\4d!u@/c!u\1!sB4!u\We!t`%!sk,!u\3c!u\+c!u\+c!u\+c!u\,!{dGh!{d&f!{d9e!{d%f!{d@e!{d@f!{dDe!{dIj!{dI!xC'f!xC<e!xC4g!x#/f!xC1!sB4!xCWh!sp$!sk-!xC3f!xC+f!xC+f!xC+f!xC-!u-/h!tj/g!u-1!sB4!u-Wi!sp$!sk-!u-3g!u-+g!u-+g!u-+g!u-'!zIGl!zI&j!zI9i!zI%j!zI@i!zI@j!zIDi!zIIn!zII!wm'j!wQ/i!wm1k!sB/j!wmZ!v?$k!sk-!wm3j!wm+j!wm+j!wm+j!wm+!te+l!te/k!teZ!sc$l!sk-!te3k!te+k!te+k!te+k!te%!yRF20!yR&n!yR9m!yR%n!yR@m!yR@n!yRDm!yRH22!yRI!wL$n!wL/m!wLY20p+01o!sk&n!wL6n!wL+n!wL+n!wL+n!wL&!tGU1!w`%!sm%o!tG6o!tG+o!tG+o!tG+oO1O5!xkG4!xk%22!xk821!xk$!sD&!xk:21!xk?22!xkC!sf$!xkF6!xkI!w-Q3!uU%!vT$21!w-$1]g01WSS4!v7$3O1Q1]!sz&!s6+Q4Ug01Y1S4k!t1@!t#&2O1O8!w5$!si%!zI%V!s3$Q!%?A'DO2S4lQ1DO!#f<525!#te@!y40!tt$!y4$!s0%O!u0+m!s0&!y4I8!y4&6!y495!y4%6!y4@5!y4@6!y4D5!y4I:!y4E!sB%f0Q!xH%5!xH26!xH'Q!xCI5!xC'7!sd%!xC-6Q!x6=8!#yuB!t`,7!t`R6!t`'!te%!t`/7!t`>9!#v8>!yn17!yn+7!yn+7!yn+7!ynK<!yn&:!yn99!yn%:!yn@9!yn@:!ynD9!ynI>!ynM!x#,9!x#R9!x#';!u2%!x#-:!x#><!#{9B!tNK:!tN'<!tS$!tN/;!tN>=!#wr<!yM1;!yM+;!yM+;!yM+;!yMK@!yM&>!yM9=!yM%>!yM@=!yM@>!yMD=!yMIB!#4=N!wmK<!wm'>!tX%!wm->!wm>@!#|aD2?!sf>!$@_:!xS2?!xS+?!xS+?!xS+?!xSKD!xS&B!xS9A!xS%B!xS@A!xS@B!xSDA!xSIF!xSO!w,$A!w,>D!w,IB!w,+B!w,+B!w,+BO1O5g01ZJ!#A=B!&,\'ra!#AJ-,2HHO<!v/$!%`V$D!sD$O2Q1^!sN&!%\c'hO1S4mO2S4nO2S4oO2S4p!sa-_p,1SO2S4qQ1^!%VI:1Q!%V<14rO2S4sQ!s{%tO2S4u!s{'`Q1_!#v<'O2S4v!t$%!#vP+4H!tl$!$Xk'2S4wO2!ss$O2S4x!tm/!#k2'!uT$!sm$!#kC&!s[0y!s[1c!s[3c!tJ0!$V6+2S4z!sm-{!sm1X!sm3!$'E,!s[,|!s[1e!uq,}!s^'!s:&!vx03oO1S4~O1S50!vt$51O2S5!s~%S53O2S54!t%/g01[lS55!y9$!td-!s8+Q2zg01]8S56g01]XS57!$l:$^8Q1m!ui'!t4$8O1S59g01_Y!sA3:O2S5;!uT'5<!tN/a<S5=!tN-`!tN$!s8'!#eX$g01bG!s{3>O2S5?!s{+@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5G!#5R%pQ5G!#4CFI!#4C%G!#4C8F!#4C$G!#4C?F!#4C?G!#4CCF!#4CHK!#M=H!up$1]Q4uQ5F!uyGM!uy&K!uy9J!uy%K!uy@J!uy@K!uyDJ!uyIO!uyI!up$1]Q4xQ5E!uyGQ!uy&O!uy9N!uy%O!uy@N!uy@O!uyDN!uyIS!uyI!up$1]Q4yQ5D!uyGU!uy&S!uy9R!uy%S!uy@R!uy@S!uyDR!uyIW!uyI!up$1]Q4{Q5C!uyGY!uy&W!uy9V!uy%W!uy@V!uy@W!uyDV!uyI[!uyI!up$1]Q4|Q5B!uyG]!uy&[!uy9Z!uy%[!uy@Z!uy@[!uyDZ!uyI_!uyI!up$1]Q54Q5!$D4F2a!uy&_!uy9^!uy%_!uy@^!uy@_!uyD^!uyIc!uyH!up%1]Q5<Q5@!uyGe!uy&c!uy9b!uy%c!uy@b!uy@c!uyDb!uyIg!uyI<Q5@g01cf!#Gcd!&%8$E!#A~$1EQ1DO2O2g01eA!t'i!%qc'2S5HQ1^!&G1+L!&My$5IO2S5J!tC$f`!tC]A!tC'g01h=S5KQ4l!#J,71Q3QO1S5LO1S5MO2S5N!uj&iW!tMU!%6/<1[!#JL+!s$'S5O!t},S5P!#fD$k:S5Q!#e7'5OO2S5R!s-&S!{R$Qp!$ub$lRS5TO2S5U!s=%!#Jo,wO2S5V!s='!#J?-S5W!s='!#Iy'zO2S5X!s='!#II-S5Y!s='!#I$%g01m\S5ZO2S5[Q5Q!#H;,!#GO$\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5c!sz$SQ5b!}iGm!}i&k!}i9j!}i%k!}i@j!}i@k!}iDj!}iI!%5NH!up%1]Q5UQ5a!uyF31!uy&o!uy9n!uy%o!uy@n!uy@o!uyDn!uyH33!uyI!up$1]Q5VQ5`!uyG5!uy%33!uy832!uy$!sD&!uy:32!uy?33!uyC!sf$!uyF7!uyI!up$1]Q5WQ5_!uyG9!uy&7!uy96!uy%7!uy@6!uy@7!uyD6!uyI;!uyI!up$1]Q5XQ5^!uyG=!uy&;!uy9:!uy%;!uy@:!uy@;!uyD:!uyI?!uyI!up$1]Q5YQ5]!uyGA!uy&?!uy9>!uy%?!uy@>!uy@?!uyD>!uyIC!uyI!up$1]Q5[Q5\!uyGE!uy&C!uy9B!uy%C!uy@B!uy@C!uyDB!uyIG!uyI[Q5\!s|$Q!&j}<!#>l$+03E!%60&njS5dp+03FO!%5s$20HS5eQ3!s;%p,1SQ5T!ux%!s=,!#>e/!sB4a!sB>!#>o,!sB4!#>t,!sB4!#`{&5Z!sB%!&Pf%^!#>z+f1O2S5f!#`N$!&4>%5gQ5;O2S5h!&VY%2O2S5ig021\S5j!t,&Kf4f3O4!w#%S5k!w0+000i2B4len'!w>$Bi2C2P!s2%C!vL%2oS5l!tu+!$$b'EO2S5mQ3G!w9%O2S5n!u/$g024FS5o!w9,!uA-=!uA0p!s:$gQ5?O2S5qQ!tg1!t_%!tY/5iS5r!we5!z]$!s?+!$ib0!s?,!#Ba/3!#h@%!#b@$s!sK&G!#bs,5>!zO'!zI'!s$5!}=GJ!}=&H!}=9G!}=%H!}=@G!}=@H!}=DG!}=IL!}=Id!tC&!{#0I!|V9I!|V>I!|V>I!|V>I!|V>I!|V;5fQ5hQ5iQ!{z+N!{z1t!z9>Q!{g+IQ5mQ!{O&Q!{J%I!{J/5pQ5qQ!ssBr!v853!s?0!{%9I!{%3!zv+J!zvS!vQ/J!x$9J!x$>J!x$>J!x$>J!x$>J!x$MO!x$1u!x$HJ!x$5J!x$6u!x$EJ!x$;J!x$;J!x$<K!x$P!#3vFN!#3v%L!#3v8K!#3v$L!#3v?K!#3v?L!#3vCK!#3vHP!#3vH!y8'L!zg9M!zg>M!zg>M!zg>M!zg>M!zgMR!zg1v!zgHM!zg5M!zg6v!zgEM!zg;M!zg;M!zg<N!zgQ!vO/N!wg>N!wg>N!wg>N!wg>N!wgMS!wg1w!wgHN!wg5N!wg6w!wgEN!wg;N!wg;N!wg<O!wgN!#3NFR!#3N%P!#3N8O!#3N$P!#3N?O!#3N?P!#3NCO!#3NHT!#3NPP!zN>Q!zN>Q!zN>Q!zN>Q!zNMV!zN1x!zNHQ!zN5Q!zN6x!zNEQ!zN;Q!zN;Q!zN<R!zNO!vM/R!wI>R!wI>R!wI>R!wIMW!wI1y!wIHR!wI5R!wI6y!wIER!wI;R!wI;R!wI<S!wIL!~oGV!~o&T!~o9S!~o%T!~o@S!~o@T!~oDS!~oIX!~oQT!z0>U!z0>U!z0>U!z0MZ!z01z!z0HU!z05U!z06z!z0EU!z0;U!z0;U!z0<V!z0M!vK/V!w'>V!w'>V!w'M[!w'1{!w'HV!w'5V!w'6{!w'EV!w';V!w';V!w'<W!w'J!~3GZ!~3&X!~39W!~3%X!~3@W!~3@X!~3DW!~3I\!~3QX!yj>Y!yj>Y!yjM^!yj1|!yjHY!yj5Y!yj6|!yjEY!yj;Y!yj;Y!yj<Z!yjK!vI/Z!ve>Z!veM_!ve1}!veHZ!ve5Z!ve6}!veEZ!ve;Z!ve;Z!ve<[!veH!}OG^!}O&\!}O9[!}O%\!}O@[!}O@\!}OD[!}OI`!}OQ\!yL>]!yLMb!yL1~!yLH]!yL5]!yL6~!yLE]!yL;]!yL;]!yL<^!yLI!vG/^!vGMc!vG060!vGH^!vG5^!vG5!ssB!uS&!vG:^!vG;^!vG<_!vGF!|kGb!|k&`!|k9_!|k%`!|k@_!|k@`!|kD_!|kId!|kQ`!y-Mf!y-11!y-Ha!y-5a!y-61!y-Ea!y-;a!y-;a!y-<b!y-Fg027D!#3B&g028eS62g029@!s;'!|q$g02:Y!s83;n!s_-=9Q3yg02>VS63g02?`g02@jQ1<g02APO2O1Q2AQ63O1O3!vG$g02B!sw&1g02DD!s2&!tg%fIO!$xF$g02EcS64!t:-FkS65!%\H&!s%/bO1S66O1S67O1S68O1S69O1S6:O1S6;g02HBS6<O5Q!sv,Q6<Q!sA$IYS6=!%#e&!sF+cQ65Q6;Q!s\1c!s\%Q6=O!$e{F3g!|i&e!|i9d!|i%e!|i@d!|i@e!|iDd!|iI!&Z;H!v$+e!v>8f!v>-!vN%!'kX:!v<$O5!w:0hQ2zQ3LQ51O2S6>Q6;!$CC'!sO9!$A3$2pO1S6?O!s\$@Q6;!'?x1CO1O1S6AO2S6B!sp=50!sh%C!sh%Q2{Q6B!';i$6D!'Ci$6E!se;oO2S6F!tJ-2qO2S6G!sV:!sD%H!t8-G!t8&I!t8&J!s`:3DO2S6K!zy%JlS6LQ1o!'f'$!$`z-6M!vQ@12Q2!&>+$!sS$N!vS4!vm$1S6OO2S6P!sr=3JO1S6QO2S6R!sk4!$i,%N!t7&!t9$S!tfC3W!tH%T!sV%UQ6;!sC'i!s@%V!siA;O1S6W!sd%X!w$-S!w$&Y!w$&Z!w$;{O2S6[!tF'cO1S6\!tA>!t>$]O2S6^Q6;Q3U!sR:!vj%_!vD:!vJ&!'E//O2S6`!vND@!sS,a!ue-`!ue&b!ue&c!zI;mO2S6d!}l$\!~&/!u-+!|G$e!v-$xQ1rQ1wQ3Gg02L:!z0&Q5IO2S6f!$me-Q!s5/!'k?16g!%a/0!s$3!#6XF!%Bh%3!%Bh83!%Bh$3!%Bh?3!%Bh?3!%BhC3!%BhH3n!#6XPjQ!#5Q>kQ!#59$!#4x3kQ!#4h$!#4R3kQ!#4G$!#4;3kQ!#40$!#3r3kQ6K!s?$M!s?5N!s?$P!s?5!~]$!~=4kQ!}x%!}k4kQ!}S%!}=4kQ!}2%!}&4kQ!|o:kQ!|d%!|:4kQ!{x%!{b4kQ!{W7kQ!{L%!z]D!sq/l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV8l!wVH!#33E4!%HI%3!%HI83!%HI$3!%HI?3!%HI?3!%HIC3!%HIH42!#33Pn!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=8o!z=I!so-40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;740!w;F!~PG!%N-%4!%N-84!%N-$4!%N-?4!%N-?4!%N-C4!%N-H46!~PP42!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz83!yzG!sm/4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx84!vxD!}rG!%Rl%4!%Rl84!%Rl$4!%Rl?4!%Rl?4!%RlC4!%RlH4:!}rQ6!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_87!y_E!sk/8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v]88!v]B!}<G!%V:%4!%V:84!%V:$4!%V:?4!%V:?4!%V:C4!%V:H4>!}<Q:!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD8;!yDC!si/<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB8<!vB@!|^G!%YK%4!%YK84!%YK$4!%YK?4!%YK?4!%YKC4!%YKH4B!|^Q>!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%8?!y%A!sg/@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#8@!v#>!|$G!%\x%4!%\x84!%\x$4!%\x?4!%\x?4!%\xC4!%\xH4F!|$QB!xf;C!xf;C!xf;C!xf;C!xf;C!xf;C!xf;C!xf;C!xf8C!xf?!se/D!ud;D!ud;D!ud;D!ud;D!ud;D!ud;D!ud;D!ud8D!ud<!{JGH!{J&F!{J9E!{J%F!{J@E!{J@F!{JDE!{JIJ!{JQF!xK;G!xK;G!xK;G!xK;G!xK;G!xK;G!xK;G!xK8G!xK=!sc/H!uI;H!uI;H!uI;H!uI;H!uI;H!uI;H!uI8H!uI:!zlGL!zl&J!zl9I!zl%J!zl@I!zl@J!zlDI!zlIN!zlQJ!x0;K!x0;K!x0;K!x0;K!x0;K!x0;K!x08K!x0;!sa/L!u-;L!u-;L!u-;L!u-;L!u-;L!u-8L!u-8!z6GP!z6&N!z69M!z6%N!z6@M!z6@N!z6DM!z6IR!z6QN!wm;O!wm;O!wm;O!wm;O!wm;O!wm8O!wm9!s_/P!tk;P!tk;P!tk;P!tk;P!tk8P!tk6!yXGT!yX&R!yX9Q!yX%R!yX@Q!yX@R!yXDQ!yXIV!yXQR!wR;S!wR;S!wR;S!wR;S!wR8S!wR7!s]/T!tP;T!tP;T!tP;T!tP8T!tP4!xzGX!xz&V!xz9U!xz%V!xz@U!xz@V!xzDU!xzIZ!xzQV!w7;W!w7;W!w7;W!w78W!w75!s[/X!t5;X!t5;X!t58X!t52!xDG!&yf%4!&yf84!&yf$4!&yf?4!&yf?4!&yfC4!&yfH4^!xDQZ!vt;[!vt;[!vt8[!vt3!sY/\!sr;\!sr8\!sr0!wfG!&rR%4!&rR84!&rR$4!&rR?4!&rR?4!&rRC4!&rRH4b!wfQ^!vY;_!vY8_!vY1!sW/`!sW8`!sW-!w0G!&lD%4!&lD84!&lD$4!&lD?4!&lD?4!&lDC4!&lDH4f!w0Qb!v>8c!v>-p+03l!u',!t4&!+'J>!sG&!+S76!sA&!+L56!sA%!+Eg7!sA&!+?u6!sA&!+,T+!sA4!+:z6!sA&!+,u+!s>1!+'M&!vW'O!#<y,!sQ/g!u|Cg!u|=g!u|=g!u|=g!u|=g!u|=g!u|=g!u|:g!u|;!|=Gi!|=&g!|=9f!|=%g!|=@f!|=@g!|=Df!|=Ik!|=H!v8/i!xcCj!xc=j!xc=j!xc=j!xc=j!xc=j!xc=j!xc:j!xc<!sg2k!uY=k!uY=k!uY=k!uY=k!uY=k!uY=k!uY:k!uY9!{<G!%sp%4!%sp84!%sp$4!%sp?4!%sp?4!%spC4!%spH4o!{<Tm!x@=n!x@=n!x@=n!x@=n!x@=n!x@=n!x@:n!x@:!se2o!u<=o!u<=o!u<=o!u<=o!u<=o!u<:o!u<7!zTF5!%xK%4!%xK84!%xK$4!%xK?4!%xK?4!%xKC4!%xKH53!zTS51!w{<52!w{<52!w{<52!w{<52!w{<52!w{952!w{8!sc23!tw=3!tw=3!tw=3!tw=3!tw:3!tw5!yrG!%|D%5!%|D85!%|D$5!%|D?5!%|D?5!%|DC5!%|DH57!yrT5!w^=6!w^=6!w^=6!w^=6!w^:6!w^6!sa27!tZ=7!tZ=7!tZ=7!tZ:7!tZ3!y8G!&#[%5!&#[85!&#[$5!&#[?5!&#[?5!&#[C5!&#[H5;!y8T9!wA=:!wA=:!wA=:!wA::!wA4!s_2;!t==;!t==;!t=:;!t=1!xVG!&&8%5!&&885!&&8$5!&&8?5!&&8?5!&&8C5!&&8H5?!xVT=!v|=>!v|=>!v|:>!v|2!s]2?!sx=?!sx:?!sx/!wtG!&+3%5!&+385!&+3$5!&+3?5!&+3?5!&+3C5!&+3H5C!wtTA!v_=B!v_:B!v_0!s[2C!s[:C!s[,!w:G!&,L%5!&,L85!&,L$5!&,L?5!&,L?5!&,LC5!&,LH5G!w:TE!vB:F!vB,g02M!v5$!&FRO!&Ez'HO<g02O?!s\'O2g02PX!s5'f0O!&$H%p,1S!sC$R2!sC+1!te&rg02SLS6h!%'^$mO2S6i!,iI%2Sl!sV+2!ss'!%9''!sx$UI!sH+3!sx'Q6h!%9P+!sx%j!sx'Vf!sV+4!sx,X!sx-XA!sH+5O3Q4vg02Y]!v'&3HWF!zM&^!$~c+6!%&3%!+PG0!,hO%!$}\&!&J%76!#PM$!sd$l!s,%m!%6j$g02[2!tD;3O!+B^-2Q1`!s5,!&L9%!%&F$n!sq&\GS6o!xX^Q4^!'et&g02]eS6pg02^PS6q!sA-O!,hm'!,X-'6rg02^hS6sg02_MS6t!wg$qQ56Q1`g02_lS6uQ4^Q1_Q!,\O%_O2S6v!'g4'!ug'!sD&!t%,w!z>$`NQ58O1S6x!&Qe%59O2S6yg02a3S6z!%,q+{!sG&6S!wb&_!s?&|!s?'Y!}\'!s+%S6}g02adS6~!yg270Q4!,k]&!s7%1!sj'jO2S7!sm173Q6~!{F,74Q4qQ!sX,iO2S75!sX16!,ls%2|O2S77!,ls+2|!w++!u3$78!sY'9!s/':!,lv/2|!,lv37;!sH&6!%Th+!s>$<!tD&4!tu$=!tD,4m!tD+4n!vC'S7>!s/'?!tA04m!tA5@!,n9/!sk,!tI'AQ6z!,Lc'7B!sN&3\O2Q!wf+3`!wf27CQ6!%7w%!s]$DQ4q!sU,2~!sU3EQ6z!%12'7F!wG'`!t3/6b!s\3G!v4&5MO2S7H!v4,5M!v4+5N!v4,I!s/'J!v405M!v45K!v40!sk,!v4'L!,_D/6z!%;:'7M!t}'B!u30D!u33N!s\$!%:^%7O!sN'G!s\0I!s\3P!ui&3{O2S7Q!ui,3{!ui+6!xw-R!s/'S!ui03{!ui5T!ui06!xw4U!,a{/6z!,XZ'7V!tR'9!y'0>!u33Wf2!,tA$7XQ27f5!s3&YQ7Rf:!s3&ZQ1~f=!s3&[Q7IfC!s3&\Q7>fF!s3&]Q79!,c@4!,l?$!,cEIPQ2QQ2f!,f_'!,cB8Q6rf!,aw$6i2D8!,nv$4!,c,$Di2E!s8'4!s8$Ei2F!s8&3!,c?$Fi2G!s8'!,c]$Gi2H!s8'!,fM$Hi2I!s8'!tK%Ii2J!s8&!,d/%Ji2K!sJ'!t^%K!sP'L!s>'!u%%L!sz'M!s>'!tj%Mi2N!s8'5!s8$Ni2O!s8'!uH%O!tp'P!s>'!,eO$P!uB'Q!uf'!tR%Qi2R!s8'!u0%Ri2S!s8'!t^%Si2T!s8'!uf%T!s+$Ei2U!s>'!t^%U!s+$Di2V!s>'!vP%Vi2W!s8'!t^%Wi2X!s8'!v>%Xi2Y4cstr!s4$YO4Q6pQ6q!'zY+]Q6;O1S7^!|6&!#:[%32O2S7_Q6sQ!#;I0Q6u!#;036wQ7^Q3!,wy$r!sb&`O<Q6xQ6yQ6{Q6}Q70Q73Q74Q76Q77Q7:Q7;Q7<Q7=Q7?Q7@Q7AQ7BQ7CQ7DQ7EQ7FQ7GQ7HQ7JQ7KQ!#3a17MQ7NQ7OQ7PQ7QQ7SQ7TQ!}B27VQ7WQ!|c$Q!|\$Q!|U$Q!|N$Q!|G$Q!|@gf!|@$O!uq,a!|KC7_!|K'!xI%!xg%!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s8-L!sJ-M!s+$N!s+$O!sh-P!sz-Q!s+$R!s+$S!s+$!z/&!s+$!y{&!s+$V!s+$W!s+$X!s+$YO4O@g02bUS7bg02cbS7cg02d>S7d!%WE$O2S7eQ4^g02d^Q5O!#C8$2sp!#C=0O6S7fg02f7S7g!%X#%1_Q1_O4S7hO4S7iQ7cQ7e!y|+7fQ!s?%jO2Q!#DDc69!{h'^Q69!#D0/WO1S7kO2S7l!{^:!#8Q$vQ69Q7k!{T&!sX%m!{T~!{T~!{TVP!{T,!uq%n!{TDl!{T~!{Tz!y;&69Q!#5p&7k!~<&o!y39!y&%7m!#5a%!#5V~!#5V~!#5VT7nQ2QQ!#5KEo!xu~!xuzS7pO@Q7bQ!#4D'69!#4?+q!#4?d!#5:%!#4D+!s7+!#<~0!|y%r!#<~K!zL'!#<s~!#<s~!#<sX!#4:Er!#4:~!#4:y!zC+jQ7qO2g02fWS7sQ1]Q!'Hs$4s!,vs$2S7t!#Ym%5K!#]\$S7u!sH&5NO2S7vO2S7w!sa&!s4%xp+02RQ7t!yAU!y/-!yM5!yAjf@!#LK%y!yH2p-0!-4zsW!y}@g02g1S7zQ!-1^%OQ1rQ4rO2S7{O3S7|Q2Y!s<&2tO2S7}!zN&!-5;-!t_QZQ!-BH94O6S7~O7S80!t&,!sk=!#7h?|Q2Yg02gTS81Q!-7\+bO2S82Q10Q5LO1O3S83!-4D&84O7O8S85!-7XHi2Z4__p!#fz$Z!x#,1]f1Q!&jQ$0!vg%86!{1&Q1]Q2`f3O2S87!#b&&!&ja$88!sZ&2!sZ$!{@$!#U2'89!#TN,!-8K%!s+$Zf0Q4tQ4qp,1SfMp+03UO!#Mx$!~k5!}]%!~k~!~kYi2[1H!vc$[f0O1Q7w!}j~!}j^Q!}c~!}c/84O7S8:!{g+!zNK!zF;86!yc&S8;Q!y`C7u!y`~!y`~!y`$!y[,n21!%jo'!-=y+Q7xQ!#9Y%}Q1^Q52!#9Y&8!':l&5K!#oB,S8=!sM&5NO2S8>O2S8?!sf&!s4%@p+02?Q8<!zr~!zr~!zrk!#71@!#9R05!vx$AO3S8BQ2YQ!#9GM!#8ed!tA%!#8B,C!#8B$D!|ra2zf0!uO&E!#8:&!#80$!#7~,51!#7~3F!}D>53Q4}!zL+!}I%B!}I~!}I~f0O1Q8?!#7~~!#7~~!#7~iCO7S8G!#7~+!z2b8E!#7~'HQ!y`C8=!y`~!y`~!y`7!#8'98@Q5PQ!'E]P5!$pP%5!$pP85!$pP$5!$pP?5!$pP?5!$pPC5!$pPH5!$pPH!'E]S5!$n,%5!$n,85!$n,$5!$n,?5!$n,?5!$n,C5!$n,H5!$n,H!'E]S5!$l@%5!$l@85!$l@$5!$l@?5!$l@?5!$l@C5!$l@H5!$l@H!'E]S5!$k1%5!$k185!$k1$5!$k1?5!$k1?5!$k1C5!$k1H5!$k1H!'E]S5!+Rd%5!+Rd85!+Rd$5!+Rd?5!+Rd?5!+RdC5!+RdH5!+RdH!'E]S5!&2R%5!&2R85!&2R$5!&2R?5!&2R?5!&2RC5!&2RH5!&2RH!'E]S6!&%@%5!&%@85!&%@$5!&%@?5!&%@?5!&%@C5!&%@H6!&%@H!up$g02h7!uU$!#fM'+05op+04c!$t0,60!&<$'_O2S8IQ6;!#M#+5g02iQS8JQ1rQ8!$==$!s_'2f0!sR1i2\1z!tU$\f!tC$g02imS8!#`R$1O6!sb,1!t@$!t83jN!t%'!s>+!#hQ%!+Zb&6!%zC%<O7!tW-Q!+#p-2mO2S8LQ67!&CH%!s\%O1O5p+05eQ1`!w\%62O!/'r%!s3+T!s0&!vn$!sS%t!s-&!+/S$r!sa&4O!/'`&!sE&!sB%!t>'5O1!sG&g02k`S8MQ1x!s%%g02l>S8N!tH,6!tH+6!#Q9$O!t3&!s5&PQ2\!sb,[S8Q!/,P-2S8RQ3t!sG+m8S8SQ8Q!sj,!sL&Tg02mVS8UQ!sg-4JO2S8VO1S8WO2Q3t!s`$!u='6O1O1S8X!sh&Y!&?Y0!s4?!t]$IQ1xf0!{}$!y+$=Q!u~%!t|&I!v2+!sK$!s4&!uD-Q!u?/7!u?+ZQ8WO2S8[!t}37!t}%\!sN&]!t}N!tr4!t^&!tr,!tg1[Q3tf!syR!um7!sx1Q2\!sybQ8Sf0Q!x:'!su3!sg/!/#N&!s^+!vl$!s_?eQ!yZ$n4S8^!sb&8T!#4c$!|+27!|+,!#5C%!sF16O!/5-/xQ8Z!sn$!sT%g02nOS8_!{$2f1O4O6Q8RQ!tM,R!s]$S8`Q1!'FN%Q1tQ8!-v7%Q8_!|80f2!sh%Y!sh-Y!#7\%!tl$!yQ%!tU&!s:'!{d$3!sV']!vb&!tw&o0!sG&2f0!t'%P!t'-P!v<&`!v6/!~U'7!~U+7!~F%a!#8j+`!ur-8OO2!sw'NQ8a!sr,!wr$!t[/PQ!#3B0f3!tb$3n!s8&g0300!s2$Q6!$=a&!sU-!tF11g!#5Z$mO3!uI$!sT$!t[%^!t6$!#4k&!#6%%O3O3O6!tx&!tA+!v}%!|b/!#=#E!%ve%6!%ve31xQ1=!-f-%!-j$4!s+13fO1S8b!$Nh&!s$,S8c!-e<$8d!so71!s{1!s%21Q35!su3e!t05f!t0$!|S1!uH,!#?'3f!#>{=6!%xa=f!#>sG!+OmG012=g031ZS8gg032;S8hg033IS8i!#<V%8g034US8!wb%g035_S8kQ1rQ3yQ1rp,1S!s0%Q3L!s9'!}5&!s=%!#=:'!s5%8a!s/&!{w,!s6&Z!s618\Q2AQ1rO1!-iy+!s$%g036<S8l!s0$7IS8mg038RS8nO4S8oO3S8pg039\S8qQ3tg03:jg03;\S8r!&c{6!s%g7^O1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AQ8rQ!s;%BO4S9CQ3yQ8hQ!v7'<jS9D!sJ$!si$Eg03=\S9FQ!,'t$S9G!sW2>jS9Hg03?\g03@jS9IQ!sT&g03B8S9JQ6]g03CFS9KQ9EQ9Fg03DTS9!-1Y%9M!#BH$O2Q9IQ9A!se$!$V#%!s?$S9NQ!tO-O!tO%g03E2S9Pg03F@S9Q!u&$!uw$R!$T#$9SQ2t!wS$^O1!sg/T!u8/Q9H!sB'!sJ/U!sJ&9PQ9RQ1_Q6;!t/$!vq$VO4S9W!sl1DQ9V!sg/X!t34JQ2|Q9VO2S9Y!sP/Z!t9-QQ9K!so&2mO1O2!uA&[!uA:\!sb'!t~/VQ2mQ67Q!{B%!xe%]O1S9^O4S9_!tg6!wg$GNQ1oQ9^!w9%`!t5/a!t+,8rQ!yx%bQ51Q6;Q9EO4S9c!y+2H\!sP$!z6$dQ9AO4S9eQ2AQ8!-wA$9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rf4Q1`g03INS9sQ8oQ9AO2S9tQ!s4&BO2O2eQ!#4a+!s<$CO4eQ8g!tu$pQ9GQ9qf!#@C,!sb&EO2!s1'!uw&2S9uO3O1!sw4G!sw1OQ9p!#i`~!#i`nQ!#iZoZ!/7lG!#rc$IO2S9v!#q=&9wO7S9x!#j:&g03JXS9y!ss9!t2Ag03K<S9zQ2P!t++{Q!srYQ9z!$UM,!sj]82!sje!$0Q%|O!srl4JO2S9|!$8m'!s^E!ww+!s$-8!/<yE!$-g&0O2S9}Q1^f0!xp&~O2S:0Q7s!}4%f!#J%$S:1!s90!#8U%3!s;0b!s612|!s614J!#I@&f1Q5I!%2I-!#A2,4f0!$?t'+03_O!u3%!#o|~!#o|o!uh$s!un+!+<%/!vQ$S:2!sD6bO3S:3!s?52|O3S:4!s?54JO3S:5!s<25IO3S:6O2S:7O2S:8O2S:9O2S::O!tE%sQ::!#Et$Q1wQ1_Q6hQ2z!sg+9MO2S:;!$oV%6]O2S:<O2S:=O2S:>Q8WO3S:?f0Q1sQ8MQ!$Rw%r!sy5f0!ss$Q:<O2O2Q8UQ8Qf0!{J$O1O3i2]!xT&B012]S:@!/S2$!sO%Q1_!sP'2!tj'f0O6i2^1E!sX$^f0O1Q::Q7sQ:2Q:9Q!td$:2!td'!$E=%!s~3!$rG&!t'6!s~/9!s~$3Q:8!s~&3!s~'b!sy4b!stD8!st$4Q:7!st&4!st&2|!st32|!stD7!st$5Q:6!st&5!st&4J!st34J!stD6!sc&5I!sc35I!scBn20!#xF5!sF$[!sF~!sFD212^Q:?!#R6%8WQ!#Y|%rg03KcS:A!s7$rf0!x}+1_!#^_5r!{5$Zp+069!$L#+O2S:B!s_<O2!#WJ%012=Q1u!sf&8!sf/!/er&!s@7!/k@,!sE'O2!tV,!sT0O3Q:B!tx$!sv-:!svA:!s=%IQ1rQ!u~'!v@$!v#@!#8A+!ug;!/g&%!t2$;!tQ/g03LA!#cW0:Cg03LcS:D!zy$VO2S:EQ8VQ1xQ!s:%!#3S$:>Q8Uf1!#63$F!u'4Uf2O!tf=S:G!u~/_O3i2_2E1pB112_f1!t52Q2\!t6%HQ6v!t95!sE$!t:>I!t:2e!xo$_i2`1!s1%`!|{$1qQ:5O1S:J!tJ03t!tJ%K!#E|~!#E|,!$t5$!#8'$L!$t5+6]!$bH':<!#='&S:M!s/'N!$t5/6]!$t53:O!$t5/!#9/$P!#=s,0S:Q!#GJ;6~Q:;!s[$!sf';O2Q:P!s4'=O!$tA/!#Gz$!$0T$!$0W&!#Gb5!/a8$Ef2!s1'!s+/!$Tk$f2Q2bO4f2!s7'!s21O!/aZad!$tZ1!$;X?g03MFS:R!t6X!#H2-O6S:S!$<mB!t6XRQ1rQ4AO2S:T!tA4U!$PQZ!tA@PQ2YQ:T!#J]&:VQ7~!$Qd\!t9E!/ec+:W!$R9:5O6S:X!tT/!sN96O6S:YO8!s$'!$8pE;!s+$!$8v%i2a4__p!sF%a!{V31`!#:d+O2Q:1g03MjS:Z!}k'[!#HA%3Q1_O3Q!s?,\!#I|+4O2S:]f5O2S:^Q1]Q:]f7O2f9!|~/!s+8!/h%'!$:?-!s+$a!-Qj':A!#67+!#5{/!#9$+[O!/mr%5J!#G9+!s@'fOfVfWp+03fp+06RO!/a@$!#J0$!#Id~!#Id?i2b!$zc%5!#?X$bi2c!s8'!xG%ci2d!s8'!xS%d!s+$Y!#9V53t!#9V?_!#9V:e1n!s1$ef0O1n10212=12?!#AH$12`1112ef6O!t`%=!s+$?!#Ax+!#>_4!0%u$:CQ!#=%1!#<o-:GQ1_!#@x'!#<>+!#<'1:I!sM,!u#&!#;R,:JQ:K!sV1_!sV9!uRZ!/g?;!sO$!/g9&:>!#FR$212_!w^3:>!#ANA!#Bw+7!{D1!#Ac@!$#w&!#]e%NO2Q9uO3!#]^3O!#]^0TQ9og03NGS:`!sN'p,1SQ4rp,1Sp+02\!$H`~!$H`qQ1!#^%qWO7S:a!/q_T:b!/q_+9}f1O2S:c!/qV8:df0Q4t!w5&4:O!/qJ-!#WD~!#WDj!#d5~!#d5n!$~=e7{!#BQ'!$pv9!%Ar%rO2!$p~;!x6~!x6r!03f%LQ3IO1S:eO2S:f!#IS+:e!#IS'!#Zz$!sH%!03y+:h!s/'i!#I^/:e!#I^4j!#I^0!03y2:k!yl~!yl^fJ!$q[$:lQ:h!#40[!$fH,!$noDQ!$nj$!$n_$3I!#ON$m!#GW&!$V,H!tw%8;!$\f%1!$mf$!w<2!#4P%f0!$mR&v!#4J/X!yf-!{@~!{@db!s+$c!s+$Y!#qk~!#qk~!#qk2!#:Q9i!#qTDQQ7!#l}&!#4v<!yC%!#:_%2j!#J2$86!#jw%!#jq%1S!#A^%!#5:~!#5:oO:Q3bQ2C!-r/$:nQ:n!$0$&?Q:nO1S:og03OcS:p!#AE%9Q!/wQ$9sQ!$/,$;Q!$/$^!$7s'8O!$7s&!#_v$!$/>-8!$/>1!s6-!$@H&!0Ta$:q!$/M:Q8lO3Q8mQ8nO4S:rQ9SO!$o0%!-Av'O4g03PiS:sQ:nf0O2S:t!#p^&g03QKS:uf0O1Q9sQ:r!#{j+O3S:vO2i2f2bs!y@$f!#|q5T!#E@0UQ9n!#Hi+9u!#Eu8UO4eS:w!s^-WQ9m!#gu$!$IJ$rQ3bQ!x$/:oQ!ws+:Q!-V{%6;O4Q!uD,Q!u?&!$JZ'3!$4o%f!s-&\g03RHS:x!#G'/!$K4,!$dH+!#iS&!s@+!#nh%!s8,f0!#f+%\!#3t~!#3t~!#3t2!#ydES!#APA!#3X$S:y!vN+f0!vG%1!s>$zf0!we,1S:{!s]$!#At~!#Atq!%hZ,!#AD$4HQ2mQ56!%P7$:|O2S:}O2S:~O2g03S\S;!ui,Q:~Q6pQ!$ym%!'{x,:~O2S;1O2!sB6!t6/2mO2S;2O2S;3O2S;4!t3$T?S;5Q4}Q;1!s+$4g03ThS;6Q4}Q4}Q2;p-0Q4}O2O3Q6sQ!#[H&!we$!wy$A!s4%!~q%UNQ1`f1f0O2O1i2g1y!sJ$g!sP%S;7!|>5!%Id%!xI+2Q:~Q;3g03UlS;8!t@'!s%/a!tL0!s19a!sS&!t+$g03VRS;9!tv+W5S;:Q1a!ty&4O2i2h1m!sc$!#xl$eS;;Q1bQ1b!%h>&bO2S;<Q:}Q;2Q!tg84H!tgE!sJ$!tg+Q!tb'Q;:Q4H!t],!tX1=!x/%!sZ&!x8%>Q:|Q2mg03WYS;?!%@L%!s%%56Q56!tO:6t!sm&56f0O1!t9&AS;!'w9$mQ;>O<OBOBS;AO<O6!#4Q~!#4QE!#K%$!zv%B!#Jy+;2!#Jy';3!#Jn';C!s/'D!#Jn/;2!#Jn3;E!#Jn/!sk,!#Jn%;F!#5t+;CQ7YQ27f8!#IB$;GQ7RQ7[Q1~Q7\Q7IQ7]Q7>fI!sE&H!$5k~!$5k6!%#w%!#Im,1!$;a$;I!#g{&;J!#g]-!$6z\Q!t5-<O3S;K!#DZ'S;L!$2#I9!x5$8E!,_e$;M!#4k$2`Q1`f1!$'D%S;N!#K1-!#8L,p+03i!$0r/W!#6z,!#74$!#7X$!#7v$!#K0~!#K0]O4O3O6O8Q8IQ!$cW,!#@L=!#EA,:rQ9R!#`i$2!#@]<!sO&VO2S;O!#@b-!#B63W!#Bk0XQ9l!$?e~!$?e~!$?eI!#s<+!#t@99{!wd$!{6D2_Q:[!zi:f|!$8Z~!$8Zw!$FB2V!#gP%!$F25X!yK1ZQ9kf^!sd1Y!#h6:Z!sb1\Q9jQ!#h1+!#>\+51Q8Lp+02H!zN~!zNq:bQ:d!%6:%!#4a,f!#f7~!#f7~!#f7~!#f7~!#f7N8A!#f7H51!#f7~!#f7~!#f7/:fQ:iQ:jQ!#de~!#de^Q!#d^aG!#d^H!#Ao$!#dKYH!#dK'51!#dK?!%Aw,u!#dP~!#dP~!#dP~!#dP~!#dPS!#G#BY!%Ji2!#NM$PO3S;Q!#H<'R!soA;QQ2QQ8B!#e>P1^f0!$Kl$!tB%SO2S;TQ1`Q;SQ8E!#eS+Q!#Xl~!#Xlv!#eN$!#FvI[!#c/5!#F{$:v!#Fa=\!#bN3iQ!#b$/_Q9hQ!#`p+Q!%'x$8\Q8\f!$Ku&8\!wR$!#H3$q!#`W~!#`Wy:yQ:zf0!#gO+TO1O1S;U!#kq~!#kqvQ6h!wT$!#_117O1S;VO2S;WO2S;XO2Q;0Q8\Q;X!#^~%!$ym%\O2S;YQ1`!sC%O2S;Z!#Q>$!s<+!t&/4JO2S;[O2S;!s`$]O2Q;5Q;YQ;Z!s+$]Q;6!s/$Y!#^s%;Y!#^sA;!ys&!#Z-%8\O2Q;XQ;\Q!#^5^!#]M';<Q;WQ;[!#]B_!#\i';>Q;VQ4JQ!#\YM;@Q67Q4J!#`q&JO2!#\I$!#\F~!#\F1!#\-%[O2!#\',[!#\'+\!#\'+^!s/%!#\$0[!#\$2!#[}0\!#[}0!}WN;GQ;^!#\34Q!#\+~!#\+8!#Zu20Q1:O!+`U$!#:k$_O7S;`!#B0';`!#[,M`f0Q1pO2S;aO2S;b!#[/-!1@X$!#SA1!#4G'!&Rj$;cp+06LO2S;!$?p$!#[8~!#[8~!#[8-!#;2E;OQ2m!#Zz$7!#Zz>^O2!#Zw?_!#;<0aQ9g!#:i56hf0!$Q}%!$[P&\!sM5f0!sE$S;e!#;;~!#;;t!#Je[9{!$QDC!$=R+9{!$MAI!#J_&;e!{s%f2O2S;f!w&&!$Ey'!$Kz6!1:9%;U!|J$Q;UfNp+06IO!&GY$!#=S~!#=Sv!z0$!#=5$:!%n{~!%n{-:LQ:NQ:OQ!$Zu=!#7T7:M!#7Tp!#6P-!#jWG;bQ!#j20Q!#5i~!#5i~!#5i,3O6Q!+iS$!#Bp$gg03X>!s6%!#\o~!#\o~!#\oV!&+H%o!$}0+!#\w@1o!#\w~!#\w~!#\w%!&[^%GQ1o!$Q<+S;h!#C//h!$D/1;hO2S;i!#C:+j!#C:6h!#C:@i!#C:2!yp~!ypbfKQ2>O1Q;j!#:b~!#:b+!#XcUg03YRQ1r!#Do0e!#yu$kO2!1E,1!#E_D;k!#EO'lO7!#<BT;f!#OL$g03Z5Q1gO1f!#~k$f2!1^W%!#<KAc!#F/%mQ;cfQ!#EU$!#<N-b!{L-!#`D~!#`DoO4!%Lx%rQ6hQ;g!#Ct+!$Zx1`!#qh:a!#Dx0cQ9f!#X|-!+o4/!s-++02>!$<L&!$dS&!#D|%!$}6,!#Y;~!#Y;}!u8'!#Y1~!#Y1y!wT+:~O2Q;0!s6-!#Xu%5HQ1`!sM0S;n!#Xo$!sA1!$8]$o!#X^$5HQ;n!s+$oQ;6Q5HQ5H!#X^%5H!#X^C!yU3!#V7$!w,+!$8%%Q!$3_~!$3_K;BQ;DQ;EQ!$2H6Q!$2A9!#D^^!%@$+!#D^I:0!#D^1!%9]0b!$/i~!$/i~!$/i5!#gcLbO!&4r$!$/[CE!#S_Ac!#5e0!%Jo'!#Rs~!#Rsq!$w<0!s%'3yQ2Bg03ZRS;pg03[>S;q!#>#$[gS;!sJ$67O2S;sQ!s?$Q!s:%!#kR&2S;t!s9'^O2S;uO3S;vO3g03\PS;wO2!{d'O3!{f,!%$x;5!1cS%4O2S;xO4S;y!%%,/!sb8!sX$5O2S;zf5!sS-3!s2-5!%%fl!1dB-!tv$!$fF+!$~-{!t<%[!#JO'S;|!$}f:7O6S;}!t\~!t\&2oO2S;~!t_'<0!t_;8O6S<1!t_]!s|99O6S<2!#vxA{!%%c/!tQ/e!%$}Ni2i4__x!s:%ii2j4__x!sB%ji2k4__x!%%C$k!#Ev%B012Z!s+$a!}1<1`!1p,%!%$u'5O2S<3f6O2S<4Q1]Q<3f8!sG$f:Q1^f5f4O!sW$^f4f5!#FY3!#Fe6!%%-$i!s+$!1bt$k!#F}$!s+$!%%@,^Q!1al&!#s-%!$\>%!,<a$<5O2Q4t!$4T/,1SQ<5!sW/Z!s0&fQ!%%C&4:p+06CO<!vr$!$:v~!$:vq^Q!%Zs+d!%Zs7eO4eg03]<S<6!#8f$O2O6!s$=g03]]S<7!sk/!%]s%CQ9rO3O4S<8eQ<8g03^j!sy$!t@'9Q:rO3!sU'e!s/'!%^:&!%^e+!%_J&!%_}+!%`7'!%`|'!%aW&!%b#'!sS,!%c#&!%cq&Q!%eK'9C!#;9&!$aR2!s$/S<9f0O4Q!u\+9Q:rQ<9O4S<:eQ<:!0}5-p+06<Q2nO2S<;!'p4<6<Q2rO2S<<!0}A$<=!sG6yO2S<>!0}G$<?!sG533O2S<@!0}M$<A!sG6=O2S<B!0}S$<C!sG6BO2S<DQ3EO3S<E!sG6FO2S<FQ3MO3S<G!sG6PO2S<HQ3VO3S<I!sG6YO2S<J!0~d$<K!sG6_O2S<LQ3aO3S<M!sG6uO2S<NQ1Q!~%,9!~%+9!~%%OO!vD$P!se5!0y5%VQ1OO!vO$Q!sp$!sm'!s^%R!s^<Y!s^+S!%sD+!s^$S<TO3S<U!u$6!xI$V!1^?2<WQ22O2S<XO2S<!v6$ZO2S<[O2S<\O2S<]O2S<^O2S<!v3$`O2S<aO2S<bO2S<cO2p+01CQ1zQ<=Q<cf~!s1$?Q<bfz!s1$AQ<afv!s1$CQ<`fr!s1$EQ<_fj!s1$GQ<^fe!s1$IQ<]p+05H!s4$KQ<\fn!s1$MQ<[ff!s1$PQ<!ug$4!s4$RQ<Yp+063!s4$UQ<Xp+062!s4$WQ22p+061Q1O!1&&2!1&68!|-$!$mK+<!$mK_<OQ!$m5-9!$m519!$m54!x2$!$m2H<dQ9R!%XO$!u5-<!u5&<dQ9FQ2tO1S<e!sL4>!sL-KQ9SQ<eO2S<f!sO4@!sO1RQ9FQ38!{D%g!sT4B!sT1QQ<g!'FN$!t,%h!sW4D!t,7D!t,%i!sT4F!sT-b!sD4H!sr7!#<B%j!sT4J!sT7[!sT%k!sT4L!uO4k!uO/l!sW4N!sW-B!sD4Q!sD-d!sD4S!sD-A!sD4V!sD-E!sD&2!%d+'!s$7S<meQ<meg03`>Q<d!~m&yQ7d!#KE$aLS<nO2S<oQ!'3i$<nQ2mQ9RO4Q3yQ!s=0qQ<e!s=6xQ<f!s=532Q<g!s=6<Q<h!s=6AQ<i!s=51bQ9b!sT6OQ<j!s=6XQ<k!s=6^Q<l!t&6NQ9B!s=6VQ9d!s=6YQ9A!s=6\Q9EO4Q2AQ<oO!#=LApO3S<qeQ<qQ1zQ!&zo%`p,1!1t+:!s%~!s%E6m!&-o2!s$3S<rO1S<s!sNC!s$AS<tO1S<uO2S<v!#Hv%!$8`&3LO2S<wQ1`Q3LQ!sJ%xO2S<!/F-&!#^u07kO2S<zO2S<!/E`&!$q41!si%|O2S<}!t80!#=_':!#=_':!~p%~O2S=0Q1`Q<~Q1LQ!uk$=1O2S=2O2S=3!sn1S!sa,=4Q1`!s}-!s[%5O2S=6!s[1!%_:+S=7Q!%_k/!s[%8O2S=9!s[1!#9-&!2Kg$=:O2S=;Q1`Q=:!tv$sO1S=<O2S==O2S=>!#>&$=?O2S=@O2S=AO2S=BO2S=CO2S=DO2Q1zQ4qQ<v!$Zw~!$Zww!%B'+=!$Zr~!$Zr~!$Zr~!$Zrf!%H:s!&r}B|Q2YQ!$p='O7S=E!$VAH!#\&%OQ1r!~P%=F!#Y6&=G!#uRO!&{r,!/N:%=H!$;o$!s~%I!#uH7!%<%$!zK~!zK}O!#H#$yQ=D!s/$wQ<x!z_~!z_~!z_f!yz@!&-m$OO2S=JQ!2C-3S=K!zjJPQ2Yg03bZS=L!z{'!'R~$KO2O3S=M!$^HV!#8u$5O!2Cn&S=N!#<B&Gf1!t&$S=O!$^\:o!,xw&4A!#6L~!#6L~!#6L~!#6L~!#6Lz!$^f$!#6L/P!z`I=MQ2QQ!#6A'!#6>Vf0!#6='QQ1`Q=OQ<u!z;:!zu$!z>$O2S=R!zH~!zH~!#6I,{Q=CQ1zQ5HQ<z!#B6~!#B6w!%jh+!#z~$!~l~!~l~!~l~!~l~!~la9wO!2[@M!'Ov,!~?U9~!$7s$!'T%$!~485H!y^~!y^~!y^&!~&&}Q=BQ1zQ4}Q<|!~&~!~&z!%%30i!~'~!~'~!~'~!~'~!~'b;JO7S=!&&g+!#L5V;MO2S=TQ!#K{:}!y4~!y4~!y4'!}Y%=3Q=A!s/$0Q=2!}Y~!}Yy1^!#\x+W!#\x'!-;Y$=U!s?,O2Q=Up+06F!}{~!}{~!}{~!}{m!$,&83yQ2BQ;p!$6g0bO2Q;vO3Q!$6JS4!$5p%3O2S=VO4f4!$6GA;x!sI04!&8}[!#3t8;|Q:Y!$2e[<0Q!$5+]<!2l^H!$6e$!2fO%2S=W!$3@5!tFQ!$4PA=W!&]8+1kO2S=X!tA6!#]%J=1!$8o+=Y!&77Si!s+$j!#8/%B!$4r+i2l4__p!sR%l!{#<!#gh&!z0%Zf4O2S=[Q1]Q=Zf6O2S=\Q1]f8Q1^f2f!+RS&!$52$4Q!35E&`f4!u?$!$54W!$5-/!s+$l!#5S%!&-p&!#5?+S=!#ih&=U!$558!#6,+=Up+03ip+04=p+06Fp+06M!$5-~!$5-v!#:h%6Q=@!s/$4Q=5!$eN~!$eNpgQ!2y4+!#:e'!2y7$!s5&!w[%!#\F~!#\F~!#\F~!#\F~!#\F~Q!#5f6=Y!#[qY!#3i+!#uU&^!#F07=]!yj~!yj~!yj+!~G&9Q=?!s/$7Q=8!#F1~!#F1x!#zL&!~G$gO2!s5,p+06N!#Pt~!#Pt~!#Pt~!#Pt~!#Pt^l!}uc`f0!3Kp&!}k:!$%$-!#L7$!yE~!yE~!yE'!}z&>Q22!s/$;Q==!}z~!}zy;mQ!%7;&!}d~!}d~!}d~!}d~!}db_!#KCW<!#KC'!#\1Ua!#=-'<!#qu<1_Q;cO2!yi~!yi~!~0%O!$I\7!#KO%g03c=S=_!$I^%=!$I^`~Q!$I^-:!$I^1!s6,=:!$IRH=`Q9:O2S=!wr%Q=aQ<u!#O'%!$8L+=_Q=`Q9;O2S=b!sO&b!sO><O2S=c!sO&cQ7k!sO;=O2S=d!sO&d!sx>>O2S=!&J+%=e!#Rs$!sO8?O2S=!3WE%=f!sO>@O2S=g!sO&g!sO>]O2S=!%-F%=h!{y%2!$G05S=ieQ=ieg03dGQ=`Q!$Fw$6tQ1rO2S=jQ7g!%MP%9:Q<uO4S=kQ3yQ!s@0;!s@&l!s@4<Q7kO4S=m!s@4=!sZ&n!s@4>Q=1O4S=o!s@4?!s@&p!s@4@!s@&q!s@4]Q=<O4S=rQ2AQ=jO1S=s!$EO3=tO2S=ueQ=uQ1OQ22eQ22eg03eV!{i&>!&@nh;!#cx'!&a5$!|#/;!|#2;!$R_4;O!$R_JQ=sO2S=veQ=vQ1zg03feS=w!$^M%=!uL&?!uLi<!uL+<!uL4<!uL2<!uL5<!uLLS=xQ7gg03h3S=yQ1xg03i?S=zQ!'F&$1LQ11Q!3GY%={O3S=|Q3tO4S=}O4S=~Q1]Q!u|-!su$Q!sp$Q=z!'F#%2mO3S>0!s^%>1O4S>2!s^B[Q2tQ!t>$>3!s^&4O4S>5!s^BVQ2mQ1L!2VF$>6O3S>7!sf&8O4S>9!sfB!'Dq$QO3S>:!s^&;O4S><!$FH$>=O2S>>O2S>?O!3UI,30O2Q!0fY$2~Q={!'2[%S>@!#?S6!#?M-!#?_$!#?S-!#?A$!#?Y4!#?Snf?!%9G$!#?W&fG!s6&9!#a32!#?d3!#h]53!s<0=V!$wE/!s2-!#hk4!sg,b!sQ3S>A!#@vC!s=:!$vtKXO2S>!%kD&S>C!#g1C!t$E!%;E/!3Of&O3S>D!$=A'!t2'ZO8S>EO8!$v<Z!$wuKwO2S>!$6J&Q!&xH0!tAP>C!#lV1!tQE!%p4'7}O3S>G!#Dv'O8S>H!#i9S!+3H4!zd%`Q6|Q8!,$J&>!#zM%Q=[Q=\!}Z&2zf3!+:n%!#hC-S>J!#hL?!+E%/!#gm22~fDp+03kp+04?O!+rD$6!#DT,E!#E+,!#F4~!#F4Wg03jKS>!2/c$2}O2S>L!&1o+2}!%[,$>MO1S>N!s<%!sQ%zQ4HQ2}Q2~O2Q!,6%&!sf$O!'`^+S>Pg03jlS>Q!sG-RQ78!#B;+>O!#B0$>O!sE$!%IG'>Sg03kSS>T!sa-UQ1`!td&2S>V!sl$!s7$!sl%^Q>O!&:g$!sl+Wg03l:S>X!sl-YQ>M!uX'~!%Y[,S>Zg03l`S>[!sT-\!sT,>Op,1S!sU,]!sf$r!tD$rQ>!+H;+!%w=$>^!vi-m!vi&_O1S>`!s<&!sV,z!&Ms&{!sk3aO2Q6j!vs/bQ>Q!sL3cQ!%M4$!s4%dQ1]Q7!vv$6j!%au$!v0+eQ>T!sd3f!ve$m!vv&g!vv'm!tG$Q1^Q!,:M$!sl-hQ>X!sl3iQ>!&y|&>a!vv0jQ>[!sT3k!sT,6j!sC+!sZ,l!sk$!sC$!v{$!wY%!sa$mQ!v`'!zK/mQ!3_d%!sK%nO2Q6i!vV/oQ!zF'!sG$pQ!vF&5!vF$i!vF2qQ!z9'!sT$rQ!v60i!v6&i!v62sQ!z%'!s\$t!v1-n!v10uQ!y|'!sO$v!v+-i!y|1w!sa$r!t:$rf5Q2;Q2<Q!3{F$!u%%Q>deS>xO1S>yQ!%k5,!sD%S>zf=Q!sE%{!}/+f8O2S>|Q1`f8!sO+}fE!t,1!}H$Q78eS>~O1S?0!sf,@!}n$f@!sK&S?!%;7&!#Y:F!#@S-!%_nE!#z4-!#z73!$&><6;O2S?2Q!%:T&mFS?3!s1&oQ1rQ9!%Vm'?4!sZ':O2S?5O3S?6!ss'sg03nPS?!1&w$3o!%C>$mO2S?8Q;uO3S?9!#H$%!$'OS6!#A?4DQ1rf6O2S?:O4!'=11!sqA;zO4f6Q;x!s,$!$'\d!#?GK4~O2S?;!#A~&?<Q!%7{G!s=9!'=/V>D!'<|2?=!#@3H>BQ9z!#@3$g03obS?>!sw&2SO3S??Q?;O3S?@!#^>,!uMA!'?aEU!$,Iy!#BJ$>BQ7{O3Q!+Ur-!%<Qr:O6S?A!t\A;~!tQi:V!tT;;O6S?B!t#]!'@o;<O6S?C!#FgJ!&7o1={O2!wE%!&W{'S?D!'A<+!$11]ki2m4__x!'W/$m!#G8/B012!47:$li2n4__p!s@%n!#6=D<4Q>M!'AV+?E!#:&$f5!#Cp'f2O2S?Ff7!#<@+Q:\!sM&7Q!'B>/Q1]f!&~/&7!+lo-Q1]f=Q1^f7!s7,!#9E%:O2f?O2S?GQ1]Q>|fA!#SV&f8!#SU+!t-%!s+P!$2n<!%@|$m!#IZ-!s+$!$2z%!s+$n!#zJ-d!#zJ%S?HQ5J!u/$!$|0R1!s%Q!,T1$!s$_Q5RO2!$~2$fQ!#FQ$?If!%6P'p!,7j&!uY,fRf@fWf_f`p+01Dp+03np+03op+06[OC!zd$6i2o!44:%!%d@$oi2p!s7&!+Z%$pi2q!s7&!#L}$qi2r!s7&!,@l$!,@@$!4$u5i2s!45#%!{y%si2t!s7&!#m+$ti2u!s7&!tL%ui2v!s7&!tL%vi2w!s7&!tL%wi2x!s7&!tL%x!s+$Yi2y2H!%pM$yi2z2H!sf%zi2{3H1!s?%{i2|2r!}[%|i2}2q!s2%}i2~3H1!tb%~i303H1!u$$30i313H1!sM$!,FX%{i322H!ud$32i332r!t'$33i342q!s2%4i352H!v&$35i362H!tz$36i372H!u?$!,Gr%zi382H!us$!,F$%?i391q!s7$9i3:2H!te$3:i3;2H!td%;i3<2H!tc%!$:<$y!s+$[Q>@e!#nl%!#S/%Q9sQ=xQ9SO2S?J!+x?'^Q2zQ?J!}G,O2eg040ES?KQ=xQ=|O2eQ1xp-0g041PS?L!#_A&}O3g041mS?M!#_b,g0437S?N!sL-S?OO4Q!sv%?OO2!'Dt,101eQ=~eQ1zQ>2Q>?!&}F0!&g7'!/e&&m!#_l&?P!%Z_%\Q!%#S$?P!#|]~!#|]w!%#S+?!#|^~!#|^~!#|^~!&'Xx!#|p[!$~tJ;Q!#>f/!#|LO=!&V7+!#KT$Q!#;k0!$Y_/!$~\'B!yT0W!x$-!x:%!x^%!x|%!yZ~!yZR!%fm1!&oR1!#4h5RO2S?R!#TM%!#4h&R!~r,O2e!#3k%>0!#4c'Q!#4^'>1O3Q!#4Y/Q!#4T'>1O3S?S!#4T+S!#4T4>2!#4T$5Q>>!#m<+!/k2$8L!#<w%T!,3K$?U!tp,T!#mR,?V!#mRT!#4So6z!tz'!u6&8LO2S?W!,^&+?T!#Bs0!|n%f3!#mc$27f6!#mm%Rf;!s0%1~fA!#n9&fD!s0&>fH!#n=J!#m'~!#MU%FQ;PO3S?X!#kw2!#kr/!#i2l!#hl'2!#Zo'!#i5&!#hi^?Tf8p+0!-<q$@!#hi/W!}$-!}:%!}^%!}|%!~6%!~N~!~NLYQ>K!|=,YQ!#hS&!s:$!#hR&?TO2Q6h!sN,Z!#a+,?[Q>Q!sA,\!#hK/?Z!#hK$?Z!#hK0?]Q>T!s[,^Q!#h:-!s[%^Q?Z!#a20?_Q>X!s[,`!#g^+?T!#a1-?aQ>[!sN,b!sN-ZQ8L!sN,c!s_$!s=$1rQ>^Q>bQ>cQ>eQ>fQ>hQ>iQ>jQ>kQ!#dZ2mQ>oQ>pQ>qQ>rQ>sQ>tQ>uQ>vQ!#b'0Q>yQ>zQ>{Q>}Q?0Q!#`Q~!#`Q-Q!#`K@?5!s/'3!s+$!#`%'9O2S?dO3!#`s06O2S?eQ!#_i\5!s64;z!#__&!sU-=V!%sG/5!#zt=;y!sQ=!#_qY?<!$ciH!s=9!#^KJ?XQ9zQ!#^&~!#^&M!#YkG>FQ8A!#^&j:VQ<2!#\<^?A!sd-!#[92!#[7X!#9//B!#[%+!|_?:^Q!#Za&Q2zf4!#A+$2zQ?Ff6!#Z_66!#Z_0S?f!$eS&Q2zf6!,7S-!#Z=%<!#Z[-7O2S?gf>!#ZQ'7!#ZQY!#ZKB!$fA8!#Z,$4}Q!#X$-!#sv+!#X$9C!#W{,@!wP$!#;b$o!s+$!4gL$q!s+$!#WO;!s+$s!s+$!4gm$u!s+$v!s+$w!s+$!#Ve%!s+$!#St$z!s+$!&pf$|!s+$}!s+$~pB2!,u9%!#V1&!s2$!#Tj$!#T|$!#UG$5!s+$!#Ue/p!#U_,!s2$!#Vg$!tv$3;p!#UH4?V!#UH9[O2S?h!#UH1h!#UH/!#G^&3!#G^64!#G^=4O3S?i!#G^+i!#G^55!#G^$9Q>=Q1zQ?W!tR&!x=+>6!tX&!$ND~!$ND~!$NDK!&Gv-!#F;D!&y''!#PRO:c!#AB&Q!#PH9!%171k!#V{~!#V{~!#V{~!#V{~!#V{VS!#nvW>6!#nv3!#W6PT!#8M%!}[-!yi8!%1l1n!#W8~!#W8~!#W8/!#6J5VO2S?!$0O&!#6J&j!v;,!#6J,7!#6J68!#6J=8O3S?k!#6J+k!#6J59!#6J$<!$a]%!tm%6!#==%6R!#6D~!#6D~!#6DP!%WzO!{y&=MQ8AO3S?l!{nXN!xx,=O!&DT$!{o:!%WZ+C!#6V~!#6V~!#6V~!#6V~!#6VVP!#6VN=M!#6V%6Q!#6VaQ!#3B%=O!sr$!#6W<!%Vx,F!#6S~!#6S~!#6SBbO2S?m!|d&!#6S&m!v7,!#6S,:!#6S6;!#6S=;O3S?n!#6S+n!#6S5<e!$f$/g043T!st/!$`=$!sw$O2S?oQ=}Q3yQ?oQ>1!s/'4!s/'8!s/';Q2AQ?!%||/S?pO4S?qeQ?qQ8gQ7dQ7dQ<nQ1rO2S?rQ6tO2S?sQ?sQ7dQ!s7$p-0f0!sM+p-0f1g044cS?t!,,b%7gQ1=Q6tQ!'x|1E!$\fhB!$\f'B!$\f3B!$\f1B!$\f4BO!$\fJf1O2!'lM$f!'jV$3=1si3>1kn200112g00012113=13>i3?1a!s?%3?!s?&2g12epB013?S?uQ7g!va%Q7g!v\%!$]W$O4!'=s+S?v!wv$s!sS7RQ1_O4Q6;O4S?w!sN=[!s{4x!sS=VQ2mO4Q67O4S?y!sN=bQ51!tK+z!yb$sO1S?{O3S?|O3S?}O3S?~O3S@0g045nS@1!,3d&0Q2zQ3GQ2{Q3GQ4s!&pU,@2!#c,$@3!$Ni$!+C,+30!+}R'56!uD+1S@4g047?!'6i%@4O2S@!%8W~!%8Wq!#8b2!#`G$!#8g+!#?$?!54i$!-M0C1!%>q,!vn'!&w%~!&w%vS@6Q>LQ>PQ>RQ>SQ>UQ>WQ>YQ>ZQ>\Q!$R:4!y`&!#l1+@2!#l1+@3!#l1$!z,+!$8u->Q!sc+!#l'-@7!#l'$@7!#l'/Q>T!t:,!#k},!sU%^Q@7!#k}/Q>X!sU,!#kO&@3!#kw,Q>[!sH67Q@!tp,@3!s:&!#kn~!#kn-fMQ>~O1S@!v-,fH!v,$fH!v+&S@9!#l<Y!#l0U!#l682!#l?3d!#lH98O2O3!#l1'!#l3I!#ku%2!s<87!$L;$7!s=2!%Qn&7O2S@:!#=X$!$gy9!sa37Q!$Mf%3!#l=e!$HWB!$M,$3HO2S@;Q2QQ!$f|'!#lr~!tI$!%}g$!#Uq%!tU%oO2S@<!$J3%fO3!$L`'Q!$L[+dO3S@=Q@;!'C6'!$hf~!$hf$11Q3o!#:F$>!#6s&!#kI/!v@y@<!uw-?Q@>!uiN!$QSV=W!$QS1!t3w!xY&@O2S@?!t>R!x6]@?!w~+!$NE\!t6F!%Yd'Q!$NT0!swV>GQ2YQ!$nF'!#tSGG!|E%!$,9+G!#P2&!&/d$dQ2S!|j&!yb,7!$OXh!s+$mi3@4__x7pB013@!#Pm%B!#s[N!s%&]f7Q1`f6!#9]%!#so+3GQ2zf5!$Nn$!#DV+!$Og'3O2f8!#=m,1]Q?gf:!si-f7!sT,4O2f9!sT-?!'Em&9!$P:1!$OW$!#;I$9O2!$O^$]!#bg%8!$5w$@@Q@@!#P;'@@!tm1@@!#F~$f9!&j0$!sB'!s$%!#t\=!#ttZmpB1!wK$!%\C<!$PA&k!%Ke&5JQ1`fW!#?m$!ud%PO2S@AfPfW!$NL-!s_,fQfXf?fVf>f]fffgp+046p+06b!$NC&!s+$!#u$Si3A!$Lx%!$K0$Ai3B!s7&!#s|$Bi3C!s7%!#t}%!t=%!#u[5i3D3H!$OW$3Di3E2r!#uD$Ei3F2q!s2%Fi3G3H!5]I$3Gi3H3H!$Og$3Hi3I3H!$P,$3I!sk'J3H!$Pb$3!#GI$!#vb~!#vb?O:Q!#S|C@!#S|h=!#S|'=!#S|3=!#S|1=!#S|4=!#S|KS@B!+Mw8O2S@CeQ!s&'8gQ?sQ?uQ?wQ?~!$M}0!v37f0!'%~%!$M~'!#QU&!s\$!+kk$Q6;Q:|g048c!#Pm%:|O2S@D!#Pm~!#Pm~!#PmV;P!#PmM2m!#Ph~!#PhzE!x>~!x>q1!#gl@!#?D9!+]RA!$O9$!+]RV^Q;S!+]S~!+]S~!+]S0!$N]0!#6E=@B!+>~3O2S@FeQ!s&'!#49+xQ?}!#3^'Q!$Mb$!%#<+}O2S@GQ2t!#>T$!#^N'5!#>Q,S@!#Se$S@IQ@G!#@v/?U!#^N'@4g04:FQ@5Q@6!%'^0!#XP/!%'E2}!sz%!/=C/!t;$J!#X\0!su1!#Xb/J!#Xb%J!#Xb3!tR2!#Xh-J!#Xh%J!#Xh3!s[2!#XL'G!#Xn1!sN;J!%&w3!sb$!s@$1rQ?YQ?[Q?\Q?]Q?^Q?_Q?`Q?aQ?bQ!$F<2KQ!wA&!#\/,H!vW-I!#\/%!wf'K!#\/1H!vK6K!vK&K!vK4!t:+!vE/K!vE&K!#\/4H!uo3I!#\/2!sH4KQ@H!v3,!s:'!$Hw~!$Hw/@8Q@9fUQ>~O1Q1]Q@AQ1`fP!v$&!#\$~!#\$6!s%/!'>5%4;j!#[s88vO2!$I:17^O!#\Z'2!sV,?e!#\>+!#]''9!s`08w!s`/!s/&!%'?+Q?7!s8$8Q;t!#AJ/;w!vE$!%+e78u!sz+!s7&t!s73s!tD,!t{+!#^@?!$KO@!s+/DQ1rf:O2f;!$J`,!s2/4!$K'&z!s=/!$Ku-!#^/%;!s65!t'$8O2!#^w8!tU4;!tU>!t+5@!#_E'!so/!sE+?:!s\8!t8%9!tb'!#_xE!#Y&l;P!#Xw;!#YaE;O2S@L!#_22;P!&2I,9O!,Py$!#\QO!%&gP=O6!t|G1:O2S@M!#bi~!#bi@@L!$Ng%!#b^8=WO3Q@M!#b[~!#b[2eO2S@N!#[MG@N!vW~!vW6!vQ+;P!vL/@=Q@N!vA~!vA,@!%72&!z5;>O6!#e~~!#e~$L!#e~0;!#e~~!|8,7O2S@O!#f1~!#f1/11Q1X!#Es$P!#f6R!v\@>!st0!yB~P!yBB?!yBH!tN]O!tNB@!tN1!#gZ[!#pb%d!%W0$@Q!#3AG!}p&Q!#gh@=W!#ghG!#gpf!#gh$i3K4__x8!s4$Ki3L4__x9!s4$Li3M5__x10!s5$Mi3N!s5$1!s5$Np!#hJ\!s%->_!%8=,I!%8z/mf;O2!%8w/1]f<Q1`f:!#F]&!#i'17!$]7$!#i'55O2f<!#i'0!#eS$;!#|\$;!sx42zf9!$^n'!sk%6O2f=!sk7<!#h~%!#iw';!s[,7O2f>!s[/!sG$:!%;02!s<$=!s<8?!s<%!t<+?O2fGO!$_],>O2fI!#jM-<!#jM%RQ2zf=!s3&S!#jW+S!#jW1R!#jW%>!$`]$!#jWc!#joe3K!s+$L!s+$M!s+$N!#k/E73!#k/0!%Q2$!vF&QO2fKfQfXf_fJ!$aV973O1fRfYf`fPf@fWf?f^f>fefnfop+01[p+04>p+06jO!#YO$!#Z,$!$a$93A!s+$B!s+$Ci3O!#jn%!%6;$Oi3P!s7&!#i0$Pi3Q!s7&!#i;$Qi3R!s7&!#iF$Ri3S!s7&!#iQ$!#Z4$!$b793Di3T3H!6IG$3Ti3U2r!t#%Ui3V2q!s2%Vi3W3H!%;Z$3Wi3X3H!#3O$3Xi3Y3H!#3b$3Y!sk'Z3H!6Ji$3Z!s+$E!s+$F!s+$G!s+$H!s+$!#l9%!s+$!#l2~!#l2c@B!+Ts8O2S@TeQ!s&'!#\p+yQ?|!#\p+!yX+51!+TR%;Vg04<V!,&2&V!$Se~!$Sep!#iQf!-0L,!#iQD4J!+i7~!+i7~!+i7/!#iN~!#iN~!#iN5!+abB!#@>$;QQ9|!$vo%!+amQ;!$aV%Q;S!xm$!+aa~!+aa~!+aa'!#3aAVO!%1G%!+MR$O2S@UeQ!s&'!#3\+zQ?{!#3\+5RQ5O!+/+$!#v+$>9Q@DQ!#pd~!#pd~!#pdK!#VGD2SQ=JO3S@VQ2YQ!$`&'!ztG?l!#SQ$!#HN'@V!sr$!{#Q1^Q3Gf0!';G$@W!#At%0Q3K!'~K%S@X!#BL+X!#Du'@W!sY$!#r602sp!#r7~!#r7y!{YB!+%L1O2S@YeQ!s&'<6!{Y%!'o4-g04?\S@Z!s}&@B!$RC%?vQ@0O3S@[O3S@\eQ@\Q2;Q2C!$R8$@]Q@[O2Q1IQ@]g04@hS@^Q3dg04B5Q=sQ2A!$XU%<n!t]$3yQ<n!-Oe%!$Qa&_Q2AQ<nO1!'og$1r!%Z/6!-^6&3g!%Xl5!s\6!-_Q,!6J/4!$+M&i!s/&8c!si41!si-!s%$!-`76!tGB!-_^4!t>'f!t>7!-``1!-`u0!+k_$!s$;!su=!-ac71!su&S@`!sxL!t`2!s%'!sh;!x8=!si/!s~434!su9!t#A1!s+1!s/-!3JG%!sp9!$0y9!#mS'2Ag04C>O1O5S@aQ4]Q9]O1S@bQ2\!tU$xQ3t!s/l2AQ1x!t\7S@!z]%?!|3$Q:sQ<n!-UX,@d!sD6V!$4,%!s<&!sJ8^!sJ1!s<&E!#p?$!s<&!$d8/@eg04DIS@fQ3iQ<pQ=tQ57Q!$67d>!$67'>!$673>!$671>!$674>!x<@2Q?pO5O7Q!#4r$gdQ@gg04E[p,2fxQ3dQ@aQ@bQ@cQ@e!uL&?pp+06B!uNc?!uN+?!uN4?!uN2?!uN5?!uN?S@hQ8l!$8`$Q3!0p5%6@Q3kg04FlQ9FQ8cO1S@iQ!#6s+^!#7%'@_!s/&9b!sF,66!#7I-!-iV&!s4&8!s409!s40:!s4+9R!s/&<g!s8'!-cI%!s4&d!s],8u!s=,A!s/=!sX'9E!t%'f!s/'l!s/'h!s/'j!s/'k!t6,91!t6+<e!s=-3!s=,!vC-95!uQ/9!v109!v109!v1099!ws%!#:h$!s$aS@j!#4+$H;S@kO1Q@!wl$=jQ!&P3'!&Oz'!&Oi'!&OX'!&OG'!&O6'!&N}'=rQ!&O-14!%of&<tO1O1S@!'nn%!sJ0!$0a&!sB7b!s=866!s=97!s=98!s=99!s=9:!s=9;!s=87^!s=88s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=890!s=9!xh992!s=93!s=94!s=95!s=9!yU99!yU99!yU99!yU&!&W>4!s$c!t8$yQ=|!s/&>0!s/'!sA'>7!s/':Q2AQ=y!~s/!#G=%=yQ=yO2!#3=$=y!#3S$7dQ?sQ<nO2S@mQ7g!s4%Q?z!'x<$3yQ!s=0yQ9^!s=6x!-p2+!sB4wQ9V!s=6v!sY-2AQ@m!#4u/9S@nQ<9!$=L&;Q7dg04IGS@oQ2C!+8F$2S@pQ7gQ!s9,Q!s[$O4S@q!#JD%pg04JV!#<d+2\!#<g%!#?;4@h!#=R%S@rQ!+9R&8Q@qO3dQ2]g04K]S@sQ16!-=^$6f1!$6D$1IQ16f2O1f1!0UC$IQ1rg04L;S@tf3f2O2Q!s/$!,sc$@u!#l_-Q@t!3Zu$!s/%0O2!sh&6f3O1f!,a1%1000S@vQ@u!sB&4O1!t$$!sB&g04Le!7Jm%3f0!-ZE,12!s-%0i3[2b2pB013[i3\2b!#r8$\pB012eS@wQ!uR4@vpB113[!s+$\pB1!sO$xf0Q1<Q3jQ1QQ3iO1S@y!#d&%3iO!-X9&@t!sK%!uO$Q1<Q@yO2O3d!+cR%[f6f5f4f3f2Q8MQ@]Q@[!s+$!#Oy&!$S0$C!$S0h@!#AO'@!#AO3@!sU,Z!s62!#AO&@O!$S0Lzf0O3i3]1l!v}$]f1Q@^!z>7rO7f0O6ON!/1w-g04MIS@{Q@zg04NTQ@nO1S@|!yn%]Q!6p8&Q!6p3$4O^g04PlQ<pg04R:O2Q@|!$:B$tO3S@}!sT$!/-x,!5et5!tD%SCS@~!%-O%AQ@zQ@nO4!/3U:!5h]%6!5h]3!+1&$!u2$TM!u2%A0O2O1g04UUSA1Q@z!s_$g04Vb!sG&2O!0w,&!#X{&!/0Q$!/5//@{!y$&D!y$iA!y$+A!y$4A!y$2A!y$5A!y$MA3Q!x-0!w[5F!w[8Q!wV+BQA3!wV@!1u2%6B!wV9A3Q!wL%QA1QA3!sy&!w=9!/9DF!0gV%6!0gV38d!s=,!/O>42\Q2\O3SA!+?-,!/7=-!0gK>2\!{8%A5!/7A'SA6!/7D8!0gJI!ym1F!ymiC!ym+C!ym4C!ym2C!ym5C!ymN7!ymCH!ymBDQA7!ym@F!xV&D!ym:7!ym/7!sy&!ym3!w+0G!w+iD!w++D!w+4D!w+2D!w+5D!w+N8Q@|!0kk$!w+11J!#=f$!w2&I!w2BEQA8!w2@!5qT%6!5qT11!w2'8!w2/8!sy&!w21!}qG!4Qq%6G!}q9!4Qj4!}c;!4QX8!}I;!4Q=H!y=+I!y=iF!y=+F!y=4F!y=2F!y=5F!y=LQ@|!0q,$!y:46!y:-L!y:BH!ut&J!utiG!ut+G!ut4G!ut2G!ut5G!|3N9!{A@!3ud%6!3ud14!{A'9!{A/9!sP%!{A3!vx57!vx-M!vxBI!vx&K!vxiH!vx+H!vx4H!vx2H!vx5H!vxN:!vx@!5w_%6!5w_15!vx':!vx/:!sP%!vx0!#39F!4[1%6K!#398K!#39KK!#39OOf1O2SA;!#3<C!y-29!y-$!s^3!x}0L!x}&N!x}iK!x}+K!x}4K!x}2K!x}5K!x}N<!x}@!3re%6!3re18!x}'<!x}/<!sP%!x}1!vD/M!vD&O!vDiL!vD+L!vD4L!vD2L!vD5L!vDN=!vD@!5{D%6!5{D19!vD'=!vD/=!sP%!vD-!|AG!4aQ%6O!|A9O!|ALO!|AP!4`uH!xO+O!xO&Q!xOiN!xO+N!xO4N!xO2N!xO5N!#<\M!xL>!3o%%6!3o%1!+`~&!uh%R!uhiO!uh+O!uh4O!uh2O!uh5O!{9N>!zS/>!uW%!zS0!v+9!5~k%6!5~M$SA?!v/+=Q1Q!#qg$A@!sH,O4SAA!,5''!s{/!sa3!vj+S!vjiP!vj+P!vj4P!vj2P!vj5P!vjNBQ@i!vj+B!us%2AQ@!5H'$!voA!2+$%6!2+$1>Q!vd%!2'y&!}9%ef0O1QAAQ@wQ!#^t&8dQA@!,jQ&c!#^l18d!#^l'A@!#^l/!#:~&K!sM$c!6j,&<!sj$dO3QA@O!/@~$=QA@Q1=!u7;!3l@%6!3kz$SAC!u:+@f0!s?,O!$Ue$=f1Q8df0O6!sv;!4lq%6!4lq1?!#5A%!4lj&g04Wk!#66C!6&'%6U!#668U!#66KUO1O1SAD!#69K!6%RCf@Q1z!{x1!vY-!to&!3oo-!7T9-@O3SAE!u#31JfAQ3pO2SAF!u1,!$/O$AGO3SAH!sP0rO2SAI!+tG2AJ!uV'SAK!t1$5!s\0!7SA/!sO'L!u|01JfB!#Gt,!3pX5SAMO2SANO2SAO!#Y5$zQAEQAOQ!6z=-@!+|'$AP!6um:@!+|$$AQ!+|$$AR!sD3yO2SAS!+{}$AT!sD233O2SAU!+{z$AV!sD3=O2SAW!+{w$AX!sD3BO2SAY!+{t$AZ!sD3FO2SA[!+{q$A\!sD3PO2SA]!+{n$A^!sD3YO2SA_!+{k$A`!sA0_O2SAa!+{e$AbO2SAcO2SAdO2SAeO2SAfO2SAgO2SAhO2SAiO!/L{$=!wQ&V!1q#%=!s|%f0!vw-!}W%p+01]QAPf8Q2nQ!/J&$3xQ2nQ!7XK:!7X8'3|Q!7Wi+SAj!{W&6!xJ$RQAi!tY3r!tY12u!tS/YQAQf8Q2r!tS-rQ!s|2TQAh!s|3y!s|13!uQ0UQASf8Q2y!s|-y!s|3VQAg!s|233!s|2:!s|/QQAUf8Q33!s|,33!s|3XQAf!s|3=!s|2?!s|/MQAWf8Q3=!s|-=!s|3ZQAe!s|3B!s|2E!s|/EQAYf8Q3B!s|-B!s|3\QAd!s|3F!s|2M!s|/@QA[f8Q3F!s|-F!s|3^QAc!s|3P!s|2V!s|-5bQA]f8Q3P!s|-P!s|3`QAb!s|3Y!s|2]!tz/IQA_f8Q3Y!s|-Y!s|/!ss2_!ss2a!ss/AQAaf8Q3_!ss-_!ss-O!'^K1O4QAEe!u/$KQANQA4!s2$HQAJg04XEQ1=QAF!#AH/W!#AH_<5!#A2/T!#A21!s6,;U!#@~Gg04XcQ@jQ3p!uX$1QAGf=Q3pO!-bZ$=QAG!vd$AH!#>~&D!v]/!#:7'!0M[%!vi%!sa'DO2Q1JfB!t+$f0O6i3^1!$cL$^!w^0WQ3r!#4x4!#:f+!wh+6LQAIf9Q3!#3O,3!#3O-O4i3_2_HpB013_!wT$LQAMQA5Q8JQ!030+x!%zt$22Q:Zn01!/9M$!/~v$B012`Q1OQ3tf0O6Q:Zg04Ym!#7a+B!#;~1f0O!$O@$[i3`2Hx!tJ$`!#<3$f:f1g04ZLf1QAjQ3~Q2]f0O5O2i3a2Hr!sR$!$oT$?!yl,i3b3Hms!vH$b!t%'c4__rc!s:$c!s]$bi3d4Hinv!s4$d!-dO$n211100001012!s/$!uI&[i3e3Hf!t@%e!sSEf2HR!sR$f!sRC!s+$@!sL'0!sL-12A!sL$212`i3g5Hacc!uL%gi3h4Hac!uF%hi3i4Hsok!s4$ii3j3Hf!uo$3ji3k3Hv!s3%ki3l5Hpin!sk%li3m4Hsc!$gz$mi3n4Hsc!$g,$n!#T9F;!#E%%9!#E%89!#E%B<T!#DrK=!#T,De!01>%7O1!|;%o2H!v>%oi3p2A!$j@$pi3q2L!s2%qi3r2F!s2%ri3s2G!|l%s!usG6!us&4!us33lp+06!0Ac$!sD&!#wV4!ty%3O!0/q>4O!#wZ<!sf,!0/yE8!v[Fi3t2C!%Zp$ti3u2C!xv%u!s+%i3v3_H4!{7$vi3w3AS6!s3$w!zv+0!{p;x3_H3!sS$x!sSEy3_H!$/n$y!sSEz3_H!$07$z!|M7!sS1{3_H!$|,${!sSE|3AS!t$%|!sSC!sL$_!sL?!#4-$}2BT!vk$}i3~2BS!s2$~i403A!%^n$40i413A0!s3%1i423A0!}R$42i434Wlb!}n$43i443Ww!s3%4i453UW!sN%5i463UPB!s3$6i473UT!xB$47i483UT!sM%8i493US!s@%9i4:3US!s@%:i4;1U!s1$;i4<2Q!wR$4<i4=3Q19!s3$=!#5#'!w_;4>3Q2!y6$4>!w2D4?3Q!%$K$4?!#6UC4@3Q2!s3$4@!sSEA2Q!u%%A!tTEB3Q18!sS$B!t#EC3Q!%'Z$4C!sSED2Q!t#%D!y;C!#3}E4!3rn%4!3rn84!3rn$4!3rn?4!3rn?4!3rnC4!3rnH4!3rnEei4E3L8!x@%Ei4F2L!vJ%F!wxEG4L10!wL%G!wLEH3L9!zQ%H!sSEI3L6!t$%I!sSEJ3L1!t$%J!u'EK4L12!uY%K!t%EL3L8!sS%L!sSEM4L1!|&&M!sTEN3L7!~;%N!sSEO3L4!t$%O!sSEP3L!|'&P!sSEQ3L3!tU%Q!sSER3L5!w0%R!sSES3L4!vZ%S!sSET4L11!tV%T!}\Ci4U2G!sR%Ui4V2G1!s2$V!s^+!#5m5213?pB013yi4W3SST!sY$W!yFEX3SPB!sS$X!sSCp!#;OGp!#;HGp!#:sC!tm%Y3SSS!tm$Y!sSEZ3RTC!sS$Z!w&C!#5`E3!3&/%3!3&/83!3&/$3!3&/?3!3&/?3!3&/C3!3&/H3!3&/Ee!y5'[2A!{J%[!yg?!vp%\2A!#<$$\!sRC!y32!sL?!y3l]2A!|%%]!sRE^2A!s2$4^!y1f2k!y1%2i!y182h!y1$!sD&!y1:2h!y1?2i!y1C!sf$!y1E2m!#;kG_3HHIpB214_i4`3Hfl!s3$`i4a3HKF!s3$ai4b3HIN!ve$bi4c4HOU!#3o$c!yaEd5Hstrm!sU$d!wvEe3H!#4F%e!sSEf3HHD!sS$f!sSEg3HPV!sS$g!sSEh2HW!sR$h!sREi2H!#4Y$i!sREj3Hsp!sS$j!zNCi4k2H!#5,$ki4l4HGR!vd%li4m2MF!s2$m!tAEn3_H!~W%n!sSEo3_H!~X%o!}dHv!sLC!y7Cp!#N~Gp!#NwH4p2Zs!u4$p!sxH!#:s~!#:s/2!u`+i4q2MP!tr$q!wUEr2M!yq%r!tRHy!sLH!#=a~!#=a5s3Hsc!u;$s!sS'1!{Y<t4El!/SF$4ti4u3Eh!s3%u!xjEv3Ew!sS%v!sS=i4w3HS3!sM$wi4x3HRZ!s3$!#VAD4y2H!#4H$!w,+!#Q_6!u>%z4HRG!s4$4zi4{3P!#RB%{i4|3P2!#Cl$|!v-?!tB%}3P2!#;2$}!sSE~2P!t#%~!w\D503P!#SP$50!sSE13P!#Iw$51!tTD522P!ub$52!t#E33P!#R{$53!t#E43P!#Iv$54!sSE52P!t#%5!tT?!ws$563HmbpB2156i574AZ_p!sa$7i584L!s4'8i594F!s4'9i5:4GA!s4&:i5;3H!z=%5;i5<3Hai!s3$<i5=2Hh!s2$=i5>2Hl!s2$>i5?3P17!s3$?i5@3P1!zU$5@i5A3P!%Y9$5Ai5B3P!%YU$5Bi5C3HRF!s3$Ci5D4HSPL!s4$Di5E3HA!sA%Ei5F3HDI!s3$Fi5G1X!s1$GpB012hi5H2m!t,%Hi5I4reg!u/%Io").
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b7 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <> 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  ltac2:(KReplay.run1z (kr_t_DStA6a_Uh2 ()) [] "#8hWp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008PS1Ef2f1f0O<g00:1S1F!s]:Q1DQ1Ef2O8g00;LS1G!sO%!sF$5flush!sN$f3O5g00<eS1H!sH&spf6O3g00>?S1I!uR%>YS1Jf7g00?`S1KQ!v\$@CS1L!vJ$!vo$MO1S1Ng00@aS1Og00A=S1PQ15Q1NO2dO3O2g00A`S1Qg00BjS1Rg00DBS1Sf4O1g00EgS1Tf4O1O2O1O3Q!tL$Q1Jf8Q!tB$Q1LQ11!t=&UO1S1VQ1OQ!t3&V!t3&Q1QQ1Sf5O1!sk19!sk12!s+$!xT&WO1S1XO1S1Y!sx-Y!sx,g00GGS1Zf6!s}3:!s}1!yA$[O1S1\!sp-\!sp,!wE'O1!w'$HmS1]g00IHS1^g00IdS1_Q1Zf8O1!vO$JBS1`!s7&g00J^S1aQ!w>&!u4&b!tK'!s%+!s?&cO1S1dO1S1eO1S1fO2S1gO2O2Q1]Q1^!s]$3O1Q1Sf9O1O2!s:$!s2$!sx4!s%8!s|$h!v0$!s$0S1iO1S1jO1S1k!t>/_g00K;S1lg00L]S1mf:!sV%nO2Q1`Q1nQ1aQ!uG&!|z$oO2S1p!sj+`Q1_Q1Tf;!t}%`!s2&Q!uM'!vH$<O1Q1RQ1S!s0%Tf<!yi$2g00N;S1qQ1Ig00NTS1r!wT'Q1_O3S1sO1S1tQ!sI$Q1rQ1Zf>O1!sC$O1!s=-lQ1mf?O1!sB+g00O2S1uQ1Tf@!vp%@!x/&OTS1v!ty&!sA/!w3&!s9$T!sT+P8S1w!sQ3O3Q!s;%A!s;%A!sS'US1xQ!t++B!sD%B!t+-!s9$T!s9'!wK&Q1xQ1rf!s@$D!sZ%DO1n010!s#$20000S1y!sk&y!sF&O2O2f1!t9&C!s]%C!tW&Q5S1z!t''!s{$!sc&!t//!sP%PS1{!xP$!xH$|!xA'bO2S1}!si'o!x:&_Q1pO2!#6>&~!s/&20!sN'bO2S21g00R8S22g00RTS23!t,%f1O3pB0000i202HapB0120S24Q21Q22!si'!t-+pB1!sF$5Q!to&fO2S26Q!td,f!td,g!td+27!s/'8!t#&!tO&f!tO,!tI'9!tI1g!tI3:f1g00S8S2;g00SRS2<g00T8S2=!ue'O2Q1}eS2>O1S2?Q27f4Q!s3%@Q1~p-0Q1rg00TYS2Ag00U9S2B!z]$UeS2CQ!s3&VES2D!xr$O2S2Eg00VcS2FQ1r!sE$WAS2Gg00WeS2H!s;'XPS2Ig00XoS2JQ2Jg00YOS2Kg00YoS2LQ!sQ&Q2IQ!sG$Q!sB$ZSS2M!sB:[7S2N!u#%[bS2O!|j$_O2S2Pg00\ES2Qg00\lS2R!sA$3O2S2SO4g00]OS2TO7S2Ug00]oS2V!t27f3O6S2WO7g00^SS2XQ2JO1Q!t_9Q!tZ$Q!tJ$_5S2YQ2SO4Q!t5%ZO8g00_\!s_,KO2S2[g00`>f0f2Q2;Q1xg00a0S2\O2S2]Q1I!s9&Pf0f2O2Q2\O3dg00b<!ua%f1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yo$4i254__p!s4%5!xr%!#6+'f0O2S2_f!}H'!s0$S2`!z8-4!s+$5f0!~;&K!#6O%!s2&f?O3i267__arith!tP$6i277__sat21!s7$7i28!s7%19!s7$8i29!s7&8!s7$!s=+:!s_&0!s7$:!se%Q1|Q20Q24Q25Q26Q28Q29Q2:Q!{K$Q!{D$!uM$rQ2A!{,$Q!{5,b[S2a!sA$!{;$2O2S2b!|Z$c9S2c!ww$O4S2dQ!{J&Q2G!xp9!y/@SQ2QQ!zI&!#<l%2S2e!y:&Q!ytISQ2YQ!s[+O8Q2[Q2^!xf%!xZ%!xQ%!xI';4__x2!s4$;!uw&1`f0!x>&f1f2!#3L/!x:%;f0Q1S!x7%!x2%7O3!x#%!w5%!wR%!w^/!wS/O4i2<1T!tC$<f0O1!#9D%C!sv%C!#8,$!#8?'S!#8?,S!#8?/!xDG!zn&!xD2Q2E!wsDL!x2V!#3j$L!x++fQ!~F/Q2W!x7/Z!weC!}$%S2g!}'-!#B5'f0O2!wm$!|{7S2hf!#:e$!wm&kO2!s2&fA!wrO!|GK!v~?!zoF!#5`+i!v1A!u}$^f0!#3~$j!uj%!zM+O1!uPMO4!z?,i2=1bn200212=!#@5%11000!s'$i2>2b!#3U$>!s+$=!#@z,RQ!#BD1S2!w2$^Q2kQ!#B@'2S2leQ2lf=Q!#Lx-DO3!sq$!#Id&E!#Id,8O1S2mQ1OO3S2nO!#IS$1S!#J=$!sZ:!#Pj$WO1S2oO1S2pO1S2q!sj&r!sj$!sN-!s%Jj!#HP4!#HZ,2s!s,%tO1S2u!tjA1Q17O1S2vO1S2wO1S2x!tj&yO!#Lu%cWS2zg00d4S2{p,1S!#I$,!#K@'2|O2S2}O2S2~Q2tO2S30O1S3!v9>!tB$32!t=%3!#O-%2z!t0%!v0/1!sQ&4O1S35O1S36O1S37O1S38O2S39O1S3:!u_AMO1S3;O1S3<!t@&=!t@'Q2{Q39Q!u4$3>!u4$O1S3?!swAXO1S3@O1S3A!sw&B!u96!tA%CO1S3D!s}%E!s};b!sm&F!w?'dQS3G!#U3%!y82dO1S3HO1S3IO1S3J!wJ$3KO2S3LO1S3M!u2>1!v'&NO1S3O!tC&P!wE?!s+,!s/%UO1S3QO1S3R!tG%S!z>03TO2S3!sK$V!vbA!sJ$WO1S3X!tV&Y!tV=!t_-!tF'Z!tF1[O2S3\O1S3]!#T_-!tC-!yZ%^!t;&_!xp0\!xp&`!xp+aO3O2!s$1g00dnS3bQ1>!s%$]g00eHS3cg00fVS3dp,3RNGg00h1S3ep,2fxfG!tO$<!uE-!vl/1!w%-!s%'36!uL,fO1S3gO1S3!#T#3S3i!uA&jfEg00i8S3kO5Q!tG'0g00jRS3lfDO1fEQ3kO5O4!wX$!#5I,0O3S3m!wn'xg00l7S3nfDO1Q2\!x021!x01cO1S3oO1!tU&pO2S3qQ1QQ1ZfE!ts$3!sb6\!sU&!#5V$!#Xo-S3s!#@l&!t_+Q!tZ%g00m]S3t!sx8N!sx&u!#6P%_!ss%v!sq'6Q15O1S3w!uZ+n=S3!v@%oJS3yQ3wQ3uQ!s/&p!s/&!ub,d!uZ+z!sB49O1S3{!sE&|!sj'rQ2AQ3wO1S3}O3!s$'S3~O2Q3tO3S40!u?,2f1O2S41Q1JfIf1O2O3!u1%i2?1rpB112?!zB'i2@1RpB012@O2f!sk-GQ!#:4>HQ2rO2Q!#8`3HQ2yO2Q!#7Q3HQ33O2Q!#6W3HQ3=O2Q!#5v3HQ3BO2Q!#573HQ3FO2Q!#4B3HQ3PO2Q!#3&3HQ!~d$!}z1HQ!}d$!}I7!sc0I!u[:I!u[:I!u[:I!u[:I!u[:I!u[:I!u[:I!u[7I!u[;Q!#3w,Q3cQ!#3m&!~G+KQ3jfIQ!~[1Q3lfHO1!s>&!~V%!~F-Q3nfH!~A4!}t+I!}t&!}G:HO1!{+$Q!|r+3wQ!{8+!{/%M!{//!{&1!z}7K!x&:L!x&:L!x&:L!x&:L!x&:L!x&:L!x&:L!x&7L!x&<!sa/M!uA:M!uA:M!uA:M!uA:M!uA:M!uA:M!uA7M!uA9!zCDOQ3jfM!zC6LO1!s>&!zC8L!zC=M!zCAL!zCFQ!zCQO!wh:P!wh:P!wh:P!wh:P!wh:P!wh:P!wh7P!wh:!s_/Q!u#:Q!u#:Q!u#:Q!u#:Q!u#:Q!u#7Q!u#7!ygDSQ3jfQ!yg6PO1!s>&!yg8P!yg=Q!ygAP!ygFU!ygQS!wN:T!wN:T!wN:T!wN:T!wN:T!wN7T!wN8!s]/U!te:U!te:U!te:U!te:U!te7U!te5!y3DWQ3jfU!y36TO1!s>&!y38T!y3=U!y3AT!y3FY!y3QW!w4:X!w4:X!w4:X!w4:X!w47X!w46!s[/Y!tK:Y!tK:Y!tK:Y!tK7Y!tK3!xWD[Q3jfY!xW6XO1!s>&!xW8X!xW=Y!xWAX!xWF]!xWQ[!vr:\!vr:\!vr:\!vr7\!vr4!sY/]!t1:]!t1:]!t17]!t11!w{D_Q3jf]!w{6\O1!s>&!w{8\!w{=]!w{A\!w{Fa!w{Q_!vX:`!vX:`!vX7`!vX2!sW/a!so:a!so7a!so/!wGDcQ3jfa!wG6`O1!s>&!wG8`!wG=a!wGA`!wGFe!wGQc!v>:d!v>7d!v>0!sU/e!sU7e!sU,!vkDgQ3jfe!vk6dO1!s>&!vk8d!vk=e!vkAd!vkFi!vkQg!u|7h!u|-1z!s>,i!#VI?i!#Nh+S42!sA3!#Gf&S4!s\3!#A@'S44!sA3!#;N&S45!sA3!u,'S46!sA3!#6S&S47!sA3!uN'S48!s>0!~1'S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2fQQ1zQ42Q4?fM!s1$3Q4>fI!s1$4Q4=fE!s1$5Q4<fA!s1$6Q4;f1!s1$7Q4:f=!s1$8Q49f0f9O4!s$1!u&2!#\A$2m!$8W+2m!$8W-!wQ8!s[&q!s[-q!s['!#SR3!sU+x!sU-x!sU'3!t+;32!sU,32!sU+:!sU;<!sU-<!sU+?!sU;X!sU-X!sU+]!sU;A!sU-A!sU+E!sU;^!sU-^!sU+a!{m/!sR'1b!$<r,b!sR+MO!#\d3ffQ!$BmG!$B6%ifhfgO<!#gW$ojS4@Q3d!#iV;!#gC2!s%-2oO1S4A!#g-14B!s71!s;%C!t/:!t%$4BO1S4D!s\5E!te<!sT7Fg0111!us=O6S4G!v@1g012IS4Hg012fS4I!sV$O!$?$$7O1S4JO2S4KfifhO;!vP$14KS4L!w4Mjfig015cS4MfhO1g017CS4N!s2&8aS4OfhO1Q1mfhO1O?!yN'rQ1T!s?%T!tc&!yj,rg01:?S4P!sG$4P!sG-!s`$4I!s?%!uE'!#F^KmQ3jfk!#9S5jO1!s>&!#9S7j!#9S<k!wd$!#9S;j!#9SEo!#9SG!{,%4CQ4EQ4FQ!xX3Q4Kfkfj!x4$Q!x/OmflQ4MfkO1Q4N!s,%O!s,$1m!uS$!wx1k!wx:Q4P!sb%!ws7k!ws8!tvRnfmQ4Mfl!tv%!s,$O!s,$1mfl!tv4l!tv>l!tv;l!tv5!yiDqQ3jfo!yi6nO1!s>&!yi8n!yi=o!yiAn!yiFs!yiI!wENpfoQ4M!tK$4N!s,%O!s,$1mfn!wE4o!wE>o!wE;o!wE6!s{/p!s{>p!s{;p!s{3!x@DuQ3jfs!x@6rO1!s>&!x@8r!x@=s!x@Ar!x@Fw!#EXK!vJ$r!vJ>s!vJ;s!vJ4!s]/t!s];t!s]1!w#DyQ3jfw!w#6vO1!s>&!w#8v!w#=w!w#Av!w#F{!w#N4P!sy$!v+8w!v+1g01;b!#7`Cyfxf=!#@B%1<mS4Q!sY/fy!sR'fxO8!sK%>>S4RQ3d!sB%fx!vP$g01?NS4SfxO1!s5%@kS4T!sM'p!sM,B:S4U!tY+fy!vt$g01CGS4V!sz%g01DQS4W!w7%4Vfyg01E_S4Xp,1!|e$KO3Q1=!$T%&A!sr&0O1Q2XQ1@O1S4YO3O1S4Z!sK+!w-$1Q!s?%!w3%i2A1x!w8$AO!#D#/!tF$!v$1z!v$+y!v$$Q!u{%!s=$fy!yM%4Sfy!uv$Q!uq%z!sV&!sC%!ul-z!uQ+!$/&$!ub-zQ!u]4!u;/|!u;4!u65!{nD~Q3jf|!{n6{O1!s>&!{n8{!{n=|!{nA{!{nEp+01A!#94H!w`1|!w`+{!w`/}!w`$|!w`+|!w`/}!sV$|!w`5}!wO+}!w`3}!w`@p+01@!wcG!to+~!to$}!to+}!to/~!to$}!to5~!t^+~!to3~!toDA!toD!yRCp+01CQ3j!st$!yX5!u|$O1!sD,!y^7!sK&!ya:!sb$!yd@!sf'!ygFE!ygIRQ3d!tF$!ya$!t,$!w\&!t\&!w_+p+01Bp,1p!s?%!we3!sE$!wW'!sR'!wk/!s:$!wnDD!wnE!tl+B!tl2C!tl'B!tl8C!tX/C!tl6C!tlDE!tlB!yZGG!yZ&E!yZ9D!yZ%E!yZ@D!yZ@E!yZDD!yZII!yZIS!sy'!wS/F!wS'E!wS8F!w?/F!wS6F!wSDH!wSC!t]/G!t]'F!t]8G!tI/G!t]6G!t]DI!t]@!y0GK!y0&I!y09H!y0%I!y0@H!y0@I!y0DH!y0I!$4jH!wD+I!wD'H!wD8J!w0/J!wD6J!wDDL!wDA!tB5K!t-/K!tB6K!tBDM!tB>!x^GO!x^&M!x^9L!x^%M!x^@L!x^@M!x^DL!x^I!$3,H!w%2M!vm/N!w%6N!w%DP!w%?!sn+O!t&6O!t&DQ!t&<!x'GS!x'&Q!x'9P!x'%Q!x'@P!x'@Q!x'DP!x'I!$1IH!vU%Q!vi6R!viDT!vi=!sl+S!slDU!sl:!wUGW!wU&U!wU9T!wU%U!wU@T!wU@U!wUDT!wUIY!wUNU!vSDX!vS:fV!#\ZN!sp$!vf%4Mp+01VO1Q4N!s0+O!s0'1m!s0&O?!#Qt$G2S4[!#85%Xg01H;S4\!u%&1!$fw$g01IIS4]g01IhS4^!s8$JGS4_Q1r!t>&W!${V$1K_S4`!s=2O7!y\$!t4/M7S4a!t4'bQ4]!s%$^!#k{$bQ!t$&N!si+Q!s{&N!s{?NCS4c!s{-!sn+O!sn4O!sn1g01OOS4d!ss-P`S4e!ss%!w8&1S!v\&WO1O6!s\%QlS4f!s\'!sN$!sJ-4!sJ%S;S4g!sG83!sG%T^S4h!xYPY!su$!sp-<g01V:S4i!sT$!wC,!vP,!uj,!s]-5!zw'!#;9J\!}]&Z!}]9Y!}]%Z!}]@Y!}]@Z!}]DY!}]I^!}]I!yW'ZQ!{]3!zQ'Q!{N/Y!y\/!s8,!zL2[Q!{D0!{71Z!{74Z!si9!{2=Z!{24!si/d!si,!{$:Z!{$&Q!z{+[!zZ/Z!z{&Q!zv%!sB4!#9R$!zqQ\!t`%!sk,<Q!zl1Z!zl+Z!zl+Z!zl+Z!zl4!vK/\!w6?[!w64[!w66\!w6?[!w64[!w66\!w6<[!w64\!vr/[!w61!sB4!w6W]!t`%!sk,!w63[!w6+[!w6+[!w6+[!w61!~zG`!~z&^!~z9]!~z%^!~z@]!~z@^!~zD]!~zIb!~zQ^!yu?]!yu4]!yu6_!yu?^!yu4^!yu6_!yu<^!yu4_!yY/^!yu1!sB4!yuW`!t`%!sk,!yu3^!yu+^!yu+^!yu+^!yu2!vI/`!vI?_!vI4_!vI6`!vI<_!vI4`!v,/_!vI1!sB4!vIWa!t`%!sk,!vI3_!vI+_!vI+_!vI+_!vI/!}>Gd!}>&b!}>9a!}>%b!}>@a!}>@b!}>Da!}>If!}>Qb!y0?a!y04a!y06c!y0<b!y04c!xl/b!y01!sB4!y0W!t`&!sk,!y03b!y0+b!y0+b!y0+b!y00!u\/d!u\<c!u\4d!u@/c!u\1!sB4!u\We!t`%!sk,!u\3c!u\+c!u\+c!u\+c!u\,!{dGh!{d&f!{d9e!{d%f!{d@e!{d@f!{dDe!{dIj!{dI!xC'f!xC<e!xC4g!x#/f!xC1!sB4!xCWh!sp$!sk-!xC3f!xC+f!xC+f!xC+f!xC-!u-/h!tj/g!u-1!sB4!u-Wi!sp$!sk-!u-3g!u-+g!u-+g!u-+g!u-'!zIGl!zI&j!zI9i!zI%j!zI@i!zI@j!zIDi!zIIn!zII!wm'j!wQ/i!wm1k!sB/j!wmZ!v?$k!sk-!wm3j!wm+j!wm+j!wm+j!wm+!te+l!te/k!teZ!sc$l!sk-!te3k!te+k!te+k!te+k!te%!yRF20!yR&n!yR9m!yR%n!yR@m!yR@n!yRDm!yRH22!yRI!wL$n!wL/m!wLY20p+01o!sk&n!wL6n!wL+n!wL+n!wL+n!wL&!tGU1!w`%!sm%o!tG6o!tG+o!tG+o!tG+oO1O5!xkG4!xk%22!xk821!xk$!sD&!xk:21!xk?22!xkC!sf$!xkF6!xkI!w-Q3!uU%!vT$21!w-$1]g01WSS4!v7$3O1Q1]!sz&!s6+Q4Ug01Y1S4k!t1@!t#&2O1O8!w5$!si%!zI%V!s3$Q!%?A'DO2S4lQ1DO!#f<525!#te@!y40!tt$!y4$!s0%O!u0+m!s0&!y4I8!y4&6!y495!y4%6!y4@5!y4@6!y4D5!y4I:!y4E!sB%f0Q!xH%5!xH26!xH'Q!xCI5!xC'7!sd%!xC-6Q!x6=8!#yuB!t`,7!t`R6!t`'!te%!t`/7!t`>9!#v8>!yn17!yn+7!yn+7!yn+7!ynK<!yn&:!yn99!yn%:!yn@9!yn@:!ynD9!ynI>!ynM!x#,9!x#R9!x#';!u2%!x#-:!x#><!#{9B!tNK:!tN'<!tS$!tN/;!tN>=!#wr<!yM1;!yM+;!yM+;!yM+;!yMK@!yM&>!yM9=!yM%>!yM@=!yM@>!yMD=!yMIB!#4=N!wmK<!wm'>!tX%!wm->!wm>@!#|aD2?!sf>!$@_:!xS2?!xS+?!xS+?!xS+?!xSKD!xS&B!xS9A!xS%B!xS@A!xS@B!xSDA!xSIF!xSO!w,$A!w,>D!w,IB!w,+B!w,+B!w,+BO1O5g01ZJ!#A=B!&,a'ra!#AJ-,2HHO<!v/$!%`V$D!sD$O2Q1^!sN&!%\c'hO1S4mO2S4nO2S4oO2S4p!sa-_p,1SO2S4qQ1^!%VI:1Q!%V<14rO2S4sQ!s{%tO2S4u!s{'`Q1_!#v<'O2S4v!t$%!#vP+4H!tl$!$Xk'2S4wO2!ss$O2S4x!tm/!#k2'!uT$!sm$!#kC&!s[0y!s[1c!s[3c!tJ0!$V6+2S4z!sm-{!sm1X!sm3!$'E,!s[,|!s[1e!uq,}!s^'!s:&!vx03oO1S4~O1S50!vt$51O2S5!s~%S53O2S54!t%/g01[lS55!y9$!td-!s8+Q2zg01]8S56g01]XS57!$l:$^8Q1m!ui'!t4$8O1S59g01_Y!sA3:O2S5;!uT'5<!tN/a<S5=!tN-`!tN$!s8'!#eX$g01bG!s{3>O2S5?!s{+@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5G!#5R%pQ5G!#4CFI!#4C%G!#4C8F!#4C$G!#4C?F!#4C?G!#4CCF!#4CHK!#M=H!up$1]Q4uQ5F!uyGM!uy&K!uy9J!uy%K!uy@J!uy@K!uyDJ!uyIO!uyI!up$1]Q4xQ5E!uyGQ!uy&O!uy9N!uy%O!uy@N!uy@O!uyDN!uyIS!uyI!up$1]Q4yQ5D!uyGU!uy&S!uy9R!uy%S!uy@R!uy@S!uyDR!uyIW!uyI!up$1]Q4{Q5C!uyGY!uy&W!uy9V!uy%W!uy@V!uy@W!uyDV!uyI[!uyI!up$1]Q4|Q5B!uyG]!uy&[!uy9Z!uy%[!uy@Z!uy@[!uyDZ!uyI_!uyI!up$1]Q54Q5!$D4F2a!uy&_!uy9^!uy%_!uy@^!uy@_!uyD^!uyIc!uyH!up%1]Q5<Q5@!uyGe!uy&c!uy9b!uy%c!uy@b!uy@c!uyDb!uyIg!uyI<Q5@g01cf!#Gcd!&%8$E!#A~$1EQ1DO2O2g01eA!t'i!%qc'2S5HQ1^!&G6+L!&M~$5IO2S5J!tC$f`!tC]A!tC'g01h=S5KQ4l!#J,71Q3QO1S5LO1S5MO2S5N!uj&iW!tMU!%6/<1[!#JL+!s$'S5O!t},S5P!#fD$k:S5Q!#e7'5OO2S5R!s-&S!{R$Qp!$ub$lRS5TO2S5U!s=%!#Jo,wO2S5V!s='!#J?-S5W!s='!#Iy'zO2S5X!s='!#II-S5Y!s='!#I$%g01m\S5ZO2S5[Q5Q!#H;,!#GO$\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5c!sz$SQ5b!}iGm!}i&k!}i9j!}i%k!}i@j!}i@k!}iDj!}iI!%5NH!up%1]Q5UQ5a!uyF31!uy&o!uy9n!uy%o!uy@n!uy@o!uyDn!uyH33!uyI!up$1]Q5VQ5`!uyG5!uy%33!uy832!uy$!sD&!uy:32!uy?33!uyC!sf$!uyF7!uyI!up$1]Q5WQ5_!uyG9!uy&7!uy96!uy%7!uy@6!uy@7!uyD6!uyI;!uyI!up$1]Q5XQ5^!uyG=!uy&;!uy9:!uy%;!uy@:!uy@;!uyD:!uyI?!uyI!up$1]Q5YQ5]!uyGA!uy&?!uy9>!uy%?!uy@>!uy@?!uyD>!uyIC!uyI!up$1]Q5[Q5\!uyGE!uy&C!uy9B!uy%C!uy@B!uy@C!uyDB!uyIG!uyI[Q5\!s|$Q!&k&<!#>l$+03E!%60&njS5dp+03FO!%5s$20HS5eQ3!s;%p,1SQ5T!ux%!s=,!#>e/!sB4a!sB>!#>o,!sB4!#>t,!sB4!#`{&5Z!sB%!&Pf%^!#>z+f1O2S5f!#`N$!&4>%5gQ5;O2S5h!&VY%2O2S5ig021\S5j!t,&Kf4f3O4!w#%S5k!w0+000i2B4len'!w>$Bi2C2P!s2%C!vL%2oS5l!tu+!$$b'EO2S5mQ3G!w9%O2S5n!u/$g024FS5o!w9,!uA-=!uA0p!s:$gQ5?O2S5qQ!tg1!t_%!tY/5iS5r!we5!z]$!s?+!$ib0!s?,!#Ba/3!#h@%!#b@$s!sK&G!#bs,5>!zO'!zI'!s$5!}=GJ!}=&H!}=9G!}=%H!}=@G!}=@H!}=DG!}=IL!}=Id!tC&!{#0I!|V9I!|V>I!|V>I!|V>I!|V>I!|V;5fQ5hQ5iQ!{z+N!{z1t!z9>Q!{g+IQ5mQ!{O&Q!{J%I!{J/5pQ5qQ!ssBr!v853!s?0!{%9I!{%3!zv+J!zvS!vQ/J!x$9J!x$>J!x$>J!x$>J!x$>J!x$MO!x$1u!x$HJ!x$5J!x$6u!x$EJ!x$;J!x$;J!x$<K!x$P!#3vFN!#3v%L!#3v8K!#3v$L!#3v?K!#3v?L!#3vCK!#3vHP!#3vH!y8'L!zg9M!zg>M!zg>M!zg>M!zg>M!zgMR!zg1v!zgHM!zg5M!zg6v!zgEM!zg;M!zg;M!zg<N!zgQ!vO/N!wg>N!wg>N!wg>N!wg>N!wgMS!wg1w!wgHN!wg5N!wg6w!wgEN!wg;N!wg;N!wg<O!wgN!#3NFR!#3N%P!#3N8O!#3N$P!#3N?O!#3N?P!#3NCO!#3NHT!#3NPP!zN>Q!zN>Q!zN>Q!zN>Q!zNMV!zN1x!zNHQ!zN5Q!zN6x!zNEQ!zN;Q!zN;Q!zN<R!zNO!vM/R!wI>R!wI>R!wI>R!wIMW!wI1y!wIHR!wI5R!wI6y!wIER!wI;R!wI;R!wI<S!wIL!~oGV!~o&T!~o9S!~o%T!~o@S!~o@T!~oDS!~oIX!~oQT!z0>U!z0>U!z0>U!z0MZ!z01z!z0HU!z05U!z06z!z0EU!z0;U!z0;U!z0<V!z0M!vK/V!w'>V!w'>V!w'M[!w'1{!w'HV!w'5V!w'6{!w'EV!w';V!w';V!w'<W!w'J!~3GZ!~3&X!~39W!~3%X!~3@W!~3@X!~3DW!~3I\!~3QX!yj>Y!yj>Y!yjM^!yj1|!yjHY!yj5Y!yj6|!yjEY!yj;Y!yj;Y!yj<Z!yjK!vI/Z!ve>Z!veM_!ve1}!veHZ!ve5Z!ve6}!veEZ!ve;Z!ve;Z!ve<[!veH!}OG^!}O&\!}O9[!}O%\!}O@[!}O@\!}OD[!}OI`!}OQ\!yL>]!yLMb!yL1~!yLH]!yL5]!yL6~!yLE]!yL;]!yL;]!yL<^!yLI!vG/^!vGMc!vG060!vGH^!vG5^!vG5!ssB!uS&!vG:^!vG;^!vG<_!vGF!|kGb!|k&`!|k9_!|k%`!|k@_!|k@`!|kD_!|kId!|kQ`!y-Mf!y-11!y-Ha!y-5a!y-61!y-Ea!y-;a!y-;a!y-<b!y-Fg027D!#3B&g028eS62g029@!s;'!|q$g02:Y!s83;n!s_-=9Q3yg02>VS63g02?`g02@jQ1<g02APO2O1Q2AQ63O1O3!vG$g02B!sw&1g02DD!s2&!tg%fIO!$xF$g02EcS64!t:-FkS65!%\H&!s%/bO1S66O1S67O1S68O1S69O1S6:O1S6;g02HBS6<O5Q!sv,Q6<Q!sA$IYS6=!%#e&!sF+cQ65Q6;Q!s\1c!s\%Q6=O!$e{F3g!|i&e!|i9d!|i%e!|i@d!|i@e!|iDd!|iI!&Z;H!v$+e!v>8f!v>-!vN%!'k]:!v<$O5!w:0hQ2zQ3LQ51O2S6>Q6;!$CC'!sO9!$A3$2pO1S6?O!s\$@Q6;!'?x1CO1O1S6AO2S6B!sp=50!sh%C!sh%Q2{Q6B!';i$6D!'Ci$6E!se;oO2S6F!tJ-2qO2S6G!sV:!sD%H!t8-G!t8&I!t8&J!s`:3DO2S6K!zy%JlS6LQ1o!'f,$!$`z-6M!vQ@12Q2!&>+$!sS$N!vS4!vm$1S6OO2S6P!sr=3J!sh%Q!sh4!$i&%N!t4&!sL$R!tcC3W!tE%S!sV%TQ6;!sC'i!s@%U!siA;O1S6V!sd%W!v}-R!v}&X!v}&Y!v};{O2S6Z!tF'cO1S6[!tA>!t>$\O2S6]Q6;Q3!tm;!vg%^!vD:!vJ&!'E+/O2S6_!vND@!sS,`!ue-_!ue&a!ue&b!zF;mO2S6c!}i$[!~#/!u-+!|D$d!v-$xQ1rQ1wQ3Gg02L:!z,&Q5IO2S6e!$mb-Q!s5/!'k<16f!%a+0!s$3!#6UF!%Be%3!%Be83!%Be$3!%Be?3!%Be?3!%BeC3!%BeH3n!#6UPjQ!#5N>kQ!#56$!#4u3kQ!#4e$!#4O3kQ!#4D$!#483kQ!#4,$!#3o3kQ6K!s?$M!s?5N!s?$P!s?5!~]$!~=4kQ!}x%!}k4kQ!}S%!}=4kQ!}2%!}&4kQ!|o:kQ!|d%!|:4kQ!{x%!{b4kQ!{W7kQ!{L%!z]D!sq/l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV;l!wV8l!wVH!#33E4!%HF%3!%HF83!%HF$3!%HF?3!%HF?3!%HFC3!%HFH42!#33Pn!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=8o!z=I!so-40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;:40!w;740!w;F!~PG!%N'%4!%N'84!%N'$4!%N'?4!%N'?4!%N'C4!%N'H46!~PP42!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz83!yzG!sm/4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx;4!vx84!vxD!}rG!%Ri%4!%Ri84!%Ri$4!%Ri?4!%Ri?4!%RiC4!%RiH4:!}rQ6!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_87!y_E!sk/8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v];8!v]88!v]B!}<G!%V7%4!%V784!%V7$4!%V7?4!%V7?4!%V7C4!%V7H4>!}<Q:!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD;;!yD8;!yDC!si/<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB8<!vB@!|^G!%YH%4!%YH84!%YH$4!%YH?4!%YH?4!%YHC4!%YHH4B!|^Q>!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%;?!y%8?!y%A!sg/@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#8@!v#>!|$G!%\u%4!%\u84!%\u$4!%\u?4!%\u?4!%\uC4!%\uH4F!|$QB!xf;C!xf;C!xf;C!xf;C!xf;C!xf;C!xf;C!xf;C!xf8C!xf?!se/D!ud;D!ud;D!ud;D!ud;D!ud;D!ud;D!ud;D!ud8D!ud<!{JGH!{J&F!{J9E!{J%F!{J@E!{J@F!{JDE!{JIJ!{JQF!xK;G!xK;G!xK;G!xK;G!xK;G!xK;G!xK;G!xK8G!xK=!sc/H!uI;H!uI;H!uI;H!uI;H!uI;H!uI;H!uI8H!uI:!zlGL!zl&J!zl9I!zl%J!zl@I!zl@J!zlDI!zlIN!zlQJ!x0;K!x0;K!x0;K!x0;K!x0;K!x0;K!x08K!x0;!sa/L!u-;L!u-;L!u-;L!u-;L!u-;L!u-8L!u-8!z6GP!z6&N!z69M!z6%N!z6@M!z6@N!z6DM!z6IR!z6QN!wm;O!wm;O!wm;O!wm;O!wm;O!wm8O!wm9!s_/P!tk;P!tk;P!tk;P!tk;P!tk8P!tk6!yXGT!yX&R!yX9Q!yX%R!yX@Q!yX@R!yXDQ!yXIV!yXQR!wR;S!wR;S!wR;S!wR;S!wR8S!wR7!s]/T!tP;T!tP;T!tP;T!tP8T!tP4!xzGX!xz&V!xz9U!xz%V!xz@U!xz@V!xzDU!xzIZ!xzQV!w7;W!w7;W!w7;W!w78W!w75!s[/X!t5;X!t5;X!t58X!t52!xDG!&yc%4!&yc84!&yc$4!&yc?4!&yc?4!&ycC4!&ycH4^!xDQZ!vt;[!vt;[!vt8[!vt3!sY/\!sr;\!sr8\!sr0!wfG!&rO%4!&rO84!&rO$4!&rO?4!&rO?4!&rOC4!&rOH4b!wfQ^!vY;_!vY8_!vY1!sW/`!sW8`!sW-!w0G!&lA%4!&lA84!&lA$4!&lA?4!&lA?4!&lAC4!&lAH4f!w0Qb!v>8c!v>-p+03l!u',!t4&!+'G>!sG&!+S46!sA&!+L26!sA%!+Ed7!sA&!+?r6!sA&!+,Q+!sA4!+:w6!sA&!+,r+!s>1!+'J&!vW'O!#<y,!sQ/g!u|Cg!u|=g!u|=g!u|=g!u|=g!u|=g!u|=g!u|:g!u|;!|=Gi!|=&g!|=9f!|=%g!|=@f!|=@g!|=Df!|=Ik!|=H!v8/i!xcCj!xc=j!xc=j!xc=j!xc=j!xc=j!xc=j!xc:j!xc<!sg2k!uY=k!uY=k!uY=k!uY=k!uY=k!uY=k!uY:k!uY9!{<G!%sm%4!%sm84!%sm$4!%sm?4!%sm?4!%smC4!%smH4o!{<Tm!x@=n!x@=n!x@=n!x@=n!x@=n!x@=n!x@:n!x@:!se2o!u<=o!u<=o!u<=o!u<=o!u<=o!u<:o!u<7!zTF5!%xH%4!%xH84!%xH$4!%xH?4!%xH?4!%xHC4!%xHH53!zTS51!w{<52!w{<52!w{<52!w{<52!w{<52!w{952!w{8!sc23!tw=3!tw=3!tw=3!tw=3!tw:3!tw5!yrG!%|A%5!%|A85!%|A$5!%|A?5!%|A?5!%|AC5!%|AH57!yrT5!w^=6!w^=6!w^=6!w^=6!w^:6!w^6!sa27!tZ=7!tZ=7!tZ=7!tZ:7!tZ3!y8G!&#X%5!&#X85!&#X$5!&#X?5!&#X?5!&#XC5!&#XH5;!y8T9!wA=:!wA=:!wA=:!wA::!wA4!s_2;!t==;!t==;!t=:;!t=1!xVG!&&5%5!&&585!&&5$5!&&5?5!&&5?5!&&5C5!&&5H5?!xVT=!v|=>!v|=>!v|:>!v|2!s]2?!sx=?!sx:?!sx/!wtG!&+0%5!&+085!&+0$5!&+0?5!&+0?5!&+0C5!&+0H5C!wtTA!v_=B!v_:B!v_0!s[2C!s[:C!s[,!w:G!&,I%5!&,I85!&,I$5!&,I?5!&,I?5!&,IC5!&,IH5G!w:TE!vB:F!vB,g02M!v5$!&FOO!&Ew'HO<g02O?!s\'O2g02PX!s5'f0O!&$E%p,1S!sC$R2!sC+1!te&rg02SLS6g!%'[$mO2S6!,j%$g02Sl!sV+2!ss'!%9$'!sx$UI!sH+3!sx'Q6g!%9M+!sx%i!sx'Vf!sV+4!sx,X!sx-XA!sH+5O3Q4vg02Y]!v'&3HWF!zM&^!$~c+6VO1O1S6jO!+Ed-!,hL%!$}\&!&I~76!,MN'S6k!s,%l!%6g$g02[2!tD;3O!+B[-2Q1`!s5,!&L6%!%&F$m!sq&\GS6n!xX^Q4^!'eq&g02]eS6og02^PS6p!sA-O!,hj'!,X''6qg02^hS6rg02_MS6s!wg$pQ56Q1`g02_lS6tQ4^Q1_Q!,\L%_O2S6u!'g1'!ug'!sD&!t%,v!z>$`NQ58O1S6w!&Qb%59O2S6xg02a3S6y!%,q+!,[s&6RO2S6{!s4&!sB%|!sB'X!}_'!s+%S6}g02adS6~!yj270Q4!,k]&!s7%1!sj'iO2S7!sm173Q6~!{I,74Q4qQ!sX,hO2S75!sX16!,ls%2|O2S77!,ls+2|!w/+!u3$78!sY'9!s/':!,lv/2|!,lv37;!sH&6!%Th+!s>$<!tD&4!tu$=!tD,4m!tD+4n!vC'S7>!s/'?!tA04m!tA5@!,n9/!sk,!tI'AQ6y!,Lc'7B!sN&3\O2S7CQ!wi+3`!wi27DQ6y!vz%!s`$EQ4q!sU,2~!sU3FQ6y!%18'7G!wJ'_O2S7H!s_,6a!s_3I!v:&5MO2S7J!v:,5M!v:+5N!v:,K!s/'L!v:05M!v:5M!v:0!sk,!v:'N!,_J/6y!%;@'7O!t}'BO2S7P!u6-D!u63Q!s_$!%:g%7R!sN'GO2S7S!s_-I!s_3T!uo&3{O2S7U!uo,3{!uo+6m!uo,V!s/'W!uo03{!uo5X!uo0!sk,!uo'Y!,b//6y!,Xf'7Z!tR'9O2S7[!y7->!u63\f2!,tP$7]Q27f5!s3&^Q7Vf:!s3&_Q1~f=!s3&`Q7KfC!s3&aQ7>fF!s3&bQ79!,cO4!,lN$!,cTIPQ2QQ2f!,fn'!,cQ8Q6qf!,b-$6i2D8!,o,$4!,c<$Di2E!s8'4!s8$Ei2F!s8&3!,cN$Fi2G!s8'!,cl$Gi2H!s8'!,f\$Hi2I!s8'!tK%Ii2J!s8&!,d>%Ji2K!sJ'!t^%K!sP'L!s>'!u%%L!sz'M!s>'!tj%Mi2N!s8'5!s8$Ni2O!s8'!uH%O!tp'P!s>'!,e^$P!uB'Q!uf'!tR%Qi2R!s8'!u0%Ri2S!s8'!t^%Si2T!s8'!uf%T!s+$Ei2U!s>'!t^%U!s+$Di2V!s>'!vP%Vi2W!s8'!t^%Wi2X!s8'!v>%Xi2Y4cstr!s4$YO4Q6oQ6p!'zh+]Q6;O1S7c!|9&!#:m%32O2S7dQ6rQ!#;[0Q6t!#;B36vQ7cQ3!,x0$r!sb&eO<Q6wQ6xQ6zQ6}Q70Q73Q74Q76Q77Q7:Q7;Q7<Q7=Q7?Q7@Q7AQ7BQ7DQ7EQ7FQ7GQ7IQ7JQ7LQ7MQ!#3j17OQ7QQ7RQ7TQ7UQ7WQ7XQ!}E27ZQ7\Q!|c$Q!|\$Q!|U$Q!|N$Q!|G$Q!|@gf!|@$O!uq,!|KD7d!|K'!xI%!xg%!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s8-L!sJ-M!s+$N!s+$O!sh-P!sz-Q!s+$R!s+$S!s+$!z/&!s+$!y{&!s+$V!s+$W!s+$X!s+$YO4O@g02bUS7gg02cbS7hg02d>S7i!%WT$O2S7jQ4^g02d^Q5O!#CJ$2sp!#CO0O6S7kg02f7S7l!%X6%1_Q1_O4S7mO4S7nQ7hQ7j!y|+7kQ!s?%oO2Q!#DVc69!{h'^Q69!#DB/WO1S7pO2S7q!{^:!#8T$uQ69Q7p!{T&!sX%r!{T~!{T~!{TVP!{T,!uq%s!{TDq!{T~!{Tz!y;&69Q!#5p&7p!~<&t!y39!y&%7r!#5a%!#5V~!#5V~!#5VT7sQ2QQ!#5KEt!xu~!xuzS7uO@Q7gQ!#4D'69!#4?+v!#4?d!#5:%!#4D+!s7+!#<~0!|y%w!#<~K!zL'!#<s~!#<s~!#<sX!#4:Ew!#4:~!#4:y!zC+oQ7vO2g02fWS7xQ1]Q!'I&$4s!,w&$2S7!'G'$^Q5K!#]n$S7z!sH&5NO2S7{O2S7|!sa&!s4%}p+02RQ7y!yAU!y/-!yM5!yAjf@!#LK%~!yH2p-0!-51sW!y}@g02g1S8!tB%S!#;L%4rO2S81O3S82Q2Y!s<&2tO2S83!-9|&!-5J,!t_QZQ!-BW94O6O7S84!t#,!sh=!|H?!u'$g02gTS85Q!-7h+bO2S86Q10Q5LO!uT$7!-4P&88O7O8S89!-7dHi2Z4__p!#g1$Z!w|,1]f1Q!&j]$0!vd&:!{-&Q1]Q2`f3O2S8;!#b9&!&jm$8<!sZ&2!sZ$!{=$!#U2'8=!#TN,!-8W%!s+$Zf0Q4tQ4qp,1SfMp+03UO!#Mu$!~h5!}Z%!~h~!~hYi2[1H!vc$[f0O1Q7|!}g~!}g^Q!}`~!}`/88O7S8>!{g+!zNK!zF;8:!yc&S8?Q!y`C7z!y`~!y`~!y`$!y[,n21!%j~'!->,+Q7}Q!#9V%}Q1^Q52!#9V&8@!#9V'!#oQ,S8A!sM&5NO2S8BO2S8C!sf&!s4%Dp+02?Q8@!zr~!zr~!zrk!#71@!#9O05!vx$EO3S8FQ2YQ!#9DM!#8ee!tA%!#8B+G!#8B$H!|ra2zf0!uO&I!#8:&!#80$!#7~,51!#7~3J!}D>53Q4}!zL+!}I%B!}I~!}I~f0O1Q8C!#7~~!#7~~!#7~iGO7S8K!#7~+!z2b8I!#7~'LQ!y`C8A!y`~!y`~!y`7!#8'98DQ5PQ!'EiP5!$p_%5!$p_85!$p_$5!$p_?5!$p_?5!$p_C5!$p_H5!$p_H!'EiS5!$n<%5!$n<85!$n<$5!$n<?5!$n<?5!$n<C5!$n<H5!$n<H!'EiS5!$lO%5!$lO85!$lO$5!$lO?5!$lO?5!$lOC5!$lOH5!$lOH!'EiS5!$k@%5!$k@85!$k@$5!$k@?5!$k@?5!$k@C5!$k@H5!$k@H!'EiS5!+Rp%5!+Rp85!+Rp$5!+Rp?5!+Rp?5!+RpC5!+RpH5!+RpH!'EiS5!&2a%5!&2a85!&2a$5!&2a?5!&2a?5!&2aC5!&2aH5!&2aH!'EiS6!&%O%5!&%O85!&%O$5!&%O?5!&%O?5!&%OC5!&%OH6!&%OH!up$g02h7!uU$!#fJ'+05op+04c!$t?,60!&<7'_O2S8MQ6;!#M#+5g02iQS8!#Gp$MQ1r!s_,2f0!sR1i2\1z!tU$\f!tC$g02imS8Op!$l=$6!sb,1!t@$!t83jN!t%'!s>+!#hN%!+Zn&6!%zR%<O7!tW-Q!+#|-2mO2S8PQ67!&CT%!s\%O1O5p+05eQ1`!w\%62O!/+'%!s3+T!s0&!vn$!sS%t!s-&!+/_$r!sa&4O!/'U&!sE3!tA'5O1!sJ+g02k`S8QQ1x!s%%g02l>S8R!tM,6!tM+6!#Q>$S!t8&!s5&TQ2\!sb,[S8U!/,f-2S8VQ3t!sG+m8S8WQ8U!sj,!sL&Xg02mVS8YQ!sg-4JO2S8ZO1S8[O2Q3t!s`$!u?'6O1O1S8\!sh&]!&?m0!s4?!t]$IQ1!|Y$tO!#Fa$=Q!u~%!t|&I!v2+f0!uY+Q!uD-Q!u?/7!u?+^Q!tz77!tz%_!sK&`!&Ai18a!t}@!trH3tQ!sm3!s_FQ8Wf0!u%,`!sgW!s`$[O2S8bQ3tf!u4>2;!sj%O2!si1bQ3tQ3t!s_6eQ8]g02n4S8c!sZ&8]!#4?$!{A+!vu%!+8;'!s?-\!s?&!s`'`!t[&1000g02nOS8d!sL&2f0O4O6Q8XQ!t8,X!t82!x[0!t?6!{<0!tF-^!tF-Q8d!{d2f1!tH%V!tH-V!sX$S8!~G$!t4&tQ8e!sj+!|t0f2!sh%T!sh-T!u2&`!u+/!~4'7!~4+7!}}%f!#8N+`!tm-8S!wq+8RQ8f!sr,!yG$!vj-oPQ!~y1f3!tb$3n!s8&g0300!s2$Q6!/2]'!sU,!tF11g!#5>$mO3!uI$!sT$!t[%^!t6$!#4J&!#5e%O3O3O6!tx&!tA+!ux%!zw/!#<cE!%vX%6!%vX31xQ1=!-ev%!-ip4!s+13fO1S8g!$N[&!s$,S8hQ1OO3!sl71!sx1!s%21Q35!sr3i!t,5j!-f3$8k!|[1!uH,!#>g3f!#>_=6!%xT=f!#>WG!+O]G012=g031ZS8lg032;S8mg033IS8!&bi%68g034US8o!td$g035_S8pQ1rQ3yQ1rp,1S!s0%Q3L!s9'!|0&!s=%!#<v'!s5%8f!s/&!{w,!s6&Z!s618_Q2AQ1rO1!-ii+!s$%g036<S8q!s0$7IS8rg038RS8sO4S8!}u$ug039\S8vQ3tg03:jg03;\S8w!&ck6!s%g7cO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FQ8wQ!s;%GO4S9HQ3yQ8mQ!v7'<jS9I!sJ$!si$Jg03=\S9KQ!,'d$S9L!sW2>jS9Mg03?\g03@jS9NQ!sT&g03B8S9OQ6\g03CFS9PQ9JQ9Kg03DTS9Q!-1I$9R!#B+$O2S9SQ9NQ9F!sh$!$Uu%!sB$S9TQ!tR-U!tR%g03E2S9Vg03F@S9W!u,$!uz$X!$Sr$9YQ2!$+a+!sg-Z!u;/Q9M!sB'!sJ/[!sJ&9VQ9XQ1_Q6;!t/$!vt$\O4S9]!sl1IQ9\!sg/^!t34OQ2|Q9\O2S9_!sP/`!t9-WQ9P!so&2mO1O2!uA&a!uA:b!sb'!t~/\Q2mQ67Q!{E%!xh%cO1S9dO4S9e!tg,2\!tg&!wj$GNQ1oQ9dO2S9fO2S9g!t8/hQ2AQ8mO1O3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sf4Q1`g03INS9tQ8tQ9FO2Q!s1&GO2O2eQ!#3l+!s<$HO4eQ8l!t{$uQ9LQ9rf!#>D,!sb&J!sm,!t|&2S9uO3O1!sw4L!sw1UQ9q!#hO~!#hOnQ!#hIoZ!/6gG!#qR$IO2S9v!#p+&9w!#qJ+g03JXS9x!sp9!t/Ag03K<S9yQ2P!t%+zQ!srYQ9y!$T6,!sj]86!sje!$/:%|O2!srk4JO2S9{!$7V'!s^E!wt+!s$-8!/;qE!$,S&0O2S9|Q1^f0!xm&}O2Q7!#K6$rf!#G|$S9~!s90!#7W%3!s;0b!s612|!s614J!$lZ&f1Q5I!%1A-!#@7,4f0!$>Z'+03_O!u0%!#ne~!#neo!uh$s!un+!+:v/!vQ$S:0!sD6bO3S:1!s?52|O3S:2!s?54JO3S:3!s<25IO3S:4O2S:5O2S:6O2S:7O2S:8!xC&sQ:!-Q~$xQ1wQ1_Q6gQ2z!sg+9RO2S:9!$nN%6\O2S::O2S:;O2S:<Q8[O3S:=f0Q1sQ8QQ!$Q]%r!sy5f0!ss$Q::O2O2Q8YQ8Uf0!{G$O1O3i2]!xT&B012]S:>!#Q_%!sO$Q1_!sP'2!tj'f0O6i2^1E!sX$^f0O1Q:8Q7xQ:0Q:7Q!td$:0!td'!$C{%!s~3!$q?&!t'6!s~/7!s~$1Q:6!s~&1!s~'b!sy4b!stD6!st$2Q:5!st&2!st&2|!st32|!stD5!st$3Q:4!st&!#N,$rQ4J!st34J!stD4!sc&5I!sc35I!scBn20!#w/5!sF$[!sF~!sFD212^Q:!#Y4&8[Q!#Y4%rg03KcS:?!s7$rf0!x}+1_!#]C5r!{5$Zp+06!/hh&!$ts$:@!s_<O2Q1_!#Yq'1u!sf&8!sf/!/dg&!s@7!/j:,!sE'O2!tV,!sT0O3Q:@!tx$!sv-:!svA:!s=%IQ1rQ!u~'!v@$!v#@!#8A+!ug;!/ew%!t2$;!tQ/g03LA!#b;0:Ag03LcS:B!zy$ZO2S:CQ8ZQ1xQ!s:%!#3S$:<Q8Yf1!#63$D!u'4Yf2O!tf=S:E!u~/_O3i2_2E1pB112_f1!t52Q2\!t6%FQ6u!t95!sE$!t:>G!t:2e!xo$_i2`1!s1%`!|{$1qQ:3O1S:H!tJ03t!tJ%I!#Ev~!#Ev,!$rv$!#8'$!$ug,6\!#[X%_Q::!#='&S:!$ug&:!$ug06\!$rv3:!$ug0!#9/$N!#=s,0S:O!#GD;6~Q:9!s[$!sf'9O2Q:N!s4';O!$s#/!#Gt$!$/=$!$/C,!s%$!#Gb3!/`3$df3!s1'!s+/!$SW$f3!/`T%3O2S:PO4f3Q!/`Q+:Q!s5/O4!/`_`e!$sS1!$:T?g03MFS:R!t6V!/ai$7O2S:!#E:$!#HM&O6S:T!$;tB!tAXe!t64U!t6x!uQ$4AO2S:V!tA4W!$PeZ!tA@PQ2YQ:V!#L0&:X!$Q::5O6S:Y!$R;\!tTF!/^U':!$Rh;6O6S:[!tT~!/gt+S:\!tT;!wV$]O7S:^!tW,!sQ98O6S:_O8!s$/!$;#E;i2a4__x!s:%!/vm$!$;;%i2b4__p!s@%bi2c4__p!s\%c!#3@81`!#>T+!#;o&f!#7z$g03MjS:!/e&%S:aQ:a!sG&5!sG$Q!sB'!#Ms+6O2S:bf!}8$cQ1]Q:bf9O2!s0&;O2f=!#5&-!s+D!/k-'!s+$a!$=>-!s+$b!s+$c!-T{':?!#:S+!#:?/!#=D+[O!/q'&`!#v9+[O1O1S:dQ1pO2Q5J!#=W':d!s],fOfUfVfWp+03fp+06Pp+06RO!/d9$!#Np$!#NL~!#NL?i2d!$~1%5!#D@$di2e!s8'!ya%ei2f!s8'!ym%!/u]$Y!#>>53t!#>>?e!#>>:g1n!s1$gf0O1n10212=12?!#F0$12`1112gf6O!t`%=!s+$?!#F`+!#CG4!0,W$:AQ!#Ai1!#AW-:EQ1_!#E`'!#@~+!#@k1:G!sM,!u#&!#@:,:HQ:I!sV1e!sV9!uRZ!/jt;!sO$!/jn&:<!#K:$212_!w^3:<!#F6A!#G_+7!{h1!#FK@e!t7&!#bG%TO2Q9uO3!#b@3U!#b@0ZQ9pg03NGS:!,Z^%68p,1SQ4rp,1Sp+02\!$L1~!$L1qQ1!#bcqWO7S:g!/u<T:h!/u<+9|f1O2S:i!/u38:jf0Q4t!w5&4:O!/u#-!#\+~!#\+j!#ho~!#hon!%%ce81!#F~'!$tD9!%EO%rO2!$tL;!x6~!x6r!07C%LQ3IO1S:kO2S:l!#N;+:k!#N;'!#_b$!sH%!%B>+:n!s/'o!#NF/:k!#NF4p!#NF0!%B>2:q!yl~!yl^fJ!$u%$:rQ:n!#40[!$iq,!$`Y@2Q2YQ!$r;$!$r0$3I!#T6$!${u&!$YVI!tw%8?!$`7%1!$q7$!w<2!#4P%f0!$p{&v!#4J/X!yf-!{@~!{@dd!s+$e!s+$Y!#vM~!#vM~!#vM2!#:Q9i!#v6DQQ8!#rY&!#4v<!yC%!#:_%2j!#K&$8:!#o_%!#oY%1S!#A^%!#5:~!#5:oO:Q3bQ2C!-ud$:tQ:t!$3m&?Q:tO1S:ug03OcS:v!#AE%9Q!/{-$9tQ!$2r$;Q!$2m^!$;`'8O!$;`&!#d^$!$3'-8!$3'1!s6-!#L\&!0XC$:w!$3::Q8qO3Q8rQ8sO4S:xQ9YO!$rY%!-ES'O4g03PiS:yQ:tf0O2S:z!#uF&g03QKS:{f0O1Q9tQ:x!$$L+O3S:|O2i2h2bs!y@$h!$%S5Z!#E@0[Q9o!#Hi+9u!#Eu8[O4eS:}!s^-]Q9n!#l]$!$Ls$rQ3bQ!x$/:uQ!ws+:Q!-ZX%6;O4Q!uD,Q!u?&!$N''3!$8\%h!s-&\g03RHS:~!#G'/!$N],!$gq+6!#nx&!s@'1!#sP$!s8,f0!#jl%\!#3t~!#3t~!#3t2!#~IES!#APA!#3X$S;0!vN+f0!vG%1!s>$1f0!we,1S;!#|2~!#|2v!%l:-!#AD$4HQ2mQ56!%S]$;3O2S;4O2S;5O2g03S\S;6!sZ,;5Q6oQ!$}>%!+#U,;5O2S;7!#Yw$!sB2!t6/2mO2S;8O2S;9O2S;:!t3$T?S;;Q4}Q;7!s+$:g03ThS;<Q4}Q4}Q2;p-0Q4}O2O3Q6!#\@+!we$!wy$A!s4%!~q%UNQ1`f1f0O2O1i2i1y!sJ$i!sP%S;=!|>5!%M2%!xI+2Q;5Q;9g03UlS;>Q!#]]+!s%+a!tL0!s19a!sS&!t+$g03VRS;?!tv+W5S;@Q1a!ty&4O2i2j1m!sc$j!s+$gS;AQ1bQ1b!%kv&bO2S;BQ;4Q;8Q!tg84H!tgE!sJ$!tg+Q!tb'Q;@Q4H!t],!tX1C!x/%!sZ&!x8%DQ;3Q2mg03WYS;E!%Cr%!s%%56Q56!tO:6s!sm&56f0O1!t9&AS;!'yJ$mQ;DO<OBOBO<O6!#4N~!#4NE!#J~$;8O2!#Js+!s4%`!s1$9!#Jh';G!#c,%!#Je-;8!#Je2!#Jb/!se,!#Jb$!#5e+;GQ7^Q27f8!#I3$;HQ7VQ7`Q1~Q7aQ7KQ7bQ7>fI!sE&I!$:>~!$:>6!%'9%!#I^,1!07J$;J!#i5&;K!#jE-!$;M\Q!t5-<O3S;L!$6Z+!$6RH9|Q!$}1$4nO2S;M!#4Y$2`Q1`f1!$/r%!#Jt-!#87,p+03i!$5E/W!#6e,!#6w$!#7C$!#7a$!#Js~!#Js]O4O3O6O8Q8MQ!$fk,!#@7=!#E+,:xQ9X!#`T$2!#@H<!sO&\O2S;N!#@M-!#Ay3]!#BV0^Q9m!$D2~!$D2~!$D2I!#wT+!#w=99zO6S;O!{6G2_Q9~!#o|'!zu:f|!$=9~!$=9w!$Js2\!#gG%!$Jc5^!yW1`Q9lf^!sd1_!#h,:`!sb1bQ9kQ!#h$+!#>S+51Q8Pp+02H!zZ~!zZq:hQ:j!%9Z%!#4m,f!#f-~!#f-~!#f-~!#f-~!#f-OE!#f-H51!#f-~!#f-~!#f-/:lQ:oQ:pQ!#d\~!#d\^Q!#dUaK!#dUIFQ2YQ!#dBYL!#dB'51!#dB?!%E?,u!#dG~!#dG~!#dG~!#dG~!#dGS!#G,BY!%N12!#ND$PO3S;Q!#HB'R!soA;QQ2QQ8F!#e5P1^f0!$PK$!tB%SO2S;TQ1`Q;SQ8I!#eJ+Q!#Xc~!#Xcv!#eE$!#G&Ia!#b~5!#G/$:|!#Fm=b!#bE3jQ!#aw/eQ9iQ!#`g+Q!%/@$8_Q8_f5!#`Z%8!$T~'rQ:w!#`N~!#`Ny;0Q;1f0!#gF+T!#_+$U!#kh~!#khvQ6g!wT$!#_$17O1S;VO2S;WO2S;XO2Q;6Q8_Q;X!#^u%!$}Q%_O2S;YQ1`!sC%O2S;Z!#QG$!s<+!t&/4JO2S;[O2S;\O2S;]O2Q;;Q;YQ;Z!s+$]Q;<!s/$Y!#^j%;Y!#^jA;=!ys%!#Y}%8_O2Q;XQ;\Q!#^+^!#]D';BQ;WQ;[!#]9_!#\`';DQ;VQ4JQ!#\PM;FQ67Q4J!#`h&JO2!#\@~!#\@7!#\$%[!#\$/[!#\$+\!#\$+^!#\$6[!#\$@\!#\$2!}WL;HQ;^!#\94Q!#\2~!#\28!#Z{20Q1:!#\2$_!#:n'`O7S;a!#B3';a!#AaBS;b!y8$!#[<$`f0Q1pO2S;c!#[;0!1D4$!#Am-S;d!#4M-!+YT$;ep+06L!#[G~!#[G~!#[G5!#;5E;NQ2m!#[1$7!#[1>dO2!#[-?e!#;?0!$z]'!$e=&zQ8_!$>Q+8!1@R$S;fQ1_Q3GQ::!x%&g!$>N4r!#V,'f0Q1_O3S;hO!1:Q$\Q1u!ss'!$_k%!s4+^Q1g!#5F%fO3Q1wQ:w!sA&!$`?'!xo'9!xo%i!sa/;iO2!#WO+2z!sT,;!sT%j!$`%+_Q!u/7_O3O1!$_~%!sb'!1K|$;k!t8%!#4M%!&Mu$mO2S;lQ7[!&WH+!1#w%m!z~0000S;mQ!&YZ%!s\$nQ6{!s\0!s@&!s\3o!#5[0!#5O9!#5=-!&Ur%!t4$pQ7C!tj1\!t48q!&Uo'!s]$r!&Yk/!1+i%!sA%s!sa3t!&U{&!sE$uQ7H!uM1_!t?8v!&TI&!s\$wQ7P!s\1B!s\8x!&TF&!s\$yQ7S!s\1G!s\8z!#6q0!#71+!$^DL!s+$:Qf2!$]f+f!#VO'O!$]pC;O!$ZnC!$[8}2!}]${!$[81!$X1|;!$|y'!$Zo^ZQ!$Z#F!$Xp,!v?W!#Nr+PO3!v?2!$YIR!s+$!$YA/!s+$b!y|6;h!$XF+!$X_'4!$X_0S;|!#Em'f5O2f6O2S;}!s:,4O2f8O!$Xf&:O!$na&2zf6!$Q'+!#hY4!s+A!$X|Cf!%G`,P!$XV6P!#6-$~!$XV3!sZ,;~fJfKfLp+03[p+06Ep+06GO<!vt$!$XT~!$XT>!%v7-!#9G%k!#8@';lQ;mQ;nQ!#78=!#EC/!#7D,;pQ;qQ;rQ;tQ;uQ;vQ;wQ;xQ;yQ;zQ:JQ:LQ:MQ:O!#4W:Q2?Q7VQ2@Q27f7Q2>O1Q:Kf?!#yU$<0Q7KfB!s3&1Q1~fE!sJ%7>!#^i[!$Q',!|g_g03bZS<2!{\$LQ;_O3!|w6!#_EM:i!{M,1Q;g!{M<!#_Q-!z]/X!z]$<3!z]%<3p+06M!#_e/U!yB-!yT%!z+%!z>%!zP%!#RD~!#RDE!zh,!$[XH6gQ!+|M$8_!%,5%S<4g04[]Q8_!{H~!{H%!#Ll:!1K|'7Vf<!zp&KQ<0Q1~Q<1Q7>Q;bQ!#In0QO!%b^$6F!#Ik/!ws/!v}%!ws~!wsFYO2O6!#Ea+<!#8&$O1e!#vF3g!#vF<hO4eg03]<S<5!#Ht$O2O6!s$9g03]]S<6!sg/!%F-%HQ9sO3O4S<7eQ<7g03^j!su$!t<'9Q:xO3!sU'h!s/'e!%Fx3!%G2'!%Gw'!%HR&!%Hz'!sS,!%Iz&!%Jl&Q!%LI'9H!#K1&!$Dc2!s$'S<8f0O4Q!uF+9Q:xQ<8O4S<9eQ<9!0cw-p+06<Q2nO2S<:!'Vy<6<Q2rO2S<;!0d'$<<!sG6yO2S<=!0d1$<>!sG533O2S<?!0d7$<@!sG6=O2S<A!0d=$<B!sG6BO2S<CQ3EO3S<D!sG6FO2S<EQ3MO3S<F!sG6PO2S<GQ3VO3S<H!sG6YO2S<I!0eN$<J!sG6_O2S<KQ3aO3S<L!sG6uO2S<MQ1Q!$JN+9!$JN'9O1O2S<NO!vD$O!se5!0_w%VQ1OO!vO$P!sp$!sm'!s^%Q!s^<Y!s^+R!%Z>+!#OV$<SO3S<T!u$6!xI$U!1E%2<VQ22O2S<WO2S<XO2S<!v;$ZO2S<[O2S<\O2S<]O2S<^O2S<!v8$`O2S<aO2S<bO2p+01CQ1zQ<<Q<bf~!s1$>Q<afz!s1$@Q<`fv!s1$BQ<_fr!s1$DQ<^fj!s1$FQ<]fe!s1$HQ<\p+05H!s4$JQ<[fn!s1$LQ<Zff!s1$OQ<Yp+064!s4$QQ<Xp+063!s4$TQ<Wp+062!s4$VQ22p+061Q1O!0hl2!0hx8!|-$!$PX+<!$PX_<NQ!$PB-9!$PB1!s6,;i!$P3H<cQ9X!%@8$!u%-;!u%&<cQ9KQ2tO1S<d!sL4=!sL-PQ9YQ<dO2S<e!sO4?!sO1XQ9KQ38!{8%f!sT4A!sT1WQ<f!',+$!t,%g!sW4C!t,7D!t,%h!sT4E!sT,8wQ9@O1S<i!sL4G!sz7T!sz%j!sT4I!sT7[!sT%k!sT4K!uW4k!uW/l!sW4M!sW-G!sD4P!uG1DO1S<m!sL4R!sj-F!sD4U!sD-!%F7%!}{$!s$=S<neQ<neg03`>Q<c!~q&yQ7i!$H]$aLS<oO2S<pQ!&rH$<oQ2mQ9XO4Q3yQ!s=0qQ<d!s=6xQ<e!s=532Q<f!s=6<Q<g!s=6AQ<h!s=51bQ<i!sT6OQ<j!s=6XQ<k!s=6^Q<l!t&6NQ9G!s=6VQ<m!s=6YQ9F!s=6\Q9JO4Q2AQ<pO!#=L;O3O3S<qO3S<reQ<rQ1zQ!&aN%`p,1!1Zr:!s%~!s%E6lO1!s$AS<sO1S<t!sNC!s$AS<uO1S<vO2S<w!#Tc$1!#sz&3LO2S<xQ1`Q3LQ!sJ%yO2S<z!sM&5H!v`$!#73%7pO2S<{O2S<!/'q&!$TE1!si%}O2S<~!t80!#=c':!#=c':!~x$=0O2S=1Q1`Q=0Q1LQ!uk$=2O2S=3O2S=4!sn1S!sa-5Q1`!s}-!s[%6O2S=7!s[1!%G3+S=8!#VC+!s[,9O2S=:!s[0;kO2S=;Q1`Q;k!tg$tO1S=<O2S==O2S=>!#=w$=?O2S=@O2S=AO2S=BO2S=CO2S=DO2Q1zQ4qQ<w!$>&~!$>&w!$},+=!$=}~!$=}~!$=}~!$=}fp!&YP~!&YP62Q2YQ!$SN'O7S=E!$9LH!2#z%OQ1r!~A%=!$2G&S=G!#Y;O!&bE,!/4q%=H!#vw$!s~%I!#Y<7!$w'$!zK~!zK}O!#Gt$zQ=D!s/$xQ<y!z_~!z_~!z_f!yz@!%nQ$OO2!2%b>!#lrD!#a$$!$:k'3KO2O3S=J!$AHV!#8[$5O!2&B'!#;}%Gf1!t#$S=K!$AY:o!,_H&4A!#6>~!#6>~!#6>~!#6>~!#6>z!$Ac$!#6>,!zUI=JQ2QQ!#60'!#6,Vf0!#6+%Q1`Q=KQ<v!z5:!zl$!z8$O2!z?~!z?~!#62,|Q=CQ1zQ5HQ<{!$X{~!$X{x!#t,'p+03b!~c~!~c~!~c~!~c~!~cb!&%>-!#ANF7s!~9\9}!~2$f!'::$!~185H!y^~!y^~!y^&!~&&~Q=BQ1zQ4}Q<}!$d#~!$d#~!$d#&i!~'~!~'~!~'~!~'~!~'b;KO7S=L!~-+!#KvV;MO2S=MQ!#Kd:}!y4~!y4~!y4'!}Y%=4Q=A!s/$1Q=3!}Y~!}Yy1^!#\R+W!#\R'W!#[:$N!s?,O2Q=Np+06F!}{~!}{~!}{~!}{m!%k16rQ3yQ2Bg03ZRS=Og03[>S=P!#jE$[gS=!%>Y$bO2Q!s<$Q!s7&!'yn&S=R!s9'^O2S=SO!&OF$\PS=TO2!#3;&O3!$A87!%xK04Q:PO4f4!$AJ0!sU5DQ1rf4O2S=U!sS0!s2/2!%xwO!%q4\!%x+$[!&>{+!%rL~!t>'2oO2S=!%u[&Q:]!tA\:_!#MsF!u\&!2N`%2S=W!#N'5!uaQ!%t+89O6S=X!#NwAW!&Fi+1kO2S=Y!#OaQ!#^v-=2!x%+S=Z!$B}Ti2k4__x!s:%k!#:C%B!$C3,B!%u>=!&CH,3O2S=[!{<%\Q1]Q=[f6O2S=]Q1]f8Q1^f2f!+;&&f:Q1^f4Q!2uv&`f4!u?$!$BeQk!#;r$!s+$!%ti3!2x/-!#7Z,^!#Yc%=NO2Q4t!#Bb/,1S!#89,=Np+03ip+04=p+06Fp+06M!$Bq/!#<t~!#<tp7Q=@!s/$5Q=6!#<t~!#<to2gQ!2a`+!#<q'!2ac$!s5&p!$@<3!#^I~!#^I~!#^I~!#^I~!#^Is!#5f6=Z!#]wY!#3i+!#w;&_!#H<7=^!yj~!yj~!yj+!~G&:Q=?!s/$8Q=9!#H=~!#H=x!#|2&W!$SO'Z!w[-N!~G~!~G~!~G~!~G~!~G~!~G$!$pY1eO!-U\$!~Wg`f0!35'&!~M:!$'H-!#N}$!z#~!z#~!z#'!~\&>Q22!s/$;Q==!~\~!~\|;e!$W,$!$tw&!#^P~!#^P~!#^P~!#^P~!#^P]`!#L,W<!#L,'!#_#Uc!#=p'<!#th<1_Q;e!yi~!yi~!~8'O!$L07!#N9%g03c=S=`!$L2%=!$L2_=0Q!$L2-:!$L21!s6,;k!$L2H=aQ9?O2S=b!#y]%bQ<v!#Om%!$:t+=`Q=aQ9@O2S=!+1J%=c!sO>AO2S=d!sO&dQ7p!sO;BO2S=e!sO&e!sx>CO2S=!3@2%=f!#S]$!sO8DO2S=!$lQ%=g!sO>EO2S=h!sO&h!sO>cO2S=i!sO&i!{y%2!$IX5S=jeQ=jeg03dGQ=aQ!$IG$6sQ1rO2S=kQ7l!%3:%9?Q<vO4S=lQ3yQ!s@0@!s@&m!s@4AQ7pO4S=n!s@4B!sZ&o!s@4CQ=2O4S=p!s@4D!s@&q!s@4E!s@&r!s@4cQ=<O4S=sQ2AQ=kO1S=t!$Gw3=uO2S=veQ=vQ1OQ22eQ22eg03eV!{i&>!%~Oh;!#fn'!&Fn$!|#/;!|#2!s6,;j!|#HQ=tO2S=weQ=wQ1zg03feS=x!$`m%=!u@&?!u@i<!u@+<!u@4<!u@2<!&$i4<O1O1!~MJyQ7lg03h3S=zQ1xg03i?S={Q!'/A$1LQ11Q!30c%=|O3S=}Q3tO4S=~O4S>0Q1]Q!u|-!su$Q!sp$Q={!'/>%2mO3S>1!s^%>2O4S>3!s^BaQ2tQ!t>$>4!s^&5O4S>6!s^B\Q2mQ1L!2?P$>7O3S>8!sf&9O4S>:!$H;$>;O2S><O!3=n,30O2Q!0N~$2~Q=|!$m|&>!#Bu7!#>\-!#>n$!#>b-!#>P$!#>h4!#>bo<0!#>b'fG!$n:%9!%+<N!&cI,!%+R-P!&c:-!&cF0f!sg<b!sQ3S>>!#@%C!s=:!#i{KXO2S>?!#d{&>@!#gAC!t$E!#LP/!38/&O3S>A!$?-'!t2'ZO8S>BO8!#kB~!s2$wO2S>C!#kB'!%,h\>@!#mC1!v-F!#EM$SQ83O3S>D!#D%'O8S>E!%,,[!zd3`Q6|Q8<!#D@$S>F!s/%Q=\Q=!#<j&2zf3!'{'%!#h8-S>G!#hA?!+,>/!#gb22~fDp+03kp+04?O!+ZV$6!#C_,E!#D7,!#E?~!#E?Wg03jKS>H!uA%}O2S>I!%>;,}!%?^$>JO1S>K!s<%!sQ%zQ4HQ2}Q2~O2Q!+vM&!sf$L!'I7+S>Mg03jlS>N!sG-OQ78!#AF+>L!#A;$>L!sE$!w`'S>Pg03kSS>Q!sa-RQ1`!td&2S>S!sl$!s7$!sl%^Q>L!%wh$!sl+Tg03l:S>U!sl-VQ>J!uX'~Q!&]B%!sT$Wg03l`S>X!sT-Y!sT,>Lp,1S!sU,Z!sf$r!tD$rQ>H!&0=,mO2S>[!vi-m!vi&\O1S>!$fe$!#=R,!vn&mQ2{!sk3^O2Q6i!vs/_Q>N!sL3`Q!%N2$!s4%aQ1]Q7!vv$6i!%=e/S>bQ>Q!sd3c!ve$m!vv&d!vv'm!tG$Q1^Q!+zq$!sl-eQ>U!sl3fQ>\!vH'^!vv0gQ>X!sT3h!sT,6i!sC+!sZ,i!sk$!sC$!v{$p!%Au'>jQ!v`'!zK/mQ;sO2Q6h!vJ/kQ!z:'!s`$lQ!v:&5!v:$h!v:2mQ!z,'!sT$nQ!v&0h!v&&h!v&2oQ!yu'!s\$p!uO,;s!u}0qQ!yp'!sO$r!ux-h!yp1s!sa$r!t:$rf5Q2;Q2<Q!3c[$!u%%Q>aeS>tO1S>uQ!%Op,!sD%S>vf=Q!sE%w!|{+f8O2S>xQ1`f8!sO+yfE!t,1!}<$Q78eS>zO1S>{!sf,@O2S>!t7$@!sN&S>!$<1&!#X<F!#@F-!%7X-!#@F9!#yx-!#y~6!$+</Q=O!$'t/8xO2S>~Q!$+F&mFS?0!s1&oQ1rQ9Q!#~Y&?1!sZ&7cO2S?2O3S?3!ss068O2S?4g03nPS?5!sm%o!%VI$mO2S?6Q=SO3S?7!#GG%!$+vS3!$,-3!$+a$7O2S?8O4!$+M0f!sq?7!sa&6O2S?9O4!s7+5O2S?:!s7%!$,?~!$,?04~O2S?;!#BB&?<Q=X!#?fE!s=9!%<5V>A!&}>2?=!#@OH>?Q9y!#@O$g03obS?>!sw&2!x\$?Q?;O3S?@!#]e,!uMA!'%3E!%L3DW!$-?p:O6S?A!v$A!#CK$>?Q8!{5$!+?0,!$/ur;O6S?B!$/uAV!tQi!'&$<<O6S?C!t#]!'%S;=O6S?D!t#]!'$~;>O6S?E!#HiJ!%vf1=|O2!xF%!&>x'S?F!'%H0!%O'Wki2l4__x!#I+$li2m4__x!'Bi$mi2n4__x7!s4$n!#IT/B!$3N+i2o4__p!s@%oi2p4__p!sh%p!#8pJ:cQ>J!%O|+?G!#<f$f6!#FH'f2O2S?Hf8!#>|+Q;|Q;|!sP&9!%GH0Q1]f=!#UB$f9!+W_-Q1]f?Q1^f9!s7,!#<+%<O2S?IfAO2S?J!s=,:O2S?KfC!sQ%?Kf!0cD%2zf:!#VC+!tE%!s+\!$5a<l!s+$m!s+$n!#L^-!s+$!$5s%!s+$o!s+$p!#}I-d!#}I%S?LQ!%J>-dO1O1S?M!%cd$?NQ5J!ud$!%%2R1!s%Q!,?|$!s$_Q5RO2!%'4$fQ!#Ix$?Of!%;V'p!+{K&Q?M!uy,fRf@fWf^f_f`p+01Dp+03np+03op+06Yp+06[O!#Ny$6i2q!3x4%!,--$qi2r!s7&!+Eo$ri2s!s7&!#PV$si2t!s7&!,+W$!3zr$!3lo5i2u!3xy%!}L%ui2v!s7&!#oh$vi2w!s7&!tL%wi2x!s7&!tL%xi2y!s7&!tL%yi2z!s7&!tL%z!s+$Yi2{2H!%M7${i2|2H!sf%|i2}3H1!s?%}i2~2r!#3-$~i302q!s2$30i313H1!tb$31i323H1!u$$32i333H1!sM%!u&%}i342H!ud$34i352r!t'$35i362q!s2%6i372H!v&$37i382H!tz$38i392H!u?$!,3o%|i3:2H!us$3!vT%?i3;1q!s7$;i3<2H!te%<i3=2H!td%=i3>2H!tc%!%Ot${!s+$[Q>=e!#qP%!#V`%Q9tQ=yQ9YO2S?P!+d,'^Q2zQ?P!~-,O2eg040ES?QQ=yQ=}O2eQ1xp-0g041PS?R!#bq&~O3g041mS?S!#c:,g0437S?T!sL-S?UO4Q!sv%?UO2!%k`,101eQ>0eQ1zQ>3Q><!&ec0!&Of'!/P|&m!#cA&?VO!&e2%Q!%+n$?V!$#I~!$#Iw!%+n+?!$#B~!$#B~!$#B~7T!#NJF!w>6;HQ:K!%|T:!$#T[!%+7J;Q!#@=/!$#0O=H!#<O%!#W3%?W!#<R0!$_9/!%'w'B!yT0W!x$-!x:%!x^%!x|%!yZ~!yZR!%{i1!&X+1!#4h5XO2S?X!#X2%!#4h&X!~r,O2e!#3k%>1!#4c'Q!#4^'>2O3Q!#4Y/Q!#4T'>2O3S?Y!#4T+Y!#4T53!#4T$6Q>;!#pi+!/W/$8P!#=%%Z!+w6$?[!tp,Z!#q#,?\!#q#T!#4So6y!tz'!u6&8PO2S?]!,Im+?Z!#CZ0!|n%f3!#q<$27f6!#qF%Vf;!s0%1~fA!%`n&fD!%hj&fH!#qnJ!#p\~!#P,%CQ;PO3S?^!#oP2!#oK/!#lcl!#lE'2!#^T'!#lf&!#lB^?Zf8p+0!-$n$@!#lB/W!}$-!}:%!}^%!}|%!~6%!~N~!~NLYQ>H!|=,_Q!#l+&!s:$!#l'&?ZO2Q6g!sN,`!#di,?aQ>N!sA,b!#k|/?`!#k|$?`!#k|0?cQ>Q!s[,dQ!#kk-!s[%^Q?`!#do0?eQ>U!s[,f!#k7+?Z!#dn-?gQ>X!sN,h!sN-`Q8P!sN,i!s_$!s=$1rQ>[Q>_Q>`Q>bQ>cQ>eQ>fQ>gQ>hQ!#h32jQ>kQ>lQ>mQ>nQ>oQ>pQ>qQ>rQ!#eh0Q>uQ>vQ>wQ>yQ>{Q!#d3~!#d31Q1!#d,B?!$i+&?!sS$!#cc'6;O2S?jO!#c`17O2S?kQ!#c@l6Q?9!#c6&!sU-=Uf6!#cG,6!#~S>!sv3:!sW1!sc1!#cFY?<Q:_!#bf[!#axJ?^Q9yQ!#aW~!#aWn!$hUB!#85'8E!#a<j:XQ?A!#_N^?B!#_3^!#`r/!#^06!#^-R!s+$l!s+$m!#:Y/B!$j8,B012o!~7E;}Q!#]@&Q2zf!3R+$Q2zQ?Hf7!#]>98!#]>4!+|w&8!+}?$?l!#]0,?Kf>!#]:-9O2S?mf@!sD&mfB!#\{'9!#\{e!#\uH!#\o;f0Q?LQ!#\=$4}Q!#Z8-!#yU+!#Z8>C!#Z32!#<4$!#=r$q!s+$!,^X$s!s+$!#Y_;!s+$u!s+$v!s+$w!s+$x!s+$y!s+$!#Xu%!s+$!#V+$|!s+$}!s+$~pB2!,c$%!,cR$!,bt$!#XA&!s2$!#WK$5!s+$!#Wi$!#W{%p!#Wu,p!#Wo,!s2$;!s+$<!s+$=p!#WX4?\!#WX9aO2S?n!#WX1n!#WX/!#In&4!#In65!#In=5O3S?o!#In+o!#In56!#In$:!$W5%?]!tR&!xG+>7!tX&!$S8~!$S8~!$S8K!'\[-!#HKD!&ca'O!&1zR!#CR$W!#RX9!%8y1k!#Y3~!#Y3~!#Y3~!#Y3~!#Y3VL!#r]W>7!#r]3!#YFPM!#8r%!}[-!yi8!%9V1n!#YH~!#YH~!#YH/!#6J5\O2S?p!#QK&!#6J%p!v;,!#6J,8!#6J69!#6J=9O3S?q!#6J+q!#6J5:e!$[G,g043T!sr/!$UZ$!su$O2S?rQ=~Q3yQ?rQ>2!s/'5!s/'9Q2AQ?!$O',S?sO4S?teQ?tQ8lQ7iQ7iQ<oQ1rO2S?uQ6sO2S?vQ?vQ7iQ!s7$p-0f0!sM+p-0f1g044cS?w!+dB%7lQ1=Q6sQ!'So1E!$R+hB!$R+'B!$R+3B!$R+1B!$R+4BO!$R+Jf1O2!'G@$f!'EI$3?1si3@1kn200112i00012113?13@i3A1a!s?%3A!s?&2i12gpB013AS?xQ7l!va%Q7l!v\%!$Ru$O4!&po+S?!xB$?v!sS7XQ1_O4Q6;O4S?z!sN=a!s{4{!sS=\Q2mO4Q67O4S?|!y8$vO1S?}O3S?~O3S@0O3S@1g045nS@2!+io&0Q2zQ3GQ2{Q3GQ4s!'u1+S@3!#U-$@4!$DC$!'uK+30!+[Z'56!to+1S@5g047?!&i8%@5O2S@!%,~~!%,~q!#8'2!#R0$!#80+!#>7?!4jd$!,k&C1!%4@,!vn'!'/I~!'/IvS@7Q>IQ>MQ>OQ>PQ>RQ>TQ>VQ>WQ>YQ!$Gl4!y`&!#^2+@3!#^2+@4!#^2$!z,+!$'w->N!sc+!#^+-@!'KT%@8!#^+/Q>Q!t:,!#]~,!sU%^Q@8!#]~/Q>U!sU,!#]P&@4!#]x,Q>X!sH68Q@3!sH+@4!s:&!#]o~!#]o-fMQ>zO1S@9!#P3+H!v,$fH!v+&S@:!#^=Y!#^1[!#^77!$C3&!#^@,j!#^I9:O2O3!#^2'!#^4I!#\~%2!s<88Q?9O4f8!s=25!$Aq%8O2S@;!#<~$!$]Y94!sx5!$C>$3!#^+f!$=6A!$BI$3HO2S@<Q2QQ!$\\'!#^a~!tI$!%u<$!#Eh%!tU%oO2S@=!$>j%f!&WR$!sG%!$Aw+eO3S@>Q@<!%+0+!$^F~!%ID&3o!#:L$!$a&&!#\nH!v@a@=!uw-?Q@?!uiN!+Ge]4O2S@@!&i$Q!t>W=W!t3~!t3'!yq&@O2S@A!&kM~!&kM/@!$f3'!$D<]!t6G!#h0&Q!$DK]!t6F!%Q|'Q!$DZ0!swV>DQ2YQ!$fN'!#hHGD!~m%!#yh+D!s/&!&%a%eQ2S!#3:%!%8#,O8!#fVuni3B4__x8pB013Bp!#fja!s%&]f8Q1`f7!#<I%!#f~+3G!&mj$4r!#GB/!$EU'3O2f9!#@Y,1]Q>xf;!si-f8!sT,4O2f:!sT/!sG$7!#gb0S@BQ@B!sB&;!sB3CQ!$E[-;O2S@D!$E[&@D!$E[$!#`Q%f!,wm$S@EQ@!$Es'Q@E!u>1@E!#J;$f;!&pV$!sB'!s$%!#h%C!#hGfnpB1!x:$!#hSA!$F>'k!&q26!-]q$@F!&q2&Q1`fW!#C\$!vK%PO2S@GfPfW!$DF-Q@F!s|,fQfXf?fVf>f]fefffgp+046p+06`p+06b!$D=&!s+$!#hjSi3C!$Br%!#gs$Ci3D!s7&!$A_$Di3E!s7%!#hs%!#Hy$!#iE5i3F3H!$EQ$3Fi3G2r!#i@$Gi3H2q!s2%Hi3I3H!5?=$3Ii3J3H!$Ea$3Ji3K3H!$F#$3K!sk'L3H!$F\$3!#K0$!#jL~!#jL?O:Q!#WHC@!#WHh=!#WH'=!#WH3=!#WH1=!#WH4=!#WHKS@H!++68O2S@IeQ!s&'8lQ?vQ?xQ?zQ@0!$Cw0!v37f0!'i/%!$Cx'!#UN&!s\$!+J&$Q6;Q;3g048c!'us&3!#l?~!#l?p!#Tcf;P!#TcM2m!']%~!']%~!']%/!x;~!x;^1!#k$@!#@a9!+;cA!$E,$!+;cV^Q;S!+;d~!+;d~!+;d0!$DQ0!#6?=@H!'uL3O2S@JeQ!s&'!#43+{Q?~!#3X'Q!$CV$!$xa+}O2S@KQ2t!#?2$!#bA'5!#?/,S@!$~b$S@MQ@K!#A}/?[!#bA'@5g04:FQ@6Q@7!$}'0!#\C/!$|j2}!sz%!-w4/!t;$N!#\O0!su1!#\U/N!#\U%N!#\U3!tR2!#\[-N!#\[%N!#\[3!s[2!#\?'K!#\a1!sN;N!$|D3!sb$!s@$1rQ?_Q?aQ?bQ?cQ?dQ?eQ?fQ?gQ?hQ!$<02HQ!wA&!#_z,L!vW-M!#_z%!wf'O!#_z1L!vK6O!vK&O!vK4!t:+!vE/O!vE&O!#_z4L!uo3M!#_z2!sH4OQ@L!v3,M!s:&!$>k~!$>k/@9Q@:fUQ>zO1Q1]Q@GQ1`f!$@g$!#<<'!#_s~!#_s5!s%/!$|?8|!&%F18{!s73zO!$?b3>~!#`75!&&]%4;!#`n98!+:%$!t&0y!t&+>~!sV,?k!t$,!$A7'7!s`1~!s`/!sI&!t''?4Q?5!s/$6Q=R!#BR/=T!wS$!#b3'!$AC@!s+/DQ1rf;O2f<!$@B,!s2/!#aa&?9!s=/!$Ai-!#b]+!s60<!t'&9O2!#bj8!tU4<!tU><!t+4!#ci$!,#T2!sE+?8!s\8!t8%:!tb'!#ckE!#[]l;P!#[R;!#\<E;O2S@P!#b}2;P!&++,9O!,3x$!#`DO!#fD:E!#`GG:O2S@Q!#fD~!#fD@@P!$Cg%!#f98=WO3Q@Q!#f6~!#f62eO2S@R!#\XG@R!vW~!vW6!vQ+;P!vL/@>Q@R!vA~!vA,@<!v6+!$~X8?O6!#iY~!#iY$P!#iY0<!#iY~!#iY+WO2S@S!#hLRT!t`~1Q1X!#F'$T!#hsR!v~@?!st0!yd~T!ydB@!ydH!tN]S!tNBA!tN^!%0e<B!s|1!#j,[!#u]%e!%Qc$@U!#4aG!#38%U!#j;@=W!#j;K!#jCl!#j;$i3M4__x9!s4$Mi3N5__x10!s5$Ni3O!s5$1!s5$Oi3P!s5$2!s5$Pp!#jvh!s%->\!$R<,I!%1</mf<!'Z-$!#je,f=Q1`f;!#H&&!#kW-?l!#kP65O2f=!#kP0?IQ1`f<!sj4!#j9$m!sd/6O2f>!sd1!#g[$=O2fB!#l=-<!s[,7O2f?!s[-@CQ@C!sM&?!$U#2!s<$A!s<%!t++AO2fI!#ky$>|fK!s0+M!#l5-!5jz$S@VQ2zf?!s3&W!#l?+W!#l?1V!#l?%@!$Uz$!#l?o!#lWk3M!s+$N!s+$O!s+$Pp!#loJ73!#lo573!#lo$X!#lo-!%LG$!w4&QO2fKfQfXf_fJ!$W$4@X!t+,fRfYf`fPf@fWf?f^f>fefmfnfop+01[p+04>p+06hp+06jO!#Zq$!#[s$!$VR93C!s+$D!s+$Ei3Q!#lV%!#jw$Qi3R!s7&!#k&$Ri3S!s7&!%-W$Si3T!s7&!#k:$Ti3U!s7&!#kE$!#[h$!$Wa93Fi3V3H!6+{$3Vi3W2r!t#%Wi3X2q!s2%Xi3Y3H!%3<$3Yi3Z3H!#4'$3Zi3[3H!#4>$3[!sk'\3H!6-E$3\!s+$G!s+$H!s+$I!s+$J!s+$!#my%!s+$!#mr~!#mrc@H!+4{8O2S@YeQ!s&'!#^^+|Q?}!#^^+!yb+51!+4Z%;Vg04<V!#k<&V!#k<~!#k<~!#k<X!,m0,!#k<D4J!#k<~!#k<~!#k<~!#k<~!#k<B!+AjB!#@v$;QQ9{!#A8%!+AuQ;T!#:c%;S!xm$!+Ai~!+Ai~!+Ai'!#3aA\O!%%%%!+,W$O2S@ZeQ!s&'<5!#3\$!'c1+g04?\S@[!s{&@H!$OB%?yQ@1O3S@\O3S@]eQ@]Q2;Q2C!$O7$@^Q@\O2Q1IQ@^g04@hS@_Q3dg04B5Q=tQ2A!$U+%<o!t[$3yQ<o!-&q%!$Ne&`Q2AQ<oO1!'cf$1r!%I>6!-9H&3!-9}5!s\7!-:`,!5}-4!#}X&i!s/&8h!si41!si-!s%$8!tGU!-:p4!t>'j!t>7!-;r1!-</06S!tM5!s~4!su6!-<u71!su&S@a!sxL!t`2!s%'!sh;!x8=!si/!s~434!su9!t#A1!s+1!s/-!2}F%!sp9!$&+9!#f`'2Ag04C>O1O5S@bQ4]Q9cO1S@cQ2\!tU$xQ3t!s/`2\!tS$x!tS5S@d!sJ$?!|$$Q:!|F$!-1Q+@e!sD6\!$,,%!s<&!sJ8d!#i%$!s<&!$`D,@fg04DIS@gQ3iQ<qQ=uQ57Q!$-wd>!$-w'>!$-w3>!$-w1>!$-w4>!wq@2Q?sO5O7Q!#4O$hdQ@hg04E[p,2fxQ3dQ@bQ@cQ@dQ@f!uL&?sp+06B!uNc?!uN+?!uN4?!uN2?!uN5?!uN?S@iQ8q!$1H$Q3!0Jl%6@Q3kg04FlQ9KQ8jO1S@jQ!#6P+^!#6^'@`!s/&<i!sF,!-Jb$!s4+7!s408!s409!s40:!s4+9X!s~'f!s8'!->2%!s=&m!s],8z!s],F!s/4!sf+S!s/'J!sj'e!s/'l!s/'g!s/'!ud'<k!t6,9!uM,<d!s=-!uH,<h!s=-:!uQ/9;!s40<!s40=!s40>!ws%!#:E$!s$aS@k!#3a$H;S@lO1Q@cQ!&?\$!&AQ'!&A@'!&A/'!&@v'!&@e'!&@T'!&@C'=sQ!&@L14!%^R&<uO1O1S@!'b-%!sJ0!$%O&!sB7b!s=866!s=97!s=98!s=99!s=9:!s=9;!s=87c!s=88x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=890!s=9!wM992!s=93!s=94!s=95!s=9!x:99!x:99!x:99!x:99!x:99!x:99<!s=9=!s=9>!s=%!&H\4!s$c!t8$zQ=}!s/&>1!s/'4!s/'8Q2AQ=z!~j,!#Fg%=zQ=zO!28S%=!#5X%7iQ?vQ<oO2S@nQ7l!s4%Q?|Q9!'o'%!s=0{!-JN+!sB4zQ9\!s=6y!sY-2AQ@n!#4S,9S@oQ<8!$5n&;Q7ig04IGS@pQ2C!+'h$2S@qQ7lQ!s9,Q!s[$O4S@r!#IU%qg04JV!#<@+2\!#<C%!#>o4@i!#=-%S@sQ!++t&8Q@rO3dQ2]g04K]S@tQ16!+<u$6f1!$-f$1IQ16f2O1f1!0/V$IQ1rg04L;S@uf3f2O2Q!s/$!,J>$@v!#cz-Q@u!35,$!s/%0O2!sh&6f3O1!sA$!#dn%S@wQ@v!sB&4O1!t$$!sB&g04Le!6}&%3f0!-5`,12!s-%0i3]2b!#i5$]i3^2b!#iP$^pB012gS@xQ!uR4@wpB113]!s+$^pB1!sO$yf0Q1<Q3jQ1QQ3iO1S@z!#Z^%3iO!+Cq&@u!sK%!uO$Q1<Q@zO2O3dO!%k$$[f6f5f4f3f2Q8QQ@^Q@\!s+$!#O2&!$KL$C!$KLh@!#A''@!#A'3@!sU,Z!s62!#A'&@O!$KLL{f0O3i3_1l!v}$_f1Q@_!z>7sO7f0O6ON!-d?-g04MIS@|Q@{g04NTQ@oO1S@}!yn%]Q!6JH&Q!6JC$4O^g04PlQ<qg04R:O2Q@!#l;$3tO3S@~!sT$!-a@,!5@+5!tD%SCSA0!%&+%AQ@{Q@oO4!-eu:!5Bm%6!5Bm3!'|L$!u2$TM!u2%A1O2O1g04UUSA2Q@{!s_$g04Vb!sG&3O!0Q@&!#kI&!-bq$!-gO/@|!y$&D!y$iA!y$+A!y$4A!y$2A!y$5A!y$MA4Q!x-0!w[5F!w[8Q!wV+BQA4!wV@!1OE%6B!wV9A4Q!wL%QA2QA4!sy&!w=9!-kdF!0Ai%6!0Ai38k!s=,!/%B5tQ2\O3SA5!s:'!-i]0!0A^?t!{8%A6!-ia'SA7!-id8!0A]I!ym1F!ymiC!ym+C!ym4C!ym2C!ym5C!ymN8!ymCH!ymBDQA8!ym@F!xV&D!ym:8!ym/8!sy&!ym3!w+0G!w+iD!w++D!w+4D!w+2D!w+5D!w+N9Q@}!0E~$!w+11J!#=f$!w2&I!w2BEQA9!w2@!5Kd%6!5Kd11!w2'9!w2/9!sy&!w21!}qG!4+%%6G!}q9!4'z4!}c;!4'h8!}I;!4'MH!y=+I!y=iF!y=+F!y=4F!y=2F!y=5F!y=LQ@}!0K@$!y:46!y:-L!y:BH!ut&J!utiG!ut+G!ut4G!ut2G!ut5G!|3N:!{A@!3Ot%6!3Ot14!{A':!{A/:!sP%!{A3!vx57!vx-M!vxBI!vx&K!vxiH!vx+H!vx4H!vx2H!vx5H!vxN;!vx@!5Qo%6!5Qo15!vx';!vx/;!sP%!vx0!#39F!45A%6K!#398K!#39KK!#39OOf1O2SA<!#3<C!y-29!y-$!s^3!x}0L!x}&N!x}iK!x}+K!x}4K!x}2K!x}5K!x}N=!x}@!3Lu%6!3Lu18!x}'=!x}/=!sP%!x}1!vD/M!vD&O!vDiL!vD+L!vD4L!vD2L!vD5L!vDN>!vD@!5UT%6!5UT19!vD'>!vD/>!sP%!vD-!|AG!4;a%6O!|A9O!|ALO!|AP!4;,H!xO+O!xO&Q!xOiN!xO+N!xO4N!xO2N!xO5N!#<\M!xL>!3I9%6!3I91<!xL&!uh%R!uhiO!uh+O!uh4O!uh2O!uh5O!{9N?!zS/?!uW%!zS0!v+9!5X{%6!5X]$SA@!v/+=Q1Q!#qC$AA!sH,O4SAB!,:k'!s{/!sa3!vj+S!vjiP!vj+P!vj4P!vj2!s6,;~!v^JCQ@j!v^+C!ug%2AQ@l!|m%!vc@!1^/%6!1^/1>Q!vX%!1^$&!},%ef0O1QABQ@xQ!#^h&8kQAA!,A%&j!#^`18k!#^`'AA!#^`/!#:r&K!sM$j!6D1&<!sj$dO3QAAO!-rI$=QAAQ1=!u7;!3FD%6!3E~$SAD!u:+@f0!s?,O!$Li$=f1Q8kf0O6!sv;!4Fu%6!4Fu1?!#55%!4Fn&g04Wk!#6&C!5\/%6U!#6&8U!#6&KUO1O1SAE!#6,K!5[VCf@Q1z!{l1!vY-!to&!3Is-!7-=-@O3SAF!u#31JfAQ3pO2!u-,!3Ix&!sG/!7,X4!uG'SAG!sz$6!sV0uO2SAH!sz$_O1O3SA!'zg%SAJ!us01JfB!#G_,!3JS5SAKO2SALO2SAM!#Xx$zQAFQAMQ!6T8-@!+o<$AN!6Oh:@!+o9$AO!+o9$AP!sD3yO2SAQ!+o6$AR!sD233O2SAS!+o3$AT!sD3=O2SAU!+o0$AV!sD3BO2SAW!+o,$AX!sD3FO2SAY!+o&$AZ!sD3PO2SA[!+o#$A\!sD3YO2SA]!+n|$A^!sA0_O2SA_!+nv$A`O2SAaO2SAbO2SAcO2SAdO2SAeO2SAfO2SAgO!-~3$=!wQ&V!1J}%=!s|%f0!vw-!}N%p+01]QANf8Q2nQ!-}0$3xQ2nQ!72F:!723'3|Q!71d+SAh!{N&6!xJ$PQAg!tY3r!tY12u!tS/YQAOf8Q2r!tS-rQ!s|2RQAf!s|3y!s|13!uQ0UQAQf8Q2y!s|-y!s|3TQAe!s|233!s|2:!s|/QQASf8Q33!s|,33!s|3VQAd!s|3=!s|2?!s|/MQAUf8Q3=!s|-=!s|3XQAc!s|3B!s|2E!s|/EQAWf8Q3B!s|-B!s|3ZQAb!s|3F!s|2M!s|/@QAYf8Q3F!s|-F!s|3\QAa!s|3P!s|2V!s|-5bQA[f8Q3P!s|-P!s|3^QA`!s|3Y!s|2]!tz/IQA]f8Q3Y!s|-Y!s|/!ss2_!ss2a!ss/AQA_f8Q3_!ss-_!ss-O!'O01O4QAFe!u/$GQALQA5Q8N!#hK%1x!%t;$f0Q:`Q22n01!,-W$!/TG$B012`Q1OQ2\f0O6Q:`g04Ym!#3E/B!#8F$AE!#8:-B!#8:8f0O!$Hj$[i3`2HxpB013`!ti$JQAKQA6g04XEQ1=Q!#8E$!#Bm'W!#BmhT!#Bm'T!#Bm3T!#Bm1!s6,;U!#BmGg04XcQ@kQ3u!wP$1!#:W&f=Q3uO!-:u$=!#:l'2SAiO6QAI!xl'!s>%!xg/!#;?'!xl%QAi!v{&u!vj$6i3a1ApB213ai3b2_H!vo$b!#;a$f:f1g04ZLf1QAhQ3~Q2]f0O5O2i3c2Hr!sR$!$ep$?!yB,i3d3Hms!s{$d!wr'e4__rc!s:$e!s]$di3f4Hinv!s4$f!-:C$n211100001012!s/$!yY&[i3g3Hf!t@%g!sSEh2HR!sR$h!sRC!s+$@!sL'0!sL-12A!sL$212`i3i5Hacc!uL%ii3j4Hac!uF%ji3k4Hsok!s4$ki3l3Hfb!s3$li3m3Hv!s3%mi3n5Hpin!sk%ni3o4Hsc!$\r$oi3p4Hsc!$]-$p!#SRF;!#DN%9!#DN89!#DNB<S!#D?K=!#SFDe!/bw%7O1!yn%q2H!v>%qi3r2AZ!s2$ri3s2L!s2%si3t2F!s2%ti3u2G!zG%u!usG6!us&4!us33lp+06!/s$$!sD&O!/y3863O!/aR>4!#vs>!sf+!/aZE8!v[Fi3v2C!$b<$vi3w2C!xv%w!s+%i3x3_H4!{7$xi3y3AS6!s3$y!zv+0!{p;z3_H!~[$3z!sSE{3_H!$//${!sSE|3_H!$/P$|!|M7!sS1}3_H!$r^$}!sSE~3AS!t$%~!sSC!sL$b!sL?212[i402BTpB2140i412BS!s2$1i423A!%VK$42i433A0!s3%3i443A0!}R$44i454Wlb!}n$45i463Ww!s3%6i473UW!sN%7i483UPB!s3$8i493UT!xB$49i4:3UT!sM%:i4;3US!s@%;i4<3US!s@%<i4=1U!s1$=i4>2Q!wR$4>i4?3Q19!s3$?!#5#'!w_;4@3Q2!y6$4@!w2D4A3Q!$vm$4A!#6UC4B3Q2!s3$4B!sSEC2Q!u%%C!tTED3Q18!sS$D!t#EE3Q!$z'$4E!sSEF2Q!t#%F!y;C!#3}E4!3L?%4!3L?84!3L?$4!3L??4!3L??4!3L?C4!3L?H4!3L?Eei4G3L8!x@%Gi4H2L!vJ%H!wxEI4L10!wL%I!wLEJ3L9!zQ%J!sSEK3L6!t$%K!sSEL3L1!t$%L!u'EM4L12!uY%M!t%EN3L8!sS%N!sSEO4L1!|&&O!sTEP3L7!~;%P!sSEQ3L4!t$%Q!sSER3L!|'&R!sSES3L3!tU%S!sSET3L5!w0%T!sSEU3L4!vZ%U!sSEV4L1!%+-$4V!}\Ci4W2G!sR%Wi4X2G1!s2$X!s^+!#5m5213ApB013{i4Y3SST!sY$Y!yFEZ3SPB!sS$Z!sSCp!#;OGp!#;HGp!#:sC!tm%[3SSS!tm$[!sSE\3RTC!sS$\!w&C!#5`E3!2[[%3!2[[83!2[[$3!2[[?3!2[[?3!2[[C3!2[[H3!2[[Ee!y5']2A!{J%]!yg?!vp%^2A!#<$$^!sRC!y32!sL?!y3l_2A!|%%_!sRE`2A!s2$4`!y1f2k!y1%2i!y182h!y1$!sD&!y1:2h!y1?2i!y1C!sf$!y1E2m!#;kGa3HHIpB214ai4b3Hfl!s3$bi4c3HKF!s3$ci4d3HIN!ve$di4e4HOU!#3o$e!yaEf5Hstrm!sU$f!wvEg3H!#4F%g!sSEh3HHD!sS$h!sSEi3HPV!sS$i!sSEj2HW!sR$j!sREk2H!#4Y$k!sREl3Hsp!sS$l!zNCi4m2H!#5,$mi4n4HGR!vd%ni4o2MF!s2$o!tAEp3_H!~W%p!sSEq3_H!~X%q!}dHx!sLC!y7Cp!#N~Gp!#NwH4r2Zs!u4$r!sxH!#:s~!#:s/2!u`+i4s2MP!tr$s!wUEt2M!yq%t!tRH{!sLH!#=a~!#=a5u3Hsc!u;$u!sS'1!{Y<v4El!/%:$4vi4w3Eh!s3%w!xjEx3Ew!sS%x!sS=i4y3HS3!sM$yi4z3HRZ!s3$!#VAD4{2H!#4H$!w,+!#Q_6!u>%|4HRG!s4$4|i4}3P!#RB%}i4~3P2!#Cl$~!v-?!tB$503P21pB0150!sSE12P!t#$51!w\D523P!#SP$52!sSE33P!#Iw$53!tTE42P!ub$54!t#E53P!#R{$55!t#E63P!#Iv$56!sSE72P!t#%7!tT?!ws$583HmbpB2158i594AZ_p!sa$9i5:4L!s4':i5;4F!s4';i5<4GA!s4&<i5=3H!z=%5=i5>3Hai!s3$>i5?2Hh!s2$?i5@2Hl!s2$@i5A3P17!s3$Ai5B3P1!zU$5Bi5C3P!%Oj$5Ci5D3P!%P-$5Di5E3HRF!s3$Ei5F4HSPL!s4$Fi5G3HA!sA%Gi5H3HDI!s3$Hi5I1X!s1$!s7$2ji5J2m!t,%Ji5K4reg!u/%Ko").
Qed.

End Walk.
End FXG.