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
Ltac2 kr_t_DStA6a_U () := KReplay.lz_vm "#%OBC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DStA6a_1?DSTORED_FRAME6a!t2w<!t2,!t/p:!v;&A6a4AF!u2y4SPLA!t#vP5HREGF!zq25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!}P>Z01C!{Lx;ds_bi_valid!tN@2!tNyCds_pending_buf_size!vB>t!sB<3pow!w>82eq00C8!u3[PropExec4getrK!#4]C!#5r,!tR-4True01C9!tTZ2E1:SymEx2Expr2zw!u}=add!sC=div!sC=sub!v_:x00I!u1[4LibA5ExecF7mstepsF!#6Jo6Segs6a8s6a_segs!xXfmkst!tpu7s6a_romC>!#3}sU3FXG4Walk5m6_hA!#;y;4bool00!zF_9!zF%Tac6reg_inK!t;<list!#>F-!sF81K!t{A2K!#6K;1C!}E@4BvWf!ua_7BitsLib2BR!#>;xF!}a>mul!#6px>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#=]>0!w^~!#=S$!t-x<ds_hash!t1%!~2f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#Fs-C!#;$7notK!#RYB2!vDf5cell!xyi8p!#7C%!u/<3na!#>Q>!sE$!#LXl6ZIface7arr_len!s~xge!#3Kh6p!#9o$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_inpu!#H~n<DeflBlkApi6a:zsl_outA!#W/o!#A`+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_ou!#W;<6of_natC!#7n;length!#Ajx:cs_out_!#FM{<cs_avail!#B$c!vn'5zp_in!t|y8cs!#31s!yr,5dsh_K!t%x9dsh_flush!#e<x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#Dfd!|-'8z!#E\&!#i2mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#Kt75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#ePA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T_e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!vg_!#vJ,6szwrap!#|Ky!#GG'in!#lX<ltb!#EixUBT_dI!t%m7TrApi6a3UBT!#wjo!t#'6ubt_S1!t$|8!#Ng<modulo!tHv9ubt_strm1!t'~m8!t'v7ubt_pb!u-w8ubt_win1!#H-_@DeflSlow6_1_free6wf_wsz!s{ulbs!}Yx8apart_ijC4!zW&9micromega;ZifyClasses;rew_iff_rev!#B^2Peano2lt!siB5mkrelI!#eP?!$3d34Znat5Nat2Z6inj_lt!#||72eq01!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!~A;>pow_po!tX'!$-i7!$0v$!$6c<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$@X=!$&$$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$/CA1!sxA=!sx0C!xo<4fin!#mD_:FillWinMem5apar!#cx,5Lists7ListDef3nth!xk=prod!$3d]!#7e'!#hs%_free:zr_!#[p%K!tGA1!$:\8or!|hB2!|JF8!sJF5!sJF3!{5E!sIF2!{XI!spF7!#rqg<dsl!$Dt'!#M8e:fields_nth!tnh:dsl!#O#%!svh8dsl_vals!}I+!|4%4List9nth_error!$>$~k6hv_rng!#Zl78eq_ind_r!#:];8ltb_spec!~'<8BoolSpec!|L8!z+61!ue~lk8m6_hA_eqK!#4H96Forall02I!z>_!#Pg$8sidecond!$Aa`!st+c_deno!z:`!$BU+3mkE!#t?;3app!t5i6NoVa!$,-`!ss,2F!$EJi3F0'K!xOo5K!#W-h4e!#7?$!sto3!stp:!stp1!wLp1K!$cG?5Instr;branch_!sX$2!sXT!xXq;!stp4!|+i=symex_read_l!$Y=<9mod_small!#LM<div_mo!$Kf<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#:34!#S5-9and_morph!sOB6eq_if!$<r88!#Ta$fl!sjCmkapp2!sLB3in!#U~68ZifyInst7Inj_Z_Z!#U_Dapp!#=&5!#Q-:3!#=VC5Psatz06!sOK4!#E/=3Pol!$m8>1Z!t_M2!u\N2!s{K5!sOK7!tLN!#Q:6!#K$+3!#J8E7!#H{D!#K#F6!smE4!#M>75False!$dXf3rdn!$F8C1!$ta:?!s<26BvBase=bytes_le_to_Z!#mSi2ed!#aMn!#oD$Sym6sh0_rd!yVN!|`D2!sGC3!#G?B1!#FIe9scs!#FJn=!tj%_o!#dH$!szh7pins_okI!#=7n0!z0kv!u\j8vb_go!#Hok8f!sup7rg!su$!#NJe6!#[C$!$%3]!sr5!{qg7flat_ok!#NI<s!#_z`!u&'sok!t5@fs!}Cj8!w{&!xr]!$rJ,6acc_in!sqg<rng_acc_litZ!#Vc~k3FRf!t/~lk4FRsd!u9~!u9$!}z`7!x}%F7accs_ok!srg8run_accs!}yf3cfg01!#3^e5aview!$ubj;entry!%2I$!vQg<symexF!#m[%!ude9sym!%47%!v[g6s!uf$!$~U]!ti8!#_Tf3run!$oh=N00!$:Z@;bv_unsigned!sPA5bv_eq!#9Afreg!|zc!w_+_reg!#=\jchang!$j_`!st-sr_pi!$n3`!}r'sr_i!#<Kginv!w?i4s_pc!snf9mem!#H0d!vF+_log!$'y9x01!#mS;tra!woh6s!$j?c!yW,:!%,F$_sub!%:j|strstart!%&Z|block_!t3q:!t3&Blk3MIN!#R3m4DS6a@ds6a!u/0!t/r;!t/$!%##$!#e/o=!stp<!|?89False_!$&ab!t;,<!$Ej$!#ey$!#ZnD6!$E1<opp".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_O. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
(* fdA's walk is proved in the helper module DStA6a_Uh1 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Uh1.
(* fc2A's seven cases are proved in the helper module DStA6a_Uh2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Uh2.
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

(** * deflate_stored_fin through names (U's FIN2; [fin_splitA] by the kernel's conversion at Qed) *)
Definition m6_hA (s : deflate_state) : Z := MIN (ds_pending_buf_size s - Z.shiftr (ds_bi_valid s + 42) 3) MAX_STORED.
Definition FLEFTA (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCONDA (s : deflate_state) : bool :=
  (MIN (m6_hA s) (ds_w_size s) <=? FLEFTA s)
  || ((negb (FLEFTA s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFTA s <=? m6_hA s)).
Definition FLENA (s : deflate_state) : Z := MIN (FLEFTA s) (m6_hA s).
Definition FLASTA (s : deflate_state) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm s) =? 0) && (FLENA s =? FLEFTA s) then 1 else 0.
Definition FTSBA (s : deflate_state) : deflate_state := tr_stored_block s (Some (ds_block_start s)) (FLENA s) (FLASTA s).
Definition FBLKA (s : deflate_state) : deflate_state :=
  flush_pending (set_block_start (FTSBA s) (ds_block_start (FTSBA s) + FLENA s)).
Definition FIN2A (s : deflate_state) : deflate_state * block_state :=
  if FCONDA s then (FBLKA s, if negb (FLASTA s =? 0) then finish_started else need_more) else (s, need_more).

Lemma fin_splitA : forall s, deflate_stored_fin s flush = FIN2A (DStA6a_K.u9_st s).
Proof using . intros s. kref. Qed.

Lemma m6_hA_eq : forall X, 0 <= ds_bi_valid X <= 64 ->
  m6_hA X = (if 65535 <? ds_pending_buf_size X - (ds_bi_valid X + 42) / 8 then 65535
             else ds_pending_buf_size X - (ds_bi_valid X + 42) / 8).
Proof using . intros X Hb. unfold m6_hA, MIN, MAX_STORED. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma hv_rng : forall X, 0 <= ds_bi_valid X <= 64 -> 5 <= (ds_bi_valid X + 42) / 8 <= 13.
Proof using .
  intros X Hb. pose proof (Z.div_mod (ds_bi_valid X + 42) 8 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (ds_bi_valid X + 42) 8 ltac:(lia)) as B. lia.
Qed.

Lemma m6_hA_rng : forall X, 0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  1 <= m6_hA X <= 65535.
Proof using .
  intros X Hb Hp. rewrite m6_hA_eq by lia. pose proof (hv_rng X Hb).
  destruct (Z.ltb_spec 65535 (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)); lia.
Qed.

(** * +0xd08 (both): high_water < strstart ? high_water := strstart (s6 = S + 5952, s3 = its shadow byte; `+0xd28
    bgeu`); a0 = strstart *)
Local Ltac f0_run dirs X :=
  run_genu DStA6a_O.PHQ 30%nat dirs
    [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 37%nat)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31)] [ds_high_water X; ds_strstart X];
  try solve [spill_rd]; try solve [shd_close].
Local Ltac f0_run_open dirs X :=
  run_open_genu DStA6a_O.PHQ 30%nat dirs
    [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 37%nat)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31)] [ds_high_water X; ds_strstart X].

Lemma f0A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water X < 2 ^ 63 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd08)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd38)) : word) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_K.u9_mem S m X) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF Hhw Hss. f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (dsl_high_water s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc _ _ _ _ Hsc) as C5952.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. unfold cell in C5952, C172.
  unfold DStA6a_K.u9_mem. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T]; cbv beta iota.
  - f0_run_open [false; false; false; false] X.
    (* the six open asserts, one sentence each *)
    6: (fp_hide; obF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    (* sc: 10 goals, in goal ranges *)
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    4-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: try solve [spill_rd]; try solve [shd_close].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F0A" g; fail end.
    f_fin 1.
  - f0_run_open [false; false; true] X.
    (* the six open asserts, one sentence each *)
    6: (fp_hide; obF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    (* sc: 9 goals, in goal ranges *)
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    4-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: try solve [spill_rd]; try solve [shd_close].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F0B" g; fail end.
    f_fin 2.
Qed.

(** * +0xd38 (both): have = MIN(pending_buf_size - ((bi_valid + 42) >> 3), 65535) (a1, `+0xd78 bltu`); a7 = flush *)
Local Ltac fb_run dirs X :=
  run_genu DStA6a_O.PHQ 40%nat dirs
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5940)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 34%nat);
     RVal (EAdd (EVar 32%nat) (ELit 5940)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 24)); RVal (EVar 37%nat)]
    [(36%nat, 65); (37%nat, 2 ^ 31)] [ds_bi_valid X; ds_pending_buf_size X];
  try solve [spill_rd]; try solve [shd_close]; try solve [m_side].
Local Ltac fb_run_open dirs X :=
  run_open_genu DStA6a_O.PHQ 40%nat dirs
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5940)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 34%nat);
     RVal (EAdd (EVar 32%nat) (ELit 5940)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 24)); RVal (EVar 37%nat)]
    [(36%nat, 65); (37%nat, 2 ^ 31)] [ds_bi_valid X; ds_pending_buf_size X].

Lemma fbA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X <= 64 -> 14 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd38)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd80)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11; 12; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  ltac2:(KReplay.run1z (kr_t_DStA6a_U ()) [] "#8k[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008PS1Ef2f1f0O<g00:1S1F!s]:Q1DQ1Ef2O8g00;LS1G!sO%!sF$5flush!sN$f3O5g00<eS1H!sH&spf6O3g00>?S1Ig00>ZS1Jg00?6S1Kg00?TS1Lf4O1O2Q1JQ!s2%g00A6S1MQ!v<%NO2O2Q1I!sG$M!vo$1!s%$!vu&OO1S1PO1S1Qg00ATS1Rf5O1O2g00C>S1SQ!s7%g00CZS1T!sk'!se&U!s6$!sx%!sq$VO1S1WO1S1XO2S1YO2O2f2Q!uK/9O3Q!uF$D7S1Z!wz%DQS1[f:g00EXS1\Q15!t#$!x^$]g00F;S1^O3S1_!th$FWS1`p,1SO1!ss$Q!sn$Q1[f:Q!sd,!yY+!ue,aO1S1bO1S1cO1S1dQ!s|%eO2Q1`!s[1!s%G1!s%C!v$$fO1!s$3S1gO1S1hO1S1i!sE5!sM,j!s,%kO1S1l!ubA1Q!|3%mO1S1nO1S1o!uU&p!uU$g00GaS1qg00H>S1rp,1SQ1TQ!x3,!vC&sO2S1tO2S1uQ1kO2S1vO1S1w!tM>!tB$x!t=&y!vl&q!t0%!wP2!sQ$zO1S1{O1S1|O1S1}O1S1~O2S20O1S2!xCE4O1S22O1S23O1S24!tH%25!tH'Q1rQ20Q!u<$26!u<$O1S27!v`DaO1S28O1S29O1S2:!t#&;!uI6!tI%<O1S2=!t,%>!t,;U!sm&?!wO'H[S2@!#3#%!z32VO1S2AO1S2BO1S2C!wZ$2DO2S2EO1S2F!u:>1Q!v3%GO1S2H!tC&I!wU@!s++!{5+!vz$JO1S2KO1S2L!tO%M!zV02NO2S2OO1S2P!vr@!so%QO1S2R!t^&S!t^=!tg-!tF'T!tF1UO2S2!vA$WO3!tC9zO1S2X!t;&Y!y$0V!y$&Z!y$+[O3O2!s$1g00I8S2\Q1>!s%$Ig00IRS2]g00J`S2^p,3RNGg00L;S2_p,2fxf<!tO$<!uE71!w$4!s%%|!uL,`O1S2aO!~\2O1S2b!u>&cf:g00MBS2dO5Q!tD'0!tD7!xC/1Q2!{8$e!t$5f!t$&gf:Q2dO5O4!x5$!#7O,0O3S2h!xK00!w-,2JO1!si&iO2S2j!{@%N\S2kf9!t4$3!sb;11!#8&$2l!sj+m!wo$!#;Z&O1O3S2nQ16Q15O1S2oQ1Zg00P?S2pg00P_S2qf0g00QlS2rQ2oQ2iQ!s/%!t4,b!t+&!s?&2mg00RLS2sQ2oO1O3O3O3S2t!xa$RlS2uO3S2v!u$,2f1O2S2wQ1[f>f1O2O3!#?%$i201rpB1120!yL'i211RpB0121O2f0!sk,<Q1_!uR&!#:N5=Q!#9s$l!s>5pO2Q!#6s3=Q1yO2Q!#5y3=Q25O2Q!#583=Q2;O2Q!#4I3=Q2?O2Q!#3T3=Q2IO2Q!~44=Q!}n$!}+1=Q!|n$!|S7!sc0>!u[:>!u[:>!u[:>!u[:>!u[:>!u[:>!u[:>!u[7>!u[;Q!#3%,Q2]Q!~w'!}T+@Q2cf>Q!}h22g!s:&!}#%!|o/!|R$Q2kf=!|M,2n!zy$!zT'!zK%B!zW%x!zN'!zI1!zD7@!wI$S2y!wL$S2z!uo0A!wO:A!wO:A!wO:A!wO:A!wO:A!wO:A!wO7A!wO<!sa/B!uA:B!uA:B!uA:B!uA:B!uA:B!uA:B!uA7B!uA9!yhDDQ2cfB!yh6B!yhCA!yhBF!#55-!yeED!w+:E!w+:E!w+:E!w+:E!w+:E!w+:E!w+7E!w+:!s_/F!u#:F!u#:F!u#:F!u#:F!u#:F!u#7F!u#7!y'DHQ2cfF!y'6F!y'CE!y'BJ!y'QH!vj:I!vj:I!vj:I!vj:I!vj:I!vj7I!vj8!s]/J!te:J!te:J!te:J!te:J!te7J!te5!xODLQ2cfJ!xO6J!xOCI!xOBN!xOQL!vP:M!vP:M!vP:M!vP:M!vP7M!vP6!s[/N!tK:N!tK:N!tK:N!tK7N!tK3!wsDPQ2cfN!ws6N!wsCM!wsBR!wsQP!v6:Q!v6:Q!v6:Q!v67Q!v64!sY/R!t1:R!t1:R!t17R!t11!w?DTQ2cfR!w?6R!w?CQ!w?BV!w?QT!ut:U!ut:U!ut7U!ut2!sW/V!so:V!so7V!so/!vcDXQ2cfV!vc6V!vcCU!vcBZ!vcQX!uZ:Y!uZ7Y!uZ0!sU/Z!sU7Z!sU,!v/D\Q2cfZ!v/6Z!v/CY!v/B^!v/Q\!u@7]!u@,g00SLS2{!sC,^!#Q/?^!#NR+S2|!sA3!#Cc&S2}!sA3!#=y&S2~!sA2!#8k'S30!sA3!u2'S31!sA3!#4T&S32!sA3!uS'S33!s>0!|n'S34O2S35O2S36O2S37O2S38O2S39O2S3:O2fQQ2{Q2|Q3:fM!s1$}Q39fI!s1$~Q38fEQ2{Q30Q37fA!s1$1Q36f1!s1$2Q35f=!s1$3Q34f0f9O4!s$1!v>3!#V|$]Q1^g00SgS3;!s7%O2d!z]%!wV<!s`%dQ1^Q!s[&d!s[+l!sU;o!sU-o!sU+w!sU;x!sU-x!sU'2!t[;24!sU,24!sU+7!sU;R!sU-R!sU+W!sU;:!sU-:!sU+>!sU;X!sU-X!sU+[!{w/!u^+U!u^-U!sR+FO!#WO3f[Q!#r^G!#r#%^f]f\O<!#aL$TJS3<Q2^!#cK;!#a+5!s%+b!#_y33=!s93O1S3>!t+:!s~$3=O1S3?!s\5@!tb<!sT7Ag00UQ!up=O6S3B!v=1g00ViS3Cg00WFS3D!sV$O1!tE$7O1S3EO2S3Ff^f]O;!vM%XkS3G!w1M_f^g00ZCS3Hf]O1g00[cS3I!s2&]AS3J!s2&^_S3Kf]O1O?!yP%g00`=S3Lg00`[S3Mf]O1Q3M!tr&!yv+!sG$b;S3N!sG%N!sG-ZQ3LQ3D!s?%!uT'!#D4KbQ2cf`!#9,5`!#9,B_!wZ$!#9,<d!#9,G!zU%3>Q3@Q3AQ!x'3Q3Ff`f_!w_$Q!wZObfaQ3Hf`O1Q3I!s,%J!s,%Kf`!wF,!vZ$M!s?%!w<6Q3N!sB%!w77`!w78!tvRcfbQ3Hfa!tv%!s,$J!s,%Kfa!tv4a!tv>a!tv;a!tv5!y,DfQ2cfd!y,6d!y,Cc!y,Bh!y,I!vaNefdQ3Hfc!va%!s,$J!s,%K!t\$!va1d!va>d!va;d!va6!s{/e!s{>e!s{;e!s{3!w\DjQ2cfh!w\6h!w\Cg!w\Bl!#CjJ!uf%g!uf>h!uf;h!uf4!s]/i!s];i!s]1!vCDnQ2cfl!vC6l!vCCk!vCBp!vCONfk!uH;l!uH1g00c^!#5\Cnfmf=!#=f&diS3O!sY/fn!sR'fmO8!sK%f:S3PQ2^!sB%fm!up$g00gJS3QfmO1!s5%hgS3R!sM'p!sM,j6S3S!tY+fn!v7$g00kCS3T!sz%g00lMS3U!vR%3Tfng00m[S3Vp,1pO1Q3FO3!$/^$nnS3W!vl$A!sw&0O1g00oGS3XQ1@O1S3YO3O1S3ZQ!sP'!w8$1Q!s?%!#u#&21x!wB$!#AU1!tP$!v21o!v2+n!v2$Q!v,%!s=$fn!xw%3Qfn!v$$Q!u{%o!sV&!sC%!uv-o!u[+!sf$Q!ul-oQ!ug3Q!u;/q!u;4!u65!{<DsQ2cfq!{<6q!{<Cp!{<Bu!#77H!vy1q!vy+p!vy/r!vy$q!vy+q!vy/r!sV$q!vy5r!vh+r!vy3r!vyAt!vyG!tl+s!tl$r!tl+r!tl/s!tl$r!tl5s!t[+s!tl3s!tlAu!tlD!xeDwQ2cfu!xe6u!xeCt!xeBy!xeI!vW$u!vW$t!vW+u!vW/v!vW$u!vW5v!vF+v!vW3v!vWAx!vWE!tW%v!tW/w!tW$v!tW5w!tF+w!tW3w!tWAy!tWB!x-D{Q2cfy!x-6y!x-Cx!x-B}!x-IQfx!vB/z!vB$y!vB5z!v1+z!vB3z!vBA|!vBC!tK+{!tK$z!tK5{!t:+{!tK3{!tKA}!tK@!weCp+01@Q2cf}!wh6}!whC|!whAp+01B!wkI!v<$}!v<$|!v<5~!v'+~!v<3~!v<@p+01A!v?A!t91!v-$!t''!s3$!t?2!vO%!tBCB!tB>!wYGDQ2c!sn$!w\5!s=,!w_=!um$!wbE!$#/H!v<2B!v$/C!v<6C!v<DE!v<?!sn+D!t&6D!t&DF!t&<!w>GH!w>&F!w>9F!w>FE!w>E!#}BH!uh%F!u|6G!u|DI!u|=!sl+H!slDJ!sl:!vhGL!vh&J!vh9J!vhFI!vhEN!vhNJ!ufDM!uf:fV!#T<N!sp$!uy%3Hp+01KO1Q3I!s0+J!s0+K!s0&O?!#Jv$oiS3[Q2^!sh$g0112S3\!u%&1MQ13O1g012@S3]g012_S3^!s8$3>S3_Q3!t>'L!$U&$14VS3`!s=2O7!xo$!t4/5nS3a!t4'UQ3]!s%$^!#bL$bQ!t$&I!si+Q!s{&I!s{?7:S3c!s{-!sn+J!sn4J!sn1g018FS3d!ss-9WS3e!ss%!w8&1S!v\&LO1O6!s\%:cS3f!s\'!sN$!sJ-4!sJ%<2S3g!sG83!sG%=US3h!xYPN!su$!sp-<g01?1S3i!sT$!wC,!vP,!uj,!s]-5!zw'!#8rJQ!|p&O!|p9O!|pFN!|pES!|pI!xj'OQ!zp3!yd'Q!za/N!xo/!s8,!y_2PQ!zW0!zJ1O!zJ4O!si9!zE=O!zE4!si/d!si,!z;:O!z;&Q!z6+P!ym/O!z6&Q!z1%!sB4!#7x$!z+QQ!t`&!sk+<Q!z#1O!z#+O!z#+O!z#+O!z#4!vK/Q!w6?P!w64P!w66Q!w6?P!w64P!w66Q!w6<P!w64Q!vr/P!w61!sB4!w6WR!t`&!sk+!w63P!w6+P!w6+P!w6+P!w61!~5GU!~5&S!~59S!~5FR!~5EW!~5QS!y0?R!y04R!y06T!y0?S!y04S!y06T!y0<S!y04T!xl/S!y01!sB4!y0WU!t`&!sk+!y03S!y0+S!y0+S!y0+S!y02!vI/U!vI?T!vI4T!vI6U!vI<T!vI4U!v,/T!vI1!sB4!vIWV!t`&!sk+!vI3T!vI+T!vI+T!vI+T!vI/!|QGY!|Q&W!|Q9W!|QFV!|QE[!|QQW!xC?V!xC4V!xC6X!xC<W!xC4X!x#/W!xC1!sB4!xCWY!t`&!sk+!xC3W!xC+W!xC+W!xC+W!xC0!u\/Y!u\<X!u\4Y!u@/X!u\1!sB4!u\WZ!t`&!sk+!u\3X!u\+X!u\+X!u\+X!u\,!zwG]!zw&[!zw9[!zwFZ!zwE_!zwI!wV'[!wV<Z!wV4\!w:/[!wV1!sB4!wVW]!sp$!sk-!wV3[!wV+[!wV+[!wV+[!wV-!u-/]!tj/\!u-1!sB4!u-W!t4%!sk-!u-3\!u-+\!u-+\!u-+\!u-'!y\Ga!y\&_!y\9_!y\F^!y\Ec!y\I!w$'_!vd/^!w$1`!sB/_!w$Za!sp$!sk-!w$3_!w$+_!w$+_!w$+_!w$+!te+a!te/`!teZb!sp$!sk-!te3`!te+`!te+`!te+`!te%!xeGe!xe&c!xe9c!xeFb!xeEg!xeI!tA%!v_/b!v_Zep+01d!sk&c!v_6c!v_+c!v_+c!v_+c!v_&!tGUf!vs%!sm%d!tG6d!tG+d!tG+d!tG+dO1O5!w~Gi!w~&g!w~9g!w~Ff!w~Ek!w~I!vAQh!to%!ug%f!vA$1Ig01@JS3j!sG$O1Q1I!sz&!s6+Q3Sg01AhS3k!t1@!t#&gO1O8!vH$!si%!y\%T!s3$Q!%&9'DO2S3lQ1DO!#`i6j!#ls@!xG1h!xG+h!xG+h!xG+h!xGKm!xG&k!xG9k!xGFj!xGEo!xGE!sB%f0Q!w[%j!w[2k!w['Q!wVIj!wV'l!sd%!wV-kQ!wI=m!#q>B!t`,l!t`Rk!t`'m!sd%!t`-l!t`>n!#nF>!y%1l!y%+l!y%+l!y%+l!y%J21!y%&o!y%9o!y%Fn!y%D23!y%M!w:,n!w:Rn!w:&20!u0$!w:/o!w:=21!#rZB!tNKo!tN'1!tS$!tN-20!tN>2!#p$<!x`020!x`'!s0%J!s0+K!s0&!x`I5!x`%23!x`8!s=&!x`@22!x`E7!~cO!w$J21!w$'3!tT%!w$-3!w$>5!#t&D24!sf>6!#s|:!wf14!wf+4!wf+4!wf+4!wfK9!wf&7!wf97!wfF6!wfE;!wfO!v@$6!v@>9!v@I7!v@+7!v@+7!v@+7O1O5g01CA!#>1B!%KA'ra!#>>-,2HHO<!v1$!%JQ$D!sD$O2Q1J!sN&!%D_'fO1S3mO2S3nO2S3oO2S3p!sa-Kp,1SO2S3q!s5$!%>,81Q!%=x13rO2S3sQ!s{%tO2S3u!s{'SQ1K!#nJ'O2S3v!t$%!#n^+3CQ1U!$HR,2S3wO2!ss$O2S3x!tm/!#d,'!uT$!sm$!#d>&!s[0y!s[1c!s[3c!tJ1N!tJ-z!sm-{!sm1V!sm3!#zf,!s[,|!s[1e!uq,}!s^'!s:&!vx1PO1S3~O1S40!vt$41!s{&S42O2S43!s~/g01DcS44!y6$!ta-!s8+Q1qg01EoS45g01FOS46Q3Lg01FoQ3K!uf'1O2S47O1S48g01HP!sA39O2S4:!uQ'4;!tN/J3S4<!tN-S!tN$!s8'!#_=$g01K>!s{3=O2S4>!s{+?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!#4b%pQ4F!#3SF>!#3S%<!#3S8<!#3SE;!#3SD@!#IAH!u'$1IQ3uQ4E!u4GB!u4&@!u49@!u4F?!u4ED!u4I!u'$1IQ3xQ4D!u4GF!u4&D!u49D!u4FC!u4EH!u4I!u'$1IQ3yQ4C!u4GJ!u4&H!u49H!u4FG!u4EL!u4I!u'$1IQ3{Q4B!u4GN!u4&L!u49L!u4FK!u4EP!u4I!u'$1IQ3|Q4A!u4GR!u4&P!u49P!u4FO!u4ET!u4I!u'$1IQ43Q4@!u4GV!u4&T!u49T!u4FS!u4EX!u4H!u'%1IQ4;Q4?!u4GZ!u4&X!u49X!u4FW!u4E\!u4I;Q4?g01L]!#AHdJQ1KQ1E!#;f%EQ1DO2O2g01N8!t'i!%R\'2S4GQ1J!s6'Q1M!%Z5$4HO2S4I!tC$OW!tC]A!tC'g01Q4S4JQ3l!#Cj71Q2KO1S4!s'$LO2S4M!uj&RN!tMU!$u^<2lO1S4N!#D6+!s$%S4O!u$,S4P!#\x$T1S4Q!#[k'4OO2S4R!s-&S!zh$Qp,1Sg01UIS4TO2S4U!s=%!#DW,wO2S4V!s='!#D#-S4W!s='!#Ca'zO2S4X!s='!#C1-S4Y!s='!#Bh%g01VSS4ZO2S4[Q4Q!#A~,!#A:$\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4c!sz$SQ4b!}#Gb!}#&`!}#9`!}#F_!}#E!$thH!u'%1IQ4UQ4a!u4Gf!u4&d!u49d!u4Fc!u4E!$poH!u'%1IQ4VQ4`!u4Gj!u4&h!u49h!u4Fg!u4E!$nGH!u'%1IQ4WQ4_!u4Gn!u4&l!u49l!u4Fk!u4D30!u4I!u'$1IQ4XQ4^!u4F32!u4%30!u48!s=&!u4Ao!u4E4!u4I!u'$1IQ4YQ4]!u4G6!u4&4!u494!u4E33!u4E8!u4I!u'$1IQ4[Q4\!u4G:!u4&8!u498!u4F7!u4E<!u4I[Q4\!sx$Q!%|w<!#9A$+03:!$rh%1WaS4dp+03;O!$rS$1Y?S4eQ2^!s;$p,1SQ4T!u:%!s=,!#9:/!sB4a!sB>!#9D,!sB4!#9I,!sB4!#U8&4Z!sB%3LQ3LQ1J!#9O+f1O2S4f!#Tf$!%i,%4gQ4:O2S4h!#Y/$f2O2S4ig01ZSS4j!t,&@f4f3O4!w#%S4k!w0+000i234len'!w>$3i242P!s2%4!vL%[fS4l!tu+!#qk'EO2S4mQ2@!w9%O2S4!$s?$g01]=S4o!w9,!uA-<!uA0p!s:$gQ4>O2S4qQ!tg1!t_%!tY/^`S4r!we5!yr$!s?+!$U@0!s?,!#=6/3!#\U%!#VX$s!sK&<!#W3,4=!zO'!zI'!s$5!|PG?!|P&=!|P9=!|PF<!|PEA!|PI!{n$=!w[%!z:+>!{i9>!{i>>!{i>>!{i>>!{i>>!{i;4fQ4hQ4iQ!{5+C!{51t!yL>Q!zz+>Q4mQ!zb&Q!z]%>!z]/4pQ4qQ!ssBr!v853!s?0!z<9>!z<3!z1+?!z1S!vQ/?!x$9?!x$>?!x$>?!x$>?!x$>?!x$MD!x$1u!x$H?!x$5?!x$6u!x$E?!x$;?!x$;?!x$<@!x$P!#31FC!#31%A!#318A!#31E@!#31DE!#31H!xK'A!yz9B!yz>B!yz>B!yz>B!yz>B!yzMG!yz1v!yzHB!yz5B!yz6v!yzEB!yz;B!yz;B!yz<C!yzQ!vO/C!wg>C!wg>C!wg>C!wg>C!wgMH!wg1w!wgHC!wg5C!wg6w!wgEC!wg;C!wg;C!wg<D!wgN!~aGG!~a&E!~a9E!~aFD!~aEI!~aQE!ya>F!ya>F!ya>F!ya>F!yaMK!ya1x!yaHF!ya5F!ya6x!yaEF!ya;F!ya;F!ya<G!yaO!vM/G!wI>G!wI>G!wI>G!wIML!wI1y!wIHG!wI5G!wI6y!wIEG!wI;G!wI;G!wI<H!wIL!~&GK!~&&I!~&9I!~&FH!~&EM!~&QI!yC>J!yC>J!yC>J!yCMO!yC1z!yCHJ!yC5J!yC6z!yCEJ!yC;J!yC;J!yC<K!yCM!vK/K!w'>K!w'>K!w'MP!w'1{!w'HK!w'5K!w'6{!w'EK!w';K!w';K!w'<L!w'J!}FGO!}F&M!}F9M!}FFL!}FEQ!}FQM!x}>N!x}>N!x}MS!x}1|!x}HN!x}5N!x}6|!x}EN!x};N!x};N!x}<O!x}K!vI/O!ve>O!veMT!ve1}!veHO!ve5O!ve6}!veEO!ve;O!ve;O!ve<P!veH!|bGS!|b&Q!|b9Q!|bFP!|bEU!|bQQ!x_>R!x_MW!x_1~!x_HR!x_5R!x_6~!x_ER!x_;R!x_;R!x_<S!x_I!vG/S!vGMX!vG050!vGHS!vG5S!vG5!ssB!uS&!vG:S!vG;S!vG<T!vGF!{~GW!{~&U!{~9U!{~FT!{~EY!{~QU!xAM[!xA11!xAHV!xA5V!xA61!xAEV!xA;V!xA;V!xA<W!xAFg01`;!~U'g01a\g01b7!s8'!|%$g01cP!s83de!s\-f0Q2rg01gMS52g01hWg01iaQ1<g01jGO2O1Q2sQ52O1O3!vD$g01k!x8$WO1g01m;!s2&!td%fIO3!uZ$g01nZS53!t:-obS54!%BP&!s%/bO1S55O1S56O1S57O1S58O1S59O1S5:g0219S5;O5Q!sv,Q5;Q!sA$2PS5<!$jS&!sF+XQ54Q5:Q!s\1X!s\%Q5<O!$SuF3\!{y&Z!{y9Z!{yFY!{yE!&6-H!u;+Z!uQ8[!uQ-!ua%!&w7:!uO$O5!vM0]Q1qQ2EQ41O2S5=Q5:!$7X'!sO9!$5H%cO1S5>O!s\$?Q5:!&m^1<O1O1S5@O2S5A!sp=40!sh%B!sh%Q1rQ5A!&iG$5C!&q_$5D!tW>:O1S5EO2S5F!tR/dO2S5G!s^;!sD$H!t@-G!t@&I!t@&J!s`:2=O2S5K!z<%3cQ5Eg0251!$N~15L!vXA2Q!$dJ%!sS$M!vZ4!vt$1S5NO2S5O!sr=2CO1S5PO2S5Q!sk4!$9y%!$H:$!t9&R!tfC2Q!tH%S!sV%T!s|$!sC%g!s@%U!siA;O1S5V!sd%W!w#-R!w#&X!w#&Y!sm>!~X$ZO2S5[!tN'OO1S5!zw;1!vF$]Q5:Q2!vL;!vj%^!vD:!vJ&MO1S5_!vO+1S5`O2S5a!vTD9!sV'bO2S5c!un-a!un&d!un&e!sr;]O2S5f!}|$\!~:/!u7+!|W$g!u[$pQ3Lg026SS5hQ2@Q1R!z<&Q4HO2S5i!$[r-Q!s5/n010!s#$20000S5j!%GJ0!s$3!#5~F!%'J%3!%'J83!%'JE3!%'JD3c!#5~P_Q!#4w>`Q!#4_$!#4F3`Q!#46$!#3x3`Q!#3e$!#3Y3`Q!#3N$!#383`Q5K!s?$L!s?5!~P$!~74`Q!}|%!}\4`Q!}?%!}24`Q!|r%!|\4`Q!|I%!|A4`Q!|6:`Q!|'%!{S4`Q!{6%!zx4`Q!zm7`Q!zb%!ypD!sq/a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV;a!wV8a!wVH!~FG!%1'%3!%1'83!%1'E3!%1'D3g!~FQc!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP;d!yP8d!yPI!so/e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;;e!w;8e!w;F!}cG!%6h%3!%6h83!%6hE3!%6hD3k!}cQg!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y5;h!y58h!y5G!sm/i!vx;i!vx;i!vx;i!vx;i!vx;i!vx;i!vx;i!vx;i!vx;i!vx;i!vx;i!vx8i!vxD!},G!%;N%3!%;N83!%;NE3!%;ND3o!},Qk!xr;l!xr;l!xr;l!xr;l!xr;l!xr;l!xr;l!xr;l!xr;l!xr;l!xr;l!xr8l!xrE!sk/m!v];m!v];m!v];m!v];m!v];m!v];m!v];m!v];m!v];m!v];m!v]8m!v]B!|OF4!%>t%3!%>t83!%>tE3!%>tD43!|OQo!xW:40!xW:40!xW:40!xW:40!xW:40!xW:40!xW:40!xW:40!xW:40!xW:40!xW740!xWC!si/1!vB;1!vB;1!vB;1!vB;1!vB;1!vB;1!vB;1!vB;1!vB;1!vB81!vB@!{qG!%B,%4!%B,84!%B,E4!%B,D47!{qP43!x<;4!x<;4!x<;4!x<;4!x<;4!x<;4!x<;4!x<;4!x<;4!x<84!x<A!sg/5!v#;5!v#;5!v#;5!v#;5!v#;5!v#;5!v#;5!v#;5!v#85!v#>!{;G!%EZ%4!%EZ84!%EZE4!%EZD4;!{;Q7!wy;8!wy;8!wy;8!wy;8!wy;8!wy;8!wy;8!wy;8!wy88!wy?!se/9!ud;9!ud;9!ud;9!ud;9!ud;9!ud;9!ud;9!ud89!ud<!z]G=!z]&;!z]9;!z]F:!z]E?!z]Q;!w^;<!w^;<!w^;<!w^;<!w^;<!w^;<!w^;<!w^8<!w^=!sc/=!uI;=!uI;=!uI;=!uI;=!uI;=!uI;=!uI8=!uI:!z#GA!z#&?!z#9?!z#F>!z#EC!z#Q?!wC;@!wC;@!wC;@!wC;@!wC;@!wC;@!wC8@!wC;!sa/A!u-;A!u-;A!u-;A!u-;A!u-;A!u-8A!u-8!yIGE!yI&C!yI9C!yIFB!yIEG!yIQC!w$;D!w$;D!w$;D!w$;D!w$;D!w$8D!w$9!s_/E!tk;E!tk;E!tk;E!tk;E!tk8E!tk6!xkGI!xk&G!xk9G!xkFF!xkEK!xkQG!ve;H!ve;H!ve;H!ve;H!ve8H!ve7!s]/I!tP;I!tP;I!tP;I!tP8I!tP4!x5GM!x5&K!x59K!x5FJ!x5EO!x5QK!vJ;L!vJ;L!vJ;L!vJ8L!vJ5!s[/M!t5;M!t5;M!t58M!t52!wWG!&Up%4!&Up84!&UpE4!&UpD4S!wWQO!v/;P!v/;P!v/8P!v/3!sY/Q!sr;Q!sr8Q!sr0!vyG!&N\%4!&N\84!&N\E4!&N\D4W!vyQS!ul;T!ul8T!ul1!sW/U!sW8U!sW-!vCG!&HN%4!&HN84!&HNE4!&HND4[!vCQW!uQ8X!uQ-p+03l!t],!t4&!'S`>!sG&!'{76!sA&!'pH6!sA&!'j^6!sA%!'eP7!sA&!'Uo+!sA4!'a96!sA&!'XR'!s>2!'Sc&!vW'O!#9m,!sQ/\!u|C\!u|=\!u|=\!u|=\!u|=\!u|=\!u|=\!u|:\!u|;!{PG^!{P&\!{P9\!{PF[!{PE`!{PH!uK/^!wvC_!wv=_!wv=_!wv=_!wv=_!wv=_!wv=_!wv:_!wv<!sg2`!uY=`!uY=`!uY=`!uY=`!uY=`!uY=`!uY:`!uY9!zOG!%[e%4!%[e84!%[eE4!%[eD4d!zOTb!wS=c!wS=c!wS=c!wS=c!wS=c!wS=c!wS:c!wS:!se2d!u<=d!u<=d!u<=d!u<=d!u<=d!u<:d!u<7!ygG!%`@%4!%`@84!%`@E4!%`@D4h!ygTf!w6=g!w6=g!w6=g!w6=g!w6=g!w6:g!w68!sc2h!tw=h!tw=h!tw=h!tw=h!tw:h!tw5!y,G!%d9%4!%d984!%d9E4!%d9D4l!y,Tj!vq=k!vq=k!vq=k!vq=k!vq:k!vq6!sa2l!tZ=l!tZ=l!tZ=l!tZ:l!tZ3!xKG!%gP%4!%gP84!%gPE4!%gPD50!xKTn!vT=o!vT=o!vT=o!vT:o!vT4!s_150!t=<50!t=<50!t=950!t=1!wiF5!%j,%5!%j,85!%j,E4!%j,D54!wiS52!v7=3!v7=3!v7:3!v72!s]24!sx=4!sx:4!sx/!w/G!%l$%5!%l$85!%l$E5!%l$D58!w/T6!ur=7!ur:7!ur0!s[28!s[:8!s[,!vMG!%mA%5!%mA85!%mAE5!%mAD5<!vMT:!uU:;!uU,g027!&Rn&!&$wL!&$D'HO<g028K!s\'O2g029d!s5'f0O!%h=%p,1S!sC$;>!sC+!uf$Z!$i7$<XS5k!$kS$]O2S5lQ1K!tl$=8!sV+2!ss'!$~K'!sx$>U!sH+3!sx'Q5k!$~p+!sx%m!sx'@2!sV+4!sx,V!sx-AM!sH+5O3Q3vg02B!&K+$p,3HW!&AX%1!+mH'2Q5VO1O1S5nO!'iX-2Q1J!s5,Q!&+N75!$r^&1S5o!s,%!tV$!tX$D>!tD;3O!'g3-2Q1S!s5,!&-^%!$pG$q!sq&ESS5r!xX^Q3^!':4&g02G1S5sg02G\S5t!sA-!tX%1K!tr'O2S5ug02H4S5vg02HYS5w!wg$tQ45Q1Sg02I8S5xQ3^Q1Kg02IZS5yQ3LQ1KO2S5z!';Q'!ul'!sD&!t-,{!zC$J4Q47O1S5|!&47%48O2S5}g02JYS5~!$t#'60!sG&5R!wg%1K!s?&1!s?'XO2!|u+000S62g02KJS63!yl264Q!&K/%K!s7&5!sj'mO2S66!sm17Q63!{K,68Q3qQ!sX,lO2S69!sX1:g02L;S6;Q1UQ1sO2S6<!w$'UO2S6=!tL's!wA,!uC$>!si'?!s/'@!sQ'!s_$Ag02LcS6Bg02M?S6C!t0%f1O3pB0000i252HapB0125S6DQ6AQ6BQ6!&T'-5S6EQ!tj%3!uf$FQ!t_+3m!t_+3n!vn'S6G!s/'H!sw'!&O|$m!tG,!tA'I!sH&!sv&n!w[-!sF$JQ5~!+i%'6K!sN&2VO2Q!x9+2Z!x93LQ5!'X^$!s]%M!wJ$!sU'1u!sU3NQ5~!$wb'6O!wr'aO2S6P!s_,5d!s_3Q!v7&4LO2S6R!v7,4L!v7+4M!v7,S!s/'T!v704L!v75U!v70!sk,!v7'V!u&$!%%q%6W!tq'A!v7/5C!u#3X!s\$!%%5%6Y!sN'GO2S6Z!s_-I!s_3[!u`&5ZO2S6\!u`,5Z!u`+5q!u`,]!s/'^!u`05Z!u`5_!u`0!sk,!u`'`!tI&1XO2S6a!tI,1X!{u,Y!tI,b!s/'c!tI01X!tI5d!tI0!sk,!tI'e!z<$!+vA%6f!z-'0!z<06!vJ3gf2Q5yg02McS6hg02NIS6iQ!}L&O2Q6=eS6jO1S6kQ6bf5Q!s3%lQ6]f:!s3&mQ6Sf@!s3&nQ6GfC!s3&oQ6?Q2sg02NjS6pO1g02OVS6qQ!s3&P6S6rQ3L!s3%TS6s!s3'Q2S6tg02QVS6u!s;'RAS6vg02R`S6wQ6wg02S@S6xg02S`S6y!#=S$TKS6z!#7Y'6{g02TnS6|Q!s<&!#7Q'6}O4g02UUS6~O7g02V5Q!t;&Q6xO2S70g02VWf0!vE$Q2pg02WIS71O2S72Q1Z!s9&if0f2O2Q71O3dg02XU!tM%f1O3O4S73i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5uf0i297__arith!s<$9i2:8__sat144!s8$:i2;!s8'2!s8$;i2<!s8&37!s8$<i2=!s8'3!s8$=i2>!s8'1!s8$>i2?!s8&29!s8$?i2@!sJ'0!s8$@!sP'A!s>'!t@%A!sz'B!s>'!tj%Bi2C!s8'5!s8$Ci2D!s8'6!s8$D!tp'E!s>'8!s8$Ei2F!s8'!t^%Fi2G!u`'!t^%Gi2H!s8'!u<%H!s+$;i2I!s>'!uf%I!s+$:i2J!s>'!t^%Ji2K!s8'!t^%Ki2L!s8'!v\%Li2M4cstr!s4$MO4Q5sQ5t!'Rn+]Q5:O1S74!~>&!#>S%1!yT$5Q5vQ!#?F0Q5x!#?$4{Q74Q1x!#?1&!sb$6O<Q5|Q5}Q60Q62Q64Q67Q68Q6:Q6<Q6@Q6DQ6EQ6FQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6QQ6RQ6TQ6UQ6VQ6WQ6XQ6YQ6[Q6\Q6^Q6_Q6`Q6aQ6cQ6dQ6eQ6fQ6gQ!~J$Q!~C$Q!~<$Q!~5$Q!~-'!}t$Q!}|&Q!}w&Q!}r&Q6t!|S,vQ!}^$Q6xQ!}T$Q6}Q!}?,!u_$7O4Q6~O7Q70Q7!wx%!wT%!wH%8Q75f!xa%!xy%:!xU%!s+$<!s+$=!s+$>!s+$?!s+$@!s8-A!sJ-B!s+$C!s+$D!sh-E!s+$F!s+$G!s+$!yc&!s+$!yW&!s+$J!s+$K!s+$L!s+$MO4O@g02Y4S78g02ZAS79g02Z]S7:!%H>$O2S7;Q3^g02[=Q4O!#Fi$2sp!#Fn0O6S7<g02\VS7=!%Hx%1KQ1KO4S7>O4S7?Q79Q7;!yX+7<Q!s?%@O2Q!#Guc58!{D'^Q58!#Ga/aO1S7AO2S7B!{::^Q1KQ5zQ58Q7A!{0&!sX%C!{0~!{0~!{0D{!{0,!u_%D!{0DB!{0~!{0h!xo&58Q!#5$&7A!}^&E!xg9!x^%7C!#4q%!#4f~!#4f~!#4fB7DQ6|Q!#4[EE!xQ~!xQhS7FO@Q78Q!#3T'58!#3O+G!#3Od!#4J%!#3T+!s7+!#;j0!|C%H!#;jK!z$'!#;_~!#;_~!#;_F!#3JEH!#3J~!#3Jg!yw+@Q7GO2g02]6S7IQ1IQ!'#B$3s!,<~$2S7J!#\2%4J!#_y$S7K!sH&4MO2S7LO2S7M!sa&!s4%Np+02RQ7J!xuU!xc/!y%5!xuWf=!#LY$7O!x|2p-0p-0Q3L!y,3g02]PS7PQ3Lf1O2S7QQ!#Ld+]nS7R!y<7g02^RS7S!sB:_6S7T!sB7f3O6S7U!z:@g02_ZS7V!s1%`=S7WQ3LQ13O2S7X!#;%%3rO2S7YO3S7Zg02``S7[!#CN&kO2S7\!zx&O7Q3XQ6wO1Q!uA9Q!u<9!#<\C7[Q7X!t3&S7]Q!ug:4O6!tQ/!t:97]!#8=AZQ7[g02aGS7^!tN$!u`%UO2S7_Q10Q4KO1O3S7`!t`+aO7O8S7bO8!}s;i2N4__x1pB012Ni2O4__p!s4%Oi2P4__p!#jZ$P!yT,1If!#Tm$qf0!wK&c!|L&!#eU&K!y^%df3!s:/!|m$e!sa&2!sa$!|b$!#V|'7f!#V@,N!s+$O!s+$Pf0Q3tQ3qp,1SfJp+03RO!#MJ$!#3{4!#3#$!#3{~!#3{Ei2Q1H!vX$Qf0O1Q7M!~z~!~zLQ!~sMQ!~d,!|DR7UQ7aO7S7g!{Z,!zA>!z9%!z1%!z%;7c!y?&S7hQ!y<C7K!y<~!y<q!y7,n21!%[u'11000!s'$Q7NQ4PQ!&r'P5!+5;%5!+5;85!+5;E5!+5;D5!+5;H!&r'S5P!u4&N!u49N!u4FM!u4E!,/1H!&r'S5T!u4&R!u49R!u4FQ!u4E!,+~H!&r'S5X!u4&V!u49V!u4FU!u4E!,'OH!&r'S5!%sL%5!%sL85!%sLE5!%sLD5!%sLH!&r'S5`!u4&^!u49^!u4F]!u4Eb!u4I!&r'R5d!u4&b!u49b!u4Fa!u4Ef!u4I[Q4\g02aj!+^Y-!tt$!#PI'+05cp+04bO9!$ZU'5dQ5aQ56Q1L!sF$!'L9$2c<!sE&ep,1Sg02dJS7ig02eZ!t'4pp,1SO6S7jQ55Q1dQ5:Q1R!sD$O1p+04cQ5yQ1?Q!#_o$5wO2S7kO1g02fhS7lQ7kQ7iQ55O3O2!sQ&!#<q$lQ3LQ!s}$O3O2O<!u+,eQ5G!t60!u+$gF!u%%+05`!#Bc'4HQ1rQ1q!uX&e!$&Q'!%ti$S7mO2!#|i$7n!#~9$7nQ1MQ28O1S7oO2!tc%3L!sm0fO1Q7mO2S7p!sc&qO2!$,=%1rQ7pQ1tO2Q7qO3!%pP%+05gO1!sk0g!sk&!sh$O2!#Ip$hjS7rQ3L!%q=$Q5!'46$hO1S7s!sq,h!sq2h!sq1S7!tL$sQ7t!%qI17u!tq$ZQ3Lf0!t2+f1Q7sO2S7v!s0$!sZ3wO3i2R1z!z/$Rg02iHS7xQ7sf0O2g02ijS7yQ1S!s8&Q1Jf0!sw$Q5h!s:&O3!s2&1O2Q2pQ!sV+2!sV%2!sV%!v`%!te$!tX$f4!tZ1!u$,4!u$&z!s0$!sL1O3f1!t,&3O2Q7x!sT+{!tG%!s6+|!x_$sf4O2S7}Q7zO3S7~Q5hf5!sH%80!t|+f6!s9&!#B~$sf6O2S8!u&'7s!u,'f8!va583!tb&f7!sk&4!yl&!xA'60!xA1!s6$!yy$85!xD'86!vA'f8Q86O3S87eS88Q87!#H96!#H3-!#HE$!#H9o5~!t{,D!t{+9!#{C$8:!#{5%89O2S8;!$&,,!uZ-F!s]+<!s]$!#{`18=!t30E!sT+>!}'%8?!t3'>O2!$/[+!t0/G!sZ+@!vd&!t01A!#JP$f4!#V@$8BQ6bf7!s3&CQ6]f?!s3&DQ6SfB!s3&EQ6GfF!s3&FQ6?!#JmX!#R]@X!#iR,!yJ$G!#RE&8H!#U5B!t$@8GQ6|!#Tv+!sr+!s[Bg02jNS8I!s`,O8!#LSBQ3LQ1S!~m'!}J%1!~G+!~^$3!wX/!#LP$f0fUfMfQO3S8!#Jb$9i2S9__sat595!#LI$Si2T!s9+!tI%Ti2U!s9+!#{I$Ui2V!s9'!#yF%Vi2W!s9+!#MC$Wi2X!s9+!#zh$Xi2Y!s9+!#|U$Yi2Z!s9+!ui%Zi2[!s9+!t@%[!sx'\!s?+!tl%\!tL']!s?+!#|Y$]i2^!s9+!uS%^i2_!u@+!#bJ$_i2`!s9+!tr%`i2a!s9+!tr%ai2b!s9+!tr%b!v#'c!s?+!ul%c!s+$Ti2d!s?+!v@%di2e!s9+!tr%e!s+$Si2f!s?'6!te%fi2g!s9+!te%g!s+$Mi2h5heq_x!s5$h!xb,8O3ei2i2H!$0#$if0O!#6R&7O2S8KQ!#5&~!#5&>8:Q8=Q8?Q!~w'Q!~p$Q!~i$Q!~b$Q!~[$Q!~T%!#h<_8GQ8IQ!~4+!#h<;!#9W'7sO3S8L!#hJ/S!x2%!xQ%!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sD-\!sV-]!s+$^!s+$_!s+$`!s+$a!s+$b!t--!yL&!s+$d!s+$!y2&!s+$!$0+$!xp&!s+$hQ8Le!xW,i2j1bn200212j00001!#UU-i2k2b!uV%k!s+$j!#\@,1Jf3!#3O$7{Q7~Q!#=3'81Q8!#;`,!#<[$84!y]~!y]q!#93@!#8tB!#78-!#74@S8MQ!#D,+f0O3!#6n$S8Nf0fUO!}u%!yo~!yor!x`&f8O3!yx-Q!#3G~!#3Gq!#>ut8G!#kk08O!#>j_7XQ7[!#4S,!#>jG!zS%!s[+!#>eIJ!#J^,1!#J-,!#J;$!#>e5Q!#>[&!y=-!zo~!zom!uF$!zp-!#5e-!#d</!s]$!#5_3!#6<;!sU/!#9,&u!#MJ+!#Bd$!s,$!#Kf2PO3e!#W;%hO1g02k5!s2$!#Ul$2O6!#NY&!sI'Q8PO3Q!#Qa$7w!sA$!#Y%D!$j-%5!$j-85!$j-?f!#XyB6!$i~E!#Qx$Q7x!yw'!#O@$!z+'J!#Eu&7vO3Q5h!#QM&!#Oi'3!sO/3!#Qg+!v4$mO1!#Oj'5!#QK5!v@F6!$h]%6!$h]8!s=&O4S8Q!#\F9!tN$3f7!tN5!v\B!$hq7S8R!v_1i2l2EH!sE$lf1Q7|!ux3f5O3g02l[S8Sg02m<S8Tg02nJS8U!#Z\%og02oVS8Vp+061g030`S8W!sl$rQ3Lp,1S!s0%Q2E!s9'!'ej%!s=%!$X~'!s5%!#XQ$n!s6,R!s6+!#6F$!-9'$!s$%g031=S8X!s0$2JS8Yg033SS8ZO4S8[O3S8\g034]S8]g035kS8^!&[_6!s%X74O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wQ5bQ5:g0379S8xg038GS8yQ8xQ8^Q!sO%zg039US8{Q5`O1O2S8|!$[i$8}Q8{Q1!tN$~O2S90O4S9!w9$8TQ8]Q8}Q1k!u^$^O1!sR$KO1O4S92!sJ%g03:cS93Q2ug03<!sI+!sQ/4!su-w!#b&%8xQ!tr&z!sQ$d!te$95!te%96Q!t]%7O4S98!sf,96!t]:9!t2041!t2$!xQ$!vD$9:O1S9;O4S9<!sP&!te25N!sY$|O4S9=!s@-zQ5`Q56Q!yF+!sq%>O1S9?O1S9@O4S9A!sr1EQ5:Q95O4S9B!sr0!us&!sr$!se%CO1S9DO4S9E!tg'3Q71g03<cS9Fg03=UQ1Ng03>cQ9D!vT&9@Q8{Q7m!$du$sO2O2S9GO2S9H!s?$sO1S9IO4S9JQ2sQ8TO1O3S9KO3S9LO3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9Ug03@1S9V!~D'!%G2'Q5ep+01L!#8|%5eQ!#EZ&Q5e!#E[$012R!#^O%5eO2Q5kQ5e!$hA%3CQ1]Q45!$Nc$9WO2S9XO2S9YO2g03AES9ZQ5eQ9Yg03AhS9[Q5aQ1]O2!+7R%3LQ1]Q1!uI$\O1S9]!tL'aQ1q!t-&!&X\%]O2S9^!tP&!s6'_!#5o+g03BIS9`!t1+!$H,%!sN$a!#hB%1KQ9_!sB%9_!#\e/g03C0S9b!se0!tj$2S9c!se$!s7$!se%J!se$K!se1WS9d!se+9\!uA&9^!uW$!sM+D=S9e!sM6_Q5a!sM'Q9^!s:&3LQ9[!#^s+5!#gt-S9fQ!vP+!sI+6!#_>&9g!vb09g!#iD&5k!s3,!t@'S9hQ9`!s>'S9iQ!vR/5k!t-,7!t-+j!sR&k!vo&k!vo0S9lQ9bQ!sL+mQ!ve/!sx/8!sx+n!sR&o!w&&o!w&0S9pQ9dQ!sL+q!v\,!#b7-9!su+r!sO&s!wH-S9tQ9eQ!sB+u!sk,!tb/:!sk+v!wo&v!sh,w!vn$!s?%S9x!sb3;!sb+y!sI&z!x6&!$me09{!x,,!s@,!wy-!sU2|O2Q5m!wz/}Q9`!sL3~!x$&66Q1SQ5m!w[1:0Q9b!sY2:1!wa1!yv$J!sa$!wD/:2Q9d!sa33!{$-|!w,/:4Q9e!sT35!w3-m!$w~+!sZ+6Q9|!sC'LQ9[!$pL+:7!vJ+!s;%!vE,!sK-8O2Q5l!v@-:9Q9`!sG-:!v;'9!v;$l!v;2;Q9b!sT-<!v61!'~R$!s\$!v60=Q!${J$!s\&>!u[,:8!v10?Q9e!sO-@!v+-lp,1S!sP,AQ:8!s>%Q3Lf5Q5yQ6hQ!$ga%!}|%9aeS:BO1S:C!}_+f0O2S:D!#fV$!sN%S:Ef=Q!sO%F!sO,8O2S:GQ1Sf8!sO+HfE!sO&!+@[+f@!~;$f!#kj&S:JfM!sL&K!sL,HO2S:LQ1SfH!sO+MQ5s!#3I+1qfJ!$@Y$:NO2S:OQ1SQ:NQ9YO2S:PO2S:QQ1IQ!s?+!#9Y-!vN%RO2S:SO2S:TO2S:Ug03DcS:VQ:OQ:P!s+$Tg03ELS:W!s4$OQ5yp-0Q:O!#u=$vQ!$[<%SQ3Lf!#ci$2!s4%Q3Lg03F!ub$1f0O2O1i2m1y!sJ$m!sP%S:XQ:NQ:N!#;V%:NO2Q9YQ:Sg03FPS:Y!t-&!s%/1T!t:/!s19!sJ$!x]$!$D^$3G6S:Z!td+GYS:[Q1T!tg&4O2i2n1!tc%ni2o1n!s1$oS:\Q1UQ1U!#{]&UO2S:]Q9XQ:RQ!tl83C!tlE!sJ$!tl+Q!tg'Q:[Q3C!tb,!t]%!tX'^!w}%!tX'!x-$_Q9WQ1]g03H=S:`!$QM%!s%%45Q45!tO:5w!sm&45f0O!#P:&2S:aQ5:Q1]Q:_O<OBOBS:bO<O6S:c!#\N&!#\0:!$?J:;Q1UQ!z#%d!$se+:R!#?5':S!~V,e!s/'f!$se/:R!$se3:g!$se/!sk,pB1!sF$h!wb62rQ6pg03HbS:ig03INS:j!y$%J7S:k!s1&`S:l!s1%KAS:m!$q3&:ng03K_S:oQ3LQ8_O2S:pO3S:qQ!sl$Q!s?%5:O2S:r!s:19O2S:sQ!t1$Q:n!s='5O2S:tO3S:u!-`{%:vg03LHS:wQ!ti'M4S:x!s1&]S:!xm-z!sn&3^O2S:{O3S:|!tF08`O2S:}!s:'s!tc16O2S:~Q!t'$Q!ss,!%,_&S;0O3S;1!#P\,NFS;2O2O2S;3!vl%Q:i!s{'p!t+074O2S;4!s:'!uo+sO3S;5Q:t!s{%Q!u_'Q!u1,!sR+}O3!u$18O2S;6!sN4~O3S;7Q!ty,Q!tt'8!tt&!s/+:iQ:v!tC7}!t817O2S;9!s:'~!s/'t!t3-!t5+!#c\&O3S;:!s@&!$SB'3O2S;;Q3LQ!s+5!#pP%f6Q!$Sd$!vQ$<O4f6!sG:5O2S;=O4!sI-!s?%!uc$>f6!sX'!sI$1!sl4!sY/!tg$?!t9<6O2S;@!-9:&S;A!$IeC!$U]93OPS;B!#ecT!$Qw%]O2S;CQ8IQ6{!#e9&6S;D!#esI!#Ya$JO2S;EQ8IQ!$V3%3P4S;F!wP$C!sK&1WO2S;GO3!s6'cO2S;HO3!#fW'S;I!$V$}!tC$3~O2S;J!#iF&;K!saA;JQ6|Q;C!$Wp'S;L!tqD!s=9!vpLV!tG$E!wf&5`O2S;MO3S;N!v~+Q!vy,XO3Q;JO3S;O!vf+!vc};E!vX+P!u=J7YO3S;Q!wI$!$Xi';R!$[[Cg03PW!tvU!z>'Q;S;SQ!z`,!}w$T!vs&4OO2S;UO3S;VQ;UO3!uR0!y%B!uA$;V!y%+!#ox_;H!}00S;W!x'x!%-e'2!s%O1!s%Q!%Cd$!s$_S;XO2!v}0!v\BT!ym2Y!$`wD!#31F!zz$7XQ7\O3S;Z!t,+[!t]BZQ6|Q!$aU$7_Q1<O3S;!$d4+O8!s$%S;]!s/%!#tu@i2p4__x!#Di$pi2q4__x!#]u$qi2r4__x4!s4$ri2s4__x5!s4$si2t4__x6!s4$tQ!#C+49\g03Q^S;^!#D<%;_!#O:$f3!#Q['f6O2f4!#QM,;`!#MQ+5O2S;aQ1Sf!$>L';bQ!sl'Q1qf5!#4f%c!sw,3O2f7O2S;d!#[y'1IQ;a!sz$qf5!$bn+S;eO2Q7!t<%qQ2@f5!}h&f!s-$f6!#R4$1qf6!$d/$;gQ;fO2O!$'=+1K!#n_$1JQ;XQ2@f7!sa$!s_$f7!$]d%!#OQ/7!#OQ$;h!#G_$;h!+Rc&NO2S;iO!$=D1!s+/S;j!sA8!$^]&p!s+$q!s+$!-~s$s!s+$tf0fAfUf@p!%+,&fVfFf<f[p+0!,0Z$Hp+01Op+03oO=S;!#w5$!#zA$!#y{^MO!$8m$ii2u2H!$7#$ui2v3H1!#xF$vi2w3H1!s@%wi2x2r!$7y$xi2y2q!s2%yi2z3H1!$7:$zi2{3H1!{%%{i2|3H1!{<%|!sk'}3H1!tF%}i2~2r!$+P$~i302q!s2$30i313H1!{z$31i323H1!t:$32i333H1!sM%!|B%vi342H!v'$34i352r!u2$35i362q!s2%6i372H!tp$37i382H!to$38i392H!tn$!%8_%ui3:2H!tm$3!$ag$0i3;1q!s7$;i3<2H!te%<i3=2H!td%=i3>2H!tc%!$c:$i!s+$QO3O6O8Q2\Q6q!-7+$;lQ;!&,^'?Q;lO1S;mg03R;S;n!#i^$60Q1`Q5cO1Q5:O4g03SAS;oQ;lf0O2S;p!%VO+3ScS;qf0O1Q5eO3O2i3?2bspB013?O2eQ2\Q!tA/;mQ!t411qg03T`S;rQ!#v;$2Q!#v6do!#v61o!#v68Q8XO3Q8YQ8ZO4S;sQ8wO2S;tQ5bO2!us&Q!ud,Q!u_&;rQ;sQ90O2O3!#SY$!ua%!#x[+Q8[Q91O4eS;uQ8SQ8TQ8\Q92Q9Tg03UjS;v!sQ'!uX$3rQ5ap+02^!$Kz~!$KzEA!#eW&;w!$Kz$;x!#4I%;w!%H?-!#g\-C!sZ+y!$Kw6;z!t00B!sT+{!#Ik%!%VF&;{!$Kw189!#bC/!sv'}!$3KF!$o4s]Q7UO7S;~!#=o+]!$o4HS<!$o-+Q:Df1O2S<1Q7d!#7G3OS<2f0Q3tp,1Sp+04;O!t&%!$2'~!$2'iS<3!zz~!zz;;xQ;zQ;|Q!y+I!%;_f7Y!#DB&!$Er;!%Z'$rO2!$El~!$ElpS<4!x,7!%UK$MQ2BO1S<5O2!#`i+!s4$!#xx%TQ1U!s7$S<!%T8'S<7!#B>%!#`q-<5!#`q2!#`n/<6!#`n0!#5S~!#5S&!#4e%S<8!#47&y!#5A18>!#5/6<9Q5~!#4S&S<:Q8;!#4m0<!#4m6<;!zgGfI!$Y>$<<Q<7!#4z\g!#UBIZQ7[!#JO,0!x^$!#X`,!$}KG!tt%7h!#G:%1!#Gp$!x@2!#5?%f0!%'L&w!#59/g!z^-!|8~!|8Yi3@!$U''!#BV$@i3A!s9+!#Bu$!$~k$MS<=!#5e~!#5ei!ylB!#QpU!$GA$!#Qp';MO3S<>!#Qp&<?!sdA<>Q6|Q7Z!#W{+!$GHDI!$jy$1qf0!#OT$<@O2S<AQ1SQ<@Q7c!}9&12Nf0p,1S!$O8~!$O8pO:!#GeE!#Ee%8}O2!/Uc%!#lI'!#F;<!$8J&2O3S<B!#FC=2O4eS<C!#FC,4Q9SQ5z!s|'rQ8[!su,S<DQ<DO3!sn44!sn$E!sn-8Q9RQ!$5p-!'7W%Q5!,L<$!$5p&J!xT$!#~&$J!$5p4J!$4F%JQ9YO2Q9Z!s1%Q9[Q5GQ1]O2!$+Y+5G!$+S/!sF&S<F!sj&!s6'G!#Vo+Q9`!sn,!$1N,<G!#;D$<G!#83/Q9b!sU,!$%8,!sU%J!sU$!$%8,Q9d!sU,!$$`&<F!$%1,Q9e!sH6GQ5G!sH+<F!s:&3LQ9fQ9hQ9iQ9lQ9mQ9pQ9qQ9tQ9uQ9wQ!$0?$!$/z%{Q9}Q9~Q:0Q:1Q:2Q:3Q:4Q:5Q!$+{1:7Q:9Q::Q:;Q:<Q:=Q:>Q:?Q:@Q!$&L0Q:CQ:EQ:FQ:HQ:IQ:JQ:KQ!$$\$:QQ:UQ!#yU[:dQ:fQ:gQ!#x><Q!#tY+!#rT&!#tE';5!s/'9Q:|!#r3,S<H!s[&<HQ!#r32Q!#osD!#m@D!#ko~!#ko61dO2S<IO3S<JQ8IQ!#kV6!#a/H!#a#$!#`w$!#`o$!#`g$!#`_;;`Q!#_f31dO2Q!#_R,!#]9ZQ!#\bt!s+$u!s+$v!s+$w!s+$!$k`$y!s+$z!s+${!s+$|!sJ-}!s+$~pB2!%m\%!%n-$!%mP$!#[]&!s2$!#Zg$5!s+$!#[,$!#[?%!s+$!#[9%!s2$!#[3%!s2$;!s+$<!s+$=!s+$!#Zt9!#8j?5H!#Wj<5J!#Wb0!#9^Ft!x<$!#XfC7!#XfA8O4eS<K!#8Y,9Q9QQ!#Xa5G!#Xa$<3Q<4Q!#B/~!#B/~!#B/p!~8%L!#B/'M!#B/AL!#B/`!#3T$NO2S<OQ1SQ<N!#B/~!#B/~!#B/S96!#B/;!#Ah?9!{E$P!{E-<Q9P!#@x/!'{--!s-++02@!#A&$!#ch'!#A/&!s7'!#A4-!{q~!{qi8MQ8!y7$!'}f%!y;~!y;qQ5k!wH+!#E&%!s6-!$B9%4GQ1S!sM0S<Q!#r%$!sA1:SO2S<RO2Q:VQ4GQ<Q!s+$RQ:WQ4GQ4G!$A`%4G!$A`A:X!yI3!#G%$!w#+!$AH%Q!$<y$!y8~!y8;!#C'-<8Q<9Q<:Q!#X>-:e!yD$bQ6m!yJ$EQ6SfE!#X8%SQ6GQ<<!$r_[!%^OZXQ!%`~'4HO2S<T!#6['U!%_VeXQ6|Q!#|l'S<VO7S<W!$rZGIQ:D!#72$!tg%X!yv%7d!$ke$!#x[$S<Y!#A|-!}#,p+03cO!#ux$!#YS-e!{p-!|H%!}2~!}2Q3@!s+$!#Y9%O4!#@vI!#@&$41!#@&E;!#@&A<O4eS<Z!#RM0OQ!#Qo/=Q9N!#7u/!'+h%!#qy$1P!#Qo&a!#7f'Q5a!#7a~!#7as3!%&Y\<>Q8IQ!#[8'!{LF!#R0$@Q<@O3!#?<~!#?<|!$dF%!#V~'a!#8u+6PQ1S!sC'S<[!}x%!s<+!#8k$\!#8k$6PQ<[!s+$\Q:WQ6PQ6P!#8k%6P!#8kC!z?%!#Xd&a!#8\~!#8\}Q!#8U~!#8U?!#iy31fO1O3S<]!#7a'^O7S<_!$7?e!|,,!#d<E!$6x/!#9+LQ7c!,u~$<`O2S<!#]Q,1qf1!#dX%bO2S<cQ1SQ<bQ!$2{1!}?+p+04>O2S<!{m%!#9B~!#9B~!#9BN5N!#9BD8|!#9BA=O4eS<e!#90,AQ9M!#90/!%[m,nO1!s0,f:!#9;%!sB,!#6%'!$-`'!#J+~!#J+z!$+3%JO1!#8,~!#8,t!wj-!$v~16O1S<fO2S<gO2S<h!#8R$!sV,<h!$ec0!s?'O2S<iQ1S!sQ0O2S<j!#8r$!sC3!tF/3EO2S<kO2S<lO2S<m!#97$<iQ<j!s+$mQ:W!s/$i!#97%<i!#97D!zF6!$a{&!u',Q<hQ<lQ!$eG^!$dZ':]Q<gQ<k!$dO_!$cv':_Q<fQ3EQ!$cfM:!}7$3E!u^&3EO2!$cV$!#;z~6!&Y~&<k!$&-/k!$&-'<l!#7-&S<n!#dg%!$%{/k!$%{@lO!$%{1!}{:!#=,7!}{+6mQ<n!#=,~!#=,F!#N\,1NO2S<o!#<}'p!#N\j!#>4/:!$%/-7!#NfQ!tq%q!#Nf0!&lS%EO2!#<N4!#5f%MO1p+06H!#Nm~!#Nm~!#NmS!#<0$zO2S<rQ5`!#<\$6!#Nx>@!#<\AAO4eS<s!#<\,BQ9L!#<\/!+;Y%!#g~%4!#Nf&GQ!#Nf+G!#Nf~!#Nf~!#NfSLQ8IQ!#go'!#NfKNQ<N!#Nf~!#Nf~!#}z%!#Nf'G!#Nf,ZQ1S!sC'S<t!#Nf%!s<'!#Nf$u!#Nf%ZQ<t!s+$uQ:WQ6ZQ6Z!#Nf&Z!#NfEG!s%$!#Nf$G!#Nf~!#Nf~!#Nfc!#M_h!#oo+v!#ooF!#MbQ!#ML3!#ou$wO2S<xQ1SQ<w!#ML5Q!#M?~!#M?~!#M?VE!#_[E5!#7aABO4eS<y!#7a,EQ9K!#7a/!&$$,nO1!s0,f9!#M?&R!#M?4R!#M?~!#M?~Nf0!%z_%!#M?~!#M?x!wN+!#6e&!s8/!#Ly0R!#Ly,zQ1S!sc2S<{!#Ly%!sC2!#74$|!#Lc%zQ<{!s+$|Q:W!s/$z!#Lc&z!#LcE!yj5!#Lc&!tm,!#_1~!#_1~!#_1x!#7>@!#Hy$QO2S<}Q!%dc/<~!#H[SWO1O3S=0!si'=1!#Ij,!#pTK1JQ1Qf0O2S=2!%<O%YO2S=3O2Q!#pL2!}-&!#H_%G!#H_~!#H_~!#H_R<r!$1RHD!#7qAEO4eS=4!#7q,!%R`'!%L|-!|u$7mO2S=5!$SC$=6!%Pg,t!%Pg$=7O1S=!%wR&!sb+o!sb+9!$Bm&tQ1rQ=!&/M$!$Bj$!s3+!$90&S=:Q9`!s>'S=;Q6>!#4:+5kQ8!tX'<!#T6$=!&/e0S==Q9b!sL,>Q1S!tx&2S=!0+r$!s7$!%Jn-1!ty+@!s]&A!$CN$=A!%E`0=BQ9dQ!sL+CQ=7!um'!$dX,2!su+D!&:j$!%Ey,=EQ9eQ!s?&S=F!sh,!t_/3!sh+!'2^$Q=!$D6'S=H!vd$!'2w%=I!sb34!sb&!sF&JQ!%M0$!&6''5!--r$Q;iO2S=K!x>,;i!x>&LO1!s9&!s[+6O1f2O2S=M!x:&;i!tT$M!#B7%!x:$!s3'!ty,N!x:$!s>%S=O!#Y-%!s4%P!xE0!t8+7O1f3O2S=Q!sN&!%>Y%=R!#CJ/S=SQ9bQ!sL+TQ1S!u8&!$vg$!s4$!t#/8O1f4O2S=U!sY&V!xR&V!xR2W!xR$!sL'XQ=!#@8'r!st,9O1f5O2S=Y!sN$!xQ0Z!xQ$!s?%S=[!sg,!t]/:O1f6O2S=\!sg%=\!sg,]!vz$!s?%S=^!sa3;O1f7!x0+!%Wi3<!yS+`!$LW$=a!%Wl5=!sL+bQ!$MD-=b!s[&c!xD&!s6'd!xG/e!xG$!sA'f!%Wr;>!t4+!%XF%=!${7%=h!$Mg/S=i!x=$!sL'j!%Wr;?!sx+!%X\$S=!%PD%=!%PD1=m!x6$!sL'n!%Wr8@!su+o!$N<$!x7/p!x7$!s?%S=q!%Wo/;w!sV%;w!sV,rQ1r!s?'S=s!sP'!$oh%=tQ!$NO~!$NO-fM!%R//!}Z&=PeO1S=uQ1IQ!%PZ&!sA%S=vfU!%Rb0!#7I$6>eS=wO1S=x!xO+fP!x1$fP!sK&S=y!#BK&!#B?-!#B9:;!%$u'=z!'>_,N!to$!vh'!,f[%S=|!'>W0N!%Ip3=}!#e'/;i!#e'0S=~!#C6:!&ao$!&au+!s%;!%FW2!%DI'!%I_&;6Q;9!$Pb%!sM,!%Gm$!#Ez$!1+p$!%4yO2!sVQ5pO1!s$d2S>0Q:{!%H5+!u:5!s%M2!sV~11Q!1?,>!s$j2S>1Q:p!v,2>1Q;4!s:30!xp$!vO42!s%~!s%Y!y>=S>2!s1,3!sL;!s$KS>4!s,%5O2S>6Q:~!%&n,:iQ:{g03WFS>7g03X2S>8!vR$1!-xY$>9g03XSS>:!vn$l!vn&>4O1S>;O2S><Q13!s?,1gO1O2O4!}70!%RQ$dO2S>=!s:'!%Sw08cO2S>>!x;,p!xI$O!%Q?0{!xY16Q;0!sX,!sw2bO2S>?O3S>@!$]3+!~{'!%P0+!#3S5!so';4O3S>A!s[&!tU=1!tU0!%TY$!tL$B!ti4rO3Q:s!tR2!'ml'!%Qd'!$^N+!%QP;9!s65@O4S>CO4f2!sX;<O4S>D!sb6!%Ph$8O2S>E!%Pf$f1!tEJ!sa%7O2S>FO4S>GO4f3!sb;=O4S>H!sl<9O2S>I!0dM'!#Stv!%KT$!&Q:'>J!&~;:;O6S>K!'#iE!$b'f!%R7%!1R<%2S>!#Un&7mO2O3S>M!%O%6!%6t$!vS$NO3Q;G!%Rq->O!%J/Y!v-:<O6S>PQ<V!v1]!%VjU;\!%V_1!vtI!%O$-11!vt+QQ;JO3!vi4\!vi'AO2S>RO3Q7X!vi0S!viZ!zIF!tH%>!x3$T!$:CG>T!#[<3!1SG&O3S>U!#kw'S>V!wp~!wp3>U!%[Q2>W!wsI!{C5>U!wo%>T!wM0X!uEC!y&F>QQ>NO3S>YQ6|!&D@5!t$W!y~+28O1S>ZO2Q8IQ>Y!t&J!ySW!#aa$>Q!#z+'!}k9=!'400!~fg>O6!x=BLQ7[Q!$,M+>[!tQ-8H!%R'&!s$/!$o}^i3B4__x7pB013Bi3C4__x!s`$3Ci3D4__x9!s4$D!sV$!'-%%i3E4__p3!s@$Ei3F4__p4!s4$F!#KTJ1IQ:Gf9O2!$q8/3!#Q{$>\!#Tz'f5O2S>]f:!#Te+Q1If<Q1Sf2!#Ox'LQ!%S]'>^!#[;'f6!t/$!#[0&f;!%Sd0!#Op+:O2S>_Q1Sf:!#P@&=7!sy-`!tp,7!tp&!&3>'t!s}$<!s}/SQ2@f8!#=#$b!&L4-;Q2@f9!uB%!#gQ+:O2fCO2Q1IfEQ1Jf:!#Pe$>c!#QV$:!sh$!#Os'!s+Y!$t`CpB113B!s+$C!s+$D!s>$!'3&%!s8$E!s+$Ff!'u?&!#Vx$dO!'wD&R!s5&Q1Y!#Wq$1KfXO2S>dQ1SfQQ1]O2fQfYf_f!&{D%6dO1fR!s`/!sy'fXf@fWf?f^f>fefgffp+06^p+06_O!'38$9i3G7__sat2!$te$Gi3H!s7&!$tp$Hi3I!s7&!$t{$Ii3J!s7&!$u-$Ji3K!s7&!$u9$Ki3L!s7&9!s7$Li3M!s7%!$v9%Mi3N!s7&!$vD$Ni3O!s7&!$vO$Oi3P!s7&!%5{$Pi3Q!s7&!tx%Qi3R!s7&!tx%R!uH$!&P1$!$x85i3S3H!$vk%Si3T2r!t#%Ti3U2q!s2%Ui3V3H2!s3%Vi3W3H2!t^%Wi3X3H2!t|%X!sk'Y3H1!uY%!#mU$!$y?~!$y?iQ1S!#aw-!#vF$rQ!#lC%!#b$&>e!|?$eQ1S!%1f%9HO2S>f!s4'IO2S>g!#me5JO4eg03Y4S>h!#mg$O2S>iO6!s$9g03YUS>j!sj/!&Bt%1Q9UO3O4S>keQ>kg03ZbS>l!s{$U!#os';sO3S>m!s['J!s/'!&Cc'!&D>&!&Da'!&ED'!&Eg'!&Ey+!&FT&!&G%'!sJ,2!tf,!&Cg'!s$7S>nO3S>of0O4Q!uO'!tw$Q>oO4S>peQ>pQ!14\,p+063Q1_O2S>q!+X2<63!1Wn$>r!14h$>s!sG6pO2S>t!14n$>u!sG6yO2S>v!14t$>w!sG525O2S>x!14z$>y!sG6;O2S>zQ2>O3S>{!sG6?O2S>|Q2FO3S>}!sG6!yS$~Q2PO3S?0!sG6SO2S?1!163$?2!sG6YO2S?3Q2[O3S?4Q6BO2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2p+01EQ2{Q>sQ?<p+01A!s4$uQ?;f|!s1$wQ?:fx!s1$yQ?9ft!s1${Q?8fl!s1$}Q?7fgQ2{Q?0Q?6p!'@j${Q?2Q?5f!xK$!td$fhQ1^!1610O!1671!x`$Q!%]a'3!%]ad60!%]a0!s6%!%]aB?=Q8zO2!z61>r!tk&?=Q8~!sD4t!sD-!&Pm$z!+-k$8~O2S?>!sW4v!sW1!&Q@$~O1O2S??!sT4x!t,3??!t,/@!sW4z!t,62=!t,%A!sT4|!sT-w!sD4~!sr7N!sr%B!sT3?1!sT7U!sT%C!sT43!uO4C!uO/D!sW&6B!#Z5$!s$1S?EeQ?Eeg03\6Q?=!{x&r!'8#$g03]DS?FO2S?GQ!'pI$?FQ1]Q8zO4Q2rQ!s=0dQ8~!s=6oQ?>!s=6xQ??!s=524Q?@!s=6:Q?A!sk6UQ8w!sT6HQ?B!s=6RQ?C!s=6XQ?DO4Q2sQ?G!#7/8S?HO3S?IeS?JQ?IQ2{Q!'_Z%S!|e$>!~n$!#xp&!#t^&2EO2S?LQ1SQ2E!sJ&MO2S?N!sM&!$~$07AO2S?OO2S?!#za$IQ3}Q1!-E<,!si%QO2S?R!t80!$#T'O2S?SQ!$[?&61O1!#j~&:O1O1S?TO2S?UO2S?V!sh1R!sh-W!#Dl+!sh&>3O1S?XO2S?YO2S?Z!#5|%[O2S?\O2S?]O2S?^O2Q2{Q3qQ?K!$5>~!$5>9!&rGR<0Q!%cw1>O!#Aj$!$;t~!$;tk!v~~!v~h!'Z0u<^O7S?_!#bkI!'6k,!|I%!&%X'?a!%\CO1If1Q<`O2S?b!$Z3$!sv%c!#O53!%\H+!ye~!yewO4Q2{Q?NQ?^!s/$LQ?!yy~!yy~!yy`!#_Y@U!$?w/!%qG$?d!zKI!#kq%S!zW'!zT$2DO2O3S?e!#aM'!zSPQ1JQ4Of0O!/@7$?!+?C'@f1!t&$S?g!$Pj0!zb,o!-Hk&4B!#5J~!#5J~!#5J~!#5J~!#5JQ!#5:B7[Q!%#K'O7S?h!zOI?eQ6|Q!#5i'!#5fT1Jf0!/s6&?iQ1SQ?gQ>;!z/:!zi$!z2$O2S?j!z<~!z<|!#5y%PQ?]Q2{Q4GQ?O!#@t~!#@tq4I!%=10!#@x~!#@x~!#@x~!#@x~!#@xQU!'7?M!+-_-!#@gU!+Rb$f!+2X$!}t84G!yR~!yR~!}j'RQ?\Q2{Q3}Q?Q!}j~!}jt2!#Od'p+03j!#=A~!#=A~!#=A~!#=A~!#=AoV!#D&/41O2S?k!&S;$!#=W,!~S+!#KjV1!+-N%!03m'O2Q!#Kl:}!yq~!yq~!~2+VQ?[!s/$SQ?U!~2~!~2s1J!#Z<%MO1!$J}$!s5+p+06H!#=/~!#=/~!#=/~!#=/~!#=/Rp!#=/P!~L%?TO2!#=7\q!#=7&?T!#H,<!#a>'M!#~?$!yk~!yk~!~<'ZQ6B!s/$WQ?Y!z#~!z#~!z#_<~Q7!%a5/]!#UrR=2!'Ld$d!yF9S!$nh+!$+M%!$nw0!#43~!#43~!#43~!#43~!#43P!$tw/!#43LX!#43]=3!#43'X!#43=Q!y_,!yk~!yk~!yk$O4!#|Z1!#p;-g03^RS?l!#|T%4!#|Te1!#|T11!#|TGmQ8uO2S?n!$7V$?nQ>;O2!#t41?lQ?mQ8vO2S?o!sO&o!sO=9:O2S?p!sO&pQ7A!sO;>O2S?!#:8$Q?q!sx>?O2S?r!sO&r!#;Q$!sO8CO2S?!'yJ%?s!zm%2!#zX1S?teQ?teg03_\Q?m!#zK%5wQ3LO2S?uQ7=!%N>%8uQ>;O4S?vQ2rQ!s@0v!s@&w!s@39:Q7AO4S?x!s@4>!sZ&y!s@4?Q?TO4S?z!s@4CQ?XO4S?{Q2sQ?uO1S?|!#yO0}O2S?~eS@0Q?~Q1^Q6BeQ6Beg03`k!yx&5!yxf2!yx22!yxFQ?|O2S@1eS@2Q@1Q2{g03b:S@!+6r%64!to&6!tof3!to23!{iG@4Q7=g03cHS@5Q2pg03dTS@6!'Vi&PO3S@7Q2uO4S@8O4S@9Q1IQ!u7-!sh$Q!sc$Q@6!'X@%!#{z%!2~2$@:O3S@;!sk&<O4S@=!skA!'WN$!s^%>!s^&?O4S@@!tKBzQ1d!$ev01Q!/+L/@AO3S@B!sz&CO4S@D!#|y$@EO2S@F!#|o$!|d%5HO!'EM$!$z&$!#;o~!#;o95~Q!+1|%S@G!td&8<!&e_:HO!$uI%@H!%%q/!s+%S@I!sv$!'D~$S@J!sv'@O2S@K!+2I8I!sy+L!$w}/!sy'M!#=V~Q!#rzP!#Uv$?e!&5z$@N!#=@V!#ra'1qQ?g!%0b$!#r_CD!#Cs~!#Cs~!#Cso=zQ=|Q=}Q!$w?<Q5~Q!zZ&S@!,=9&@HO2S@P!{99J!z>+Q!s]&R!zA3S!s|$!'8P%@T!s|'L!+:\:K!sy+U!sZ&V!sy3W!{<66mQ={!%=04!{B]!#smI!{<+!'6F%!%y@$7[!%Lz,!{GPi!v1$!{D$5P!$J@%!{G8!#sj,!#EO0!%<5~!%<5w!#A^+!%]Q$@4!&x7$@X!~?&!v1&@X!v1,O2eg03e`S@YQ@4Q@7O2eQ2pp-0g03fkS@Z!#9m&8O3g03gHS@[!#:6,g03hRS@\!sL-S@]O4Q!sv&]O2!'t9,101eQ@9eQ2{Q@=Q@F!#9{,e!tn+5dQ@:!$O;&@!&xyU!}j%!~0;!#:-E@GQ@IQ@JQ!#8G6f>Q6jO1!#8K4!z9&!%&S%!|82!$tB4!s+&?f3!'E|+!s2<!'F:2!$s2'>!sM/O4O4S@_!#P>C!$f+U!$,n%N!$fxf!sr%!$k:'!#Wc/S@`!'AH~!$hC%9!#R?'!$f/:5!$g&];P!s|;6O6S@a!t#-;[O8O8S@b!$fMS!+ll3!s%%<cQ61Q7!'V8&@!#lC%!~z+f3O2S@df4O2S@eQ1IQ@d!'7H'K!$ea$!+tL$!#8z0!+m\4!$b0-!+mh/!#t;-,1SQ5dfCp+03lp+04@O!'4-$!#?'4!#5Z$!#?'~!#?'R!'sT%tO2S@gQ!%IX'!'sA+tQ5d!'s6+!sN$h!%>d,@iQ!'s4%!sA$j!%IA/@!%>G%@h!#FC/S@kQ!'s&%!s[$lQ!%I'-!s[%J!s[$!%>&-@mQ!'rx%!s[$n!%G|,d!%=h-@oQ!'ry%!sN$p!sN,@h!'r|,S@qQ5d!s=&!%B<$!'nK&@r!%B&+9yQ!'r^/!'nK$O2Q9z!u|/sQ9`!sC'S@t!%Ab2!%C+&@u!v/&u!#HQ/S@vQ9b!sL,w!%AP/=d!v/%=d!v/2xQ9d!%C#'@y!%A3/!%BD%!v70zQ9e!%B]'@{!sV,=lQ=k!sN,|!sg$!%B3%@}!w%$k!%AZ'@~Q!%@q~!%@q1=wO1SA!~:$!'j9'!%?x$A1!%?xM!#FPE!$r8>!%>]1!'\~'!'[u';7Q>B!#TD%!'\X4!&i&'!'\D+u!']Q4Q!%1\5!&i+e!#7g:K!#7g:8O6SA2!%'S[!$}sJ!'V;4>UQ7XO3SA!'V>%A4!#G=+!u[Y!uX:9O6Q!'UFEQ!'RY[!tF::O6SA5Q!'Oz/!$%^N@:!#JP3SA6!${vj!#<a/B013E!{y?!'N<$;af7O2Q!$y;'!'Mu+t!'Mu&O!$zx,:Q;eO!$y#&7Q!'M%%f=Q1Jf6!'Lq'!'M^%!#GG'!#=<-!s+>!#=K6!$xU3!$xC0!#ko$;XQ4RO2SA7!$\v$fW!#92$A8fCfWfBp!'Lz'XfHf>f]p+01Lp!1s7%46O!,+V$9i3Z!$uO$!$t&%Zi3[!$vn%!$ra$[i3\!s7&!$sb$\i3]!s7&!$sm$]i3^!s7&!x4$3^!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!$v_$!$ve;!s+$!$u^~!$u^j@^e!#ON8}O2SA9!,8f'JQ1qQA9!y=,O2e!#NQ&;!#OI'Q!#OD+<O3Q!#O?/Q!#O:+<O3SA:!#O:'A:!#O:5=!#O:$@Q@E!#O:,J!#O:+I!#O:,A;!#bB~!#bB9!#O:?!#`[7!#O6?!#M|~<J!#M02!#M'/!#JKmxQ!#J?'!#IX_If=!#IXE!#a]~!#a]X!'/d%tO2SA<!#IX,G!#IX,I!'/\+!sN$=!#FZ,A>!'/_&!sA$?!#IX/A=!#FO$A=!#IX0A@!'/e&!s[$A!#IX/!s[%J!s[$!#FO-AB!'/k&!s[$!%k@,5I!#FG-AD!'/q&!sN$E!sN,A=!'/t,SAFQ5I!s=&3LQ@rQ@sQ@tQ@vQ@wQ@xQ@yQ@zQ@{Q@|Q!#Ff$!#F[~!#F[1QA0Q!#FB~!#FB+!'/q1!#E[-!s/%>B!'/q0Q!%P>N4!s65<O4O4!s?+;>f4!#Z^-!#[/3!sO+?!sO1O!%NgZ;KQ!#W$/!#F?x!'0c$!#E{{7!#E{I!s|:A2!#E>0!#DV+!#DRW!#DFE@eQ!%>K-4!'2O$!#D='2O2f5!#D=07!#Cr%4!,Nx-Q1If9Q1Jf4!#D?04!#D?G!#D3<!#D#2!#Ct$A8fW!#Cf-!#Cd,46O!,HA$!#CT%!s+$[!s+$\!s+$]!s+$!#C$~!#C$~!#C$\A;!#C$896O2SAG!#C$1G!#C$7>!#C$6?!#C$=?O3SAH!#C$+H!#C$5@!#C$$D!$@~%6Z!tR%p,1SQ@A!tS&!#Bv~!#BvkQ!#t7W!'bp,<v!#sRO<1Q<x!|S4O!$}g/@!#{b~!#{b~!#{b~!#{b7@OQ@SQ@TQ!#yu~!#yu+_!#VKXA!#yuab!#7?%1!|j,!yX9!$}Z'C!#ys~!#ys~!#ys<zO2SAI!#ys0AI!v0,!#5I,B!#5I6C!#5I=CO3SAJ!#5I+J!#5I5De!$B<,g03ho!sr/!$=g$!su$O2SAKQ@8Q2rQAKQ@<!s/'?!s/'CQ2sQAK!$8r+SALO4SAMeSANQAMQ8SQ7:Q7:Q?FQ3LO2SAO!,K6$APQAPQ7:Q!s7$p-0f0!sM+p-0f1g03j>SAQ!+r/%7=Q1=Q5w!&\1+!$;B$<!$;Be9!$;B19!$;BEf1O2!+P}$f!+O@$3_1si3`1kn200112m00012113_13`i3a1a!s?%3a!s?&2m12opB013aSARQ7=!v%%Q7=!u|%Q8wQ5bO4Q5:O4SA!uO$AP!sN7}Q1kO4!'?M+SAT!sS=wQ1d!s{+U!sN<96!s{4V!s{?41!s{+W!sN?5N!sN+X!sN=zQ5`O4Q56O4SAY!sv@E!sv+Z!sv?!uk-[!zs$PO1SA\O3SA]O3SA^O3SA_O3SA`O3SAaO3SAbO3SAcO3SAdg03kISAe!zL&4RQ4O!+kT%9Wg03lZSAf!&JY%9WO2SAg!$>/~!$>/=!&?'%AhQ@K!$5l/@L!#Sv/!#RO&i!$6U&]O2SAjQ@P!$5O/@!%\V$SAk!s_3l!$eMG!#::2!#Nj%!#:?'!#[>@}Q7[!+EO+!#9`:!t|$!->`&]!'v6~!'v6sAm!y=~!y=;AhQAiQAjQ!x2J!#?IA!%72V!%6G&;UO3SAn!$B_/!$:I%bO2O3SA!%l%&!#@7FAoQ;C!#@/$!s7&n!t0&p!$r?+!#@=?Q3!%7@&2@f0!+<_$AqQ!+<o$0!%7<$Ar!tk$SAs!#=U+s!#|%%qQAq!s\&!|z'!&jI%2sp!'RH~!'RHs!#<hC7!#<he4!#<h14!$Q+FAu!$<o$Av!+6$-O2SAweQ!s&'8SQAPQARQATQAcQ!#7`'1v!x;%!&HD%3s!#3@&O2SAx!#6:%yQ1uO2!s@/zQ5e!,%1'45!#;]'1SA{g03n;SA|!#8M%A{O2SA}!~6~!~6k!#7Be6}!#7BN!vn'!#7G~!#7Gr~!+t}'tO2SB0!#j,'!s;%!&W$'uO2Q!-oB&!sP$!,7b,SB2!+t}'!sB$3!#j0/B!%rP%B1!#j00B4!+u,'!s\$5!#j1/!s\%J!s\$!#j1-B6!+u,'!s\$7!&VL,u!#j2-B8!+u,'!sO$9!sO,B1p!+u,-B:Q1u!s>%Q3LQ@gQ@iQ@jQ@kQ@lQ@mQ@nQ@oQ@pQ!$584!|c'B;!#m_+Ax!vW,Ay!#m_$!sN+!%xI,SB=Q9`!sA,>!vU1!&ZI%B!&ZI1B?Q9b!s[,@!vT1<!vT&<!vT2AQ9d!s[,B!#m7,y!vS0CQ9e!sN,D!vR-<QA!4Dx'SBEQAy!s=&!v#%!$Ps&BF!$89+@Q!v#']QAk!v#%!#BP%!u|/GQ9`!#Bh'BH!$892!$QA&BI!v/&I!$890BJQ9b!sL,K!&Rc;LO!$R;%B!tz'M!vL&M!vL2NQ9dQ!sL+O!&Rc8M!su+P!$8h3BQQ9eQ!s?&SBR!,'T8N!sh+!+|j$QB!zS-TQ1rQ!s?&SBU!sb3O!sb&!sF&VQ!#q\~!#q\5=xQ=yf]!$9E$BWQ1IQ!%}P$X!zm&SBX!#r%M!#qu?Q3L!s%<!$9?1>A!$9?2:~!&DU,0!#<b'!+n|5p!#rm>!+nq5SBY!tM3!'|C+!$:o'7!tD+!tB7q!s_3!+uK+!u''>BO3!+p@@!#tD?!s+/>Ef9!$P-,!s2;!&Ek&>Hf9Q>C!#tQ/>D!&Da1!s=&I!t$>>G!$Pt%BZ!$%vY!+niQ8O2SB[!&Bf;4NO2O3Q>N!&:Q-B\!#s^Y>K!tbG1:O2SB]Q6|Q!&>6-B^!#w:~!#KR+!u}$B[Q7YO3Q6}!&B84>UQ>QO3QB]!v30_!v3[J!teBG!v$4`!v$~!uz0;M!uu9L!&Hg%SBa!#z`b!$WpFR!#E2&>P!#}0~!#==$!{s-A3Q>R!+EV-!tIB!t#@>N!&Dy/!sr,!#S=VZ!#R9+>L!+k_$Bb!#S#MBb!{A%!sl+;Z!s/'!&E#&7X!{f&!'FF/O8O8SBc!$C|l3B!s+$Cp!&@\3!#:pD!+kp'4!#At'f9!#~i0SBd!$D'$!,;/$!#<^%!$#T,2@Q;g!#KX+!#Ef'f5O2!&@k-SBf!#BJ'!&@L$Sf!&yS&SBg!$$M/8Q!-4T$!sq'6O2f;O2SBh!$$P,Q>_f?!$F>,f:!sW,7!&@H2!sG$;Q!+l6,!t5$1kO2SBiQ1qf!$@'$SBj!#W2'Bj!uM1!sN$Q2@f:f8!#R3-!s$%!t8%!s+/SBk!s;5!s+2!$FvG!&@M<f0Q1Sfe!ve$!vy&WO2fCfWf^fe!$F|$fXf_ff!$F{$f=fdf<fkp+01eOCSBl!z'$!$&C$!$%_,3N!s+$O!s+$P!s+$Q!s+$Ri3b!&=w%!$$b$bi3c!s7&!$$m$ci3d!s7&!$$x$!#P#$!$&X?3Si3e3H!&@l%ei3f2r!$%u$fi3g2q!s2%gi3h3H2!s|%hi3i3H!|;%3ii3j3H!|N%3j!sk'k3H!&Aw%k!s+$T!s+$U!s+$V!s+$W!s+$X!tQ%!s+$!#R~$!+92~!+92j!#\G?Au!+Jg8O2SBmeQ!s&'!#Zz+UQAbQ!#k\2H!#k\$QAfQAgQ!#e8~!#e8~!#e8a!#e&$!%$U'!#8kF@N!#dl'!#d^U!#dT$A!'2h$SBn!#4>+!,Te$Q!#d?~!#d?~!#d?BAv!'5S-O2SBoeQ!s&'!zi,VQAa!#be/AzQ5J!#b2'A{QA|QA}QA~QB0QB2QB3QB4QB5QB6QB7QB8QB9Q!#Z$1A<QA>QA?QA@QAAQABQACQADQAEQ!$E`1B;QB=QB>QB?QB@QBAQBBQBCQBDQ!#WQ1BFQBGQBHQBJQBKQBNQBOQBQQBRQBTQ!#Sn$!#ST~!#ST=QBWQ!#S;~!#S;2!#Qu+w!#Q33s!#Q~5!$FP&!$FR3!#Q6,!#OHD!#M~D!#M&D!#K]D!#Jl~!#Jl0<I!#Jl$!#JS6!#E%~!#E%NBdQBeQBfQ!#CY31dO2Q!#CH,!#AT~!#AT$Q!#@mT!s+$b!s+$c!s+$!#@LG!s+$e!s+$f!s+$!$41$h!s+$!s\$!#?|&!s+$!#?u~!#?u~!#?u^!+HU7O2SBpeQ!s&'!#82+WQA`!#?u3=!#?u~!#?u~!#?ut!#}y'?kO3SBq!#QpNq!#@'g41O2SBr!#@'+r!#@'~!#@'~!#@'K!+@$,O2SBseQ!s&'!zw,XQA_!zw4^!zw~!zw~!zw~!$,r'NO2O3SBt!{#Ot!{#h5NO2SBu!{#,u!{#~!{#~!{#N!+5e,O2SBveQ!s&'!{#,YQA^!{#+p,!,:3&Q56Q<fg03o]SB!,gt&<f!$T@~!$T@;!$&|~!$&|:!zl$3EO2SBx!zj'!$'/E3E!$'&~!$'&r!#4F~!#4F~!#4FB!,$=B!#3^$<>QBx!#fQ%!+e?Q<A!#3K%<@!xa$!+e3~!+e3~!+e3&!#\HAzO2SBy!++^-O2SBzeQ!s&'!#3U+ZQA]!#;V3F!#;V~!#;V~!#;V~!#;V$E!#;V${!#;VN{!#;VhEO2SB|!#;V+|!#;V~!#;V~!#;VLE!#;V/}eQ!s&'!{#,[QA\!#;V4G!{$&Bw!{$~!{$~!{$K!+tFB!#68%L!$Id+!#68RO!#68&N!z,%!#68~!#68~!#68ABy!#cb2~eQ!s&'>h!z+%O2!'&j641>SC0!s}&Au!$YR%ASQAdO3SC1O3SC2eSC3QC2Q5yQ6q!$YJ$C4QC1O2SC5Q1ZQC4g042JSC6Q2^g043WQ?|Q2s!$`z%?FO!%up%?F!-Ht&!$G}$C7Q2sQ?FO1!5bV$3LQ2b!s/'f!$JS&!1w81!'[2&!5e~4!sW:!5fb1`O1SC8!sb3!sd9!'\I0!s\H!t?2!s%51Q1{!sj1SC9!s}D1!uu0!sWI!tS2!v]/2Q5S!si3!suI1!su4!s2$!su%SC:!sxL!t`2!w'+:!sfM2!sr11!s~7z!su9!t#A!yI1!s/0}!sp?!$R44!s$/Q2sg044`O1O5SC!/nH$!-Qh$CO1SC!2/A$C=Q7!tb$2pQ2u!s/37!t3$2!#h~%O3SC>Q2rQ1?!|T$Q;oQ?FQ90O2!s<5!,Aw+C?!sZ67!sZ1!sJ8;!s~8|!s<79@!s<85!s<8D!#kM$!s<&!v_7SC@g045kSCAQ2bQ?HQ?}Q46Q!$WAa5!$WA15!x3:2QALO5SCBO7Q!#5l$CdQCCg047=SCDp,2fxQ2^QC;QC=QC>QC@!tr&A!$n;$!tt`6!tt26!tt9SCEQ8X!$Y8$Q!3@v&67Q2dg048NSC!xr$2fO1SCGQ!#75+^O!#7C&C7!s='w!sF,55O1SCH!s7-6O1SCI!s7-7O1SCJ!s7-8O1SCK!s7-9O1SCL!s7'!&1;$FQ??!sI,8_O1SCM!s7&9!to'9!t6-8bO!#9=,8c!s40d!s40e!s4+9;!t;'>!s/'D!s/'@!s/'B!s/'C!sj-l!sx,~!s=-n!s=+?A!s=-p!tN0q!s40r!s40s!s40t!x;%!#;K$!s$ISCN!sA=O!#3l$9]SCPO1QC<!t:$uQ!&6`'!&6O'!&6>'!&6,'!&5t'?{!s/&!&5}'3^Q>5!'0g%!s=/!#{`%!sB8b!s=855!s=96!s=97!s=98!s=99!s=9:!s=874!s=88_!s=9`!s=9a!s=9!us98c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=%!&>$0!s$cSCQQ2rQ@5Q@7!s/';!s/'>!s/'BQ2sQ@5!%&,,CR!#GS%@5Q@5O2O1SCS!sL'Q!%'2$APQ?FO2SCTQ7=!s4%QA[Q9D!uS%!s=0ZQ95!s=6YQ9@!s=6XQ8|!s=6WQ9;!s=6V!-lB+!sB4UQ97!s=6T!sY>SQ90O4Q2sQC!'M77SCUO9SCVQ>o!#Kl%5yQ7:g04:iSCWQ6q!'Mp$2SCXQ7=Q!s9,Q!s[$O4SCYO2Q1ZQCXg04<8SCZ!#=@+71!#=C%!#?=4CE!#>4'[Q!'O#&8QCYO3dQ72g04=?SC\Q16!/5:$!3}L$1!'C:$6f2O1f1!0XB$ZQ3Lg04=]SC]f3f2O2Q!s/$!,^Y$C^!$D6-QC]!3Ei$!s/%!/N@$!sx%3O1!sA$!$F2&C_QC^!sB&4O1!t$$!sB&g04>G!6G[%3f0n20!%2=&12!s-%0i3l2b!+C'$li3m2b1!s2$!-Vv$oSC`Q!uR4C_pB113l!s+$mpB1!sO$af0Q1<Q2cQ1`Q2bO1SCb!#l2%2bO!-}@&C]!sK%!uO$Q1<QCbO2O3d!,S/%QSCcf6f5f4f3f2Q7rQC4QC1!s+$!#QU&!$t?$:!$t?e7!#B-17O!$t?ECdf0O3i3n1l!vH$nSCef1QC6!yd7[O7f0O6ON!/#b-g04>kSCfQCdg04@6SCgQCVO1SCh!y?%IQ2oQ1ZQ2pQ!66o$4A@SCig04BNQ?Hg04C\O2SCjQCh!$^9$uO3SCk!xs$!/#9,!0aT%SCl!$-l,0!tP%DeSCm!%7q%8QCdQCVO4!/%L:!0cS%6!0c<$SCn!/%O,!'KX$!uA$EoSCo!uA&pO2O1g04G7SCqQCd!se$g04HDSCr!sJ&sO!1ne&!$Ke&!/$s$!/'//Cf!x`&;!x`f8!x`28!x`HtQ!w`0!w/5=!w/'u!w/2Q!w&+9QCt!w&@;!w&&9!w&&v!w&5tQ!vu%QCqQCt!s|&!vc9!/-jF<!t@&:!/-j8!6@0&SCwQ!/-j8!+E^,Q9s!'Qd+!/-a:>!/-a7Cx!xl1f0!xh3=!xhf:!xh2:!xhHy!xhC!1f'%SCz!xh<;QCy!xh@!1g}%6!1gf$SC{!xh5y!xh/y!s|&!xh3!vR0>!vRf;!vR2;!vRH|QChf1!vR51[!#;2$!vX&!4'C%SC}!vX<<QC|!vX@!4,=%6!4+~$SC~!vX+!'YN&C|!vX/|!s|&!vX1!|:G@!t8&>!|:9!6?C&SD0!|:B=O1Q=c!|:E!5=E7SD1!|:4!x`+@!x`f=!x`2=!x`GD2QCh!0pv$!x`46!x`-!1h>%SD3!x`<?!uB&A!uBf>!uB2>!uBH4!z/@!1k_%6!1kH$SD!xx,4!z/&D4!z/-D4!sS%!z/3!vF57!vF-!427%SD6!vF<@!vF&B!vFf?!vF2?!vFH7!vF@!45X%6!45A$SD8!vF+5!vF'7!vF/7!sS%!vF0!}MG!5B}%6!5B}8!s=&O4SD9!}MBAO1Q=!#:aEFf1O2SD:!}P5;!}P4!xQ29!xQ$D:O3SD<!xH<C!xH&E!xHfB!xH2B!xHH=!xH@!1m~%6!1mg$SD>!w;+8!xH'=!xH/=!sS%!xH1!ug/D!ug&F!ugfC!ug2C!ugH?!ug@!4;U%6!4;>$SD@!ug+9!ug'?!ug/?!sS%!ug-!{/G!5Fn%6!5Fn8!s=&O4SDA!{/BE!'},$!/pq%!{7E!5G%7SDB!#9^4!ww'F!ww&H!wwfE!ww2E!wwHC!ww@!1os%6!1o\$SDD!vl+<!ww&!u6%I!u6fF!u62F!u6HE!yF/E!tz%!yF0!uO9!4@i%6!4@R$SDF!uO+=!xq$fO1SDG!sH,O4SDH!+zb'!s{/!sa3!v2+J!v2fG!v22G!v2HIQCG!v2+I!u;&sQC!58~$!v7A!3P%%6!3P%1>Q!v+%!3P%&!{J%ef0O1SDJQDHQC`Q!#W^'gQD!,6%&2f!#WV2g!#WV'DG!#WV0DK!#80&\!sP$f!6/j&<!sm$dO3QDGO3SDLQ7rQ1=QDG!}6$!u@9!1r`%6!1rI$SDM!uC+@f0!s?,O!-i<$jf1Q2gf0O6SDN!sy;!0AQ%6!0AQ1?!#3`%!0AQ&SDOg04IMSDP!#4[C!4E|%6!4E|8!s=&O4SDQ!#4[AKO1Q@VO2O1SDR!#4V@!4F27SDS!#4V-f@Q2{!{O1!v_-!tl&!v`'SDT!tf$!6kB,@O3SDU!t|,1[f@Q2iO2SDV!u-0JO1QAk!#6[$SDW!sX3mO2SDX!6jx2DY!uP1x!uP&!1w65SDZO2SD[O2SD\!#?2${QDUQD\Q!6?S-@!+1r$D]!+1r1!6bG1@!+1T$D^!+1T$D_!sD3yO2SD`!+1Q$Da!uD35O2SDb!+1N$Dc!sD3;O2SDd!+1K$De!sD3?O2SDf!+1H$Dg!sD3IO2SDh!+1E$Di!sD3SO2SDj!+1B$Dk!sA0YO2SDl!+1<$D!w4$nO2SDoO2SD!ua$qO2SDrO2SDsO2SDtO2!}4&!w9%M!1fT%=!s|%f0!v_-!|h%p+01_QD]f8Q1_Q5y!#_r$Q1_Q2t!z1%O6!z'$zQDt!t&3e!t&2l!s|/[Q2yf8Q1e!s|-e!s|2D_QDs!s|3p!s|2w!s|/WQD^f8Q1p!s|-p!s|3aQDr!s|3y!s|12!ux0SQD`f8Q1y!s|-y!s|3cQDq!s|225!s|27!s|/OQDbf8Q25!s|,25!s|3eQDp!s|3;!s|2>!s|/GQDdf8Q2;!s|-;!s|3gQDo!s|3?!s|2F!s|/BQDff8Q2?!s|-?!s|3iQDn!s|3I!s|2P!s|-5dQDhf8Q2I!s|-I!s|3kQDm!s|3S!s|2W!tz/KQDjf8Q2S!s|-S!s|/!ss2Y!ss2[!ss/CQDlf8Q2Y!ss-Y!ss-O!+9Q4DUeSDu!u2$WQD[g04IgSDvQ1=Q!#6>$!#?M'M!#?MeJ!#?M1J!#?MGwg04JESDxQCOQ2!,+X$1!#8&3@R!#:2$yf<Q2iO1SDzQ5y!u?$y!/p[&!uL%Dy!/pT$1=!#:w31rQ@U!%8K%O1!w0/!sP/L!sP%!%R|%!#9I$!wL%!t@'RO2Q!6q@$iO2SD{f0O6i3o1ApB213o!w6$YQDZQ!w1&X!#K]&wQ!u]&m!u]+!#:/+f<Q2mO1SD|!t6&!#:L/2SD}O6QDY!uR+!sC,!u@1!#;%-!u-&D}!t~&mO2!#@'$~!ty'oQ2vf:f1g04KOf1Q2tQ2tQ72f0O5O2i3p2HrpB013!$xJ$0SE0!yw,i3q3Hms!sr$q!#B]$i3r4__r!$u]$!s`%qi3s4Hinv!s4$s!/KA$n211100001012!#uY%!t0$Qi3t3Hf!sa%t!sSEu2HR!sR$u!sRC!s+$1!sL'0!sL-122000i3v1!$vi$vi3w5Hacc!uQ%wi3x4Hac!uK%xi3y4Hso!$w6$yi3z3Hf!$xK$zi3{3Hv!s3%{i3|5Hpin!sk%|i3}4Hsc!$v_$}i3~4Hsc!$u}$~!#QG/!/t89f7O1O3Q!/sF2!/{;$li402T1pB0140f0O1Q7}Q!%Aa%!/vI'7sO3!,=3,!}d$!+L>/4Q!+Lb2!+Lt'!/l%3!+MR+!+Md'!+Mv'E!s/'3Q2uQ9FQ9HQ9IO4SE1!#}G'3SE2O3SE3O3SE4O3SE5O3SE6O3SE7O3SE8O3SE9O3SE:O3SE;O3SE<Q!-{Y1E;Q!-\N1E:!-1#08QE9Q!-JO1E8Q!-BB1E7Q!-1o1E6!-1o2E5Q!,ww1E4Q!,bS1E3Q!,R&1E2Q!,AI-!ux,Q=6Q=:Q=;Q==Q=>Q=BQ=CQ=EQ=FQ=HQ!,<q$!,<W$=KQ=NQ=OQ=SQ=TQ=WQ=XQ=ZQ=[Q=]Q!,7q$!,7X$=aQ=eQ=fQ=iQ=jQ=mQ=nQ=pQ=qQ=rQ!,3C$!,38~!,381Q=uQ=v!%2\%!&Qn~!&Qn%3!%2b3!+|B+!%2P,!&q/$!sB-!+|4'p!%2u39!%_;/i!sR$!+}>3>A!,$Y%!,1`B!$Lz&!,&4+!s$$2!,0-D!$L}1!s%n!szShO!$M<9SE=!sA;!s$SSE>O1SE?O2SE@Q!,&k-!%al$!z,%mQE>!v\$>?O!,05&E@!,$d-!ww%>7Q!,+x$>ZQ!,+k-!1Qq$3!su,11!0z`$1!,+e9hO2SEA!s:1gO2!xt'=Q>@!y@:!sR%k!sR+!,+Q2!,}9$!sS0eO2Q>=!sv-!zj1!tV+>=Q:p!uf:9!uf0E?!uf3!yl'!x$-!up&w!zL0E@!z`/;6!w&&!%;n$!sR2!zx%>;!{<&SE!,,R&;0!|4';2O!,,A'O2O2!u$6!,1B%n!wN1!,1&'>>!uk&!,/2;E@!,/2%t!tA,!tz-!td/!,/|%!td&!23`1!&]oM8!s65!/Y>$2!sU;<O4!s\6>F!#B>$!,-w9!t56@!sU$3!sOD!,/y&O!&^gZ!%c~H!/V',!%@5B!,+J\]QA5!t-F!,%gC!,$%D!+~+a!0D/$!+|r~Q<T!t1$!%P>'!,2LG!xP:!/W{A>QQ6|Q!,_}'!uFy!%gi%!,z@'!+}O0O!%EL+!%EVx!'$cL!s%%1!%bA&7O2Q1Sf7!#PJ%!+||+!+|r$>]f9O!&cW-Q7ef:O2Q!+|U08O!+|U,:!+|U1!%Fa-!+{~-:!%c5$!t',JQ7sQ>bO!'fl$JQ4H!sJ$@!s7$fB!+}6%YO!$%6%>_Q!+{j$JQ7sf:!%b:6!s+P!%GmS!'&G6!'o8'!+{^%JfRQ7!'jg$fXQ;i!+{I+!+{?Inp!+{?+!1/]$!%Hv$!&edK!%I<@!%I&G!%HR~!%HR~!%HR7!y~'eO2eQ1JQ>gQ>f!+x\4E1O4eQ!+xL<Q!+xG9E<O3O4SECeQECQ!+xB$!+x2'E1Q>nO3SED!+va5EDO4SEEeQEEQ!+fw$!'lT$!'jl$!&WF$!$uU$!$uB&!$Ii2!$kq:2uQ!$kq0EFQC@Q!$gj+EGdQEGQ!$ge3!sN%!$ge0!$fY;QCFQ!$fLK!$fD'!$f<'!$f4'!$f+'!$e|=!$et+IQ!$ba=E!#xP'QC<QCQQCRQ!$Wv,CUO9SEIQED!#rK%5yQ!$Tk3!sF$O4SEJO!$Tk%Q!$Tf1!vl&!$TJ-EJ!$TJ$Q!$P[9!$Nn5!sl'!$Nn6QCfQCdQCgQEIO1SEK!$Nd7QCiQCjQEKO!$NP'ELQ!$N93Q!$N40EI!#{]1!$Mr7QCo!tJ&M!#|R&!$Mh%QCr!s@&N!$McICtQ!u80ELQ!$K}B!ts5!$Kc7!tk-!$Kc%!tc:!ta1!$J|97sO1SEOO3SEPQ!$JB>Cy!uG5!$H\A!uG5!$HB7!uG-!$HB%!uG4!tR'|QEK!$Fs,ELQ!$FVB!tR5!$F<7!tR-!$F<%!tR2!vk0!$EU-EPQ!$D]8D2QEK!$C6,ELQ!$Bq?D4!t{5!$A08!t{,!$A0&!t{3!t@,!$@k>D7!t@6!$?&7!t@-!$?&%!t@0!v;19!v;1!$=H7ELQ!$=4?D=!ti6!$;K7!ti-!$;K%!ti1!$;K0D?!s~6!$9b7!s~-!$9b%!s~-!ug1A!ug1!$7{?DC!tO6!$6:4DE!tO/!$4k%!tO/!$0h$DKQDLQDNQDOQ!$,h-!$,%-EPQ!$+-6!$'^$!$'N-DVQ!~g%QQD[O2SER!$&2,ERQ!#tc$!sD$Q!#t^1!#pS$EH!#s2+EOQ!#rl'EOO2SESO6QEQ!#p8%EO!#p--EO!#o|'ESQ!#qr$pB!#qmEEH!#qm8QD|Q!#qQ&!#pe'!#p3-!s9$!#p+%!s2$!#o|%p!#otGp!#omGp!#ogg!tl$!#DY$!#F,$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$!#nz<EP!#nk:p!#ne'!0jW;f2!%<p%!0j[&!#o,$iO1!wx'2!%k,$2i412E8pB2141i423Hh!u9$42i433C!&&j$43i445C59!2$u$44i453_H4!tW$5i463AS6!s3$6!v=+0!vc9i473_H!yZ$47!sSE83_H!uu$48!sSE93_H!#qz$9!wl7!sS1:3_!1'5$4:!sSE;3AS!t$%;!sSE<2_H!sR$<!sR?2!sR$=2BS!vq$=i4>3A!/uD$4>i4?3A0!s3%?i4@3A0!x=$4@i4A4Wlbs!s4$Ai4B3Ww!s3%Bi4C3UW!sN%Ci4D3UPB!s3$Di4E3UT!xS%Ei4F3UT!sM%Fi4G3US!s@%Gi4H3US!s@%Hi4I1U!s1$Ii4J2Q!wL%Ji4K3Q19!s3$K!|@+!wY<L3Q2!y0%L!vWEM3Q25!sS$M!#zWC4N3Q2!x-%N!sSEO2Q!u%%O!tTEP3Q18!sS$P!t#EQ3Q2!{m%Q!sSER2Q!t#%R!y/C!$M8E4!1RI%4!1RI84!1RIE4!1RID4!1RIEei4S3L8!wS%Si4T2L!u]%T!w3EU4L10!v_%U!v_EV3L9!yd%V!sSEW3L6!t$%W!sSEX3L1!t$%X!u'EY4L!#^W%4Y!t%EZ3L8!sS%Z!sSE[4L1!{=&[!sTE\3L7!}N%\!sSE]3L4!t$%]!sSE^3L!{>&^!sSE_3L3!tU%_!sSE`3L5!w0%`!sSEa3L4!vZ%a!sSEb4L11!tV%b!|oCi4c2G!sR%ci4d2G!#8+$d!s^+!#5$5213a!sL$8i4e3SST!s3$e!yFEf3SPB!sS$f!sSC!sL$9!sLH:!sLH<!tmEg3SSS!sS$g!sSEh3RTC!sS$h!w&C!#4sE3!$rI%3!3[H83!3[HE3!3[HD3!3[HEe!xH'i2A!z]%i!xz?!v'%j2A!#:N$j!sRC!xF20!xF~!xF+k2A!{<%k!sREl2A!s2$4l!xDf2!1cN%2!1cN82!1cNE2!1cND2b!#:9Gm3HHIpB214mi4n3Hfl!s3$ni4o3HKF!s3$oi4p3HIN!ux$pi4q4HOU!~=%q!xtEr5Hstrm!sU$r!w1Es3H!~l&s!sSEt3HHD!sS$t!sSEu3HPV!sS$u!sSEv2HW!sR$v!sREw2H!#3#$w!sREx3Hsp!sS$x!yaCi4y2H!#3S$yi4z4HGR!vd%zi4{2MF!s2${!tAE|3_H!}j%|!sSE}3_H!}k%}!|wH5!sLC!y7C!sl$7!sLH!#LRE~2Zs!sR$~!sxH!#9A~!#9A/2!u`+i502MPpB0150!wUD512M!yq$51!tRH8!sLH!#</~!#</4523Hsc!u;$2!sS'1!{Y;534El!0AZ$53i543Eh!s3%4!xjD553Ew!sS%5!sS=i563HS3!sM$6i573HRZ!s3$!#StD582HB!sR$!w,+!#O@6!u>%94HRG!s4$59i5:3P!#O{$5:i5;3P22!s3$;!v-?!tB%<3P21!sS$<!sSE=2P!t#%=!w\E>3P!#Q1$5>!sSE?3P!#HE$5?!tTE@2P!ub%@!t#EA3P!#P\$5A!t#EB3P!#HD$5B!sSEC2P!t#%C!tT?!ws%D4Hp!z3&Di5E3Hbv!s3$Ei5F3HRF!s3$Fi5G4HSPL!s4$Gi5H3HA!sA%Hi5I3HDI!s3$Ii5J1X!s1$J!t[$ni5K2m!x3%Ki5L4reg!t;%Lo").
Qed.

(** * +0xd80 (both): block_start (a2, `+0xd88 ld`), left = strstart - block_start (a3, `+0xd90 sub`, with ubsan's
    overflow test `+0xd98 bne`), min_block = MIN(have, w_size) (a0, `+0xdb4 bltu`); on to +0xdbc *)
Local Ltac fc1_run dirs X :=
  run_genu (DStA6a_O.PHQ ++ [(10, EVar 36%nat); (11, EVar 37%nat); (17, EVar 34%nat)]) 40%nat dirs
    [RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 39%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
    [ds_strstart X; m6_hA X; ds_block_start X; ds_w_size X];
  try solve [spill_rd]; try solve [shd_close]; try solve [ovf_side]; try solve [m_side].
Local Ltac fc1_run_open dirs X :=
  run_open_genu (DStA6a_O.PHQ ++ [(10, EVar 36%nat); (11, EVar 37%nat); (17, EVar 34%nat)]) 40%nat dirs
    [RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 39%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
    [ds_strstart X; m6_hA X; ds_block_start X; ds_w_size X].

Lemma fc1A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd80)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  ltac2:(KReplay.run1z (kr_t_DStA6a_U ()) [] "#80Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008PS1Ef2f1f0O<g00:1S1F!s]:Q1DQ1Ef2O8g00;LS1G!sO%!sF$5flush!sN$f3O5g00<eS1H!sH&spf6O3g00D7S1I!uR%DQS1Jf7g00EXS1KQ!v\$A6S1L!vJ$!vo$MO1S1Ng00F;S1Og00SgS1PQ15Q1NO2dO3O2g00FWS1Qg04L`S1Rf4O1O1O3Q!t6$Q1Jf8Q!t+$Q1LQ11!t#&SO1S1TQ1OQ!su&T!su&Q1Qg00N\S1Uf5!sp39!sp1!x1$VO1S1W!sp-W!sp,!v5'O1!us$>?S1Xg00>ZS1Yg00?6S1Zg04NBS1[f7O1O2Q1YQ!s2%Q1R!s9%!uY$C>S1\Q1Rf8O1g00CZS1]Q!vH&!yl&^!te'!s%+!s?&_O1S1`O1S1aO1S1bO2S1cO2Q1X!t<$L!sO$Q1Uf9!tP+!s2$!sv4!s%8!sz$d!vH$!s$0S1eO1S1fO1S1gO2O2f6Q!x~/=O3!tP$!vz'>!vz-!vw$hQ1OO3S1i!vi&1S!wS%!sZ:!|s+!uo,jO1S1kO1S1lO1S1m!sw&n!sw$!s[1!s%Gf!u[5!ue/o!s,%pO1S1q!twA1Q!~b%rO1S1sO1S1t!tj&u!z@'GaS1vg00H>S1wp,1SQ1]Q!xR,!uX&xO2S1yO2S1zQ1pO2S1{O1S1|!tM>!tB$}!t=&~!v%&v!t0%!ve2rO1S20O1S21O1S22O1S23O1S24O2S25O1S26!u_AMO1S27O1S28!t@%29!t@'Q1wQ25Q!u4$2:!u4%2;O1S2<!v[DjO1S2=O1S2>O1S2?!t&&@!uD6!tL%AO1S2BO!u8$C!t,;^!sm&D!wJ'H[S2E!#5Q%!yC2`O1S2FO1S2GO1S2H!wU$2IO2S2JO1S2K!u:>1!v6&LO1S2M!tC&N!wP@!s++!s/%SO1S2OO1S2P!tG%Q!zI02RO2S2!sK$T!vjA!sJ$UO1S2V!tV&W!tV=!t_-!tF'X!tF1YO2S2ZO1S2[!#65-!tC-!ye%\!t;&]!x{0Z!x{&^!x{$O1S2_O3O2!s$1g00I8S2`Q1>!s%$Xg00IRS2ag00J`S2bp,3RNGg00L;S2cp,2fxf@!tO$<!vu=!s++!s%'22!uL,dO1S2eO1S2!~`4S2g!uA&hf>g00MBS2iO5Q!tG'0!tG4!x5/1Q!sx7j!sx&kf>Q2iO5O4!x0$!#69,0O3S2l!xF00!w%'N!sd&mO2S2n!{-$4OgS2oQ1Uf=O1g00`[S2pf=O1O2!#6P30!y6-kO1!ss&qO2S2r!wq$[!s_$!s]>2=!s]+sO2S2tQ1QQ2EQ1Rf!s@$[!tH/6Q15O1S2uQ1Ig00P?S2vg00P_S2wf0g00QlS2xQ2uQ2mQ!s/&q!s/'s!s/&!{80_O1S2y!tQ&g00RLS2zQ2uO1O3!s$%S2{!y]$RlS2|O3S2}!u>,2f1O2S2~Q1JfB!s2$30O3!#BJ$i201rpB1120!zM,i211RpB0121O2f0!sp,@Q1iO2S31!#:Z,S32!vT0AQ!#:&$!#8|2AQ!#8V$|!s>5~O2Q!#6s3AQ29O2Q!#673AQ2@O2Q!#5H3AQ2DO2Q!#4S3AQ2NO2Q!#3;3AQ!~u$!~31AQ!}u$!}Z7!sc0B!u[:B!u[:B!u[:B!u[:B!u[:B!u[:B!u[:B!u[7B!u[;Q!#40,Q2aQ!#3~&!~X+DQ2hfBQ!~l22k!s:&!~3%!}{/!}c$Q!}^%AO1Q2pfA!}Y5!}<+A!}<3!|w/A!|w%!sf,2uQ!{M+!{D%Ff1O2!{A'!{<3!{77D!x6:E!x6:E!x6:E!x6:E!x6:E!x6:E!x6:E!x67E!x6<!sa/F!uA:F!uA:F!uA:F!uA:F!uA:F!uA:F!uA7F!uA9!zODHQ2hfF!zO6F!zOFE!zO%E!zO>E!zO?E!zO%E!zO>J!zOSH!wt:I!wt:I!wt:I!wt:I!wt:I!wt:I!wt7I!wt:!s_/J!u#:J!u#:J!u#:J!u#:J!u#:J!u#7J!u#7!ysDLQ2hfJ!ys6J!ysFI!ys%I!ys>I!ys?I!ys%I!ys>N!ysSL!wZ:M!wZ:M!wZ:M!wZ:M!wZ:M!wZ7M!wZ8!s]/N!te:N!te:N!te:N!te:N!te7N!te5!y?DPQ2hfN!y?6N!y?FM!y?%M!y?>M!y??M!y?%M!y?>R!y?SP!w@:Q!w@:Q!w@:Q!w@:Q!w@7Q!w@6!s[/R!tK:R!tK:R!tK:R!tK7R!tK3!xcDTQ2hfR!xc6R!xcFQ!xc%Q!xc>Q!xc?Q!xc%Q!xc>V!xcST!v~:U!v~:U!v~:U!v~7U!v~4!sY/V!t1:V!t1:V!t17V!t11!x/DXQ2hfV!x/6V!x/FU!x/%U!x/>U!x/?U!x/%U!x/>Z!x/SX!vd:Y!vd:Y!vd7Y!vd2!sW/Z!so:Z!so7Z!so/!wSD\Q2hfZ!wS6Z!wSFY!wS%Y!wS>Y!wS?Y!wS%Y!wS>^!wSS\!vJ:]!vJ7]!vJ0!sU/^!sU7^!sU,!vwD`Q2hf^!vw6^!vwF]!vw%]!vw>]!vw?]!vw%]!vw>b!vwS`!v07a!v0,g00SLS3!sC-bQ!#k5>b!#Oi+S34!sA3!#H[&S35!sA3!#B%&S36!sA2!#<''S37!sA3!u2'S38!sA3!#6|&S39!sA3!uS'S3:!s>0!~N'S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2fQQ33Q34Q3AfM!s1$5Q3@fI!s1$6Q3?fE!s1$7Q3>fA!s1$8Q3=f1!s1$9Q3<f=!s1$:Q3;f0f9O4!s$1!v>3!#]W$h!#sK,h!#sK-!wQ9!s[%m!s[-m!s[+q!sU;t!sU-t!sU+|!sU;}!sU-}!sU'!#G;3!sU'28!sU,28!sU+<!sU;V!sU-V!sU+[!sU;?!sU-?!sU+C!sU;\!sU-\!sU+_O3!u^6^!u^-^!sR+KO!#]q3f_Q!#|QG!#{r%bfaf`O<!#hu$TJS3BQ2b!#jt;!#g@-!s%3kO1S3C!#gR13D!s71!s;%E!t/:!t%$3DO1S3F!s\5G!te<!sT7Hg00UQ!us=O6S3I!v@1g00ViS3Jg00WFS3K!sV$!#y\%7O1S3LO2S3MfbfaO;!vP%XkS3N!w4Mcfbg00ZCS3OfaO1g00[cS3P!s2&]AS3Q!s2&^_S3RfaO1O?!yS%g00`=S3SQ2pfaO1Q2!t+%!}--3Sg00b;S3T!sG$3T!sG-IQ3SQ3K!s?%!uO'!#GEKfQ2hfd!#9n5d!#9nEc!#9n$c!#9n=c!w{$!#9n9c!#9n$c!#9n=h!#9nI!{C%3EQ3GQ3HQ!xn3Q3Mfdfc!xJ$Q!xEOffeQ3OfdO1Q3P!s,%Q!s,%Rfd!x1,Q!x+%d!x+:Q3T!s[%!x#7d!x#8!tvRgffQ3Ofe!tv%!s,$Q!s,%Rfe!tv4e!tv>e!tv;e!tv5!yuDjQ2hfh!yu6h!yuFg!yu%g!yu>g!yu?g!yu%g!yu>l!yuK!wQNifhQ3O!tL$3P!s,%Q!s,%!ta$!wQ2h!wQ>h!wQ;h!wQ6!s{/i!s{>i!s{;i!s{3!xLDnQ2hfl!xL6l!xLFk!xL%k!xL>k!xL?k!xL%k!xL>p!#F3L!vV%k!vV>l!vV;l!vV4!s]/m!s];m!s]1!w3DrQ2hfp!w36p!w3Fo!w3%o!w3>o!w3?o!w3%o!w3>t!w3P3T!sz$!v88p!v81g00c^!#8+Crfqf=!#@|&diS3U!sY/fr!sR'fqO8!sK%f:S3VQ2b!sB%fq!v`$g00gJS3WfqO1!s5%hgS3X!sM'p!sM,j6S3Y!tY+fr!vY$g00kCS3Z!sz%g00lMS3!#E'%3Zfrg00m[S3\p,1!u\$MO3!$?7$nnS3]!vn$A!sw&0O1g00oGS3^Q1@O1S3_O3O1S3`Q!sP'!w:$1Q!s?%!#~g&21x!wD$!wB+O!#9G+!v21s!v2+r!v2$Q!v,%!s=$fr!yg%3Wfr!v$$Q!u{%s!sV&!sC%!uv-s!u[+!sf$Q!ul-sQ!ug3Q!u;/u!u;4!u65!|+DwQ2hfu!|+6u!|+Ft!|+%t!|+>t!|+?t!|+%t!|+>y!#9_J!wi1u!wi+t!wi/v!wi$u!wi+u!wi/v!sV$u!wi5v!wX+v!wi3v!wiAx!wiG!tl+w!tl$v!tl+v!tl/w!tl$v!tl5w!t[+w!tl3w!tlAy!tlD!yUD{Q2hfy!yU6y!yUFx!yU%x!yU>x!yU?x!yU%x!yU>}!yUK!wG$y!wG$x!wG+y!wG/z!wG$y!wG5z!w6+z!wG3z!wGA|!wGE!tW%z!tW/{!tW$z!tW5{!tF+{!tW3{!tWA}!tWB!xvCp+01@Q2hf}!xy6}!xyF|!xy%|!xy>|!xy?|!xy%|!xy=p+01B!x|KW!sw%!w8'~!w8$}!w85~!w#+~!w83~!w8@p+01A!w;C!tN'!v|$!tQ$~!tQ4!sB$!tC'!sO'!tW/!wa%!tZCB!tZ@!xmGDQ2h!sp$!xp5!s=,!xs@!v2$!#Dw$!s0%!xy;!sE'!x|;!so'!sP,!y&>!$5jJ!wP+Bp,1!tp&!wS7C!w?/C!wS6C!wSDE!wSA!tB5D!t-/D!tB6D!tBDF!tB>!xmGH!xm&F!xm9F!xmIE!xm+E!xmAE!xmBE!xm+E!xmA!$40J!w82F!v|/G!w86G!w8DI!w8?!sn+H!t&6H!t&DJ!t&<!x:GL!x:&J!x:9J!x:II!x:+I!x:AI!x:BI!x:+I!x:A!$2OJ!vd%J!vx6K!vxDM!vx=!sl+L!slDN!sl:!wdGP!wd&N!wd9N!wdIM!wd+M!wdAM!wdBM!wd+M!wdAR!wdPN!vbDQ!vb:fV!#\dN!sp$!vu%3Op+01OO1Q3P!s0+Q!s0+R!s0&O?!#Qf$oiS3a!#8b%Qg0112S3b!u%&1!$e6$g012@S3cg012_S3d!s8$3>S3eQ3S!t>&PO1O2g014VS3f!s=2O7!yk$!t4/5nS3g!t4'^Q3c!s%$d!#lO$hQ!t$&P!si+Q!s{&P!s{?7:S3i!s{-!sn+Q!sn4Q!sn1g018FS3j!ss-9WS3k!ss%!w8&1S!v\&PO1O6!s\%:cS3l!s\'!sN$!sJ-4!sJ%<2S3m!sG83!sG%=US3n!xYP!sh$Q!sp-<g01?1S3o!sT$!wC,!vP,!uj,!s]-5!zy,!#6RHU!}l&S!}l9S!}lIR!}l+R!}lAR!}lBR!}l+R!}lAW!}lK!yf'SQ!{l3!z`'Q!{]/R!yk/!s8,!z[2TQ!{S0!{F1S!{F4S!si9!{A=S!{A4!si/j!si,!{7:S!{7&Q!{2+T!zi/S!{2&Q!{,%!sB4!#9p$!{$QU!t`&!sk+<Q!z{1S!z{+S!z{+S!z{+S!z{4!vK/U!w6?T!w64T!w66U!w6?T!w64T!w66U!w6<T!w64U!vr/T!w61!sB4!w6WV!t`&!sk+!w63T!w6+T!w6+T!w6+T!w61!#31FY!#31%W!#318W!#31HV!#31'V!#31@V!#31AV!#31'V!#31@[!#31RW!z+?V!z+4V!z+6X!z+?W!z+4W!z+6X!z+<W!z+4X!yh/W!z+1!sB4!z+WY!t`&!sk+!z+3W!z++W!z++W!z++W!z+2!vI/Y!vI?X!vI4X!vI6Y!vI<X!vI4Y!v,/X!vI1!sB4!vIWZ!t`&!sk+!vI3X!vI+X!vI+X!vI+X!vI/!}MG]!}M&[!}M9[!}MIZ!}M+Z!}MAZ!}MBZ!}M+Z!}MA_!}MS[!y??Z!y?4Z!y?6\!y?<[!y?4\!x{/[!y?1!sB4!y?W]!t`&!sk+!y?3[!y?+[!y?+[!y?+[!y?0!u\/]!u\<\!u\4]!u@/\!u\1!sB4!u\W^!t`&!sk+!u\3\!u\+\!u\+\!u\+\!u\,!{sGa!{s&_!{s9_!{sI^!{s+^!{sA^!{sB^!{s+^!{sAc!{sK!xR'_!xR<^!xR4`!x6/_!xR1!sB4!xRWa!sp$!sk-!xR3_!xR+_!xR+_!xR+_!xR-!u-/a!tj/`!u-1!sB4!u-W!t4%!sk-!u-3`!u-+`!u-+`!u-+`!u-'!zXGe!zX&c!zX9c!zXIb!zX+b!zXAb!zXBb!zX+b!zXAg!zXK!w|'c!w`/b!w|1d!sB/c!w|Ze!sp$!sk-!w|3c!w|+c!w|+c!w|+c!w|+!te+e!te/d!teZf!sp$!sk-!te3d!te+d!te+d!te+d!te%!yaGi!ya&g!ya9g!yaIf!ya+f!yaAf!yaBf!ya+f!yaAk!yaK!w[$g!w[/f!w[Zip+01h!sk&g!w[6g!w[+g!w[+g!w[+g!w[&!tGUj!tL$!sm&h!tG6h!tG+h!tG+h!tG+hO1O5!xzGm!xz&k!xz9k!xzIj!xz+j!xzAj!xzBj!xz+j!xzAo!xzK!w=Ql!uk%3!t['!$8O%1@JS3!uV$lO1Q1X!sz&!s6+Q3Yg01AhS3q!t1@!t#&kO1O8!wD$!si%!zX%Z!s3$Q!%BD'DO2S3rQ!#u\$!#gM3n!#vK@!yC1l!yC+l!yC+l!yC+l!yCJ21!yC&o!yC9o!yCIn!yC+n!yCAn!yCBn!yC+n!yC@23!yCG!sD%f0Q3!tj'!xW0o!xW'Q!xRIn!xR&20!sd%!xR-oQ!xE<21!#{jB!t`+20!t`Ro!t`'1!sd%!t`,20!t`>2!#wv>!y}0!t`$!y}$!s0%Q!s0+R!s0&!y}I5!y}%23!y}8!s=&!y}C22!y}'22!y}@!%F\%!y}<!so$!sP,!y}>7!y}O!x6,2!x6Q!tT$!x6$4!v+$!x6/3!x6>5!#}-B!tNK3!tN'5!tS$!tN/4!tN>6!#yX<!y\14!y\+4!y\+4!y\+4!y\K9!y\&7!y\97!y\I6!y\+6!y\A6!y\B6!y\+6!y\A;!#4[P!w|K5!w|'7!tR%!w|-7!w|>9!#~VD28!sf>:!#~P:!xb18!xb+8!xb+8!xb+8!xbK=!xb&;!xb9;!xbI:!xb+:!xbA:!xbB:!xb+:!xbA?!xbQ!w<$:!w<>=!w<I;!w<+;!w<+;!w<+;O1O5g01CA!#AyB!%if'ra!#B--,2HHO<!v<$!%e4$D!sD$O2Q1Y!sN&!%`U'dO1S3sO2S3tO2S3uO2S3v!sa-Zp,1SO2S3w!s5$!%Z081Q!%Y{13xO2S3yQ!s{%zO2S3{!s{'\Q1Z!#wz'O2S3|!t$%!#x6+3JQ1^!$Z^,2S3}O2!ss$O2S3~!tm/!#la'!uT$!sm$!#lr&!s[/40!s[1i!s[3i!tJ0!$Wu+2S41!sm-2!sm1\!sm3!$,:,!s[,3!s[1k!uq+44!s^'!s:&!vx02y!vj$45!s,%6!sx&S47O2S48!s{/g01DcS49!y3$!t^-!s8+Q1vg01EoS4:g01FOS4;Q3Sg01FoQ3R!uc'!tb$<O1S4=g01HP!sA3>O2S4?!uN+@!tN/J3S4A!tN-\!tN$!s8'!#fr$g01K>!s{3BO2S4C!s{+DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4K!#5[%vQ4K!#4LFB!#4L%@!#4L8@!#4LH?!#4L'?!#4L@?!#4LA?!#4L'?!#4L@D!#N&J!v#$1XQ3{Q4J!v0GF!v0&D!v09D!v0IC!v0+C!v0AC!v0BC!v0+C!v0AH!v0K!v#$1XQ3~Q4I!v0GJ!v0&H!v09H!v0IG!v0+G!v0AG!v0BG!v0+G!v0AL!v0K!v#$1XQ40Q4H!v0GN!v0&L!v09L!v0IK!v0+K!v0AK!v0BK!v0+K!v0AP!v0J!v#%1XQ42Q4G!v0GR!v0&P!v09P!v0IO!v0+O!v0AO!v0BO!v0+O!v0AT!v0K!v#$1XQ43Q4F!v0GV!v0&T!v09T!v0IS!v0+S!v0AS!v0BS!v0+S!v0AX!v0K!v#$1XQ48Q4E!v0GZ!v0&X!v09X!v0IW!v0+W!v0AW!v0BW!v0+W!v0A\!v0K!v#$1XQ4@Q4D!v0G^!v0&\!v09\!v0I[!v0+[!v0A[!v0B[!v0+[!v0A`!v0K@Q4Dg01L]!#H}dYQ1ZQ1E!#CF%EQ1DO2O2g01N8!t'i!&2''2S4LQ1Y!s6'Q1L!&3[$4MO2S4N!tC$OW!tC]A!tC'g01Q4S4OQ3r!#KG71Q2OO1S4PO1S4QO2S4R!uj&RN!tMU!%9j<!$9N%!s$0S4S!t},S4T!#hB$T1S4U!#g5'4SO2S4V!s-&W!{a$Up,1Sg01UIS4XO2S4Y!s=%!#L1,}O2S4Z!s='!#KY-S4[!s='!#K;&41O2S4\!s='!#Jc-S4]!s='!#JB%g01VSS4^O2S4_Q4U!#I[,!#Ho$`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4g!sz$WQ4f!}xGf!}x&d!}x9d!}xIc!}x+c!}xAc!}xBc!}x+c!}xA!%9&J!v#%1XQ4YQ4e!v0Gj!v0&h!v09h!v0Ig!v0+g!v0Ag!v0Bg!v0+g!v0A!%5=J!v#%1XQ4ZQ4d!v0Gn!v0&l!v09l!v0Ik!v0+k!v0Ak!v0Bk!v0+k!v0@30!v0K!v#$1XQ4[Q4c!v0F32!v0%30!v08!s=&!v0Do!v0+o!v0Ao!v0Bo!v0+o!v0A4!v0K!v#$1XQ4\Q4b!v0G6!v0&4!v094!v0H33!v0'33!v0@!sE$!v0>!so$!sP,!v0>8!v0K!v#$1XQ4]Q4a!v0G:!v0&8!v098!v0I7!v0+7!v0A7!v0B7!v0+7!v0A<!v0K!v#$1XQ4_Q4`!v0G>!v0&<!v09<!v0I;!v0+;!v0A;!v0B;!v0+;!v0A@!v0K_Q4`!sv$Q!&QZ<!#?}$+03>!%:B%1WaS4!v6$?O!%:,$1Y?S4iQ2b!s;$p,1SQ4X!v6%!s=,!#?v/!sB4g!sB>!#@$,!sB4!#@,,!sB4!#cN&4^!sB%3SQ3SQ1Y!#@3+f1O2S4j!#c#$!&:J%4kQ4?O2S4l!#gE$f2O2S4mg01ZSS4n!t,&Df4f3O4!w%%S4o!w2+000i234len'!w@$3i242P!s2%4!vL%[fS4p!tu+!$'q'EO2S4qQ2E!w9%O2S4!%:q$g01]=S4s!w9,!uA-A!uA0t!s:$kQ4CO2S4uQ!tg1!t_%!tY/^`S4v!we5!zB$!s?+!$n&0!s?,!#Cr/3!#jk%!#dq$w!sK&@!#eL,4B!zQ'!zK,!s$3!}LGC!}L&A!}L9A!}LI@!}L+@!}LA@!}LB@!}L+@!}LAE!}LK!uT%!xW%!{6+B!|e9B!|e>B!|e>B!|e>B!|e>B!|e;4jQ4lQ4mQ!|1+G!|11x!zH>Q!{v+BQ4qQ!{^&Q!{Y%B!{Y/4tQ4uQ!ssBv!v853!s?0!{89B!{83!{,+C!{,S!vQ/C!x$9C!x$>C!x$>C!x$>C!x$>C!x$MH!x$1y!x$HC!x$5C!x$6y!x$EC!x$;C!x$;C!x$<D!x$P!#4,FG!#4,%E!#4,8E!#4,HD!#4,'D!#4,@D!#4,AD!#4,'D!#4,@I!#4,J!yG'E!zv9F!zv>F!zv>F!zv>F!zv>F!zvMK!zv1z!zvHF!zv5F!zv6z!zvEF!zv;F!zv;F!zv<G!zvQ!vO/G!wg>G!wg>G!wg>G!wg>G!wgML!wg1{!wgHG!wg5G!wg6{!wgEG!wg;G!wg;G!wg<H!wgN!#3]FK!#3]%I!#3]8I!#3]HH!#3]'H!#3]@H!#3]AH!#3]'H!#3]@M!#3]RI!z]>J!z]>J!z]>J!z]>J!z]MO!z]1|!z]HJ!z]5J!z]6|!z]EJ!z];J!z];J!z]<K!z]O!vM/K!wI>K!wI>K!wI>K!wIMP!wI1}!wIHK!wI5K!wI6}!wIEK!wI;K!wI;K!wI<L!wIL!~~GO!~~&M!~~9M!~~IL!~~+L!~~AL!~~BL!~~+L!~~AQ!~~SM!z?>N!z?>N!z?>N!z?MS!z?1~!z?HN!z?5N!z?6~!z?EN!z?;N!z?;N!z?<O!z?M!vK/O!w'>O!w'>O!w'MT!w'050!w'HO!w'5O!w'5!ssB!v7&!w':O!w';O!w'<P!w'J!~BGS!~B&Q!~B9Q!~BIP!~B+P!~BAP!~BBP!~B+P!~BAU!~BSQ!yy>R!yy>R!yyMW!yy11!yyHR!yy5R!yy61!yyER!yy;R!yy;R!yy<S!yyK!vI/S!ve>S!veMX!ve12!veHS!ve5S!ve62!veES!ve;S!ve;S!ve<T!veH!}^GW!}^&U!}^9U!}^IT!}^+T!}^AT!}^BT!}^+T!}^AY!}^SU!y[>V!y[M[!y[13!y[HV!y[5V!y[63!y[EV!y[;V!y[;V!y[<W!y[I!vG/W!vGM\!vG14!vGHW!vG5W!vG64!vGEW!vG;W!vG;W!vG<X!vGF!|zG[!|z&Y!|z9Y!|zIX!|z+X!|zAX!|zBX!|z+X!|zA]!|zSY!y=M_!y=15!y=HZ!y=5Z!y=65!y=EZ!y=;Z!y=;Z!y=<[!y=Fg01`;!#3Q&g01a\g01b7!s8'!|}$g01cP!s83de!s\-f0Q2xg01gMS56g01hWg01iaQ1<g01jGO2O1Q2zQ56O1O3!vD$g01k!xY$[O1g01m;!s2&!td%fIO!$pE$g01nZS57!t:-obS58!%av&!s%/hO1S59O1S5:O1S5;O1S5<O1S5=O1S5>g0219S5?O5Q!sv,Q5?Q!sA$2PS5@!%+9&!sF+\Q58Q5>Q!s\1\!s\%Q5@O!$ikF3`!|u&^!|u9^!|uI]!|u+]!|uA]!|uB]!|u+]!|uA!&`QJ!v7+^!vM8_!vM-!v]%!'SR:!vK$O5!wI0aQ1vQ2JQ46O2S5AQ5>!$Eq'!sO9!$Ca%lO1S5BO1S5CO2S5DQ5>!'GR1AO1S5EO1S5FO2S5G!sv=45O1S5HO2S5I!sn%Q1wQ5G!'CI$5J!'IF$5K!t`>!zQ$LO2S5M!tX/mO2S5N!s^;!sD$O!t@-N!t@&P!t@&Q!s`:2BO2S5R!{A%3cS5SQ5Lg0251!$e'15T!vdA2Q1!sQ%!sS$U!vc45BO1O1S5VO2S5W!sr=2H!sh%X!sh4!$m,%!#Xb$!t6&Y!tcC2U!tE%Z!sV%[!s|$!sC%e!s@%\!siA!~{$!{e$S5^!w#-Y!w#&_!w#&`!sm>9O1S5aO2S5b!tN'_O1S5c!sZ>!tF$dO2S5eQ5>Q2S!sR:!vo%f!vL:!vR&!'Lv/O2S5g!vVD>!sS,h!um-g!um&i!um&j!so;hO2S5k!~+$c!~B/!u-+!|Y$l!uR$vQ3Sg026SS5mQ2Eg00A!$p<&Q4MO2S5nQ!$qr,Q!s5/n010!s#$20000S5o!%fz0!s$3!#7+F!%H-%3!%H-83!%H-H3!%H-'3!%H-@3!%H-A3!%H-'3!%H-@3g!#7+RcQ!#5}>dQ!#5b$!#5F3dQ!#53$!#4u3dQ!#4b$!#4V3dQ!#4K$!#453dQ5R!s?$T!s?5U!s?$W!s?5!~y$!~Y4dQ!~<%!~/4dQ!}o%!}Y4dQ!}F%!}>4dQ!}':dQ!|x%!|N4dQ!|4%!{v4dQ!{k7dQ!{`%!zlD!sq/e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV8e!wVH!#3BF!%Mg%3!%Mg83!%MgH3!%Mg'3!%Mg@3!%MgA3!%Mg'3!%Mg@3k!#3BRg!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL;h!zL8h!zLI!so/i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;8i!w;F!~_G!%SL%3!%SL83!%SLH3!%SL'3!%SL@3!%SLA3!%SL'3!%SL@3o!~_Sk!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z1;l!z18l!z1G!sm/m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx8m!vxD!~%F4!%X2%3!%X283!%X2H3!%X2'3!%X2@3!%X2A3!%X2'3!%X2@43!~%So!yn:40!yn:40!yn:40!yn:40!yn:40!yn:40!yn:40!yn:40!yn:40!yn:40!yn:40!yn740!ynE!sk/1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v]81!v]B!}KG!%[X%4!%[X84!%[XH4!%[X'42!}K@!sE$!}K>4!%[X'!so-!}K87!}KR43!yS;4!yS;4!yS;4!yS;4!yS;4!yS;4!yS;4!yS;4!yS;4!yS;4!yS84!ySC!si/5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB85!vB@!|mG!%^i%4!%^i84!%^iH4!%^i'4!%^i@4!%^iA4!%^i'4!%^i@4;!|mS7!y8;8!y8;8!y8;8!y8;8!y8;8!y8;8!y8;8!y8;8!y8;8!y888!y8A!sg/9!v#;9!v#;9!v#;9!v#;9!v#;9!v#;9!v#;9!v#;9!v#89!v#>!|7G!%b>%4!%b>84!%b>H4!%b>'4!%b>@4!%b>A4!%b>'4!%b>@4?!|7S;!xu;<!xu;<!xu;<!xu;<!xu;<!xu;<!xu;<!xu;<!xu8<!xu?!se/=!ud;=!ud;=!ud;=!ud;=!ud;=!ud;=!ud;=!ud8=!ud<!{YGA!{Y&?!{Y9?!{YI>!{Y+>!{YA>!{YB>!{Y+>!{YAC!{YS?!xZ;@!xZ;@!xZ;@!xZ;@!xZ;@!xZ;@!xZ;@!xZ8@!xZ=!sc/A!uI;A!uI;A!uI;A!uI;A!uI;A!uI;A!uI8A!uI:!z{GE!z{&C!z{9C!z{IB!z{+B!z{AB!z{BB!z{+B!z{AG!z{SC!x?;D!x?;D!x?;D!x?;D!x?;D!x?;D!x?8D!x?;!sa/E!u-;E!u-;E!u-;E!u-;E!u-;E!u-8E!u-8!zEGI!zE&G!zE9G!zEIF!zE+F!zEAF!zEBF!zE+F!zEAK!zESG!w|;H!w|;H!w|;H!w|;H!w|;H!w|8H!w|9!s_/I!tk;I!tk;I!tk;I!tk;I!tk8I!tk6!ygGM!yg&K!yg9K!ygIJ!yg+J!ygAJ!ygBJ!yg+J!ygAO!ygSK!wa;L!wa;L!wa;L!wa;L!wa8L!wa7!s]/M!tP;M!tP;M!tP;M!tP8M!tP4!y1GQ!y1&O!y19O!y1IN!y1+N!y1AN!y1BN!y1+N!y1AS!y1SO!wF;P!wF;P!wF;P!wF8P!wF5!s[/Q!t5;Q!t5;Q!t58Q!t52!xSG!'%l%4!'%l84!'%lH4!'%l'4!'%l@4!'%lA4!'%l'4!'%l@4W!xSSS!w';T!w';T!w'8T!w'3!sY/U!sr;U!sr8U!sr0!wuG!&zX%4!&zX84!&zXH4!&zX'4!&zX@4!&zXA4!&zX'4!&zX@4[!wuSW!vh;X!vh8X!vh1!sW/Y!sW8Y!sW-!w?G!&tJ%4!&tJ84!&tJH4!&tJ'4!&tJ@4!&tJA4!&tJ'4!&tJ@4_!w?S[!vM8\!vM-p+03!uY-!t6&!+4Q>!sG&!+]?6!sA&!+V16!sA&!+OW6!sA%!+IY7!sA&!+6`+!sA4!+DR6!sA&!+:3'!s>2!+4T&!vY,O!#7m'!sQ/`!u|C`!u|=`!u|=`!u|=`!u|=`!u|=`!u|=`!u|:`!u|;!|LGb!|L&`!|L9`!|LI_!|L+_!|LA_!|LB_!|L+_!|LAd!|LJ!vG/b!xrCc!xr=c!xr=c!xr=c!xr=c!xr=c!xr=c!xr:c!xr<!sg2d!uY=d!uY=d!uY=d!uY=d!uY=d!uY=d!uY:d!uY9!{KG!%yK%4!%yK84!%yKH4!%yK'4!%yK@4!%yKA4!%yK'4!%yK@4h!{KVf!xO=g!xO=g!xO=g!xO=g!xO=g!xO=g!xO:g!xO:!se2h!u<=h!u<=h!u<=h!u<=h!u<=h!u<:h!u<7!zcG!%}~%4!%}~84!%}~H4!%}~'4!%}~@4!%}~A4!%}~'4!%}~@4l!zcVj!x2=k!x2=k!x2=k!x2=k!x2=k!x2:k!x28!sc2l!tw=l!tw=l!tw=l!tw=l!tw:l!tw5!z%G!&%w%4!&%w84!&%wH4!&%w'4!&%w@4!&%wA4!&%w'4!&%w@50!z%Vn!wm=o!wm=o!wm=o!wm=o!wm:o!wm6!sa150!tZ<50!tZ<50!tZ<50!tZ950!tZ3!yGF5!&,6%5!&,685!&,6H4!&,6'4!&,6@4!&,6A4!&,6'4!&,6@54!yGU52!wP=3!wP=3!wP=3!wP:3!wP4!s_24!t==4!t==4!t=:4!t=1!xeG!&/k%5!&/k85!&/kH5!&/k'5!&/k@5!&/kA5!&/k'5!&/k@58!xeV6!w3=7!w3=7!w3:7!w32!s]28!sx=8!sx:8!sx/!x'G!&1f%5!&1f85!&1fH5!&1f'5!&1f@5!&1fA5!&1f'5!&1f@5<!x'V:!vn=;!vn:;!vn0!s[2<!s[:<!s[,!wIG!&3#%5!&3#85!&3#H5!&3#'5!&3#@5!&3#A5!&3#'5!&3#@5@!wIV>!vQ:?!vQ,g027!'$b&!&M>L!&Lf'HO<g028K!s\'O2g029d!s5'f0O!&,{%p,1S!sC$;>!sC+!v6$I!%#5$<XS5!'KT$!%#s$qQ1Z!tl$=8!sV+2!ss'!%=M'!sx$>U!sH+3!sx'Q5p!%=r+!sx%r!sx'@2!sV+4!sx,\!sx-AM!sH+5O3Q3|g02Bi!v'&3HWF!z\&Y!%&a+5]O1O1S5sO1S5tQ!&t'-5uQ1Y!s8,Q!&Ps75!%0^&1S5v!s,%wO1S5xO2S5y!td$D>!tP;3O!+LW-2Q1\!s5,!&S1%!%-P$zO2!sq$ESS5{!xd^Q3d!'ol&g02G1S5|g02G\S5}!sA-!tX%1Z!tr'O2S5~g02H4S60g02HYS61!ws$}Q4:Q1\g02I8S62Q3dQ1Zg02IZS63Q3SQ1ZO2S64!'q1'!ul'!sD&!t-+65!zO$J4Q4<O1S66!&Xb%4=O2S67g02JYS68!%20'69!sG&5YO2!&Y6&!s?$:!s?'_O!%S;/S6;g02KJS6<!yx26=Q!&w7%Z!s7&>!sj'rO2S6?!sm1@Q6<!{W,6AQ3wQ!sX,qO2S6B!sX1Cg02L;S6DQ1^Q1xO2S6E!w$'^O2S6F!tL'x!wA,!uC$G!si'H!s/'I!sQ'!s_$Jg02LcS6Kg02M?S6L!t0%f1O3pB0000i252HapB0125S6MQ6JQ6KQ6:!#4=,5S6NQ!tj%3sO2S6OQ!t_+3s!t_+3t!vn'S6P!s/'Q!sw'!tG$3s!tG,!tA'R!sH&!sv&t!w[-!sF$SQ68!,Y4'6T!sN&2ZO2Q!x9+2^!x93UQ68!wJ%!s]$V!wJ$!sU'1z!sU3WQ68!%5l'6!&_V&5g!t3/5i!s\3Y!v4&4QO2S6Z!v4,4Q!v4+4R!v4,[!s/'\!v404Q!v45]!v40!sk,!v4'^!u#$!%?w%6_!tq'GO2S6`!u&-J!u&3a!s_$!%?>%6b!sN'N!u`0P!s\3c!u`&5aO2S6d!u`,5a!u`+5!vt+S6e!s/'f!u`05a!u`5g!u`05z!u`3h!tI&1bO2S6i!tI,1b!{r,c!tI,j!s/'k!tI01b!tI5l!tI0!sk,!tI'm!z9$!,fD%6n!z''5!z90:!vJ3of2Q63g02McS6pg02NIS6qQ!}I&O2Q6FeS6rO1S6sQ6jf5Q!s3%tQ6ef:!s3&uQ6[f@!s3&vQ6PfC!s3&wQ6HQ2zg02NjS6xO1g02OVS6yQ!s3&P6S6zQ3S!s3%TS6{!s3'Q2S6|g02QVS6}!s;'RAS6~g02R`S70Q70g02S@S71g02S`S72!#=\$TKS7!#7V+74g02TnS75Q7!#7N176O4g02UUS77O7g02V5Q!t;&Q7!sG$8g02VWf0!vE$Q2vg02WIS79O2S7:Q1I!s9&if0f2O2Q79O3dg02XU!tM%f1O3O4S7;i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5~f0i297__arith!s<$9i2:8__sat144!s8$:i2;!s8'2!s8$;i2<!s8&37!s8$<i2=!s8'3!s8$=i2>!s8'1!s8$>i2?!s8&29!s8$?i2@!sJ'0!s8$@!sP'A!s>'!t@%A!sz'B!s>'!tj%Bi2C!s8'5!s8$Ci2D!s8'6!s8$D!tp'E!s>'8!s8$Ei2F!s8'!t^%Fi2G!u`'!t^%Gi2H!s8'!u<%H!s+$;i2I!s>'!uf%I!s+$:i2J!s>'!t^%Ji2K!s8'!t^%Ki2L!s8'!v\%Li2M4cstr!s4$MO4Q5|Q5}!+0K+cQ5>O1S7<!~>&!,wi&}O2S7=Q60Q!#?C0Q62!#>}45Q7<Q1}!#?-&!sb$>O<Q66Q67Q69Q6;Q6=Q6@Q6AQ6CQ6EQ6IQ6MQ6NQ6OQ6QQ6RQ6SQ6TQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6aQ6bQ6cQ6dQ6fQ6gQ6hQ6iQ6kQ6lQ6mQ6nQ6oQ!~J$Q!~C$Q!~<$Q!~5$Q!~-'!}t$Q!}|&Q!}w&Q!}r&Q6|!|S+6~Q!}^$Q71Q!}T$Q76Q!}?,!u_$?O4Q77O7Q78Q7;!w-$!wT%!wH%8Q7=f!xa%!xy%:!xU%!s+$<!s+$=!s+$>!s+$?!s+$@!s8-A!sJ-B!s+$C!s+$D!sh-E!s+$F!s+$G!s+$!yc&!s+$!yW&!s+$J!s+$K!s+$L!s+$MO4O@g02Y4S7@g02ZAS7Ag02Z]S7B!%_I$O2S7CQ!~x$[=Q4S!#Ff$2sp!#Fk0O6S7Dg02\VS7E!%`'%1ZQ1ZO4S7FO4S7GQ7AQ7C!yX+7DQ!s?%HO2Q!#Grc5<!{D'dQ5<!#G^/jO1S7IO2S7J!{::dQ1ZQ64Q5<Q7I!{0&!sX%K!{0~!{0~!{0D4!{0,!u_%L!{0DJ!{0~!{0h!xo&5<Q!#5$&7I!}^&M!xg9!x^%7K!#4q%!#4f~!#4f~!#4fCL!x\$!#4[DM!xQ~!xQhS7NO@Q7@Q!#3T'5<!#3O+O!#3Od!#4J%!#3T+!s7+!#;j0!|C%P!#;jK!z$'!#;_~!#;_~!#;_G!#3JDP!#3J~!#3Jg!yw+HQ7OO2g02]6S7QQ1XQ!'SG$3y!-,-$2S7R!#\/%4O!#`&$S7S!sH&4RO2S7TO2S7U!sa&!s4%Vp+02RQ7R!xuU!xc/!y%5!xuWf=!#LY$7W!x|2p-0p-0Q3S!y,3g02]PS7XQ3Sf1O2S7YQ!#Ld+]nS7Z!y<7g02^RS7[!sB:_6S7\!sB7f3O6S7]!z:@g02_ZS7^!s1%`=S7_Q3SQ13O2S7`!#;%%3xO2S7aO3S7bg02``S7c!#CN&pO2S7d!zx&O7Q3^Q70O1Q!uA9Q!u<9!#<\DcQ7`!t3&S7eQ!ug:4O6S7f!tT/!t=97e!t@BbQ7cg02aGS7g!s7$!uc%^O2S7hQ10Q4PO1O3S7i!tc+jO7O8S7kO8!}v;i2N4__x1pB012Ni2O4__p!s4%Oi2P4__p!#jf$P!yW,1Xf1Q1YQ1vf0!wN&l!|O&!#eU&Z!ya%mf3!s:/!|p$!#Ua$vf2!sa$!|e$!#W#'7!&rD+12N!s+$O!s+$Pf0Q3zQ3!,%3$Jp+03RO!#MM$!#3~4!#3&$!#3~~!#3~Ei2Q1H!vX$Qf!xd$U!~}~!~}LQ!~vMQ!~g,!|GR7]Q7jO7S7p!{Z,!zA>!z9%!z1%!z%;7l!y?&S7qQ!y<C7S!y<~!y<q!y7,n21!%q}'11000!s'$Q7VQ4TQ!'>YP5!+lk%5!+lk85!+lkH5!+lk'5!+lk@5!+lkA5!+lk'5!+lk@5!+lkJ!'>YS5T!v0&R!v09R!v0IQ!v0+Q!v0AQ!v0BQ!v0+Q!v0A!,t-J!'>YS5X!v0&V!v09V!v0IU!v0+U!v0AU!v0BU!v0+U!v0A!,r/J!'>YS5\!v0&Z!v09Z!v0IY!v0+Y!v0AY!v0BY!v0+Y!v0A!,pdJ!'>YS5!&6J%5!&6J85!&6JH5!&6J'5!&6J@5!&6JA5!&6J'5!&6J@5!&6JJ!'>YS5d!v0&b!v09b!v0Ia!v0+a!v0Aa!v0Ba!v0+a!v0Af!v0K!'>YR5h!v0&f!v09f!v0Ie!v0+e!v0Ae!v0Be!v0+e!v0Aj!v0K_Q4`g04Q?!ud$!#V|'+05gp+04b!$hq,5hQ25Q5>!tP&g!'~q$4R`p+05i!sa/hp+04!$iT-5iQ5GQ5:!u|&h!sa%2iHS7r!s:&iO1!vL&iO!$0`$ijS7sQ1\!sG9Q1Y!s5,!sI,O2Q5m!sX9O3!sA,j!sA+j!sZ$2vQ!t:/k!sE+k!t:1!$MB'!s?&!yYE6!%h3%5!%h38!s=&O4S7t!y\:vQ3Sf2!tE&n!th+n!&512!ym=!%hGA5!%hG'5!%hG@6!%hG9S7u!yp21!vj,l!u$+l!xG&l[S7vg02m<S7wg02nJS7x!y?&ng02oVS7yp+060g030`S7zQ3SQ2xQ3Sp,1!s0&Q2J!s9'!'b,%!s=%!$0n'!s5%!uW%m!s6,U!s62[!s61!u&%!s6$!#\>$!-XL&!s$'g031=S7{!s0$2JS7|g033SS7}O4S7~O3S80g034]S81g038GS82g0379S83g035kS84!&K96!s%U7<O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8!sN$=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8Lg039US8MQ24O1O2S8N!$3a$8OQ1p!tl$dO1Q8MQ1ZO1O4S8PQ2xQ7wg03:cS8QQ2|g03<1S8R!sL'!sT/!xP$7wQ81Q8LQ24Q5>Q!vS8!t]%TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO4S8[!sx'QQ2|Q8Rg04T<S8\!tL,ZO2S8]Q8\g04UJQ5dg03>cQ84Q!sw%^!sI&_O2Q8^O2S8`O4S8a!ty-4Q!tY%bQ5H!u%$3Q82!s+$LQ8MQ5F!vJ%c!vJ&d!tK$pO1S8eO2S8fO4S8g!sv-d!vk:h!sJ'!vF/bQ5C!tC$cO4S8i!v`05FQ5:!v`&!v3%jO1S8kO4S8l!v8,79g03<cS8mQ8k!uE$!vd$nO4S8oQ2zQ7wO1O3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vO3S8wO3S8xg03UjS8y!~:'!}t$3xQ!+D<$Y!#V1~!#V1_!#V-peQ7]O7S8z!#V-+e!#V-HS8{!#V$'!#\S%0O2S8|f!y`$}Q7m!#V&4S8~f0Q3zp,1Sp+044O!$&w$9i2R!$&M%6!$+#$Ri2S!s8'!tR%Si2T!s8'!$,/$Ti2U!s8&5!tp%Ui2V!s8'!#V|$Vi2W!s8'!t:%Wi2X!s8'!sn%X!sP'Y!s>'!t@%Y!sz'Z!s>'!tj%Zi2[!s8'!#X+$[i2\!tj'!#kZ$\i2]!s8'!$,k$]i2^!s8'!$/W$^i2_!s8'!tj%_!uN'`!s>'!u<%`!s+$Si2a!s>'!uf%a!s+$Ri2b!s>'!t^%bi2c!s8&7!t^%ci2d!s8'!t^%d!s+$MS90!{R~!{R^!#}&ga!#pSB!$CK%xO2!#p[/R!w7%!wU%!s+$U!s+$V!s+$W!s+$X!s8-Y!sJ-Z!s+$[!s+$\!s+$]!s+$^!s+$_!sz-!xE&!s+$!x9&!s+$b!s+$c!s+$!wm+1!wm7!$>b$LQ2GO1S9!$<U$!$=9%!s4$!$'>%]Q1^!s7$S93!#fq'9!&f|%!$>o/92!$>o2!$>l/!se,!~/$5!y?~!y?LfGQ6rO1Q94!#5u\!#d^+!#lxDQ!#ls%hQ10!w?$O3!#oW&!#e@H!tt%7q!#kU%1!#kU$!vy2!#60%f0!#kA&p!#6&&!y,-!ze~!zeSi2e!#3f&!#54$ei2f!s8'!u0%!$@B$MS95!#3x~!#3x]!yRB!#t[V`!yG$^!s2'3!t2$4O2S96O3S97!#s7&98!soA97Q75Q7b!#vY+!z$@!#=-'f0!#s3$!tB%9O2S9:Q1\Q99Q7l!#M,$112Nf0p,1SO!#8h$!#5Y~!#5Y]O:Q2`Q6y!,~4$9;Q9;!#PD&?Q9;O1S9<g03R;S9=!#C\%oQ1QQ1vg03T`S9>Q!#Ny$1Q!#Ntdn!#Nt1n!#Nt1n!#Nt1n!#Nt<Q7{O3Q7|Q7}O4S9?Q8OO2!//U%!#H2&O4g03SAS9@Q9;f0O2S9AO!$bL'3ScS9Bf0O1Q9>Q9?!#H`'2O3S9CO2i2g2bs!y1$gO2eQ!#R1+Q7~Q8PO4eS9DQ7vQ7wQ80Q8SQ8wQ64!t/%Q9>!sM$!s{'S9EQ9EO3!sn4S!sn$F!sn-[Q8vg03@1S9G!sQ+!#ZH-m!#U5'mO1f5g02hjS9HQ!#R]/3S!tW&!vz+f0O3i2h1z!uJ$h!#3V~!#3V{!#3?Ag02jNS9I!$$y+!~QAS9J!vG+f0f!/-a$!s>$Kf0!vX%6GO1!~B~!~BfQ5p!y//]Q1^Q3JQ1hQ4:!$M6$9LO2S9MO2S9NO2g03AES9O!s[-9NQ5|!#K['!s?,O2S9PQ1\!sQ0O2S9Q!$%_$!sC3!tK/1hO2S9RO2S9SO2S9T!tH$DcS9UQ9PQ9Q!s+$Tg03ELS9V!s4$PQ63p-0Q9PO2O3Q60Q!$HV%\!wg$!w{$!$iQ$S!}{%F2Q1\f1f0O2O1i2i1y!sJ$i!sP%S9W!|A7!$OP&!u\,Q9NQ9!sv$PS9!'&x&!s%/1]!tO/!s19!sJ$Q3S!t,%g03G6S9Y!ty+GYS9ZQ1]!t|&4O2i2j1m!sc$ji2k1n!s1$kS9[Q1^Q1^!tu'^O2S9\Q9MQ9RQ!tl83J!tlE!sJ$!tl+Q!tg'Q9ZQ3J!tb,!t]%!tX']!x7%!tX'!x@$^Q9LQ1hg03H=S9_!$>|%!s%%4:Q4:!tO:6!w>'4:f0O1!t9&2S9`Q5>Q1hQ9^O<OBOBS9aO<O6!#4N~!#4N:DQ1^Q!zr%b!#J4,R!#J4'9S!#J%+c!s/'d!#J+0R!$au39e!#J/0S!#J/0S9f!#5q+9cQ6tQ6jf8!$:y$9gQ6eQ6vQ6[Q6wQ6PfF!s?&h!$/6/!s%+2xQ6xg03LHS9ig03INS9j!zA%K_S9kQ3SQ59O2S9lQ!s?$Q!s:%!#;|&2S9m!s9'dO2S9nO3S9oO3g03NFS9pO2!#7H&O3!$<E+3O2S9q!su$!s+4!$<]$4O2S9rf4!#QK&O4!s2/S9sf2!sA-1!sb&!s8&f4!sr0!t<$t!sf1uO4O4S9v!#ZvY!$;GF!$=0$9O2!#EY'w!$;O:6O6S9xO7S9y!$=$}!t_%SO2S9z!tb+{!tb;7O6S9|O7S9}!tbC!tKA!tE%!/Y%%2S9~Q75!#OI/1aO1O3S:0!tc':1!u|Z!$>gC`Q7cQ9~!t7+2!$?ce`!uF1<O3S:!#Qg'7O8!s$%!#?B@i2l4__x!#5=$li2m4__x3!s4$mi2n4__x4!s4$!#8F$!$8[3!s%+!#ab'3O2S:4!|V$:5Q1XQ:4f6O2S:6Q1\f3Q1cO2S:7!s@%Q1Yf3!sR%8!$?|-!s8$9Q1\f4!$~U&dO2S::O2O!$n]/!s+2!#Sd&l!s+$m!s+$n!#Sv$!s+$!$:+%47!#Ir'!$vS$Rp+06!%y['6JO1p+03cp+047p+06Ap+06BO!$9&$9!#@l,!#BF-!#Ah$!#BF~!#BFDe!s+$!#T>%O4O3O6O8Q2`Q!#Ml-9<Q!#M_2!#J}&LO2S:;Q24O2O1Q5>O4Q!#KV+Q!#KQ0ZO2O3!#;h%!#KC6[O4eS:<!#JS,aQ8uQ!#Iz$!#xU'!#A'/O2S:=Q!#J4'2vQ3SQ5m!#Cu+n!sJ%>!$jd+Z!#z-0!sZ+f0!#O7+O2!sV<O!{S%hQ7r!#E'1!#}2%!s;21Y!#C3-Z!#~8$!#Ed1:?O3Q:>!#}v+!sF+o!sj1o!sj'!ue-f1!tz<S:@!v1,!v_'61!zu+1!tL%A!s?,O2S:B!ur>!#{y$!tm'60!un%rQ!sj3C!u?&!s>1!u?$!tR+:AO2Q:BO3S:D!to0!&\{'62!s\%!s<'O2S:E!$%<,!sW'!%BI'6!#7`$:F!s?,O2S:G!tG,3O1Q:FO2S:H!#PX&!uc&:@!uU'!s~+4!s~+!#y8$:I!s?,O2S:JQ65i2o2H!#AI$o!{S$!t9+4O1Q:IO2S:Kg04VXS:L!tA21ZO3!#se~!#sec!#Qm5!#@>-2O2S:Mf1!#@>,:N!#@7B!#]s@~Q7cg03Q;S:O!s7'`O3S:P!#RY&!#=y_!#lz$`!sr4f!#;@D!#;8$!#:t%!v=+1Yf1Q2E!#K1$S:!%-v'f1O2f4!#9d?Of0g03Q^S:R!yH&!+s~'6OO1fJfNO5S:!#7l$!#_p~!#_p^2!{`,i2p1bn200212p!#3<%10!$Lt&i2q2b!#pg$q!s+$p!s`$Q!|B+!#3W&!#57$:CQ:DQ!~L+:GQ!}g,Z!}b':JQ!|b,!%<;+!|b~!|by!|Cb:PQ75!#D[+!|0a!#hu$4!|0n\Q:Qf!#8L$f!xL%!|#CQ!{[~!{[rQ:KQ64!s6,!{f3100!#<1$!sa$!{`4!sU81!sU2Q5SQ5dQ:=O2S:Tg04W7!s6%!#}E~!#}E~!#}EE3Q3S!#I:%U!#}PH5d!#}P~!#}Pf!wu~!#[&$2EQ5d!%9B,:V!#~E-!s4$!#~E-:VO2S:W!#[B':X!#~E5:V!#~E?!se,!#[<$!yON9gQ:X!#[J-Q!#[C?Q9i!#Zx&!#[%1hO2S:YQ9nO3O3Q!#Zi8Q!#Y8D!#WyD!#V_b`Q75Q!#V<'!#Y7|!#8Y+!#BKD!#AD+O7S:Z!#VcB!sw?g04XK!tT$!#Y&-d!#Y&$[O2Q7cQ!#C\$7`Q9~O3S:\!twH:\!vW$[!#WRQ!#:-,!#h_$!#W:B:5Q!#Vt$2Q!04q&:9Q1Yf4f!%dG+Yg04XnQ3tO1Q2Ef4f5O2S:]!|j%:]!,GU%!#Vru!#Vh&!#D[%!#Vr~!#Vr~!#Vr46!#Tl/:?!#TZDQ:T!#T[%!#Sk%!#Qg;e!#zW0]O2!s1'`O2!#zW5aO4eS:^!#W&,gQ8tQ!#zR,!'Cu&Q5Kp+023!#WF%5!{`$!%_I%Kf!#U~+!#m5$5KO2Q5pQ5KQ9NO2Q9O!s1%g03AhS:_Q5GQ1hO2!,W[%3SQ1hQ1ZO3S:`O1S:a!t%'GQ1v!#t:&w!s\'S:b!t,&!s6'c!$Qx+g03BIS:d!t1+!#8R%!sN$e!#uv+:c!{&&c!sB$!{&'g03C0S:f!se0!tj$2S:g!se$!s7$!se%Y!se$Z!se1WS:h!se+:`!uA&:b!uW$!sM+D=S:i!sM6cQ5G!sM'Q:b!s:&3SQ:_!%\V1:jQ!vG+!s@,!vM-!sU2kO2Q5r!vH,S:lQ:d!sL3mQ!vD%6?Q1\Q5r!v<0S:nQ:f!sY3oQ!v8/5!,6^$!sa$!v8-S:pQ:h!sa3q!up-k!v?-S:rQ:i!sT3s!sT,5r!%f{+!sZ+tQ:k!sC'SQ:_p!%_=':u!vJ+!s;%!vE,!sK-vO2Q5q!v@/wQ:d!sG-x!v;'B!v;$q!v;2yQ:f!sT-z!v61q!v6&q!v62{Q:h!s\-|!v1-v!v10}Q:i!sO-~!v+-qp,1S!sP+;0Q:!#3B$qQ3Sf5Q63Q6pQ!%VU%!u%$Q:eeS;1O1S;2Q1XQ8|Q1\f0!sD&S;3f=Q!sE%4!#hF+8!{v$f8!sL+5fE!sL$!sI,@O2S;6Q1\f@!t8'!$#|/vfB!%-l$;7O2S;8Q1\Q;7!$#x$;9!#9k$!s<,SO2S;:O2Q9UQ;8Q;9!s+$:Q9V!s/$8!$#Q%;8!$#QA9WQ;7Q;7!#4M%;7!#~m&Q!#zF0!#Ed:!#Cl99bQ9dQ9eQ9!-C~$!s%1!#wk&HbS;;Q!#wf&J7S;<!s1&`!#wy%A!#FA&;=!#Cl%85O2S;>O3!#D&/5>O2S;?!s:1=O2S;@Q!s{$Q;=Q9lO3S;A!$5z$S;B!#Dx'g03M4S;C!s1&]Q!#~M&;DQ9nO3S;E!t$086O2S;F!s:&;@!tE1:O2S;GQ!su$Q;DQ9mO3S;H!$7C'9!%0+$!#FK2!sc$7<O2S;I!t$'!u0';@!uf3;O2S;JQ;E!s{-S;K!s|&!s/,;Q!u^-Q!u>+!u3,J!s/'G!#G|+!t{,!t}-!#Gp&!s=&!#a>0!s+/!#zr&6Q9tO4f6!#{=5!sU:r!sU$!s=3!#bB$!w9$LO4!sI-!sO12!sO&!y6$M!tG1O4O4!#|#C!s=8g03OPS;N!#HQU!$,++;OQ9I!#YC+O6S;P!$J=I!#z&$kO2S;Q!sk$!%;P$3P4S;R!w~$O!sK'1!,h^$2S;SO3!s;&3CO2S;T!$Jn-!#}E~!tU&=!tU%!#T_&S;V!sfA;UQ75Q;O!#IN'!tsD!s=9!vtL^!tD$Q!#V]&FO2S;WO3S;X!w&+Q!v},`O3Q;U!vb~!vb,;Q!vR+Y!u:KaO3S;Z!wH$!%>+';[!vcDg03PW!tvV!tF$!#k[%z!v`&4SO2S;\O3S;]Q;\O3!uB0!xkB!u1$;]!xkL!stAT!|y0!wpx!~7%!,R#:!s%;1!s%Q!&$r$!s$_S;^!#Sr$!vz+!#U]Az!yZ2_!$,BD!~uG!$Qa'dO3S;!%GL';a!x8B!#Xt$!$,o4!#UIXi2r4__x5!s4$ri2s4__x6!s4$sQ!#@14:`Q:R!#Dc&b!#D{$f3!#GD'f6O2f4!#G6+!#Cm+5O2S;cQ1\f5!#Cm&!sf'Q1vf5Q5FO2!sn,3O2f7!sn1;c!sq$vf5!%G<-Q7Q!s=%Q2Ef5!}$&d!s-$f6!#Gf$1vf6!%HR$;eQ;d!#WP$!u/$8!#yY$!ts%;^Q2Ef7!sa$!s_$f7!t2'!#Ed-7!#Ed%f!#OQ$;fQ!$/lC!#X2N!0RB$sf0f@fMf?p!%hE&fNfEf<fSfwfzp+01Bp+03bO!%BV$!#Wt$!#WP^MO!$kh$oi2t2H!$j&$ti2u3H1!#gZ$ui2v2r!$LA$vi2w2q!s2%wi2x3H1!$\f$xi2y3H1!$],$yi2z3H1!sM%z!sk'{2H!t|%{i2|2r!t'%|i2}2q!s2%}i2~2H!$ln$~i302H!{$$30i312H!{:$!%uY%ti322H!u-$!%u/%0i331q!s7$3i342H!te$34i352H!sI$35i362H!sg$!%u$%o!s+$Q!$1QI5I!$1><5K!$160!$2ELbO2S;gQ5H!$2EEf!$2EAgO4eS;h!#ZA,hQ8sQ!$w#45G!$w#$90Q91Q!$ab~!$ab~!$abd!#@q$!#8-+j!#7#Ai!$aW`!#B5$kO2S;lQ1\Q;k!$aW~!$aW}!{BJdO!$_J4!{D%9C!{,>h!{,$m!$^i0rQ!$^3/iQ8q!#bZ/!+32%!{A&7!#bZ&GQ!#bZ+G!#bZ-!$]c~!$]c~!$]c:;iQ9IQ!{2+!zXF!v3$;kQ;kO3!z?~!z?r!#fJ%!#gQ'G!$\{+6`Q1\!sC'S;n!#=U$!s<,SO2S;o!#[h$6`Q;n!s+$oQ9VQ6`!s%$3p-0Q6`!#[hD!z#$!#i7&G!#[h9!ys~!ys3!#\L-!$Uq3Q!$Uj3!#yF$!#6^B!#J?O!%ewG!#tX+S;p!#Grg!#7c,q!#7cF!#Gd/!#7eG8|Q!%_I$3tO2S;r!#DC11!#7|%sO2S;tQ1\Q;s!#DF2!|i+p+047O!#@@$!$L&~!$L&~!$L&?;gQ5C!#@XEc!#@XAiO4eS;u!#8?,lQ8p!#8?/!%J-,m!%G|'m!$[@$!{A%!sB+!#5D'!$s-'!#8X~!#8Xg9JQ9Kf0!u$%!$mj~!$mjl!w6,!$mj2:O1S;vO2S;wO2S;x!#7a$!sV,;x!#lg/!s?+O2S;yQ!%J$'!sQ%O2S;z!#lk%!sC2!tF/3LO2S;{O2S;|O2S;}!#m0%yQ;z!s+$}Q9V!s/$y!#m0&y!#8FD!z-6!#8T%!u'-Q;xQ;|Q!$m/^!$lB'9\Q;wQ;{!$l7_!$k^'9^Q;vQ3LQ!$kNM9`Q5:Q3L!u^&3LO2!$k>$!#;1~!$6w';{!$6g-!s4$!#};$;|!#ul';!,;w%!$6\/;{!$6\?!se,!$6\V;~!$6\V!#mp+!#q6'mO3S<0!#pa$<1!$6b'!s^2GQ9o!$6~3S<2!#n3:s!$jS/!sC':Mf4Q!$il%<3!$ilw!#AF$t!#_K$!#it%4O2S<!#b\&S<5!siA<!#^`$!so%x!$jW+<6!#cAD!$9]~!$9]&9IQ!uC-!$g`s0Q1:!%:K-!$76z!#6j$5tf1O2S<8!$J_$5xO2S<!#|G%:9f5!s0+7!#^v'3f4O3S<:!s?%!$g=/LO2O!$7Fw!&i=+!#;T$JO1fu!$7H/5N!$g7~!$g7~!$g7F:;Q5F!#B3$:!#B3>k!#B3AlO4eS<;!#B3,!%TE'f0Q1\!$7f&kO2S<<!s4'nO2S<=!su6oO4eg03Y4S<>!sw%O2S<?O6!s$5g03YUS<@!sf/!%V6%PQ8xO3O4S<AeQ<Ag03ZbS<BQ7w!t>,oQ9?O3S<C!s['o!s/'!%V}'!%WX'!%W{'!%X5'!%Xb'!%Yc'[!sS4P!v#'O!%8G1O3S<DO3S<Ef0O4Q!u9+oQ9?Q<EO4S<FeQ<FQ3!&uE/62!19=$<G!'JE<62Q1!v{$H!0`h$<I!sG6uO2S<J!0`n$<K!sG6~O2S<L!0`t$<M!sG529O2S<N!0`z$<O!sG6@O2S<PQ2CO3S<Q!sG6DO2S<RQ2KO3S<S!sG6NO2S<TQ2TO3S<U!sG6WO2S<V!0b3$<W!sG6]O2S<XQ2_O3S<Y!sG6mO2S<Z!{w$Rp!$l,%1O3S<[!v26!0\J$TQ1OO3O2S<\!s^$U!s^0]!s^<W!s^+^!1Ua1S<_Q6KO2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<hO2S<!xw$jO2p!0+5$3Q<IQ<jf{!s1$KQ<ifw!s1$MQ<hfs!s1$OQ<gfo!s1$QQ<ffg!s1$SQ<efb!s1$UQ<dp+05E!s4$WQ<cfk!s1$YQ<bfc!s1$[Q<ap+05j!s4$]Q<!%px$!s4$_Q6Kp+05hQ1O!0dT2O!0d^5!{/$Q!%B}'2!%B}eo!%B}1o!%B}1o!%B}1o!%B}J<kQ8L!%u}2<H!u7&<kQ8e!sD4J!sD-!%eN$L!&u%$8!x@$l!sW4L!sW-N!sD4N!su1O!sm&m!sO4P!sO1LQ8MQ2BO1O2S<n!sT4R!sT-b!sD4T!sr7R!sr%o!sT4V!sT7Y!sT%p!sT4X!v>3<p!v>/q!sW4Z!sW-^!sD4\!sD-!u]5^!sD-4Q8UO1S<r!sL&6KO2!s$;S<seQ<seg03\6Q<k!#3B%xQ7B!$2B$]DS<tO2S<uQ!&_Z$<tQ1hQ8LO4Q2xQ!s=0mQ8e!s=6tQ<l!s=6}Q8N!s=528Q<m!s=6?Q<n!sk6^Q8b!sT6MQ<o!s=6VQ<p!s=6\Q<q!t&6NQ8^!s=6TQ8!tX7WQ<rO4Q2zQ<u!|}5!s$,S<vO3S<weS<xQ<wQ3!x5$3wQ1\!$Dl$!$+BR!s%~!s%&5wO!$+UB<y!sIC!s$CS<zO1S<{O2S<|!#ah%!#X,'JO2S<}Q1\Q2JQ!sJ%~O2S=!-}F&4L!v]$!#6@%7IO2S=1O2S=!sn'44Q!/`m,!si%=3O2S=4!t80!$Wu$0!~2$=5Q1\!s8,Q1LQ<yO1S=6O2S=7O2S=!-|M/!#7;$!sc'9!sc$!s8'Q!s[%:O2S=;!s[1!%$K+S=<Q!%H{&!s[-=O2S=>!v/1p!s[-?!#Zq'!s[-@O2S=A!#<j$=BO2S=CO2S=DO2S=EO2S=FO2S=GO2Q33Q3wQ<|!#`e~!#`e]8{Q!%pm17O!%ai-!$jx~!$jx~!$jxW!$x?c!&Mjn;pO7S=H!$@}I`!$pY+!}4%I!#Uj&=J!%h0O1Xf1Q;rO2S=KQ1\f!~+'L!#S;3!%h5+!yM~!yMkO4Q33Q=0Q=GQ33Q<}Q<~!ya~!ya~!yaS!#t2@\!$m-/!%}o$=M!z3J4!$lU/!%hv%IO2O3S=N!#[x&!z;QQ1YQ4Sf0O!-QK$=O!#79&Ef1!t&$S=P!#tw0!zJ,u!,RG&4;!#4r~!#4r~!#4r~!#4r~!#4r9!$4iE!$rI,S=Q!z7I=NQ75Q!#59'!#56T1Yf0!/:K&=RQ1\Q=PQ<{!yo:!zQ$!yr$O2S=S!y|~!y|p!#5I%2Q=FQ33Q4LQ=1!#?l~!#?le4N!&x''+03\!}|~!}|~!}|~!}|~!}|a!$Uz%M!#p-'!#p',!#@GFL!~%a!tG$!%j$$Q7I!}}:4L!ys~!yss!}s&4Q=E!}s$4Q=3!}s~!}sh!#p4,+03c!}t~!}t~!}t~!}t~!}t\!&,;046O2!$`h$!#=,,!~#+!#JhV!$WZ$0Q!/RX'O2Q!#Jj944!yV~!yVt!}W&8Q=D!s/$5Q=7!yj~!yja!$+6A:Y!$'V7=T!%;Y~!%;Y5!%9J-e!%7]~!%gF+2!zP$:4!#~]n!%6}CBO!{;%!{A~!{A_p+05g!{F&;Q=C!s/$9Q=:!#S7~!#S7~!#S7m76!#S74!zs0!#RLS!%:/%!#RQ&!&Qy7!#KK$!#cu$!yn$gO2!s5,p+06@!#GR~!#GR~!#GR~!#GR~!#GRb1g!#GRZ!se$=6!$9A+=U!#G]Y!2Rm$!#G]$=6!#R\<!%Aj'!z0'!z<~!z<w!#4z%>Q=B!s/$<Q==!#Gs~!#Gse1Y!#9=6O2!s<,!#9?$!~T~!~T~!~T~!~TH!#>X5!#@{~!#@{8!&+?[!&-Z88O6S=VQ!&+,/=U!$BMfi374__p3pB0137!v]9!#B7$:7Q1Xf9Q!&&P$\f4!#v,%W!$Az^pB1137!{z&Z!{g,O2!&&N^!v&%!#4_~!#4_dAQ6K!s/$?Q=@!|[~!|[t!$OV4!$Or,!%_V3!$Nz[<5Q9x!%1x[9wQ9|O7S=X!sg[{Q=VO7S=Y!sgC<7!#LG3!#LIa!}A>1XQ<8f4!$LZ'!}8$Z!s3&8O2S=[Q<:Q:9!}Kh!}9%5y!$LPU!}9~!}9e!|}~!|}t<2!|Ze9xQ!$W9F!|;E!{tP!#:?h!{tAf4Q<9O2Q=ZQ!{`%!#:,i!{`&u!{`~!{`~!{`=O4!$Gi5!$56-g03^RS=\!$Ga%3!$Gad60!$Ga0!s6/[!s61!$6H+!$GaG=]Q8KO2S=^!$e?$=^Q<{O2!$:`1=\Q=]Q8TO2S=_!sO&_!sO>UO2S=`!sO&`Q7I!sO;VO2S=!+6v%=a!sx>WO2S=!+5|%=b!#OE$!sO8XO2S=!%eU%=c!sO>YO2S=d!sO&d!sO>jO2S=e!sO&e!sO'!$Em4S=feQ=feg03_!s`$!$E^$61Q3SO2S=gQ7E!$kK%8KQ<{O4S=!xc$!s@0T!s@&i!s@4UQ7IO4S=j!s@4V!sZ&k!s@4WQ=6O4S=l!s@4X!s@&m!s@4Y!s@&n!s@4j!s@&oQ2zQ=gO1S=p!$DO3=qO2S=reS=sQ=rQ1OQ6KeQ6Keg03`k!{z&4!{zf1!{z21!{z21!{z21!{zJQ=pO2S=teS=uQ=tQ33g03b:S=v!$[Q$63!u;&5!u;f2!u;22!u;22!u;22!~7LwQ7Eg03cHS=xQ2vg03dTS=yQ!';z$1!2z}$!3%A$=zO3S={Q2|O4S=!s'$}Q1XQ!uh-!su$Q!sp$Q=y!'83%!$Ic$5E!sk%~O3S>0!sk%>1O4S>2!skB!'9:$dO3S>3!s^&4O4S>5!s^BdQ1pQ!u'$>6!s^&7O4S>8!$D_$>9O2S>:!$DK$!$55%;O!0Cu&2:Q=zO2Q::O2S>;!#@V6!#@P-!#@b$!#@V~!#@V0fD!&_d$><!#nY5!#_p2!%aA<3Q:MO4f3!%apA9t!sI0!s2:O4S>=!%a3X!$;$F!%Y~'96O3S>>!#gb&!#A]A!t$G!$pv-!30[&O3S>?!t24eO8S>@!%`k~!%`k%V!#bw'!#WP:5O6!#Ns[;Y!#OY0;aO8O8S>A!#DpS!#s'9!#Vc%vf1!&Vh$2Q6:Q7n!#DN$S>!+Ud%!#sO&!sS'3!'u#%!#D{-S>C!#E+?!$s%@:f6p+03ep+049O!%Oj$9!#C9,!#MA~!#MAR:_!+N9'>D!&#},y!&#}$>EO1S>F!s<&25!%X%&yQ2:!&#r$!sd+G!%y6,>HQ:d!sA,IQ6G!#@J+>G!#@?$>!+S^$!%%q'>JQ:f!s[,KQ1\!tV&2S>L!sf$!s7$!sf%Y!sf$!%yG->MQ:h!sf,NQ>E!u-':!%yF->OQ:i!sN,P!sN,>GQ25!sN,QQ2:!s=&3SQ:jQ:lQ:mQ:nQ:oQ:pQ:qQ:rQ:sQ!%|o2uQ:wQ:xQ:yQ:zQ:{Q:|Q:}Q:~Q!%z@0Q;2Q;3Q;4Q;5fE!%zL0!v8$Q6GeS>RO1S>SQ1XQ!%yX'!sD$S>T!#8q&!#R7FD!&cw'>U!+VY,!#E>%1ZQ:!+Sk'S>V!s/'W!+VY0d!&r?3>X!&>%0:!%-K0S>Y!#9d:!#\oJ!s/&A!$%%+!%uo/!$%,,>Z!#9vE4!%th$!%,m6!sI-!%t279r!s_1!#9v$[!#TfY;VQ9xO7S>\!#6PC!s=9!%tgV>?!%t\2>]!tM+!s`A>!%pM2>?!&Ym$>^Q;UO3S>_!$=b+!#_~Y|Q!%oCE!sd;=VQ!%iM/!$5VN=z!$5V'!%ri+O8S>`!#X1~:5Q>E!%hZ+>!&4F&1vf4Q24O!%gr'yf2O2f5O2S>bO!%gu+f7!#Di$f4!%gt/1Xf!&?x$!s7+!sK&!#E5'!#;40c!s5/!#Y@O!%h@$4VO2!$k0$fOQ1yO2fOp!%fq'Pf>fUf~p+03iO;S>!#9q$9i387!'C5$!%d&$8i39!s7&5!s7$9i3:!s7&!w:$3:i3;!s7&!wE$3;i3<!s7&8!s7$<i3=!s7&9!s7$=i3>!s7%20!s7$>i3?!s7&!%dl$?i3@!s7&!%e1$@i3A!s7&!%eN$Ai3B!s7&!tx%Bi3C!s7&!tx%!++Y$M!s+$!%e^$!+^L$u!s+$v!s+$w!s+$x!s+$y!s+$z!sJ-{!s+$|!s+$}!s+$~!t$$!u'%1!sz,!%gI&!s2$!%g>%!s+$!tX%!z[%!%g2%Q>;eO!&45+!%]c%=wQ8OO2S>e!+70'YQ1vQ>e!y4,O2eg03e`S>fQ=wQ={O2eQ2vp-0g03fkS>g!#La&|O3g03gHS>h!#M&,g03hRS>i!sL-S>jO4Q!sv%>jO2!&Ba,101eQ=}eQ33Q>2Q>:Q33Q6`!tf%p,1SQ=~!tg&!$,c~!$,c~!$,c9!'^F,;q!$+8O8}Q;t!}f4O!$l=/9!$#I~!$#I~!$#Ic>UQ>WQ>XQ!#?c<!xF69gQ>V!xF$!%G32!xLY!$l0K!#:$1~!#:$5!y1N=!#Bi$vf1!|F,!y@9!$l0'<!y@0c!w~-!x8%!xh%!yF~!yFF!%?Y1!#5,6LO2S>k!%?G$!#5,'k!u|,O2e!#40&0!#5$'Q!#4{'>1O3Q!#4v/Q!#4q'>1O3S>l!#4q+l!#4q4>2!#4q$5Q>9!#Z~+5D!tZ%5e!#4p~!#4p~!#4p>!$mGP!{P%=N!%M'&CO2O3S>m!{MXO!xn,=P!sr%!$m4C=!#5i~!#5i~!#5i~!#5i~!#5i2Q!#5iN=NQ:U!#5a_R!~d&=P!#RG$!#5b;!$lJ,@!#5c~!#5c~!#5c0bO2S>n!{~&!#5c&n!u},!#5c,3!#5c64!#5c=4O3S>o!#5c+o!#5c55!#5c$8!$4w%!#5c%K!tZ+5J!#ic-p!#ic~!#icVQ!#i\G!#hJ~;X!#g02!#g'/!#dfl;tQ!#dK'!#d#^5Jf<!#d#~!#d#r!,7?&>qQ!#ci'!&dh+yQ5J!&d]+!sN$!&a;->sQ!&d[%!sA$t!#ci0r!#ci%r!#ci1uQ!&dQ%!s[$vQ!#c^/!&a7%>!&a71>wQ!&dG%!s[$x!#c6+5J!#c^/yQ!&dH%!sN$z!#c^,r!&dK,S>{Q5J!s=&!#c^~!#c^$Q>SQ!#c-O!#:GE!#YB8!#a3,!#_yD!#_Z[!#^lJ!&P;$!#^P6!#\@~!#\@$!#\4/5FO2Q!#[{,!#[3ZQ!#ZW&pB2!,4]%!,4Q$3:!s+$!uB$3<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!#Y'~!#Y'_p!#Y'9dO2S>|!#Y'1|!#Y'/!#;V&6!#<?67!#<?=7O3S>}!#<?+}!#<?58e!$7C,g03ho!sr/!$1H$!su$O2S>~Q=|Q2xQ>~Q>1!s/'4!s/'7Q2zQ>~!$'/+S?0O4S?1eS?2Q?1Q7vQ7BQ7BQ<tQ3SO2S?3Q61O2S?4Q?4Q7BQ!s7$p-0f0!sM+p-0f1g03j>S?5!+I3%7EQ1=Q61Q!&;S'!$,w$;!$,we8!$,w18!$,w18!$,w18!$,wIf1O2!'j4$f!'h:$3D1si3E1kn200112i00012113D13Ei3F1a!s?%3F!s?&2i12k!}\$FS?6Q7E!vM%Q7E!vH%!$-h$O!,SV'O4S?7Q2x!vz$!sS5LQ24O4Q5>O4S?8!sN=bQ5H!sN+9!sN=d!tK4:!s{@C!s{+;!ts?5FO4Q5:O4S?<Q2zQ?4O1S?=O3S?>O3S??O3S?@O3S?AO3S?Bg03kIS?C!yA&1{Q1vQ2EQ1wQ2EQ3y!'3j,?D!#:t$?EQ1zO2!s@/FQ2;!+Ca'4:!uL+1S?Gg03n;S?H!%~-%?GO2S?I!$a6~!$a6]!#E22!#sl%!#:h'!$n[F6!$'F'!#9T8Q1!$fQ,!vb'!':n~!':ndS?J!&z1'!xq$K!#C4'!s;%!#C5&!y/$!,cK&!sP$L!#C6,?M!&z1'!sB$N!#C7/?L!#C7$?L!#C70?O!&z9'!s\$P!#C8/!s\%Y!s\$!#C8-?Q!&z9'!s\$R!#Bi+1z!#C9-?S!&z9'!sO$T!sO,?Lp!&z9-?UQ1z!s>%Q3SQ>DQ>HQ>IQ>JQ>KQ>MQ>NQ>OQ>PQ!$$E2_Q!|K+V!#Ff+?D!vW,?E!#Ff$!sN+W!vV/XQ:d!sA,Y!vU1W!vU&W!vU2ZQ:f!s[,[!vT1W!vT&W!vT2\Q:h!s[,]!v&-E!vS0^Q:i!sN,_!sN-WQ?D!sN,`Q?E!s=&!#Ff~!#Ff-fMQ>RO1S?a!vC+fH!vB$fH!vA&S?bfU!sL&c!sL,P!sL%P!sL+d!$'bN!#GN>Q!#DM-!s%2!&xV'!&yI2I!&yI'!&xR-<0!$&V&!&y&4>!$'7?!&y&6!$'o1!&}6&!&{x2<O2!tm4GO3!$+3'!$+53O3S?e!$+77!$'P,!s609!$+-3!&x|$7O2!#BM$!$?H8!s+$!sP%9O2f9!$,$,!s21!t<3!&zI%3!tk89Q;M!s\8!t8%8!tb'O4S?f!#V}Y!&yXP2!|w$g!&uT6!&w|&19O!+g=$!&ua/S?h!$'QY!$>~9;O6!u#G1aO2S?iQ75Q!$AF'O7S?j!#O[~3!&uO&!vB%?gQ7aO3Q76O3!$/_6!vX+!#@V%kO3Q?i!v[0l!v[Z!$C8K2FO2S?!#kE&!s^A?m!vm4n!vm~!vg09!vb99~O3Q?mO3S?o!$3@b!#_wFS!$F\A<!$F\G!v2a!}=/>^Q;S!'#`M!#WW@U!&{b9!vNV;!&h%,9~!&x&$?p!y}H!xb&p!|F%!$MY+`!s/&!|q%?k!'&W$76O3!&>`3S?qO8!$h'_r!s+$si3G4__x7pB013Gi3H4__x!s`$3Hi3I4__x9!s4$IpB!%>z?!s%2!&y%'4!#Bc&hf9!$7E$!#@L+rQ1Xf:!'>6%!#>R%s!#Zz+2EQ;e!#I:+!#CT'f5O2f:!so/t!#?K+9!#?K$9!sw+u!#[s/8!$9%16O2f;O2S?v!#\+'!sq+:O2f?O2!sf+f:!s^,7O2f<!tQ,!sG&;!&y]-!t<$1pO2S?wQ1vf9!s3&x!#YQ'?x!uT1!sN$Q2Ef:!'AF$!sB'!s$%!#]j1!uo$y!s;5!s+2!#^9<!&yw%pB113G!s+$H!s+$Ip!#i}01\f]!vl$!v5&OO2fBfOfVf]fAp,1SfPfWf^fGf>fUf=f\f<fcp+01XOCS?!#]d$!#_+$!#^T%i3J!$8j%!$:S$Ji3K!s7&!$:S$Ki3L!s7&!#_k$Li3M!s7&!sp%Mi3N!s7%!#^I%Ni3O!s7&!$:S$Oi3P!s7&!$:S$Pi3Q!s7&!#^^$Q!#N;$!s+$!#`+/i3R3H!$<P%Ri3S3H!#_>%Si3T2r!sd%Ti3U2q!s2%Ui3V3H!$;R%Vi3W3H!$;p%Wi3X3H!$<6%X!sk'Y3H!$<k%Yi3Z2r!sR%Zi3[2q!s2%[i3\3H!$=I%\i3]3H!$=g%]i3^3H!$>,%^!tr'_3H!$>b%!#Q9$!#b:~!#b:?O:Q!#^WC6!#^We3!#^W13!#^W13!#^W13!$ePJ?{!+UC8O2S?|eQ!s&'7vQ?4Q?6Q?8Q?AQ!#[$&!uD$3x!+SV%9Lg03o]S?!,r\&9LO2S?~!#Z<~!#Z<~!#Z<D!'?i'!#Z<Gh!#Z7~!#Z7g@!+q@~!+q@^3!'%bV!+cXB!#@\%7Q;O!#@#%!'%2Q9!-,c$vQ99!xL$!'$~~!'$~z!#4m=?{!$</$@1!+<V-O2S@2eQ!s&'!~x,9Q?@!~x+Q4VQ4S!'c{%!~w$lZS@3Q?~Q!y{~!y{~!y{;!#PLF`Q;\O3S@!$;87HO2O3S@5!#GrM@5!zq,!s7%4!t0&6!{#Q1YQ2Ef0!'>\$@7!#Bm%0!&&:$@8!tk$S@9!#CH'@!{N&1vQ@!'>O$S@:!{Y12sp!{Z~!{Z~!{Z,bO2S@;!'9k-O2S@<eQ!s&'!{Z,:Q??Q!#oV-?FQ5K!#n{'?GQ?HQ?IQ?JQ?KQ?MQ?NQ?OQ?PQ?QQ?RQ?SQ?TQ!#g12qQ>sQ>tQ>uQ>vQ>wQ>xQ>yQ>zQ!$'p1?VQ?XQ?YQ?ZQ?[Q?\Q?]Q?^Q?_Q!#dZ~!#dZ:Q?aQ?bQ?cQ!#cr~!#cr+!#aJ,!#^vD!#]OD!#\;D!#Z^D!#Y8~!#Y80;W!#Y8$!#Xw6!#S5j!#S,$!#R}$!#RuV?rQ?sQ?tQ!#QM35FO2Q!#Q<,!#OA~!#OA$Q!#NZ6!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!#MZ;!sD$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!sJ-Y!s+$Z!s+$[!s+$\!s+$]!s+$^!sz-!#LT~!#LTc?{!'@Z8O2S@=eQ!s&'!#63+;Q?>!#>g3D!#>g$Q!#>b~!#>b~!#>b[!#>T$>m!#>>M>m!#>>'!#>0U!#=~$@8Q5CO2S@>!#=t+>!#=t$!#=i~!#=i~!#=i6@;!'6q-O2S@?eQ!s&'!zQ,<Q?=!#R43!'6C$;vQ!#R/';v!$ZM~!$ZM^!$,Bg!'/%'S@@!#R7M3L!+A8~!+A8~!+A8f!#3S~!#3S6!'T5B!#j|%iQ@@!#R4X;l!~n&;k!xI$!#R4~!#R4~!#R46@1!'#S-O2S@AeQ!s&'<>!~m%O2!&}t041>S@B!sw&?{!$;7%?7Q?BO3S@CO3S@DeS@EQ@DQ63Q6y!$;/$@FQ@CO2S@GQ1IQ@Fg042JS@HQ2bg043WQ=pQ2z!$Ac%<tO!%F}%<t!,Z-&!$:S$@IQ2zQ<tO1O3!#a'&!&hG4!'lv$2Q2e!&f-4!#aQ&g!s/'j!sn4!5>u62dO1S@J!sv<!sd0!5?R0!s\H!t?2!s%51Q2!sj2S@K!s}D1!sw-1Q!sWI!tS2!4XC-2Q5Z!si3!suI1!su4!s2$!su%S@L!sxL!t`2!w'+L!sfM2!sr1!ti51Q20!su9!t#A!yI1!s//23!sp?!#hk8!#hs'2zg044`O1O5S@MQ3cQ8jO1S@NQ79Q2xQ2vQ2|!s/<79Q2zQ2v!$L=,@OQ2xQ1?!|W$Q9@!|u$!,>N'@P!sD6Z!$4A$!s<2f!s<1!s`8c!s`8k!$4A$!s<&!us1S@Qg045kS@RQ2gQ<vQ=qQ4;Q!#mNa4!#mN14!#mN14!#mN14!wa>2Q?0O5S@SO7Q!#5K$TdQ@Tg047=S@Up,2fxQ2bQ@MQ@NQ@OQ@Q!u>&?0p+068!u@`5!u@25!u@25!u@25!u@=S@VQ7{!#oi$Q2g!,sH$66Q2ig048NS@WQ8MQ2!z-$XQ!#78+d!t1%<tQ@I!s='b!sF,59O1S@Y!s7-:O1S@Z!s7-;O1S@[!s7-<O1S@\!s7-=O1S@]!s7'L!s/'N!s/'k!s/'n!s/'!t-+_!sA44Q8:!u&+84Q8;!s4+<r!s/'l!s/'q!s/'m!s/'o!s/'p!sj-B!sx,e!s=-D!t%,!tN/F!tN0G!s40H!s40I!s40J!x,%!#;<$!s$KS@^!s?;_!#3X$9]S@`O1Q@!vo$=gQ!%bs'!%bb'!%bQ'!%b@'!%b/'!%av'!%ae'=oQ!%an13!+^G$2Q<zO1O1S@a!'#g$!sJ0!#aU%!sB8h!s=859!s=9:!s=9;!s=9<!s=9=!s=9>!s=87!sk985!s=96!s=97!s=98!s=9!us98!us98!us98!u-:!us98!us98?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=%!%i~4!s$cS@b!t;$xQ={!s/&>0!s/'3!s/'6Q2zQ=!+DC,S@c!#Gg%=xQ=xO2O1S@d!sL'Q!$d/$?4Q<tO2S@eQ7E!s4%Q?<Q8k!uW%!s=0;Q8c!s=6:!,xo+!sB49Q8f!s=68Q8Z!s=67!sp/zQ@e!#>D2fO9S@gQ<E!#K5%63Q7Bg04:iS@hQ6y!'HU$2S@iQ7EQ!s9,Q!s[$O4S@jO2Q1IQ@ig04<8S@k!#=&+79!#=,%!#?K4@V!#=v'lQ!'Id&8Q@jO3dQ7:g04=?S@mQ16!+|#$!3>B$1!':3$6f2O1f1!/>Z$I!+eh$=]S@n!&Rr$Q!s/$!,Zj$@o!$8P-Q@n!2Ig$!s/%0O2!sh%16f3O1f!,l8%1000S@pQ@o!sB&4O1!t$$!sB&g04>G!5x<%3f0n2!+uQ%0012!s-%0i3`2b2pB013`i3a2b1!s2$!/5V$kS@qQ!uR4@ppB113`!s+$apB1!sO$rf0Q1<Q2hQ1QQ2gO1S@s!'cj&gO!,57&@n!sK%!uO$Q1<Q@sO2O3d!+2k%QS@tf6f5f4f3f2Q9HQ@FQ@C!s+$!#Pv&!$2Z$9!$2Ze6!#Ap16!#Ap16!#Ap16O!$2ZI@uf0O3i3b1l!vl$bS@vf1Q@H!z07lO7f0O6ON!-7<-g04>kS@wQ@ug04@6S@xQ@!vs$y!yc%XQ2uQ1IQ2vQ!5di$4A@S@zg04BNQ<vg04C\O2S@{Q@!%]u$2|O3S@|!y?$!-5q,!0b~%S@!2$M+120!tP%DeS@~!$pG%7Q@uQ@gO4!-8~:!0ew%6!0e`$SA0!-9%,!'Bu$!uA$EoSA1!uA%A2O2O1g04G7SA3Q@u!se$g04HDSA4!sJ&5O!0pH&!$@K&!-7Q$!-:a/@w!y+&:!y+f7!y+27!y+27!y+27!y+KA6Q!x+0!wS5!/Q2%SA7!wS2Q!wN+8QA6!wN@!/S~%6!/Sg$SA8!wN4A6Q!wA%QA3QA6!s|&!w/9!->hF;!t@&9!->h7!s=&O4SA9Q!->h8!$sx&O!'IE/!->H,!sC6!->H/68!&E_'8O!->H?=!->H9A:!yu1f0!yq3<!yqf9!yq29!yq29!yq29!yqL;!yqC>!yq'<!yq<:QA;!yq@<!xW&:!yq&=!yq5;!yq/;!s|&!yq3!vv0=!vvf:!vv2:!vv2:!vv2:!vvL>Q@y!/Tk$!vv11J!#=O$!v|&!0i3%SA?!v|<;QA>!v|@!0l#%6!0kh$SA@!v|+1!v|'>!v|/>!s|&!v|1!}gG?!t8&=!}g9=!}g+A!}g?<!}g?<!}gB<!}g+<!}gAA!}g;B!}g4!yi+?!yif<!yi2<!yi2<!yi2<!yiLCQ@y!/Z\$!yi46!yi-!4i#%SAD!yi<!$Lv&@!uff=!uf2=!uf2=!uf2=!ufLE!{\@@!zJ&!6%2$SAF!zM+4!{\'E!{\/E!sS%!{\3!vj57!vj-!0k/%SAG!vj<?!vj&A!vjf>!vj2>!vj2>!vj2>!vjLH!vj@!0on%6!0oW$SAI!vj+5!vj'H!vj/H!sS%!vj0!#3FF!2iY%6!2iY8!s=&O4SAJ!#3F>@!#3F>!2iMA6!2iM'6!2iM@6Ef1O2SAK!#3I6L!#3I3!yZ29!yZ$AKO3SAM!yQ<B!yQ&D!yQfA!yQ2A!yQ2A!yQ2A!yQLN!yQ@!4qy%6!4qb$SAO!xD+8!yQ'N!yQ/N!sS%!yQ1!v3/C!v3&E!v3fB!v32B!v32B!v32B!v3LP!v3@!0qQ%6!0q:$SAQ!v3+9!v3'P!v3/P!sS%!v3-!|\G!2f0%6!2f08!s=&O4SAR!|\?D!|\?!2e|A6!2e|'6!2e|@6!2e|9SAS!#<|4!xx'E!xx&G!xxfD!xx2D!xx2D!xx2D!xxLT!xx@!4u9%6!4tz$SAU!wm+<!xx&!uZ%H!uZfE!uZ2E!uZ2E!uZ2E!uZLV!zk/V!uF%!zk0!us9!0ry%6!0rb$SAW!us+=!y\$jO1SAX!sH,O4SAY!+=^'!s{/!sa3!vV+I!vVfF!vV2F!vV2F!vV2F!vVLZQ@X!vV+Z!u_&zQ@!4AJ$!v[A!3^'%6!3^'1>Q!vP%!3^'&!|`%ef0O1SA[QAYQ@qQ!#_:'kQAX!#_2&j!#_22k!#_2'AX!#_20A\!#:i&K!sP$j!5^4&<!sm$dO3QAXO3SA]Q9HQ1=QAX!~L$!u@9!4xi%6!4xR$SA^!uC+@f0!s?,O!,Y2$pf1Q2kf0O6SA_!sy;!2g|%6!2g|1?!#5Q%!2g|&SA`g04IMSAa!#6LC!0s}%6!0s}8!s=&O4SAb!#6L>JO1O1SAc!#6O:!sF&d!#6R=!&ur/O2O1SAe!#6U:!0sz9SAf!#6U-f@Q33!|^1!wJ-!uW&!wK'SA!,=-$!6I},@O3SAh!u#,1Jf@!+/H$Ai!uq,I!uQ%jO3SAk!sS3qO2SAl!u~,!sS&mO3SAn!sS3sO2SAo!v30!4}f'6!4}f%SApO3SAq!v6030!v6&!4}l5SArO2SA!t&$tO2SAuO2f0Q33QAhQAuQ33Q!6G\1@!+5E$Av!+5E$Aw!sD3uO2SAx!+5B$Ay!sD3~O2SAz!+5?$A{!uZ39O2SA|!+5<$A}!sD3@O2SA~!+59$B0!sD3DO2SB1!+56$B!u&32NO2SB3!+53$B4!sD3WO2SB5!+50$B6!sA0]O2SB7!+5&$B8O2SB9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2!~]&!w;%L!0\U%=!s|%f0!+9A,!~9%p+01ZQ31f8Q1iQ63!#hS$Q1iQ2{!zo%O6!wX$wQB?!t&3n!t&2q!s|/VQAvf8Q1n!s|-n!s|3yQB>!s|3u!s|2|!s|/RQAxf8Q1u!s|-u!s|3{QB=!s|3~!s|126!s|/NQAzf8Q1~!s|-~!s|3}QB<!s|229!s|2<!s|/JQA|f8Q29!s|,29!s|2B0QB;!s|3@!s|2C!s|/BQA~f8Q2@!s|-@!s|32QB:!s|3D!s|2K!s|'f|QB1f8Q2D!sy-D!sy34QB9!sy3N!sy2T!tw-5_QB3f8Q2N!s|-N!s|36QB8!s|3W!s|2[!uu/FQB5f8Q2W!s|-W!s|/!ss2]!ss2_!ul+}QB7f8Q2]!sp-]!sp-O!&r/1O4QAheSB@!x|$kQAtg04IgSBAQ1=Q!#6v$!#A<'L!#A<eI!#A<1I!#A<1I!#A<1I!#A<JBBg04JESBCQ@_Q2m!uf$1QAjf<Q2mO1SB!xx$1=QAj!vr$Ak!#?<&c!vk/!#9_'!3t4%!vw%!sa'cO2Q!6V'$mO2SBEf0O6i3c1!%iD$c!vd$nQAsQ!v_&l!v_&BBQ!tg&q!tg'mf<Q2qO1SBF!t+'!sz$GO6QAn!tj'd!tj2!vD%!tj8d!tj+qO2f0O6SBH!te-qQAr!te'o!te4s!te'pf<Q2sO1SBI!t#'pO2SBJO6QAq!te'e!vQ3!#<0&!3wB'6!3wB'!tt1e!tt+s!tt'!$eW$c!#<R$f:f1g04KOf1Q2{Q2{Q7:f0O5O2i3d2HrpB013d!sz$0SBL!{1/i3e3Hms!st$!&%L$Qi3f4__rc!s:$f!sb$ei3g4Hinv!s4$g!-&#$n21110000101!-#&$0!#J?$Qi3h3Hf!tE%h!sSEi2HR!sR$i!sRC!s+$1!sL'0!sL-122000i3j1!u<$3ji3k5Hacc!uQ%ki3l4Hac!uK%li3m4Hsok!s4$mi3n3Hfb!s3$ni3o3Hv!s3%oi3p5Hpin!sk%pi3q4Hsc!%6p$qi3r4Hsc!$g;$r!#Um/!/5W;pp+!/4r+!/3q2ei3s1T!v$$s!-&P'Up!/4#%!sb%lO1O2!+S},!/-M%!+Q6,!+QH'!+QZ'!+Ql'h!sS4!+RJ'!/&[,2|Q!/&V%nO4SBM!$/H'3SBNO3SBOO3SBPO3SBQO3SBRO3SBSO3SBTO3SBUO3SBVQ!-b>1BU!,&S0[QBTQ!->E1BSQ!,fS1BRQ!,3J1BQQ!,'U1BP!,'U2BOQ!+rN1BNQ!+WS-!uJ,!&SI$<=Q<<!+W=4BMO4eQ!+W,8Q!+W$9BVO3O4SBWeQBWQ!+V{$!+Vk'BMQ<DO3SBX!+UX5BXO4SBYeQBYQ!+A8$!&{m$!&ya$!%s^$!$Y+$!$Xq&!$,S2!$OPC2|Q!$OP2BZQ@QQ!$Km+B[dQB[Q!$Kh3!sN%!$Kh0!$J8;Q@WQ!$J'K!$I{'!$Is'!$Ik'!$Ic'!$I[>nQ!$FG;B\!#U&&Q@NQ@bQ@cQ!$;9,@fO9SB]QBX!#N:%63Q!$8y3!sF$O4SB^!#TS$@iQ!$8t1!va&!$8X-B^!$8X$Q!$4i9!$2X5!sl'!$2X6Q@wQ@uQ@xQB]O1SB_!$2N7Q@zQ@{QB_O!$2:'B`Q!$1{3Q!$1v0B]!#X71!$1\7QA1!tJ&a!#Y+&!$1R%QA4!s@&b!$1MIA6Q!u80B`Q!$/CB!ts5!$/%7!tk,!$/%&!tc:!ta0!$-B:!#BK$!$,}&!$+|>A;!uH5!$&rA!uH5!$&X7!uH-!$&X%!uH4!tR'>QB_!$$e,B`Q!$$HB!tR5!$$-7!tR-!$$-%!tR2!vl1A!vl?!$#&&!#~%8ACQB_!#|6,B`Q!#{q?AE!u:6!#yd7!u:-!#yd%!u:3!t@,!#yG>AH!t@6!#w:7!t@-!#w:%!t@0!vR1J!vR?!#v6&!#u28B`Q!#tv?AN!u$6!#ri7!u$-!#ri%!u$1!#ri0AP!s~6!#p\7!s~-!#p\%!s~-!u~1R!u~?!#oX&!#nW@AT!tf6!#lJ4AV!tf/!#jW%!tf/!#f0$A\QA]QA_QA`Q!#c0-!#bI:!tx%!#b%$BcO3Q!#`}6!#`U$!#`E-!#PC$!#OD'O1SBdO3SBeQAtO2SBf!#^O,BfQ!#Q1$!sD$Q!#Q+1!#Kd$B\!#O4+BdQ!#O,'BdO2O6QBe!#KZ%B!#O,2!tQ%!#MA6BcO2Q!#N{$!#NvGB\!#Nv-QBFQ!#Nd&!#MxIB\!#Mx-QBIQ!#Mf&!#Lk'!#L90!#L2-!#L&-p!#KzGp!#KsGp!#Kmg!#Kh$!#K_$!#KW$!#KO$!#KH$!#KA$!#K8$!#K0$!#K$M!#JN$!#K$;p!#J{'!-Ek-1!-Ek;!/b6E!2Ok%5!2Ok85!2OkH5!2Ok'5!2Ok@5!2OkA5!2Ok'5!2Ok@5!2OkGei3t3C8!wx%ti3u4C15!%_,$ui3v3_H4!vq$vi3w3AS6!s3$w!xh+0!y69i3x3_H!'fT$x!sSEy3_H!t`$3y!sSEz3_H!$T^$z!z?7!sS1{3_!-]m$3{!sSE|3AS!t$%|!sSE}2_!%@S$}!sR?!#Vm$~2B!%=:$~i403A!%b^$40i413A0!s3%1i423A01!s3$2i434Wlbs!s4$3i443Ww!s3%4i453UW!sN%5i463UPB!s3$6i473UT8!s3$7i483UT!sM%8i493US!s@%9i4:3US!s@%:i4;1U!s1$;i4<2Q!wL$4<i4=3Q19!s3$=!~k+!wY;4>3Q2!y0$4>!vWD4?3Q25!sS$?!#Y0C4@3Q2!s3$4@!sSEA2Q!u%%A!tTEB3Q18!sS$B!t#EC3Q2!{m$4C!sSED2Q!t#%D!y/C!#4'E4!/uO%4!/uO84!/uOH4!/uO'4!/uO@4!/uOA4!/uO'4!/uO@4!/uOGei4E3L8!xO%Ei4F2L!vY%F!x/EG4L10!w[%G!w[EH3L9!z`%H!sSEI3L!-X[$4I!sSEJ3L1!t$%J!u'EK4L!%5v%4K!t%EL3L8!sS%L!sSEM4L1!|9&M!sTEN3L7!~J%N!sSEO3L4!t$%O!sSEP3L!|:&P!sSEQ3L3!tU%Q!sSER3L5!w0%R!sSES3L4!vZ%S!sSET4L11!tV%T!}kCi4U2G!sR%Ui4V2G1!s2$V!s^+!#5|5213FpB013yi4W3SST!sY$W!yFEX3SPB!sS$X!sSCp!#;XGp!#;QGp!#:vC!tm%Y3SSS!tm$Y!sSEZ3RTC!sS$Z!w&C!#5oE3!$In%3!2:^83!2:^H3!2:^'3!2:^@3!2:^A3!2:^'3!2:^@3!2:^Ge!yD'[2A!{Y%[!yv?!w#%\2A!#<F$\!sRC!yB20!yB~!yB+]2A!|8%]!sRE^2A!s2$4^!y@f2!0/P%2!0/P82!0/PH2!0/P'2!0/P@2!0/PA2!0/P'2!0/P@2f!#<1I_3HHIpB214_i4`3Hfl!s3$`i4a3HKF!s3$ai4b3HIN!vt$bi4c4HOU!#45$c!ypEd5Hstrm!sU$d!x,Ee3H!#4d%e!sSEf3HHD!sS$f!sSEg3HPV!sS$g!sSEh2HW!sR$h!sREi2H!#4w$i!sREj3Hsp!sS$j!z]Ci4k2H!#5K$ki4l4HGR!vd%li4m2MF!s2$m!tAEn3_H!~f%n!sSEo3_H!~g%o!}sHv!sLC!y7Cp!#OMGp!#OFH4p2Zs!u4$p!sxH!#;9~!#;9/2!u`+i4q2MP!tr$q!wUEr2M!yq%r!tRHy!sLH!#>#~!#>#5s3Hsc!u;$s!sS'1!{Y<t4El!/_C$4ti4u3Eh!s3%u!xjEv3Ew!sS%v!sS=i4w3HS3!sM$wi4x3HRZ!s3$!#VhD4y2H!#4H$!w,+!#R46!u>%z4HRG!s4$4zi4{3P!#Ro%{i4|3P2!#D2$|!v-?!tB%}3P2!#;A$}!sSE~2P!t#%~!w\D503P!#S}$50!sSE13P!#J=$51!tTD522P!ub$52!t#E33P!#SP$53!t#E43P!#J<$54!sSE52P!t#%5!tT?!ws$562Hh!sR$6i573Hs!y\$57i583H!zK%58i593P17!s3$9i5:3P1!w^$5:i5;3P1!v=%;i5<3HRF!s3$<i5=4HSPL!s4$=i5>3HA!sA%>i5?3HDI!s3$?i5@1X!s1$@!u5$ji5A2m!t,%Ai5B4reg!tU%Bo").
Qed.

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

Lemma fc2A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws.
  destruct (Z.leb_spec (MIN (m6_hA X) (ds_w_size X)) (FLEFTA X)) as [GA|GA].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b1; eassumption.
  - destruct (Z.eq_dec flush 0) as [FZ|FZ].
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b2; eassumption.
    + destruct (Z.eq_dec (FLEFTA X) 0) as [LZ|LZ]; [destruct (Z.eq_dec flush 4) as [FF|FF] |].
      * destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [AZ|AZ].
        -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b3; eassumption.
        -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b4; eassumption.
      * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b5; eassumption.
      * destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [AZ|AZ].
        -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b6; eassumption.
        -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh2.fc2A_b7; eassumption.
Qed.

(** * +0xe2c (both): len = MIN(left, have) (s5, `+0xe30 bltu`), last = flush == Z_FINISH && avail_in == 0 &&
    len == left (s3; via +0xf68 when flush == 4 and avail_in == 0: last = !(have < left)); window + block_start with
    ubsan's pointer-overflow tests; _tr_stored_block(s, window + block_start, len, last), ret +0xec4 *)
Local Ltac fd_run X dirs rds :=
  run_genu (DStA6a_O.PHQ ++ [(11, EVar 36%nat); (13, EVar 37%nat); (14, EVar 37%nat); (12, EVar 38%nat);
                             (17, EVar 34%nat)])
    60%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63)]
    [m6_hA X; FLEFTA X; ds_block_start X; cs_avail_in (ds_strm X); W];
  try solve [spill_rd]; try solve [shd_close]; try solve [m_side].
Local Ltac fd_run_open X dirs rds :=
  run_open_genu (DStA6a_O.PHQ ++ [(11, EVar 36%nat); (13, EVar 37%nat); (14, EVar 37%nat); (12, EVar 38%nat);
                             (17, EVar 34%nat)])
    60%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63)]
    [m6_hA X; FLEFTA X; ds_block_start X; cs_avail_in (ds_strm X); W].

Local Ltac fd_fin tag :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [first [regM HR Hfr | reg_bit HR]|]); fr_weak Hfr ]
          | let tm := type of Hms in idtac "FIN-FD-MS" tag tm;
            match goal with |- ?g => idtac "FIN-FD" tag g end; fail ]
  end.

Lemma flen_eq : forall X, FLENA X = if m6_hA X <? FLEFTA X then m6_hA X else FLEFTA X.
Proof using .
  intros X. unfold FLENA, MIN.
  destruct (Z.ltb_spec (m6_hA X) (FLEFTA X)), (Z.ltb_spec (FLEFTA X) (m6_hA X)); cbv beta iota; lia.
Qed.

Lemma fdA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  1 <= m6_hA X <= 65535 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xe2c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLENA X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLASTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xec4)) : word)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLENA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLASTA X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 13; 14; 19; 21]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  (* fdA's walk is proved in the helper module DStA6a_Uh1 *)
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Uh1.fdA_h; eassumption.
Qed.

End Walk.
End FXG.
