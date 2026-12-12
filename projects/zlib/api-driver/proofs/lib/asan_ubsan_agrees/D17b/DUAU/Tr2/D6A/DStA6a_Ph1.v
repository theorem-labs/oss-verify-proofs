(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.    
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_Ph1 () := KReplay.lz_vm "#%P=C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DStA6a_1?DSTORED_FRAME6a!t2w<!t2,!t/p:!v;&A6a4AF!u2y4SPLA!t#vO5HREGQC56Stdlib6ZArith6BinInt1Z2le!}S>Z01!s`>t!sB<3addC!|0x9ds_w_size!tK=pow!uJ@2!~=25Logic3and00!u+y:ds_matches!v5}insert!t-y;ds_strstart!v\82eq00C8!tJ[PropExec4getrK!#7GC!#8\,!tR-4True01C9!tTZ2E1:SymEx2Expr2zw!yy=div!sC=sub!vB:x00I!tl[4LibA5ExecF7mstepsF!#8Qo6Segs6a8s6a_segs!x;fmkst!tpu7s6a_rom!#6+uJ6u3_mem!#>>;4bool00!yy_9!yy%Tac6reg_inK!t;<list!#@c-!sF81K!t{A2K!#5D;1C!|x@4BvWf!ua_7BitsLib2BR!#@:xFd!}<=mul!#5bx>ds_lit_bufsize!uPyRZ!#<-}indow!t-y7ds_prev!t+}head!t+}strm!t+y<ds_hash!#@K$!|df6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_array!#A$l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#9Z7notK!#SPB2!vDf5cell!xyi8p!#5u%!u/<3na!#='>!sE$1!{Zl6ZIface7arr_len!s~xge!#3Kh6p!#8I$!srjhea!{_aZ!#53&z!#53q6p!#8v$!tkg9zsl_inpu!#GPn<DeflBlkApi6a:zsl_outA!#W`o!#@:+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_ou!#Zi<6of_natC!#7n;length!#Y-ycs_out_!#E#{<cs_avail!#B$c!vn'5zp_in!t|y8cs!#31s!yr,5dsh_K!t%x9dsh_flush!#emx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#Dfd!|-'8z!#E\&!#Z]mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#Kt75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#d&A7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T_e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!vg_!#tW,6szwrap!#xGy!#GG'in!#k2<ltb!tMyCds!#\U-_!#k7{5UBT_dI!t%m7TrApi6a3UBT!#wNo!t#'6ubt_S1!t$|8!#Oy<modulo!tHv9ubt_strm1!t'~m8!t'v7ubt_pb!u-w8ubt_win1!#I@_@DeflSlow6_1_free6wf_wsz!s{ulbs!}Yx8apart_ijC4!zW&9micromega;ZifyClasses;rew_iff_rev!#Cp2Peano2lt!siB5mkrelI!#fb?0!|-34Znat5Nat2Z6inj_ltK!$/P:1!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!~A;>pow_po!tX'I!$0=<0!sj<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$Ba=!$%l$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$//A1!sxA=!sx0C!xo<4fin!#nV_:FillWinMem5apar!#e2,5Lists7ListDef3nth!xk=prod!$3P]!#7e'!#j,%_free:zr_!#]&%K!tGA1!$:@8or!|hB2!|JF8!sJF5!sJF3!{5E!sIF2!{XI!spF7!#MPe:fields_nth!#tyg:dsl!#O?%!svh8dsl_vals!|O+!{:%4List9nth_error!#>_m4DS6a;ds6a!$F@&!t&xw!#KBr!t&$=!t&$!$G@&!#;G;8ltb_spec!~m<8BoolSpec!$Gl]7CatExec6wbytes!$Z?:?!s<26BvBase=Z_to_le_!sc$K!#5&96Forall02I!{r_!#R[$8sidecond!$B/`!st+c_deno!{n`!$B{+3mkE!#v3;3app!t5i6NoVa!$-z`!ss,2F!$Epi3F0'K!xOo5K!#Xzh4e!#7y$!sto3!stp1!stp:!wLp1K!$f2?5Instr;branch_!sX$2!sXT5!u$p3!stf6!#AH$!utV6!|\i=symex_read_le!#n{78eq_ind_r!#@;H!$_|<9mod_small!#S%A9and_morph!sOB6eq_if!$=x88!#TU$f!t;C6mkapp2!sLB3in!#Ur68ZifyInst7Inj_Z_Z!#USDapp!$Wed3rdn!#fai2ed!$A?C1!#=FRbytes_le_to_Z!#ZPn!#iY$Sym6sh0_rd!#J/?3!#I?E6!#H&D4!#V;<div_mo!$U@<=mod_pos_boun!sMBneg!sM25!yz%PreOmega1Z;div_0_r_ext!sL>mod!sL'!uT6!#W}:3!~>D5Psatz!vQ8!sO84!vz>3Pol!$v8>1Z!t_M2!u\N2!s{K5!sOK7!tLN1!zPF7!zPE5!#S$75False!#m#o!$b[&IBs!}/$_!#dV$amemI!#HUB1!#G_e9scs!#G`n=!tj%_o!#f@$!szh7pins_okI!#B;n0!#8+jv!u\j8vb_go!#J,k8f!sup7rg!su$I!#Bql!#O^f7flat_ok!#Nk<s!#`~`!u&'sok!t5@fst!#=YJ>Riscv!sE+8store_ok!woi>!#EF$!s{'!#4v2!#pR%e!#ohEe!$03@;bv_unsigned!#BsA7!#r3%!#z3<to_na!#41i8!zi&!{`]!$vl,6acc_in!sqg<rng_acc_litZC>!#99k:!#99%Ph13FXG4Walk3FRf!t1~Walk4FRsd!u=~!u=&!#4n_7!y'%F7accs!|qb!sr'8run_accs!#QTe3cfg01!#6Re5aview!$z:j;entry!%9>$!vQg<symexF!#rG%!ude9sym!%;+%!#Yhp<!#:}fs!v\$!$@<]!sr5!y9g!vS-!#<hf3run!%?H=N00!#95@5bv_eq!#>Afreg!~:c!w5+_reg!#Ahjchang!$qu`!st-sr_pi!$uI`!#32&sr_i!#AKginv!w?i4s_pc!snf9mem!#L<d!vF+_log!$1}9x01!#`Z;tra!woh6s!$qU$3!|V%7tactics<f_equal_hel!#nG_!#5U,<!$Du$!#as$!#R}D6!$D<<o!#p'j:!%57$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_O.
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
Local Ltac obF_acc_cut :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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


Local Ltac run_geno pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in DStA6a_O.dsCAo in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_geno_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in DStA6a_O.dsCAo in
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

Local Ltac regU HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; u_norm;
            first [ f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity] ] end ].

Local Ltac u_side :=
  try u_norm;
  first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
        | rewrite !Z.mod_small by lia; lia
        | u64_side ].

Local Abbreviation HREGQ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_O.HREGQ S sp).

(* both: the registers the fin starts with at +0xd08: HREGQ's without have (x25) *)
Definition HREGF (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5928) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880).

Lemma hregq_f : forall R h, HREGQ R h -> HREGF R.
Proof using .    
  intros R h (P8 & P24 & P18 & P9 & P20 & P26 & P2 & P21 & P22 & P19 & _).
  unfold HREGF. repeat split; assumption.
Qed.

Local Ltac q_open HDI HAF HSPL HRQ regs h :=
  let P8 := fresh "P8" in let P24 := fresh "P24" in let P18 := fresh "P18" in let P9 := fresh "P9" in
  let P20 := fresh "P20" in let P26 := fresh "P26" in let P2 := fresh "P2" in let P21 := fresh "P21" in
  let P22 := fresh "P22" in let P19 := fresh "P19" in let P25 := fresh "P25" in
  pose proof HRQ as (P8 & P24 & P18 & P9 & P20 & P26 & P2 & P21 & P22 & P19 & P25);
  let HRG0 := fresh "HRG0" in
  assert (HRG0 : getr regs 8 = zw S /\ getr regs 24 = zw 2147450880 /\ getr regs 18 = zw (S / 2 ^ 3 + 2147450880)
                 /\ getr regs 9 = zw (S + 152) /\ getr regs 20 = zw ((S + 152) / 2 ^ 3 + 2147450880)
                 /\ getr regs 25 = zw h /\ getr regs 26 = zw (S + 40)
                 /\ getr regs 19 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr regs 2 = zw SP)
    by (split; [exact P8|]; split; [exact P24|]; split; [exact P18|]; split; [exact P9|]; split; [exact P20|];
        split; [exact P25|]; split; [exact P26|]; split; [exact P19 | exact P2]);
  open_m HDI HAF HSPL HRG0.

Local Ltac q_fin tag :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    split; [first [unfold DStA6a_O.HREGQ | unfold HREGF]; repeat split; regU HR Hfr|];
                    repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-P-MS" tag g end;
            match goal with |- ?g => idtac "FIN-P" tag g end; fail ]
  end.

(** * +0xb94 (both, the slide's __asan_memcpy returned): matches < 2 ? matches++ (`+0xbb0 bltu 1,matches`); have +=
    w_size (`+0xc08 addw s9`); strstart < insert ? insert := strstart (`+0xc0c bgeu`); on to +0xc1c (memory:
    DStA6a_J.u3_mem's two conditional stores) *)
Local Ltac m2_run dirs X h :=
  run_geno (DStA6a_O.PHQ ++ [(25, EVar 36%nat)]) 60%nat dirs
    [RVal (EAdd (EVar 32%nat) (ELit 5928)); RVal (ELit 0); RVal (EVar 37%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 39%nat);
     RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 40%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 31)]
    [h; ds_matches X; ws; ds_insert X; ds_strstart X];
  try solve [spill_rd]; try solve [shd_close]; try solve [u_side].
Local Ltac m2_run_open dirs X h :=
  run_geno_open (DStA6a_O.PHQ ++ [(25, EVar 36%nat)]) 60%nat dirs
    [RVal (EAdd (EVar 32%nat) (ELit 5928)); RVal (ELit 0); RVal (EVar 37%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 39%nat);
     RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 40%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 31)]
    [h; ds_matches X; ws; ds_insert X; ds_strstart X].

Lemma m2A : forall regs m1 m X h,
  DI m1 m X -> AF m -> SPLA m -> HREGQ regs h -> 0 <= h -> h + ws < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_matches X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xb94)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xc1c)) : word) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_J.u3_mem S m X) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGQ R (h + ws)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.    
  ltac2:(KReplay.run1z (kr_t_DStA6a_Ph1 ()) [] "#<R+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007JS1Eg008nS1Ff3f2f1O<g00:OS1G!s]:Q1EQ1Ff3O8g00;jS1H!sO%!sF$5flush!sN$f4O5g00=CS1I!sH&spf7f3O4g00>]S1Jg00?9S1Kf4O2S1Lg00?WS1Mg00@3S1Nf5g00@PS1O!t+$O1O2g00B0S1Pg00BMS1Q!vv/RQ1QQ11!s%-!s?&SO1S1TO1S1UO1S1VO2S1W!sr%kS1XQ1JQ1Kg00CFS1Yf7O1O2Q1MQ!s2%Q1WO2O2Q!sN-DgS1Zf8!sN+!s2$!sN6FGS1[f9!sN+!s2$!sN&f5Q!v5/=f9O4Q1Xg00GiS1\!xn%HCS1]f>g00IJS1^Q15!uY$!yR$_g00ImS1`O3S1a!uD$JIS1bp,1SO1O3!tW$\Q1=Q1]f>Q!sd,!zM+!v?,cO1S1dO1S1eO1S1fQ!s|%gO2Q1b!s[1!s%G1!s%C!wM$hO1!s$3S1i!s;5!sG1j!s,%kO1S1l!u\A1Q!|y%mO1S1nO1S1o!uO&p!uO&Ng00KSS1qp,1SQ1PQ!yZ,!v8&rO2S1sO2S1tQ1kO2S1uO1S1v!tH>!t=$w!t8&x!t8'!t0%!wE2!sQ$y!t8%zO1S1{O1S1|O2S1}O1S1~!x5D4O1S20O1S21O1S22!tE%23!tE'Q1qQ1}Q!u9$24!u9$O1S25!vXDcO1S26O1S27O1S28!t#&9!uF6!tI%:O1S2;!t,%<!t,;R!sm&=!sm$g00L0S2>!#3]%!y}2TO1S2?O1S2@O1S2A!vE$2BO2S2CO1S2D!u:>1Q!v3%EO1S2F!tC&G!wR@!s++!{#+!vz$HO1S2IO1S2J!tO%K!s,%L!zQ+2MO2S2NO1S2O!vu@!sr%PO1S2Q!ta&R!ta=!tj-!tI'S!{q02TO2S2UO1S2V!tF>yO1S2W!t>&X!y-/2U!y-&Y!y-+ZO3!vo;!~~$2[O1S2\!st&]!st$f:O1O3O2!s$3g00LMS2^Q1>!s%$Xg00LgS2_g00N5S2`p,3RNGg00OPS2ap,2fxf@!tB$<!v%-!#3>-!wj51Q1z!v-'bO1S2cO!#3=62d!u%&ef>g00PWS2fO5Q!tD'0!tD7!y342!{z$g!t,7h!t,&ig00R1S2jp,1Sf>f=O3Q2fO5O4!wf$!#8?,0Q1Nf<Q!#:y,O4Q16Q15O1S2kQ1\g00SLS2lg00SlS2mf0g00U9S2nQ2k!wa,20O1!tL$Q!s?3H!s?:1d!sX;6!sX;2Q1SO1S2o!sG12]g00UYS2pQ2k!xt$!s$+S2q!xq$V9S2rO3S2s!yo,2f1O2S2tQ1]fB!s2%uO3!#@a$i201rpB1120O2O2i211RpB0121O2f0!sj,@Q1aO2S2vQ!#;9+S2w!{m0AQ!#:a$!#8v2AQ!#8P$v!s>5xO2Q!#6u3AQ23O2Q!#643AQ29O2Q!#5E3AQ2=O2Q!#4P3AQ2GO2Q!#3,3AQ!~g$!}}4AQ!}g$!}L1AQ2]O2S2xQ1bf=!}19!sl0B!u|:B!u|:B!u|:B!u|:B!u|:B!u|:B!u|:B!u|:B!u|7BQ!#4+&>!uy7Q!#3},Q2_Q!#3s&!~P+DQ2efBQ!~d22iQ!}q&BfA!}qA@!}q22kQ!{I+!{@%Ff1O2!{='!{8,!{37D!wi:E!wi:E!wi:E!wi:E!wi:E!wi:E!wi:E!wi:E!wi7E!wi+A!wi8!sg/F!u_:F!u_:F!u_:F!u_:F!u_:F!u_:F!u_:F!u_7F!u_+B!u_5!zHDHQ2efF!zH=FfE!zHAD!zHDJ!zHMH!wO:I!wO:I!wO:I!wO:I!wO:I!wO:I!wO:I!wO7I!wO+E!wO6!se/J!uE:J!uE:J!uE:J!uE:J!uE:J!uE:J!uE7J!uE+F!uE3!ylDLQ2efJ!yl=JfI!ylAH!ylDN!ylML!w5:M!w5:M!w5:M!w5:M!w5:M!w5:M!w57M!w5+I!w54!sc/N!u':N!u':N!u':N!u':N!u':N!u'7N!u'+J!u'1!y8DPQ2efN!y8=NfM!y8AL!y8DR!y8MP!vs:Q!vs:Q!vs:Q!vs:Q!vs:Q!vs7Q!vs+M!vs2!sa/R!ti:R!ti:R!ti:R!ti:R!ti7R!ti+N!ti/!x\DTQ2efR!x\=RfQ!x\AP!x\DV!x\MT!vY:U!vY:U!vY:U!vY:U!vY7U!vY+Q!vY0!s_/V!tO:V!tO:V!tO:V!tO7V!tO+R!tO,!x$DXQ2efV!x$=VfU!x$AT!x$DZ!x$MX!v?:Y!v?:Y!v?:Y!v?7Y!v?+U!v?-!s]/Z!t5:Z!t5:Z!t57Z!t5+V!t5'!wLD\Q2efZ!wL=ZfY!wLAX!wLD^!wLM\!u}:]!u}:]!u}7]!u}+Y!u}+!s[/^!ss:^!ss7^!ss+Z!ss%!vpD`Q2ef^!vp=^f]!vpA\!vpDb!vpM`!uc:a!uc7a!uc+]!uc&!sY/b!sY7b!sY+^O1O3!v<DdQ2efb!v<=bfa!v<A`!v<Df!v<Md!uI7e!uI+aO1O3g00VYS2y!sG,fQ1a!sG$p!#nQ6f!#RR+S2z!sA3!#KK&S2{!sA3!#Dx&S2|!sA2!#?%'S2}!sA3!ty&bO1O3S2~!sE3!#:,&S30!sA3!up'S31!s>0!#5^&S32O2S33O2S34O2S35O2S36O2S37O2S38O2fUQ2yQ2zQ38fQ!s1${Q37fM!s1$|Q36fI!s1$}Q35fE!s1$~Q34f0Q2yQ30Q33fA!s1$1Q32f1f=O4!s$1!vB3!#`G$_Q1`g00W4S39!s7%O2d!zn%!wZ<!s`%fQ1`Q!s[&f!s[+l!sU;o!sU-o!sU+v!sU;w!sU-w!sU+~!sU:22!sU,22!sU'!#DX3!sU+\!sU-\!ug,!xi%!sY98!sY-8!t0+<!sU;W!sU-W!sU+!|'0!ub+R!ub-R!sR+DO!#X^3fbQ!#}LG!#|m%ffefdO<!#ju$WWS3:Q2`!#mX;1!#jj4!s%$2[!#i@13;!#iU53<!t#:!sy$3;O1S3=!s\5>!t]<!sT7?g00X^!uk=O6S3@!v81g00Z6S3Ag00ZSS3B!#5F%!tE$7O1S3CO2S3DfffeO;!vH%\8S3E!w+Mgffg00]PS3FfeO1g00_0S3G!s2&`NS3H!s2&alS3IfeO1O?!yK'CQ1OfeO1!#70,!yg+Cg00cJS3J!sG$3J!sG-!s`$3B!s?%!uJ'!#D]KjQ2efh!#9/<hfg!#9/@f!#9/Cl!#9/C!zK%3<Q3>Q3?Q!w~3Q3D!tV$;Q1XQ!wUOjfiQ3FfhO1Q3G!s,%H!s,%Ifh!wA4h!wA:Q3J!s[%!w<7h!w<8!tvRkfjQ3Ffi!tv%!s,$H!s,%Ifi!tv4i!tv>i!tv;i!tv5!y2DnQ2efl!y2=lfk!y2Aj!y2Dp!y2E!vfNmflQ3Ffk!vf%!s,$H!s,%Ifk!vf4l!vf>l!vf;l!vf6!s{/m!s{>m!s{;m!s{3!waDrQ2efp!wa=pfo!waAn!waDt!#CvG!uk$o!uk>p!uk;p!uk4!s]/q!s];q!s]1!vHDvQ2eft!vH=tfs!vHAr!vHDx!vHJ3Jfs!uM;t!uM1g00dm!#5kCvfuf=!#=k&f8S3K!sY/fv!sR'fuO8!sK%gIS3LQ2`!sB%fuO!$8S%hYS3MfuO1!s5%j6S3N!sM'p!sM,kES3O!tY+f!#C8$g00lRS3P!sz%g00m\S3Q!xu%3Pfvg00njS3Rp,1!xb$DO3Q1=g010=S3S!uy$A!sw&0O1g010VS3TQ1@O1S3UO3O1S3VQ!sP'!w4$1Q!s?%!#~B&21x!w>$!#AZ1!tP$!v21w!v2+v!v2$Q!v,%!s=$fv!xq%3Mfv!v$$Q!u{%w!sV&!sC%!uv-w!u[+!sf$Q!ul-wQ!ug3Q!u;/y!u;4!u65!{AD{Q2efy!{A=yfx!{AAw!{AD}!#7FD!v~1y!v~+x!v~/z!t_%!v~+y!v~/z!sV$y!v~5z!vm+z!v~3z!v~A|!v~G!tl+{!tl$z!tl+z!tl/{!tl$z!tl5{!t[+{!tl3{!tlA}!tlD!xjCp+01@Q2ef}!xm=}f|!xmA{!xmCp+01B!xpE!vb$}!tB$|!vb+}!vb/~!vb$}!vb5~!vQ+~!vb3~!vb@p+01A!veE!tZ%~!tZ-!vX$!t]$~!t]4!sB$!tO'!sO'!tc/!w=%!tfCB!tfB!xKGDQ2e!sr$!xN<!sD$!u}$!xT@!u%%!xWF!$,VD3M!t=%!vk1Cp,1p!t[$!vn8C!vZ/C!vn6C!vnDE!vnC!t]/D!t]'C!t]8D!tI/D!t]6D!t]DF!t]@!xKGH!xK&F!xK@F!ur$!xKDD!xKG!$'YD!v_+F!v_'E!v_8G!vK/G!v_6G!v_DI!v_A!tB5H!t-/H!tB6H!tBDJ!tB>!wyGL!wy&J!wy@J!uU$!wyDH!wyG!$%fD!vD2J!v0/K!vD6K!vDDM!vD?!sn+L!t&6L!t&DN!t&<!wFGP!wF&N!wF@!v|$M!wFDL!wFG!$#tD!up%N!v+6O!v+DQ!v+=!sl+P!slDR!sl:!vpGT!vp&R!vp@R!t{$!vpDP!vpGV!vpJR!unDU!un:fV!#V-N!sp$!v%%3!s3$SO1Q3G!s0+H!s0+I!s0&O?Q1Xg0118S3W!#6-%Ug012AS3X!u%&1QQ13O1g013OS3Yg013nS3Z!s8$4MS3[Q1C!t>&TO1O2g015eS3\!s=2O7!xw$!t4/7=S3]!t4'RQ3Y!s%$Z!#d>$^Q!t$&G!si+Q!s{&G!s{?8IS3_!s{-!sn+H!sn4H!sn1g019US3`!ss-:fS3a!ss%!w8&1S!v\&TO1O6!s\%<2S3b!s\'!sN$!sJ-4!sJ%=AS3c!sG83!sG%>dS3d!xYPV!su$!sp-<g01@@S3e!sT$!wC,!vP,!uj,!s]-5O!#E8-!|xFY!|x&W!|x@W!tr$!|xDU!|xG[!|xE!xr'WQ!zx3!yl'Q!zi/V!xw/!s8,!yg2XQ!z_0!zR1W!zR4W!si9!zM=W!zM4!si/`!si,!zC:W!zC&Q!z>+X!yu/W!z>&Q!z9%!sB4!#80$!z4QY!t`&!sk+<Q!z/1W!z/+W!z/+W!z/+W!z/4!vK/Y!w6?X!w64X!w66Y!w6?X!w64X!w66Y!w6<X!w64Y!vr/X!w61!sB4!w6WZ!t`&!sk+!w63X!w6+X!w6+X!w6+X!w61!~=G]!~=&[!~=@[!tk$!~=DY!~=G_!~=M[!y8?Z!y84Z!y86\!y8?[!y84[!y86\!y8<[!y84\!xt/[!y81!sB4!y8W]!t`&!sk+!y83[!y8+[!y8+[!y8+[!y82!vI/]!vI?\!vI4\!vI6]!vI<\!vI4]!v,/\!vI1!sB4!vIW^!t`&!sk+!vI3\!vI+\!vI+\!vI+\!vI/!|YGa!|Y&_!|Y@_!ti$!|YD]!|YGc!|YM_!xK?^!xK4^!xK6`!xK<_!xK4`!x//_!xK1!sB4!xKWa!t`&!sk+!xK3_!xK+_!xK+_!xK+_!xK0!u\/a!u\<`!u\4a!u@/`!u\1!sB4!u\Wb!t`&!sk+!u\3`!u\+`!u\+`!u\+`!u\,!{#Ge!{#&c!{#@!uT$b!{#Da!{#Gg!{#E!w^'c!w^<b!w^4d!wB/c!w^1!sB4!w^W!vE$d!sk-!w^3c!w^+c!w^+c!w^+c!w^-!u-/e!tj/d!u-1!sB4!u-Wf!sp$!sk-!u-3d!u-+d!u-+d!u-+d!u-'!ydGi!yd&g!yd@g!te$!ydDe!ydGk!ydE!w0'g!vl/f!w01h!sB/g!w0Zi!sp$!sk-!w03g!w0+g!w0+g!w0+g!w0+!te+i!te/h!teZj!sp$!sk-!te3h!te+h!te+h!te+h!te%!xmGm!xm&k!xm@k!tc$!xmDi!xmGo!xmE!vg$k!vg/j!vgZmp+01l!sk&k!vg6k!vg+k!vg+k!vg+k!vg&!tGUn!v{%!sm%l!tG6l!tG+l!tG+l!tG+lO1O5!x-F21!x-&o!x-@o!ta$!x-Dm!x-F23!x-E!vIP20!u6%!uo%n!vI$1Xg01AYS3f!sG$O1Q1X!sz&!s6+Q3Og01C7S3g!t1@!t#&oO1O8!vP$!si%!#dx+20Q!%6n'EO2S3hQ1E!#aI622!#mk@!xO0!tt$!xO$!s0%H!s0+I!s0&!xOI5!xO%23!xO?23!tm$!xOC21!xOG7!xOA!s>%f0Q!wc%2!wc23!wc'Q!w^H22!w^'4!sd%!w^-3Q!wQ=5!#r>B!t`,4!t`R3!t`'5!sd%!t`-4!t`>6!#o>>!y114!y1+4!y1+4!y1+4!y1K9!y1&7!y1@7!tk$!y1D5!y1G;!y1I!wB,6!wBR6!wB'!s'$7!wB/7!wB>9!#sZB!tNK7!tN'9!tS$!tN/8!tN>:!#px<!xh18!xh+8!xh+8!xh+8!xhK=!xh&;!xh@;!ti$!xhD9!xhG?!~sK!w0K9!w0'!tt+!w0+;!w0>=!#u&D2<!sf>>!#t|:!wn1<!wn+<!wn+<!wn+<!wnKA!wn&?!wn@?!tg$!wnD=!wnGC!wnK!vH$>!vH>A!vHI?!vH+?!vH+?!vH+?O1O5g01DP!#>QB!%Xt'ra!#>^-,2HHO<!v1$!%VC$E!sD$O2Q1J!sN&!%QY'hO1S3iO2S3jO2S3kO2S3l!sa-Kp,1SO2S3m!s5$!%K#81Q!%Jr13nO2S3oQ!s{%pO2S3q!s{'MQ1K!#oB'O2S3r!t$%!#oV+3A!tl$!x#,S3sO2!ss$O2S3t!tm/!#du'!uT$!sm$!#e-&!s[0u!s[1_!s[3_!tJ0!$IA+2S3v!sm-w!sm1R!sm3!#{f,!s[,x!s[1a!uq,y!s^'!s:&!vx02oO1S3zO1S3{!vt%|O2S3}!vt&~O2S40!t%/g01F2S4!#VD$!td-!s8+Q1Ng01G>S42g01G^S43Q1Cg01H>Q3I!ui'1O2S44O1S45g01I_!sA36O2S47!uT'48!tN/KBS49!tN-M!tN$!s8'!#`$$g01LM!s{3:O2S4;!s{+<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4C!#4m%lQ4C!#3^FF!#3^%D!#3^?D!~o$!#3^CB!#3^FH!#IlD!u3$1XQ3qQ4B!u<GJ!u<&H!u<@Hp+02G!u<DF!u<GL!u<E!u3$1XQ3tQ4A!u<GN!u<&L!u<@Lp+02K!u<DJ!u<GP!u<E!u3$1XQ3uQ4@!u<GR!u<&P!u<@Pp+02O!u<DN!u<GT!u<E!u3$1XQ3wQ4?!u<GV!u<&T!u<@Tp+02S!u<DR!u<GX!u<E!u3$1XQ3xQ4>!u<GZ!u<&X!u<@Xp+02W!u<DV!u<G\!u<E!u3$1XQ40Q4=!u<G^!u<&\!u<@\p+02[!u<DZ!u<G`!u<D!u3%1XQ48Q4<!u<Gb!u<&`!u<@`p+02_!u<D^!u<Gd!u<E8Q4<g01Ml!#B3dJQ1KQ1F!#<N%FQ1EO2O2g01OG!t'i!sN'O2S4DQ1J!s6'Q1Q!%gu$4EO2S4F!tC$Pf!tC]A!tC'g01RCS4GQ3h!#DU71Q2IO1S4HO1S4IO2S4J!uj&S]!tMU!$y;<11!%tE$4K!$xf0O1O1S4L!u,,S4M!#^0$U@S4N!#\{'4LO2S4O!s-&P!zu$Np,1Sg01VXS4QO2S4R!s=%!#EG,sO2S4S!s='!#Do-S4T!s='!#DQ'vO2S4U!s='!#Cy-S4V!s='!#CX%g01WbS4WO2S4!s?$!#Bk+!#B#$YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`!sz$PQ4_!}4Gj!}4&h!}4@hp+02g!}4Df!}4G!$xWD!u3%1XQ4RQ4^!u<Gn!u<&l!u<@lp+02k!u<Dj!u<F30!u<E!u3$1XQ4SQ4]!u<F32!u<%30!u<?30p+02o!u<Dn!u<G4!u<E!u3$1XQ4TQ4\!u<G6!u<&4!u<@4p+033!u<C32!u<G8!u<E!u3$1XQ4UQ4[!u<G:!u<&8!u<@8p+037!u<D6!u<G<!u<E!u3$1XQ4VQ4Z!u<G>!u<&<!u<@<p+03;!u<D:!u<G@!u<E!u3$1XQ4XQ4Y!u<GB!u<&@!u<@@p+03?!u<D>!u<GD!u<EXQ4Y!sv&!&3z;!#9y$+03B!$vx%1Y0S4ap+03CO!$vc$1ZNS4!#|{%3!$dG$4Q!u4%!s=,!#9r/!sB4]!sB>!#9|,!sB4!#:%,!sB4!#V`&4W!vh&C!s%$J!#:/+f1O2S4c!#V3$!%v[%4dQ47O2S4e!#ZW$f2O2S4fg01[bS4g!t,&Hf4f3O4!v{%S4h!w++000i234len'!w:$3i242P!s2%4!vL%]5S4i!tu+!#s['FO2S4jQ2>!w9%O2S4kO!sY&^LS4l!w9,!uA-9!uA0m!s:$dQ4;O2S4nQ!tg1!t_%!tY/_oS4o!we53!vi$o!w&5!s?0!#=n/3!#]}%!#W}$p!sK&D!#XX,4:!zK'O2!s$;!|XGG!|X&E!|X@E!tM$!|XDC!|XGI!|XE!{v$E!wc%!zB+F!{q9F!{q>F!{q>F!{q>F!{q>F!{q;4cQ4eQ4fQ!{=+K!{=1q!yT>Q!{&+FQ4jQ!zj&Q!ze%F!ze/4mQ4nQ!ssBo!v853!s?0!zD9F!zD3!z9+G!z9S!vQ/G!x$9G!x$>G!x$>G!x$>G!x$>G!x$ML!x$1r!x$HG!x$5G!x$6r!x$EG!x$;G!x$;G!x$<H!x$P!#39FK!#39%I!#39?I!tK$!#39CG!#39FM!#39D!xS'I!z&9J!z&>J!z&>J!z&>J!z&>J!z&MO!z&1s!z&HJ!z&5J!z&6s!z&EJ!z&;J!z&;J!z&<K!z&Q!vO/K!wg>K!wg>K!wg>K!wg>K!wgMP!wg1t!wgHK!wg5K!wg6t!wgEK!wg;K!wg;K!wg<L!wgN!~iGO!~i&M!~i@M!tI$!~iDK!~iGQ!~iMM!yi>N!yi>N!yi>N!yi>N!yiMS!yi1u!yiHN!yi5N!yi6u!yiEN!yi;N!yi;N!yi<O!yiO!vM/O!wI>O!wI>O!wI>O!wIMT!wI1v!wIHO!wI5O!wI6v!wIEO!wI;O!wI;O!wI<P!wIL!~2GS!~2&Q!~2@Q!tG$!~2DO!~2GU!~2MQ!yK>R!yK>R!yK>R!yKMW!yK1w!yKHR!yK5R!yK6w!yKER!yK;R!yK;R!yK<S!yKM!vK/S!w'>S!w'>S!w'MX!w'1x!w'HS!w'5S!w'6x!w'ES!w';S!w';S!w'<T!w'J!}NGW!}N&U!}N@U!tE$!}NDS!}NGY!}NMU!y,>V!y,>V!y,M[!y,1y!y,HV!y,5V!y,6y!y,EV!y,;V!y,;V!y,<W!y,K!vI/W!ve>W!veM\!ve1z!veHW!ve5W!ve6z!veEW!ve;W!ve;W!ve<X!veH!|jG[!|j&Y!|j@Y!tC$!|jDW!|jG]!|jMY!xg>Z!xgM_!xg1{!xgHZ!xg5Z!xg6{!xgEZ!xg;Z!xg;Z!xg<[!xgI!vG/[!vGM`!vG1|!vGH[!vG5[!vG6|!vGE[!vG;[!vG;[!vG<\!vGF!|-G_!|-&]!|-@!{?$\!|-D[!|-Ga!|-M]!xIMc!xI1}!xIH^!xI5^!xI6}!xIE^!xI;^!xI;^!xI<_!xIFg01aJ!~]'g01bkg01cF!s8'!|1$g01d_!s83f4!s\-g?Q2ng01h\S4~g01ifg01k0Q1<g01kVO2O1Q2pQ4~O1O3!vD$g01lj!sw%1g01nJ!s2&!td%fIO!$ai$g01oiS50!t:,211S51!%EX&!s%/^O1S52O1S53O1S54O1S55O1S56O1S57g022HS58O5Q!sv,Q58Q!sA$3_S59!$m'&!sF+`Q51Q57Q!s\1`!s\%Q59O!$V,F3d!|%&b!|%@bp+03a!|%D`!|%G!&;7D!uC+b!uY8c!uY-!vG%!'-z:!uW$O5!vU0eQ1NQ2CQ3|O2S5:Q57!$8}'!sO9!$6m%eO1S5;O1O2S5<Q57Q!&|k0:O1O1S5=O2S5>!sp=3{O1S5?O2S5@!sk%Q1qQ5>!&xQ$5A!'$l$5B!tZ>:O1S5CO2S5D!tU/fO2S5E!s^;!sD$F!t@-E!t@&G!t@&H!s`:2;O2S5I!zG%52S5JQ5Cg026@!$Q915K!v^A2Q1n!$:%%2S5L!v`4!vz$1S5MO2S5N!sr=2AO1S5OO2S5P!sk4!$YD%E!$;:'5QO2S5R!tiC2P!sT%S!tl%T!t#$!sC%i!s@%U!siA;O1S5VO1S5WO2S5X!w0-R!w0&!&}u$S5Z!sp>9O1S5[O2S5\!tQ'SO1S5]!sZ>!tI$^O2S5_Q57Q2!vZ;!vx%`!vR:!vX&!'&5$5a!$>u'2S5b!v\D7!sS,c!up-b!up&d!up&e!so;_O2S5f!~2$]!~H/!u1+!|e$g!uU$lQ1Cg027bS5hQ2>g028?!zF&Q4EO2S5!$~Q/Q!s5/n010!s#$20000S5j!%Jb0!s$3!#6>F!%-J%3!%-J?3gp+03!%-JC3!%-JF3k!#6>LgQ!#57>hQ!#4w$!#4^3hQ!#4K$!#453hQ!#3z$!#3n3hQ!#3c$!#3M3hQ5I!s?$K!s?5!~b$!~I4hQ!~6%!}k4hQ!}N%!}A4hQ!|~%!|h4hQ!|U%!|M4hQ!|::hQ!|/%!{Z4hQ!{@%!{&4hQ!zw7hQ!zl%!yxD!sq/i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV;i!wV8i!wVH!~NG!%4'%3!%4'?3kp+03!%4'C3!%4'F3o!~NMk!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX;l!yX8l!yXI!so/m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;;m!w;8m!w;F!}kF4!%9h%3!%9h?3op+03!%9hC3!%9hF43!}kMo!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=:40!y=740!y=G!sm/1!vx;1!vx;1!vx;1!vx;1!vx;1!vx;1!vx;1!vx;1!vx;1!vx;1!vx;1!vx81!vxD!}5G!%>N%43!}5?43p+04!%>NC4!%>NF47!}5L43!xz;4!xz;4!xz;4!xz;4!xz;4!xz;4!xz;4!xz;4!xz;4!xz;4!xz;4!xz84!xzE!sk/5!v];5!v];5!v];5!v];5!v];5!v];5!v];5!v];5!v];5!v];5!v]85!v]B!|WG!%At%4!%At?47p+04!%AtC4!%AtF4;!|WM7!x_;8!x_;8!x_;8!x_;8!x_;8!x_;8!x_;8!x_;8!x_;8!x_;8!x_88!x_C!si/9!vB;9!vB;9!vB;9!vB;9!vB;9!vB;9!vB;9!vB;9!vB;9!vB89!vB@!{yG!%E,%4!%E,?4;p+04!%E,C4!%E,F4?!{yM;!xD;<!xD;<!xD;<!xD;<!xD;<!xD;<!xD;<!xD;<!xD;<!xD8<!xDA!sg/=!v#;=!v#;=!v#;=!v#;=!v#;=!v#;=!v#;=!v#;=!v#8=!v#>!{CG!%HZ%4!%HZ?4?p+04!%HZC4!%HZF4C!{CM?!x%;@!x%;@!x%;@!x%;@!x%;@!x%;@!x%;@!x%;@!x%8@!x%?!se/A!ud;A!ud;A!ud;A!ud;A!ud;A!ud;A!ud;A!ud8A!ud<!zeGE!ze&C!ze@Cp+04B!zeDA!zeGG!zeMC!wf;D!wf;D!wf;D!wf;D!wf;D!wf;D!wf;D!wf8D!wf=!sc/E!uI;E!uI;E!uI;E!uI;E!uI;E!uI;E!uI8E!uI:!z/GI!z/&G!z/@Gp+04F!z/DE!z/GK!z/MG!wK;H!wK;H!wK;H!wK;H!wK;H!wK;H!wK8H!wK;!sa/I!u-;I!u-;I!u-;I!u-;I!u-;I!u-8I!u-8!yQGM!yQ&K!yQ@Kp+04J!yQDI!yQGO!yQMK!w0;L!w0;L!w0;L!w0;L!w0;L!w08L!w09!s_/M!tk;M!tk;M!tk;M!tk;M!tk8M!tk6!xsGQ!xs&O!xs@Op+04N!xsDM!xsGS!xsMO!vm;P!vm;P!vm;P!vm;P!vm8P!vm7!s]/Q!tP;Q!tP;Q!tP;Q!tP8Q!tP4!x=GU!x=&S!x=@!s'$R!x=DQ!x=GW!x=MS!vR;T!vR;T!vR;T!vR8T!vR5!s[/U!t5;U!t5;U!t58U!t52!w_G!&Z@%4!&Z@?4Wp+04!&Z@C4!&Z@F4[!w_MW!v7;X!v7;X!v78X!v73!sY/Y!sr;Y!sr8Y!sr0!w%G!&S+%4!&S+?4[p+04!&S+C4!&S+F4_!w%M[!ut;\!ut8\!ut1!sW/]!sW8]!sW-!vKG!&Lv%4!&Lv?4_p+04!&LvC4!&LvF4c!vKM_!uY8`!uY-p+0!%r{%!t3$!t0&!'Z=>!sG&!+,l6!sA&!'~e6!sA&!'x:6!sA%!'rC7!sA&!'Z@$!uG$!t\9!'mJ7!sA&!']53!s>&!'ZC&O2!s$1!si3d!v'Cd!v'=d!v'=d!v'=d!v'=d!v'/`!t\9!v'<d!v':d!v';!{fGf!{f&d!{f@d!w;$!{fDb!{fGh!{fD!uS/f!x,Cg!x,=g!x,=g!x,=g!x,=g!x,/c!t\9!x,<g!x,:g!x,<!sg2h!u`=h!u`=h!u`=h!u`=h!u`/d!u`7h!u`=h!u`:h!u`9!zeG!%_%%4!%_%?4h!vn$!zeD!%_%F4l!zePj!wb=k!wb=k!wb=k!wb=k!wb/g!wb7k!wb=k!wb:k!wb:!se2l!uC=l!uC=l!uC=l!uC/h!uC7l!uC=l!uC:l!uC7!y}G!%cj%4!%cj?4l!vO$!y}D!%cjF50!y}Pn!wE=o!wE=o!wE=o!wE/k!wE7o!wE=o!wE:o!wE8!sc150!t~<50!t~<50!t~/l!t~650!t~<50!t~950!t~5!yCF5!%gq%5!%gq?50!v0$!yCD!%gqF54!yCO52!w$=3!w$=3!w$/o!w$73!w$=3!w$:3!w$6!sa24!ta=4!ta-50!ta74!ta=4!ta:4!ta3!xaG!%k>%5!%k>?54!ui$!xaC5!%k>F58!xaP6!vc=7!vc/3!vc77!vc=7!vc:7!vc4!s_28!tD/4!tD78!tD=8!tD:8!tD1!x#G!%n%%5!%n%?58!uJ$!x#D!%n%F5<!x#P:!vF/6!vF7;!vF=;!vF:;!vF2!s]2<!sx=<!sx:<!sx/!w>G!%p'%5!%p'?5<!t|$!w>D!%p'F5@!w>P>!uz=?!uz:?!uz0!s[2@!s[:@!s[,!vUG!%qD%5!%qD?5@!t]$!vUD!%qDF5D!vUPB!u]:C!u],g029ip!&,_R!&,#'HO<g02;D!s\'O2g02<]!s5'f0O!%l@%p,1S!sC$>7!sC+1!te&Cg02?QS5kp,1S!$m&%lQ1K!tl$@1!sV+2!ss'!%%n'!sx$AN!sH+3!sx'Q5k!%&;+!sx%m!sx'Bk!sV+4!sx,R!sx-DF!sH+5O3Q3rg02Eb!v'&3HWF!yh&J!$op+5V!$pN$nO1S5o!x9/S5p!sP$!s8'Q!&1<75n!$th+q!s,%rO1S5sO2S5t!td$G7!tP;3O!'oR-2Q1M!s5,!&3R%!$sb$uO2!sq$HLS5v!xd^Q3Z!'@c&g02IjS5wg02JUS5x!sA-!tX%1K!tr'O2S5yg02JmS5zg02KRS5{!ws$xQ42Q1Mg02L1S5|Q3ZQ1Kg02LSS5}Q1CQ1KO2S5~!'B$'!ul'!sD&!t-+60!zO$LmQ44O1S61!&9'%45O2S62g02MRS63!$wB'64!sG&5RO2S65!&9Z&!sB$6!sB'YO2!}$+000S67g02NCS68!y{269Q!&Pi%K!s7&:!sj'mO2S6;!sm1<Q68!{Z,6=Q3mQ!sX,lO2S6>!sX1?g02O4S6@Q1RQ1rO2S6A!w''!u8$B!tL'r!wD,!uC$C!si'D!s/'E!sQ'!s_$Fg02O\S6Gg02P8S6H!t0%f1O3pB0000i252HapB0125S6IQ6FQ6GQ66!#4:,5S6JQ!tj%3iO2S6KQ!t_+3i!t_+3j!vn'S6L!s/'M!sw'!tG$3i!tG,!tA'N!sH&!sv&j!w[-!sF$OQ63!+{Z'6P!sN&2UO2Q!x9+2!x94QQ63!wJ%!s]$R!wJ$!sU'1t!sU3SQ63!$z~'6T!wr'b!t3/5d!s\3U!v4&4IO2S6V!v4,4I!v4+4J!v4,W!s/'X!v404I!v45Y!v40!sk,!v4'Z!u#$!%,=%6[!tq'>O2S6\!u&-A!u&3]!s_$!%+\%6^!sN'E!u`0G!s\3_!u`&5[O2S6`!u`,5[!u`+5u!u`,a!s/'b!u`05[!u`5c!u`0!sk,!u`'d!tI&1VO2S6e!tI,1V!{r,W!tI,f!s/'g!tI01V!tI5h!tI0!sk,!tI'iQ63!,0u'6j!sN'}!z904!vJ3kf2Q5}g02P\S6lg02QBS6mQ!}I&O2Q6BeS6nO1S6oQ6ff5Q!s3%pQ6af:!s3&qQ6Wf@!s3&rQ6LfC!s3&sQ6DQ2pg02QcS6tO1g02ROS6uQ!s3'oS6vQ1C!s3$SMS6w!s3+kS6xg02TOS6y!s;'U:S6zg02UYS6{Q6{g02V9S6|g02VYS6}!#=_$WDS6~!#7Y'70g02WgS71Q!s<&!#7Q'72O4g02XNS73O7g02XnQ!t;&Q6|O2S74g02YPf0!vE$Q2lg02ZBS75O2S76Q1\!s9&bf0f2O2Q75O3dg02[N!tM%f1O3O4S77i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5yf0i297__arith!s<$9i2:8__sat144!s8$:i2;!s8'2!s8$;i2<!s8&37!s8$<i2=!s8'3!s8$=i2>!s8'1!s8$>i2?!s8&29!s8$?i2@!sJ'0!s8$@!sP'A!s>'!t@%A!sz'B!s>'!tj%Bi2C!s8'5!s8$Ci2D!s8'6!s8$D!tp'E!s>'8!s8$Ei2F!s8'!t^%Fi2G!u`'!t^%Gi2H!s8'!u<%H!s+$;i2I!s>'!uf%I!s+$:i2J!s>'!t^%Ji2K!s8'!t^%Ki2L!s8'!v\%Li2M4cstr!s4$MO4Q5wQ5x!'YE+YQ57O1S78!~>&!#>S%1wO2S79Q5zQ!#?F0Q5|!#?$360Q78Q1w!#?1&!sb$:O<Q61Q62Q64Q67Q69Q6<Q6=Q6?Q6AQ6EQ6IQ6JQ6KQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ6UQ6VQ6XQ6YQ6ZQ6[Q6]Q6^Q6_Q6`Q6bQ6cQ6dQ6eQ6gQ6hQ6iQ6jQ6kQ!~J$Q!~C$Q!~<$Q!~5$Q!~-'!}t$Q!}|&Q!}w&Q!}r&Q6x!|S,zQ!}^$Q6|Q!}T$Q72Q!}?,!u_$;O4Q73O7Q74Q7!w<%!wT%!s2%8Q79f!xa%!xy%:!xU%!s+$<!s+$=!s+$>!s+$?!s+$@!s8-A!sJ-B!s+$C!s+$D!sh-E!s+$F!s+$G!s+$!yc&!s+$!yW&!s+$J!s+$K!s+$L!s+$MO4O@g02[mS7<g02]:S7=g02]VS7>!%Km$O2S7?Q3Zg02^6Q4L!#N8'!#Fn0O6S7@g02_OS7A!%LO%1KQ1KO4S7BO4S7CQ7=Q7?!yX+7@Q!s?%DO2Q!#Guc55!{D'ZQ55!#Ga/cO1S7EO2S7F!{::ZQ1KQ5~Q55Q7E!{0&!sX%G!{0~!{0~!{0D0!{0,!u_%H!{0DF!{0~!{0h!xo&55Q!#5$&7E!}^&I!xg9!x^%7G!#4q%!#4f~!#4f~!#4fCHQ71Q!#4[EI!xQ~!xQhS7JO@Q7<Q!#3T'55!#3O+K!#3Od!#4J%!#3T+!s7+!#;j0!|C%L!#;jK!z$'!#;_~!#;_~!#;_F!#3JEL!#3J~!#3Jg!yw+DQ7KO2g02_oS7MQ1XQ!'+y$3o!,OT$2S7N!#\2%4G!#`,$S7O!sH&4JO2S7PO2S7Q!sa&!s4%Rp+02RQ7N!xuU!xc/!y%5!xuWf=!#LY$7S!x|2p-0p-0Q1C!y,3g02`IS7TQ1Cf1O2S7UQ!#Ld+`gS7V!y<7g02aKS7W!sB;oS7X!sB7f3O6S7Y!z:@g02bSS7Z!s1%c6S7[Q1CQ13O2S7\!#;%%3nO2S7]O3S7^g02cYS7_!#CN&kO2S7`!zx&O7Q3TQ6{O1Q!uA9Q!u<9!#<\D_Q7\!t3&S7aQ!ug:4O6S7bO7S7c!tW,!t@97a!tCB^Q7_g02d@S7dQ1C!uf'RO2S7eQ10Q4HO1O3S7f!tf+gO7O8S7hO8!}y;i2N4__x1pB012Ni2O4__p!s4%Oi2P4__p!#jl$P!yZ,1Xf!#a~$Nf0!wQ&i!|R&!#e[&K!yd%jf!w}$k!s=,!|v$l!sd&2!sd$!|k$!#W,'7m!#VI,N!s+$O!s+$Pf0Q3pQ3mp,1SfJp+03RO!#MS$!#4+4!#30$!#4+~!#4+Ei2Q1H!v[$Qf0O1Q7Q!#3'~!#3'JQ!~|MQ!~m,!|MR7YQ7gO7S7n!{],!zD>!z<%!z4%!z+;7i!y?&S7oQ!y<C7O!y<~!y<q!y7,n21!%_='11000!s'$Q7RQ!#:N%yQ1JQ3}!#:N'p!#:N'!#r`,S7q!sM&!#:S$rO2S7s!sf&!s4%tp+02?Q7p!zN~!zN~!zNY!#6[@Z!s+$!#9V'|O2S7uO3S7vQ7_Q!#9FN!#87d!tA%!#7l+w!#7l$x!|Na!#7T$!uO$y!#7T&!#7@$!#76-|!#763z!|x?~Q3y!z:+!|}%?!|}~!|}pQ7s!#76~!#76~!#76Ww!z{/!ycb7y!y<&Q!y6C7q!y6~!y6~!#75<tQ4MQ!'/2P5!$k_%5!$k_?5!s'$!$k_C5!$k_F5!$k_D!'/2S5!$i<%5!$i<?5Wp+05!$i<C5!$i<F5!$i<D!'/2S5!$gO%5!$gO?5[p+05Z!u<D!$gOF5!$gOD!'/2S5!$f@%5!$f@?5_p+05!$f@C5!$f@F5!$f@D!'/2S5!+-M%5!+-M?5cp+05!+-MC5!+-MF5!+-MD!'/2S5!%zY%5!%zY?5gp+05!%zYC5!%zYF5!%zYD!'/2S5!%qG%5!%qG?5kp+05!%qGC5!%qGF5!%qGD!u3$g02dc!$lt$5mp,1Sg02f1S7{g02gA!+x%'p+05l!#aS$1SO6S7|!&8N6!s%~!s%<78O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1!s$;S8NQ2MQ53Q1Y!w$$O1p+04cQ5}Q1?Q!#s\$5{O2S8OO1g02hOS8PQ8OQ7{Q8NO3O2!sQ&1CO1Q8PQ1CQ7|!sA&O<!$r?'5mQ2N!t60O5g02hmp+05np!#fw&!xr$+04d!$rz,5nQ!&4'6!-3Y+8QO2S8R!t+$Z!si$!t+&jI!zF$!t+/np+04e!t+/oQ5>!sa$O!sF$!sa&kep+060!sa/op+04f!sa-60Q5!tD%[!sF$!sa&mCS8S!u^%60O1Q1RO2g02meS8TQ1M!s@2Q1JQ1R!s;,O2Q5h!sJ2O3!s:,1!s:&S8UQ2lQ!sy/2!sy72!sy$!#3#D68!#3#$66!#3#6lQ1B!tR$[p+065O1!w0%65O1O2S8Vg02nIS8W!sP%f2Q8W!sr&Og02oQS8X!vG$N!td&5!#k6+O2O2O3!sT$!&3>18YQ1bQ8RO1S8ZQ!sh&!tO'!v4$8Y!sY-101!#4e@64!#4eE6:!#4eA1!w7,3!w7'8S!tg&4!v8+4!v8%[!wh'!sE7!wo$!s5'!sI,!xq&!sX7O3S8\Q8V!xi-!sM$6!sM+6!tF%]!t&,6!t&+!sB&!#D<F6<!x}&:!vr$S8_!y$6!xV$!xY&:Q2OQ!xT29!xT3S8`Q!x929!tb%aO3S8bQ8`!x?00!x?B8!x?G>!x?7S8c!xB4!t^$7!vh+7!th%dg030NS8eg030oS8fg032=S8!&P;%69g033IS8hp+06;g034SS8iQ1CQ2nQ!,#Y%!s0$Q2!s9+!'Xv%!s=%!$G;'!sC%+067!s@&!vd%8!sA'!$M+,!s6&Z!sF2[!s6+pQ1CO1!-9Y-!s$%g0350S8j!s0$6=S8kg037FS8lO4S8mO3S8ng038PS8og039^S8pQ!#9`$qQ5^Q57g03:lS8rQ8pQ!#9~$sg03<:S8tQ2M!vR%uO4S8vQ2nQ8fQ!so$=HS8wQ8u!$HU$8xQ1kQ3!#vw%8tQ1KO1O4S8y!sZ%g03>VS8zQ2rg03?d!sI'!sQ/{!t,+Q8s!#:c%8pQ!#;H$|O4S8}!sH'!sn&@VS8~!si$!zR&1S90Q!sR$91!sR'{!tP+AHS92g03BVS93Q8qQ5?!$QD/4KO1S94!#9{%95O3S96Q93Q8sQ5=!sQ0!&Co+S97O3S98O2S99!u8-!t+$57Q8rQ8w!s+$sQ8tQ5=!#3-$rO2S9:!u2$kO1S9;O2S9<O4S9=!sk&92Q93Q9:Q1k!tI$1Q!-Oc%9>O3S9?Q!tB%@!tB,!sR%!wK59A!v&2!t&&!tf/8Q!xW$9B!ti&CQ1kQ!t8%D!t8&E!t8-C!t8:F!x205=!x2'JO1S9GO4S9H!tZ3!vK&W!vK7!tc&I!tc&JQ!vF%KO4S9L!vF1J!u#,M!u#&N!u#-J!u#:O!u#08Q!u#'!xy$PO4S9Q!u#:OQ57Q9IO4S9R!ul1!sk+LO1S9SO4S9T!sH'!zx&CbS9UQ9SQ!t2%V!t2-pQ8fO1O3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`O3S9aO3S9bO3S9cO3S9dO3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mg03DTS9n!#5]&!%CF'Q2Np+01Vg03EhS9oQ1CQ2!$E<$\!s2%f0O3i2R1zpB012R!#`6~!#`6\!#`0A!#h?N2MO2S9pO3S9qg03FFS9rQ9q!$&^A!#`8$!vV,1Nf0!sq&sQ9sO3!#_{$f0p,1SO!$E/$9i2S9__sat594!$Ex$Si2T!s9+!t/%Ti2U!s9+!$G&$Ui2V!s9'!$H]%Vi2W!s9+!#`d$Wi2X!s9+!$F1$Xi2Y!s9+!sr%Y!sR'Z!s?+!tF%Z!s~'[!s?+!tr%[i2\!s9+!#aq$\i2]!tr+!$,]$]i2^!s9+!uf%^i2_!s9+!$I\$_i2`!s9+!tr%`!uY'a!s?+!uF%a!s+$Ti2b!s?+!ur%b!s+$Si2c!s?+!te%ci2d!s9'5!te%di2e!s9+!te%e!s+$MQ5k!{`$PQ1RQ3AQ1_Q42!$HT$9tO2S9uO2S9vO2g03FmS9wQ2NQ9vQ5!+16$!$Rg$NO2S9xQ1M!sC%O2S9y!#|y$!s<+!t//1_O2S9zO2S9{O2S9|!t+$GPS9}Q9xQ9y!s+$|g03H9S9~!s4$xQ5}p-0Q9x!#K2$zQ!$CX%MQ1Cf!$U-$!$5f$CQ1Cg03H_S:0Q1Mf1f0O2O1i2f1y!sM$f!sS%S:1!~h%!$B=%!u<$:2Q9vQ9{g03I=S:3!t4'!s%/P!t@0!s19P!sS&!t%$g03IcS:4!tj+JFS:5Q1P!tj&4O2i2g1m!sc$gi2h1n!s1$hS:6Q1RQ1R!$L:&RO2S:7Q9uQ9zQ!tl83A!tlE3A!tl/Q!tg'Q:5Q3A!tb,!t]%!tX'8!x$%!tX'_O2S:9Q9tQ1_g03JjS::!$9o%!s%%42Q4!tO;5{!sm&42f0O1!t9&2S:;Q57Q1_Q:9O<OBOBS:<O<O6!#6|~!#6|:@Q1RQ!zc$:=!$\h+9z!$I?'9{!#tQ':!$fS%S:?!$\h/9z!$\h3:@!$\h/!sk,pB1!sF$A!#8G+:>Q6pQ6ff8!$5l$:BQ6aQ6rQ6WQ6sQ6LfF!s?&C!#8[D!#qeQ!$2&FQ!$1}$!$1r$!+ad$S:D!#y+&:EO7S:F!#z'B!$4VE!#9}'S:G!sVA9qQ71!te-<O3S:!$>C&O7!#syB!zy$!$2G&0O2S:I!$+#%3jO2S:JO2S:K!#5O+1Nf1!#;5$:LO2S:MQ1MQ:L!$qX&^O2S:N!#zi+!#;S-p+04>O2S:O!tO$!#7`$d!#7y$!#8@$!s+$\!s+$V!s+$W!s+$X!s+$Y!s8-Z!sJ-[!s\-]!s+$^!s+$_!s+$!#9[%!s+$!#9N%!s+$!#9A%!s+$c!s+$!tX%ei2i!#9,'!#:Y$ii2j!s9+!#:Y$j!s+$MO4O3O6O8Q2^Q6u!,b;$:PQ:P!vN$\Q1?Q:PO1S:Qg03KOS:R!#Bu%:!-qp&3LUS:SQ!#Q]$<Q!#QXa8Q!#QX-9!#QXA9!#QX19!#QX>Q8jO3Q8kQ8lO4S:TQ8qO2S:U!xa$O1Q57O4g03M_S:VQ:P!ya%W!${c+3NAS:Xf0O1Q:SQ:TQ8uO2O3O2i2k2bs!zK$kO2eQ!#Tp+Q8mQ8vO4eS:YQ8eQ8fQ8nQ8yQ9lg03O>S:Z!sQ'!vK$3n!#Fb$2`!$#I~!$#I_!#4_r7YO7S:[!#3w+a!$#IHS:\!$#C'Q:If1O2S:]Q7j!$#>4S:^f0Q3p!}x';O!{i%9!|O-!|a%!|s%!}o~!}oA!s+$MS:_!#L#~!#L#]!$[re7]!$OCB!$z;%nO2!$OK/!wm~!wm[!}[8!$uR$QQ2@O1S:aO2!#?m+!s4$!$b-%PQ1R!s7$S:b!#?x+c!s/%!#?u/:a!#?u2!#?r/!se,!#?r$!y?~!y?LfGQ6nO1Q:c!#37\!$CH+!#@aQ2@O!'1~$73!#>zD!#3R$!tt&7o!$:/%1!$J}$:d!v|3!#3W%f0!$J-&w!#3Q/e!yH-!zh~!zhRi!s+$!#>-%S:e!#Xd~!#Xd{!#E^W\!#E^1f!#E^G^!$BS+!#ENHf0Q9sO2S:gQ1MQ9sQ7i!#Dm%!#Y<3!wo-!#4y~!#4yQO:Q2^Q!#C}-:QQ!#Cp2!#A'&xO2!/,~%!#cN&O4Q!#A^+Q!#AY0!#ch%2O3S:h!#PA%!#A[6yO4eS:i!#A[,{Q9kQ5~!s|'S!sM$!su'S:jQ:jO3!sn4{!sn$k!sn-}Q9jQ!#b+,!#~l,68O1!s0,f;Q!#b2$!sB-!#^a'!#Ee&f0O3!u;$!#b;~!#b;~!#b;>\Q9r!$\N+!{dAS:l!v=+f0!v5%1!s>$mf0!vN&RO1!{_~!{_fQ5k!x\/!#_513O1S:nO2S:oO2S:pO2Q9w!sV-:p!#_7/!s?+O2S:q!#}c+!sQ%O2S:r!#_E$!sC3!tF/3CO2S:sO2S:tO2S:uO2Q9}Q:qQ:r!s+$uQ9~!s/$q!#_B%:q!#_BA:1!{T7!#[Y&!u',Q:pQ:tQ!#^}^!#^8':7Q:oQ:s!#^,_!#]T':9Q:nQ3CQ!#]DM:;Q53Q3!#^m&!vv%vO<S:w!#]:$x!#]:~!%</'!x9%y!#D3,s!#D3':!%?}'S:!$L=%S:{!#D'0s!#\z4|!#D-0t!#\z2}!#3FM:BQ:z!#]3-Q!#]+~!#]+9\!#[E00Q1U!#]+$~!#=P&;0!$PS-!t5l:!#DX-7S;1!#D]BS;2!z9$XQ:IQ1Mf0Q1WO2S;!%WB%7jQ1Mf!%Nj'CO2S;4!#\82S;5!#5w'UO1p+06MO!#ZE$!#\>~!#\>]!s+$!#Dt/!#[|-!#>uIsO2S;6Q2M!#Yb$3!#>s>|!#YN$!#>k;}O4eS;7!#={+91Q9i!#FV~!#FV|V!#FVX1Q7e!#=>&!#M?H\Q7_Q72!#M/I!{M$!{G$!$=N$f!$6/,!#dF0!#>&+fNO2S;!#vw$!#>/~!#>/^1J!#Dy&|O2S;9!s4&90O2S;:!z&591!z&$;!#Eo0hQ!#E9-99Q9g!z<~!z<A!#;Q$!$|O33PZS;<!xh$TQ1Cf2O2S;=f!#ZS'O4S;>!zEBg03Q8S;?!zaV!$|7$3Q\S;@!z=&!$$A$4LO2S;AO3S;BQ!s-%C!zX$!$|^$!/a=%2S;!#nQ&!$%GF;DQ7]O3Q7_Q;B!$jR4!u8\Q!u322BO2O3S;E!s6&95!s6%F!u8$!tY'!sB%5=O2S;G!#9W'!u>J!t#&7O2S;H!uI%!sB&!tC'5?!tC%I!#p0Ki2l4__x!#6O$!#I,$CQ7!{s$1NQ2>f0!w]&J!s-&Kf!$D3%:dQ;!$eG%!sU-1!v#$S;L!uw$S;M!$l4$5=!sP$!#Y:$2!u:$Q1NQ;L!u%$S;!#pc3!s+$l!#pi%,2spfr!#YF/!#3#~!#3#:!u^,!xM%S;OQ5>!uM'p,1S!wc&PQ5@O2O2e!sY,!#3`%qO2S;Q!sd$!s<-sO2S;R!y,&S!sw'Q;R!sv&T!s4$Q!xM%2!#4859O4eS;U!#3~,=Q9f!#R9-!'?-&Q5Bp+02:!#R-%5B!xa$!%jo$B!#Qx,!#GA$5BO2Q5kQ5BQ9v!#LR$!s1$g03R?S;VQ5>Q1_O2!,<X&CQ1_Q1KO3S;WO1S;X!t%'>Q1N!$+[&q!s\'S;Y!t,&!s6'Z!$Fs+g03R`S;[!t1+!#dL%!sN$\!#Mq+;Z!sB%;Z!sB$!y\'g03SGS;]!se0!tj$2S;^!se$!s7$!se%J!se$K!se1nS;_!se+;W!uA&;Y!uW$!sM+TTS;`!sM6ZQ5>!sM'!s[$!s:$1CQ;V!%gy1;aQ!vG+!s@,!vM-!sU2bO2Q5m!vH,S;cQ;[!sL3dQ!vD%6;Q1MQ5m!v<0S;eQ;]!sY3fQ!v8/5m!v8%!%pe$!sa-gQ;_!sa3h!up-b!v?-S;iQ;`!sT3j!sT,5m!$~g+!sZ+k!sk$!sC$!vO$p!%j`';l!vJ+!s;%!vE,!sK-mO2Q5l!v@/nQ;[!sG-o!v;'>!v;$l!v;2pQ;]!sT-q!v61l!v6&l!v62rQ;_!s\-s!v1-m!v10tQ;`!sO-u!v+-lp,1S!sP,v!sa$C!t:$Cf5Q5}Q6lQ!%ax%!u%$Q;\eS;wO1S;x!#KC/!sD$S;yf=Q!sE%z!|B+f!%KB$f8!sL+{fE!sL&|!sL,@O2S;}Q1Mf@!sO+~!#W}0NfB!%:=$<0O2S<1Q1MQ<0!$8@$<2O2S<3Q1XQ!s?,{O2S<4O2S<5Q9}Q<1Q<2!s+$4Q9~!s/$1!#Wb%<1!#WbD<0Q<0!#4Y%<0O!$7Q%Q!$3&$S<!#Tq'!#B9:!#As9:=Q:?Q:@Q:!%U}'!s%12nQ6tg03U:S<7g03UfS<8!#@d$VOS<9!s1%W!s9&WY!#@G&<:g03X7S<;Q1CQ8!s9$<O3Q!sc$Q!s<%7~O2!s71}O2S<=Q!s}$Q<:!s=&5!v}$>O3S<?!$S,'X`S<@Q!tZ'YLS<A!s1%Z5!u1$_O2S<B!sh&3ZO2S<CO3S<D!t@08!t%$E!s:057O2S<F!s:13O2S<GQ!t3$Q!s~,!%xj&S<HO3S<I!$Tv,Z^S<!%5I$<K!ve%Q!u#'!tK'!y`$L!s:'!uk+=O3S<M!s='G!s/'HQ<D!$'L'<JO2S<N!t#4!st+!sf+!u?2!zP$O!sq3!sn'K!s/4!t$>!sw%5O2S<P!sw+!su0N!su-!#Hi$O3S<QO!$,h0!#Ow&!#Hw$!s+/!#Ht%f7!s622!#IE%6O2S<RO4O4!sI+!#Id-!ub$Sf7!s5&!tx$T!sR-!t,,!sG%!xg$U!/43$f1!tX:!sQ%!x~$V!sr$!#Ji'O4S<W!#[eC!#K&:[JS<X!#HpT!%Dw%!{U$YQ9rQ70!#G8&6S<Z!#RuI[Q1CQ2!vm$[!sk$!#L$%[nS<\!x[$Y!sK'?O2S<]O3!s6'!vS$^!#yb,S<_!%I-}!-/|$zO2S<!%7~&S<!#^3A<`Q71Q<Y!#]{+<b!tqD!s=9!vpLZ!tG$[Q;GO3S<c!vs+Q!vn,\O3Q<`O3S<d!#W6+!vX~!y?$nO2S<!#Y'&S<f!u=HeQ7uO3S<g!%:{0<h!%Na~<[!t6+i!w3J7]O3S<j!tt2k!ttE!#RzV!t6%!vj+!sSBg!uI0!t`y!#T\/!x]%dO2S<l!#Va$<m!s-$!tW0!uYHm!u+L!stA^!#4N/S<n!ySw!%}1+2!s%O1!s%Q!&:6$!s$_S<oO2!v}0!v\Bl!{=2p!#l|D!~uG!$^J&7`O3S<!$+U'<r!t]BqQ71Q!$K#/!s$,S<s!s/%!$3>Eli2m4__x!#T=$mi2n4__x4!s4$ni2o4__x5!s4$oi2p4__x6!s4$pi2q4__x7!s4$qQ!#F=7;Wg03\QS<!+pq%S<u!#}C%3!#Mg'f7O2f5!#MY,<v!#J8+6O2S<wQ1Mf6!#J8&<xQ!sl'Q1Nf5Q5=!#X1$!st%3O2f8O2S<y!#Rr'1XQ<w!#[X%6!%Hu+S<z!#p@$!sC/nO2S<{!sF&|!#\a,f7!$=e$8!#\K'8!sq$f7O!#]027!#]W$<}!s-$!sX1nO2Q<}!sY$!v#%;!#Wl$<!/PT$JQ<oQ2>f9!sa$!s_$f9!%D]&!#L|-9!#L|$=0!#Vo$=0Q!$OU1!s+>S=1!sA8!#^K'!s+$m!s+$n!s+$o!s+$p!s+$qf0f@fMf?!#SU'!#^x+NfEf<fSf}f~p+01@p!-ze&Ip+03iO@S=!#sk-!#_A^MO4i2r2H!$B=$ri2s2H!$c=$si2t3H1!s?%ti2u2r!$+-$ui2v2q!s2%vi2w3H1!#`w$wi2x3H1!ti%xi2y3H1!sM%y!sk'z2H!u&%zi2{2r!t'%{i2|2q!s2%|i2}2H!#n6$}i2~2H!|z%~i302H!}4$!&0O%si312H4!s8$!t4%0i321q!s7$2i332H!te$33i342H!td$34i352H!sU$!$h<%!&-H$Q!#uZI5@!$P'%!#uG55B!#u?0!#vNFU!#aY$!sz<!#vC$9<!#vC@9=O4eS=3!#b,,@Q9eg03\nS=4p,1SQ4Q!s,&Q5>Q5>Q;PfQfQ!$4g~!$4g~!$4g?!#8^-;GO3S=5!#8^&=6!#v%EJf0!$on$5=O2S=7O2S=8!$=X~!$=XpQ1J!xY$5>O2S=9eS=:!$uS~!$uS~!$uSE;HO3S=;!xc$!$C4&!xRG!xP%97O2Q7iO2!xM~!xMuQ;P!#n~&4QO2S=<O2eS==!$ID~!$ID~!$ID6=6!xoA=5!$HoV=8Q1MQ=7!$He~!$HewS=>!u6$9Q1MQ5>Q=<O2O2eO<!#Ai+5AQ9!~Q$?!#u;';PQ5BO!#u/69:O2S=@!sX$Q!#tq&!#tf$=@!%er%!#9_5@O4eS=A!#9_,AQ9dQ!$cA45>!$cA$:_Q:`Q:eQ=>!$JxN9:O!$Jx:!$JY>9A!tn$B!$'h0c!$'h0EQ9bQ!#;\38R!#;\,=:Q!|\~!|\~!|\;!#;yN!#Q1$8QO2S=CO3S=!$ro'=E!}JBD!$S;[1Nf0!tB&FO2S=G!}^$F!}^~!}^{H!uJ%!yn$8R!#Jv$8R!}g71qQ8!&c;%=I!}r&J!}r/1NQ=I!#Kh%K!}}9CO2S=L!}}8L!}}=E!|5$M!{{-FQ9a!}}68R!}}3H!}}PC!}}YF!tn$N!tn-HQ9`!$%U/!%Rm+!$L:$!$rr&f9!$Th&!sB,!$Th'!sK+!$Th~!$The!%oT,!#tq/!#o/,!#pv'HO3S=OQ<!}a$P!#nw%!#ne&!#nTE4Q<VO4S=Qf2!#ls+f!sX7<Sf4!sI-!s2-S=R!s5/O4S=S!$J@Y!#[3F[Q1CQ4KO!$@O&S=T!&4l:6O6S=UO7S=V!#fb}l!tW+W!tW;7O6S=XO7S=Y!#b]_;D!$Z70!$CwJ9rQ!$<5'!#]lL!#]d$!#]\$!s+$!%w54!s%+!#\[&3O2S=Zf4O2S=[Q1XQ=Zf6O2S=\!#]K&!&xE$!s2&4O3S=]!#Y@Q!&6N0~!#Y:/!~X&R!~t/p!+eN%4;p+05RO!#94$!$\x~!$\xb!#4l'!$\Z'!s8-!$'[0!s?'O2S=^Q1M!sc2S=!+{R$Q!sC4tO2S=`!$\D$=^Q=_!s+$`Q9~!s/$^!$'`%=^!$\DE!#70-!$\D0!tm,!$\D&!$Ye~Q6_Q:yQ:{Q:|Q!$XNf!#72EOQ=P!#~r1@!$%/6CO3S=a!sP+!$#2'=b!#7P9=Q!#6p/!sC'=R!#7R-O4!#6iv!$E6%oO2S=c!#vx,!0|6%2S=d!#l_G=dQ!&FW'5sO2S=e!#q>K!#7ZD!#6Ka!#5n$!u@,!sr';1!#lr&!#5{w!%s|$S=f!$SS$5s!#hf'Lf5O2S=g!s3&7O2Q=]!s3%Q1Mf4Q!$\21!#62n!%5j%!}f%UO1f|p+03jp+04>p+05UO!&-0$!$]0~!$]0~!$]0?;6!$Ky$!$\}A9G!#e`AHO4eS=h!#Q70_!#Q70LQ9^!#FJ/!'~f%Q5Zp+01^!$Hy&Z!yH$!$>f$Z!$Hy4Z!$Gr%Z!$Hy+ZQ9vQ;VQ5RQ1_O2!$E=+5R!$E7/!sF&S=i!sj&!s6'j!#sG+Q;[!sn,!$HN,=j!#p:%j!$A{/Q;]!sU,!$At,!sU%J!sU$!$At,Q;_!sU,!$AD&=i!$Am,Q;`!sH6jQ5R!sH+=i!s:&1CQ;aQ;cQ;dQ;eQ;fQ;gQ;hQ;iQ;jQ!$E52lQ;nQ;oQ;pQ;qQ;rQ;sQ;tQ;uQ!$B^0Q;xQ;yQ;zQ;{Q;|Q!$AC$<3Q<5Q!$?R~!$9q07!#97&<!$9z6>!$94$S=k!#9j,D!#JC3EO3S=l!#:N+!sF3GO3S=m!$:q/3^O2S=nQ<IO3S=o!$;o/O2S=p!to,!tK8!t=,!$@d$8O2S=q!s:'P!sL'm!t/&r!t/2!$<z<!t>I56O2S=sQ!t#'!s}1=pQ!$<o;!$:\D!$8%D!$6X~!$6X0!#<H%QO2S=tO3S=uQ9rQ!$6J6!$$\N!#:q3o!s+$p!s+$!$$49<vQ!$#;4!tf$vQ!$#,,!#{|`Q!#{@n!s-$!#xO$s!s+$!'+]$u!s+$v!s+$w!s+$x!s+$y!sJ-z!s+${!s+$|!s+$}!s+$~p!#z@,p!#z:,!s2$!#y{$!#z5$!#zX$!#y{WX!#y{=Z!#y{WW!#y{EK!#;AALO4eS=w!#;/,NQ9]!#e@45!#e@~!#e@~!#e@s!}g%x!#V;'y!#GqAx!#e5`!}C%zO2S={Q1MQ=z!#e5~!#e5y|!#e5,5!#e5%5!#e575Y!#e&%}!#ov/Z!#dw8JO2S=~!#dw7~!#dw<NO4eS>0!{Z-OQ9\!#ov6!#dw3|!#dwOJ!#dwXO!tn$1!tn-QQ9[!#ES-!&9I,!#Tm$!s0'f!$gY&!sB-!#dw'!%Y$&!%:a~!%:ag:lQ!%9;$!u$$!%9;~!%9;l!w6+!#[A'!s8-!#[A0!s?'O2S>!$ii$!sc0S>!%,d%!sC4tO2S>4!#[A$>2Q>3!s+$4Q9~!s/$2!#[A%>2!#[AE!yR5!#[A&!tm,!#[A~!#[A{Q;2Q!%0p$!u?$!%0p%LO!%0p~!%0p~!%0pE;6Q8Q!#RfEP!#>KAQO4eS>5!#Rf0Z!#Rf0RQ9Y!#Rf/!+`&%!#6'$1f!#Rf&R!#4#+5R!%G[~!%G[~!%G[F=xQ9rQ!#>O'!#=uE!#Rs$zQ=zO3!#=\~!#=\p!#Vq%!#W]'R!&#6+65!#=g%9vO2S>6!#4m$!s<,{O2S>7!#4f$65Q>6!s+$7Q9~Q65Q65!#4f%65!#4fD!z#$!#YC&R!$mc1!ys~!ys;!#Up-!z#+!%xP&Q!%xI3!%B<^!%w;g!zf,!#F4E!%w&Q!%vb35QO2S>8O2S>9Q1MQ>8Q!%vW4Q!%vJ~!%vJd!s+$!%A2\UQ5O!#NeEI!#7@ARO4eS>:!#7-,TQ9X!#7-/!&UF+!#=m$!s0'f8!#DA&!sB,!#DA'!%v3&!#DA~!#DAp!u$$!#DA~!#DAl!w6+!#DA'!s8-!#DA0!s?'O2S>;Q1M!sc2S><!#DA%!sC3tO2S>=!#DA%;Q><!s+$=Q9~!s/$;!#DA&;!#DAE!yR5!#DA&!tm,!#DA~!#DA~!#DA%!u?$!#DA%K!#DA~!#DA~!#DAI5!#DAFS!#4#ATO4eS>>!#4#,VQ9Wf0!yJ$!#T3$SO2S>?!s4'PO2S>@!sp6VO4e!#E0/!&J?%Q:kg03^US>A!sB%O2S>BO6!s$/S>C!s71!s$7g03_6S>D!tD/!&KT%vQ9mO3O4S>EeQ>Eg03`CS>F!sB$!tt':Q:TO3S>GQ!&Pr2!&LC&!&Lk'!&M>+!sJ+!&Ms&!&NF'!&Ns'!&OF'!sS,!&PI&!&Pt'!&QI+!sJ+!&RI&!&Rv'!&SV+9!sS4!&Uz'}!sA3!&W^&Q8v!w7'!#jZ&S>H!#jk0!s$9S>I!s,%Jf0O4Q!v~+:Q:TQ>JO4S>KeQ>KQ!19%,p+06=!1lG$>L!+Ud<6=Q1gO2S>M!195$>N!sG6pO2S>O!19;$>P!sG6xO2S>Q!19A$>R!sG523O2S>S!19G$>T!sG69O2S>UQ2<O3S>V!sG6=O2S>WQ2DO3S>X!sG6GO2S>YQ2OO3S>Z!sG6RO2S>[Q2VO3S>\!sG6XO2S>]Q2ZO3S>^!sG6]O2S>_!+9j$69O1O3S>`Q6!tH$!w/$bO2S>cO2S>dO2S>eO2S>fO2S>!w%$hO2S>iO2p+01GQ2yQ>NQ>ip+01C!s4$PQ>hf~!s1$RQ>gfz!s1$TQ>ffv!s1$VQ>efn!s1$XQ>dfi!s1$ZQ>cp+05P!s4$\Q>bp+05L!s4$^Q>afj!s1$`Q6GfrQ1`!1;72!1;=2!yE$Q!&8]'=!&8]b9Q!&8]-:!&8]A:!&8]1:!&8]L>jQ8sO2!{L1>M!uD&>jQ9;!sD4O!sD,!&[w%s!+'w$9;O2S>k!sW4Q!sW1sQ8tQ1|!#>u$l!sT4S!t,3>l!t,/m!sW4U!t,62!--p$>n!sT4W!sT-q!sD4Y!sD-u!sD4[!t87T!t8%o!sT4]!u?4o!u?/p!sW4_!sW-pQ8HO1S>!tq'6GO2!s$7S>reQ>reg03aWQ>j!},&n!&ya$g03beS>sO2S>tQ!'mp$>sQ1_Q8sO4Q2nQ!s=0fQ9;!s=6oQ>k!s=6wQ>l!s=522Q>m!s=68Q>n!sk6RQ8q!sT6FQ8u!s=6QQ>o!s=6WQ>p!s=6\Q>!t&$pQ>t!{q7O3O3S>uO3S>veS>wQ>vQ2yQ!']B%M!$3s$!%$eR!s%~!s%&5rO!%$xB>x!sIC!s$CS>yO1S>zO2S>{!$8@%!#In&2CO2S>|Q1MQ2CQ!sJ%}O2S>!$zp$XQ4D!v]$!#5;%7EO2S?0O2S?!-B]$!'Mr$M!#5N+!si$?2O2S?3!t8/!#4{$2S?4Q1M!s3$Q1QQ>xO1S?5O2S?6O2S?7!tk0!#61$!~]%?!&<E$!s8'Q!s[%9O2S?:!s[1!&uL+S?!#Ks$!#6h'!s[%<O2S?=!s[1Z!t8->Q!#ik'!t8,?O2S?@!s[1[!s[-A!#M,+!s[,BO2S?C!#;i$?DO2S?!v^$FO2S?!s:$HO2S?IO2S?JO2Q2yQ3mQ>{!#R`~!#R`^\Q!&E]1>O!&E]~!&E]c!$Y\~!$Y\_Q1!%z{nYQ:EO7S?K!$TDK!'{8'!}d%L!$#1&?M!&?TO1Xf1Q:JO2S?N!%ym$!sv%O!$0m3!&?V+!yM~!yMkO4Q2yQ>~Q?J!s/$|Q>}!ya~!ya~!yaS!$[I@AQ7!'l&,!&RU$?P!z3J0Q7_Q;E!$8n+!y}OQ1JQ4Lf0O!/Ei$?Q!#7$%;LO2!z&9k!+0g$!,UE$!t$$!#4R~!#4R~!#4R~!#4R~!#4R2!$4PE!&fB'O7S?R!yoI;EQ71Q!#4q'!#4nT1Jf0!/yk&?SQ1MQ;LQ>z!yo:!zG$!yr$O2S?T!y|~!y|p!#5%$?1Q?IQ2yQ4DQ?0!#?L~!#?Le4F!+,w'+03c!}|~!}|~!}|~!}|~!}|a!&&C%E!$p6'!&2>N!+/b,!~%Z!tG$2!#?u$7E!}}:4D!ys~!yss!}s&3Q?HQ2yQ3yQ?2!#JA~!#JAf!$`v,!-Je$!uA$!}t~!}t~!}t~!}t~!}tUv!#<r1!}l+!#J5V!'oQ$!#<F$Q!#J0:y!y<~!y<t!}=&7Q?G!s/$4Q?6p+065!yU~!yUa!$lx5=b!y_+!%%bx!$ql$!&;A+=U!%hu[=TQ=XO7S?U!sg[!%%M;8O6S?VO7S?W!$r$`!%IF'DO3S?XQ71Q!&OZ+?Y!#T@T?5!%,6+?Z!$rnfi364__p3pB0136!y,91XQ=ff4!$rm'6O2S?[!s3&8O2S?\Q1MQ1Nf3!sL%W!#<Q$4!t~$!$_@7!$rvIpB1136!$r|'5t!$s#9p+06T!$rz16NO!'z8$!#38~!#38d:Q?F!s/$8Q?9!#=O~!#=Oe!#e:'UO!2~^$!&U=2!#=_~!#=_~!#=_~!#=_~!#=_8!&\</?Z!',FI?]!#=8-!&[9$Mf!#h{&^!#=:4S?_!#RR$!#kS'UO1!y&~!y&w!};&=Q?E!s/$;Q?<!#`\~!#`\~!#`\m!%0+%!+M`'?`Q7Y!#=A-a!#`2U5of0O2S?af1O2!'477f0Q5t!#7|+f|!#U-~!#U-~!#U-~!#U-~!#U-\!%5X6!#4%J!#TT3!%3C%!#3{6f0Q5p!y9~!y9r!#3f%@Q?D!s/$>Q??!#={~!#={iZ!#={0!$bH0!}J~!}J~!}J~!}JEQ?]Q!#;t-Z!#;t,!v{~!v{s!{4&CQ6!#RC$AQ?B!{4~!{4k[!{41!$M;0!{4~!{4~!{4~!{4U[!{4-!v{~!v{sO4!$C77!$1<-g03d3S?b!$C5%>!$C5b:Q!$C5-;!$C5A;!$C51;!$C5L?cQ8DO2S?dO2Q1MQ?dQ>zO2!$7F1?bQ?cQ8EO2S?e!sO&e!sO>FO2S?f!sO&fQ7E!sO;GO2S?g!sO&g!sx>HO2S?h!sO&h!#X-$!sO8IO2S?!,H&%?i!sO>JO2S?!%CU%?j!sO>KO2S?k!sO&k!sO>LO2S?l!sO&l!sO'!$BF6S?meQ?meg03e=Q?cQ!$B=$5{Q1CO2S?nQ7A!'1W%8DQ>zO4S?oQ2nQ!s@0E!s@&p!s@4FQ7EO4S?q!s@4G!sZ&r!s@4HQ?5O4S?s!s@4I!s@&t!s@4J!s@&u!s@4K!s@&v!s@4L!s@&wQ2pQ?nO1S?x!$A|5?yO2S?zeS?{Q?zQ1`Q6GeQ6Geg03fL!|v&?!|vc;Q!|v/<!|vB<!|v2<!|vLQ?xO2S?|eS?}Q?|Q2yg03g[S?~!$VD%>!uH&@!uHc<!uH0=!uHB=!uH2=!#3@L@0Q7Ag03hiS@1Q2lQ96Q2rO4S@2O4S@3Q1XQ!uU-!sU$Q!sP&3Q!+2~$9>O3S@4!s^&5O4S@6!s^?8!sP&7O4S@8!sP??!sP&9O4S@:!sP?D!sP&;O4S@<!sP?M!sP&=O4S@>!uVBsQ2MQ8QO3S@?Q7!uQ$@O4S@A!s^D8QQ97O3S@B!s^&CO4S@D!$CF$@EO2S@FO2S@!s5$HO2S@IO2S@!$CA%!#4@$5@O!%7k$OQ:NO2!#Q7~!#Q7~!#Q79!$8=QI!#~IV!$8++N!$8+DD!#DL~!#DL~!#DLd@!'rJ'@!,]t,5^!#;M$1K!z>$!v^%S@!,]t&@!,]t05^!'B{3@!,]t0:!wK15S@O!z8N:BQ@L!z8$!%iS2!z>Z!$8dJFQ7_!$~|,!z>PS!}v$M!uq3!z>,!$8F,G!z>0d!x|-!y6%!yf%!zD~!zDF!$qy1!#At+!%Cn$@0!'+^$@P!'+#%!sD$NQ@P!'+n$!%%g$eg03j5S@QQ@0Q96O2eQ2lp-0g03k@S@R!#6G%@2O3g03k]S@S!#6h,g03lgS@T!sL-S@UO4Q!sv%@UO2!+P|0eQ@3eS@VQ2yQ@6Q@J!#6`+!3ai%N!&-A$@W!&-$$@X!u/,W!%Gv$:NO2S@Y!}:7!}4/!}F%!}:S3!tP'Q9x!,_A+@W!#vL0!#7QRf>!+&7$@ZQ6WfA!s3&[Q6LfE!s3&\!%r{5!|W3!&&O63!&&30Vf3!%rA,!s2-!&q4;3Q;=!sQ3S@]!#c:C!#},V!&^\,<[Q9pO3S@!&GM'!#~/_!t$%!'MY-!3pq&O3S@_!t24aO8S@`!&m2[<f!$$Q:5O6!$&8[<i!$&v0<rO8O8S@a!$#PS!%s:9:MQ66Q7l!#9+&b!{5&=[Q=\!}>+f3!%QY%!{Y/S@c!#~|?!%rn?@Wf<p+03mp+04AO!'HW-d!#5@,!#5R$!#6T~!#6TJMQ;V!#4:+d!'9W,s!&`i$@eO1S@f!s<&2N!%ow&sQ@W!%ol$!sd+g!&d5,@hQ;[!sA,iQ6!&-i+Q@!#Tf%@g!sE$!#=|+jQ;]!s[,kQ1M!tV&2S@!-ZT$!s7$!sf%J!sf$!'2y-@mQ;_!sf,nQ@e!u-&@W!'2x-@oQ;`!sN,p!sN-gQ2N!sN,q!s_$!s=$!%p:~!%p:$fE!'3~0!#n`$6CeS@rO1S@sQ1XQ!'3/'!sD$S@t!#8l&!#BnE@KQ@MQ@NQ!#A9<!$0l'!$0o3!&'E6!%nJ+!s/%n!''O2!&'1'@u!#8&7!#7G05!s622Q<TO4O4!s?+!&;V'5!#8I,5!#8IE5Q<V!sQ3S@v!#t]Y<a!$7~$@w!#5UC!s=9!''1V@_!'&~2@x!#DzH@^!&~~2@_Q7\O3S@y!'#%$@z!#E>+!#7wX?VQ!&}f]!#9X99O6S@{Q!&|qF!t#Q:O6S@|Q!&u[/!$;mH!'P%%>O2!&{Q$!#Hp'S@}!&tl%@~!%s4a!#:q&B0136i374__p4!s4$7!}U?=gQ@eQ!&tZ'A!3$S'Nf4Q2MO!&sl'sf2O2f6O2SA!'D:'Q1Xf8!#EU$f5!,=b-Q1Xf:!s?,n!s?0<Q1Jf5!s7+!sK&!#F:'!#<D-!td'!s;3!$<N<o!#<\-pB1136!s+$7!#m+$<oQ4OO2SA3Q3m!$wk$fO!#7w$A4fO!&r=5Pf>fUp+01Ep!2hQ%40O>SA!,9K%i387__sat1!wq$38i39!s7&8!s7$9i3:!s7&9!s7$:i3;!s7%!%tV%;i3<!s7&!&oR$<i3=!s7&!%tr$=i3>!s7&3!s7$>i3?!s7&!%u0$?i3@!s7&!tg$3@i3A!s7&!y`$3Ai3B!s7&!tx%Bi3C!s7&!tx%!,:w$M!s+$!%wN~!%wNQQ@Ye!#N}8xO2SA6!,U`'JQ1NQA6!y`,O2e!#N$&4!#Nx'Q!#Ns+5O3Q!#Nn/Q!#Ni+5O3SA7!#Ni'A7!#Ni56eSA8Q2yQ@8Q@IQ2yQ6\Q!%o_$:NO2SA9!#^F~!#^F~!#^F9!+C4,!#K5E!&r#'!#W-O:]!#H7+1!']0%SA:!~Y4O!$}%/@O3SA!$G<~!$G<c!xy~!#C$E!#];~!#];&!$|wI!&r]$!#;I+A<!#]>PN!#9%%1!&rn$!|x%=!y69!$|j'CO3SA!,IH$!#]J~!#]J~!#]J%sO2SA?!'f1/QA?!v&/@!#5N+98!#5N67!#5N=7O3SAA!#5N+A!#5N58eSABQ2yQ@:Q@H!#ls,B!t`%=?!tX&C!#\sx!#5V\fD!#\=$AD!#\=E!#['~<c!#Yi2!#Yd/!#WylA:Q!#Wm'!#WI^5A!#WI$l!#6l$!#WI-c!{E-!#6i~!#6iL!'iq%!|9$EQ!#W,'!'i^+sQ5A!'iS+!sN$F!#W,,AGQ!'iQ%!sA$H!#W,/AF!#W,$AF!#W,0AIQ!'iG%!s[$JQ!#Vz-!s[%J!s[$!#Vz-AKQ!'i=%!s[$L!#VR+5A!#Vz-AMQ!'i>%!sN$N!sN,AF!'iA,SAO!s_$!s=$!&H6~!&H6%@sQ!#VJ~!#VJ2!#Uf,!#T5D!#Sn[!#S$J!'S$$!#Rd6!#O3pp!#O'F!#Nw05=O2Q!#Nf,!#MWfQA!,_-,!+|T$!+|G$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!#K5~!#K5^AC!#K589:O2SAP!#K51P!#K569?!#<e69!#<e=9O3SAQ!#<e+Q!#<e5:eSARQ2yQ@<Q@G!#<e+=K!#<e%J!#<e%S!#rZz!&{G%!tF&8RO2SAT!#re+=I!#re`Q@ZQ6WQ@[Q6LQ!#rPG!#q>~!#q>'=CO3SAU!#=G~!#=G,!#Lk,8QO2SAVO2SAW!#=\h=I!#n#~!#n#z!'&V&AX!#=b+8!&^b's!z6$Q5k!sN,Y!#=b-ZQ;[!sA,[!#=b0Y!#=b%Y!#=b1\Q;]!s[,]!#=b0Y!#=b%Y!#=b1^Q;_!s[,_!#=:+=I!#=b/`Q;`!sN,a!#=b,YQ8!&^o'SAb!s_$!s=$!#=b~!#=b~!#=b<!~/&!&^u0=s!&\a2!&^4+OO3Q=n!#m?&!&^}=F!'wZ+!&r-'?Q!'u?+!&\K'!#m~'Ac!#3X'!&\>f!#lo<@{O7SAd!#@#~1CQAU!#@#:!u#Q@|!#keu;O6SAe!#keG!'eC[!tI:<O6SAf!#l/0!#kG&O8SAg!&_Yj!#CJV!s%%!'`V$<wf8O2SAh!#C]/5Q8Q!#kV-!'`D&Ai!#kV-;Q!'`1%f=Q<|O!'^q&9Q1KO3Q1Xf@Q1Jf7!#kE07!#kE>!#4=&j!sA8!#DxB!&aA%!#E+:f0Q!#kR'A4fBfOfA!#kL7G!#kN31P!#kS$BSAk!wh$!#Ep~!#Ep~!#EpKS!#Ep9CO2SAl!#Ep1l!#Ep7D!#Ep6;!#Ep=;O3SAm!#Ep+m!#Ep5<eSAnQ2yQ@>Q@F!#[W,!+<m%=}!#Ep%o!#[W~!#[WVQ!#[P&!}6&!$8a8!#~O&!#~e82!$80$!''kP!#Em[=u!#E_?!#:1QiQ7b!$5h3!#5WK!$u7'CQ>9!#Ex+1XQ7lf3!#JG'1Nf2!$5I5!#3C3!#lA+Q5YfH!#\X$!-13-!#\X~!#\X\!#CO&p!#\X,!#Et,5Y!&}M+!sN$q!#Et-r!&}P&!sA$s!#Et0q!#Et%q!#Et1t!&}V&!s[$u!#Et0q!#Et%q!#Et1v!&}\&!s[$w!#\X,!+Fr-SAx!&}b&!sN$y!#Et,q!&}e,SAz!s_$!s=$!#Et~!#Et~!#EtB!#DFq!#D#~!#pi$u!#D#:!#@j~!#@jM!#@`-=vQ!#@H,!#?DxQ!#>X~!#>X~!#>XRo!#>X9JO2SA{!#>X1{!#>X7M!#>X6=!#>X==O3SA|!#>X+|!#>X5>eSA}Q2yQ@AQ@EQ!&,2$9xQ1JQ8R!tP&!u-&!$b]$2SA~Q!/+I%3mDSB!-$h&>Q2O!&FR$75O3SB1!$a\~!#|ApQ!$&KX!&[=C!,R}B=D!$Zm0!&ZkM:MQ1JQAV!wi&!}F/!,R/+CO2SB!&Mb~!&MbuQ2yQA~QB1!%#h~!%#h]!y>3!#E&%!yC+!x_@9pQ7_Q=C!#DP&!x[:QA~!,GH~!,GHdg03nDSB3!~Y,NQ53!$5c~!$5c~!$5cD:G!$59R:M!#;i3OQ!$4o~!$4o~!$4o~!$4o~!$4oY!#mo$9q!$IM%3CO2SB4O3SB5!$kE]!$5,%Q:L!sx$!#Zj0!y:-!$4s~!$4suQ5wg03oYSB6!-%4'5!#Pi&!/XI&!v`$7!/%B+B6Q42Q1Jg0403!s]+!/%D-3Q3CQ:vO<!#8U~!#8U~!#8U>72Q7_QB4!#8UBB7!,Xw~!,XweB8O4SB9Q1=!#DR&Ng040USB:Q1<f0O2SB;!#S&$B;Q1NQ2NQ:nO2SB<O2O2p+04bf1g041?SB!sj,Q!se%1O2SB>O2SB?!sh$>QB<O2SB@!#Ei$!s<+!s~%3CO!%4y$BAQ9}QB?QB@!sJ3!,?l-CO1SBBO2SB!}D$0QB?O1!&kO@B>QB>!&kA%!tg%DQB<QBC!,B99!t?0!s1:!'#`$!,xJ61N!,xJ$SBE!,xM3BFQ!,{r$:2Q:nQBBQ:wOBO<O6f0O4QBA!|E~!|E_!uS%!#`S3>!$_YY!#BK@qQ!%qi/!sS@;DQ71QB!$L@'7!#IRB!~?A\!tIT!'Dw,SB!#?UH!,+^&!|E%9s!,+I$Mf1Q1NQ9s!#6u%H!#O%+f1f!s2$Mf2Q:d!|;%I!#Ty4f0!}7&LO2p,1SfJO3SB!-iQ$!#48~!#48]i3D3Hx!#T:$DO2i3E2HxpB013E!|w%O8!%GH2Q!$G~$2MO2SBK!#T'+?!#RD$BL!#R\,!#RQ&Q!#RL,1bQBKO1g041fSBMQ2>Q8Q!,A<%!#Rc%!#Tm%!#TM0?O4!#Tu4@!#Tu=@O3SBN!#Tu'BN!#Tu5AeSBOQ2yQ@D!%RA%1XQATQA9!#Tm'!%7l$2SBP!uB58Z!#Th-Q!#Th~!#Th~!#Thl!#lVF!+6G'BRQA<!#TkNAWQA=!#D+0Q!#TV~!#TVzBPQBQ!#C#~!#C#~!#C#>=CQ7_Q;!/EECBP!#C#~!#C#dQ!#TQ,!'Pi$!#TQ~!#TQ~!#TQCBR!#TQRAW!#TQ~!#TQ~!#TQ~!#TQ~!#TQr=DQ!#TF$S!#TFeAV!#TF~!#TF~!#TF8!#NU-8RQ!#NF08R!#NF%T!#NF,QB!sV/>O2SBU!#N7&TO2SBV!#N7%U!#Mk+8R!#N7,WQ9}QBUQBV!sJ3!#N#$X!#N#%U!#N#HBDQBTQBX!#Mt_BFQ8RQ8!'Jy&8RO!#MH8W!#MH~!#MH~!#MHm!#nN$!#MHPS!#MH4!#L,W=F!#L,/=F!#L,%YO2O2Q!#Km6Q!#KY~!#KYdp!#KR%!#KLABLO2QA!#Wy&P!#K-8LO1Q!#K%$97!'[X%!#K%>B!#K%6C!#K%=CO3SBZ!#K%+Z!#K%5DeQ1`O4SB[!%n40g042FSB\!t$/!%gd$!t'$O2SB]Q@2Q2nQB]Q@5!s/'7!s/'9!s/';!s/'=!s/'@!s/'!{h$B]O1SB^O3SB_!%a?0SB!th$aeQBaQ8eQ7>Q7>Q>sQ1!yZ$b!/#6$BcQBcQ7>Q!s7$p-0f0!sM+p-0f1g043USBd!-tI%7AQ1=Q5{!'OY&!'4j&F!%dAbBQ!%dA-C!%dAAC!%dA1C!%dAKf1O2!-X|$f!-W<$3F1si3G1kn200112f00012113F13Gi3H1a!s?%3H!s?&2f12h!{$$HSBeQ7A!vZ%Q7A!vU%Q8qQ5^O4Q57O4SBf!wv$c!sN7xQ1kO4!'p=+SBg!sS=sQ2MO4Q53O4SBh!sN&!sW+!t5+!sA+!tf9?!tf+i!sN<9:!tf4j!t53!s\6C!s\4k!uD?5=!uD+l!u%@W!u%+m!tK=J!tK4n!tK?8Q!tK+o!tK@O!tK+p!uC@!sv,q!vI'!ut'Bo!}_$cO1SBrO3SBsO3SBtO3SBuO3SBvO3SBwO3SBxO3SByO3SBzO3SB{O3SB|O3SB}O3SB~O3SC0O3SC1O3SC2O3SC3O3SC4g044`SC5!}Z&4OQ!1;p'9tg0461SC6!#>'%9tO2SC7!#mY~!#mY~!#mYD!,D,'!#QX;!#q<,1_!-G_~!-G_gC8!#Bd~!#Bd`!#L;>!#BJU;B!$hR+!,lo+^O!{Q$9!#B`G!sc%C9Q<Y!,p0%C!#Bk+!#\yC!#?h$;JQ!,m?&2BO2SC:!%jZ$C;!#d@'C;!+C=%!$ED&!$3&%2sp!-@K~!-@Kg!#=bCA!#=bb=Q!#=b->!#=bA>!#=b1>!%z}LC<!%h^$C=!-],-O2SC>eQ!s&&SC?Q8eQBcQBeQBgQC3Q!#6$'1u!xX%Q1qQ2>Q3o!,~5+SC!%UP$SCAQ1tO2!s@/BQ@X!#}8'42!#9l'1SCCg047TSCD!#6m%CCO2SCE!#6m~!#6m~!#6mD!-&B'!#6mG!vb'!#6r~!#6rfF!,ki'!xq$G!$RD'!s;%!$RE&!y/$!0`Q&!sP$H!$RF,CI!,ki'!sB$J!$RG/CH!#V{$CH!$RG0CK!,kq'!s\$L!$RH/!s\%J!s\$!$RH-CM!,kq'!s\$!%/S,1t!$RI-CO!,kq'!sO$P!sO,CHp!,kq-CQ!sa$C!t:$CQ@dQ@hQ@iQ@jQ@kQ@mQ@nQ@oQ@pQ!%`K2VQ!|K+R!$Uv+C@!vW,C!%3P%!sN+S!vV/TQ;[!sA,U!vU1S!vU&S!vU2VQ;]!s[,W!vT1!+;5%CS!vT2XQ;_!s[,Y!v&-!%3P/CZQ;`!sN,[!sN-SQC@!sN,\!s_$!s=$!$Uv~!$Uv-fMQ@rO1SC]!vC+f!yq%f!yp'SC^fU!sL&_!sL,P!sL%P!sL+`!$VjM!$V^?Q1C!s%<!+UK2!$tq&=q!$tq+!+Tm'GQ=O!#8G%!$uT5=!$uI5!+Tv4CaQ!%d~2F!$vy;=m!,jQ4!$v1&O3SCb!$dT1!s+;!,gd$8O2f9!%do,!s21!$e$09!%eY&2!su<9!suQR!#W3$f!$fP23!sQ4!s614Q!,j;&O4SCc!$fUY!,hbP1TO2SCd!,dm6!sF$94O2!,du%!#iH'SCe!$g%YAe!tbH:O2SCfQ71Q!%x<'O7SCg!$]h~1!,`g'!#FH$d!-7R%2O3!%h&5=dO3QCf!v30h!v3Z!#}vE!v6&UO2SCi!#H^GCi!v]4j!v]~!vW09p!vR8;DO3QCiO3SCk!#p++!vR|<!-qz'Af!%#>E!ura!|P/@yQ<]!-lJ-!tIB!t#@<`!%oz/!$+Z_<q!#OM,D!,bo$Cl!#OENl!{v%!%9g+q!su'!|I$=d!,q'$72O3!-Qi,!%%%%Cm!%%4&!$gAfi3I4__x!sX$3Ii3J4__x9!s4$J!sH$!+v%=!s%1!,c9'4!#A^&_f9!,c91Cn!%m<%Mf8!#=M'o!$h-+2>Q<{!#H5+!#BO'f5O2f:!so/p!#>F+9!#>F$9!sw+q!%&a/8!%o916O2f;O2SCr!%&a,!sq&:O2f?O2!sf+f:!s^,7O2f<!tQ,Q!,bh'!t2$1kO2SCsQ!,bG$JQ1NQ=0!u@1Cs!#TF%:!,cq$!/]%,2!%'J6SCt!s;5!s+2!$k2M3I!s+$J!#{C$!s+$Pf0Q1Mf]!vX$!uy&OO2fBfOfVf]fAp,1SfPfWf^!%'R$f=f\f<fcp+01_OCSC!$j]$!$ke$!$kG;i3K!%n3%!sO%Ki3L!s7%!$j[$3Li3M!s7&!%ot$Mi3N!s7&!$je$Ni3O!s7&!$jp$!+?-$!$lD5i3P3H1!%ow$Pi3Q3H!$kV%Qi3R2r!sd%Ri3S2q!s2%Si3T3H!%ps%Ti3U3H!%q9%Ui3V3H!%qW%V!sk'W3H!%r4%Wi3X2r!sR%Xi3Y2q!s2%Yi3Z3H!%rj%Zi3[3H!%s0%[i3\3H1!}b$3\!tr']3H1!$m8$!#Oi$!+iU~!+iU@!#YT?C<!-rn8O2SCveQ!s&&SCw!#WV,hQC2!#WV'p,!/4d&Q53Q:ng0498SCx!$LW&nO2SCyQB!#ah~!#ah~!#ah7!-y~B!$\/$!+gZR:gQ1JQBH!-yt~!-ytz!yyBsO2SCz!-ar-O2SC{eQ!s&&SC|!#^O01Q!z10fQC0Q!#^s/hQB~Q!s\0iQB}Q!#n/2@!#n/$QC6QC7Q!#i-~!#i-~!#i-[!&W%'!#@QF;I!#hpdC:!-V%$C}!#hf+}!#hf~!#hf~!#hf<C=!,ra-O2SC~eQ!s&&SD0!zT-jQB|!#f[/CBQ5B!#f$'CCQCDQCEQCFQCGQCIQCJQCKQCLQCMQCNQCOQCPQ!#^61AEQAGQAHQAIQAJQAKQALQAMQANQ!%g_1CRQCTQCUQCVQCWQCXQCYQCZQC[Q!#[_~!#[_:QC]QC^QC_Q!#Zw~!#Zw+!#Xj,!#V3D!#TiD!#SmD!#RHD!#Pz~!#Pz0;G!#Pz$!#Pa6!#K7p!#K/$!#K#VCnQCoQCpQ!#IW35=O2Q!#IF,!#G_~!#G_$Q!#FxH!s+$K!s+$L!s+$!$8Q$N!s+$!#FA;!sD$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sJ-W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sz-!#E;~!#E;f!,m17O2SD1eQ!s&&SD2!#>0/B{!#>00kQBz!#6H2=K!#6HbXQAZQA[QA\QA]QA^QA_QA`QAaQ!%`E1!#6H~!#6H~!#6Hi!#h}$!#i-+!%`x'!,>[7H!#j?<M!s_4!-U<'!#k='nO3!%`v,!%`x5O3SD3!#8%~!#8%~!#8%e=C!#8%~!#8%~Nf8!%^=$!#8%~!#8%~!#8%~!#8%~!#8%|C!#8%94eQ!s&&SD5!#7o,lQBy!#V>3!,ry$:nQCxQ!#V-~!#V-~!#V-;!-/=B!$]}%5QB4!#gi%!-/HU!#b~$7!$]t$!#VA~!#VA~!#VA5Cz!,['-O2SD6eQ!s&&SD7!yo-mQBx!#UX3X!#UX~!#UX~!#UXh!$?`2WO2O3SD8!#UnMD8!#UnhWO2SD9!#Un'D9!#Un~!#Un~!#Un@W!#Un-D:eQ!s&&SD;!zj-nQBw!#Un3Z!#FLbpQArQAsQAtQAuQAvQAwQAxQAyQ!%`u1!#FL~!#FL~!#FLi!#Dk~!#Dk~!#Dkht!#Un~!#Un~Nf8Q5!#Dk~!#Dk~!#Dk~!#Dk~!#Dk~!,S%8O2SD<eQ!s&&SD=!#66,oQBv!#Dk3!%%&$!#Dk~!#Dk~!#DkB!-B^A!${\$!#D`SGQ1JQBY!#DX~!#DX~!#DX9!,Lu,O2SD>eQ!s&&SD!#\:-pQBu!#DX3P!#DX~!#DX~!#DXxO!#DX$@!#DXN@!#DXhOO2SDA!#DX+A!#DX~!#DX~!#DX@O!#DX/BeQ!s&&SDC!zj-qQBt!#S54!#5H~!#5H~!#5HGy!#S5Gx!#S5\{!#S5&z!#S5~!#S5~!#S5?!#5[0DeQ!s&&SDE!#jo0sQ!#Z8/oQBrQD?Q>A!s8%O2SDF!,<_<SDG!,<l-4:[SDH!td&C<!$s1&fQC4O3SDIO3SDJeQDJQ5}Q6u!$sE$DKQDIO2Q1\QDKg04;gSDLQ2`g04=4Q?xQ2p!$}S%>s!uL$2nQ>sQ8p!$c$,DMQ2pQ>sO1O3!$fV&d!s/'!$fQ&1!4-i-!7B#0!8+96!s\4!sb5!0~'$b!sb5!sf8!8-t12!tS12Q5S!so9!suC1!su4!s2$!su%SDN!sxL!t`2!s%'!sh;!v?:2!si1!s~5y!su9!t#A1!s+1!s//{!sp?!$k9;2pg04>=O1O5SDO!yb$!s%18!um0SDPQ75Q2nQ2lQ2r!s/dpQ2l!tf/SD!--V%SDR!uv$?!{5$Q:V!{S$u!-/%$!s<2!0/1'DS!sD6|!sZ79<!s<1!s`1!sn79G!sn8K!sn?!sJ&P!s`8I!s<8S!#r<$!s<&!,3i:O3SDTg04?HSDUQ2dQ>uQ?yQ43Q!$r9^>!s@&!$r9$?!$r9A?!$r91?!y~?O2SDVQB`O5O7Q!#5X$WdQDWg04@ZSDXp,2fxQ2`QDOQDPQDRQDT!uK&B`p+06!uM^?!uM0@!uMB@!uM2@!uM?SDYQ8j!$ta$Q2!4Iw%6AQ2fg04AkSDZQ8tQ2hO1SD[Q!#7X+ZO!#7f&DM!s='q!sF,52O1SD\!s7-3O1SD]!s7-4O1SD^!s7-5O1SD_!s7-6O1SD`!s7's!s/&>l!s/&9B!sA'!0}N%!s=&G!s/'S!s/'P!s{,83!sO+8pQ84!s405!s4+>k!s/'p!s/'m!sO'u!s8'o!sa-;!tN,;!s/%g04C:Q5CQ8rQ9GQ>q!#{>$!sa%n!sa-?!tR0@!s40A!s40B!s40C!xF%!#;s$!s$ISDa!sA=bQ2ng04DHSDcg04ETSDd!0yw+9SO4SDeQ2nQDcQ!s@%!1%F%rQ8|Q90!1/C$pQDcO1O3SDfO3SDgQ8!y6$?nQ!'~}'!'~l'!'~['!'~J'!'~9'!'~$'!'}o'!'}^'?wQ!'}g13Z!#9Z%>!8N7$Dh!,A/$!sJ0!#ee%!sB8^!s=852!s=93!s=94!s=95!s=96!s=97!s=878!s=9}!s=9~!s=880!s=9!v298!us98!us98!us98!us98!us98!us98!us989!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!+,w6!s$cSDiQ2nQ@1Q96!s/&@4!s8'8!s/'?!s/'D!s/'M!sS'!sA'@BQ2pQ@1!~V%jO3SDk!t7/Q!%J<'@1O2SDlQ!+#V$!ss%98!um%!s=0D!s=9?!s=96!s=&pQDlO1SDm!uY,nQDk!tN&BcQ>sO2SDoQ7A!s4%QBqQ9S!sx&!s=/pQ9I!s=6oQ9P!s=6n!115+!sB4mQ9K!s=6lQ9G!s=6k!sp>j!sB>iQ9<!s=6hQ8|!s=6g!sp>f!,Pt%pQDo!#CD>pO9SDqQ>J!#P5%5}Q7>g04F`SDrQ6u!,c#$2SDsQ7AQ!s9,Q!s[$O4SDt!#P;%sg04GoSDu!#Au+75!#Ax%!#DK4DYO2SDvQB`O5SDwQ!,d9&8QDtO3dQ76g04I6SDxQ16f0O1Q1!6FY$1!,VR$6f2O1f1!2i>$\Q1CQB:f3f2O2!s/%!0QW$D!4|5%!sI,2f1!sI%!%Mw$!sc%6f3O1!sA$!$i1&DzQD!,dl$6f4O1!-p;$!sB%g04ITf2!tJ%f0n20!%Sx&12!s-%0i3^2b!%V?$^i3_2b1!s2$_pB012hSD{Q!uM4DzpB113^!s+$_pB1!sO$|f0Q1<Q2eQ1bQ2dO1SD}!$_o%2d!w>%!uM$!sK%!uO$Q1<QD}O2O3d!-Mq%QSD~f6f5f4f3f2Q9oQDKQDI!s+$!#Ut&!%<C$D!%<Cb@Q!#Fa-A!#FaAA!#Fa1AO!%<CKE0f0O3i3`1l!vy$`SE1f1QDL!z;7wO7f0O6ON!1KS-g04J8SE2QE0g04KCSE3QDqO1SE4!yk%XQ2kQ!%Zt$!8[%$4LMSE5g04M[Q>ug04NiO2SE6QE4!#DC$rO3SE7!w[$!1J2,!7JL%SE8!#uV,0!tP%P2SE9!%Yw%BQE0QDqO4!1M=:!7LW%6!7LW$SE:!1M=,!,_D$!uA$Q<SE;!uA&<O2O1g04RDSE=QE0!se$g04SQSE>!sJ&!2uW+!$oJ&!1Kp$!1Nx/E2!y9&E!y9cA!y90B!y9BB!y92B!y9N@Q!x90!w`5!3ta%SEA!w`2Q!w[+CQE@!w[@!3vg%6!3vg$SEB!w[5@Q!wN%QE=QE@!s|&!w<9Q!1S4E!6<d%6!6<d$SEC!1S40!1S+'D!1S+5CO!1S+2ED!1S+2CO1O2SE!7MeC6!6=HF6!6=H7SEF!y~,f0!yz3G!yzcC!yz0D!yzBD!yz2D!yzNG!yzC!5gB%SEH!yz<EQEG!yz@!5iH%6!5iH$SEI!yz5G!yz/G!s|&!yz3!w'0H!w'cD!w'0E!w'BE!w'2E!w'NJQE4!3#z$!w'11]!#>#$!w1&!7Th%SEK!w1<FQEJ!w1@!7Vn%6!7Vn$SEL!w1+1!w1'J!w1/J!s|&!w11!}}G!6EM%6!6EM$SEM!}}:H!}}6G!}}5N!}}3G!}}%!6A]C6!6F1F6!6F17SEP!}}0!yr+J!yrcF!yr0G!yrBG!yr2G!yrNQQE4!3,t$!yr46!yr-!5f-%SER!yr<I!us&K!uscG!us0H!usBH!us2H!usNS!{r@!5j4%6!5j4$SET!z`+4!{r'S!{r/S!sS%!{r3!vw57!vw-!7ZZ%SEU!vw<J!vw&L!vwcH!vw0I!vwBI!vw2I!vwNV!vw@!7^`%6!7^`$SEW!vw+5!vw'V!vw/V!sS%!vw0!#3iF!6Oz%6!6Oz$SEX!#3i9L!#3i5K!#3i4Y!#3i2!#oS$E!2-ZC6!6P^F6Pf!st$[!#3l4\!#3l/!yc29!yc$E[O3SE]!yZ<M!yZ&O!yZcK!yZ0L!yZBL!yZ2L!yZN^!yZ@!5hv%6!5hv$SE!1pB+8!yZ'^!yZ/^!sS%!yZ1!v@/N!v@&P!v@cL!v@0M!v@BM!v@2M!v@N`!v@@!7d6%6!7d6$SEa!v@+9!v@'`!v@/!u|&!v@-!|rG!6WX%6!6WX$SEb!|r:P!|r6O!|r5c!|r3O!|r%d!|rD!6X<F6!6X<7SEe!#=]0!y%'P!y%&R!y%cN!y%0O!y%BO!y%2O!y%Nf!y%@!5g/%6!5g/$SEg!ws+<!y%&!ug%S!ugcO!ug0P!ugBP!ug2P!ugNh!{%/!u3$Q!{%1!v$9!7iI%6!7iI$SEi!v$+=Q1b!#xx$Ej!z},R!z}6Q!z}5k!z}3!1p5$El!t_+SEm!&=<'!tj/!tP3!wR+T!wRcP!wR0Q!wRBQ!wR2Q!wRNnQD[O2O1SEo!wU$n!vX%Dg!wUD!2Hd%6!2Hd$SEp!v'+>Q!wM/S!wM6R!wM5q!wM3R!wM%r!tW+!~`%ef0O1QEmQD{Q!#bJ'iQEj!#bB&h!#bB2i!#bB'Ej!#bB0E!#3s&!9<_$2h!8Se&<!sm$dO3QEjO3SEtQ9oQ1=QEjQ1=!v/;!5gA%6!5gA$SEu!v/+@f0!v-,U!v-6T!v-5v!v-3!-@#$EwO3SEx!v1&i3a1bpB013af1Q2if0O6!tm;!6f`%6!6f`$SEy!tm+?!#8D/T!tn6S!tn5z!tn3!5EK$E{!wv+g04TZSE|!#:-CX!th&!8nV$SE}!#:-9V!th6U!th5~!th3U!th$F0!#:-C!8oC/SF1!#:1:!8oI7SF!#^Q'f@Q2y!#310!x{-!zm$x!tY:@!tY&!5m1/SF3O4SF!t\2u!t\&!5m75SF5O2SF6f0Q2yQF4QF5!t`$!9?x0@!-RW$F7!-RW$F8!sD3pO2SF9!-RT$F:!sD3xO2SF;!-RQ$F<!sD223O2SF=!-RN$F>!sD39O2SF?!-RK$F@!sD3=O2SFA!-RH$FB!sD3GO2SFC!-RE$FD!sD3RO2SFE!-RB$FF!sD3XO2SFG!-R?$FH!sA0]O2SFIQ1bQF3O1O3SFJO2SFKO2SFLO2SFMO2SFNO2SFOO2SFPO2SFQO2SF!tA$S!#3%%!wZ%W!4,Y%=!t1%f0!-V~,!}f%p!7^O$vf8Q1aQ5}!#kz$Q1aQ2q!#^9$O6SFT!x-$8QFR!t,3g!t,2l!t#/]QF7f8Q1g!t#-g!t#0U!t#$:QFQ!t#3p!t#2v!t#/YQF9f8Q1p!t#-p!t#0V!t#$<QFP!t#3x!t#2~!t#/UQF;f8Q1x!t#-x!t#0W!t#$>QFO!t#223!t#125!t#/QQF=f8Q23!t#,23!t#0X!t#$@QFN!t#39!t#2<!t#/IQF?f8Q29!t#-9!t#0Y!t#$BQFM!t#3=!t#2D!t#/DQFAf8Q2=!t#-=!t#0Z!t#$DQFL!t#3G!t#2O!t#-5jQFCf8Q2G!t#-G!t#0[!t#$FQFK!t#3R!t#2V!t#/fQFEf8Q!/Uw$!t#&R!t#0\!t#$HQFJ!t#3X!t#2Z!v%/EQFGf8Q2X!t#-X!t#0]g04U4SF^Q1=Q!}u%!#Be'W!#BebS!#Be/T!#BeAT!#Be1T!#BeLF_g04URSF`QD!8x'$O2O1Q1bQ5JQ5!&\-$!tB'!tg$!sG%SFaf<Q2]O1SFbQ5}!uz$aO2SFcO6!#53%FIQFaO3SFd!w@'!s{;TO2SFeO2SFfO1!wZ/1b!#:3%!2bT/SFg!#4|+g04V!$p,$!t/$1bQFfQF!-qq'!+FP%Q1bO2!-xW%Fe!s@$\Q1Cf0QFgO!/0j~!/0jg1!&]q?!$[s??X!%sE+;D!+bX$Fh!$c[&!&\mM!$t1&0f1O2QBEO3pB!$sa+f0p+06!4+E/!sq$!$\/~!$\/]QFfg04W9Q5!x}$!&<y~!&<y~!&<y>!3J8,5CO!&=%D!3bq$C!&<w~!&<wf!wr1@Q1RQ2>Q5!3_8-Fi!1mK-F!3k7+!1Ju$FiO2SF!3kB+Fk!#3%%!,4I-Fi!1mK?F!3k<1!yL~!yLRfH!1mQ$Fk!'be8!/wm5!/wC4!z1+!-'l[?`!-'BG!-&{D!-&AaFh!-&3/!sr`!,?=%D!sr4!$szTg04XMQ1CQ:~!0g0$?X!s|'?YO7!%,[a!'he0!'h\8XQ?af4O2Q?[Q!-&}'4!'t\$WO!%{@&!4\t%1Jg04Y0Q1WO1Q1Nf5f6O2SF!,RR%Fl!9}b%!{x+!s+;!%,`<!-'VGp+07!0-^01Zp!4{-&[p+06kp+06lO!3#6$!#4p$i!#3V,!#4v~!#4vP!/-W26O8Q2xf0O6SFmi3b1!%0&$bO!,\m3O4QF4e!#T>$f:f1g04YMf1Q2qQ2qQ76f0O5O2i3c2Hr!xp$c!x|$0SFnO4SFoO4O4i3d3Hm!%-M$!td%Qi3e4__r!tx$3e!s_$di3f4Hinv!s4$f!'GM$n211100001012!s/$!#5w%Qi3g3Hf!tB%g!sSEh2HR!sR$h!sRC!s+$1!sL'0!sL-122000i3i1!vt$3ii3j5Hacc!uQ%ji3k4Hac!uK%ki3l4Hsok!s4$li3m3Hf!wl$3mi3n3Hv!s3%ni3o5Hpin!sk%oi3p4Hsc!&%%$pi3q4Hsc!%1u$q!#oZ;!2e+28b!#Yl&!2b}-ei3r2I!$F9$r!$Ev$!2fZ&7O!/9>&!2c4$FpQ!/2[+!2_g'!/-\'!/-n'!//$&!2^63!//^+!//p+!/0&'!2[_4!/0`&!/0r+!2ZO3!2Yp+!/1b'!/1t'!2X{3!/2R'!2XQ-75Q!2XL,FqQ!2XC+FrO3SFsO3SFtO3SFuO3SFvO3SFwO3SFxO3SFyO3SFzO3SF{O3SF|O3SF}O3SF~O3SG0O3SG1O3SG2O3SG3O3SG4O3SG5O3SG6O3SG7O3SG8Q!28j1G7Q!1vG1G6Q!1ui1G5Q!1^~1G4Q!1X41G3!1X42G2Q!1KF1G1Q!0hQ1G0Q!0V&1F~Q!0TL1F}!0TL2F|Q!0Ka1F{Q!0J'1FzQ!0''1Fy!0''2FxQ!/o41FwQ!/fj1FvQ!/e41FuQ!/XE1Ft!/XE2FsQ!/HO1FrQ!/;`-!xm,f0Q1JQ>@Q>?!/;O4FqO4eQ!/;$0SG9O6!s$CQ!/:y9G8O3O4SG:eQG:Q!/:t$!/:d'FqQ>IO3SG;!/7d5G;O4SG<eQG<Q!-~3$!,c;$!,`z&Q!,^L$!,]r$!,]N$!,]&$!,\^$!,\:$@A!,[$$G=O2SG>O2SG?O2SG@O2SGAO2Q!,KM'GAQ!+{n'G@Q!+mR'G?Q!+Ww'G>Q!+99'G=Q!'yk'6GQBO!,o53Q!'#v3!'#k^B^!#Vg0SGBO4SGCeQG!%1G-!&z5'!&zG'h!s84!&zY3!&z:'!&yn4!&vT+!&y'&!&xd'!&x@'!&wy'!&wZ'BqQBrO3SGDO3SGEO3SGFO3SGGO3SGHO3SG!xe$JO3SGKO3SGLO3SGMO3SGNO3SGOO3SGPO3SGQO3SGR!%p{0gQGQ!&0Q0hQGP!&0?0gQGO!&0u2GN!&0u2GM!&0u2GLQ!&%Y1GKQ!%r[1GJ!%r[2GI!%-j0lQGHQ!%[E1GGQ!%Sk1GFQ!%Dm1GEQ!%>I1GDQ!%6o2rQDEQ!%/a:SGS!}K-!%/X7GRO3SGTO3SGUeQGUQ5}QDKQGT!#v_$DK!$Vy2!%#w^75Q!%#w1SGV!s/'W!$_62DVQGBO5O7Q!tn%XdQGXQ!$zi3!s_%!sY%GBp+06CQ!$y+;QDZQ!$xwK!$xo'!$xg'!$x_'!$xW'!$xOGrQ9CQ9;O2Q!$u7=GYQDfQ8MQ!$ime!$id'GZ!t2/QDnQGZQDpO9SG[QG;!y#&5}Q!$d53!sF$O4SG\!xx&sQ!$d01!wx6v!wx$SG]!#?E'8QG\!$c}$Q!$`;5GTQ!$]u6!t$%G]!$]u6QE2QE0QE3QG[O1SG^!$]k7QE5QE6QG^O!$]W'G_Q!$]@3Q!$];0G[!$%@1!$\y7QE;!tJ&`!$-_'!$\o$QE>!s@&a!$QX1!#E]&!u@4@Q!u80G_Q!$ZSB!ts5!$Z97!tk-!$Z9%!tc:!#H#;!$Yw2ED!#H#&!$X4:EG!uD5!$UuA!uD5!$U[7!uD-!$U[%!uD4!tR'JQG^!$S[,G_Q!$S>B!tR5!$R|7!tR-!$R|%!tR2!vh=!$Rb1EN!vh+!$Pw3EQQG^!$Nw,G_Q!$NZ?ES!u66!$L@7!u6-!$L@%!u63!t@,!$K{>EV!t@6!$Ia7!t@-!$Ia%!t@0!vN=!$IG1EY!vN+!$GY3G_Q!$GE?E^!t|6!$E'7!t|-!$E'%!t|1!$E'0E`!s~6!$Bi7!s~-!sb&!s~-!uz=!$BO1Ec!uz+!$@d;Ef!tb6!$>J4Eh!tb/!$<J%!tb0!sf/!$:^-EjQE!3L'$O4SGb!$;7D!$9#1f!t2:!$8e1Eq!sL&!xF%!$7t$GbQEsQ!$6d=!$6J1Ev!sk+!$5Q<!$572Ez!w++!$4A9!$4#2E~!sX'!$29O!tk'Q!$166FSQ!$+C-!$'N-!$&Y-!$%d-!$$o-!$#z-!$#,-!#~8-!#}C-F]Q!#|I1F_QF`QGY!#zD+FaQFbQFcO6QFdQFm!#^rAFnO4SGcO4!$<5$!#^9&!#^1-p!#^%Gp!#]zGp!#]tg!#]o$!#]f$!#]^$!#]V$!#]O$!#]H$!#]?$!#]7$!#]/R`!xb'!#]//p!#]%'n200213a!te%!3d@,i3s2b!tm%!#^h$ai3t2M!#]d$t!#]d'!3K5&!&f2$8[Q!3E}-8]Q!3EK=!3E1<p+06:Q8ZQ8aO3SGd!s6$!3JC0!uM7f1Q8dQ!#WN+!#_-E!#]<$8~Q!3>O&Ge!s@&!#_,+!#^|4!#^s?9]O3SGfO3SGgO3SGhO3SGiO3SGjO3SGkO3SGlO3SGmO3SGnO3SGoO3SGp!#]?3o!#]?3n!#]?3m!#]?/GeQGl!%^'~!%^'|!#qhVeQ!/C{/!%x7H!4:c$\!%x++!%^RDJQ1Rf!1R-%!#z#%f!2=?1Q!2=/~!2=/fMQ;:Q;9!#_X4GeO4eSGq!y\,9=QGk!#c?0AQGj!#c,2Gi!#a;0FQGh!#bs2Gg!#bs2Gf!0fx3]Q=wQ!/tr<!#`h;p!#`h$reQGr!#`h2!/tNb!/tEE!/t<5!#3:&GeQ!/sE>SGs!s,%t!#bU6tO4SGueQGu!#bUY@EO2SGvO2SGwO2SGxO2SGy!#bJ/y!#bJ,x!#bJ,w!#bJ,v!#bJ+@EQA}Q!'c;0!#b<g!'bb0SGzO4SG{eQG{Q!#b17C0O3SG|!#_u2C0QCwQ!%eG$!#\b9|O3SG}O3SG~eQG~!#\b&}!#\bI75Q!%\t$SH0!#[{6z!#[{$}O3SH1dQH1!#[{4!s_%!#[{%zp!#[{GDbQ!%P+%eQ!%On+H2!#ZR_Dj!w;/QDmQDj!#Z?$H3QGt!v\&!#Z?6!sF$O4SH4!#Z?:!v<6v!v<$SH5!#Z?,H4!#Z?=}!#Z?7!t$%H5!#Z?@H3O1SH6!#Z?>H6!#Z?+H7!#Z?CH3!#Z?J!tJ%8!#Z?5!s@%9!#Z?L!u80H7!#Z?C!ts5!#Z?7!tk-!#Z?%!tc:!#Z?K!%55&8ZQ!%4T-!#ZL=!uQ4!#ZLA!uQ5!#ZL7!uQ-!#ZL%!uQ4!tR'JQH6!#ZL,H7!#ZLC!tR5!#ZL7!tR-!#ZL%!tR2!#ZLK!%-,&8ZQ!%,L-!#ZY7H6!#ZY,H7!#ZYC!uC5!#ZY7!uC-!#ZY%!uC3!t@,!#ZYA!t@5!#ZY7!t@-!#ZY%!t@0!#ZYK!$|w&8ZQ!$|>-!#Zf4H7!#ZfC!u15!#Zf7!u1-!#Zf%!u11!#Zf3!s~5!#Zf7!s~-!sb&!s~-!#ZfK!$v4&8ZQ!$uS-!#Zs?!to5!#Zs7!to-!#Zs%!to0!sf/!#Zs1!$or&8ZQ!$o9-H:!#[$RH2!#[$H!$ld&8ZQ!$l'9H:!#[5P!$jV&8ZQEwO3SH;!s{+!#[EL!$iS&8ZQ!$hr,!#[RK!$hP&8ZQ!$go-!#[_N!u,+!#[_$!$8S$p!#Y9~!#Y9~!#Y9rGd!v<'!#Y99Q!$6{R!#VbdF!z+$<O3SH=O3SH>O3SH?O3SH@O3SHAO3SHBO3SHCO3SHDO3SHEO3SHF!#Vb2HE!#Vb2HD!#Vb2HC!#Vb2HBQ!#P>1HA!#P>2H@!#P>2H?!#P>2H>!#P>2H=!#P>2H<!$433wQ=wQ!$22<!#P>:HFO3O4SHGeQHG!$2$5GsO3SHH!#NQ5HHO4SHIeQHI!#NQY6GO2SHJO2SHKO2SHLO2SHM!#NQ-HM!#NQ+HL!#NQ+HK!#NQ+HJ!#NQ+6GQA}!$1i1!#NQh!$1^/SHNO4SHOeQHO!#NQ8GNO3SHP!$/H3NQCwQ!$+;$!#NQ8HPO3SHQO3SHReQHR!#NQ%HQ!#NQL!$'P$SHS!#NQ5HNO5O7Q!t/%TdQHT!#NQ5S!#NQ+HNp!#NQGGY!#NH&!$%o`!$%f&!#NH0!s=&!#NM%UQH!vX'!#NM7U!zY&V!#NM;!v85v!v8$SHW!#NM-V!#NM<HQ!#NM8!t$$HW!#NMAUO1SHX!#NM?X!#NM,Y!#NMDU!#NMK!tJ$Z!#NM6!s@$[!#J=1p!#NM=!u8/HY!#NMDU!#NMHZ!#NM3!tc9!#NMJp!%\y'!#NBA!uF3!#NBBU!#NBHZ!#NB3!uF3Q!#NB+X!#NB-Y!#NBDU!#NBHZ!#NB3!tR1!#NBJp!%Uf'!#N7;X!#N7-Y!#N7DU!#N7HZ!#N73[!#N77Y!#N7DU!#N7HZ!#N73[!#N7Up!%LM'!#N+8Y!#N+DU!#N+HZ!#N+3[!#N+@U!#N+HZ!#N+3[!#N+Sp!%EW'!#MyCU!#MyHZ!#My3[!#MyGp!%?:'O4SH\!#MnR!#bN'!t98!#Ms0p!%;v'!#Mh1\!#MhOp!%9\'!#MZOp!%8L'!#MOLp!%7>'!#MDP!tq/!#MF$!$#Y~!$#Y~!$#Yxp!/?N$!v>%!$#[R!t9$!$#U%p!$#O'!sUH!tn<!tk&p+064!#CT%2!tn$SH]!u00Q!4Kt11O!16}&1!$$k$!4Kl%Q8U!#S|%2!%=N51O!4Kh52!4Kh1H^!%=a2!t1$O3QH^!4K`O0!%PwF6!%=l7H_!wb-!v\<!vB4!4[9&62!u,%!~|+!sv0i3u4C17!&o#$ui3v3C8!wu%vi3w5C59!&oC%wi3x5C592!'f:$xi3y3_H!~[%yi3z3AS!,XI$z!{7+0!{]9i3{3_H!%'}${!sSE|3_H!t~$3|!sSE}3_H!&+e$}!|f7!sS1~3_H!s3$3~!sSD403AS!t$$40!sSE12_H!sR$1!sR?2!sR$22BTpB2142i432BS!s2$3i443A!'j+$44i453A0!s3%5i463A01!s3$6i474Wlb!|i$47i483Ww!s3%8i493UW!sN%9i4:3UPB!s3$:i4;3UT!x6$4;i4<3UT!sM%<i4=3US!s@%=i4>3US!s@%>i4?1U!s1$?i4@2Q!wX$4@i4A3Q19!s3$A!#5F'!we;4B3Q2!y<$4B!vcEC3Q25!sS$C!sSED3Q2!s3$4D!#6uBi4E2Q!u%%E!t#EF3Q18!sS$F!t#EG3Q2!{y$4G!sSEH2Q!t#%H!y;C!#61E4!#R_%4!7t-?4bp+04!7t-C4!7t-F4!7t-Aei4I3L8!w[%Ii4J2L!ue%J!w;EK4L10!vg%K!vgEL3L9!yl%L!sSEM3L6!t$%M!sSEN3L1!t$%N!u'EO4L!$3T%4O!t%EP3L8!sS%P!sSEQ4L1!{E&Q!sTER3L7!}V%R!sSES3L4!t$%S!sSET3L!{F&T!sSEU3L3!tU%U!sSEV3L5!w0%V!sSEW3L4!vZ%W!sSEX4L11!tV%X!|wCi4Y2G!sR%Yi4Z2G!#8@$Z!s^+!#505213HpB013|i4[3SST!sY$[!yFE\3SPB!sS$\!sSCp!#:pGp!#:iG!t@$1!tmE]3SSS!sS$]!sSE^3RTC!sS$^!w&C!#4{E3!&8-%3!7/o?3Cp+03!7/oC3!7/oF3!7/oAe!xP'_2A!ze%_!y&?!v3%`2A!#:^$`!sRC!xN20!xN~!xN+a2A!{D%a!sREb2A!s2$4b!xLf2h!xL%2f!xL?2fp+02e!xLC2d!xLF2j!#:ICc3HHIpB214ci4d3Hfl!s3$di4e3HKF!s3$ei4f3HIN!v$$fi4g4HOU!~M%g!x|Eh5Hstrm!sU$h!w9Ei3H!~|&i!sSEj3HHD!sS$j!sSEk3HPV!sS$k!sSEl2HW!sR$l!sREm2H!#37$m!sREn3Hsp!sS$n!yiCi4o2H!#3c$oi4p4HGR!vd%pi4q2MF!s2$q!tAEr3_H!}r%r!sSEs3_H!}s%s!}#G3y!sLC!y7Cp!#L}Gp!#LvH4t2Zs!u4$t!sxH!#9Q~!#9Q/2!u`+i4u2MP!sX$u!wUEv2M!yq%v!txH|!sLH!#<?~!#<?5w3Hsc!sS$w!sS'1!{Y<x4El!4FJ$4xi4y3Eh!s3%y!xjEz3Ew!sS%!#T9=i4{3HS3!sM${i4|3HRZ!s3$!ysF}2H!#4H$!v_+!#OX6!u>%~4HRG!s4$4~i503P!#O9$50i513P!#PH$51!sn?!tB$523P22!sS$2!v[?!sS%33P21!sS$3!sSE42P!t#%4!x1D553P!#Qv$55!sSE63P!#I&$56!tTE72P!v&%7!t#E83P!#QI$58!t#E93P!#I%$59!sSE:2P!t#%:!tT?!xH$5;3Hs!y}$5;i5<3Hin!s3$<i5=3Hmt!s3$=i5>3Hh!wR%>i5?3Hh!v1%?i5@3HR!|K$5@i5A4HSPL!s4$Ai5B3HAF!s3$Bi5C3HDI!s3$Ci5D1h!s1$Di5E1X!s1$!,8<$gi5F2m!t8%Fi5G4reg!tm%Go").
Qed.
End Walk.
End FXG.
