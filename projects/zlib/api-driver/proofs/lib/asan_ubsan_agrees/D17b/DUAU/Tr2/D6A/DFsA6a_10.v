(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the literal arm (f + 0xa3c; inner cut points f + 0xbb4, f + 0xbe0), made by                        from the ASan text D6A/DFsA6a_10.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes (both-patched.dis l.108423-      ): the cut points; the registers (the both IREGSL; the first part leaves 4 * c in a4 (the count's offset: the both code shifts before its third store) and the shadow addresses of strstart / sym_next in a1 / a2, which the third part reads through); the reads' order, with the two cells the both head stores (the first statement takes HSPL2) and the complement cell SP + 120; UBSan's checks (window and sym_buf not null, no wrap, the count's bound), closed from the contract's ZRH6a facts. No contract is changed. The other comments are the ASan text's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DFsA6a_10 () := KReplay.lz_vm "#%`nC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!t#w5HSPL2!t$w6IREGSL!{p25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!~O>Z01C!|Kx;ds_strstart!tj>!sB=3mul!u/@2!u/y9ds_w_size!v7~ym_nex!us>add!tMy>ds_lit_bufsizeI!w$?0!tQl6ZIface7arr_get!x$~indowC9!t-Z2E17BitsLib2BR!~$n6Segs6a8s6a_segs!#9BxFd!s~yRZ!wxy7ds_prev!t+}head!t+}strm!#7:72eq!|Ln!tF0<ds_hash_!}u1!tK0x00I!{i[4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#CsC!#E0,!uH-4True01!}Fu7s6a_romC>!|En!#=J%03FXG4Walk5slitF!#FE;3nat00!#4b^6MemRel4cell!#9J<sub!sC<6of_nat!xVfgetr!uB_:SymEx2Expr2zw!uD=div!sC=pow!w5<4bool!w6a9!tr%Tac6reg_inK!t;<list!#Ly-!sF81K!t{A2!#:of6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#65k9TreeM!s0$tree_len!t{i9dsl_pendA!}kf9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#L77notK!#UBB2!vDf5cell!xyi8p!#EI%K!#8+?2!sEA1!#H7wlen!uZh6p!#C'$!srjhea!z_aZ!#43&z!#43q6p_strm!tkh9zsl_input!#@Dm<DeflBlkApi6a:zsl_outA!#Xto!#Il+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_outC!#6N;length!#Kjx:cs_out_!#OA{<cs_avail!#@`c!vN'5zp_in!t|y8cs!~it!yR,5dsh_K!t%x9dsh_flush!#fax6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!}d&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#CFd!|-'8z!#D<&!#iUmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#JT75proj1!xRr9!tE&ok!xXq6uar_o!#He\3Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk1C!#az?7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!|1r7A_SHGOT!s}wVAR!#7[rSHB!#ae;4lxor!#yb?3!wbn7TrApi6a6ubt_S8!#DBxUBT_d!#fl<modulo!#?I_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#O/x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#:u2Peano2lt!siB5mkre!#l]34Znat5Nat2Z6inj_ltK!#tO:1!sb>9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!z4;>pow_po!t#'I!#rH<!$-L<:pow!tgJdiv!tg1I!sW5:ZM!vy,!t8$!xw$!$9&=!#kw$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#q:A1!sxA=!sx0C!xo<4fin!#d,_:FillWinMem5apar!#[%,5Lists7ListDef3nth!xk=prod!#u[]!#6V'!#_\%_free:zr_!#Ry%K!tGA!#}an!#a30zrh_W!t+{7zrh_PB!u4o!$=9+HREGSL!#lxr3arr!#MN76eq_ind!uAw9amem_bndS!t+n4DS6a=ds6a!$>V+!t+r;!t+$!$8Q%!t&r<!u0%ym_buf!v5z!$>T%!#::?3!sD@2!#::E8!sJF5!#86H3!#9$D2!sIE5!{F88!{F%_r!#?2;9mod_small!t2E7!}Ns5wrap8!#8W^9BitsModel:!sr$_mod'K!#8[96Forall02I!t@^6!$-u$8sidecond!$3{a!st'c_deno!#l5_!$0_+3mkE!#o[;3app!t5i6NoVa!$#&`!ss,2F!$3Ti3F0'K!xOo5!st_!$70,4e!~&%!sto:!stp3!stp1!wLp1K!$`+?5Instr;branch_!sX$2!sXT5!sXT1!vPp8!stp=!wFp3!stf6!#G?$01!~Hi=symex_read_le!#;%;7div_mo!#[P<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_!$WC-!sL5mod!sL+!#<i4!#X3-9and_morph!sOB6eq_if!$8g88!#Y_$fl!sjCmkapp2!sLB3in!#Z|68ZifyInst7Inj_Z_Z!#Z]DappK!#Pc?!#W:/3!#B2C5Psatz06!sOK4!#A-=3Pol!#T]E!sp&2!u>N2!s{K5!sOK7!tLN1!#F<E7!#F<H!#X>E3!t<F6!smE4!smF3!#_675False!#]f3!#a;%or!$TIf3rd!$>g_!$Np-ed!$CHC1!$tZ:?!s<26BvBase=bytes_le_to_Z!#ftn!#mr$Sym6sh0_r!#6=<3ltb!#z[<2!#kn<ltb_ge!sFAl!$Iof!vC&read_atC3!#vb$7tactics<f_equal_help!#9c<add_0_r!#VQwsh_apartS!#LPB1!#KZe9scs!#K[n=!tj%_of_rev!#kW73and!#>[j7pins_okI!#B1n0!~Akvv!u\i8vb_go!#NCk8f!sup7rg!su$I!#Dil!#Stf7flat_ok!#S%<s!#hm`!u&'sok!t5@fst!#7nJ>Riscv!sE+8store_ok!woi>!#Gp$!s{'!#;o2!#w3%!#tB5!#vh3e!$,q@;bv_unsigned!#DJA7!#xl%!#8G<to_na!#4Li8!zi&!{`]!$lb,6acc_in!$j/~lk3FRf!t{g3!$A^^!sn-<rng_acc_litZ!uq~alk4FRsd!v|~!v|%s!u;~!u;%w!u;~!u;&w!u;~!u;%p!u;~!u;&!#c6_7!~B%F7accs!#60a!sr'8run_accs!#Cmv5dfsCA!#5,h;entry!%<'$!uog<symexF!#~k%!#;id9sym!%=q%!#_1p9!#?Zfs!v\$!$BW]!sr51I!vSp!#AEf3run!%41=N00!#=j@5bv_eq!#Bvfreg!}Xc!w5+_reg!#FEjchang!$rp`!st-sr_pi!$vD`!u\&5sr_i!#F$ginv!w?i4s_pc!snf9mem!#Q4d!vF+_log!#['[7CatExec6wbytes!#YqRZ_to_le_!sc&!|Y?4BvWf!$B2w>DI_st!%A'+!$gxxse!t1-!$DIw!u=%pb!u7y?set!$|Q/!$yIvs!%BZz>ds!u30!wGm!$]<,9AF_!{n&!|^cD!$pM$_!|/1!~M_!#`V$;sub_frang!suhA!su-_later!s{f@!s{/here!$K$9x!$=}o!|W,7DI_eqst!#s28!#cq%!%+Vf@cell_write_other!$3o;tra!#;\g6s!%LN$!#=Dg:!%9R$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Local Ltac hisN := let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in constr:(HIS : rng RNG a b).
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
(*         the window from the name (          's item 3): 320 + 128 + 4608 = 5056 on both *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*             (C5 relabel): r2's image-shadow bounds are shadow_of terms over AddrAU numerals (11-15 had literals);
   lia cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
(*            's                 (    , proof only; applied here by            ): keep only the Z-arithmetic facts
   before a whole-context Z.div_mod_to_equations (           's Ltac profile: 72 percent of InitBlk6a's run-320 sentence
   was that tactic generalizing every division in the context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  shadow_num;
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(*         the frame's range is stated from the names (FRf); this closer wants its numbers *)
Local Ltac acc_frame :=
  let H := fresh "FRfv" in pose proof FRf as H;
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H; acc_by H.
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => let F := hisN in acc_div F
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_frame
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

(* a separation goal (a shadow byte against a stored range): sh_apartS over the folded amem_rng facts of the two
   regions, chosen by the base each address contains *)
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      (* two nested matches: one match goal never binds two patterns to the same hypothesis, and both addresses are
         often in the same region *)
      match goal with
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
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
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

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

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

(*             speed (C5             ,    ): the computed frame-offset branch before the two lia same-cell branches (each frame store paid two failing full-context lia before it) *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DFAST_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 320, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  (* both: DFsA6a_1.SPLL's 23 cells, in its order *)
  pose proof HSPL as (L80 & L152 & L184 & L128 & L56 & L72 & L24 & L168 & L144 & L16 & L8 & L160 & L136 & L112
                      & L120 & L48 & L64 & L200 & L208 & L104 & L96 & L88 & L40);
  unfold cell in L80, L152, L184, L128, L56, L72, L24, L168, L144, L16, L8, L160, L136, L112, L120, L48, L64, L200, L208, L104, L96, L88, L40;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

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


Local Abbreviation FRMSL := (DFsA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DFsA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DFsA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DFsA6a_1.fp_towerL S p zp).
Local Abbreviation IREGSL := (DFsA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DFsA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DFsA6a_1.FREGSL S sp).
Local Abbreviation TREGSL := (DFsA6a_1.TREGSL S sp).
Local Abbreviation CREGSL := (DFsA6a_1.CREGSL S sp).
Local Abbreviation MREGSL := (DFsA6a_1.MREGSL S sp).
Local Abbreviation HSPL2 := (DFsA6a_1.HSPL2 S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

                      
(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DFsA6a_1.FRMSL in F;
  destruct F as (F312 & F304 & F296 & F288 & F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DFsA6a_1.SPLL in K;
  destruct K as (K96 & K136 & K128 & K208 & K112 & K120 & K40 & K32 & K24 & K104 & K0 & K8 & K192 & K200
                 & K16 & K144 & K176 & K168 & K160 & K152 & K184 & K88 & K80 & K72 & K64 & K56 & K48).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        (*             speed (C5             ,    ): a frame store (its address mentions sp) tries the frame lemma
           first; any other store the GDo lemma first; the 11-15 first alternative stays as the last fallback *)
        first [ lazymatch a with context [sp] => idtac end; pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
              | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(*             speed (C5             ,    ): af_fwd_rec in two sentences. wlen counts a memory's stores, peel drops the k
   outer ones, af_fwd_from continues from the AF fact of an inner memory (the same step as af_fwd_rec's, guarded) *)
(* Datatypes.S / Datatypes.O: the Section variable S : Z shadows the nat constructor *)
Local Ltac wlen M := lazymatch M with wbytes ?M1 _ _ => let n := wlen M1 in constr:(Datatypes.S n) | _ => constr:(Datatypes.O) end.
Local Ltac peel M k := lazymatch k with Datatypes.O => constr:(M) | Datatypes.S ?k' => lazymatch M with wbytes ?M1 _ _ => peel M1 k' end end.
Local Ltac af_fwd_from M :=
  lazymatch goal with
  | _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac
  | _ =>
      lazymatch M with
      | wbytes ?M1 (zw ?a) ?bs =>
          af_fwd_from M1;
          lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
            let H2 := fresh "HAF" in
            first [ lazymatch a with context [sp] => idtac end;
                    pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
                  | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
                  | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
            clear H1
          end
      end
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 320) by lia; assert (HB1 : sp - 320 + 320 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DFsA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DFsA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(* the tally's first six stores (DeflFast6u_M.flit_st's X1 .. X6) *)
Definition slitF (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))).

(* the both IREGSL as pins: S = var 32, SP = var 33 *)
Definition LPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3)].

(* vars: 35 W, 36 strstart, 37 PB, 38 lit_bufsize, 40 sym_next, 41 c = window[strstart] *)
(*       , the both image (EVENTS-<11-15 pc>         , 18 first reads; the sym_next reloads are served by the stores,
   the sym_buf reloads by the first read): &window's shadow offset (the cell SP + 176) and that byte; strstart's
   shadow offset (SP + 192) and that byte; &window (SP + 184); W; strstart; window[strstart]'s shadow byte;
   &sym_buf (SP + 208) and its shadow byte; c; &sym_next (SP + 200) and its shadow byte; sym_buf (= PB +
   lit_bufsize); sym_next; the three stored bytes' shadows *)
Definition LITARDL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

(*       , the both image: UBSan's checks (window / sym_buf not null, pointer + index does not wrap) leave side
   goals behind a run; they close from the contract's ZRH6a facts 0 < window, 0 < pending_buf (HL) *)
Local Ltac ub_side := solve [ assumption | lia | zcond_close ].

(*       , the both image: a frame cell that holds a complement (SPLL writes it as the code computes it,
   Z.lxor x (-1)); the load gives it mod 2 ^ 64 *)
Local Ltac not_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = _ =>
      match goal with
      | H : rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n (Z.lxor _ (-1))) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.lxor_m1_r; unfold Z.lnot, Z.pred;
          first [ rewrite mod64_negS by lia; lia
                | match goal with |- ?x mod ?k = _ =>
                    rewrite <- (Z.mod_small (x + k) k) by lia;
                    rewrite <- Zplus_mod_idemp_r, Z_mod_same_full, Z.add_0_r; reflexivity end ]
      end
  end.

(** * f + 0xa3c -> f + 0xbb4: the tally's three sym_buf bytes *)
Lemma litA_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HSPL2 m -> IREGSL regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 * ws ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X + 3 <= 3 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize X ->
  (forall j, 0 <= j < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) j < 256) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xa3c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xbb4)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (slitF X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ IREGSL R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_DFsA6a_10 ()) [] "#KI@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005TS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Fg008NS1Gf2f1f0O<g009mS1H!s]:Q1FQ1Gf2O8g00;HS1I!sO%5flush!sI$f3O4g00<aS1J!sC%2spf4O3g00>;S1K!s;,7!s;$?VS1Lg00@1S1Mg00@MS1Ng00@kS1Of5O1O2g00BMS1PQ!s7%g00BiS1Qg00CFS1R!v}/Sg00CdS1T!u'$O1O2S1UO2O2Q1MQ!s~$EDS1Vf6O1!s:$g00FfS1WQ1Vf7O1Q1RQ11!st+XO2Q1QQ1Xg00GCS1Yf7O1O2!t`$HhS1ZQ1L!t#%f0O2S1[Q1Pf0Q!t@'L!tC+IFS1\Q1Zg00J^S1]f:O1f1O3S1^O2Q1PQ1^Q!u?&2Q!x~%_O1S1`O1S1aO2O2!x_%i201jpB1120f8Q!xYH!wz&;f:f9O<Q!w2$L>S1bg00MES1c!tG-!s%/1!s/-!s%5!sA+!vH&dO1S1eO1S1fO1!s$/S1g!s71!s;%h!tD:!s{%gO1S1i!s\5j!tz=!sT6kg00N`S1l!v8=O6S1m!v]1!x_$Y!yU&!t>$!}i$nO2S1of;f:O;!vc%P8S1p!wGM<f;Q!xg%g00QPS1q!s2&RnS1r!s2&TLS1sf:O1O?!t3%UjS1tQ1ZQ1Tf:O1Q!{?,3!yv$t!yk%VDS1u!sG%u!sG-!s`%Y!s?%!uJ'O3O2!{&&WgS1vQ1>!s%$vQ1C!s%$Lg00XAS1wQ1cp,3RNGg00YOS1xp,2fxf@g00ZVS1yQ1<!wW1!y>8!s+2!s%%!vr$zO1S1{!ws%|!w|'}!x73!s?'~g00[9S20O3S21f>g00[US22O5Q!th'1Q!tc62!t]41Q!t4<23Q!t/%4f0Q22O5S25O4!w1$!|{N?f0g00\oS26f=O1!},$Q!#6TB0O8S27!sP$Zg00^SS28!s1%_2S29Q1cfA!#7N%5!#4h$`:S2:!si&!{~84O1S2;O1S2<O1S2=O1S2>O1S2?!uc%@O2S2Af3O2S2BQ1MQ1Wf4g00`WS2Cf3O1O2!t,$O2S2DQ!tR%6f5f4f3O5!#4@$!#:#%2E!#4O&11vpB1121i221w!s1$2i231a!s1$!zt%!#8S,1O3S2F!{2'=g00a7S2G!x9&5!uO'!w|%!#3s$2HO1S2IO1!wq&JO2S2Kg00b>S2L!}v$nQ1\!{b$]f=O1Q1O!wM$3O2!|G/=Q!t621!vP&M!t%+NO2Q2LQ1Wg00cHS2OQ1Wp,1S!w6-!th$!w'%P!y],QO2S2Rg00ceS2SQ1SQ1XO2S2TO2S2U!#5S<!s%;1!s%H!v8%VO1S2WO1S2X!{J9Y!s=7!sE,Z!s,%[O2S2\O1S2]O3S2^!vU<eO1S2_!vP&`!vP'Q!vK<!uO22MO1S2aO1S2b!tH%cO1S2d!ta/eO2S2fQ!v]%gQ!tj%hO1S2iO3S2jQ16Q15O1S2kQ1tg00dBS2lg00dbS2m!}D$eoS2nQ2k!u/,2;!xV&Q!s?%2N!s/'`Q!sQ211Q1dO1S2o!sY2J!sP32V!sH1!si,9O1S2p!sB91!#Ch$2q!sc&g00fOS2rQ2k!zv$!s$0S2sO2g00foS2tO3S2u!w^,3f1O2S2vQ2GfBf1O2O3!}O'41r!}9$4!#8M$!s$,i251MpB0125O2i261R!s3$6O2f0Q1bQ1cQ1hQ1jQ1kQ!#;t4of=f<O;!y4$!#;UM?f>!}T+q!s,%r!s,%s!}b$?!#:}'Q1T!s?%!#;A5Q1u!sB%!#;<6=!#;<6!tvS@f?Q1]f>!tv%!s,$r!s,%sf>!tv4>!tv>>!tv;>!tv5Q!#=,6Q!#=$,!#;9'DQ21fBQ22O5Q!#:IVCf0Q26fA!#:D&!#9x&Q28!s+$9Q1cfE!#9n'!#86&!#81$!#8+$!#8#+!#7o,Q2KQ!#734A!#73$A!#730!#3b$2j!|`$!{3+!{&$F!{&/!z}9!zx'!zs/!xONBfAQ1]f@!xO%!s,$r!s,%sf@!xO4A!xO>A!xO;A!xO7!s{-B!s{>B!s{;B!s{3!yJMHQ21fF!yJ]G!yJ%E!yJ@I!yJkE!yJ%E!yJLJ!yJY!wT'D!wT>E!wT;E!wT5!s]-F!s];F!s]1!x1MLQ21fJ!x1]K!x1%I!x1@M!x1kI!x1%I!x1LN!x1_ufH!w6;I!w61g00gO!#:~CKfJf=!#SA&hZS2w!sY/f!#FK%1pfJO8!sK%ikS2xQ1c!sB%fJ!wf$g00k;S2yfJO1!s5%lXS2z!sM'p!sM,mgS2{!tY+fK!vM$g00o4S2|!sz%g010>S2}!vh&|fKg011LS2~p,1pO1Q1oO3Q1=g012_S3!v:%B!sw&0O1g0138S31Q1AO1S32O3O1S33Q!sP'fMf1O1Q!s?%!#?$&71x!wR$7!wP1!tP$!v21L!v2+K!v2$Q!v,%!s=$fK!zm%2yfK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!}&MQQ21fO!}&]P!}&%N!}&@R!}&kN!}&%N!}&LSf1O2S34!},T!xj2N!xj+M!xj/O!xj$N!xj+N!xj/O!sV$N!xj5O!xY+O!xj3O!xjAQ!xjH!tl'P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!zVMUQ21fS!zV]T!zV%R!zV@V!zVkR!zV%R!zVLW!#8ZW!xE%R!xE$Q!xE+R!xE/!zc%R!xE5S!x4+S!xE3S!xEAU!xEF!tW$S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!ytMYQ21fW!yt]X!yt%V!yt@Z!ytkV!yt%V!ytL[!ytYyfU!x0/W!x0$V!x05W!ww+W!x03W!x0AY!x0D!tK'X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!ySM]Q21f[!yS]\!yS%Z!yS@^!ySkZ!yS%Z!ySL_!ySY!w|$Z!w|$Y!w|5[!wk+[!w|3[!w|A]!w|B!t61\!s}+\!t63\!t6A^!t6>!y2MaQ21f_!y2]`!y2%^!y2@b!y2k^!y2%^!y2Lc!y2Y!wg-^!wV+_!wg3_!wgAa!wg@!sh$`!sy3`!syAb!sy<!x`MeQ21fc!x`]d!x`%b!x`@f!x`kb!x`%b!x`Lg!x`Y|fb!wR3c!wRAe!wR>!sf$d!sfAf!sf:!x8MiQ21fg!x8]h!x8%f!x8@j!x8kf!x8%f!x8Lk!x8[f!w?Ai!w?:fV!#c9OifhQ1]fgO1Q1q!s,%r!s,%sfg!#~z'13ZS35Q1cfig014cS36!ti'RQ13O1g0161S37g016PS38!s8%oS39!vV&h!$/K$\!s5/O!wp$!s~,8GS3:!s~'SQ37!s%$8O1O1S3;Q!sr&q!sr1q!sr99SS3<!sr-!se+r!se1r!se-g01:_S3=!sj'<0S3>!sj%!v[&1SQ1s!sX$6!sV%=<S3?!sV$!sH$!sD'4!sD%>KS3@!sA23!sA%?nS3A!wmMjfi!sg'<g01AJS3B!sK$!vk&!u~&!uF&!sQ'5!y|/!}HMnQ21fl!}H]m!}H%k!}H@o!}Hkk!}H%k!}HLp!}HX!yq%kQ!{`3!zb'!yv']fj!{Q1j!z]3lQ!{L0!{?-k!{?1k!s`6!{::!s`0r!s`0=!s`&!{07k!{0&Q!{'%l!zh+k!{'&Q3@!s<2!v|$!zyOmfl!sb'<Q!zt-!w~$!u[$!u$&!sL'!zt2!us'm!vU<l!vU1l!vU3m!vU<!s`0r!s`0=!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!~IWrQ21fp!~I]q!~I%o!~I@s!~Iko!~I%o!~ILt!~I^o!z-<n!z-1n!z-3p!z-<o!z-1o!z-3p!z-9o!z-1p!yp+o!z--!s<1!z-Tqf!sb+!z-0!w:$q!s,%!u$$!sL'5!}[7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<$q!s,%!u$$!sL'5!|wUvQ21ft!|w]u!|w%s!|w@w!|wks!|w%s!|wLx!|w^s!yJ<r!yJ1r!yJ3t!yJ9s!yJ1t!y4+s!yJ-!s<1!yJTuft!sb'!yJ0!vX$q!s,%r!s,%!sL%5!|;0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$r!s,%!sL%5!{WSzQ21fx!{W]y!{W%w!{W@{!{Wkw!{W%w!{WL|!{WY!xf$w!xf9v!xf1x!xP+w!xf-!s<1!xfTyfx!sb'!xf0!uv$q!s,%r!s,%!sL%5!zs-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$r!s,%!sL%5!zKQ~Q21f|!zK]}!zK%{!zK?p+01@!zNk{!zN%{!zNKp+01A!zQY!xD${!x-+z!xD-|!s<+{!xDW}f|!sb'!xD0!uS$q!s,%r!s,%!sL%5!z%+@f}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$r!s,%!sL%5!yfNp+01CQ21!w<$!yl\p+01B!yo$!yQ$!yrCD!yrj!t;&Q1O!tE'!yxLE!yxY@!t7$!x>+~!x>V!vJ$!w5%1s!vM,!xG,!uL+q!s0+r!s0+!sX+5!yu&!tGQC!tL$!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!yrPG!yr&E!yr`F!yr+D!yrCH!yrnD!yr+D!yrOI!yrY!x8QE!te$!w^&C!v4&g01BcS3!xT$EO1Q1L!sz&!s6+Q2{g01DAS3D!t1@!t#&DO1O8!wH$!si%!ut%|!x@&!$^d&FO2S3EQ1FO!#fZ2p+01G!#v~@!z>1E!z>+E!z>+E!z>+E!z>TK!z>&I!z>`J!z>+H!z>CL!z>nH!z>+H!z>OM!z>U!sR%f0Q!yR%G!yR2H!yR'Q!yMIG!yM'I!sd%!yM-HQ!y@=J!#}@B!t`,I!t`RH!t`'J!sd%!t`-I!t`>K!#y%>!zx1I!zx+I!zx+I!zx+I!zxTO!zx&M!zx`N!zx+L!zxCP!zxnL!zx+L!zxOQ!zx]!y1,K!y1RK!y1'!sd$L!y1/L!y1>N!$#4B!tNKL!tN'N!tS$!tN/M!tN>O!#{5<!zW1M!zW+M!zW+M!zW+M!zWTS!zW&Q!zW`R!zW+P!zWCT!zWnP!zW+P!zWOU!#6Q]!xwLN!xw'P!xN$!xw/P!xw>R!$%-A!wr%!sf=S!$%-:!y]1Q!y]+Q!y]+Q!y]+Q!y]TW!y]&U!y]`V!y]+T!y]CX!y]nT!y]+T!y]OY!y]_!x7$S!x7>V!x7IT!x7+T!x7+T!x7+TO1O5g01EZ!wNC!%3e'ra!w[/,2HH!wO%1!%0x$F!sD$O2Q1M!sN%!$w`%RQ2XO1S3FO2S3GO2S3HO2S3I!sa-Np,1SO2S3J!$|5$p,!$uN/!$uT'!$uH$b!$vs33KO2S3LQ!t,%MO2S3N!t,'PQ1N!#{I'O2S3O!t2%!#{],UO2S3P!sd&QO2S3R!tk/!#pd'!uR$!sa$:!sa-!s^$O2S3S!s[1<!s[3!#gY'Q!v6$!$_H'2S3T!sm-U!sm0!$/x&O2S3V!sp&!$04-2S3W!u0&XO2S3Y!tS1>!tS3!s7&!v|02IO1S3ZO1S3[!vn%\!t^-]!sx/g01G<S3^!y7$!s~/!s8'!tn$Cg01HHS3_Q1Zg01HhS3`Q1s!ug'!uC$aO1S3bg01JIS3c!sD/S3dO2S3eO2S3f!tU+g!tR/KlS3h!tR-P!tR$!s8'!#kU$g01M7S3i!t%1jO2S3kO2S3l!t%+mO2S3nO2S3!vn$pO2S3qO2S3rO2S3sO2S3t!#T5%IQ3t!#5UO\!#5U%Z!#5U_[!#5U'Y!#5UB]!#5UmY!#5U'Y!#5UN^!#RwX!vz%LQ3NQ3s!w'P`!w'&^!w'`_!w'+]!w'Ca!w'n]!w'+]!w'Ob!w'Y!vz%LQ3RQ3r!w'Pd!w'&b!w'`c!w'+a!w'Ce!w'na!w'+a!w'Of!w'Y!vz%LQ3SQ3q!w'Ph!w'&f!w'`g!w'+e!w'Ci!w'ne!w'+e!w'Oj!w'Y!vz%LQ3UQ3p!w'Pl!w'&j!w'`k!w'+i!w'Cm!w'ni!w'+i!w'On!w'Y!vz%LQ3YQ3o!w'O20!w'&n!w'`o!w'+m!w'B21!w'nm!w'+m!w'N22!w'Y!vz%LQ3]Q3n!w'P4!w'%22!w'_23!w''21!w'C5!w'm21!w''!tE$!w'L6!w'Y!vz%LQ3gQ3m!w'P8!w'&6!w'`7!w'+5!w'C9!w'n5!w'+5!w'O:!w'YgQ3mg01NVp!#PccMQ1NQ1G!#K$%GQ1FO2O2g01P1!t'i!sN'O2S3uQ1M!s6'Q1R!%KP$3vO2S3w!tC$QP!tC]A!tC'g01RmS3xQ3E!#S,611Q2aO1S3yO1S3zO2S3{O2S3|!tP$TG!tPUWQ2@Q1W!t'$_O1S3}!%LjBzO1S3~O1O1S40O1S4!#So04!xh$S43Q2@!uQ&S44!#t@$UjS45!#s3'43O2S46!s-&!{O$45p!%0J$WBS48O2S49!s=%!#T914:!s='!#Sm-S4;!s='!#SO&3TO2S4<!s=&!#Rt04=!sT'!#RP%g01XLS4>O2S4?!s?$!#Qi'3eO2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4G!sz$7Q4F!#3GO@!#3G%>!#3GV!w2%+02?!#3G'!%W{E!s\$f0O8S4HQ!#3k7A!#3km=!#3k'=!#3kNB!#3kW!wF&LQ49Q4E!wOPD!wO&B!wO`C!wO+!%I-'!w';E!w'nA!w'+A!w'O!%I:X!vz&LQ4:Q4D!w'PH!w'&F!w'`G!w'+E!w'CI!w'nE!w'+E!w'O!%FsX!vz&LQ4;Q4C!w'PL!w'&J!w'`K!w'+I!w'CM!w'nI!w'+I!w'O!%EmX!vz&LQ4<Q4B!w'PP!w'&N!w'`O!w'+M!w'CQ!w'nM!w'+M!w'OR!w'Y!vz%LQ4=Q4A!w'PT!w'&R!w'`S!w'+Q!w'CU!w'nQ!w'+Q!w'OV!w'Y!vz%LQ4?Q4@!w'PX!w'&V!w'`W!w'+U!w'CY!w'nU!w'+U!w'OZ!w'Y?Q4!uc$T!#B<B!v0$!%Q&%1YZS4I!w0$O!%Pm$1[8S4J!v+&!%8O$48!w<%!s=,!#Fw/!sB4:!sB>!#G%,!sB3!#G--!s^4!#r]&4>!xp&Z!s%$M!#G4+f1O2S4K!#r6$f2!s5%LQ3fO2S4M!#vN$f2O2S4Ng01\LS4O!t,&]f4f3O4!w7%S4P!w@+000i284len'!wN$8i292P!s2%9!vL%]_S4Q!u9,AQ2:!w+%O2S4!%DS$g01_6S4S!w+,!u4-h!u40TQ1MQ4LQ3lO2S4UQ!tZ1!tR%!tL/`YS4V!wX5!y{$!s?'!%$%1!s?,!#Jf/3!#yg&kO2S4W!sK&Y!#tJ-k!zR'!zL3!s$,!~:P]!~:&[!~:`\!~:+Z!~:C^!~:nZ!~:+Z!~:O!%>9X!}X%!tA$!{|-[!}S9[!}S>[!}S>[!}S>[!}S>[!}S;4KQ4MQ4NQ!|w+`!|w1X!{C>Q!|d+[Q2AQ!|Y&Q!|T%[!|T/4TQ4UQ!ssBV!v85!{r-[!|3;[!|33!|$+\!|$T!vQ-\!x$9\!x$>\!x$>\!x$>\!x$>\!x$Ma!x$1Y!x$H\!x$5\!x$6Y!x$E\!x$;\!x$;\!x$<]!x$P!#5$Oa!#5$%_!#5$_`!#5$'^!#5$Bb!#5$m^!#5$'^!#5$N!%F/X!zB+^!{q9_!{q>_!{q>_!{q>_!{q>_!{qMd!{q1Z!{qH_!{q5_!{q6Z!{qE_!{q;_!{q;_!{q<`!{qR!vO-`!wg>`!wg>`!wg>`!wg>`!wgMe!wg1[!wgH`!wg5`!wg6[!wgE`!wg;`!wg;`!wg<a!wgN!#4XOe!#4X%c!#4X_d!#4X'b!#4XBf!#4Xmb!#4X'b!#4XNg!#4X`b!{X>c!{X>c!{X>c!{X>c!{XMh!{X1\!{XHc!{X5c!{X6\!{XEc!{X;c!{X;c!{X<d!{XP!vM-d!wI>d!wI>d!wI>d!wIMi!wI1]!wIHd!wI5d!wI6]!wIEd!wI;d!wI;d!wI<e!wIL!#3yOi!#3y%g!#3y_h!#3y'f!#3yBj!#3ymf!#3y'f!#3yNk!#3y`f!{:>g!{:>g!{:>g!{:Ml!{:1^!{:Hg!{:5g!{:6^!{:Eg!{:;g!{:;g!{:<h!{:N!vK-h!w'>h!w'>h!w'Mm!w'1_!w'Hh!w'5h!w'6_!w'Eh!w';h!w';h!w'<i!w'J!#3=Om!#3=%k!#3=_l!#3='j!#3=Bn!#3=mj!#3='j!#3=No!#3=`j!zt>k!zt>k!ztL30!zt1`!ztHk!zt5k!zt6`!ztEk!zt;k!zt;k!zt<l!ztL!vI-l!ve>l!veM1!ve1a!veHl!ve5l!ve6a!veEl!ve;l!ve;l!ve<m!veH!~YO31!~Y&o!~Y_30!~Y+n!~YB32!~Ynn!~Y+n!~YN33!~Yan!zV>o!zVM4!zV1b!zVHo!zV5o!zV6b!zVEo!zV;o!zV;o!zV;30!zVJ!vG,30!vGM5!vG1c!vGG30!vG430!vG6c!vGD30!vG:30!vG:30!vG<1!vGF!}uP5!}u%33!}u`4!}u'32!}uC6!}um32!}u'!tE$!}uL7!}u`32!z8M8!z81d!z8H3!z853!z86d!z8E3!z8;3!z8;3!z8<4!z8Fg01b4!#4L&g01cUg01d0!s8'!}x$g01eI!s83f^!s\-giQ2ng01iFS4eg01jPg01kZQ1<g01l@O2O1Q2rQ4!$`U$4!sh%mT!sw%1g01o4!s2&!td%fIO3!y,&9!t5,20SS4f!%zs&!s%/;O1S4gO1S4hO1S4iO1S4jO1S4kO1S4lg021jS4mO5!sv-Q4mQ!sA$3AS4n!%FV&!sF+5Q4fQ4lQ!s\15!s\%Q4n!%$DP3:!}k&8!}k`9!}k+7!}kC;!}kn7!}k+7!}kO<!}kX!u8+7!wH88!wH-!wX%!'3}5!vJ$!w$%!s_+:Q1WQ2AQ1RQ2>O1S4oO2S4pQ4l!$Tg'5!sW;!$R-+{!$Qq+qO2S4r!sf$1S!sb=2cO1S4sO2S4tQ4l!%#t7eO1S4uO1S4vO1S4wO1S4xO2S4y!s~:3}O2S4z!sv;2!&w,$4!'&l$4|!s,%!sZ$~!tx=3[O1O2S50!s}44w!sh$5!sE$2!sh=40!sh%3!sh-!vF$54!s[>uO1S55O2S56!s^$RQ11!s%Q!&{J@!s$%S57!xOF!&~4+O2S58!w#81Q4{!sL/9!uR>!tG$:O2S5;!sr-!s8%<!s^:2pO2S5=!v&&2HO1S5>!u2>8O1S5?O2S5@!sZ$X!zK>?O1S5AO2S5B!t^%Q2OQ59!&|z$5C!&|z$5D!vHGq!uz/E!st-<!st&F!st&G!{';\O2S5H!w&:12Q2oO1S5I!t6/J!thGVO1S5KO1S5L!xh%MO2S5N!#8=$4TS5OQ5Jg0252S5P!',^$2S5Q!x5>v!sI%R!}#;!%2j$|O!z--O2S5!~u>1;O1S5!vF$UQ4lQ5OQ5SQ!t]-V!#4=F!'<M'S5WO2S5XQ4lQ2f!saF!vu%S5!|H$S5ZO2S5[!#3V=!''G-5!x#$]!t4=!s|$2S5^!sw=11Q2c!vN/S5_O2S5`!s|:4xO2S5a!|S/!xD$b!w|>|O1S5cO2S5d!s^-!z5%e!#9K-!|0/=!u1%f!#4q-oO2S5g!&/}0!s$A!#>[O?!#>[%=!#>[_>!#>['<!#>[B@!#>[m<!#>['<!#>[NA!#>[`<Q!#=Q>=Q!#=/:=Q!#<t$!#<H3=Q!#<=$!#;g3=Q!#;W$!#;>3=Q!#;-$!#:z3=Q!#:g$!#9g3=Q!#9H$!#9$3=Q!#8m$!#8a3=Q!#8V$!#8N3=Q!#8;9=Q!#8$$!#7j3=Q!#7K$!#753=Q!#7&$!#6Z3=Q5N!s?$Q!s?5R!s?$!v|5!#4{%V!s?5!#4I8=Q!#3|$!#3T3=Q!#3D$!~o4=Q!~d%!~X4=Q!~E%!~91=Q!~%%!}uS!t#->!yd<>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd8>!ydV!#8YO!%uj%3A!#8Y_!%uj'3@!#8YB!%ujm3!%uj'3!%ujN3E!#8Y`@!}U<A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U;A!}U8A!}UX!s}-B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH8B!yHT!#7uO!&#m%3E!#7u_!&#m'3D!#7uB!&#mm3!&#m'3!&#mN3I!#7u`D!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}9;E!}98E!}9V!s{-F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,8F!y,R!#7>O!&0m%3I!#7>_!&0m'3H!#7>B!&0mm3!&0m'3!&0mN3M!#7>`H!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v;I!|v8I!|vT!sy-J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj8J!xjP!#6`O!&8U%3M!#6`_!&8U'3L!#6`B!&8Um3!&8U'3!&8UN3Q!#6``L!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[;M!|[8M!|[R!sw-N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO8N!xON!#6&O!&@$%3Q!#6&_!&@$'3P!#6&B!&@$m3!&@$'3!&@$N3U!#6&`P!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@;Q!|@8Q!|@P!su-R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x48R!x4L!#5LO!&Go%3U!#5L_!&Go'3T!#5LB!&Gom3!&Go'3!&GoN3Y!#5L`T!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{};U!{}8U!{}N!ss-V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq8V!wqJ!#4nO[!#4n%Y!#4n_Z!#4n'X!#4nB\!#4nmX!#4n'X!#4nN]!#4n`X!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b;Y!{b8Y!{bL!sq-Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV8Z!wVH!#48O_!#48%]!#48_^!#48'\!#48B`!#48m\!#48'\!#48Na!#48`\!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G;]!{G8]!{GJ!so-^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;8^!w;F!#3ZOc!#3Z%a!#3Z_b!#3Z'`!#3ZBd!#3Zm`!#3Z'`!#3ZNe!#3Z``!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+;a!{+8a!{+H!sm-b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx8b!vxD!~|Pg!~|&e!~|`f!~|+d!~|Ch!~|nd!~|+d!~|Oi!~|ad!zi;e!zi;e!zi;e!zi;e!zi;e!zi;e!zi;e!zi;e!zi;e!zi;e!zi;e!zi8e!ziF!sk-f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v]8f!v]B!~FPk!~F&i!~F`j!~F+h!~FCl!~Fnh!~F+h!~FOm!~Fah!zN;i!zN;i!zN;i!zN;i!zN;i!zN;i!zN;i!zN;i!zN;i!zN;i!zN8i!zND!si-j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB8j!vB@!}hPo!}h&m!}h`n!}h+l!}hB40!}hnl!}h+l!}hN41!}hal!z3;m!z3;m!z3;m!z3;m!z3;m!z3;m!z3;m!z3;m!z3;m!z38m!z3B!sg-n!v#;n!v#;n!v#;n!v#;n!v#;n!v#;n!v#;n!v#;n!v#8n!v#>!}2O43!}2%41!}2_42!}2'40!}2C4!}2m40!}2'!tE$!}2L5!}2`40!yp:41!yp:41!yp:41!yp:41!yp:41!yp:41!yp:41!yp:41!yp741!yp@!se-2!ud;2!ud;2!ud;2!ud;2!ud;2!ud;2!ud;2!ud82!ud<!|TP7!|T&5!|T`6!|T+4!|TC8!|Tn4!|T+4!|TO9!|Ta4!yU;5!yU;5!yU;5!yU;5!yU;5!yU;5!yU;5!yU85!yU>!sc-6!uI;6!uI;6!uI;6!uI;6!uI;6!uI;6!uI86!uI:!{vP;!{v&9!{v`:!{v+8!{vC<!{vn8!{v+8!{vO=!{va8!y:;9!y:;9!y:;9!y:;9!y:;9!y:;9!y:89!y:<!sa-:!u-;:!u-;:!u-;:!u-;:!u-;:!u-8:!u-8!{@P!%EN%4!%EN_4!%EN'4!%ENB4!%ENm4!%EN'4!%ENN4!%EN`4<!xw;!%@p:4!%@p:4!%@p:4!%@p:4!%@p74!%@p8!s_0!%;w:4!%;w:4!%;w:4!%;w:4!%;w74!%;w6!zbP!%;W%4!%;W_4!%;W'4!%;WB4!%;Wm4!%;W'4!%;WN4!%;W`4@!x\;!%6~:4!%6~:4!%6~:4!%6~74!%6~6!s]0!%2-:4!%2-:4!%2-:4!%2-74!%2-4!z+P!%1f%4!%1f_4!%1f'4!%1fB4!%1fm4!%1f'4!%1fN4!%1f`4D!xA;!%,6:4!%,6:4!%,674!%,64!s[0!%$>:4!%$>:4!%$>74!%$>2!yNP!%#v%4!%#v_4!%#v'4!%#vB4!%#vm4!%#v'4!%#vN4!%#v`4H!w~;!${F:4!${F74!${F2!sY0!$vN:4!$vN74!$vN0!xpP!$v-%4!$v-_4!$v-'4!$v-B4!$v-m4!$v-'4!$v-N4!$v-`4L!wc;!$qV74!$qV0!sW0!$l^74!$l^-!x:P!$l>%4!$l>_4!$l>'4!$l>B4!$l>m4!$l>'4!$l>N4!$l>`4P!wH8!$gf-g025P!vS'g026j!vlC!'PN3!vy%!'S=$O!,Zf%g028ES5hp,1SQ!%u\$iQ1NO3g028e!sp&3HWF!yI%1M!%nG&`O1S5jO1S5k!,`o,2S5l!sK$!s8'!%nv3!%pL$j!%nu+m!s,%nO1S5oO2S5pO2g02::!tK;3O!,\e-2S5qQ1P!-,<,!'T/$!%xT$rO2!st$;O!st8NQ3dO2Q1PQ3d!'Tg,:O1S5sO2S5tO2S5u!si$<cS5v!w:^Q38!+|X&g02>AS5wg02>lS5x!sA-!t\%1N!u`'O2S5yg02?DS5z!{^&5xQ2CQ1Pg02?iS5{Q38Q1Ng02@KS5|!{1$NO2S5}!+}p'!vU'!sD&!t%,~O<g02@eS60Q3aO1S61!v7'bO2S62g02AJ!y3,63Q!+'[%N!s7&4!s4'iO2S6!-$V066g02B;S67!,}J'68!uV'SO2S69!'[_&X!uo+2TO2S6:!so1;!sN'!s\$<g02BcS6=g02C?S6>!t,%f1O3pB0000i2:2Ha!|w$:S6?Q6<Q6=!si&!t-%@!}`-:S6AQ!tr%3FO2S6BQ!tg+3F!tg+3GO2!td1C!t#&!tO%3F!tO,!tI'D!tI0!sh0!sF$E!tF&!z+$6F!tF,5s!tF+5t!tF3G!tF05s!tF5H!tF0!sh0!sF$I!uf'zO2S6J!uf-z!uf,{!tF3K!uf1z!tF5L!uf1{!tF3M!tF&!}T$6N!tF,2p!uf,r!tF3O!tF02p!tF5P!uf1r!tF3Qg02CcS6R!&&='6S!sS'<O2S6TQ6@!s7'F!tN3UQ6R!&'l'6V!sN'9O2S6W!s_-C!s_3XQ2rg02DTS6Y!~U$E@S6ZQ!s3'`S6[Q1Z!s3$F>S6\!s3+\S6]g02G@S6^!s;'GkS6_g02HJS6`Q6`g02HjS6ag02IJS6b!#7t$J5S6c!~b+6dg02JXS6eQ!s<&!~Z+6fO4g02K?S6gO7g02K_Q!t;&Q6aO2S6hg02LAf0f2Q5|Q2lg02M3S6!~G$jQ1t!s9&Sf0f2O2Q6iO3dg02N?!tM%f1O3O4S6ki2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=Q5yf0i2>7__arith!s<$>i2?8__sat209!s8$?i2@!s8&10!s8$@i2A!s8'1!s8$Ai2B!s8'2!s8$Bi2C!s8'3!s8$Ci2D!s8'4!s8$Di2E!s8'5!s8$Ei2F!s8'6!s8$Fi2G!s8'7!s8$Gi2H!s8'8!s8$Hi2I!s8'!u&%Ii2J!s8&2!u&%Ji2K!s8'!u&%Ki2L4cstr!s4$LO4Q5wQ5x!,6d+7Q4lO1S6l!|@&!#;Y&R!'fm$6mO2S6nQ!#8}3Q5{!#8_4~Q6lQ6m!#8h%!sb%oO<Q61Q62Q63Q66Q68Q6;Q6?Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6SQ6UQ6VQ!{r$!{`$Q!{h&Q!{c&Q!{^&Q6]!z?,_Q!{J$Q6aQ!{@$Q6fQ!{'+!tu%pO4Q6gO7Q6hQ6k!vL$;!s+$<!s+$=Q6nf!w'%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$LO4O@g02N^S6qg02OkS6rg02PGS6s!{g$ZO2S6tQ38g02PgQ43!#>o$2sp!#>t0O6S6ug02R@S6v!s`%Q1NQ1NO4S6wO4S6xQ6rQ6t!x++6uQ!s?%yO2p+04RQ!-OE,p+04!,^g&!#Dw&X!&1|&}O2S6zQ4lQ2OQ4y!#5$%{!#EK-!sR'51O2S6|!sR$U!#IxQ!'FB%4!'FB_4!'FB'4!'FBB4!'FBm4!'FB'4!'FBN4_!#Ix`ZQ!w^%!wS1[Q!wH,g02R`!y]$!v\,!yc4p,2HLO8Q3Og02T>!sUK!#BY%!&RA%!yl%X!-DI-p+04`!u}$g02U^S6}!sA0a!v@%!v1&!v-$a!-<@%5>!-?s$6~!-?s$!-?p+3}O2S70!zC%71O1S72!sn=1RQ3ZO1S7!-J3%74!sv35AO2S75!sv&6O1S77!tf>5!sn&8!sn3!#Ky+1!&BE,S79O2S7:!t,&;O1S7<!t}@2aO1S7=!t5&>!t5+5b!sj&?O1S7@!tq>?!sb&A!sb,e!sb&BO1S7C!#O,%!tK7PO1S7D!sg&E!vJ4cO2S7F!ss&GO1S7H!{R$!s$&!~MP!+>I%4b!~M`!+>I'4a!~MC!+>Im4!+>I'4!+>IN4!+>IX!|E2c!xj5d!x1&6m!x%&I!x%&RO1S7J!sW=1RQ3~O1S7K!s_&L!s_%7FO1S7M!s_@1{O1S7N!s_&O!t@&[O1S7P!s_@2<O1S7Q!s_&R!s_%5eO1S7S!s_@4!t@$T!s_&U!ty&0O1S7V!tyAfO1S7W!s_&X!s_&5O1S7Y!s_@5IO1S7Z!s_&[!s_&:O1S7\!t@A1!&Lx$7]O1S7^!sg&_!ub&bO1S7`!}>2!sd+S!sT&a!vq&AO1S7b!|w/!|{%!tK1eQ6~O2Q!#5d6eQ74O2Q!#5/6eQ78O2Q!#4C6eQ7>O2Q!#3r6eQ7AO2Q!#3Q3eQ7EO2Q!~t^!+F:%4f!~t`!+F:'4e!~tC!+F:m4!+F:'4!+F:N4!+F:U!sR%!-;w%!wD'fQ!~V$!~N7gQ!~8$!~07gQ!}r$!}j7gQ!}T$!}L7gQ!}6$!}-7gQ!|p$!|h7gQ!|R$!|J7gQ!|+$!{|4gQ!{n$!{fEh!uY=h!uY=h!uY=h!uY=h!uY=h!uY=h!uY:h!uY9!se3i!~?=i!~?=i!~?=i!~?=i!~?:i!~?d!+MN%4j!~?`!+MN'4i!~?C!+MNm4!+MN'4!+MNN4n!~?jj!{I=k!{I=k!{I=k!{I=k!{I=k!{I=k!{I:k!{IIl!u<=l!u<=l!u<=l!u<=l!u<=l!u<:l!u<7!sc3m!}]=m!}]=m!}]=m!}]=m!}]:m!}]c5!+T$%4n!}]`!+T$'4m!}]B5!+T$m4!+T$'4!+T$N52!}]jn!{+=o!{+=o!{+=o!{+=o!{+=o!{+:o!{+F50!tw<50!tw<50!tw<50!tw<50!tw950!tw5!sa31!|{<51!|{<51!|{<51!|{<51!|{951!|{d!+Yx%52!|{_5!+Yx'51!|{C!+Yxm5!+Yx'!tE$!|{L6!|{i52!zg=3!zg=3!zg=3!zg=3!zg:3!zgE4!tZ=4!tZ=4!tZ=4!tZ:4!tZ3!s_35!|A=5!|A=5!|A=5!|A=5!|A:5!|Ad!+_6%56!|A`!+_6'55!|AC!+_6m5!+_6'5!+_6N5:!|Aj6!zJ=7!zJ=7!zJ=7!zJ:7!zJC8!t==8!t==8!t=:8!t=1!s]39!{_=9!{_=9!{_=9!{_=9!{_:9!{_d<!{_&:!{_`;!{_+9!{_C=!{_n9!{_+9!{_O>!{_j:!z,=;!z,=;!z,:;!z,A<!sx=<!sx:<!sx/!s[3=!z}==!z}==!z}==!z}==!z}:=!z}d!+cM%5!+cM_5!+cM'5=!z}C!+c%m5!+c%'5!+c%N5B!z}j>!yh=?!yh:?!yh?@!s[:@!s[,!sY3A!zC=A!zC=A!zC=A!zC=A!zC:A!zCd!+fA%5!+fA_5!+fA'5!+fAB5!+fAm5!+fA'5!+fAN5F!zCjB!yK:C!yK=D!yK=D!yK=D!yK=D!yK=D!yK:D!yK9!sc1E!tw=E!tw=E!tw=E!tw=E!tw:E!tw5!{BP!+jX%5!+jX_5!+jX'5!+jXB5!+jXm5!+jX'5!+jXN5!/2M\!w<'G!xh=H!xh=H!xh=H!xh=H!xh:H!xh7!sa1I!tZ=I!tZ=I!tZ=I!tZ:I!tZ3!zBP!+mo%5!+mo_5!+mo'5!+moB5!+mom5!+mo'5!+moN5N!zBdK!xK=L!xK=L!xK=L!xK:L!xK5!s_1M!t==M!t==M!t=:M!t=1!y`P!+pL%5!+pL_5!+pL'5!+pLB5!+pLm5!+pL'5!+pLN5R!y`dO!x-=P!x-=P!x-:P!x-3!s]1Q!sx=Q!sx:Q!sx/!x~P!+rG%5!+rG_5!+rG'5!+rGB5!+rGm5!+rG'5!+rGN5V!x~dS!wi=T!wi:T!wi1!s[1U!s[:U!s[,!xDP!+s`%5!+s`_5!+s`'5!+s`B5!+s`m5!+s`'5!+s`N5Z!xDdW!wL:X!wL,!w[%!vfRX!t'$!wV$!vd%!/[G2!/p\;43O6S7c!t61Q1o!s|,!/[lN!t_+Y!uL%!w5%WO!,mh%!s0%r!s0+s!s0&!/T]0!sE+!/O58!sE+!/JI5!sB+!/\/4!{BN!$QL%5!$QL_5!$QL'5!$QLB5!$QLm5!$QL'5!$QLN5!$QLX!y}2!y^:Zp+05Y!y^X\!wN%!uQ-q!s0+r!s0+s!ue'!y^4Z!y^AZ!y^>ZO!/bg_!u9+!u1$\!u9&[!u9+[!u9+[!u9+[!u97[!u9A[!u9>[O!/c&\p+05!+kW%5!+kW_5!+kW'5!+kWB5!+kWm5!+kW'5!+kWN5!+kWX!y&R_!te$!tw&]!y&+]!y&+]!y&+]!y&'35!vC&!+i9-!-vX9!ul'2!v03!-kE/!ss&!-l&8!si4q!si>!-bt8!si4r!si3=!si,!+1o%!vQ&1S!uu&^!-[1/!sR$!sI$!sE-!zR$3@!sB8!x_$!-FyH!zn,!t`%!sk,!-L31!yp%!v,'!uL,!sX-!%QX3!~//_!~/A_!~/>_!~/b!+i-%5!+i-_5!+i-'5!+i-B5!+i-m5!+i-'5!+i-N5g!#dt]!{J+a!}&I`!}&4`!|?6b!}&?a!}&4a!si9!}&=a!}&4a!}&6b!}&<a!}&4b!|f/a!}&1!sB4!}&W!t`&!sk,!}&3a!}&+a!}&+a!}&+a!}&Cb!}&Ab!}&>b!}&5p+04?!to2c!to+c!to+c!to+c!-:^$!tD'!yJ/d!wt%U!td/!y#/!sF&!u37!xc/!sM&u!sM2g02W9S7dQ!--O$!sO&1Q3j!u|0WQ2CQ3_!s{$`!sO/O2O1S7eQ!-09$!s<'S7fO2!,:V%!%58&!s9$1MQ3bQ7e!wR1!#4PMj!#4P%h!#4P_i!#4P'g!#4PBk!#4Pmg!#4P'g!#4PNl!#Pf[!y`1f!y`Bg!y`Ig!y`9Q!y[/g!y[Kg!y[,g!y[,!s<$S7h!y[5h!y[,g!uw/g02XMS7i!uj3!/?I%Z!#5q+j!#7Q;f0!wt0i!#5k$i2M1z!vv$Mf7Q1Uf1O6!st,i!#8G<1U!su0!/@l&44Q!,foY6!$N@%5!$N@_5!$N@'5!$N@B6!$N@m5!$N@'5!$N@N6!,{BX!,fK\6!$HH%6!$HH_6!$HH'6!$HHB6!$HHm6!$HH'6!$HHN6!,{BX!,fK\6!$C2%6!$C2_6!$C2'6!$C2B6!$C2m6!$C2'6!$C2N6!,{BX!,fK\6!$>V%6!$>V_6!$>V'6!$>VB6!$>Vm6!$>V'6!$>VN6>!w'Y!,fK[6!$:\%6!$:\_6!$:\'6!$:\B6!$:\m6!$:\'6!$:\N6!,v_Y!,fK[6!$7D%6!$7D_6!$7D'6!$7DB6!$7Dm6!$7D'6!$7DN6!,v_Y!,fK[6!$3,%6!$3,_6!$3,'6!$3,B6!$3,m6!$3,'6!$3,N6!,v_Y?Q4@g02X!#D+-UfA!#F$-!s?'O2S7jQ1MQ3PQ3{!sw$+06E!,g+E6H!008$4I!vK$O!,\M/6Ip,!,NX56I!,A=<6I!,4^<6I!,$c<6I!+uL<6I!+jqK6N!+jq/7k!w;+!wA'!+jq56IQ!+jq2!v$'1!+jq,!ssBV!v853!s?/!+jq86I!+jq:6J!,eO}6N!}>&L!}>`M!}>+K!}>CO!}>nK!}>+K!}>OP!}>YI!tA+!zQ-L!|$9L!|$>L!|$>L!|$>L!|$>L!|$MQ!|$1l!|$HL!|$5L!|$6l!|$EL!|$;L!|$;L!|$<M!,eO]6M!x$9M!x$>M!x$>M!x$>M!x$>M!x$MR!x$1m!x$HM!x$5M!x$6m!x$EM!x$;M!x$;M!x$<N!,eO{6R!#5$%P!#5$_Q!#5$'O!#5$BS!#5$mO!#5$'O!#5$NT!#5$X!zB'O!{q9P!{q>P!{q>P!{q>P!{q>P!{qMU!{q1n!{qHP!{q5P!{q6n!{qEP!{q;P!{q;P!{q<Q!,eO[6Q!wg>Q!wg>Q!wg>Q!wg>Q!wgMV!wg1o!wgHQ!wg5Q!wg6o!wgEQ!wg;Q!wg;Q!wg<R!,eOy6V!#4X%T!#4X_U!#4X'S!#4XBW!#4XmS!#4X'S!#4XNX!#4X`S!{X>T!{X>T!{X>T!{X>T!{XMY!{X1p!{XHT!{X5T!{X6p!{XET!{X;T!{X;T!{X<U!{XNg02Z!xH$U!zh++06Tp+066O!%fS+6UQ2RQ4h!yJ&!/0H%2[ep+06V!sa/Up+067!sa/VQ4yQ4!,Kg+!s`$]Ap+06W!s`/!u2$8!s`/WQ5]Q4!+~c$!u{+Y!sR$O1O2!so$^^p+06X!so/Wp+069!so/XQ2f!u4$!t2$WO1O5p+06O!uE&XO1!%sC&RQ!%ec'q!#sN&5O2S7r!%{z+7!$']'!yD'sQ6RQ2R!s_&t!%~^&RO2S7u!s_,2U!s_3v!%tW0!%ti$!%t]-!%tQ-!%ti-RQ!%d7'w!te'FO2S7x!tv-!&+'27yQ6R!%ee+z!%~B&eO2S7{!s_-B!s_3|!s_$!%g&&}!s_'bO2S7~!s_-?!s_280Q6R!%qk'8!&0w&4yO2S82!s_,6!&'>283!%w9;6RQ!%iH&8!&1@&7:O2S85!tX-;!sw36!s_$!%l$%87!sN'0O2S88!s_-1!s_3!#xp$Z!%xY2g02`<S8:!&$Q$`ZS8;Q1Zf2O2S8<f!%xx'O4S8=Q!&%]+a8S8>!%y&6g02a\S8?!%yF8!%y]?dg02b@S8@g02bgS8A!u$$3O2S8B!%yg%S8C!skA8BQ6eg02cJS8D!s|$!&&Z$SO2S8EQ!sz&!1Ff%2S8FO3S8G!t++HO7S8IQ31Q6`O1Q8IO8!%{&:i2N4__x1pB012Ni2O4__x!#8}$O!w1&1LQ!1FI'QQ1!0h#$8JO!$0\&M!&'1$2S8KQ1Pf!/9F%!wB%LO!s,$M!x3+12N!s+$Of0!&=:-!~X$oO1p+06iO!&&6$>i2P9__sat590!&$i$Pi2Q!s9+!&&n$Qi2R!s9+!s_%Ri2S!s9+!&&p$Si2T!s9+!&&q$Ti2U!s9+!&&r$Ui2V!s9+!&&s$Vi2W!s9+!&&t$Wi2X!s9+!&&u$Xi2Y!s9'!&+z%Yi2Z!s9+!u4%Zi2[!s9+!u4%[i2\!s9+!u4%\i2]!s9+!u4%]i2^!s9+!u4%^i2_!s9+!u4%_i2`!s9+!u4%`i2a!s9+!u4%ai2b!s9+!u4%bi2c!s9'!&,+%ci2d!s9+!u4%d!s+$L!xc-!#@R/!'o7'6XO1O3S8NO2Q1PQ8NQ!1Ky$g02cmS8!yl$5h!sb0!/7}'6Y!sb%P!&AB%5?O2S8Q!$+7$1tQ1Z!$'q06!$R3'6Z!s`%RO3!z{$Mg02dKS8SQ8PQ8Q!#9H%7qQ7sQ7tQ!#8:D7!tN'Q69Q64!%{#%8Q!#4?0!&;N0?!&8f2!&8c/!sb0!sC$!#9F97wQ7yQ7zQ7|Q7}Q80Q81Q!#7&=84Q86Q87Q!#5t$!&/L2!#5a$!}W$T!&/Q'!#5M8Q!#5H9!#4^G!#4S&aO2!#48'UO7!#45+!t&^g02dnS8V!s7$EQ1@O3!t2&O7!#53<!#5'$!#4r2aO2S8W!{-%!#4a&8Q!#GT$!#4T+!z#17!,W^'72!z#%XfIO!}z%!&2;$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$di2e!}`+!t_%ei2f!s9+!#3[$!&;A$LO3g02eQS8YQ8PO1S8Zg02fg!s3$O6!|p%Q8ZQ8P!sP$h8S8[g02hYS8\g02igS8]!#CL%[g02k3S8^p+06]g02l=S8_!z>$nQ1Zp,1S!s0%Q2A!s9'!-{V%!s=%!#H1'!s5%!}|+!s\'~!sE1Y!sE11N!s/'V!s?18RQ2r!#>'$3!s$5g02lZS8`!s0$mgS8ag02o0S8bO4S8cO3S8dg030:S8eg031HS8!,Vo7!s%X6lO1S8gO1S8hO1S8iO1S8jO1S8kO1S8!sD$mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90Q4}Q4lg032VS91g033dS92Q8fQ!sL$93g0352S94Q4xO1O2S95!&MI$96O4S97Q2nQ8\Q8eQ96Q2[!uK$8O1Q94Q1NO1O4S98!sJ%g036@S99Q2tg037N!sI'!sQ/:!su-0Q51Q4lQ91Q92Q93Q94Q2Q!tR%;!tR&<O4S9=!s[-<!tR:>!t#04s!t#$5O4S9?!s@-3Q4xQ4lQ!xM+!vC%@O1S9AO1S9BO4S9C!sX&!t|03Q2QQ4h!sa&!sT%DO1S9EO4S9F!sY'!ut&8@S9G!uM$BQ9EO2S9HQ!t'%I!sP292S9Jg039dS9Kg03;2S9L!vY,BO2Q9LQ9H!s9$!&Gl%1S9MO2O2S9N!uz/O!t%/Q9J!tK$!sE,P!uD-1Q9H!w%&Q!vp:R!u|70Q5Z!vy$!ww'5\!ww%SO4S9T!t01!&T&%9U!t0:V!t07HQ1N!sS+!}=5!w:%WO1S9X!v$%YO1S9ZO1S9[O4S9\!t|1W!t|02e!t|%]O4S9^!t|1]!t|&_!t|:`!x{05\!t#&8fQ9W!ty%!t`$2S9aO4S9b!y[:e!y[&!u-%cO4S9d!w~1!yN%aQ9cO2S9eQ!sv%f!xK4KQ!y?/aO2S9g!s9$eQ!y5'h!u7/i!sh4a!sE/j!sE%g03<@S9kg03=NS9!}U%e!v:&mQ2[!&-Z&!1Ux$9nO3S9oQ9l!|l&5_O3S9pO2S9q!up-m!vt:r!vE39k!sr$!yJ$!t'%s!s7$eQ!&ZN$3S9tO2S9u!sV-sQ!t?%v!sj10Q4!/3p07]!&<D'9wO3S9xQ!ss%y!s_-x!ss&z!th:_!th,{!se&|!sH-{!se&}!s:-p!sN&~!sy4!x`/!w}%S:0!x`%:1!x`7!xP$:0!sQ&2O2S:3!vn-:4!s['j!u+11Q:0!x3%:5!u7+:6!t{%:7!sS,:6!t{%:8!x+,!sY%!x+5:9!uG4:!uYC4Q1SO1S::O2S:;!ua&<!ua=;!ua&=O2S:>!tK/?!ua=!#95%:@!ua,A!ua&B!ua-A!ua&C!ua-@!ua:D!uO-rQ8\O1O3S:EO3S:FO3S:GO3S:HO3S:IO3S:JO3S:KO3S:LO3S:MO3S:NO3S:OO3S:PO3S:QO3S:RO3S:SO3S:TO3S:UO3S:VO3S:WO3S:XO3S:YO3S:ZO3S:[O3S:\O3S:]O3S:^O3S:_O3S:`O3S:aO3S:bO3S:cO3S:dO3S:eO3S:fO3S:gO3S:hO3S:iO3S:jO3S:kO3S:lO3S:mO3S:!vF$oO3S:pO3S:qO3S:rO3S:sO3S:tO3S:uO3S:vO3S:wO3S:xO3S:yg03>ZS:z!#DR&!&Jq'Q6{p+021Q!#Of$6{Q!#O7&Q6{f0!#Ns&!&U\&{O2Q5hQ6{!&j2&QQ5?Q2C!&Vw$:{O2S:|O2S:}O2Q8SQ6{Q:}g03?nS:~Q4y!#Nw$!/nb%ZQ5?Q1NO3S;0O1S;1!s<&4yQ1W!t%'O!s\'S;2!tK%!s6+3!#k'+g03@OS;4!t1+!&ag%!sN$5!#Rw+;3!sB%;3!sB$!#Jx&g03A6S;6!se/!tj%2S;!/HJ$!s7$!se%MQ;3!sB$!se/]S;8!se+;!uW';2!uW$!sM+BCS;9!sM63Q4y!sM'!s[$!s:$1ZQ:~p!&k%';:Q!vB'!s;$!vC-!sK-;O2Q5i!v9,S;<Q;4!sG-=Q!v0%65!uL$i!v$0S;>Q;6!sT-?Q!uw/5i!uw%!&ri$!s\-@Q;8!s\-A!uR-;!uy-S;BQ;9!sO-C!sO,5ip,1S!sP,D!sa$Z!t:$ZQ5w!#]j+8O2S;EQ1Pf8Q:}O2S;FO2S;GQ1LQ!s>'!z^/!t9%HO2S;IO2S;JO2S;Kg03BiS;!sY$;F!s+$Jg03CRS;M!s4$EQ5|p-0Q;EO2O3Q5zQ!#_^%PQ1Zf!#VH$7!s4%Q1Zg03D8S;NQ1Pf1f0O2O1i2g1y!sM$g!sS%S;Of8f8!|\%f8O2Q:}Q;Ig03DVS;!so&!s%02S!t:0!s18!sJ$!vB$|!tV%E<S;Q!td+E_S;RQ2S!td&4O2i2h1m!sc$hi2i1n!s1$iS;!vQ%S!&rk&SO2S;TQ:|Q;HQ!tl81Q!tlE1Q!tl/Q!tg'Q;RQ1Q!tb,!t]%!tX'U!w}%!sZ&!x-%VQ:{Q5?g03FCS;W!#xF%!vE&CQ2C!v=;!w6&Q2Cf0O1!t9&7S;XQ4l!~4$VO<OBOBS;YO<O6S;Z!#oN&!#mzF!#[B-7Q1SQ!z#%[!&o$+;H!#4?';I!#jV1;\!#]@/;H!&o$3;]!#]C/!sh0!sF$^p-0!s%/!wn62nQ6Yg03FhS;_g03GTS;`!y4%H=S;a!s1&fS;b!w6$!,oS';cg03IGS;dQ1ZQ8hO2S;eO3S;fQ!sg$Q!s?%6lO2S;g!s:04!s:$hQ!t+$Q;c!s='jO2S;iO3S;j!1p6%;kg03J0S;lQ!td'J\S;m!s1%KES;nQ!xt+o!sn&3!~c$pO3S;q!tF08iO2S;r!s:'h!tc1kO2S;s!s:1gO2S;tQ!t?$Q!t/,!#?G$O2S;uO3S;vO3S;w!#WV+3KnS;xO2O2S;y!w$%Q!u8'!tY'!t$$z!s:'!v#+hO3S;{!tS1!vy$|Q;qO3S;}O3O3Q;xO2S;~!t&4g!sw4sO3S<0Q!s^/<1!s^'_!sU4zO3S<2!v@4s!wr4iO2S<3O3S<4!wr&<5!tW-!w?+e!si-!s/%iQ!vJ,Q!vE&<6!ta,!snBi!v;03;O2S<7Q!wJ$<8!s|29!s|&!uh,~!uq-k!t67!y4+sQ!su2!#e{&O3S<:O!#]9/!#f6+:Q1Z!s+6!#tz%f6!#fX%4O2S<;O4f6!sG:5O2S<<O4!sI-8<f6!#uk,<=O4f1!t4;!s{86O2S<>O4S<?!s~/!sB$3O2S<@!t0/O4O4S<A!#hMC!#w393LZS<B!#w3UcQ!~0'<Cg03M>S<DQ6d!#gb&6S<E!#hn'!#hT@AQ1ZQ2MO2S<FQ<Dg03MeS<G!sB$DQ1ZQ<C!#w>&1Q2I!~0$<HO3!s;&4uO2S<I!#i,+8S<J!#j9+!v,O!#yvBQ6eQ<C!&tJ&!#kDA!srC8@!u7&3ZO2S<K!&uI'!s^?<K!tR0!ud%L!udZ!whK!wR%<F!xc&4xO2S<MO3S<NQ<DQ!wq3BO3Q<KO3S<O!wY+!tpBg03NHS<P!vgU!tK$g03NlS<Q!ye-;O2S<R!tj&!u-%2@O2S<S!s:03}O2!uM'2O2!#5x$TO3S<UQ!s-%VQ8@Q<F!wdI!vG13KO2S<WO3S<X!sl$U!w}+!wxC!t5AIQ!|z/!srC!vu:!zu]!v++S<Y!txB!un$!wE&[O2S<Z!uy,!tO9g03OOS<[!sB7f8O6S<\!tBG!#u#+0Q3y!#8]$]!|D,!vSr!t}:9O6S<^!t}B!yw%!v6D!t2;:O6S<_!t2H!uvO!y4X!'3M'2!s%O!-?8Q!'DD$!s$_S<`O2S<a!}J0S<b!w%;;O6S<c!vR\<Y!t#;<O6S<d!#}_i!{Y-<O3S<e!x\+S<fO8!s$,S<g!s/%!#}s@!s+$Oi2j4__x!#\4$ji2k4__x4!s4$ki2l4__x5!s4$li2m4__x6!s4$mi2n4__p!$4l$ni2o4__p!#Nw$oi2p4__p!sz%pi2q4__p!sz%qi2r4__p!sz%r!#M/D;0g03P3S<h!#NN%<i!$-M%3!#YU'f6O2f4!#YG,<jQ!#\B,!#BO$kQ1Pf6!#YA0<lQ!su'Q1Wf5Q4xO2!s},3O2f7O2S<m!#[g,PPS<n!t#$WQ2:f4!/um$<o!s-$f5!#Yt$!ss$!#8m$pQ<o!$7W$!u+$7Q1NO3Q<n!tm,!t1$!$BD$Wf7!s]&rQ2[!$86%f;Q1MQ<r!$or%O2!sd%f=!tT,7!tL$!tY&s!sa->!sa$s!sa,!tD%<`Q2:f8!sW&tO2f@!$3d,f:O2S<ufB!s:/9O2S<vQ1Pf9!$3%&TO2S<wO2!#S80!s+;S<x!sA8!$:6'!s+$!2YK$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$rf0Q3MQ3|Q1MQ3xQ46!wH&N!s1+3xp!0Pb$<yf=fCf<!$GK$2spfDfBfHfIp+02Op+02Sp+04dp+04hp+04lp+05HODS<z!|H$!$--dLO4i2s2r!$8:$si2t2q!s2%ti2u2H!$8x$ui2v2H!$9?$vi2w2H!$9^$wi2x2H!$9}$xi2y2H!$:D$y!s+$4i2z1q!s1$zi2{2H!$-?${i2|2H!$-^$|i2}2H!$9L$}i2~2H!tK%~i301HpB2130O3O6O8Q1vQ6Z!2-T$<{Q<{Q!$SR%?Q<{O1S<|g03PjS<}!#i$%\Q2!2N^$3R0S<~Q!$-]$^Q!$-Xd[!$-X@[!$-X:!s?-!$:V,[!$:V'[O1O3!$-q>Q8`O3Q8aQ8bO4S=0Q90O2S=1Q4}O2O1Q4lO4g03S:S=2Q<{f!sD$3O!%Kr%g03S\S=4f0O1Q<~Q=0Q96O2S=5O3O2i312bspB0131O2eQ!$2<+Q8cQ97O4eQ8[Q8\Q8dQ98Q:xg03TYS=6!sN'!vl$3KQ4y!+FQ$!$<VS!$;Jt!#7i%!$;M3!$;C]!#<H93O6S=7O7S=!#KA,C!#;9GnS=!tw'1LQ1[f1O2S=:Q8K!#4A3nS=;f0Q3Mp,1Sp+05E!$GG&!s+$!$9o~!$9o?!s+$LS=<!xc~!xcL!'IRa!#S{$W!#N>'!'IG9!'W>%KO2!'IO/!wI~!wII=!wI7!'^2$RQ5LO1S=>O2S=?!#h<+=>!#h<'!#<7$!sH%@!#hG1=A!#hG/=>!#hG3=B!#hG/!sh0!sF$C!~a~!~a=!#CR/!~j4!#^g52!#_A+2!#^7-S=D!$V?/=E!#3NB!#O<g4O6S=F!#U`F8BQ<WO3S=G!#OJ`5O6S=H!t@A!t2&!#OJe!#Lw<6O6S=I!t#-!t`F!#T7-5LO1O3S=J!#[^'!#KKH!#7>$!#J[$!#JS$!y]3!#Fp$!#H&&0!#GK$=K!#Fh,3Q1MQ=K!#Fh8!#GA$O2S=L!#Hq,2!sm$Q!}03!#Ej3!#ER/f0Q3|Q<yQ3Jp,!'Mk$Sp+04cp+04kO!#C;$!#4K~!#4KJe!s+$!$KE%S=M!#8z~!#8zK!#>\A!#W;U8B!{~$!}F+MO3S=N!#UK&=O!{&BNQ6eQ=G!}p,!$R/GMf0!zF%4xO2S=PO2S=QQ1PQ=PQ=K!#M$%12Nf0p,1SO!#H?$!#:P~!#:PKO:Q1vQ!#IH-<|Q!#I;2Q=5!|h%!%_@'O4Q!#FX+Q!#FS0!$7F%2O3S=R!#}S$!#FR78!#FR0:Q:wQ5}!sy&<~!sJ$!sr'S=SQ=SO3!sk4:O4eS=T!sn-=Q:vQ!$5O-!'Y+%Q2Up+020!$5O%2U!x'$!t;$2U!$5O32U!$4&$2UQ!$51&!s1$Q:~Q2R!$2+%!$4n&2R!$4n/!sF&S=!sj'!s6'V!#W:+Q;4!sn,!$4^,=V!#>K$=V!#WA/Q;6!sU,!$1U,!sU%MQ=V!$1U/Q;8!sU,!$0}&=U!$1N,Q;9!sH6VQ2R!sH+=U!s:&1ZQ;:Q;<Q;=Q;>Q;?Q;@Q;AQ;BQ;CQ!$1m4;GQ;KQ!$&s[;[Q;\Q;]Q!$%_KQ!#}f+_!#z83!#}d'{Q;i!#O/%!#yX5!#|7'rO3!s:&<0!s/'3!#zh$=WO!#zh/=X!tE4!t<+g!sk,<3!tE=!$&u'jQ!t+4Y!#{n&!#|u&!#|$'!sA+=XQ!#{<;!#xsD!#v6D!#sr~!#sr62QO2S=ZO3S=[Q<DQ!#sY6!#cUN!s+$j!s+$k!s+$l!s+$m!#?H5B012q!s+$!#beE<jQ!#ac32QO2Q!#aR+Q!#]vxQ!#\jn!s-$s!s+$!'vp$u!s+$v!s+$w!s+$x!s+$!#\@%!s+$!tN%{!s+$|!s+$}!s+$~p!#[v1!#9LC1Q51!#Y0'!#9G<<O2S=\O3!#9B==!#9B0>Q:uQ!#Xi42R!#Xi$=<Q==Q!#A9~!#A9~!#A9R!|]%!#JG&S=!#tOA=]!#A9`!}y%_O2S=`Q1PQ=_!#A9~!#A9~!#A90\!#A99!#@r?>!zV1?Q:t!#@&-!-YV&!#`C%G!#@&%4yQ!#@&'4y!#@&,!zn~!znj!#H+B<DQ!#H\'!yoF!~l%PQ=PO3!yV~!yV`!$QY%!#DU&!s1$!$L+%82Q1P!sC'S=a!#Q=$!s<+;IO2S=bO2Q;!s<$=a!s+$bQ;MQ82Q82!$KV%82!$KVA;O!y[%!#F;%4y!$K/&Q!$F`$!yO~!yO5!#CF,!#5KZ!#g<R!#W>Q2!%%O$=c!#5j'dO7S=e!#}-B!#c@B8@!{C,S=f!#PyF!#}M,!$|+M!#X$$GO2S=gO2S=h!#J_+1Wf1!#Q=%iO2S=jQ1PQ=iQ!#w?1!|X+p+05!so$!tF%!#WP~!#WPWO4!#?7O4s!#?7E5O2!#?4??!#7\0CQ:s!#7\/!%BV/!s/+f4!#7e%!%EI+!#4p&!sI+!#7q~!#7q~!#7q38BQ<DQ!%;N'!zxAS=l!v&+f0!u{%1!s>$mf!/`/+!#7z~!#7zV!x5+!#8$&!s7-!#8-%7!|l$!sO0S=n!#84$!sB2!#8:$o!#8:$7jQ=n!s+$oQ;MQ7jQ7j!#8:%7j!#8:D!z94!#8F%!vh+!#8L~!#8Ld!#Mo8!$RS1<!#T4'7!#S%&uQ;pO3S=!s'$q!#S/%!$N~+!#mj2<!$M^'!#mo&3!s6&<;f4!#m^-r!#mt$s!#9wY=I!#m3I!$Fr$!%C}+!3RX%2S=tO3S=uO3S=v!#lE1S=w!$<jwdQ6e!}v,S=x!#ls:7O6S=y!$:l_\O7S=z!u=z8@Q8!$E7'={!#4eAFQ6eQ=u!sV+|O7S=}!#VZ+!$;@'!#V\W!#nr?!s%&Lf4!#nu'8LO2!#n`%S=~!#`e%!%HR%>0f6!$6/-5O2S>1f8!s:/4O2S>2Q1Pf4!%Hz%5!sr$>!&xm%!sB'!$6TC!#W;<!#oS3MQ3QQ7jp,1S!%In273!#;U-\p+05Cp+05Gp+06mO!vf%!#?H~!#?H~LQ1W!#?#&3O2S>4Q4x!#?SEB!#?SAC!#i}3rQ!#iG/FQ:q!#?e-!%[x-Z!%G\-f5!#?g%!sB-!#?h&!$4Q'!#?i~!#?iU=lQ=mf0!yV&1!#>D~!#>DX!%@\,!${G1hO1S>!}L$6O2S>7!#>c$!sV,>7!$tr-!%LK,2S>!+GM$!sQ-O2S>9!}k&!sC2!tF/1nO2S>:O2S>;O2S><!#?6$>8Q>9!s+$<Q;M!s/$8!#?6%>8!#?6D!yb6!$rq&!u',Q>7Q>;Q!$tc^!$sv';TQ>6Q>:!$sk_!$s:';VQ>5Q1nQ!$s&M;X!|S$n!u^'!vv$=O<S>>OBOBS>?!#Ap~!#Ap+7Q1SQ!x?%@!$21+>:!$21'>!%_X2>!$1~0>:!$1~3>!$1~0!sh0!sF$C!$10L!vl-!$nS1!$pK$!$AF$SO2S>DQ;|O3Q=p!#BxC!$1d7<@f3!#Bs,>EO4!$1d/>F!#B}ZH!#>RC!$\c'5o!%RQ'O7S>G!#@B|<R!#?j&>HQ=IO7S>I!t<DI!$UPr0Q1:O1!%T1,S>J!#A6W!#A0&!#A#2!$0W$f1!vx%2S>K!#@L+3O2S>L!#@g$M!s=,!sM$NQ1Pf!4''$S!sO%OO2S>P!#5y%LQ1Pf3Q5t!#@f;!#@`6!#@Z%!#@T$5l!#@Q:p+02Q!#@F,!$M[$!#@F~!#@F~LQ1WQ>4Q2Q!#@;$h!#@;>E!#@;AF!#@;0IQ:p!$JG~!$JGQ!#Wv6=!#3<Z{Q=F!$:YJ!#q$18FO3S>Q!~?+R!$:UNS>S!|Q-LQ8Kf2O2!|S%1Wf1!|-%TO2S>U!{T:nS>Vf0!#?+'71!%{E$2!s5-!#Ht&p+06k!#xW%!#BR~!#BRL1M!$1s&BO2S>W!s4'HO2!zO6I!zO1OQ:oQ8OQ2lQ6iQ2l!%>x,!s;$1Zf0!&lT'1Nn010!s#$20000S>X!sJ%g03V5S>YQ!2'R/!#Gh&O2S>!+uT->[!sx<O!%=d$O1i321b!|d$2!tm&2t!tm3!sk'>X!s]+!sX%S>\!%|6+5<!$2k$>]Q6TQ!,%j'!/}D$!$2Q-!#>m&^!+yh%!s\%_Q6W!s\19!s\8`!%x^%!s\%aQ85!s\0!s@&!s\3b!%x[%!s\%cQ88!s\10!s\8d!%~^%!s\%eQ7r!s\15!s\8f!%~[%!s\%gQ7u!s\,=!%~P2>h!%~DS!s~%iQ7x!t\1F!t\8j!%~A%!s\%kQ7{!w+1e!s\8l!%~>%!s\%mQ7~!s\1b!s\8n!%~;%!s\%oQ82!s\,;!sT4p!#6?/!$ScB!%'bWf!$yV/O6!$S|<!#QB$!|<+O3Q!$kO&!$T5~!$T5EL!}A81N!}A+eS>qQ!~q8!#O9%r!~q/sg03VRS>tQ1!~F$>sQ2tO3!wk$!~E'Z!wp'!s<0rO2!sZ'[!sZ$!sJ%g03VmS>uQ!t6/!~t&>]Q>^Q>_Q>`Q>aQ>bQ>cQ>dQ>eQ>fQ>gQ!{dP>iQ>jQ>kQ>lQ>mQ>nQ>oQ!y\1!#J9Bt!#I{6S>v!#exF>EO4S>wO4S>x!#=QB=x!#bs\=HO7S>y!sgZ={!#I&%z!#>_H6fQ8@Q!#>Q'!#H1oP!4K,&>{!#GB$!#aM$|!s3&6O2S>}!yz/1Wf3!sJ%~!#GcW!#WD'o!#?>&!$cX$!s<-!#?E,2D!#a>&6i!#Gq~!#GqELO4O6!~G82lQ1ZQ>s!#>Z<?!#=c+e!~f$!&gF/?1Q!~J+?1Q6iO3S?2Q3O!~@&3OQ?2!~$+WMS?3!sh1!~%~!~%CQ!$&kn=xQ=7O7S?4!|#+=x!$jfH!{<'LQ>{f!vs$5Q>!zR5nf0Q3Q!yx/5?!$je~!$jeE!yn5!yf%?1!yf<Q!yf0!sa+!#Fj%NO2Q=S!sB%!#Fo1O!#Fo0PQ:n!$qa~!$qa~!yG$!y?-!#?bV!$#n$!#?b,!z&P?5!$#{%!#?s1!z3GAO3S?!$|6$!#MO~!#MOL!y[+>W!yS;P!yS1RQ:m!$Fe,!#@g,UQ>rf7!yo~!yo~!yo5!$wpK?7!y/,!$wf7?8Q!xb~!xbU!wg~!wgN!#Yu,!#gK6>DQ<7O3Q;!#g@=!$qBD!#eAW!#fS$kO2Q8@!$3t,!#Zx/!t>Q>H!#Di$?9!#D$I!$&G$!$+$'B!%PG,!$o4U!#D'/LQ1MQ5kf0O2!#[j$LQ>Nf4!#mR'8L!#Cf3!#[o1!#CZ'3MQ5p!#d?0!%44&5EO!{Y~!{Yf=?Q=AQ=BQ!$z?~!$z?=Q!#bYr!$x{J8GO3S?:!$2P1!zVI!s]%!$vY,!zIN!z@-!$vB,8J!$-K'!s:&1!$-_$!%#/1!z?0f0Q7j!#kK,!$+l+!#bs~!#bsQ!#k=/!$BX~!$BXN!z3:!#S`+<@O4S?;!#SKC}!#s[B>R!yaA>QQ6eQ=v!z@+!#R9N!uA,8MQ1LQ>UQ1PQ>T!yV%>OO2S?<!$KA2!yX-j!&V=4!#iW6S?=!tP$!$[x~!$[xq!#qI%QO2!$\$VR!$2u3l!$2u0TQ:k!$2u-!-+&&Q5]p+02!$\:&5]!we$!#LG$]!$KG~!$KG~!$KG4!#6C'!#>b%\O2S?>O3S??Q<DQ??!#>j&!$\SI1Wf0!sl&@Q?@!$\]~!$\]d5]!$K['!s1$!$3o/5]O2S?AQ1P!sN'S?!%N9%!s<+;IO2S?C!$3D$?AQ?B!s+$CQ;M!s/$A!$3D%?A!$3DD!z1$!%}O&]!$\h~!$\h~!$\h?!$[ag!zQ-!#=o??!$[^U!$[H3!{0%DO2S?EQ1PQ?D!$[H5Q!$[;~!$[;~!$[;15Z!$BfES!$%QAT!#6o0VQ:j!$sI55]!$sI~!$sI~!$sIU!zp+S?F!zsG!$s;W?@O2S?G!zc$@!$s1~!$s1eS?H!#>:OU!#>:XV!#>:3i!#>:0\Q:h!#=v%>r!vk$!ta=]Q2L!31M$!%6y=!%Wx-!/Om'6!&G7$?I!|F/!#>|$g03Wm!#\f7!&lB1O2S?JQ2:Q>r!#k6/KQ>rQ8Rfa!#H]~!#H]d!#HMf!$>KFQ!x9$QQ8BO3S?L!#8wHL!$Wr/!#I,`!$$B%:Q>T!#l&$M!#W+$?MQ>O!#I5>Q!#Hg~!#HgRS?Np+06QQ?KQ?N!#qL'!ys~!ysL!#V\=!#N[B!&%j+BQ?L!#\n'!x[G!xU'!#Fa'!xK%O!%'1%:Q?Of!'41$3!xI/!$T?-!}m-!t-$!xW~!xWMg03Y>S?!$PL&?JQ?J!$Qs,?K!$O>&!2'v%Q?J!x|~!x|~!x|2!#p=$!#35$!y&&F!&/h$8F!y/\!xx%1W!&H&$S?!-J'+!y#/!$/\071!y#~!y#VO8O=Q1WQ>rQ1NO2g03Y[S?RQ>r!&uf$!#=IKH!#w}$!%KrI[!#E'A\!#=`0^Q:g!#Tb/!-`l%Q2fp+02K!%Jz&f!}k,2f!#Tb~!#Tb~!#TbC2eO2S?SO3S?TQ<DQ?T!#TbV!sl%UQ?U!#Tb~!#Tb`S?VQ5hQ2f!%Os+f!#Te22fO2S?WQ1P!sN'S?X!#Te%!s<'!#Te$Y!#Te%WQ?X!s+$YQ;M!s/$W!#Te&W!#TeD!z4$!%Qd&!tJ$Z!#Th~!#Th~!#Th~Q8@!zW,S?[!#BrAT!#Tkf!{9%\O2S?]Q1PQ?\!#Tk~!#Tk~!#TkFW!#TkE]!#6fA^!#6f0`Q:f!%I66f!#Tk~!#Tk~!#TkV!zs,^!zsG!#TkXUO2S?_!zc$U!#Tk~!#Tkg`!#TkO_!#TkX`!zI1bQ:e!#>1/!'SA9!#S2%aQ?af3!#>F%?a!#;2-!sX3!$W1$?b!#>^~!#>^X!#L]c!$GO'!#LRS?OQ?O!#L;4Y!#L;&!vb'!#F:~!#F:RQ5hQ?a!#>Y'!s1$!#>Y/?aO2S?c!|t$!sN%S?d!#>Y%!s<'!#>Y$e!#>Y%cQ?d!s+$eQ;M!s/$c!#>Y&c!#>YD!zD$!#>Y%?a!%8\~!%8\k!uD'!#Zg'!$t\=XO2S?fQ;iO3S?g!%8u6!sT$?f!%8~$?hO3O3S?i!$4l'!%f20!%9`'!t30nO2S?jQ;tO3S?k!sy'j!sy$!%fK0?!&d~&!tZ+!so/2_O2S?l!$vZ$!sN&!su-<7O3S?m!%f;'!&bs2!%:u>!%:k'!$vv-?nf5!s@'<f5!s@/oO4S?pO4!#BRC!$TEZ=y!#J^I!$6M%!%;L$zO2S?q!&Ot&!w>$rO3S?sO3Q8@Q!%Nd'O7S?t!thC!%9]D!#<i@FQ<DQ?q!#<i'u!su`!ug&!u^%4O2S?v!u^'!{'$wO3S?xQ8@!v0&?w!$n:$?y!tO+!uFa!#F~%!$+I&S?{!#Gue!$p$+?|!#8\C!#Gu2!s$,!#csL!s+$!%l--!$YA:!s%$>{Q1Lf6!$4r'1Qf4!yn&}O2S?~!3kd&@0Q1LQ<kf8O2S@!%ws%f4f6O3S@!$5Z&6!wq%@3Q1QQ1Xf5O2S@4O2S@5Q<q!#Io/6f7O2S@6!#eP$@6Q!&L;L!#en4!s+$!%m--!$>&/3V!$>&$!5zn+V!%<n&!#;r$3!#;r,p+0!+bd$7!${['Yp+06kp+06lO!#f~~!#f~P!${e^5\!#KMEa!#KMAb!#qo3d!#qo0dQ:c!%<z/!'of,Z!wM'6!%/=%!#@h$!sB,!#D9'!&Jm&!%<z~!%<z^V!%<z~!%<z^!vj+!%<\'!s8-!%<\0V!#Hc+@!'1&$!sc0S@!%Go%!sC4;O2S@9!#Bf$@7Q@8!s+$9Q;M!s/$7!#Bf%@7!%<FE!y-5!#iN&!tm,!%<F%!%9g~!%9g,>@Q>AQ>BQ!%8SX!#Bx:?fQ<3O3S@:!s=3;tO!%Tx-pO3S@;!#@y'!$PX5!#@j-!%8h'!&CN,f4Q=r!%8j1@<!$HyZ!%TiA!#=Q%8O2S@=!%6939!%69,S@>O7S@?!$QM]yO7S@@!#@N`!t~%!{G$AQ<DQ@=!tn+B!#@YfBQ?w!#Bv$!#@@'@AO3S@!&yY&S@D!uyDC!sH+!%9d&!%Sxc!%So:Pf2Q!/11$S@EQ1LQ>2f6O2S@F!#>,%3f4O3S@G!#>,%3!#>,%H!#>,%4O2S@IO2S@JQ>!$TP$1Q1Pf5!%9r>!#=mH!$Tk0q!#=g2!#=]'!#=q'p+02P!#=Y7!vN%!#=Y~!#=Y~!#=Y&2e!%:@Ec!#=YAd!#=Y0fQ:b!$,y~!$,y~!$,y&!#HaE=t!}5+K!$V>H>Q!%:Q+>QQ=tO3S@!$-7&!$,`X>NQ1M!$Oa$Q>Tf3O2S@MO!$O_?!#?P&!#[$5p+06jO4S@N!tH$!#?k~!#?kL!%:;+aO2S@O!s4'eO2S@P!zM6f!zM1iQ:a!%:>;!%9u&!%,}%?b!#DX+O2S@Q!%,w,@R!%9jDp!%9e1>\Q!%/%'?a!#AX0S!t&/T!${R+@T!%-v3@!'{C'!s<0S!%-v'@R!%-v,Q>uQ!t+/!}B&!${n~!${n>!#@TC;|O3S@U!#\C3!#[E'uO3S@VQ?hO3S@WO3S@X!%/Q4@Y!$j7+s!#Ye{<Y!%-C$@Z!#=pe=t!#=p'!#V|+@[!t$C!#3uJ!%/g$!#3g,!#>2_!x;2!%/_%2!#TK$\!#=a%4!#=a%]!#=a%!&ZP$@^Q>1!zx/1W!sS$!sb%_!#>[$`!#=o?!#=i=!&lL'!|m&o!#l\'o!#T?1C!%/|'gp+06hO9S@!#3~$!#5@~!#5@>!%0+B@T!%0+<@b!%0+3?aO2S@c!#3R,cQ6iO!3Q}&?b!#3M+P!sV'!sP&!sg&b!/=`%!sM&!%0A$!sM$!#3K~!#3K\@UQ!#h3,!~k,d!#fA<<@!#L=%O4S@e!#30d!~iE!#b/D!#aZ,!#?`B6e!%:r2!~1n@\Q!}c&!y6$@_!}K[Q!|g~!|gJS@f!%3$7@c!|b>gQ!|e0!%3'2h!%3'<i!#?\0jQ:`!#G'~!#G'J!xS3!|$-!{c~!{c[!%4=V!#{E$!%4=/!{||!xz$@_!%4h9!#:U^!#H`<2Ep+05Ep+06i!#Ho$!+Dg$!#Hl~!#HlL!|0+@O!|$;jO4eS@h!|'-qQ:_g03Z<S@iQ@SQ4yQ5!3J#/!v6$48fI!|Q~!|Q\!#9|-@X!'`X$@j!#:82?kQ@;O3S@k!#:;1O3S@l!#_a7<;!#_[/!%Ng4?o!#:T$m!#_aY<Y!#^0%n!#F<_!#wX$@A!#F1'o!#3,C!#FSN!$6~\!#Fj'S@p!sVA@LQ6e!#{c2@AQ?r!wg%q!#v=3!#v9_!yX5@\!#^K%2!#^K$r!#3i&LQ1Mf4Q@`O2S@sQ1PQ@`!#H%%Qf7!#vS$@tO2S@u!#^KA!#u4C!#41,!#u'1!#4;;!#46$W!#4;,:S@!&bZ$!$9g~!$9gL@!#nO&!#3T'@SO2S@x!vh$SQ3WO2O2efY!$?o~!$?oi=O!$FGEQ!xX%!${{~!${{Y1!,,o%yO2eS@y!$SP~!$SP~!$SP95_O2S@zO3S@{Q8@!$CR+!$CPE!%7d%5_O2Q=K!$CE~!$CE`Q1MQ5`!2e_'8O2S@|!x<$}O<Q!'Rb'!#GC%mO2S@~Q9nO2!s<-3O2SA!'&D%A1!%:F&QA!uu%SA!sR$@~!'1}%!#`]5q!#H#0rQ:^!%MW-!#>t,Q@Sp+03]!#}p~!#}pL9Q!'Dh$X!#6>/5O!'Dm~!'DmRA3!#B?~!#B?Z!#a_8l!#zv-?mQ@WO3O3SA4!#ztG<!#zb+!#U],!#zm+A5O!$<SC!&2LD!#3G??v!&Yv0!#awd@AQ?wO3SA6!#xl/?v!#{i+A!t6a!#oQ$!#Cq+A8!#WON!$>r%B!#B5$!#WZw|!#yJ'1O3Q!#y$%!#]s$}!#b0e!#A:'!#AN/!%Nk'!#AE4!#NZ~!#NZQSA9!~<6!%Nx~!%NxF!%tw3!#<}1!&>rD!'IXP!&?1B!$F_2F!#Iz&A!%OK$!'IHD!$-OBA!%P<2!'I,^!&Zu/!tEF!'HWX!%uT0B!&Xi9!'H`$3!#@^'1Qf1Q1nO2O2SA;!'Hg,4Q1MQA;!'Hg83!'Hg%f!'f5&Wf2Q1Qf3!#LZ$A<!'HnF!%v-/!s+$!'Ht%!'g9$!$W%+Q3V!,9,$!08@,!#=5+4S!'I9$!&>}~!&>}]SA=Q@w!$_8Om!$_8Xr!$B43]!$B40uQ:\!$Ae%@S!x{'!'nJ$OQ5]!,,2$A>Q9!x2$?f0!#D$'@Q!#s'$A@Q1WQA>!'~t$AA!#R+$012MQ@iQ5]!s~$W!s+$!sU$B!#E[%!#Cx-fYQ?!,=y$!#7V$5]!$I?$5]Q@|O2O2eSAC!#\4~!#\4\!#@s$@j!#nt,AD!#zaM!#ePD!#YkO@p!#=,^SAE!#=06MQ!$7;'!~V$SAFQ>2Q1M!'w`$>~f5O2SAG!#=?9!#=9=SAH!#doK!#dj/!~8~!~8RLQ@xeSA!#ci~!#cig!#H?'=pO3SAJ!#vj2AK!#mh+!#bwC!#bXD!#b'O!#GJFL!#GJ%LQ8@Q!#`g+!#`cy!#`W$!#RB%GQ!0Ep$Wf3Q1Qf6!#:p%MO2SAN!{[T!#`Dh!#mT~!#mTS1MQABQ3WO2eSAOO<!#8?&NO2SAPQ?RQ@SO1SAQO6!#Vm3UO2SAR!#9W%!#8y$P!s`&T!#9c+P!#94%U!wW$R!#9c%V!#Vh7u!#;;0vQ:[!#:%%4yQ5!6`4$48!#nZ&YQACfYQ@yQ!#X\,ASQ!#X3&A2Q!t6:v!t61yQ:Z!#<99AQ9wO2SAW!#<-&A@Q6z!#;p,!0Pbc4i!0>_&8Q4iO!#MS&3vO2SAX!0>E98Q1NQ5}Q4iQ3v!'$W&!sX$YO!'t?~!'t?~!'t?3!+C#%!uM$Z!#`jAQAXf!'tB~!'tBQ!0C|'4iQ!0Co&3v!0A/$A[!xC9!x:%AY!0CX%!0CM,!x8~!x8~!x8$AZ!x8$!0CrCA[!x,~!x,VSA\O@SA]Q6qQ!0CF'4i!0CA'A^O2SA_!#>y~!#>yM!#;P5!#`T5s!$Bv3!$v]+;t!$wK'SA`!$xA/!$Cu4sO3SAa!s`-!#@/&!sI,u!$wC&SAb!#|m4Ac!#|m<!$w,'!+Y6/!'3]<>!+Y_3Ad!#WgY!#@[E!+Qv%B!+Q/$Ae!s-&fQ!'/x/Ag!#XAGF!+T?&R!#XA'hQ8@QA!$rZ+!#WNY!tLAa!t30SAiQ<\!'3r_^!#d{a=tQ<D!&r<,Aj!su`!#ed1=t!#ed,k!t$C!#e7,!y=gSO3SAl!#:j%9wO2O3SAm!$VE+!xy+=tO3SAn!$aP$Ao!#6/'!t;EAo!#H/%p!s},!tA+4}!tA%!$&-4O!'fMn!#42:!+H5-0!+F%$Ar!s-&sf1O2SAtQ1MQ?~QAr!#]031!'~q&Auf!5uo%<qf9O!+HW&5f7O3SAv!#]L%7!#Id%QQ1Xf6O2SAwO2SAxQ;E!tW06!+\U$Ay!wW$Q!$L;$7f8O2f9O2SAz!#F<'Az!#F<%{!s4$y!vm%!$z>l!'hF/!$zD%|!#Jy72!#Jy'2!#Jy-,2spfGp+04jp+05Fp+06Xp+06jp+06kO!#<=$!#<C~!#<CKi332AppB2133QAPQ!#Jr70O2SA|!#HC%}Q!#Jg&!#J\%|!0XP$A~!#IL7y!#IL0zQ:Y!#U1~!#U1T!%=v=!#:GP!#9VK<W!$WD$!#9HdAi!&D/0!#5rV!#5N-8FQ<M!%_d,!uEH@z!uE&!#4|0!#4tK!#V1,<nQ!#4$$1Wf1!+49$B0!#42,Auf3!+TT%!#3=&2!#3=$B1!#3=&f3!$&4$B!&=T+3!$,&$1WQB1!#33:!~s1nf0!~R&!+49$+02Lp+04iO!+P2$!#U~~!#U~L!#Sc%}!#Sc/!}=9z!#i03X!#i00|Q:W!#Su9g!#VL$B3!#Su,2h!#hg02fQ@SQ!#h\;`!#h\,2fO2SB4Q!%[O$!#h_&B5fIQAIQAOO<!#47;_O2SB6!t]&7!#471B6!#Wm$B8!ux8|!ux1}Q:V!u/&!#Wm8B5!#Wm3B7!w0/!t6:}!t61~Q:U!vv65`!vk-4y!#Wbl!,Cb%!#Wg+!s7+O!#Wl$!$TS%3vO2SB9!0o8K!#Rg&!#Wp~!#Wp~!#Wp/fQ6eQ!#WeDB9!#We~!#WeUA\O@Q6qQ6yQA^!%re~!%reL!#E;;!#P],!#Obx!'o4%!+yWH!#O&$!$3+'!#O&~!%u&%FQ<T!#<9+!#O2]8C!#O2G!#N]D!#M}~!uv$!$C9$!#M=I!#M/$!'s+'!#Lq~!#Lq;=Kf!#7v%?~!%~|$!#LX/6!$&b&!#LU%>Nf9O2QAvQ!#L,0f6!#?G$!#Kj&A{!s;%4x!#K^~!#K^&!$'=0!#K_@1S!#K^~!#K^mp!#KX6A2!#>1-A1!#<n7~!#@x3T!#@x/:1Q:S!$ML~!$MLN!#KI8!%/oD!%/BV@LQ6fO3SB:!}%'!%/Bc@!$ys'O!&5o>!%-w~!%-wV!%-l':0!yY7:1!yY0:4Q:R!%-iJ!%-Z/B;!s3/<!%-g`!%-X/B=!s3/>!$z9+B>!%-e3B!'XD'!s<0=O!$zC&B<!%-e1!t+/!|8&!$z@~!$z@G!%,_q!$2Fq!#EEB8@Q!},-O!$pWz!%+:/@`!y:/?O!$yj~!$yj~!%'SAB>!$yo<B@!|i+eQ@cQ!$zZ3@gQ!sJ0!$z81:3!$z8;:4!$z83QQ!$qE-:7Q:PQ@iQB=!$q@~!$q@x!$pY,!$4+~!$4+7!||E!$o1\!};+SBA!sVAB:Q6eQ!$np~!$np'!$nd3B?O2SBBQ1PQB?Q!$nPdQ!$mb~!$mbSBC!$mb2!#:&$PQB=!$m_&SBD!#Yt3!#[M':5O2SBE!#[M%F!#Z2-1WQBE!#[M%G!#=r7!,+-0:8Q:O!$H?;B;!$H?$BH!t:$!#ZP,1WQBH!$e3'!xK$M!~J&@SQAB!$dn/!#^J-IQBD!#^#;BF!#F^-!u7:!+fk0:9Q:N!$f7:B=!$f7$A3QA9QA=QBC!$LTN:5!$LTW:9!#HP3M!#bJ0:Q:L!s84K!#Ht0<Q:J!#Ht~!#Ht~!#Hta8EO3SBI!#HtoS!#Ho~!#Ho};!{j8<!{j1?Q:I!#HoNSO2SBJ!#AT-K!#Hjd!s{$L!s{/M!#He,M!#He4J!#He7L!#He+K!#He2L!#He~!#He~!#He~!#HebI!#He~!#He9!yB$N!#H`~!#H`~!#H`CM!#H`=O!#H`EO!#H`=>!#H`<?!#H`3H!#H`0BQ:GQ@iQBL!#H`~!#H`~!#H`~!#H`~!#H`=!}6'SBP!#H`AI!#H`~!#H`ANO2SBQQ1PQBN!#H`~!#H`~!#H`<R!#H`3L!#H`%L!#H`+S!#H`=@O2SBT!#H`%U!#H`2T!#H`%!$Tf7:B!#=c0CQ:F!#H`<J!#H`%W!#H`6W!#H`6L!#H`DS!#H`<U!#H`/!u79!+EN0:DQ:E!#H`;L!#H`2R!#H`O@!#H`XD!#H`2!-C'%Q=Tg03[ZSBX!sB%O2O6!s$~!s$2g03\;SBY!tz/!-Dv%7Q:yO3O4SBZeQBZg03]H!tq$!uO'\Q=!8xu%!-Gv-!-E_'!-F4'!-FQ+!-G/&!-GA'!-H#+!-Ho<!-I;'!-Ih'!-J,+!sw+!-Ju&!-K[+!sn+!-LC'!-L`'|!sJ4!-Mb'!-N#'!-Ni'u!sS4!-Oy'q!tU3!-Qy+!-Rl'd!se4!-T#'!-T_&!-U?'!-Ur'!sS,!-W%'T!sA4!-XN'!-Y-&!-YV+!-Zb'F!s\4!-\&'!-Kd'!-]0&!-]]'!sS,!w7'97!zm'O3!s$~!s$2SB[f0O4Q!z\+\Q=0QB[O4SB\eQB\g03^\SB]Q1!/3H$Gp+06_Q7IO2SB^!1U|66_Q7LO2SB_Q7MO3SB`!sG6OO2SBaQ7PO3SBb!sG6RO2SBcQ7SO3SBd!sG6UO2SBeQ7VO3SBf!sG6XO2SBgQ7YO3SBh!sG6[O2SBiQ7\O3SBj!sG6_O2SBkQ7`O3SBl!sG6aO2SBmQ7bO3SBn!sG56~O2SBoQ72O3SBp!sh64O2SBqQ77O3SBr!sG68O2SBsQ7<O3SBt!sG6>O2SBuQ7@O3SBv!sG6AO2SBwQ7CO3SBx!sG6EO2SByQ7HO3SBzQ6=O2SB{O2SB|O2SB}O2SB~O2SC0O2SC1O2SC2O2SC3O2SC4O2SC5O2SC6O2SC7O2SC8O2p+01iQB]QB`QC8p+01e!s4$bQC7p+01a!s4$dQC6p+01]!s4$fQC5p+01Y!s4$hQC4p+01U!s4$jQC3p+01Q!s4$lQC!t0$M!s4$nQC1p+01L!s4$pQC0p+01H!s4$rQB~p+01D!s4$tQB}p+01@!s4$vQB|f{!s1$xQB{fw!s1$zQ6=fvQ20!$Z0$!s$;!vf,B^Q2LQ<!,h@&_!,h@e\O!,h@?!sE,!,h@1!s?,?IQ!,h#KC9Q9;O!/>x'!uL&_!uL&C9!-fg,cO!xm$:!sT4a!sT-4Q2[O1SC!sz5c!sz63!-gc$C<!sT4e!sT7}!sT%=!sT4g!t~7A!sT%>!sT4i!sT679!sT%?!sT4k!t&7M!sT%@!sT4m!sT-0!sD4o!sD-1QC=!$TS$CA!sO4q!sO1>!sO&B!sO4s!sO1?!sO&C!sO4u!sO1@!sO&D!sO4w!sO1<!sO&E!sO4y!sO1:!sO&F!sO&6=!#E~$!s$;SCGeQCGeg03_7QC9!|N%2nQ6s!+B4$`ESCHO2SCIQ!2,v$CHQ6mQ9;O4Q2nQ!s=/7KQC:!s=6NQC!sT7QQC<!s=6TQC=!s=6WQC>!s=6ZQC?!s=6^QC@!s=51SQ90!s=55>QCA!sk63QCB!sT65QCC!sT6=QCD!sT6?QCE!sT6DQCFO4Q2rQCIO!#?VASCJO3SCKeQCKQB]Q1LQ3JQ1!8u>$1!-0ZR!s%~!s%&5nO1SC!5CD$CM!-0s=CN!sC=!s$ISCOO1SCPO2SCQO!$;[$LQ1!''d$AO2SCRQ1PQ2AQ!sJ%SO2SCT!sM&3u!vc$!6~#,dO1SCUO2SCVO2SCW!sO&!+~V1!sq%!|u$!7M70!#91$]!#4D$!&Pn$!s8'Q1RQCNO1SC[O2SC\O2SC!7Lz&3V!tr$~!t,0^O2SC_!t,1Y!t,-`!t,$Y!t,/LO1SCaO2SCbO2SCc!sc1V!sc-dQ!&SG'!sc'MO1SCeO2SCfO2SCg!sc1\Q1!'J@&!7E8'!ss$3SChO2SCiQ1PQCh!/1W$CjO2SCk!#@V$ClO2SCmO2SCnO2SCoO2SCpO2SCqO2SCrO2QB]Q3JQCQ!#q=~!#q=K!%ZW'!,xA'H!%ZR~!%ZRR!#al~!#alQ!%dx=!#`W9!%MX:7Q=dO7SCs!#joH!/:P-!|<%!&Gr'Cu!#`5G!+:X+f1Q=gO2SCv!/9C$CP!#tm5nf0Q3J!x~~!x~]O4QB]QCTQCr!s/$RQCS!y:~!y:~!y:A!$R-@T!$S;/!+@^$Cw!#qUIdQ8@QAl!#{MN!+A0,1MQ43f0O!6j;$Cx!#9t&:f1!$fp$Cy!yh;H!$f2&5L!#3i~!#3i~!#3i~!#3iq!#m:E!&zW-C!+P6IAlQ6eQ!#40'!#4,T1Mf0!&u6&C{Q1PQCy!#45<!z,$!yN$O2SC|!yX~!yX^!#4C%WQCqQB]Q3uQCV!#=s~!#=sTw!$hl'+04m!}4~!}4~!}4~!}4~!}4=A!%eB,!#>FTU!+~E+!}9ZvO2O2!#>D%U!#7Z:u!yO~!yOa!}'&YQCpQB]Q7jQCX!}'~!}'M?7Q?8f!+NL3D!}+~!}+~!}+~!&w`D|Q!,Lt>!$5/E!,JxC!$'XD!'pM,Cu!$49_B!$ip9=~Q@FQ!,+c,!,,&$4O2SC}O2SC~!}^%3!#;m0!$4DI!s+$!$he%!,FS94!+@e-]p+05Hp+06n!%Y3~!%Y3R!~M&]QCo!s/$ZQC\!#<R~!#<RS!#XM&!vl$!,$Z,4!&m?$n!~]~!~]~!~]~!~]$!{r0!+TJ:;t!,<dA!%|4D!,;/D!,:;E!#>+9yQ8H!#=ZW[!#=Z,O!%zOt>KQ>MQ1Lf7Q!,9M$Pf3!tC$!#3IK!%yX2!#a-,74O1O2!,9]=!{^%2R!#3U~!#3Uc_QCnQB]Q3VQC^!#I%~!#I%T!&;O08!#>|~!#>|~!#>|~!#>|1!#3H4@:QA4!'7/I!'PY0D0f1Q!'PYF!'No~bQ!&;N'!'No+D1!suC!&:cD!%+~,!#@b&!$C7cB!%'^=Lf5!$>j$f0QA<!8:~+D!'3v%f7O2SD!'/u%f4f5!$TA$@]Q@4O2SD4!'4B'!#A8;!$CmO!#AJ-!'K/4Y!#=\'V!s0'!}A0!#5$'Zp+06lp+06mO!vI%!#52~!#52RcQCm!s/$`QCb!$MT~!$MTW!}`+?i!}UJ!,0H$!'AL-!}RD9!}0`!%]p18BO3SD5!#eK&!|qM8C!#=uY!|X0LQ>!,P_$D!'UO&2!%Yx-1O2O2Q>LQ>L!#=uL!&,'24!{e/!{M+!{H&!-ZG~!-ZGP!#9w~!#9w[!,8K4!z}3!#9T,7!{4V!&C8<@>!zNE!&NLa!+7=$!'H:'!#FkUa!#Fkh!#9W2Lf3!#]Z$!'G&$Q>M!#9<%2f3O3!#Fr%a!#FrTf!'F3>!#FZ%Q!#8X+!&6$~!&6$R!#8N%gQCl!s/$dQCfp+06V!#[<~!#[<l!'::'!'T#+7!#Of%!#CQ<!'R~D!'QoD!'QPD!'PpD!'P&,!|%Me!|%2!#\Ps@EQ@FQ@GQ@J!,{u$Ce!$i[Z!|+I!#9F+!|62p+06lO:!uD$!|;~!|;TkQ6=!s/$iQCj!#\F~!#\FW!$3V+74!#Sg-O3SD8Q1aO2QD8fK!#r6~!#r6~!#r6~!#r6q!0Cl0U!#q2T!0Bl$Pf1!w}$!}$4n!#Y\'D8!xD~!xD[O4!$Pv7!$;D-g03aSSD9!$Pl%`!$Ple]!$Pl@]!$Pl:!s?,Ch!$PlLD:Q8}O2SD;!$k2$D;QCPO2!$Ae1D9QD:Q8~O2SD<!sO&<!sO=9@O2SD!%5f%D=!#wf$!sO8AO2SD!/-o%D>!sx>DO2SD!/}0%D?!#b+$!sO8WO2SD@!sO&@!sx>XO2SDA!sO&A!#C9$!sO8YO2SDB!sO&B!#:_$!sO8ZO2SDC!sO&C!0R|%!$M|7SDDeQDDeg03b]QD:Q!$Mk$28Q1!sk$EQ6v!%iH%8}QCPO4SDFQ2nQ!s@0~!s@&G!s@39@QCUO4SDH!s@4A!sZ&I!s@4DQC[O4SDJ!s@4W!sZ&K!s@4XQCaO4SDL!s@4YQCeO4SDM!s@4ZQ1!sZ$NQ2rQDEO1SDO!zd5SDPO2SDQeQDQQ20Q6=eQ6=eg03cl!|{&a!|{f^!|{A^!|{;!s?-!$F},!1yw'6!1t8$!}<KQDOO2SDReQDRQB]g03e;SDS!$fr%`!uf&b!uff_!ufA_!uf;_!uf8_!uf+_!ufPSDTQ6vg03fISDUQ2lQ9xQ2tO4SDVO4SDWQ1LQ!uv-!sU$Q!sP&l!0Kl%9nO3SDX!s^&YO4SDZ!s^B<!s^,[!s^&\O4SD]!s^?p!sP&^O4SD_!t0BQ!t0,`!s^&!{S$b!s^?s!sP&cO4SDd!t0BHQ1!3wi+3SDe!sc&fO4SDg!sc?{!sP&hO4SDi!sP?o!sP&jO4SDk!sP?t!sP&lO4SDm!sP>:6!sP&nO4SDo!sP?A!sP&pO4SDq!v,B3Q2e!0Eg$DrQ6iO4SDsO4SDt!s^Be!ve2u!sc&vO4SDw!scE!%2y&SO3SDx!sc&yO4SDz!scESQ1XO3SD{!s^&|O4SD}!$Rq$D~O2SE0O2SE1O2SE2O2SE3O2SE4O2SE5O2SE6O2SE7O2SE8O2SE9O2SE:O2SE;O2SE<!$S<$!#:9$6!%l<&WQ<w!%vk~!%vkOQ!#F#W!$I'Qq!$8AV!$Hr'1WQC!&<C&!#F77!$Hp,N!#KR~!#KR~!#KRX7!/`,'E=!4#>,T!#A0$1N!z$$!#Sk-SE>!0jn0T!-@33E!4&%0!sh0!sF$@!yq~aQ!$IGK!&8v$e!yqX{!#iA$QC!&Cd%!u[2!yq,!$I1,P!yq~!yqS!'~K1!#F~+!%29$DT!&A[$E!3rl$!#3~$1WQEA!ue,O2eg03gUSEB!sV$xO2eQ2lp-0g03h`SEC!#6$%DVO3g03i=SED!#6I,g03jGSEE!sL-SEFO4Q!sv%EFO2!%C2,101eQDWeQB]QDZQE<!#5n+1WQ6{!%7x$E!8fy&!s9$9n!ty&!|Vx!|P%!|\%!#sKO!{94!&Vq/1Q=DO4SEH!#UBC!#j+U!,-R%N!#rjI!srF!+64/!;7V&O3SEI!t24CO8SEJ!0+0C!&UY=!-=ML!u_&!'1k&<ZO3SE!00#&SELO8SEM!#c5M!#u&,=jQ6@Q>N!#5f&!s/&Q!#u5%N!#u8$!%>7$!sJ'O!#c$9!#tw,6{f8p+05J!&Bp~!&BpS!0TX$2TO2SEP!%Lj+2TQ1NO3SEQO1SER!s<&!0T['2T!0Uu'!sd+SO!/vt+ETQ!0TN$!sA%UQ6:!#40+ES!#9s$ES!sE$!vc,VQ!0TD$!s[%!+vw$!tV$2SEX!sf$!s7$!sf%MQE!&sg$!sf,YQ!0TE$!sf%ZQEQ!u-&6{!uD$!sN'[Q!0TF$!sN%\!sN,ES!0TI,SE]!0Xq%ESQ1!/G-N!#4;$!#4//!#4%EE=QE>QE?Q!#<,0!$?1B!&df&!/FD'<7O3SE^!s='u!0E=$E_O!#nc4SE`!#4S;!&dV8!s<12Q<@O4!#y7-O4O4SEa!#51y6eQ!#3}'SEb!#3n+?!#54[AQ1ZQ7]O2SE!/,%'EdQ=HO7O8SEe!#4zC!s=9!'o#VE!07R0O6SEf!#5cH!0<K4EI!$+D$EgQEcO3SEh!#A<+!#7DX!-v$CX!$eO/SEi!#7qJ!#7k'!&cd%nO2!&TN$!#CA'SEjO8SEk!#}4l6:Q>|!~F'lQEQ!'q|'SEm!~l&B!0+-&2Tf2O2SEnf4O2SEo!#3$&!+]B-3!/aw$!$8M$!s:+!#@/'!t&'!1K~4!#}~?JQ1PfE!#4W%qfEp,1SfFfJfKp+05OO8SE!4=w$>i346__sat9pB2134i357!s6$!1:h$35i36!s7&1!s7$6i37!s7&2!s7$7i38!s7&3!s7$8i39!s7&4!s7$9i3:!s7&5!s7$:i3;!s7&6!s7$;i3<!s7&7!s7$<i3=!s7&8!s7$=i3>!s7&!tx%>i3?!s7%!1:T$3!4<O$L!s+$!/Kfr!#G-76O2SE!0/P+!#G-$s!x&,O2e!#F1%DX!#G%'Q!#F|+YO3Q!#Fw/Q!#Fr+YO3SEt!#Fr+t!#Fr5Z!#Fr$]QE;!#Fr+2\!tZ+2U!#Fg4tQ7v!#Fm%!$;4~!$;4A!#Fg2!#FR~=[!#EF2!#EA/!#CsZ!#CX'1!-_L$2Q!#Cv'!#C[F2UfE!#C[~!#C[[!1SA&EuQ!#CE'!/c2'2T!/ck+!sN'v!#CE-w!/c&%!sA%x!#CE0v!#CE%v!#CE1y!/c0%!s[%zQ!#C:/v!#C:%v!#C:1{!/c6%!s[%|!#Bj+2!/c9-SE}!/c<%!sN%~!#C:,v!/c?,SF0!/f\%EvQ!#C:~!#C:P!#C@/!+zZ4|!#CI2;tO3SF1Q<7!#kW%!#Cu+!/at'j!s/&F1Q<8O3SF2O!+y{6SF!+`,>!#CO&5!s64<<O4SF4O4!$PK-!#DE35!#DE:;!s_$!s=%<@!sj/!#DR%F5!#31Y!/b<KFQ!0Vo4<KO!0[R&2aO2SF6!0[R-F7!#CtY!#EaDEdQ=y!t3%8!t3[!#D;I!/dl$!#CwM!st@F6Q!0V?N!#U1:\Q!#D>/EjO8O8SF9!$TM~Z!/e{'f!0HX,5O2f!1#3,SF:Q6:QD!s5+;Q!#D/'1Wf!-q2$!#D6+3!']6$SF<!#D3+!t0$5!+7r$1Lf:Q1MQ<p!#D905!#=Y+SF=!#D3-SF>!#DB1!$:HB!$UA3JQEqf?fEf>!#DN%D!#DP%2Z!#DU$<SF!#B4$>pB213!#CT$!#CI$!#C>$!#C3$!#C$$!#Bu$:!s+$!wT$3!wT$3=!s+$!sh%!#C&~!#C&7<O2SF@!#C&0F@!#C&7[!#C&6\!#C&=\O3SFA!#C&'FA!#C&5]!#C&$_QE:QB]Q8!tR$5`!x?&B!#qa~!#qa~!}S$!0A-,=f!#jDO=:Q=j!zp4!#AU+!#AP$3SF!4^[$!#q%~!#q%~!#q%P!#>R9!#omt!%GKI!&iZ$!#SR+FD!#opP!'5,&1!&gY$!{X%E!xd9!%GA'LO3SF!4d/$!#ot~!#otm3O2SFG!&ix%!#3h&G!uj/H!#3k+9p!#3k6^!#3k=^O3SFI!#3k+I!#3k5_!#3k$bQE9!#oc/2OQ!-ny4_O1O2SF!&$,%FK!#5r1K!#p'~!#4K>R!tz5!,h?$SFL!tz$!uN&FLO!1t\,!uY77!&>v$!#K'-!#<a%!%0F^!#de+uO!,$YO!#F\&4!#F\$!+H0>4QA5!#Fd$M!#rC}!#FY$!+~t$eO2SFN!,?$$FO!#S0?!t@Z6eQF!#s]J!&AKD!#bC:{!'zw0EL!$V6y!#UM'!8J1$!#UL,1P!/Sd%!%4%&2!/S~$!sW'4!#rX/!#CAQ!-q?477!%/{&3!2D=+!$V{$!sE+!|'87!|'+f5!'7T&5K!||%!$W+~!$W+P!#6w$LQ:~Q!#4Y%!#W5+!#5&4`!#3-$P!#WM,OQFP!#59%Q!#WX$!s6&O!0;V/!s;&!#WO/5h!t16a!t1%!#VG%F!#t9%F!#t90Q;6Q!sI&!#Wl/!sx8b!sx%T!sx&U!yC%FUQ!0<D2!sI&!#X1,!#7~6!%w~$FV!#6&%!0<d/!s<'!sh+!t_8d!sh%W!sR%FW!sh+2OQ!s<'!sb;e!yl+Q!#Y5~!#Y5F!#Y8<!#7t3F1!#YJ&7Q!#u?$!#8#V5!#8#D!#u]&F4!#Wy2!#86B!#UM~!#TW$O!#UMQ!#TY<!#qdEFNQ=u!#q\%!-]U5!tAR^Q=|!#Ut3!#UoiB!/ef=Z!#36%>1f!297'!#UU/5f3!#UT$Enf6!#3x,1Lf8!#U0'C}!-^{,Lf:Q!/eY$!sD$4!#ra2!#9#Q!#UB/!s+$!%9d2;!}h$7jQEqfE!~,-!%9k1;O1!#s?$fdp+075!%']-!#Ug~!#UgzQO2SFX!#Fs1X!#Ug7`!#Hz6a!#Hz=aO3SFY!#Hz+Y!#Hz5b!#Hz$dQE8!#Hz+AA!tZ%A?!#HGp6R!+5a&Q?A!#G[+A>!#G>1!#r3~!#r3w!'b[%FQ?>O3SFZ!#rAw?E!#r2PA>f;p+05K!#r2~!#r2Q!#A~,!+;[&F[!#B%+5]!#Ai+A>!#A^$!sN+\!#ct-]Q;4!sA,^!#Ag/F\!#AD%\!#AD/SF_Q;6!s[,`!#AJ/!s[%MQF\!#r80FaQ;8!s[,b!#@C+A>!#r8-FcQ;9!sN,d!sN,F\Q5]!sN,e!s_$!s=$!#r8~!#r8P!$5W,!$4dD!$2l[!#>BKZ!#>B:!$/bnEl!#;j/3Q5\O2Q!$/=,!$-dNQ!$-?&p!#:#~!#:#}UO2SFf!#:#1f!#:#69s!#:#6c!#:#=cO3SFg!#:#+g!#:#5d!#:#$gQE7!&\s%FJ!w`$!0>,&1WQFP!&q>,!tc%!xI$M!#:Y+FJ!u4,J!sT2!%9K~!%9Ke!/JKf!/J+D!/Ie,?|!%7On>{Q>|Q!/Hu%NQ!/Hga76O!/Hg5!s<$!#V\'+02Kp+05Jp+070!+FI~!+FIS!#kc~!#kcX!#JV5!z:-!%k0~!%k0+!#Ni<!#MN/!#NvE>Q!'M%$Fh!$]r1!#_JcB!#M~<!%l5&f8Q!%kx$MQ1WQ>~!#3m1!{\L!#_2/!s+$!#M'28!%_i&!%lF98!%lF-ap+05Lp+072!#^x~!#^xW!#nq,!#7?$NO2Q?RQFJ!3e\&!#:-2HO2SF!1|`&!#7x&i!#8N3!#M4'e!#:36f!#:3=!yU$j!#:3+j!#:35g!#:3$iQE6!$?y,!3Z\%B3!#M4s!<g-%Q?!5d6,2g!#M4~!#M4~!#M44SO3SFk!#M4x]!$@@Qg!#M4~!#M4c!<m$&Fl!$@F,f!#M4+2g!$@F%!sN'm!#M4-nQ;4!sA,o!#M40m!#M4%m!#M41pQ;6!s[,q!#M40m!#M4%m!#M41rQ;8!s[,s!#g;,g!#M4/tQ;9!sN,u!#M4,mQ2f!sN,v!s_$!s=$!$@F~!$@FV!$?$,!$=LD!$<2D!#dx~!#dx$k!#M\:!$9f~!tH$:Q!$964eO2Q!$8},!$8=`Q!$7o~!$7o~!$7o&_O2SFw!#N,1w!#N,7{!#:x6h!#:x=hO3SFx!#:x+x!#:x5i!#:x$kQE5!$'&5!-Nh4_O1O2!%5o+O2SF!$g_%Fz!u<2z!$'9u!$&m$!te5k!te-!s2$SF{!#<1$!#5C%{!$&|4!sl5m!sl-!s2$SF|!#5s/!#<hn!s%+!%ty4!s/&!,l%,@V!#rd7SF}!#rg1D0!,1@-!$K9';!$L1%!$'L$~!#=z~Q!$cI+!$Jw$VO2SG0Q?vO3!+Gm$G1!$'WyG0!$'WJ!#KiC!%vYO!$']+SG2!#6Ma!y65!}J+1Wf4f2!&SW%G3!$'l45O2QD3Q!%vD%!s]&f5!$'hASG4!#6uL!%[V$!%u|',!,2''7O!%[R&!$'i+!|p4!$'l%!sN+O2SG!3/3$f;!#Tu'Kp+06o!#Tz$!v^%!$+$~!$+$V!#5H$!$+$/!#3S4`!#3S,!$+7$G6!#C>,OQG6!#67$G7!#CI$!s6&!$+70!s;&!$+75!t@5a!t@-!$+F$G8!t1&9!#Cr$G9!#4}/Q;6Q!sI&!$+F5!t/5b!t/-!$+U$G!3/M%G;!#6i$G;!$+U3!sI&!$+U2!t+5c!t+-!$+d$G!62t$!$+d1!s<'!$+d1!sw5d!sw-!$+s$G=!sa%G=!$+s-!s<'!sq>e!sq-!2e;$G>!s[+!#Et~!#EtS!#9G4!$_?+!$_6'|O3SG?!$>:,!s/$?m!$,D'!#9`4G@!#9`1<=!#9`'?n!2;r'<?f6!#9`+G!2;cY!$\0H<\O7O8SGB!#Gg~1ZQG1!$,ai^!#]iFG0Q!-[65!tAC!&2KO!$,g&SGC!#Iua!+6jH!#4k$<kf7O2SGD!#9m&E!#J9-Q1Wf6f4!$\|$SGFQ!$,|$!sX$G!$-#-!%BR$Wf6Q1Qf5!,;^%!$\L't!+\o$6O!,<,&!2x=%GHQAwO2Q!$\[0!tX'I!s;2!#;MB!+7/3V!$-,$!#3<-!%p8/;!#;d'!$-7'p+05?p+06ap+073O=SG!64x$!#L:~!#L:~9mO2SG!$N71GK!#L:7o!#L:6j!#L:=jO3SGL!#L:'GL!#L:5k!#L:$mQE!1,U&F!1><$!#sA,G!-][$!#s<:yO2SGM!#L0&y!sR,SGN!$]k~!$]kQ!s%+!'f<~!'f<~!#JN'!,mq+GO!$;+_nSGP!#o?3!'fB1NQ!-4}\SGQ!&5[26!~=+6O!,yQ0J!#t=&6np+06oO9SG!#F1$!#tE~!#tEKSGS!#tH~!#tH\Q1!#@X?;|QAJ!#@%5T!$FL2!-rw5!$w]-!,x@'GU!|BC!&I+f!-pHD!,<iJ!,<[$!$cB+GVO8!#`Q~ZQD2Q!&H='3f5O3SGWQ1MQGHQ@IO2SGX!#6'%@`!#6'+!|pX!-lIL8!}-+8!}-15<!#uQ&6^!#PN%SG!|D%!#uY~!#uY^y!%H^$GZQ?RQFyO1SG[!#u_8eO2SG!$9K$SG]O2SG!,AF&G\!#:F-_!#<U,t!#<U6l!#<U=lO3SG`!#<U+`!#<U5m!#<U$oQE3!#ai5Fy!#wB+SGa!#P,%b!#>T1b!$ee~!3[R$1WQF|!tZ/c!#No%!t~$Gc!#aG7!#O`4o!#O`,!s2&!#yq'2!#aQ5!#aEc!#`a,!#`7~!#`7$G1!$%v$Gd!#_y?!#]l~G3!vp,!#]i-!#]+{G5!y+/!3bI$f9!#\m~!#\mp!|c&!#\m/G6!uJ/!#xn-OQG!#vl%G!#xy%!s6&!#\V1!$#X%!#\V4G8!t%/h!sr&!+mc%Gi!{k0Q;6Q!sI&!#\?5G:!sp/j!sp&k!#\$%k!#\$4j!#[/1!x-&<!sm/l!~4&!#[i0l!s`2!tO&!+S;-G!#{>$QGm!#[R/!s<&!sZ,>!~O2Q!#[8~!#[8Y!#Z;,!#YiD!#X~~!#X~$d!#X~:!#Vn~!#Vn,!#VX1GF!x1-!#VK,!#UM`Q!#T]~!#T]~!#T]%:5O2SGn!#=/1n!#T]6:6!#?-6n!#?-=nO3SGo!#?-+o!#?-5o!#?-$qQE2!#?-9SO2SGp!#3-%q!tx2q!#?%3!#>3$G6!s_&r!}e&!#>-$r!#>-4G:!sP&s!#4s/!#=`&!#U>~!#U>R!#>V~!#>V98EO3SGt!#>V~!#>VCS!#>Q~!#>Q1!xx$u!xx$fF!#>L~!#>Lq!|-%!#>L+Gr!#><0!{m%SGv!#><%!s6%!#><1!|:&!#><8!v8$w!sm&x!#>7%x!|B0Q;6Q!sI&!#>72!|l&SGy!#>#%y!#>#4s!#=E1!#>#+!tJ$z!~$&!#=z0z!s[2!#=z+!s[$!$+-%G{!#=u/!$+D&!#=u-S!#=p~!#=p~!#=p~!#=p8t!#=p~!#=pXS!#=k~!#=k~!#=kw@O2SG|!#;q1|!#=k7A!#=k6p!#=k=pO3SG}!#=k+}!#=k5q!#=k$tQE1Q!'pa$?WQF!2nm+!&?X$2SG~Q!7-%%3jdSH0!t@+2LQ2fO1SH!/-|%6iO3SH2!$_\~!$_\%!#c8QQ!%J;X!/q;C?[QFD!&5uDQ!/p<'?]QFE!#@K,!1z-/LO!/`l~!/`lP!0\&0B]QG~QH!$d|~!$d|K!x74!#gR%!x<+!#5l??SQ8@Q@z!#Aa&!w~:QG~!,>L~!,>LRg03kdSH3!}0,fQ4h!#u;~!#u;Q!%T$_?[!#:+GnSH4!t=&=:Q?]!#9+3nSH5Q!%Sv~!%Sv~!%Sv~!%Sv~!%Sv/!#KW$?TQ?rO3SH6Q!&DsTSH!0zk&!%T+&Q?\Q1!%3P3!xc-8Q!%Su~!%Su^Q5wg03m9SH9!,NZ+!$b%%!#X5%!-/6$H:!,NZ+H9Q2CQ1Mg03mSSH;!,N_7hQ1nQ>=!,N_~!,N_~!,N_18@Q?r!#79BH:!#79~!#79RSH<O4Q1=!#Ab&fg03n5SH=Q1<f0O2SH!&l]%H>Q1WQ2fQ>5O2SH!1LG$+05of1g03n_SH@!sj+Q!se%1O2SHAO2SHB!sh$AQH?O2SHC!#By$!s<+!s~%!$5l$O2SHDQ;!sD$HC!sJ4!/ZB,nO1SHEO2SHFO2Q;NQHBO1!/Zp@HAQHA!--c%!tg%GQH?QHF!1o09WQ!1o0DW!sS&!3cu4?Q!3co3HHQ!07_$?ZQ>5QHEQ>>OBO<O6f0O4QHD!{m~!{mM!u8%!#6]3!0|?Z!#@W@!'~,$!,RoH!2+-$H6!$?I5!tIV!'nh$!,|Z+HI!tLG!00w,!#Q3H!yc'!|&$?U!,N{$Pf1Q1WQ?U!#66%!4ND,!1aZ$!/XJ$B0!#aZ/!#Pf'f0!|q&IO2SH!>?u$GO!&]l~!&]lQi3@3Hx!&7t$@O2i3A2HxpB013A!|G%O8!&}22Q!%f+$2eO2SHLO2QFH!v1%!#Nv&Q!#Nq0HLO1g03oFSHMQ2:Q5_!/W%%!#O$%!#Q/%!#Pg/DrO4!#Q74s!#Q7=sO3SHN!#Q7'HN!#Q75t!#Q7$wQE0!$=[3!$=^&Gf!#Rj%!uf-!#rv'HO!uX3aQ2Lf0O1Q!uR%!#<S'NO2O1SHP!uZ-!vn$!$>O$LQ!$>G$Ga!t;-!t'5!v]$Fy!+fN/!#RR$Q!#RR~!#RRX!$6dG?gQ!/O/'SHR!$P]5@k!sE+S!$7-+O3SH!$70+!$6YD!$?uD!$6{~!$6{7!sH;!+u~CG!2{SAB:!$7_0HUO!,^,j!#_Y?>{Q@0Q@1Q@2Q!/}<3Q@6f8O2SHV!#\Y'HV!|X/W!$GM'1!$7v:!#`8N!$8&_!%fO$!$8/2p+071O=SH!#6q$!#Xt~!#Xt[HOQHQ!#Ha~!#Ha~!#Ha,dQ8@Q6f!#HaCO!#Ha~!#HaRQ!#Xo,Fy!#MM'!$G#~!$G#nG!#6ON!#6,~!#6,7HU!#4nlSHY!$EX>GWQ!$EA$B?!$E9iSHZQ!$DK~!$DK^Q5wQ!#Uu,!#?@&!#Uz0!#7N+[!#V#4Q!#Uz8!s95!#V+~!#V+~!#V+4!#4IE!-QE~!-QESSH\O4SH]!#V/+G6Q!#Ux0G6Q2C!xm+1SH^!#U,$p+05kf1Q!#U}'G8!#T2%_!#U9+G8QH^O2SH`O2SH!2p?%!sG+Gh!#Uv$bQ;!s<$HaQ!sc2!#TG-!z&&1SHcO2SHd!#U{%_!#U{HHGQH`QHd!#Up_HHQG8QG!49G&G8O2QH^QHc!2F&Q!{i7SHe!#V8-b!$`y~!$`yZ!uS&nQ6YQHS!s/'R!#HN0f!$XX2!$qK&!&PR%!%wg4!$qb$SHg!#W7v!%+</B!%+?&HO2SHh!&PH'1dO2SHiO3SHj!#WfS!t&%Hj!$L5$Hk!#Wt5!uEm!#A9$!&1m'SHl!-']G!sz@HhQ<D!0$C+!sr`!v'&i!03_4Hh!-S3+Hm!t3`!u{%Hi!su+n!#M3B!#[RH!y<,!u'$=t!#mG%o!4u+/!s$%SHp!$-'g!|q8!#M8%WQ1Wf0!$t@'Hq!#\[/Hq!#<o-!'mh$GD!$^g%6f4!+#~%!0LY&!=PW$!#N=&f5!/0c$Pf6!$tQ$@t!#7~%!#@d9SHs!#@mK!$/6%!$h{,Yp+079!#My'!s0$!#N5'HK!#M|'fGp+05Mp+06_p+071p+072O<SH!$-s$!#;|~!#;|Kp!#^D%p!#^>4GZQ!$^{'LQ!$^]/!wq,u!#ZlDG]O1Q!#[]/!#^93u!#^96v!#^9=vO3SHv!#^9+v!#^95w!#^9$zQD~!#\p%!$F:%a!#D$$Gp!#^51!#D8&SO2SHw!uB9a!#]05x!#]0~!#]0n!#\>~!#\>~!#\>c!#7$E!,tx+H!0abABI!#|b0!#\h~!#\hFHW!#\^/!z|$z!#\YwQ!#[^~!#[^cwQHx!#N;~!#N;~!#N;28E!#N;Cw!#[^~!#[^^Ga!#J3'!#In~!#InY!%'i~!%'idHy!#3O_nSH{!ug3!%'<4!-4&\SH|Q!%&X~!%&XR!#bT~!#bT~!#bT~!#bTR!#LqEB:!#Ov%}Q!%w}4!#c4h~!#c4G1WQB?!#EU,I0!#cDjI1!#cD~!#cD`!#]j/f!#]j2fQ!#]]<h!#]]$I2!#\x,h!#]]$I3O2SI4!#F|$!sG2!w#+O2O2SI5Q;!sI$I4!sO3HcO2SI6!#]U$I2!#]UKI3QI6!#]UchQGh!#]U&h!#]U'!#\j/I5!#\j~!#\j`!#\L,!#[uxHk!#[FZk!~N$!#[C4!#U~~!#U~$Hr!#Un0r!zK1Q!#ThTQ!#Su~!#Sum1!$35,Hu!#II'G\!#II$I7!#Sp-!#QT8Hu!$0d+!-QT,!$3=@x!#T&6y!#T&=yO3SI8!#T&'I8!#T&5z!#T&$}!+=4%!#T&+pO2QGN!#Sz+!/^5%I9!#Su8p!#Su4I:!#Su~!#Su~!#Su~!#Su~!#Suw!'X7'I;QGV!#SK~!#SKHz!#SK/!%QJ-!#SH~!#SH~!#SHSI9QI:!#SH~!#SH~!#SH+8EQ8@Q?w!#SHBI9!#SH~!#SH_p!#SH~!#SH~!#SH~!#SHHI;!#SHaI<!#SHE!->j[SI=!#SH~!#SH~!#SH~!#SH~!#SH~!#SHKI!#SH$I>!#SHzI?!#SHK!$N]-I@!#SHkA!#SH~!#SHmr!#SH2r!#SH=w!#SH%!$`:,Gw!#SH%CO2SID!#SH%!sG1!#SH1EQ;!sI$ID!sO3!#SH$!$`t%IB!#SHLCQIF!#SHcwQGw!#SH&w!#SH9E!#SH~!#SH~!#SHe!$/5'8EO3SIG!#SVYIG!#SV~!#SV?!$&:%SO2SIH!#Sa/IH!#Sa~!#Sa~!#Sa_I7O2QG_!}l&!#Q,8I7!#SN+X!%A,$!#SI?{!#SI6|!#SI=|O3SI!'GU+I!'GU6}e!-29CO4g03of!t2/!+Yt$!t5$O2SIJQDVQ2nQIJQDY!s/'\!s/'^!s/'a!s/'c!s/'f!s/'h!s/'j!s/'l!s/'n!s/'p!s/'s!s/'v!s/'y!s/'|Q2rQIJO!->sCSIKO4SILeQILQ8[Q6sQ6sQCHQ1ZO2SIMQ28O2SINQINQ6sQ!s7$p-0f0!sM+p-0f1g0415SIO!6M]%6vQ1=Q28Q!-I5'!+W0$h!+W0ee!+W0@e!+W0:e!+W07!8pc'6e!+W0Of1!-N>$O1f!5X$$3B1si3C1kn200112g00012113B13C!s:&3!s:&2g12i!|B$3SIPQ6v!vv%Q6v!vq%!5n]$O4Q4lO4SIQ!xD$N!sN76Q2[O4!#ZS+SIR!sS=0Q51!s{+S!sN=<!s{4T!s{?4s!s{+U!sN=3Q4x!sN+V!sN?2QO4Q4hO4SIW!sN=Q!ts4X!up@Z!tK+Y!sN=U!s{4Z!sS=HQ1N!sS1[!tP@W!tP+\!sN=_!tP4]!vJ?5\!s{+^!vr@e!vr+_!sN&!s/+!sW6m!tT4`!sS=e!u~4a!t1'!v\'!w:+!uD+!t}+!v'+!tgG:5!tg4b!tg@!#<a%!sX0c!tl|@!tl4d!tl@S!sS1eQ2rQINO1SIfO3SIgO3SIhO3SIiO3SIjO3SIkO3SIlO3SImO3SInO3SIoO3SIpO3SIqO3SIrO3SIsO3SItO3SIuO3SIvO3SIwO3SIxO3SIyO3SIzO3SI{O3SI|O3SI}O3SI~O3SJ0O3SJ1O3SJ2O3SJ3O3SJ4O3SJ5O3SJ6O3SJ7O3SJ8O3SJ9O3SJ:g042@SJ;g043b!#8S%!>`m%SJ<g044jSJ=!s?&46Q43!5rg%:{f0!#G:%:{O2SJ>!$2s~!$2s~!$2s2!5Sw+!#^Q:!$@T,5?!5##~!5##UJ?!wN~!wNM!%<KA!#K'UAeQ!+`r-!#KXFAqQ<C!$Pb$Af!#Ju+!#Jh?Q!#J2'ArQ1!/xz%2@O2SJ@!/rP$JA!#iz'JA!xo$QAs!#iz%!%L4%2sp!4WG~!4WGTi3D4FRfvpB213DQ!#CvCc!#Cve`!#Cv@`!#Cv:`!#Cv7`O!'[f-!+t$MJB!+];$JC!5;m-O2SJDeQ!s&'8[QINQIPQIRQJ9Q!#5H'1W!5{q&2TO2SJ!/6c%JF!y1%Q2OQ2:Q3!/%v-JG!sR&HQJEO!&&W,SJIQEG!#i%'H^g046;SJJ!%9E&^O2SJKQH\!5}Z&!sn%L!%dT'!$Rw$!%dU&!t+$!9p<%!sP%M!&u\,JN!5}Z&!sB%O!%dU/J!2`l%JM!%d?/SJP!5}b&!s\%Q!%dF/!s\%MQJM!&u^0JR!5}b&!s\%S!%ce+JE!&u_-JT!5}b&!sO%U!sO-Mp!5}b-JV!sa$Z!t:$ZQEPQETQEUQEVQEWQEYQEZQE[QE\Q!+Sg1:~Q!wH+W!%h-+JG!vW-H!%g{$!sN+X!vV/YQ;4!sA,Z!vU1X!vU&X!vU2[Q;6!s[,\!vT1X!vT&X!vT2]Q;8!s[,^!v&-H!vS0_Q;9!sN,`!sN-XQJ!%az'SJa!s_$!s=$!%g:~!%g:%!#8T,!%d#;!s%+!+:T1!&Z2+g!0=L'!+:h/!sF+!0<j'!+:\6!4v&'|Q!+:W$!+:Y'SJbQ!&A}2!5td-!s/%!5s:&G?Q;q!t7,!0=x2J!0=x8!s+6;Q1Zf9O2SJdf9!&BY,!s2;2!$iO19!s65!sy$7O2SJeO4SJfO4!5r>3!sZ3<<!t5$!s=14Q<>!sb$3!tBJ8O2SJg!#Y8&SJh!#apC!s=9!5qMQoO2SJi!+<d5!$k=%:!+U-$!s3%fO2SJj!+<l-J!/l[C!s=:!&_bD<c!u7HWO2SJl!+\T0Jm!tk%n!tk[!+ZaJ!2g>,Ji!00@$6fO3!+Zw5=tO3QJlO3SJo!v]-p!v]|!$-lE!v`%5KO2SJ!#CnHJq!w/0!u:%r!w+~!w+$!v~+M!vy88FO3QJqO3SJs!vy+!vv~!vvD<H!zG+tQ<d!vD%u!vD~!v>'!v9'EgQ<HO3SJv!v-L!t&Aj!+D~9!vAVEKQ8!07o-ZO3SJw!#K+MJw!|r%!sl+EK!s/&!}E%=t!2qW$6fO3!#oD,SJx!#zt$SJy!$7:gmi3E4__x7pB013Ei3F4__x8!s4$Fi3G4__x9!s4$G!#ow%B!%zT?!s%+!+G#'4!#Az%5?f9!5h&$!#?c+z!#A_$f;Q!5eh$TO2SJ!6~|'SJ|!%{I+!2sr$6!+cr$!#GE'!#B~'f5O2SJ}f:!t,/~!&jm&uQ1Pf!&v~%K0!t-+K1!'60/8!5jX-2Tf6O2SK2f;O2SK3!%|d'!#Ca,!sA%4f!0~Y'!su+f:!sm,7O2f<!'r`-!sG$!6EE$!#sP'f8!#JC$K5Q1Wf9!s3&!1#v'QK6!uk1!sN$Q2:f:!+,:$!#st-!$#Y6SK7!s;5!s+2!#tHG3E!s+$F!s+$GpB!%F'/1PfQ!w+&!'u;$NfCO2SK9f=fCfJfQ!5i,$fDfKfR!5i+$fOfPfVfWp+02gOCSK!'M^,!&#@&i3H!+e~%!+gg$Hi3I!s7&!+gg$Ii3J!s7&!+gg$Ji3K!s7&!&$h$Ki3L!s7&!&$s$Li3M!s7&!&$~$Mi3N!s7&!&%1$Ni3O!s7&!&%<$O!#Rw$i3P2r!tF%Pi3Q2q!s2%Qi3R3H!+h:%Ri3S3H!+hX%Si3T3H!+hv%Ti3U3H!+i<%Ui3V3H!+iZ%Vi3W2r!uX%Wi3X2q!s2%Xi3Y3H!+j8%Yi3Z3H!+jV%Zi3[3H!+jt%[i3\3H!+k:%\i3]2H!&'=$!#UP$!&&qr:!#Uf>JBQ96O!/<m4O2SK;eQ!s&'!#SG+SQJ8QJ;QJ<Q!#ao2|!#ao'J>Q!#]?~!#]?~!#]?I!#\p%!0Wa&5!5KV$K<!#9OMK<!#]UdJ@!:%s$K=!#4-+=!#]K~!#]KmpB!#]C?JC!5=T-O2SK>eQ!s&'!zN,TQJ7!zH,JFQJIQ2\!#Y},QJJQ!#Ym$JLQJNQJOQJPQJQQJRQJSQJTQJUQ!#W62uQEwQExQEyQEzQE{QE|QE}QE~Q!+gc1JWQJYQJZQJ[QJ\QJ]QJ^QJ_QJ`Q!#T_~!#T_h!#SL+!#Th'g!#SC6u!#TR;!6Ik+g!#T62E^Q;v!#`D,!+hC2O3SK?!}K+!#Q6D!#OaD!#N>D!#LnD!#J|~!#J|0=Z!#J|$!#Jc6!#Daj!#DY$!#DQ$!#DIVJzQJ|QJ~Q!#B^32QO2Q!#BJ,!#@C~!#@C$Q!#?V6!s+$!6#/$I!s+$J!s+$K!s+$!$4{$M!s+$N!s+$!#>V%!s2$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#=Q~!#=Q=<!#=Q9@eQ!s&'!#6%+UQJ6!#=Q8!5DV$!#=Q~!#=Q~!#=Q`4s!#=Q$A!#=QNA!#=Qg4sO2SKB!#=Q+B!#=Q~!#=Q~!#=Q3!5;n,O2SKCeQ!s&'!zN,VQJ5!zH+p,!6,5&!zI%g047^SKD!zO~!zO~!zO,!5m$B!yg%=N!yg+!30vR=Q!yT&=P!yT%!5Rl~!5Rlg!#5&A3O2SKE!5%s-O2SKFeQ!s&'!yX,WQJ4!yX4!5%6$>5QKD!#vy%>5O2SKGQH<!y^~!y^~!y^$!'GNG=]Q?r!y^Z`!y^'_!&?+$!y^~!y^~1WQKE!4o3-O2SKHeQ!s&'!yS,XQJ3!#~I1!$$x,TO2SKIQ2[!#Zd$!#~K+!+5},SK!+jx%KKQKI!#^+2FQ!sd%!#~P/9@!#KS%:~!t;1!#zj+!+N]+!#zp&!t&$!5D`-!tC%L!&cv0!su1!#zv-K!/o^%KL!#zv/Q;6!tR3!#zv,!s[%MQKL!&ca3!s[2!#zN&KI!&cT1!sN;!8,d+!#Dn+I!s@&!#}z$!+\c4!8\A$!vH1!sL5h!w]%MQ!&gT-K!$%<&Q5h!s3,!vY/!s;&!+aPDi!t-%!:ka%KO!vv&O!vv4!sI&!+aPDj!sx%!+cF%KQ!w;&Q!w;4!sI&!&gv2!su2!'lV$K!+bv%!wU1!s<'!&h'1!sh2l!sh%!$'J$QK!$':'!vh$!s<&!sb;mO!'#7-:~QK!+fN2KJ!{=-K!wY&!|T'T!w\2J!w\5KT!w9&T!w95J!w95!sU%MQKT!vn5J!v+2KK!vN3!sH4TQKJ!zq,K!s:&!#U3~!#U3\!#T[+g!$%Y;<4!']s4!sc2!#U^&!,?04!+e#-;qO3SKU!$&C;!$&@7!1A:,!$$<:6Q!$$2&!$%K1!sG'5QJf!$%+GJd!$$z&!#VgC!#}]~!#}]2!$#<%IO2SKV!1ru&EQ?vO3SK!#}v-!#}],!#Wj~!#WjMKVQ@A!#Wj<!tk;!#z7~!te&<DQ!#z%M!#BO9A8!t6A@AQ6eQKW!#BD+!#Z\'x!#Z\+!#Z`~!#Z`F!#w\$:Q!#wR+!#wO2!75g$Sf6O2O!#wV74O2SKX!#wV-!#[U29!0ri$WQJ}f;!sM-!#7_$K4f?!#vu4;Q1WQK!#vn1LQ!6`A&!tb%:!#u{$!#vz+7!#vm%YQK!6AN'QK5!#vp1YQ!#vp$!tf&!#vpB!s+>!#vgdK8QK9!#vQ$!#;t,!+EA1HO1!#vh%!#vf07BO!:rW$!#^3~!#^3~!#^3wQ!#^39ZeQ!s&'!#I\+YQJ2!#^38!4FO$!#t^~!#t^~!#t^aZ!#^3$[!#^3N[!#t^hZO2SK!,bX+K\!#t^~!#t^~!#t^4Z!#WY/]eQ!s&&SK^!zQ-ZQJ1!#ta2AA!#taaF[QF]QF^QF_QF`QFaQFbQFcQFdQ!+j41!#ta~!#ta}!$H5,!#s3~!#s3~!#s3\?>!#s3~!#s3~Wf8!+lj$!#s3~!#s3~!#s3~!#s3~!#s34U!#;~9_eQ!s&&SK`!#4V,[QJ!&bM'PQ1Z!t-8f0!su1!yD$MSKa!#58+!#A,+UQFP!#^N0:c!#5@%!#<k~!#<kM!s%%!#<q2!4dT~!4dT&!+eD$!4dTmMQ1WQ>T!#c5-bQ!4dZS7!+m'071!5O3~!5O3RO:Q!+th%!+cy&!8,u$!{oB!47&6O2SKceQ!s&'!{l,\QI~!#Do9X!#Do~!#Do~!#DoeW!#Do$d!#DoNd!#DohWO2SKe!#Do+e!#Do~!#Do~!#Do4W!#Do/feQ!s&&SKg!zQ-]QI}!$:R3h!#DoblQFnQFoQFpQFqQFrQFsQFtQFuQ!+ao1!#Do~!#Do}!$8|~!$8|~!$8|g?S!$8|~!$8|~Wf8!+cf$!#Do~!#Do~!#Do~!#Do~!#Do4_!#Do9heQ!s&&SKi!#4V,^QI|!$&}3!44O$:{Q!$1R~!$1R~!$1R+?!50WG??!$1R[?!3am%Q?@!$1R~!$1R~!$1R%KE!3v@-O2SKjeQ!s&&SKk!yK-_QI{!$1J4f!$1J+!$1?~!$1?~!$1?%!4AdB!'IC$!y@+SKl!yCK_Q1MQHJ!y;$SKm!$12~!$12~!3e},O2SKneQ!s&&SKo!y>1zQ!s80`QIy!$1G2!%2z+TO2SKp!#mV%qQ!$1J/W!#M;-!'m2%KsQKp!#mU-SKtQ1WQG7!$1M5<ESKu!$1P+!tD2v!,#M,!+5_'!$%<'p!,#S%!sZ1w!$iU,KxQ;4!sG3y!$%N0w!$%N%w!$%N/SKzQ;6!sa3{!$%Z0w!$%Z%w!%,W0K|Q;8!sa3}!$%D,p!%,]-K~Q;9!sT2L0!sT-w!sC+!sZ+L1!sk$!sC$!$1n'!+8|4!9g4%V!s2+SL!$2$5!s^5h!s^-!$27$L3Q!$27-L3!vK&Q5h!s3,!$,Y-!s;&!+gPGi!t=-!$2F$L4!u~&5!wc%L5!wc0Q;6Q!sI&!+gPGj!t/-!$2U$L!+id%L7!x1%L7!$-e3!sI&!$2U/!+wm'!,lg0{!sP2!tV;l!tV-!$2L$L!+if%L8!$2L-!s<'!sq%!+xD%!xW&!|t'L9!$2:,!'wK,Ks!$2:%!sN'!$rM-L;Q;4!sA,<!we0L!6::%L:!w30SL=Q;6!s[,>!w90!s[%MQL:!{j1L?Q;8!s[,@!{6-s!{d/LAQ;9!sN,B!sN,L:QKr!sN,C!s_$!s=$!#M6~!#M6V!$2X5z!$2a<!-IQ&?kQ!$1n+!$2c9!2Lo'!4EX'!4'N+!%71$bQ1!81\$!-qs'2!2N1-!3jF'@V!4F;/55O2!2NK'!$3C;SLD!$3F7!$2;&!$3K24!s62:!$2['!%5p7Jef:!%6s,:!sd5g!%5p/<>!-L93:!%5k%:O2!%5h'LE!%5hY!%3qEdQ!%39%LF!#Q7~!$4Z8qO2SLG!%6x&!3$Q$SLH!$4Z8SLI!#SK~!#SKM!s+%LGQHhO3QHiO3SLJ!$4kQ!wx\Jt!6^=:=O6!tH_!uyJLG!$5kQ!#Fa@hQ<D!7|e,LK!suC!&}5D!&|`,!$6>-SLL!#X%xi3^5__x10!s5$^!#X8P!$6W';Q!%,{,LM!$6Z28Q@tO!$6S1KX!$5z-SLN!$5}'Q1Pf;!#;;1O!+rm2:f8!7rE%LPQ!$6q$<O2SLQ!$6t11MQ1Nf<!7p9$!s@&!$6{'<!tW$2f=!%-k3:f;!+s+'!0x,%LR!&~-%;O2O2!tv$!t,$K6!sK%2[O2SL!-{v%1WQLS!ug26Q!$75$;!2R,$!$75NSLT!sG>!#[jY3^!#[p-!$7J1!#Ab-!+t\/HO!'#R&!$7T:6np+07@p+07AOESL!#NF$!#\p~!#\p~!#\pwm!#\p8LVeQ!s&'!#Ov+aQIx!#z^%G6Q!#z0-!wk,oQG6!#O10=hSLW!#z3~!#z3P!#3P5!1Qk~!1Qk{!3c'B!'Zk$!1Q>'SLXO!1QA~!1QA,@sQ!'Lq$!3bC~7!~f+7O!+j}0Kp+06]p!+G8+:SL!#Y`$!#|Q~!#|QQG6!#|Q'G6!#|QFeO2SLZ!#|T6L[eQ!s&'!$:r-IwQ!$,T/YQIvQ!$;>/]QIuQ!#h/2tQ!#at/\QIsQ!#v'/_QIrQ!#\$2q!s81bQIp!~|,KqQ!#[1%g!#[12Q!#[+'KvQKxQKyQKzQK{QK|QK}QK~QL0Q!#W}7L!+iZ2!#Wc/L!+f-,SL\Q!#WL/!-%`&Q5h!s3,!#WL/!s;%!#WL5L4!s~/!-%6%L!C`J%L^!#>k/Q;6Q!sI&!#W55L!+d;-L_!sp&`!#S=%`!#Vv4!sI%!$bM2F{!sm/!+eK%!#W-0!s<'!#W-1L!+da-L!9Jr$QLb!#Vo/!s<&!sZ%!+nZ'ZQL9QL;QL<QL=QL>QL?QL@QLAQLBQ!#T@~!#T@e!#Qq,!#OwD!#O4D!#Md~!#MdOLJ!#OT+!#MV5!#I+zp!#H{XLMQLNQ!#Gs1L!-%#-!#Gf,!#EI~!#EI$Q!#DI~!#DI~!#DI}!2&57O2SLceQ!s&'!#8?+cQIo!#D=9f!#8=-!#D8~!#D8~!#D8~!#D8b!282B!',v$!#D8,d!#D8~!#D8-BBQ1MQI0!1nIf!#CJ~!#CJU!|K;L!6gP,!|H3eeQ!s&'!#C//n!#C/3m!#C/3l!#C/3k!#C/3j!#C/3i!#C/3h!s81dQIg!#C/6v!#C/pS!#C&:SO2SL!+~H0Lf!#B}-!+~E6Lf!#B}>!sy$g!#B-%h!#Bx%h!#Bx4g!#Bx>!sk$!+~u$SLj!#Bs%j!#Bs4i!#Bs;!sh$k!#Bn7k!#Bn;!s[$!+~U%Ll!#Bi/l!#Bi-!,2U%!+g:-!#Bq~!#Bq~!#Bq~!#Bq~!#BqG8E!#Bq~!#Bq~!#Bq+S!#Bl~!#Bl~!#Bl~!#Bl~!#Bl7@!#Bl9meQ!s&'!#7|+eQIf!#Bl9r!#Bl~!#Bl~!#Bl~!#Blo!22>A!&uB$!#Bl,n!#Bl~!#Bl/QQ1MQI@!#Bl~!#Bl~!#BlYS!|C5oeQ!s&'BX!|C%!2,%lg04?JSLp!t`&JBQ!&W7%QQJ:O3SLqO3SLreQLrQ5|Q6Z!&VI$LsQLqO2Q1tQLsg04@VSLtQ1cg04AcSLu!u8$!s%~!s%~!s%V9ZO1SLvO1!s$~!s$bSLwQ6iQ2nQ!71T%!s/~!s/~!s/<rQ2lO!2-KSSLxQ2nQ1?QCHO1Q=2QCH!%z0%!s<4!8BK'Ly!sD6<!sZ1!sJ85!s~8B!s<8E!svFS!sJF[!t+8]!s`Fa!s`8c!s`?!s45r!s4'!wbISLzg04C=SL{Q1~QCJQDP!;&o%2!&UC]aO!&UC?!sE,!&UC1!s?-\!s+$]!s<'!s~+!&UC@O2QIKO5O7Q!#6F$|dQL|g04DOp,2fxQ1cQLuQLwQLxQLz!uf&IKp+06e!uh`b!uhAb!uh;b!uh8!;?_'6b!uhCSL}Q8`!&X-$Q1~!:F+%cQ22g04E`Q94Q23O1SL~Q2nQCHQ8f!#Cg$!s4,!#;B%!s9'90!sB,4g!sP/4h!s40i!s40j!s4+CA!s/'E!sy';!s/&:!s/'92Q9<QC;!{D%!s7&_!s70[!s/%g04FoQ9[!#R-%!sm%>!s/'=!s/'!sA'C:!s/'!t9'C<!s/'F!s/'!s\'CD!s/'C!s/'!t$'C?!s/'@!s/'B!s/&8fQ8z!ur/8{!s40|O1Q2r!}<%3!s$aSM0Q2ng04H=SM1g04IISM2!0I{%!x#&Q9[!1~C$M1QM2!9mX+92Q9!8Qj$XO1O2!sJ0!0KH+!sk+!9cN&!sp<::!sk5N!sfN9M!sf%rQM!#4L1SM3QLvQ!0[0$!0]?'!0]-'!0\u'!0\d'!0\S'!0\B'!0\1'!0[x'DNQ!0\%13!#u%$2QCOO1O1SM4!t|%!sJ0!uE&!sB8;!s=84g!s=9h!s=9i!s=9j!s=9k!s=9l!s=86!s=98!to98!to98!to98!to98!to98!tX:m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!0d96!s$c!t:$UQ9x!s/&DX!s/'[!sA'p!s8'`!s8's!s8'e!s8'{!s/'o!s/'t!s/&:6!s/'A!s\'r!s/'u!s/'!tL+{Q2rQDU!#3H+SM5!u1?!'7@$DUO2SM6Q!0YA$!t:%9t!vg%!s=3p!s=66!sT96!sT8!9wt$!s=5{!sT9{!sT9x!sT9x!sT9s!sT9s!sT9o!sT&rQM6!#:D<QM5!v`&INQCHO2SM7Q6v!s4%QId!#8C1!sB/b!sB>`!sB>_Q9c!s=6^Q9a!s=6]!sp>\Q9]!s=6[!#;u+!s=/Z!sp>YQ9S!s=6X!sY>WQ9E!s=6VQ9B!s=6UQ95!s=6T!t/>SQ9<!s=6R!sY>QQ96O!xb%7!#@$I9SM8QB[!#WR%5|Q6sg04JUSM9Q6Z!2W5$2SM:Q6vQ!s9,Q!s[$O4SM;!#WX$M:g04Kd!#HL+6i!#HO%!#K=4L}!#I:%SM<Q!2XA&8QM;O3dQ6jg04LkSM=Q16!6\X$6f1O!2hq$tQ16f2O1f1f0O!5UD&H=f3f2O2!s/%!&HE$M!-d]%!sI,2f1!sI%!'=c$!sc%6f3O1!sA$!$N{&M?QM>!sB&4O1!t$$!sB&g04M!;4+&3f0n20!'E1&12!s-%0i3_2b!'GP$_i3`2b!2|<$`pB012iSM@Q!uM4M?pB113_!s+$`pB1!sO$Af0Q1<Q21Q2LQ1~O1SMB!5g/&~!w8%!uM$!sK%!uO$Q1<QMBO2O3d!%=g$30!De8&!5mq$LsQLq!s+$!#]0&!&~9$f!&~9ec!#M2@c!#M2:c!#M27c!#M2'cO!&~9OMCf0O3i3a1l!w?$af1QLt!zS6M<O7f0O6ONQ!:m@+Lg04MmSMDQMCg04O8QM8O1SME!z'%LQ2kQ!'LE$!Da?$4PBg04QPQCJg04R^O2QMEO2O2Q2tO3SM!5ag$=Q2G!z<%SMG!2Yj%h!6S6'!#eE&4!tM%SgSMH!'K>%dQMCQM8O4!:nv:f!#Op%d!:nv$!s@&f0Q!2NQ$!u;$U1!u;&IO2O1g04V9SMJQMC!s_$g04WF!sG&KO!@~S$O!:lw%!zr$6O!:pY-LQMD!yK&g!yKfd!yKAd!yK;d!yK8!>xh'6d!yKRLQ!xQ0!w~+!wu+i!wu8Q!wp+eQML!wp@!>|a%6e!wp:LQ!wf%QMJQML!sy&!wW9Q!:u0N!AN^%6!AN^$SMM!:u3Z!ANa'6!ANaB6!ANam6!ANa'!tE$3SMNO!2W#'!:u6@k!}#%O!w|1!vg%!s$,!vq$!;d01!{N1i!{Nff!{NAf!{N;!s?,MN!{5NP!{5=!v-3!{+0gQMP!{+5MM!zm5P!zm/P!sb&!zm3!ve0j!vefg!veAg!ve;g!#357!;ju'6g!#35QQQMEf1!v~5!z:+l!#35AhQMQ!#35?!;nn%6h!#3501!wF'Q!wF/Q!sy&!wF1!#3,O!ANN%6!ANN$SMR!#3,Z!ANQ'6!ANQB6!ANQm6!ANQ'!tE$3SMS!#3,Jo!#3,$T!#3,S!{@+l!{@fi!{@Ai!{@;i!{@8!=DK'6i!{@PQME!1[%$!{=2Gf6f1O2Q!vD3!{:0k!v,&m!v,fj!v,Aj!v,;!s?,MS!~-NU!#5K5R!}'+4!}''U!}'/U!uj%!}'4!vY47!vY$!z'$70!~vB!1?\&n!vbfk!vbAk!vb;k!yi8kO!&?4-!#6'NV!#5??n!#4#%l!#5?05!w:'V!w:/!%4L$!w:1!#5=N7!AQ2%6!AQ2$SMW!#5=Y7!AQ5'6!AQ5B7!AQ5m6!AQ5'!tE$3SMX!#5=I7!AQ8X!{129!{1-2!{1Bo!{1%71!{1fn!{1An!{1;!s?,MX!zpNY!~m6W!zY+8!zY'Y!zY/!tW$o!zY3!v-,70!v-&2!v-fo!v-Ao!v-;o!~98o!yk+o!~9RZ!~9?72!|{%70!~919!v^'Z!v^/Z!sP%!v^-!~7P!AQL%7!sc%SM[!~7[!AQO'72!~7C!AQOb8!}sL!AQ6X!z9+2!z9&4!z9e!4x#$!z9<!sE-!z91!s?/!z9,!4y#$!s~'!#@7O!}W4[!yw+<!yw&!uk%5!ukf2!ukA2!uk;!s?,8!#4-N\!|#/\!{=%!|#0!{j96!{j&4!{j&]!v0+=Q2L!$+O$M^g04XOSM_Q!s%1!s_%H1g04YWSM`Q4!%JG$!u>$!,Gl/O2O3!$AQ%!%Jh6!0Gc%!s_+O2SMa!$yj&M`!#|j'1NO2SMbO3QH!s>$!t>4S!t90Ma!$^R/!s_?X!s_4S!tK4!zB-3!zB+3!#<B$!6ic$!w2%SMd!+7@+!z,/!v{2!z,+6!z,f3!z,A3!z,;!s?,Mc!z,NeQL~!z,+e!xw%M3!z,D!?1_%7!?1_$SMf!v0+>QM^Q!yx85!wz64!ys3SMg!yv?4!yv-!s2$SMh!yd&i!y0=4!yi+SMj!y3,!+jp-1SMk!se@!yo$SMl!se0!yr$SMm!yu/D8O2SMn!va+!#7_$ef0O1QMdQ!<>m$M!s+$!v{:!<4W%76!#<&0?!vx<6!u'65!}m6!tR%!u[95!},5!wH85!wH-!s2$SMo!}TG5!}T6o!}TB!<5K'7!<5K&!vs,012Mf0QMhQ?RQM!DZ3%!}[/!zQB!y}$Mh!u#/jO3Q!xt/lO3QMmQ!x:-QM@Q!#qS'4QM^!74}&3!#qK24!#qK+^O!#qK-!#=u%1y!sM$3Q20g04ZT!s4%O2dO3QM^O!6}g$=QM^!sS$!y>9!A`g%78!y>1Af0!y=98!w]67!y=6QG5!x6=7!y>2Ge!sRB!xb-Gu!xZ=!A`w'77!xZ632f1Q24f0!xT2!v+-9!v+&7!v+1@!wo$!v,77!u$66O!#;3;!{n26!{n-!s2$SMp!v$=6!|l5Mp!|EG6!|E6p!|EB6!vi+6!vi2QA]QA!us&!#GBQ:!w&$p+078O<g04[7SMqp!4_%\p+07;!t#,!uh,9!wI/SMrQ2ff0Q?VOC!u%S;!xW&:!vv,MrO2O3g04\[SMs!tH%!s:$<g04^>SMt!uIb<!tB&;!x:6:!uP1u!#;6$vQ!tW%:QMuO2SMw!z-9:!z--!s2$SMx!sP$!sD'!sB1yQ1NQ1Nf0!&A~~!&A~o!$c{?@L!'df,BQAn!7Q2O!s+$!&AI,1!$n]&?Of2O2SMzQ1Wf0Q>!&sv&!&A<5!v{$Q!wU+QO!729,!22F~!22F~!22F~!$kM8!%f+8!5oA%<@O4SM{!$koB!2Gag!6]V+M|!su`!zR&F!,\<'!2QI'SM}!t$C=!7%TC!7%#HH!%e6'!2@Ab!x%2!5n`'1f3O3SM~Q!5XS%!%%m&@_O2Q1PQ@_QAMO!$m+Z!%M~=!}%0p+05ep+077p+07Ip+07J!5Oy~!5OyS!8#{%hQ1!;\j&!#3s%!s9%8QO2SN0QN0O3eSN1OG!#:rR<QM_QMvQ2LQMx!#>u%g04_\SN2QMwg04aBSN3Q1Zg04bZSN4QMwO1QMyQ8Y!$>6%O2O<Q!#=Sc=!#B$+<!#;35;!#;3/N5!#B'?;!#:{,;!#AG,SN6QN2!#;g%;QN5O2SN7Q!uV$QN4QN7O1!#;K+!/UU/O2!ug/SN8!ti2SO2SN9!#?C\!uu$N!#N8,N9!uY$MsQN8!s3%<Q!#?5c>!#F0/=!w-6<!w-1:!w-@<!w--!s2$SN;!#ER<<!vF+<O2O3SN=!uT$!wV'<QN:O2SN>!wV->!wV/<!wV+!t:&?!wY/QN<O2SN@Q1WQN!4`P-NA!s9$!,D?-NB!#@]~!#@]~!#@]8B:!#@]/!&SQ%n!'xA0!#@h_Mz!v],!#@k$Kb!#@kAS!y=+S!#@k~!#@k~!#@k~!#@kD!#@If!#?tD!#?<f!z[@!,wf%!-z]&!sSAFh!#?f~Q>|Q!#?Z41WQ@_!~|/!2FP%NC!#?jy!|$0p+05gp!#Rk&Kp+07L!#?j~!#?jS!#?=V>QM_QN=Q2LQNA!#8`&N2QN@!#8',@O1QNB!#?-r?!#Z62>!#:%5=!#;+0D!#;+?=!#;+,!B&1$NE!#;+<=!#;+'F!s|-NE!#Z<3SNG!#;C$!#;I+=QNDO2SNH!vD-H!#;I-=!yZ+!tW&I!#;I0FO2SNJ!sd-J!sd%NI!#7e,!#@V/K!u02XO2SNL!#@V\!wE$NG!#@V,L!#@V'K!s3%!#@Ve@!#_f5?!wS6>!xV1M!xV@>!xV-!s2$SNN!xV=>!xV+O!xV/N!#_lF>!w0+P!#A@$Q!xu+!x{,>QNMO2SNR!x=-R!x{/>!x{+!t|&S!x{1OO2SNT!sd-T!x{&S!x{9QNPO2SNU!u>'!uS$V!sX'!s4$W!#aO/!tO$O!tO'3SNXQNX!#B2~!#B2~!#B23I!#B288E!#B2nS!#B,&!&vI%!#fR%!#B5=U!zn+U!#B5~!#B5~!#B5~!#B5~!#B5~!#B5Y!zU%>Q!,4%$NY!#BCGNY!#BC~!#BC?SO2SNZ!#B>%Z!#B>y!|10p+05ip!#m4&Mp+07N!#[&~!#[&\NX!#[&3NX!#[&%[QN[O3e!#BhT@QM_QNQQ2LQNV!#rB0NXO2!#Bu%U!#8t,UO1QNWQ8YQNX!#Bu&p+07=!<x>E7@O8g04d?SN\!#=yS!D'\+Q!DO~'p+07AQ2f!#<02@!#=o0]O2SN^!#9q~!#9qMH4QH5!1a5/k!#7E~!#7ES8OQ28Q4hQ2!1=U%Q2f!;`y'SN_!,Ia%012iSN!7&V~!7&V$!/CHRH7QH8!1_N/!3hG~!3hGR!,Jp01MQH!-^9$SNaeQ3_Q1AQN^O2SNbg04e_SNcQ4hQ!{#%dO6!wc/g04g5SNe!Di2F!|<%O8SNf!x<-3!x4'gg04hDSNhQ6v!#7L%3EQ2:!sg%O2O4SNiQ2nQ6t!sH+p,!<l+%SNj!sA2!';x-O4SNk!sF4!<^q-SNl!sF4!<^u-SNm!sF3!#Hh+o!%#>$!sc0!<^z/!sC3!<\k+b!%#b$6t!$9p$SNnO3SNoO3SNpO3SNqO3SNrO3SNs!/1L$g04iYSNt!up&QNr!s>%!&rj~!&rji?^!&qyD?_!#<?$!6p%~!6p%YB4e!s&$!w/~!w/jKl!w/EKm!w/~!w/a!#4?$@|O2SNueQNueO7O5QNeQ!#3?$>5O3eSNvQNbQNd!8/S~!8/S5!wX;>SQ>Vf0Q5uQ3dQ3bp+033!'Cm~!'CmSE!Fo'B!#WJ%AQH1QN^O3O8Q!#AXi!t$&B!#Ve5AO!$FL2N!$2+9A!#XI,!4Vb$NxQMb!#B/~!#B/MGPQ!0Bf4X!u3+XO!/#Z0lp+05lp+07Pp+07Q!#Id~!#IdS!#=v$!#HQ&!#B`'!w\8B!w\-!s2$SNy!#C/'!#C+,!#C%~!#C%XYQHZ!/+`?Z!u[+Z!x+15^p+05!&]?+R!7lJ~!7lJ^!x#&Nx!,4g$N!-Rj$!#Cj&MbO2SN{QNc!$Vc0N|!#Cj'!xr-!#6}$!xK,!#C>%QNhQNiQNs!t4%!s5$jQNr!s5-kQNq!s5-lQNp!s5-mQNo!s5't!#B3-QNn!s>&!~>~!~>LAEQ!6b`4!~><!~90!1C=~!1C=R!5&h-NxO2SN}eQN}e!&#t~!&#t]!6bI~!6bIBLX!%~_~!6ai-!#Uz+~Q!6a]v!zeB>!zj$!6a]~!6a]VNzQ3WO2SO0eQO0eO7O5!s$'!#4:&xQH^O3eQN{QN|!#D6~!#D6a4!#D6~!#D6wQNwQ2LQN!$;u&!#D9o!#D<%C!#D<5BO!$VJ5Ny!#z+&O1!#_M5!sZ$SO2!$c3$O3!#_H~!#_H_m!#_H~!#_H\!#^}~!#^}ko!#^}~!#^}_!#^r+O3O2SO4Q!#^m$!zL%5!#^m-NgQNvQO4Q!s=$!#4\~!#4\^5!#4\~!#4\xO1QH1QO3!#4Wt!#4Z%D!#4Z5CO!$c~JC!#M:,!s2$SO6!$&W<CO!$c~+SO7Q1WQO!&n6-O8!#RT~!#RTPH{QH|!#G<2!#MN;2n!#MN'Rp+07S!#RT~!#RTp!xC5D!xC-!s2$SO9!wl/:!#Rd~!#Rdl~QI1!#Rd?\!uh+\!#Dk1`p+060p+07Bp+07T!#Rd~!#RdeO!/EL%O;!#Rd%!#De&!#RI9!x0,!#RI3!sq$!#RI+!s5,kQNq!s5-lQNp!s5-mQNo!s5'!#RI3!s>%!#NE~!#NEY!79[~!79[BBA!$'{q!79F,N~!#N$Sn!#5AK!#5</!#UW~!#UW^O8O2SO<eQO<!#UW~!#UW~!#UW~Ld!#UW~!#UW&N!1pl-!#UTv!zbB!#cH%!#UT~!#UTUO;!#UT%=eQO=!#UT6!#7u$!#UT~!#UTi6!#Gv~!#Gvy7Q2LQO8!#UTy!#G~+E!#F~5D!#G~6O9!#GW<DO!%+W0O:!#V-'>!#V-5!sU$XO2SO?O2SO@!#V-~!#V-_o!#V-~!#V-~!#V-~!#V-H61!#V-~!#V-j@O2SOA!#V-&!zL$B!#V-5AQ!s=$!#56~!#56^7!#56~!#56y>QH1QO@!#51z!#54%F!#4[5E!#V4KE!#Po,!s2$SOC!#5[<EO!%;43OC!$ZFFEO!%;4+SOD!s_'SO2SOEQ!%;59!>Be'!th$3SOFO2SOG!#6I~!#6IMI<QI=!#Hy2!#Q~;30!#Q~'Tp+07U!#W<~!#W<~!z1$!yK-!s2$SOH!x;&I!#W7~!#W7kI?QIA!#W7?^!uc+^!#FN1bp+062p+07Dp+07V!#W7~!#W7fE!#W7%J!$&u/OGO2SOK!$&u-!|m%L!#WR=I!#WR<E!#WR0E!#WR0E!#WR0E!#WR0E!#WR9E!#WR~!#WR~!#WR~P!#WR|!#~g%!}~$M!#W]d!#5b;!#5]/!#W]~!#W]_EO2SONeQON!#W]~!#W]~!#W]~Ln!#W]~!#W]&OM!#W]~!zbE!#hA%!#W]~!#W]VJ!#W]%OeQOO!#W]7E!#W]%OKQOL!#IM~!#IMa8!#IM~!#IMyDQ2LQOEO1QOGO3O8g04jmSOP!%zvL!AO@%7!AO@_7!AO@'7!AO@B7!AO@m!'{d$O!tE'3O2O1SOQ!%{7F!AOCSfPQOP!vlDJ!vl&H!%aV0QQ!HAX'!v}XI!v}+G!v}CK!v}J!H?<-!vP&!&0T'QQ2JO2SOR!w<9G!w<+G!#Lz$SO2SOTO1!sm5NO2SOUQ2]!sA5`O2SOVQ2iO3!wi034!wi&L!wiK!#Q?1!#QB%G!#Oa5F!#QB-SOW!#_#'H!#P=<F!#Pv%SOX!#Py-H!#PyFF!#Py%SOY!t9+I!$qf0!vw/F!vw+F!vw%!,5F$O[QB]!z0;I!z0&G!z01PQ24QO[!z1]H!sd$6!t['<SO\!sl$!$s4@QO[O8SO]!zZ9J!zZ'SO^Q2BQ!HGL&!x/9M!vo6L!x/1_O2SO`O3SOa!#VT;L!#P/,!s2$SOb!#d]'c!t2;!x_$dO2SOeO3SOf!xe'b!tM/g!sn+h!sn;!xk$iO2SOjO3SOk!sn-!t1$l!x|=!AW['!u,$3SOmO2SOnO3!HJq6!~I;SOo!~L3PO3SO!6==/fP!~O&q!~O,!z:$!tE$r!sQ3!~3$s!~3$SOt!sD3!~6$u!~6$SOv!#6|0GfR!&=7,K!~?5SOwO2SOxO2SOyO2SOzO2SO{O2SO|O2SO}O2f?QB]QO\QO}g04kG!{<U!%6Q,!%6W+FQOWO2SO~!${{+O~O!%6W,F!#C/'!#Ve$P0!%5}/OXO2SP1!sd,P1!sd%P0!yI-P!%6Z0OYO2SP3!s[-3!s[,SO2SP4Q8YQOZO1SP5O4O2SP6!}L,f7g04ldQ1DQ7!s+$!uP2!uC-!u8'!u+/SP7O2SP8!u2&9!sS&P7Q!tu/SP:!tx+;QP;!sL':QP4QP5O4!s708YQP5O1SP<O4Q5|Q1DQP;O!9[=&O!#H&$tQ7d!th'!s+/!tt$G!w;/G!w;+G!v^%=!tg,!vF$!74L-!u%->!sC'!vc$?f0O4SP!%E=&P>QP?Q8Yf0!wM$!9\[&!tq;!sU%OSO4QP@O!<]g,!sH,!uq$OZ!xB$P5f\O6!s,&O:!{a$DQP6!w],!w0+N4QP8O1!w50O2SPA!w5$!sK-AO1!w4$<O4O2O3SPBeQPBe!t&,!#7O+3eO!|/%]QO|f0!s1$oQO{Q!#75'!#6z&g04mBSPCQ1cQOk!#3[$QOlQOnQ!s;&h!s;&2fQOj!s;'f!sP'gQMb!s;'c!sP-e!s;'a!sP'b!sP+p+07M!sR-`f!1[8'0f5O!/S&&2C!HiA$SPD!#RH~!#RHG!#P$/!+WQ2tQ@;!2$T4PE!%nJ?3QD7O4f1Q>wO!,`fC!%m-@!+RF$RQ<S!%m-$!8^9K!+TR:bQ=H!2S;E!#\7,!5@7ZB!'f37MQCy!6a@$LQ=L!3Vk&!5@-N!s+$!7qa/!#;=$MfIp!?p#%68!#[1~!#[1Li3b5cst!=9^$3!sA%LSPF!{y1!{j~!/YYf!{S-!3`bD!%smB8!=U<-!{%Y!4B+CF!t4$!3NYcHl!8[pM!uQ&!3#{m!'oT5M!&#Q%!5SB&f3!3N:&D3Q1MQ>~!/ZN<!#dz=!|_/!7X]$46O2!|g+Q2CfNO1fOfJ!$rH&6:!#]=~!#]=Q!#nG,!|q'!#``$f5Q2Cf!&C#$PG!#nP$SPH!}3~!}33!$/LW6!5`e~!5`eQ!#4b+I!$/U5!#4n~!#4nY!$/_5:!$/_~!$/_\!zj+NaeSPJ!#v%&`O2SPK!$/h&_O2SPL!%>_0!7bh-!#A~+MQ2!?h5%N_!,pC$pB012iSPN!{W~!{WV!'}]>2!/%3=!5I`-!-#0:s!3u08!3d1G7QJeO4!0kC<!+pt,!+qL'!,}NF!#9,E!0ht+PO!#:KB!#D]EFN!#D]4SPP!t$C!8;rbFN!8B%$PQ!s-$Q!9kf/PR!soG=t!8/V'PQ!#=Vb!t>Aa!t30SPS!7q-G!+\t:KQ<_!sdE!+nOq!wwW!7ET-=t!36\$PT!%\-G!s[%PT!-Bi'!7v_,!#@~$!s$,!#wP]!+2&,!+1pGMQ?Of6O2SPUQ1M!=_m$2@!2v8%PV!7-|,t!=aS$4O2SPW!#6A%4!-wv$<tO!,}g+!7rn$9!8@H&PXf:!sB%<kf<!%ZF&f9f:!+nQ'9!023$!+nN$:!sq$<u!#7N+8f9O2SPY!+nW%eO2SPZO!+nW&P!:CE$f8O!%^S@!s+;!#z0B!+3t,!#MS42!7sV0Yp+07d!#Z2'd!2&l%2CfLO1fM!=`4%3?!#N#+p+07Jp+07\p+07]O!Ar6$!#@I~!#@IQ!wM&PG!#;g'H?!<UF$eSP[QPKQPLO6O=QPFQ!#DK~!#DKW!%A:7d!wp0!$=N-8!wY+!wT&9SP!v[%!wW~!wWT!%ACNM!#lK,!6tY$P]!%]L+P^!$=O4!#Ek~!#Ek[!%APCf!uh+f!$=Y1jp+06:p+07Lp+07^O;SP!w4%!#N;~!#N;cQOb!$=b$P`!$msB!}W&MQP]!}W%P^!#F@-!#F=~!#F=p!#F@7A`!#F5:!8_Q'gO3QAb!,8q6Pa!#F8E4!#F8&!,8<+!-E+;g!,8@08!#FJ0SPb!#FMB!#ExD!#E@[!#DRKLH!#DR3SPc!#CBYPSQ<_O7SPd!#E>v!%wV$J!10P&Q<cO7SPe!#I\_!:@1$!,4V+Pf!su`!:Y@$!:?p+Pg!suC!9mD-!#EZa!xB+@AO3!-J>$Ph!#EeNh!0;B$Pi!#Eh~!#Eh'!+Pl$!+P`IPUQ!#EV$!#ED$@u!#E=%SPjQ1LQPXf;O2SPkQ!-D|$=O2SPl!#E4%8f:O3SPmQ1MQ!,4X'9!sd%nQK4!#63&Y!#;}$f:f;!/=<$SPo!#E0+!&uj,SPp!#E8~!#E8&!+R-$!#kk;!#;>3!#@Z8!#EG/!<ox$!#ED8BSP!=|Y$!#EG~!#EG[Ob!#:n%`!#EG%!#;J&!#ED'!#_=1!#[M+eO2SPr!#[M&dO2SPs!#[M-PNQP[QPrQPs!#F;~!#F;_H{QH|Q!#EW~!#EWsP]!|@/t!#E@,u!#E@~!#E@m~QI1Q!#DO~!#DOlg!#DO%v!#DOLt!|_&u!#DO~!#DO~Q!#CX,!#BK~!#BK+!#AOD!#A0D!#@?D!#?jD!#?=~!#?=,Pi!#>|Ni!/Wk'!#>y~!#>yZPjQPkQPlQPmQ!#>41Pp!#=|+!''I,!#=y~!#=y8Q!#<o~!#<ocg!#36%v!#<oSjO2SPw!#<o&iO2SPx!#<o5wQPx!#<o~!#<o_I<QI=!#<o~!#<oxSO2SP!%uI+SPz!#<j~!#<jlI?QIA!#<j~!#<jml!#<j%{!$pw0nO2SP|!$pw/mO2SP}!#=,@!2fm%Pz!#=,~!#=,~!#=,~!#=,~!#=,~!#=,o!#T\'8EO3SP~!#=;N~!#=;~!#=;~!#T1%SO2SQ!9eS+Q0!#=F~!#=F~!#=F~!#=F$l!#3O%{!#=F&P|QP}O6O=i3c3Ha2!wk$ci3d3Ha!+?>$di3e2Hc!s2$ei3f2v!,ir$fi3g2w!s2%gi3h2a!s2%hQB]QOpQOz!12[&!$WB+7IO2SQ1Q7JO3SQ2!sD3LO2SQ3!7r-$Q4!sD3OO2SQ5!7r'$Q6!sD3RO2SQ7!7r$$Q8!sD3UO2SQ9!7q}$Q:!sD3XO2SQ;!7qz$Q<!sD3[O2SQ=!7qw$Q>!sD3_O2SQ?!7qt$Q@!sA0aO2SQA!7qn$QBO2SQCO2SQDO2SQEO2SQFO2SQGO2SQHO2SQIO!v036~O2SQJ!7r8$QK!tJ34O2SQL!7r5$QM!sD38O2SQN!7r2$QO!sD3>O2SQP!7r/$QQ!sD3AO2SQR!7r+$QS!sA0!u0$T!7q~$Q!vv$VO2SQWO2SQ!vg$Y!6'~$Q2QQIQ!'QW$!$\]$I!BNq$1!<vo$=f0!xv$!yK$2p+02SQQ1fHQ7IQ5|!+A7$Q7IQ2sO!$h;$6!s|$4QQH!s|3L!s|2M!s|/OQQ3fHQ7L!s|-L!s|36QQG!s|3O!s|2P!s|/KQQ5fHQ7O!s|-O!s|38QQF!s|3R!s|2S!s|/GQQ7fHQ7R!s|-R!s|3:QQE!s|3U!s|2V!s|/CQQ9fHQ7U!s|-U!s|3<QQD!s|3X!s|2Y!s|/?QQ;fHQ7X!s|-X!s|3>QQC!s|3[!s|2\!s|/;QQ=fHQ7[!s|-[!s|3@QQB!s|3_!s|2`!s|/7QQ?fHQ7_!s|-_!s|/!ss2a!ss2b!ss/6QQAfHQ7a!ss-a!ss-O!0lU1!u%$KQQY!t426~!t422!t4/2QQJfHQ6~!t4,6~!v#3MQQX!u234!s|27!s|-1nQQLfHQ74!u2-4!s|3OQQW!s|38!s|2<!s|/jQQNfHQ78!s|-8!s|3QQQV!s|3>!s|2@!s|/fQQPfHQ7>!s|->!s|3SQQU!s|3A!s|2C!s|/bQQRfHQ7A!s|-A!xy>E!ss2H!ss/aQQTfHQ7E!ss-E!xy:QOpeQB]QOrQOyg04nVSQZQ1=QO!7w%&!'m5$I!'m5eFO!'m5?!sE,!'m51!s?,OZ!'m5LQ[g04o4SQ\QM0Q2J!ur$!+VS$Q!so$!=R~%O2SQ]O2O1SQ^fLQ2J!;>v%=QQ^!wA$!#9]$OqQQ!'cb+!sl&SQQ]O2SQ_O1!wU/OQ!wU'Q!<&T%!'tw$LQQ_QOTQ!+Wt%!3so%Q2L!1J]V7!u5'Q69Q6<Q!68k$Q]!#E/0!68h/1S!?|X?!sb0!?|X~!?|X2T!&|TH!:?{'!6/H/!JQ,&!xp$<D!2/8&r!<gd-!&Y}D1!&|W$Qf0!u}$!$uD$!+^m$!#HF$f!?zw0`O!$w+&!DYa$!&ZV~!&ZVP!%GH/O8QORf0O6i3i1ApB213i!~M$tQOxQ!~H&!8%z&Q[Q!|;&N!|;']fLQ2N!{x+2!{T$`O6QOt!{p']!{`/2]!{`+Q`QOUf0!<j,$!tD&vQOw!tD'u!tD4`!tD'ifLQ2`!tD,iO2SQaO6QOv!tD'i!tD0i!tD,aQOV!tD-2kQ2ufJf1g050>f1Q2sQ2sQ6jf0O5O2i3j2Hr!sb$!#P0$!#;l1!s$%i3k4HAF!$ef$ki3l4HAF!04,$l!s:%!s2;i3m4HDI!s`%mi3n4HDI!s`%n!s:%!s2;i3o3A!@62$3oi3p3Hms!s3$!9Y@$!sx%pi3q4__r!xn$3q!u>$pi3r4Hinv!s4$r!<3n$n211100001012!s/$!~`%30i3s3Hf!uy%s!sSEt2HR!s2$t!sRC!vm$6!sL'0!sL-127000i3u1!zj$3ui3v5Hacc!uW%vi3w4Hac!uK%wi3x4Hso!vu%xi3y3Hf!{\$3yi3z3Hv!s3%zi3{5Hpin!sk%{i3|4Hsc!w2%|i3}4Hsc!vT%}i3~3E!t-&~i403Hw!s@$40i415C590!s5%1i425C5888!s5$2i433C9!yq$43i444C172!s4$4i453_H1pB0145i463SSW!s3$!ux8!vr0473_H!s3$47!sSE82_H!sR$8!sR?2!sR$92B!tm%9i4:3AM7!s_$:i4;3AM6!s3$;!sl+0!t@;<3AM5!sS$<!sSE=3AM4!sS$=!sSE>3AM!}o$4>!uoE?3AM2!sS$?!sSE@3AM!wS%@!sSEA3AM!wF%A!{;?!vr%B2Cw!vr$B!wL%i4C2Lw!s2$C!wXC!sL$!vi%!wQ%B!tkC!t^+!vb:p!xx0!u+=D3Q2!v-%Di4E2Q8!s2$E!}zCi4F3Q2!wi%F!sSEG3Q2!xk%G!sSEH3Q2!tU%H!sSEI2Q!vP%I!sREJ2Q!y>%Ji4K3Q2!s_%K!zMEL3Q2!{|%L!t4EM3Q2!x9%M!sSEN3Q2!tb%N!sSEO3Q2!xG%O!zzEP3Q19!sS$P!t$EQ3Q1!w9%Q!t$ER2Q!t#%R!zcK!#47<S3ZPB!|D$Si4T2ZW!s2$Ti4U4L19!v8%Ui4V4L17!wH%V!{:EW3A!@Kf$4Wi4X3Wao!s3$Xi4Y4Wlbs!s4$Yi4Z3Ww!s3%Zi4[3US!#7t$[i4\3L4!w0%\i4]3L8!v;%]!vhE^3L9!tw%^!sSE_4L10!{~%_!sTE`4L20!tW%`!sTEa4L2!s4%4a!sTEb3L6!tW%b!sSEc3L4!tV%c!sSEd4L1!zt&d!sTEe4L11!xe%e!sTEf4L13!w4%f!sTEg4L16!tX%g!sTEh2L!uZ%h!{xEi3L1!tU%i!sSEj4L14!w2%j!tUEk4L16!tW%k!sTEl3L!#6f%l!sSEm3L7!w1%m!sSEn3L5!uY%n!sSEo4L1!#7i%o!sTEp4L18!u+%p!sTEq4L15!u,%q!w3Er3L8!xa%r!sS?!#3>$s2G!t#%si4t2G!#;]$!#FM'0!#8m52123i4u3_H!s_%ui4v3SST!s3$v!tmEw3SP!#>m$w!sSC!sL$5!sLH7!sLH8!tmEx3SSS!sS$x!sSEy3RTC!sS$y!w1C!+WoN2!EJ5%2!EJ5_2!EJ5'2!EJ5B2!EJ5m2!@Y|'2!EJ5N2!EJ5Ue!z?'z2A!}_%z!zx?!wz%{2A!#@9${!sRC!z=20!z=~!z=+|2A!}:%|!sRE}2A!s~%}!sR'1!z;g>!z;&<!z;W!&-C$+02=!z;+;!z;'2!HU19?!z;n;!z;+;!z;O@!z;Vi4~3HHIpB214~i503HflpB2150i513HKF!s3$1i523HINpB0152i534HOUT!s4$3!zkD545Hstrm!sU$4!y$D553H!#6Z$5!#64Ci563HHD!sS$!#TED573HPV!sS$!#TED582HW!sR$!{WE592HS!sR$9!sRE:3Hsp!sS$:!sS?2!sS$;2HC!sR$;i5<4HGR!vd%<i5=2MF!s2$=!tAE>3_H6!sS$!#TDD5?3_H5!sS$!#TDD5@3_H4!sS$!#TDC!y>EA3_H3!ss$A!sSCpB014u!syEB2Zs!sx$B!sxH!#==~!#==/!#V:&5Ai5C2MP!s2$C!w6ED2M!z#%D!tRHu!sLH!#@'~!#@'45E3Hsc!u;$!#WT?!{g%F4El!?YO$5Fi5G3Eh!s3%G!xjEH3Ew!sS%H!sS=i5I3HS!z4%Ii5J3HRZ!s3$J!t/EK2H!#4V$!#W0'!#Zs6!u>%L3Hwb!sS$Li5M4Hsn!tB%Mi5N4Hsn!x|%Ni5O3Hs!s3%Oi5P3HRG!s3$Pi5Q4HSP2!s4$Qi5R4HSPL!s4$Ri5S3HA!~m%Si5T3HDI!s3$Ti5U1X!s1$UpB012hi5V2m1!s8$Vi5W4reg!vB%Wo").
Qed.

(* the literal's count read: a stride-4 tree entry, by its cell fact (the hook reads strides 1 and 2 only) *)
Local Ltac fq_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(** * f + 0xbb4 -> f + 0xbe0: dyn_ltree[c].Freq++ (the count's offset 4 * c in a4) *)
Lemma litB_blkL : forall regs m1 m Y c,
  DI m1 m Y -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  0 <= c < 256 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) c < 65536 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xbb4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xbe0)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_dyn_ltree_fc Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) c + 1))))
    /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m Y c HDI HAF HSPL P14 P2 P19 Hc Hfq.
  open_m HDI HAF HSPL.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & Har & _). pose proof Har as (Cfc & _).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (Cfc c ltac:(lia)) as CFq.
  run_gen [(14, EVar 35%nat); (2, EVar 33%nat); (19, ELit 2147450880)] 20%nat [false; false]
    (*       , the both image (EVENTS-<11-15 pc>         ): the complement of &dyn_ltree (the cell SP + 120: 2 ^ 64 - 1 -
       (S + 212)), &dyn_ltree (SP + 112), the count's shadow byte, the count (var 36); var 35 = 4 * c *)
    [RVal (ESub (ELit 18446744073709551403) (EVar 32%nat)); RVal (EAdd (EVar 32%nat) (ELit 212)); RVal (ELit 0);
     RVal (EVar 36%nat)]
    [(35%nat, 1024); (36%nat, 65536)] [4 * c; arr_get (ds_dyn_ltree_fc Y) c].
  all: try solve [spill_rd | region_sep | bcond_close | fq_rd CFq].
  all: side_only ltac:(try solve [not_rd]).
  change (2 ^ 2) with 4 in *.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [DeflSlow6_1_free.KFc TL c (arr_get (ds_dyn_ltree_fc Y) c + 1)];
    af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; st_close idtac |];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc0 Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc0 | fr_weak Hfr]
  end.
Qed.

(* the literal arm's last run: lookahead--, strstart++, in the code's store order *)
Definition litC_st (Y : deflate_state) : deflate_state :=
  set_strstart (set_lookahead Y (ds_lookahead Y - 1)) (ds_strstart Y + 1).

Definition litC_pcL (Y : deflate_state) : word :=
  if ds_sym_next Y =? ds_sym_end Y then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xc3c)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x144)) : word).

(*       , the both image: the third part's pins: the both IREGSL and the shadow addresses of sym_next (a2) and
   strstart (a1), which the first part leaves *)
Definition LCPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3);
   (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

(* vars: 35 sym_next, 36 sym_end, 37 lookahead, 38 strstart *)
(*       , the both image (EVENTS-<11-15 pc>       /       , 12 first reads): sym_next's shadow byte; &sym_end (the cell
   SP + 104) and its shadow byte; &sym_next (SP + 200); sym_next; lookahead's shadow address (SP + 160) and that
   byte; sym_end; &lookahead (SP + 168); lookahead; strstart's shadow byte; strstart *)
Definition LCRDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5904)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat)].

Local Ltac litc_fin HDI HAF :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KLookahead; KStrstart]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold litC_st; st_close idtac |];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc0 Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc0 |];
    split; [unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

(** * f + 0xbe0 -> the loop's flush (f + 0xc3c) or the loop head (f + 0x144) *)
Lemma litC_blkL : forall regs m1 m Y,
  DI m1 m Y -> AF m -> SPLL m -> IREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next Y < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end Y < 2 ^ 31 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Y < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y < 2 ^ 31 - 1 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xbe0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (litC_pcL Y) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (litC_st Y) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ IREGSL R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m Y HDI HAF HSPL HRG P12 P11 Hsn Hse Hlk Hst.
  open_m HDI HAF HSPL.
  pose proof HRG as ((Q9 & Q18 & Q19 & Q20 & Q22 & Q25 & Q26 & Q27 & Q2) & Q7 & Q28 & Q24 & Q23 & Q8 & Q21).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6a_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6a_strstart _ _ _ _ Hsc) as C172.
  unfold cell in C5900, C5904, C180, C172.
  unfold litC_pcL. destruct (Z.eqb_spec (ds_sym_next Y) (ds_sym_end Y)) as [Hbf|Hbf].
  - run_gen LCPINSL 40%nat [false; false; false; false; false] LCRDSL
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)]
      [ds_sym_next Y; ds_sym_end Y; ds_lookahead Y; ds_strstart Y].
    all: try solve [spill_rd | region_sep | bcond_close].
    litc_fin HDI HAF.
  - run_gen LCPINSL 40%nat [false; false; false; false; true] LCRDSL
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)]
      [ds_sym_next Y; ds_sym_end Y; ds_lookahead Y; ds_strstart Y].
    all: try solve [spill_rd | region_sep | bcond_close].
    litc_fin HDI HAF.
Qed.

End Walk.
End FXG.
