(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 5168cac09262d1a23a3d3addce19e4a2 *)
               
(*                   (ASan deflate side, footprint form;           item 3, the rle lz arm): deflate_rle on the dsl
   ASan image, the run's join and the no-run test. join_blkR: f + 0x530 (a1 = window + the scan end) -> match_length :=
   the run (scan end - strstart) capped by lookahead (D6P/DeflRle6p_2.mlc), then the match tally f + 0x39c (>= 3) or
   the literal f + 0x554. norun_blkR: f + 0x388 -> the literal (match_length < 3) or the match tally, a1 = match_length.
   Kit: DRlA6a_1's (                      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DRlA6a_5 () := KReplay.lz_vm "#%CmC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DRlA6a_1<DRLE_FRAME6a!t$p9!t$&!s}i:!ux&A6a4AF!tyr4SPLL!sxp6SREGSR!zZ25Logic2eq00C8!zRUPropExec4getrK!|$D!}=>1Z!}6/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!t/Y8DSLayout8p_windowC!~\r;ds_strstart!xN83and00!uR<2le!tas<ds_lookahead!vs=mul!tHs9ds_w_size!uf>t!x9Y7BitsLib2BR!}Rg6Segs6a8s6a_segs!#7>qFd!vzs>ds_lit_buf!w#$!t~qRZ!xzx!}%x7ds_prev!s~w!|A$!s~vstrm!~Fwhash!}#$!#9R9x00I!|}U4LibA5ExecF7mstepsF!#:Bamkst!}mn7s6a_romC>!sye!#=<&53FXG4Walk6ml_pcR!t'y4mlcR!xys@set_match_length!#G,;3nat00!#7%X6MemRel4cell!#9N<sub!sC<6of_nat!#B;o3K34!#9I`6BR_out!#?Ia;dsl_scalars!sqb:dsl_arrays!y@f9TreeM!s0$tree_len!toc9dsl_pendA!y``9!s7$!wB]!sm&6mappe!#DQcdsl_SIZE!snb=p!v8$ing_bufC!#DB7notK!#Q_B2!v2`5cellsK!~e@2!sEA1!z:f6ZIface7arr_len!sxrge!}kc6p!#?1$!sldhea!z?[Z!#3G&z!#3Gk6p!#?X$!t_a9zsl_inpu!#7Wg<DeflBlkApi6a:zsl_outA!#Tjh!#FH+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!#>3<pow!#V^?1!zIb6zp_outC!#63;!#A,$!#B6r:cs_out_!#K4u<cs_avail!#?a]!v<'5zp_in!tps8cs!~\m!yh,5dsh_K!szq9dsh_flush!#b<q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}^&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#B5^!{J'8z!#B}&!#J[fRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#Hj75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOT!#Js;4list02I!u1Y5!t5$4cell00K!sje!#o<A7Z_to_bv!w}j5!v<$!v9B1!wWp;rt_!sO$mem!t#p:rt_l!#8o$!|5k7A_SHGOT!svpVAR!#7-kSHB!#F{<div!w#g7TrApi6a6ubt_S8!#BTqUBT_!#rl<6modulo!#=~Y@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_a!#M>q8apart_ijC4!w%&9micromega;ZifyClasses;rew_iff_rev!#9v2Peano2lt!siB5mkre!#eW34Znat5Nat2Z6inj_ltK!$#U:1!sb>9is_nonneg!tT69SatDivModCZ_div!sP&!sWJmod!sW2!zL;>pow_po!tX'I!$$&<!#|G<:pow!sf9!#6u+:comparison!sp>7!sL%eI!uV5:ZM!wh,!s\$!y_$!$3M=!#88$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4fin!#bgY:FillWinMem5apar!#Yd,5Lists7ListDef3n!#sg=4prod!#shW!#7R'!#^`%_free:zr_!#R9%K!tAA!#Ath!$6q'TREGSR!szp5FRET!syq9amem_bndS!#4m;8ltb_spec!wy<8BoolSpec!#5[=3lt!#w}<3le!sC=8le!tN%K!ye:6Forall!#J8W2E16!$8S$8sidecond!#z|[!sn'c_deno!#_zY9!sl%Tac3mkE!#c6;3app!t/c6NoVals!smc2F0!uadF0'K!x'i1!#5}A2K!$KC?5Instr;branch_!sx$5!thY!$?B,4expr0;!snj<!snj4!snj3!snj2!xpj!wvk:!snj1!z0T!zbU6!#\y78eq_ind_r!#D\?3!sD@2!#D\E8!#BWD2!sIE4!#BzH3!spE3!#9B;9mod_small!uMF5!t8E7C!y:c6szwrap!snd<!sn%!uS<!u/26!#<z<op!t\e2!$/tZ!#8b+=symex_read_l!$IF<7div_mo!#W@<=mod_pos_boun!sMBneg!sM25!v[$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!wS5!#T<-9and_morph!sOB6eq_if!$2/88!#Uh$fl!sjCmkapp2!sLB3in!#W,68ZifyInst7Inj_Z_Z!#VfDapp!zJ6!#RT:3!~`D5Psatz06!sOK4!{p>3Pol!$W<A!t_L2!u\N2!s{K5!sOK7!tLN1!#5OE7!#70H!#SvE5!t<F6!sJF3!#Za75False!#X{3!#]?%or!$JR`3rdn!$;kC1!$iB:?!s<26BvBase=bytes_le_to_Z!#ayg!#h1$Sym6sh0_rd!#M=B1!#LM_9scs!#LNh=!t^%_of_rev!#bK73and!t~[!t7,7pins_okI!#CVh0!#;ddvv!uJc8vb_go!#N|e8f!soj7rg!so$!#T3_6!#ZI$!#wGW!sl5!{Pa7flat_ok!#T2<s!#^hZ!tv'sok!t/@fst!#3fJ>Riscv!sE+8store_ok!xEc>!#Be$!su'!#6i2!#n1%!#jg5!#mf3e!#{w@;bv_unsigned!#??A7!#oj%!#CS;6to_na!#4Pc8!{9&!|&W!$]Y,6acc_in!ska<rng_acc_litZ!$[`x3FRf!$\byFRsd!u'|!#4iY7!xV%F7accs!|8\!sl'8run_accs!#fppdrlCA!{-c;entry!$~^$!u\a<!~l$F!#no$!#7J_9sym!%$@%1!#9%`s!uT$!#9%b!sl&!tZa!uK-!#gk`3run!%'N=N00!#6K@5bv_eq!#;E`reg!{}]!vu+_reg!#?Bc6reg!#6@X!#@10chang!#WAd7sr_pi!$cKZ!v9&5sr_i!#>~ainv!whc4s_pc!sh`9mem!#J0^!v-+_log!#NoU7CatExec6wbytes!#NORZ_to_le_!sc%!$1JoBDI_s!$o~0!$Ewq9AF_!um&!vW]D!ti%_!v$1!x:Y!$f{$;sub_frang!sobA!so-_later!su`@!su/here!$4Q9x!#~Kh!xx,7DI_eqs!$m}`@cell_write_other!#lc;tra!#4La6s!$iT$!t079False_i!#d|=6eq_d!#~p36Specif7sum!$-Q$C3!#:c$7tactics<f_equal_help".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_1.
Import DRlA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 256).
Local Abbreviation K := DRLE_FRAME6a.
Local Abbreviation FR := DRLE_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4992) 4992.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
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

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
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
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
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
    symexF s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DRLE_FRAME6a in H.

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
  unfold DRLE_FR6a, DRLE_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DRLE_FR6a; lia | lia]|].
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
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 256, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DRLE_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L32 & L40 & L24 & L8 & L16 & L160 & L128 & L152 & L136 & L144 & L104 & L96 & L88
                      & L80 & L72 & L64 & L56 & L48);
  unfold cell in L112, L32, L40, L24, L8, L16, L160, L128, L152, L136, L144, L104, L96, L88, L80, L72, L64, L56, L48;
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


Local Abbreviation FRMSL := (DRlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DRlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DRlA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DRlA6a_1.fp_towerL S p zp).
Local Abbreviation FRETR := (DRlA6a_1.FRETR S sp).
Local Abbreviation FREGSR := (DRlA6a_1.FREGSR S sp).
Local Abbreviation TREGSR := (DRlA6a_1.TREGSR S sp).
Local Abbreviation SREGSR := (DRlA6a_1.SREGSR S sp).
Local Abbreviation LREGSR := (DRlA6a_1.LREGSR S p sp).
Local Ltac k34 Hfr := unfold DRlA6a_1.K34;
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity].
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DRlA6a_1.FRMSL in F;
  destruct F as (F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184 & F176 & F168);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DRlA6a_1.SPLL in K;
  destruct K as (K112 & K32 & K40 & K24 & K8 & K16 & K160 & K128 & K152 & K136 & K144 & K104 & K96 & K88
                 & K80 & K72 & K64 & K56 & K48).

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
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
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
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DRLE_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DRlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DRlA6a_1.SPLL; repeat split; frame_cells|];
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

(* the dispatch registers (SREGSR) as pins, a2 = lookahead (var 35) *)
Definition JPINSR : list (Z * expr) :=
  [(8, ELit 259); (21, EAdd (EVar 32%nat) (ELit 180)); (19, ELit 3);
   (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (24, EAdd (EVar 32%nat) (ELit 96));
   (9, EAdd (EVar 32%nat) (ELit 160)); (27, EVar 32%nat); (23, EAdd (EVar 32%nat) (ELit 172));
   (25, EAdd (EVar 32%nat) (ELit 152)); (22, EAdd (EVar 32%nat) (ELit 5900)); (26, EAdd (EVar 32%nat) (ELit 212));
   (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3); (2, EVar 33%nat);
   (7, ELit 2147450880); (28, EAdd (EVar 32%nat) (ELit 5888));
   (30, EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); (29, EAdd (EVar 32%nat) (ELit 5904));
   (12, EVar 35%nat)].

(* the run the scan found, capped by lookahead (D6P/DeflRle6p_2.mlc) *)
Definition mlcR (X : deflate_state) (sc : Z) : Z :=
  if ds_lookahead X <? sc - ds_strstart X then ds_lookahead X else sc - ds_strstart X.
Definition ml_pcR (ml : Z) : word :=
  if 3 <=? ml then ((waddr! (AddrA.f_deflate_rle + 0x39c)) : word)
  else ((waddr! (AddrA.f_deflate_rle + 0x554)) : word).

(* a run with the store match_length := v *)
Local Ltac j_fin HDI HAF X :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KMatchLength]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    split; [unfold DRlA6a_1.SREGSR, DRlA6a_1.TREGSR, DRlA6a_1.FRETR; repeat split; reg1 HR Hfr|];
    split; [k34 Hfr | reg1 HR Hfr]
  end.

(** * The join: f + 0x530 -> match_length := mlcR, then the match tally or the literal *)
Lemma join_blkR : forall regs m1 m X sc,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X ->
  getr regs 14 = zw (W + ds_strstart X + 258) -> getr regs 11 = zw (W + sc) ->
  3 <= ds_lookahead X <= 2 * ws -> 1 <= ds_strstart X -> ds_strstart X + 258 < 2 * ws ->
  ds_strstart X + 3 <= sc <= ds_strstart X + 258 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0x530)) : word) m s6a_rom)
           (mkst R (ml_pcR (mlcR X sc)) M s6a_rom)
    /\ DI m1 M (set_match_length X (mlcR X sc)) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 256 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ SREGSR R X /\ K34 regs R /\ getr R 11 = zw (mlcR X sc).
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_5 ()) [] "#>@pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dg005lS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Fg008WS1Gf3f2f1O<g009nS1H!s]:Q1FQ1Gf3O8g00;BS1I!sO%5flush!sI$f4O4g00<TS1J!sC%2spf7!s=&=hS1K!uZ%>BS1Lf8g00?CS1MQ!vd$?fS1N!vR$1!s%$!vX&OO1S1PO1S1Qg00@DS1Rg00@`S1SQ15Q1QO2dO3O2g00ACS1Tg00BGS1UQ1Ug00BdS1Vp,1pO1g00ClS1Wf5O1O2Q!t:,!wN$X!t<%YO2O1O3Q!tx$Q1Lf9Q!tn$!sU$1Q!xb%ZO1S1[Q1RQ!tR&[!tR&Q1TQ1UQ!t@'f5!st%g00EHS1\g00EcS1]!ss'!uX&^g00F?S1_f7!th%]Q!s2%g00G\S1`!tz'!sV&ag00H9S1b!wc$O1O2S1cO2!s`&N!sN$Q1Wf8O1!v5$ISS1d!tf$Wf9O1Q1YO2Q1cO2Q1\!sY$!s@$:O1Q1^O2f9!so$f9!s>/YO2O2O2f9Q!yyH!yB&=f<f;O<Q!up$IoS1eg00K0S1f!uH'!s%/1!s+1!s//!s5+2!vV/gO1S1hO1S1iO1!s$,S1j!s,%k!s</!s9%l!tG:1Q!sT7m!tu=!s/%j!sZ3!s^%ng00LD!v:=O6S1o!v_1Q1`g00MUS!sV$dsO1!tJ$7O1S1qO2S1rf=f<O;!vj%O4S1s!wNM>f=g00PES1tf<!ym$Q_S1u!s2&S7S1v!s2&TOS1wf<O1O?!y3$KQ1DQ1bf<O1Q!z-,3!sB+g00UgS1x!sG%x!sG-!s`%p!s?%!uJ'O3!y^%g00WDS1yQ1>!s%$yQ1B!s%$\g00W^S1zQ1fp,3RNGg00XfS1{p,2fxfB!}D$<!w^-1!wd=!y[5!vm$|O1S1}!wp%~!s,$20!x+-2!x=322Q1RO3S23f@g00YgS24O5Q!ta'1g00[:S25g00\WS26f?f>O2S27O1f0Q24O5O4!vO$!|HNAf0g00^2S28f?Q27O2!|U$Q!#7DB0O8S29!sP$Dg00_SS2:!s1%`2S2;Q1ffCf2f1f0O5Q1]g00a4S2<!si&!vs+;O1S2=O1S2>O1S2?O2S2@f3O2S2A!#38$f4g00aQS2Bf3O1O2!sh$O2S2CQ!t5%6f5f4f3O5!#:T$!#:Z%2D!s/%i201vpB1120i211w!s1$1i221a!s1$!#4I$!#9;,1f?!vd$g00b1S2EfBf1O2!#7M+1!#7M&[!ws&FO2S2GQ1TQ27!z7,!s$%i231MpB0123O2i241R!s3$4O2f0Q1eQ1fQ1lQ1mQ1nQ!}_5r!xO$;!tp$!};NAf@Q1tf?O1Q1u!s,%v!s,%wf?!}#4?!}#:Q1x!sB%!|z7?!|z7!tvSBfAQ1tf@!tv%!s,$v!s,%wf@!tv4@!tv>@!tv;@!tv5Q!~k7Q!~f-!|~+FQ23fDQ!}:1Q25Q26fCfBO2S2H!}0^Ef0Q28fCQ2H!}''!|_'Q!|Z$!{F&G!|U+!{:'!{5%!{0%!{';C!t_%2EfF!z~-!zf&H!zf3!za'!z\/!x8NDfCQ1tfB!x8%!s,$v!s,%wfB!x84C!x8>C!x8;C!x87!s{-D!s{>D!s{;D!s{3!y3MJQ23fH!y39Gf!~r$I!y3^I!y3%GQ2I!y3@K!y3XG!y3+J!y35I!y3G!w='F!w=>G!w=;G!w=5!s]-H!s];H!s]1!wrMNQ23fL!wr9KfJO2S2J!wr^M!wr%KQ2J!wr@O!wrXK!wr+N!wr5J!wrMxfJ!vw;K!vw1g00cB!#:9CMfLf=!#HA&dGS2K!sY/fM!sR'fLO8!sK%eRS2LQ1f!sB%fL!#<U&f\S2MfLO1!s5%h3S2N!sM'p!sM,i<S2O!tY+fM!z+$g00jCS2P!sz%g00kGS2Q!zG%2PfMg00lOS2Rp,1pO1Q1rO3!#P#$m\S2S!uy$A!sw&0O1g00n5S2TQ1@O1S2UO3O1S2VQ!sP'fOf1O1Q!s?%!#?F&51x!x&$5!wN/!{:%!v22N!v2+M!v2$Q!v,%!s=$fM!xV&MfM!v$$Q!u{%N!sV&!sC%!uv-N!u[+!sf$Q!ul-NQ!ug3Q!u;/P!u;4!u65!|kMSQ23fQ!|k9PfOO2S2W!|k^R!|k%PQ2W!|k@T!|kXP!|k+S!|k5W!|kF!xP2P!xP+O!xP/Q!xP$!t;'MfP!xP/Q!sV$P!xP5!x?,Q!xP3Q!xPAS!xPH!tl'R!tl$Q!tl+Q!tl/!t5$!sC+!tl-R!t[+R!tl3R!tlAT!tlD!z<MWQ23fU!z<9TfSO2S2X!z<^V!z<%TQ2X!z<@X!z<XT!z<+W!z<5X!z<G!x-$T!x-$S!x-+T!x-/U!x-$T!x-5U!wu+U!x-3U!x-AW!x-F!tW$U!tW/V!tW$U!tW5V!tF+V!tW3V!tWAX!tWB!y]M[Q23fY!y]9XfWO2S2Y!y]^Z!y]%XQ2Y!y]@\!y]XX!y]+[!y]5Y!y]GMfW!wq/Y!wq$X!wq5Y!w`+Y!wq3Y!wqA[!wqD!tK'Z!tK$Y!tK5Z!t:+Z!tK3Z!tKA\!tK@!y<M_Q23f]!y<9\f[O2S2Z!y<^^!y<%\Q2Z!y<@`!y<X\!y<+_!y<5Z!y<G!we$\!we$[!we5]!wT+]!we3]!weA_!weB!t61^!s}+^!t63^!t6A`!t6>!xsMcQ23fa!xs9`f_O2S2[!xs^b!xs%`Q2[!xs@d!xsX`!xs+c!xs5[!xsG!wP-`!w?+a!wP3a!wPAc!wP@!sh$b!sy3b!syAd!sy<!xIMgQ23fe!xI9dfcO2S2\!xI^f!xI%dQ2\!xI@h!xIXd!xI+g!xI5\!xIGPfd!w;3e!w;Ag!w;>!sf$f!sfAh!sf:!wyMkQ23fi!wy9hfgO2S2]!wy^j!wy%hQ2]!wy@l!wyXh!wy+k!wy5]!wyIh!w$Ak!w$:fV!#`oOkfjQ1tfiO1Q1u!s,%v!s,%wfi!#`o%g00nWS2^Q1ffk!#z8'!#xu&g00oZS2_g0109S2`O1g010XS2aQ1DQ1tfj!#y:$11jS2b!s:/O7!vC$!s~%g013<S2c!t''aQ2_!s%$`!#pP$dQ!sw&u!sc%Q!sr&u!sr94BS2e!sr-!se+v!se1v!se-g015HS2f!sj'6SS2g!sj%!v[&1SQ1w!sX$6!sV%7YS2h!sV$!sH$!sD'4!sD%8bS2i!sA23!sA%:>S2j!wmMlfk!sg'<g01;SS2k!sK$!vk&!u~&!uF&!sQ'!#UOYpQ23fn!}19mflO2S2l!}1^o!}1%mQ2l!}1@q!}1Xm!}1+p!}15l!}1G!yZ$m!{N4!zK'!y_'tfl!y_/!s5&!zF/nQ!{50!{$-m!{$1m!s`6!z{:!s`0v!s`0f!s`&!zq7m!zq&Q!zl%n!zQ+m!zl&Q2i!s<2!#8x$!zbNofn!sb'<Q!z]-m!z]%!s,$!u$$!sL'!#W\4!us$o!vU<n!vU1n!vU3o!vU<!s`0v!s`0f!s`&!vU7n!vU1o!v?+n!vU-!s<1!vUTpfo!sb'!vU0n!vU%!s,$!u$$!sL'!#YEWtQ23fr!~29qfpO2S2m!~2^s!~2%qQ2m!~2@u!~2Xq!~2+t!~25m!~2Lq!yo<p!yo1p!yo3r!yo<q!yo1q!yo3r!yo9q!yo1r!yY+q!yo-!s<1!yoTsfr!sb'!yo0q!yo%!s,$!u$$!sL'5!}D7s!uq<r!uq1r!uq3s!uq9r!uq1s!u[+r!uq-!s<1!uqTtfs!sb'!uq0r!uq%!s,$!u$$!sL'!#\HUxQ23fv!|`9uftO2S2n!|`^w!|`%uQ2n!|`@y!|`Xu!|`+x!|`5n!|`Lu!y3<t!y31t!y33v!y39u!y31v!xu+u!y3-!s<1!y3Twfv!sb'!y30u!y3%!s,$v!s,%!sL%!#]b0!u5$w!u59v!u51w!tw+v!u5-!s<1!u5Txfw!sb'!u50v!u5%!s,$v!s,%!sL%!#^LS|Q23fz!{@9yfxO2S2o!{@^{!{@%yQ2o!{@@}!{@Xy!{@+|!{@5o!{@G!xO$y!xO9x!xO1z!x9+y!xO-!s<1!xOT{fz!sb'!xO0y!xO%!s,$v!s,%!sL%!#_6-!te${!tO+z!te-!s<1!teT|f{!sb'!te0z!te%!s,$v!s,%!sL%!#_ePp+01AQ23f~!z79}f|O2S2p!z7]p+01@!z:%}Q2p!z:?p+01B!z=X}!z='!uF$!z@5p!z@G!x3$}!wu+|!x3-~!s<+}!x3V!uy%~!se'!x60}!x6%!s,$v!s,%!sL%!#`K+i!sf$!tP+~!tPZA!sm$!sh'!tS0~!tS%!s,$v!s,%!sL%5!yaREQ23p+01C!yd8!xN$!tY$O2S2q!yjaD!yj$!sy$Q2q!ymCF!ymW!t'$!yp/E!yp5q!ypG!x0$B!x0'!ux%!x3YD!v|%!sk%B!x62!s:&Q1u!s0+v!s0+!sX+!#b+&!tGQ!uv$D!sm&C!tG6C!tG+C!tG+C!tG+CO1O5!yaPI!ya&G!ya<F!tf$O2S2r!yaaH!ya+FQ2r!yaCJ!ya[F!ya/I!ya5r!yaG!w|Q!s'$F!wJ&E!w|$1\g01<eS2s!sG$O1Q1\!sz&!s6+Q2Og01><S2t!t1@!t#&FO1O!v]$H!si%!#id%!x+&!$Pr&FO2S2uQ1F!#e+3!v-'!#tc=!z&1G!z&+G!z&+G!z&+G!z&TM!z&&K!z&<J!tr$O2S2v!z&aL!z&+JQ2v!z&CN!z&[J!z&/M!z&5v!z&C!t<%f0Q!y>%I!y>2J!y>'Q!y9II!y9'K!sd%!y9-JQ!y+=L!#ziB!t`,K!t`RJ!t`'L!sd%!t`-K!t`>M!#vi>!zd1K!zd+K!zd+K!zd+K!zdTQ!zd&O!zd<N!tp$O2S2w!zdaP!zd+NQ2w!zdCR!zd[N!zd/Q!zd5w!zdK!xu,M!xuRM!xu'O!t_%!xu-N!xu>P!#|`B!tNKN!tN'!tA$O!tN/O!tN>Q!#xx<!zC1O!zC+O!zC+O!zC+O!zCTU!zC&S!zC<R!tn$O2S2x!zCaT!zC+RQ2x!zCCV!zC[R!zC/U!zC5x!#6%L!xcKP!xc'!vJ&!xc-R!xc>T!#~]A!w^&!sf<U!#~]:!yI1S!yI+S!yI+S!yI+S!yITY!yI&W!yI<V!tl$O2S2y!yIaX!yI+VQ2y!yICZ!yI[V!yI/Y!yI5y!yIM!w{$U!w{>X!w{IV!w{+V!w{+V!w{+VO1O5g01?N!vmC!$}k'ra!vz/,2HH!vk%1!$y0$F!sD$O2Q1]!s0$g01@iS2zQ1a!${'&!s%%OO1S2{O1S2|O1S2}O1S2~O2S30O2S31O2S32!s~+g01AFS33p,1SO2S34!$n2$p,1S!$w83!$y+1ZO1S35O1S36O!$r#237O2S38Q!tB%9O2S3:!tB'dQ33!#yl'!uF$!$}_-Q1cO2S3;!sa&<O2S3=!u},33!#oC'!sa+!#oT+cO2!s^$O2S3>!s[1e!s[3!#fO'`!v`$!$[]'2S3?!sm-@!sm1R!sm3!$-:,!s[,A!s[1g!s[3!s7&!w$1PO1S3BO1S3C!vb%D!sx-E!sx/g01AdS3F!y]$!s~-!s8+!t3$Bg01BjS3GQ1Dg01CJQ1w!u['!u]$HO1S3Ig01De!sA/S3JO2S3KO2S3L!tO+M!tL/FBS3N!tL-d!tL$!s8'!#j<$g01GG!tA3OO2S3P!s{+QO2S3RO2S3!z;$TO2S3UO2S3VO2S3WO2S3X!#6j$32Q3X!#5[O^!#5[%\!#5[;[p+01ZO2S3Y!#5[`]!#5['[Q3Y!#5[B_!#5[Z[!#5[-^!#5[33!$LXF!vf&\Q3:Q3W!voPb!vo&`!vo<_!tg$O2S3Z!voaa!vo+_Q3Z!voCc!vo[_!vo/b!vo5!$J3F!vf&\Q3=Q3V!voPf!vo&d!vo<c!tg$O2S3[!voae!vo+cQ3[!voCg!vo[c!vo/f!vo5!$H/F!vf&\Q3>Q3U!voPj!vo&h!vo<g!tg$O2S3\!voai!vo+gQ3\!voCk!vo[g!vo/j!vo5!$FUF!vf&\Q3@Q3T!voPn!vo&l!vo<k!tg$O2S3]!voam!vo+kQ3]!voCo!vo[k!vo/n!vo5!$EKF!vf&\Q3AQ3S!voO22!vo%20!vo<o!tg$O2S3^!vo`21!vo+oQ3^!voB23!vo[o!vo-22!vo5^!voG!vf%\Q3EQ3R!voP6!vo&4!vo;!sE%2O2S3_!voa5!vo'23Q3_!voC7!voZ23!vo/6!vo5_!voG!vf%\Q3MQ3Q!voP:!vo&8!vo<7!tg$O2S3`!voa9!vo+7Q3`!voC;!vo[7!vo/:!vo5`!voGMQ3Qg01H`p!#O5c]Q33Q1G!#I+%GQ1FO2O2g01J4!t'i!sN'O2S3aQ1]!s6'Q1N!%M+$3bO2S3c!tC$KL!tC]A!tC'g01LbS3dQ2uO!#QW'Q!#QR-!#P7$eO1S3fO2S3gO2S3h!tP$N5!tPU!%Ib42Q1~O1S3!%J~03j!ty,S3k!#qB$OQS3l!#p5'3jO2S3m!s-&n!|D$lp,1Sg01PbS3oO2S3p!s=%!#Q\2q!s=&!#Q8/S3r!s='!#Pr&3?O2S3s!s='!#PB-S3t!s='!#O|%g01QfS3uO2S3vQ3l!#O=,!#NS$wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~!sz$nQ3}!~[PB!~[&@!~[<?p+02>O2S40!~[X!wW%+02A!~[+?Q40!~['!%G[<!s_$f0O8S41!#3#8C!#3#Z?!#3#-B!#3#340!#3#F!w2%\Q3pQ3|!w;PF!w;&D!w;<C!tg$O2S42!w;aE!w;+CQ42!w;'!vo;G!vo[C!vo/!%At442!voG!vf%\Q3qQ3{!voPJ!vo&H!vo<!v'$FO2S43!voaI!vo+GQ43!voCK!vo[G!vo/!%?X443!voG!vf%\Q3rQ3z!voPN!vo&L!vo<K!tg$O2S44!voaM!vo+KQ44!voCO!vo[K!vo/!%>U444!voG!vf%\Q3sQ3y!voPR!vo&P!vo<O!tg$O2S45!voaQ!vo+OQ45!voCS!vo[O!vo/R!vo55!voG!vf%\Q3tQ3x!voPV!vo&T!vo<S!tg$O2S46!voaU!vo+SQ46!voCW!vo[S!vo/V!vo56!voG!vf%\Q3vQ3w!voPZ!vo&X!vo<W!tg$O2S47!voaY!vo+WQ47!voC[!vo[W!vo/Z!vo57!voGvQ3w!xs$!#@8B!uO$!%I-%1RnS4!uW$ZO1!s8%TES49!uH&!%1C$3!#SO%!s=,!#EC/!sB3!#EH-!sB4!#EM,!sB4!#ER,!sB4!#nU&3!$XE%1D!s%$]!#EX+f1O2S4:!#n-$f2!s5%;Q3LO2S4<!#r:$f2O2S4=g01URS4>!t,&_f4f3O4!wy%S4?!x&+000i264len'!x+$6i272P!s2%!$st%V^S4@!tu,!$:>&GO2S4AQ2<!w9%O2S4!$D'$g01WnS4C!w9,!uA-N!uA0!s:$4;Q3PO2S4EQ!tg1!t_%!tY/YJS4F!we53!vi$F!w&5!s?0!#I?/3!#u`%3OO2S4G!sK&[!#pU,3OO3!tV%!zU/!s$1!~3P_!~3&]!~3<\!tR$O2S4H!~3a^!~3+\Q4H!~3C`!~3[\!~3/!%7=44!%`6F!}Q%\!y>%!{u+]!}L9]!}L>]!}L>]!}L>]!}L>]!}L;4:Q4<Q4=Q!|p+b!|p1I!{/>Q!|]+]Q4AQ!|E&Q!|@%]!|@/4DQ4EQ!ssBF!v85!{^-]!{w;]!{w3!{l+^!{lT!vQ-^!x$9^!x$>^!x$>^!x$>^!x$>^!x$Mc!x$1J!x$H^!x$5^!x$6J!x$E^!x$;^!x$;^!x$<_!x$P!#4lOc!#4l%a!#4l;`!tP$O2S4K!#4l`b!#4l'`Q4K!#4lBd!#4lZ`!#4l-!%?644K!#4lF!z-'`!{]9a!{]>a!{]>a!{]>a!{]>a!{]Mf!{]1L!{]Ha!{]5a!{]6L!{]Ea!{];a!{];a!{]<b!{]R!vO-b!wg>b!wg>b!wg>b!wg>b!wgMg!wg1M!wgHb!wg5b!wg6M!wgEb!wg;b!wg;b!wg<c!wgN!#4DOg!#4D%e!#4D;d!tN$O2S4N!#4D`f!#4D'dQ4N!#4DBh!#4DZd!#4D-!%G144N!#4DNd!{D>e!{D>e!{D>e!{D>e!{DMj!{D1O!{DHe!{D5e!{D6O!{DEe!{D;e!{D;e!{D<f!{DP!vM-f!wI>f!wI>f!wI>f!wIMk!wI1P!wIHf!wI5f!wI6P!wIEf!wI;f!wI;f!wI<g!wIL!#3eOk!#3e%i!#3e;h!tL$O2S4Q!#3e`j!#3e'hQ4Q!#3eBl!#3eZh!#3e-!%Nu44Q!#3eNh!z~>i!z~>i!z~>i!z~Mn!z~1R!z~Hi!z~5i!z~6R!z~Ei!z~;i!z~;i!z~<j!z~N!vK-j!w'>j!w'>j!w'Mo!w'1S!w'Hj!w'5j!w'6S!w'Ej!w';j!w';j!w'<k!w'J!#3%Oo!#3%%m!#3%;l!tJ$O2S4T!#3%`n!#3%'lQ4T!#3%A30!#3%Zl!#3%-o!#3%4T!#3%Nl!z`>m!z`>m!z`L32!z`1U!z`Hm!z`5m!z`6U!z`Em!z`;m!z`;m!z`<n!z`L!vI-n!ve>n!veM3!ve1V!veHn!ve5n!ve6V!veEn!ve;n!ve;n!ve<o!veH!~EO33!~E%31!~E;30!tH$O2S4W!~E`32!~E'30Q4W!~EC4!~EZ30!~E-33!~E5W!~EN30!zB=31!zBM6!zB1X!zBG31!zB431!zB6X!zBD31!zB:31!zB:31!zB;32!zBJ!vG-2!vGM7!vG1Y!vGH2!vG52!vG6Y!vGE2!vG;2!vG;2!vG<3!vGF!}aP7!}a&5!}a<4!tF$O2S4Z!}aa6!}a+4Q4Z!}aC8!}a[4!}a/7!}a5Z!}aO4!y|M:!y|1[!y|H5!y|55!y|6[!y|E5!y|;5!y|;5!y|<6!y|Fg01Z^!#48&g01\8g01\S!s8'!}d$g01]e!s83_3!s\-`8g01aNS4\g01anS4]g01c2g01d6Q1<g01d\O2O1g01eiS4^Q4!$W\$4!sr%fI!t%%1g01gb!s2&!tn%fIO3!ud%!yi+6g01i:S4_!%sN&!s%/dO1S4`O1S4aO1S4bO1S4cO1S4!s?$eg01jJS4fO5!sv-Q4fQ!sA$kZS4g!%@K'!sF'7Q4_Q4eQ!s\17!s\%Q4gO!${1O3<!}a&:!}a<9p+038O2S4h!}aa;!}a+9Q4h!}aC=!}a[9!}a/<!}a5h!}aF!tT+9!w48:!w4-!wz%!&xp5!ui$!tZ&!s_'<Q1UQ2@!$N>01Q1gO1S4iO1S4!&pu&2S4kQ4e!$QA'5!sn<:O1S4lO2S4mQ4e!$zi0!s%g2}O1!s$5S4n!s=7!sK3o!u/>!uw+4O1S4pO1S4qO1S4r!uu%s!uD$!$|851Q!$Q[/2S4t!t4>9O1S4uO2S4v!v='OO1S4w!sZ:!#:4$x!sR$^!s~>8O1S4yO2S4z!xy$w!u`G2Q1|O1S4{!v<%|!s,%}O2S4~!ue%g01lfS50!up44rO1S5!vu%52O2S53!$Uw&^O2S54O2S55!$U09!s%=!x5AS56!s,%7O2S58!vQ;DO2S59Q4eQ57!u}G1!''t%!s$&2S5:!x[;!s%-!%%]$S5;O1S5<!ts/=O2S5>!tHF2{O1S5?O1S5@!tI'A!tI>1Q5;!v-1BO2S5C!t9=2=!s|%D!s|%Q!x861!%+0$ZO1S5E!t$,FO2S5GQ!x7%HQ!w9%I!vmGhO1S5JO1S5K!sq%LO2S5M!uN8!~1$!|{$5N!tJ,OO2S5P!t:C!t|+2S5Q!vT;!#34'S5RO2S5S!s|=5!sr&TQ4ep,1!sP>!|8$2S5U!vt,5P!vI&V!vI&W!u5>!yI$XO2S5Y!zd$3!sR=3C!t9%Z!v]=!z;1[O2S5\!u\>K!sw%]!sw:!#8A'1S5!~$$_!#9a-!so/!xQ$`O2S5a!u<$G!&$h0!s$9!#>LOA!#>L%?!#>L;>p+03!|~$b!#>L`@!#>L'>Q5b!#>LBB!#>LZ>!#>L-!%dV45b!#>LN>Q!#='>?Q!#<p$!#;;3?Q!#:k$!#:F3?Q!#:3$!#933?Q!#9x9?Q!#9e9?Q!#98$!#7K3?Q!#7@9?Q!#6t$!#673?Q!#5j$!#5=3?Q!#5,$!#4D3?Q!#3t$!#3I3?Q!#3/$!~d4?Q!~T;?Q!~D%!~-4?Q!}s:?Q!}c%!};4?Q!}'%!|`1?Q!|MQ!sw-@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP;@!xP<@!xP;@!xP;@!xP;@!xP8@!xPN!#5uO!%l[%3!%l[;3Bp+03AO2S5c!#5u`!%l['3BQ5c!#5uB!%l[Z3!%l[-3!%l[45c!#5uNB!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,;C!|,<C!|,;C!|,;C!|,;C!|,8C!|,P!su-D!x5;D!x5;D!x5;D!x5;D!x5;D!x5;D!x5;D!x5;D!x5;D!x5;D!x5;D!x5<D!x5;D!x5;D!x5;D!x58D!x5L!#5:O!%t4%3!%t4;3Fp+03EO2S5d!#5:`!%t4'3FQ5d!#5:B!%t4Z3!%t4-3!%t445d!#5:NF!{j;G!{j;G!{j;G!{j;G!{j;G!{j;G!{j;G!{j;G!{j;G!{j;G!{j;G!{j<G!{j;G!{j;G!{j;G!{j8G!{jN!ss-H!wr;H!wr;H!wr;H!wr;H!wr;H!wr;H!wr;H!wr;H!wr;H!wr;H!wr<H!wr;H!wr;H!wr;H!wr8H!wrJ!#4\O!%zf%3!%zf;3Jp+03IO2S5e!#4\`!%zf'3JQ5e!#4\B!%zfZ3!%zf-3!%zf45e!#4\NJ!{O;K!{O;K!{O;K!{O;K!{O;K!{O;K!{O;K!{O;K!{O;K!{O;K!{O<K!{O;K!{O;K!{O;K!{O8K!{OL!sq-L!wW;L!wW;L!wW;L!wW;L!wW;L!wW;L!wW;L!wW;L!wW;L!wW<L!wW;L!wW;L!wW;L!wW8L!wWH!#3~O!&$$%3!&$$;3Np+03MO2S5f!#3~`!&$$'3NQ5f!#3~B!&$$Z3!&$$-3!&$$45f!#3~NN!{4;O!{4;O!{4;O!{4;O!{4;O!{4;O!{4;O!{4;O!{4;O!{4<O!{4;O!{4;O!{4;O!{48O!{4J!so-P!w<;P!w<;P!w<;P!w<;P!w<;P!w<;P!w<;P!w<;P!w<<P!w<;P!w<;P!w<;P!w<8P!w<F!#3HO!&,,%3!&,,;3Rp+03QO2S5g!#3H`!&,,'3RQ5g!#3HB!&,,Z3!&,,-3!&,,45g!#3HNR!zq;S!zq;S!zq;S!zq;S!zq;S!zq;S!zq;S!zq;S!zq<S!zq;S!zq;S!zq;S!zq8S!zqH!sm-T!vy;T!vy;T!vy;T!vy;T!vy;T!vy;T!vy;T!vy<T!vy;T!vy;T!vy;T!vy8T!vyD!~jP!&2N%3!&2N;3Vp+03UO2S5!$6Ca!&2N'3VQ5!$6CC!&2NZ3!&2N-3!&2N45!$6COV!zV;W!zV;W!zV;W!zV;W!zV;W!zV;W!zV;W!zV<W!zV;W!zV;W!zV;W!zV8W!zVF!sk-X!v^;X!v^;X!v^;X!v^;X!v^;X!v^;X!v^<X!v^;X!v^;X!v^;X!v^8X!v^B!~4P]!~4&[!~4<Zp+03YO2S5i!~4a\!~4+ZQ5i!~4C^!~4[Z!~4/]!~45i!~4OZ!z;;[!z;;[!z;;[!z;;[!z;;[!z;;[!z;<[!z;;[!z;;[!z;;[!z;8[!z;D!si-\!vC;\!vC;\!vC;\!vC;\!vC;\!vC<\!vC;\!vC;\!vC;\!vC8\!vC@!}VPa!}V&_!}V<^p+03]O2S5j!}Va`!}V+^Q5j!}VCb!}V[^!}V/a!}V5j!}VO^!yx;_!yx;_!yx;_!yx;_!yx;_!yx<_!yx;_!yx;_!yx;_!yx8_!yxB!sg-`!v$;`!v$;`!v$;`!v$;`!v$<`!v$;`!v$;`!v$;`!v$8`!v$>!|xPe!|x&c!|x<bp+03aO2S5k!|xad!|x+bQ5k!|xCf!|x[b!|x/e!|x5k!|xOb!y];c!y];c!y];c!y];c!y]<c!y];c!y];c!y];c!y]8c!y]@!se-d!ue;d!ue;d!ue;d!ue<d!ue;d!ue;d!ue;d!ue8d!ue<!|BPi!|B&g!|B<!t<$eO2S5l!|Bah!|B+fQ5l!|BCj!|B[f!|B/i!|B5l!|BOf!yB;g!yB;g!yB;g!yB<g!yB;g!yB;g!yB;g!yB8g!yB>!sc-h!uJ;h!uJ;h!uJ<h!uJ;h!uJ;h!uJ;h!uJ8h!uJ:!{dPm!{d&k!{d<jp+03iO2S5m!{dal!{d+jQ5m!{dCn!{d[j!{d/m!{d5m!{dOj!y#;k!y#;k!y#<k!y#;k!y#;k!y#;k!y#8k!y#<!sa-l!u/;l!u/<l!u/;l!u/;l!u/;l!u/8l!u/8!{-O41!{-&o!{-<np+03mO2S5n!{-`40!{-+nQ5n!{-B42!{-[n!{--41!{-5n!{-On!xd;o!xd<o!xd;o!xd;o!xd;o!xd8o!xd:!s_,40!tl;40!tl:40!tl:40!tl:40!tl740!tl6!zPP5!zP%43!zP;42!xH$O2S5o!zPa4!zP'42Q5o!zPC6!zPZ42!zP/5!zP5o!zPN42!xI<3!xI;3!xI;3!xI;3!xI83!xI8!s]-4!tP;4!tP;4!tP;4!tP84!tP4!yqP9!yq&7!yq<!s'$5O2S5p!yqa8!yq+6Q5p!yqC:!yq[6!yq/9!yq5p!yqO6!x,;7!x,;7!x,;7!x,87!x,6!s[-8!t5;8!t5;8!t588!t52!y:P=!y:&;!y:<:!w2$O2S5q!y:a<!y:+:Q5q!y:C>!y:[:!y:/=!y:5q!y:O:!wj;;!wj;;!wj8;!wj4!sY-<!sr;<!sr8<!sr0!x\P!$rn%4!$rn;4>!vT$O2S5r!x\a!$rn'4>Q5r!x\C!$rnZ4!$rn-4!$rn5r!x\O>!wO;!$n874!$n80!sW0!$i?74!$i?-!w~P!$hw%4!$hw;4B!uv$O2S5s!w~a!$hw'4BQ5s!w~C!$hwZ4!$hw-4!$hw5s!w~OB!w48!$dF-g01mC!ur'g01nV!v3C!&^b3!v@%!&aQ$O!+c2%g01ojS5tp,1SQ4yO2S5uQ33O3g020J!sp&3HWF!y5%!,,z%2Q2>O1S5vO!+hy-2S5w!sH$!s8'Q!%/_75v!%#E+x!s,%yO1S5zO2O2g021Y!tE;3O!+e'-!',<$!s5'!%3A%4uO2S5{!sq&2h!sq733Q3J!se%3J!s^'lO2S5|O2S5}!sa$46!v~^Q2`!+-s&g025MS5~g0268S60!sA-!tQ&3!uR'O2S61g026PS62!zf&60Q2BQ1dg0275S63Q2`Q33g027WS64Q1D!%8,$65!+03'!vG'!sD%!t%-6O<g0281S67Q3HO1S68!v+'IO2S69g028VS6:!%-H'6;!sG&5PO2!s1'!s?$<!s4'VO2!|D+000S6=Q6:Q5!sN'>!sN'!ts$?Q!s_,5!s_3@g029G!zF,6AQ!'92$33!s7$!s_'uO2S6B!sb1Cg02:8S6D!%94'6E!vz'aO2S6F!sd&1^!w;+!to%G!si'H!s/'I!sQ'!s_$Jg02:`S6Kg02;<S6L!t0%f1O3pB0000i282Ha!~2$8S6MQ6JQ6KQ6<!#3R,8S6NQ!tj%2~O2S6OQ!t_+2~!t_+30!v1'S6!%uA%S6Q!sw'!tG$2~!tG,!tA'R!sH&!x9&0!vv-!sF$S!tI&!{H$6T!tI,4l!v&,|!tI,!%b}%S6V!tI04l!tI5W!tI0!sk,!tI'X!tI&3fO2S6Y!tI,3f!ul,g!tI,Z!s/'[!tI03f!tI5\!ul1g!tI3]!ul'!yE$^!ul-u!ul,{!tI,_!s/'`!ul1u!tI5a!ul1{!tI3b!{h$!%;>%6c!sN'GO2!{e-H!{e3df2Q64g02;`S6eg02<FS6f!zG'O2Q6FeS6gO1S6hQ6_f5Q!s3%iQ6Zf8!s3&jQ6Uf;!s3&kQ6Pf>!s3&lQ6HQ4^g02<gS6mO1g02=SS6nQ!s3&>3S6oQ1D!s3%QS6p!s3+oS6qg02?SS6r!s;'@>S6sg02@]S6tQ6tg02A=S6ug02A]S6vQ1Dg02BHS6w!#4S+xg02BkS6yQ!s<%!#4K,zO4g02CRS6{O7g02D2Q!t;&Q6!x1$|g02DTf0!vE'EFS6}g02EfS6~O2S70Q1KQ!s9$FFf0f!vQ$~O3dg02G2!tR%f1O3O4S71i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q61f0i2<7__arith!s<$<i2=8__sat269!s8$=i2>!s8'7!s8$>i2?!s8'5!s8$?i2@!s8'3!s8$@i2A!s8'1!s8$Ai2B!s8&5!t$%Bi2C!sJ'0!s8$C!sP'D!s>'2!s8$D!sz'E!s>'4!s8$E!tL'F!s>'6!s8$F!tv'G!s>'8!s8$G!uH'H!s>&7!tF%Hi2I!s8'!t|%Ii2J!s8'!tR%Ji2K4cstr!s4$KO4Q5~Q60!+CM+_Q4eO1S72!#=Z%!#=q&N!%Jk$73O2S74Q!#;K3Q63!#;,46Q72Q73!#;6%73O2O<Q68Q69Q6;Q6=Q6>Q6@Q6AQ6CQ6EQ6IQ6MQ6NQ6OQ6QQ6RQ6SQ6TQ6VQ6WQ6XQ6YQ6[Q6\Q6]Q6^Q6`Q6aQ6bQ6cQ6dQ!}4$Q!},$Q!|~$Q!|w$Q!|p'!|^$Q!|f&Q!|a&Q!|\&Q6q!{=,sQ!|H$Q6uQ!|>$Q6zQ!|%+!u>$4Q6{O7Q6|Q!w2&!x|%:!s+$;Q74f!w[%<!ws%!x9%!xW%!s+$@!s+$A!s+$B!s+$C!s8-D!sJ-E!s\-F!sn-G!t$-H!s+$I!s+$J!s+$KO4O@g02GQg02HXS75g02I4S76!~<$DO2S77Q2`g02ITQ3j!#Gh'!#B%0O6S78g02JgS79!s`%Q33Q3!}b$:O4Q75Q77!xh+78Q7:O4O2!#GI$!#Hg,p+04Kp+04HO4Q1\g02KGS7;!sF0L!%^+$!#Hy$1L!s9$!,OL0PO1S7<O1S7=!,?5$7>O2Q1TQ5CO1S7?O3!sd<hO1S7@!s\&A!s\%1_p+04IO1!#J-$!#MLOO!#ML%M!#ML;!tQ$KO2S7B!#ML`N!#ML'LQ7B!#MLBP!#MLZL!#ML-O!#ML37B!#MLE!x@2!'fo$g02L[S7C!sA0O!x[5O!wu&4w!wm&D!xK&7O1S7E!sW=1NQ3BO1S7F!s_&G!s_&>O1S7H!y+2!s\-5?O1S7I!s\&J!s\&IO1S7K!ub%!tA3PQ!z1$!z%4PQ!yk1M!ykXS!yk&Q!yk<P!vZ%2S7L!ykaR!yk+PQ7L!ykCT!yk[P!yk/!,,L47L!ykC!t<%f0Q!yV2Q!x}5R!yV'y!x?&M!wX&!#3C$!,\8$7NO1S7O!sd=1NQ5!sJ$P!sl&Q!y,&GO1S7R!s_@1}O1S7S!s_&T!tM&^O1S7U!s_@4qO1S7V!s_&W!t@&WO1S7X!s_=5`!sW&Y!t8&!%UG$5LO2S7ZO1S7[!sc=73!sc&\!t<&3O1S7]!uVA1Q4iO1S7!uI$_!sg&`!sg$p,1SO1!se@35O1S7a!s]&b!tF&PO1S7c!tFA!tC$d!s_&e!s_&SO1S7f!x8AEO1S7g!s_&h!s_&\O1S7i!wWAjO1S7j!s_&k!s_&_O1S7l!s_A{O1S7m!s_&n!s_&0Q7Z!#K<$7oO1S7p!#3E1!sg+!v;'q!s_%2@O1S7r!|11!s$,!tV3SQ7DO2Q!#6&6SQ7GO2Q!#5d3SQ7JO2Q!#5F:T!#5F9T!#5F1Q!#5FWW!#5F%U!#5F;T!tr$O2S7!#bYaV!#5F'TQ7!#bYCX!#5FZT!#5F-!,4V47s!#5FH!#5L'!w:2MO2Q!#4k6UQ7QO2Q!#4M6UQ7TO2Q!#4/6UQ7WO2Q!#3i6UQ7YO2Q!#3G6UQ7\O2Q!#316UQ!~kBUQ!~U$!~M7UQ!~7$!~/7UQ!}q$!}i7UQ!}S$!}K7UQ!}5$!|z4UQ!|l$!|dMV!v{=V!v{=V!v{=V!v{=V!v{=V!v{CV!v{=V!v{=V!v{=V!v{=V!v{:V!v{A!sm3W!#4_<W!#4_9W!#4_@X!#4_9X!#4_1U!#4_W[!#4_%Y!#4_;X!tr$O2S7t!#4_`Z!#4_'XQ7t!#4_B\!#4_ZX!#4_-!,;X47t!#4_]X!|G=Y!|G=Y!|G=Y!|G=Y!|G=Y!|GCY!|G=Y!|G=Y!|G=Y!|G=Y!|G:Y!|GQZ!v^=Z!v^=Z!v^=Z!v^=Z!v^CZ!v^=Z!v^=Z!v^=Z!v^=Z!v^:Z!v^?!sk3[!#3}<[!#3}9[!#3}@\!#3}9\!#3}1Y!#3}W!'2&%4!'2&;4\!tr$O2S7u!#3}`!'2&'4\Q7u!#3}B!'2&Z4!'2&-4!'2&47u!#3}]\!|&=]!|&=]!|&=]!|&=]!|&C]!|&=]!|&=]!|&=]!|&=]!|&:]!|&O^!vA=^!vA=^!vA=^!vAC^!vA=^!vA=^!vA=^!vA=^!vA:^!vA=!si3_!#3C<_!#3C9_!#3C@`!#3C9`!#3C1]!#3CW!'0Y%4!'0Y;4`!tr$O2S7v!#3C`!'0Y'4`Q7v!#3CB!'0YZ4!'0Y-4!'0Y47v!#3C]`!{e=a!{e=a!{e=a!{eCa!{e=a!{e=a!{e=a!{e=a!{e:a!{eMb!u|=b!u|=b!u|Cb!u|=b!u|=b!u|=b!u|=b!u|:b!u|;!sg3c!~a=c!~a:c!~aAd!~a:d!~a2a!~aX!'-v%4!'-v;4d!tr$O2S7w!~aa!'-v'4dQ7w!~aC!'-vZ4!'-v-4!'-v47w!~a^d!{H=e!{H=e!{HCe!{H=e!{H=e!{H=e!{H=e!{H:e!{HKf!u_=f!u_Cf!u_=f!u_=f!u_=f!u_=f!u_:f!u_9!se3g!~#=g!~#:g!~#Ah!~#:h!~#2e!~#X!',8%4!',8;4h!tr$O2S7x!~#a!',8'4hQ7x!~#C!',8Z4!',8-4!',847x!~#^h!{'=i!{'Ci!{'=i!{'=i!{'=i!{'=i!{':i!{'Ij!uBCj!uB=j!uB=j!uB=j!uB=j!uB:j!uB7!sc3k!}E=k!}E:k!}EAl!}E:l!}E2i!}EX!''T%4!''T;4l!tr$O2S7y!}Ea!''T'4lQ7y!}EB5!''TZ4!''T-4!''T47y!}E^l!zfCm!zf=m!zf=m!zf=m!zf=m!zf:m!zfGn!tw=n!tw=n!tw=n!tw=n!tw:n!tw5!sa3o!|]=o!|]:o!|]@50!|]950!|]2m!|]W5!'%l%5!'%l;50!tr$O2S7z!|]`52!|]'50Q7z!|]C!'%lZ5!'%l-5!'%l47z!|]]50!zC<51!zC<51!zC<51!zC<51!zC951!zCD52!tZ=2!tZ=2!tZ=2!tZ:2!tZ3!s_33!{u<53!{u953!{uA4!{u:4!{u1!&j$$!{uT!'$$%5!'$$;54!tr$O2S7{!{ua!'$$'54Q7{!{uC!'$$Z5!'$$-5!'$$47{!{u^4!y~=5!y~=5!y~=5!y~:5!y~C6!t==6!t==6!t=:6!t=1!s]37!{;=7!{;:7!{;A8!{;:8!{;25!{;X;!{;&9!{;<!zE$7O2S7|!{;a:!{;+8Q7|!{;C<!{;[8!{;/;!{;5|!{;^8!ya=9!ya=9!ya:9!yaA:!sx=:!sx::!sx/!s[3;!zY=;!zY:;!zYA<!zY:<!zY29!zYX?!zY&=!zY<<!tr$O2S7}!zYa>!zY+<Q7}!zYC@!zY[<!zY/?!zY5}!zY^<!yD==!yD:=!yD?>!s[:>!s[,!sY3?!yw=?!yw:?!ywA@!yw:@!yw2=!ywXC!yw&A!yw<@!tr$O2S7~!ywaB!yw+@Q7~!ywCD!yw[@!yw/C!yw5~!yw^@!y#:A!y#=B!y#=B!y#:B!y#AC!sx=C!sx:C!sx/!s[3D!yw:D!yw2A!ywXG!yw&E!yw<D!tp$O2S8!+Z1`5F!yw+DQ80!ywCH!yw[D!yw/G!yw480!ywI!yq2E!xD=F!xD:F!xD?G!s[:G!s[,!sY3H!xw:H!xw2E!xwXK!xw&I!xw<H!tn$O2S81!xwaJ!xw+HQ81!xwCL!xw[H!xw/K!xw51!xwXI!x#:J!x#=K!x#:K!x#2H!x#,!sg1L!sg:L!sg2!$g~%!xfP!$g|%5!$g|;5!tz%O2S8!+aU`5!$g|'5LQ82!xfC!$g|Z5!$g|-5!$g|48!+aUF!w+/N!wD:O!wD2L!wD&3kQ!+j?Y5T!wS&R!wS<Q!v9$O2S8!+b9`5S!wS+QQ83!wSCU!wS[Q!wS/T!wS5!+b9G!+is[5X!vo&V!vo<U!tg$O2S8!+b9`5W!vo+UQ8!+b9B5Y!vo[U!vo/X!vo5!+b9G!+is[5\!vo&Z!vo<Y!tg$O2S8!+b9`5[!vo+YQ85!voC]!vo[Y!vo/\!vo5!+b9G!+is[5`!vo&^!vo<]!tg$O2S8!+b9`5_!vo+]Q8!+b9B5a!vo[]!vo/`!vo5!+b9G!+is[5d!vo&b!vo<a!tg$O2S8!+b9`5c!vo+aQ8!+b9B5e!vo[a!vo/d!vo5!+b9G!+is[5h!vo&f!vo<e!tg$O2S88!voag!vo+eQ88!voCi!vo[e!vo/h!vo58!voG!+is[5l!vo&j!vo<i!tg$O2S89!voak!vo+iQ89!voCm!vo[i!vo/l!vo59!voGvQ3wg02M!'|W/fA!#Gv%!%Gm$!s?&O2S8:!s:$;Q3gO!%N^$OE!#Bg%kO1Q2<!w$%1W!s8&O2S8;!sN%gS8<Q1d!sT-8;O2Q1]Q8;!s;,!sR$PKS8=!sO2O3Q!s:+l!t9+k!t9&!-V=$2Q6}Q!t4/m!sO+l!sO&m!tb%>!tH&>!sO,!#NxP64!ye%62!ye36}Q1=g02PhS8?Q1^!s7$Df3!t8%61!ta'60!ta%61!ta%@n010!s#$20000S8AO2Q1!/S41!'UG,!s%&!'ZY&!/Rb-!s$1S8B!$yc$8C!sv7!sj'!/S>2!sZ&D!te1!{}^63!{}'61Q8A!{}B65!{}Z61!{}-64!{}5A!{}D1!yX,n!yX+m!yX&n!wu%E!zh$QES8FQ1^!sT&o!y]$8<Q1]!s;3!sx+oO!/`6$Q!y4%!sJ-O3!s:/60!s^$!{8&!sv,!yF%!sv+!yg$!%Rr$!z|N8!z|&6!x<$S8G!{#3f3Q8CQ!xl<S8H!xoV7!xo+5!u3&5O!#W0B69!xvFS8I!xy8!tx$J!x|,8f!x&$K!y#0!tX,1S8L!y1/S8M!y49!wT-2!#4b%QgS8Ng02RHS8Og02SPS8P!u9&4g02TVS8Q!w9$g02UZS8RQ1DQ4\Q1Dp,1S!s0%Q2@!s9'!,B|%!s=%!t9%3O1!s6'W!s62!#7a&!sc%+062Q4^Q1D!{Q$!s$-g02V7S8S!s0$W>S8Tg02XAS8UO4S8VO3S8Wg02YES8Xg02ZMS8Yg02ZmS8Zg02[_Q5Xg02\gQ4lg02]og02_7S8[g02`?S8\!'yg6!s%d72O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yQ!ua%!s4%z!~q%{Q8[Q!sA%8w!s9%|!y]%}O2S8~!s?$vO1S90O4S9!wt$!yB$aGS92!sD$tO1S93Q4}Q4eQ!vt$bOS94!t#$\Q!tc$95g02cWS96Q5!z;$S97!%^o$98Q96!%A<$99O2S9:O4S9;!t5%Q92Q98Q5!%HS+96Q33O1O4S9<!sJ&8XQ!x^$d_!sD'!sL/=!sL,6~g02eQS9>Q90Q96!%:[$9?O4S9@Q4^Q8OO1O3S9AO3S9BO3S9CO3S9Dg02fCS9E!{S$<Q!,rB,!|[%2!s9/!{N,!ve$9F!{R$]!{u&4O1Q5tf0!%f}%5XO2S9GO2S9HO2i2L1z!}i$LQ!t<%!sd5f0!~4&L!%P{6!%Pu-!%Q/$!%P{-!%Po-!%Q/-:!%7g'9!%bd&7Z!%[}-7oO!%[}09J!%QY:f6!%[@$9KQ6Uf9!s3&LQ6Zf<!s3&MQ6Pf@!s3&NQ6H!uZ$!s%'!%R%1g02faS9O!v+$O!%Z}$g?S9PQ1Df!u%$Qf2!%RN&O4S9Rf1Q!sD%3O2S9SO4S9TQ!%\E+g]S9U!%Rl8!%S'=g02hAS9V!ts$!t#$WQ6yg02hdS9X!tk$!sB%!/s0%2S9Y!s9'7O2S9ZO3S9[!%Sa&2TQ6t!%TFB9Wg02iGS9\Q!t1$g02inS9]!t<-2!t<+^Q9YO3Q!sD&^Q9ZO3O3!t>&S9_O8!%T~:i2M4__x1!yl$Mi2N4__x!yz%Ni2O4__x3!s4$Oi2P4__x4!s4$P!w|01df0Q2<f2!w<%`O2Q1]f1!|=%!s<%!s/%4!#:D%9a!#;^,M!s+$N!s+$O!s+$Pf!#E@&I!|t%H!|o-_!s>&fJO!%]t$<!%Uy,G!%VK,!%V]$!%W/wi2Q!%\l&!%_6$Q!s+$KQ5tQ9FQ9GO2g02jQS9b!s6%!}el9IQ9J!%h5%!#3F$c!%h5+5XO!%h5&9G!}k'S9d!s/'e!%h5/5X!%h539f!%h5/!sk,!w]$8S9g!%]3>9dQ9LQ6UQ9MQ6Zf?!~C&hQ6PfC!s3&i!~P0!%]P2!~H&!}w$!y>$jf1Q!}|%k!%]e'!}w9g02k4S9l!~;T!|D'Y!%gF&^O2S9mO3S9nQ9\Q9^!|V+o!soB^!sV$!su2YO2S9pO3S9q!so&O7S9r!~d+!u%W6xQ!~v'!t>'WQ9^O3S9s!s7-YO3O3S9t!%`b'!u4@t!#5&$kXS9u!t3$!u6%aO2S9vQ1<O3S9w!u9+!#3Y<!#3Q$!#3I$!#3A$S9xQ!#33+!0+0%f2!w1$f1O2S9y!#37$!s<%!vP$z!#3/${!#U'+!#3T$1!y/%|!s2%3!sL%}!{^%9}!zq$!zs0!#3d/S9~!#3a'L!#3a$K!#=e/AO4S:!%cf-Q!~[-!#3c-!%cl~B212Qi2R!#3i&!%jk$Ri2S!s8'!#5O$S!s+$KO3O6g02l;S:1Q4lQ9FO2g02mCS:2!s6%!#4+r!~a:9K!~[$LQ6Z!~a$PQ!#=w$!%hn`x!%hn+4l!%hnD!#5U$4lO2!%hv/!#8m~!#8m3!s+$!#8a%S:3!wE7!%}/$<Q4!02>$!#=^$:4O2S:5!#7w+:4!#7w'!#Da$!sH%6!#8&':7!s/'8!#8&/:4!#8&3:9!#8&/!sk,!#8&%::!y'~!y'59iQ:7Q!#8X<!#8>BQ!#6A`g02nQQ1DQ!#5B$9vQ10Q2|O1O3S:;O2Q9\Q!#67NQ:;!#5qX:<!u{,!#5D&g02o4!,n6+!te$2S:=O1Q!#5A,:=!#5A?:>Q!#4x5!{n~!{n@R!s+$!#4`&4O6!u]&QS:?Q8VQ90O2S:@Q!s4%8~O2O2eQ!#W6+!sJ$1O4eQ8NQ8OQ8WQ9;Q9Cg030US:A!sN+!';&&Q58p+02N!#Mb%58!w&$K!s2%f0!|'$12LS:B!%wk%58O2S:CQ5tQ58!wC'`Q4yQ2B!%y1$:DO2S:EO2S:FO2S:GQ9bQ58Q:Fg031cS:HQ5!&2U$S:I!-Gr&DQ4yQ33O3S:JO1S:K!tS'3Q1U!t/&50!s_,LO2!tQ$!s6'MO2!+TS&S:Ng032DS:O!sF,P!#5H&!s4$Q!#;u+:M!y@%:M!sB$!#39+Rg032kS:S!sk,TQ1d!tv&2S:U!sk$!s7$!sk%]Q:M!sB$!sk,Vg033RS:W!sk,XQ:J!uS&:L!ui$!sS'Yg0348S:Z!sS,[!sS-MQ5!sS-\Q:L!s=&1DQ:Hp!&6[':]Q!v]'!s;$!v^-!sK-^O2Q5u!vT/_Q:O!sG-`Q!vE%6BQ1dQ5u!v=2aQ:S!sT-bQ!v-/5!,xg$Q!&?V$!s\-cQ:W!s\-d!uU-^!v&0eQ:Z!sO-f!sO,5up,1S!sP,gQ:^!s>%Q1Df5Q64Q6eQ!&0m$!u%%Q:QeS:hO1S:i!xg+f!|X$j!#NS$!sN%S:kf=Q!sO%l!sO,!{W$mQ1df8!sO+nQ5~!yZ,1Uf:Q57O2S:oO2S:p!yg$oQ!{f%qO2S:rQ1\Q!s?+!|E/!uW%sO2S:tO2S:uO2S:vg034^S:wQ:pQ:q!s+$ug035G!s1$pQ64p-0Q:pO2O3Q62!#5s&dQ1Df!#:i$5!s4%Q1Dg035mS:xQ1df1f0O2O1i2T1y!sM$T!sS%S:y!u$$o!~E&:oO2Q:FQ:tg036KS:zQ1D!s%32z!t=0!s182!s_'!s~$g0371S:{!tg+7TS:|Q2z!tg&4O2i2U1m!sc$Ui2V1n!s1$V!vN$a!&A/&aO2Q:EQ:sQ!tf81`!tfE!sJ$!tf+Q!ta'Q:|Q1`!t\,!tW%!tR&!wt$!sW&!w}%}Q:DQ4yg0388S:~!#iY%!v<&BQ2B!v4;:!sm&2Bf0O1!t6&5S;0Q4eQ4yQ:}O<OBOBO<O6S;1!#AR&!#]@F!#?H-DQ1aQ!ys$;2!#Af,s!#Af':t!#]L1;3!#AX0s!#AX3;4!#AX0t!#AX1;5p-0!s%/!wh64\Q6mg038]S;6g039IS;7!y$%:2S;8!s1&[!s-%;<!#D%&;9g03;ZS;!w-$8^O2S;;O3S;<Q!sf$Q!s?%72O2S;=!s:04eO2S;>Q!t'$Q;9!s='cO2S;?O3S;@!#ji$S;Ag03<CS;BQ!tc'<oS;C!s1%=XS;!u:%yO2S;E!sn&2`O2S;FO3S;G!tF08_O2S;H!tZ1dO2S;I!s:02!s:$JQ!t6$Q!s~,!&Jn&S;KO3S;LO3S;MO3S;N!#lf$3>AS;OO!uh$P!vw%Q!u0'!tQ']O2S;Q!s:'!uw+>O3S;R!th1aO2S;SQ;GO3S;TO3O3Q;OO2S;U!t&4=!sw4IO3S;VQ!s^0W!s^'6!sU4QO3S;X!s='>!s/'I!wj4bO2S;YO3S;Z!wj'[!tW-!w7+;!s/'?Q!vB%\!tW+O2S;]!tY']!uB=V!si-!v6/!xM$^!v6&_O3S;`!t&+!st4!w1+R!uJ-!s[$a!s[4P!#IK&O3S;bO!#r4/!#[82!s+-!#P+%f6!s623!#[^%6O2S;cO4O4!sI+!s_4Q!sC$!#g>'O4f1!t+:!s<12!t2&5O2S;d!sk3O4!#KZC!#]193>mS;e!#[-U!#RU$!}F$fg03?QS;gQ6x!#K1&6S;h!#guI!#gY$hO2S;iQ;g!#[l$g03@8S;j!x8$f!sK&3BO2S;kO3!s6&4jO2S;l!#gv'O8S;m!#N:+!v$:!#]l\!tC$7^O2S;n!#N?G;nQ6yQ;f!#_E+;o!tnD!s=9!vmL]!tG$i!wh&5!}<$pO3S;q!v{+Q!vv,WO3Q;n!v`0r!tpBg03@[S;s!veU!#a6%!#nV-ZO2S;t!t{&3!x>$uO3S;vQ!s-%wQ9\Q;i!#RMH!uq137O2S;xO3S;y!sl$v!wM-z!wMC!xFAlQ!{T/S;{!suC!vM:!zK]!v2+S;|!t{B!ut$!x}&!v2$}!v#-~!tR:g03A?S<0!sB7f8O6S<1!tEG!#Wk-3eO1O3S<!#^h&S<3O7!#s|,!vYh!u$:9O6S<4!u$B!z'%!v<'S<5O7!t5R:O6S<6!t5G!u|-7!u|G!y@X!&Um'2!s%O1!s%Q!&hD$!s$_S<8O2S<9!}\0S<:!w+;;O6S<;!vR\;|!t#;<O6S<<!t#/!#8{\!#oR&;}O3S<=!uL+>!sdA<=Q6yQ!#o5,S<?O8!s$3!#`U4S<!#^I$!#`X5!s+$Pi2W4__x5!s4$Wi2X4__x6!s4$Xi2Y4__p!#|Z$Yi2Z4__p!#M7$Zi2[4__p!#]+$[i2\4__p!#|Z$\i2]4__p!sz%]!#KJD:Jg03AcS<!0|n&<B!#Va$f!#\b+f6O!#|}$!#Vm%!#Ul+5O2S<CQ1df5!#Ve&!sf'Q1Uf5Q5!$-r&!sn$3O2S<Df7!sq,g03B@S<E!#rE$Q2<f4!#9j$<F!s-$f5!#Y:$!ss$37O2Q<F!t5$!tr%7Q33O3Q<E!ta,7!sW+7!#9f$<GQ57!sZ%\f;Q1]Q<G!$Ho%O2!sa%f=!tN,7!tF$!tS&H!sa->!sa$H!sa,!tA%<8Q2<f8!sW$O2f@!s?+33f:O2S<IfB!s:-Q1Uf9!#8C$<J!#Q7$<J!#t82!s+S!$%N7!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]S<Kf0Q39Q3h!ts$dQ3mO2S<L!u%&!s4%M!sB%p,1SO2S<Nf?fEf>!$?9+FfDf<fKp+028p+02<p+04=p+04Ap+04Ep+04aO!#gJ$!#h4$!#gh^KO4i2^2H!#i+$^i2_2H!#u@$_i2`2r!s>%`i2a2q!s2%ai2b2H!&a3$bi2c2H!&cI$ci2d2H!&ac$d!sh'e2H!#vH$ei2f1!&`v$fi2g1q!s1$gi2h2H!$'U$hi2i2H!&aO$ii2j2H!~d%j!th'k1!#i_$kO3O6O8Q1yQ6n!0[4$<OQ<O!y2$KQ1?Q<OO1S<Pg03BZS<Q!$Ia&Q1TQ1UQ:?Q!$AZ$7Q!$AUU4!$AU14!$AU=3!$AU8Q8SO3Q8TQ8UO4S<RQ93O2Q4}O2O1Q4eO4g03CZS<SQ<Of0O2S<T!$n]%Dg03D<S<Uf0O1Q:?Q<RQ9:O2O3O2i2l2bspB012l!#l65;!#l60<Q9Bg03E9S<V!sN'!uy$37Q53p+03D!#z`~!#z`D!#6e%!#tR3PQ1Df1O2S<W!#P$C!#;%\W!#:s'X!#<@:3O6S<YO7S<Z!#<C'<X!#t6GYS<[!#9=&\Q:j!uF%!#5D&!s3$]!#4C3YS<^f0Q39p,1Sp+04[O!|G%!#|[~!#|[E!$$w~!$$w~!$$w+;!#L\&!$$oA37!$$o~!$$oO<_!$$o;1NQ5@O1S<`O2S<a!#f#+<`!$$g1!sH%b!#f21<c!#f2/<`!#f23<d!#f2/!sh0!sF$e!xpq!#BV2!$9x8!#\>&1!#\N4!#\d$j!$EM/<f!#\KF!#N`g4O6S<g!#V?GWQ;xO3S<h!#Nn/!#NkS5O6S<i!#H]Ah!#Nk/!#Nh]!#L=<6O6S<j!$GeJ!t`%!#S^-5@O1!#Z`,!$'kMY!#IY$!#IQ$S<k!yZ3!#F-$!#Fa&0!#Fa%l!#E~,3Q1]Q<l!#E~8!#FW$O2S<m!#H%,2!#H%%b!#EZ3!#E00!#Dp/S<nf0Q3hQ<NQ34p,!&uL$Sp+044p+04<O!#B>$!#Crd!$+\M!#7{~!#7{E!~C6!#>,-!$D_VW!#Qq0pO3S<o!#=|'p!zXBoQ6yQ<h!}F,!zF@!yz$\Q1]f0!yt%5!yA$qO2S<rQ1dQ<qQ<l!#Kq%12Mf0p,1SO!sv%!#9Q~!#9QGsO:Q1yQ!#Gz-<PQ!#Gm6<RQ98O2!|C%!0Gd'O4Q!#F/+Q!#F&0!$[,%2O!$cq&!#F%6<!#F%0=Q9AQ65!$'a&!$4%$!so'S<tQ<tO3!sk4=!sk1!$[u'f0Q1]!sl'?O2Q:@!tQ6@O4eg03FNS<u!si%O2O6!s$'g03FoS<v!sY/!$^=%1Q9DO3S<wO4S<xeQ<xg03H6S<y!sm$!t4'5Q<RO3!s['@!s/'!$^:&!$^i'!$_>+1!$^-+!s$'S<zf0O4Q!tW+5Q<RQ<zO4S<{eQ<{g03IDS<|!vY$!%:9%68Q7MO2S<}!&f9668Q7QO2S<~Q7RO3S=0!sG6TO2S=1Q7UO3S=2!sG6WO2S=3Q7XO3S=4!sG6YO2S=5Q7[O3S=6!sG6\O2S=7Q7]O3S=8!sG6`O2S=9!%xL,S=:!sM6bO2S=;Q7cO3S=<!sG6eO2S==Q7fO3S=>!sG6hO2S=?Q7iO3S=@!sG6kO2S=AQ7lO3S=B!sG6nO2S=CQ7pO3S=D!sG6qO2S=EQ7rO3S=F!sG6DO2S=GQ7EO3S=H!sG6GO2S=IQ7HO3S=J!sG6JO2S=KQ7KO3S=L!sG6>O2S=MQ7?O3S=N!sG6AO2S=OQ8LO3S=P!sG5!&s8%Q!$ww$=QO2S=R!#31%!$eC4!1Xk%!1XV%S=S!sw52FO2S=T!si'!$OW,4!s\'UQ6KO2S=VO2S=!z3$XO2S=!yt$ZO2S=[O2S=!yb$]O2S=^O2S=_O2S=!yU$aO2S=!y8$cO2S=dO2S=!x~$fO2S=gO2p+01TQ<|Q=0Q=gp+01P!s4$2Q=fp+01L!s4$4Q=ep+01H!s4$6Q=dp+01D!s4$8Q=cp+01@!s4$:Q=bf{!s1$<Q=afw!s1$>Q=`fs!s1$@Q=_fo!s1$BQ=^fk!s1$DQ=]fg!s1$FQ=\ff!s1$HQ=[fb!s1$JQ=Zf^!s1$LQ=Yf]!s1$NQ=XfY!s1$PQ=WfX!s1$SQ=Vp+05!t4%UQ6Kp+05nQ1R!#|]$!s$E!wq,<}Q1T!#YF+8!#YFV5!#YF15!#YF=4!#YFF=hQ96Q7NO1S=i!1_N&!u$+~!u$&=hQ8[Q95Q96Q5FO1O2S=j!sT3=1!sT,9?!sD43!sr14!sx-O!sx%k!${z$99O2S=l!sg45!t[7L!sa%m!sT47!t[-7!sD49!sD-5!sD4;!sD,=k!sD4=!tV7R!tV%n!sT4?!sT7[!sT%o!sT4A!sT7^!sT%p!sT4C!u<-4Q=m!$`h$=q!sO4E!sO-3!sD4G!sD-9!sD4I!ta7!,b[$=r!sT4K!xT3=j!xD/s!sW4M!t,7B!t,%t!sT4O!ty-0!sD4R!sr08|Q96Q1Y!sr%u!sT4T!sT-{!sD&6KO2!s$IS=veQ=veg03I_S=wQ=h!~4%4\Q76!#b[$JgS=xO2S=yQ!'Ax$=xQ4yQ=iO4Q4\Q!s=/7PQ=j!s=6SQ9?!s=6VQ=l!s=55`Q=m!sT63Q97!s=6_Q95!s=6aQ=k!s=6dQ=n!s=6gQ=o!s=6jQ=p!s=6mQ=q!s=51aQ93!s=54wQ99!sk6FQ=r!s=6IQ=s!s=6=Q=t!s=6@Q90!tX6QQ=u!s=6[Q8{O4Q4^Q=!&<4$!s$HS=zO3S={eQ={Q<!%P6$4Q1!0yr$!#|}S!s%~!s%&5yO1S=|!#}?D!s$_S=}O1S=~O2S>0O2S>!%3&$!$iz'@O2S>2Q1dQ2@Q!sM%3O2S>!#<8$\Q3a!v`$!/LX,gO1S>5O2S>6O2S>7!sv0!#;~$6!~c$>8Q!%6a'6!'Qc%1!ul$O1S>9O2S>:O2S>;!sh1W!sh-!%?o$W!sh-=|O1S>=O2S>>O2S>!1Z`$\Q8:!sQ$!#=,&!u@%!uS$!/s;/!#=\$2S>BQ1d!s3$Q!ss%CO2S>D!#C:$>EO2S>FO2S>GO2S>HO2S>IO2Q<|Q34Q>0!#W$~!#W$E<[Q!#k51^!#k5~!#k5LS>J!#qO~!#qO[!#qE[<Y!#aLR2}O1O3S>K!#Z]&>LO7S>M!$>EIW!$n[+!{%%N!sn+O!#quI>P!#qu'!%<W$<l!/~3$>QO2S>RQ1df!|/%!#q}5>Sf0Q34!yn~!ynWO4Q<|Q>4Q>I!s/$2Q>3!z#~!z#~!z#;!$9q@u!#xF/Q<YO7S>T!yiI!$}q/W!yr&2?O2S>UO3S>V!#i8'!ytIW!#xk+1]Q3jf0!$|b%>X!#9J&<f1!t0&Y!y{9Zf0Q31!#gu$+04b!#x{~!#x{~!#x{n!#4i~!#4i6!#hC$!#4V'O7S>[!yhI>VQ6yQ!#4H'!yOK\!#4E0f0!0-,&>]Q1dQ>Y!#4B;^!#dF$3j!yH$O2S>_!yR~!yRX!#4P%7Q>HQ<|Q3aQ>6!#>d~!#>dNc!+'+'+04C!|z~!|z~!|z~!|z~!|z1!$R>%b!%,J'!%BYL!#>T+>5!se,!}/J`!}/5bO2O2!#>G$>5!}'9af0Q3a!yQ~!yQ[!|y&;Q>G!s/$8Q>:!#>K~!#>K~!#>KU9m!$7k0>b!#>N%c!$7PT>d!#=c/1^f0O2S>e!#=f$fQ!$7P7>g!#75$!#O?$LO1Q!2A?$!s5'p+06DO3S>!'~`%!x6-!#3o~!#3o~!#3o^!$Mi2!$ix2^!s/'KQ;FO3S>iO3S>j!$ip%!$ig'>k!$iY8Sf4!$2W+!$2~<Q!sM/S>lO4O4S>m!z_C!#4EE!#E0%ZQ9YO3S>!$e8'!$Xgv!$_%$!%5\&S>oQ<jO7S>p!$2;Z!$2887O6S>q!usBZ!}=$q!#7q^9!#7q'S>rO8O8S>s!%7RN!s+$P!~&%!s+$Z!$Tq6!%Rj'!~3$t!$Q2-4O2S>uf5O2S>vQ1\f7Q1]f4Q1Uf3!2Kx'Q1df3!t{$S>w!$<</>x!$PlE!$2n%!#3:%U!%Fk+Q1^O2p+0!#Yi$y!#Wt+6K!sK/!#3]&fMp+04^p+06AO!v7%!#:#~!#:#L?Q>F!s/$<Q>>!$3b~!$3bd!~CV6z!#Q20!#9ZLS>!%,H$!+K<'f0O2!#9I1S>{!%Ln2CO!$S,$!#9-~!#9-~!#9-w!#9'2!%%0$!sD%aO2S>|Q;^O3Q>i!${z'!#90+}!$D{RSf3!#8{-~O!$zHF!#6`9!$C/A9Y!#G@+5zO2S?0!#5i&?1!#9<D!#8HD!tLA!%W@'pO3Q6y!$v`%9v!#:k$?2!{\3!#8&L=!#8&+?3!$f|:!s+$!#8#:!#7y%S?4!#7|3!$CG$f1!vQ&5O2S?6!#7}+3O2S?7f!s=$8Q1dQ9z!0_5$!s@%9!#7z'=!$b-9!#7t6!#7n%S?:!$a>$5w!#pf$!+WM+!}|-28!#7S'BO!$_5$!#7S~!#7SLAQ>EQ<|Q8:Q>@!#JT~!#JT~!#JTU!$Uc$!#ay0!#JNT?;!#JN,d!%Cb%f1!#7}3!#JH%?<f0Q3<!$56-4Z!#V~~!#V~~!#V~q!#J5BS!s/'JQ>iO3S?=!#8$4?>!%4eE3!%4+$!#JD1j!#7x\j!#6RI?2O3!$T41!#HuY;|Q>q!sdE!teGZQ9pO3S??Q6yQ!#8-'S?@!t'`!#A[%Z!su+A!su+>O!$xK<!s+$!#INGS?B!#IQ6\f!0rv%f0!#8/%!&<r$!$U,$Q1\Q>uf6O2S?CQ1dQ1Uf4!%iD$?DQ!#8U$!#B{+5O2S?EQ1df4!#e_0!#8mH!#Ic/S?F!#8s$8:!#8s$!#IE+!#8}+!~s&fQ!#8y+!#D-$!v6%!#8~~!#8~LDQ6K!s/$BQ>C!#8~~!#8~K!#38=>j!#3&3!#V3:2!#V3=4Q!#Uv%?G!#Uv`!#]@$!%t]'?H!}xa^!#Vm,WQ9ZO3S?I!#VmI!#DWD!}j-<XO8S?J!}m`!}a3]!+if$2S?KQ1df2Q2<!%s5&Q1\Q<C!}^%LQ?EQ>u!}3Y!$+A'!#SF6p+06KfI!#SM,C!#SM~!#SML!#<y~!#<yJ!|jCCQ1DQ>|Q;SO3Q!#<y5!|u+!#_9D!#<E<!#L_F!sd:>o!#;hG!tJ;!#LGD9\Q??!#=^K!#<=,!#Lk&!#]naB012[S?M!%3m9\f4Q?5O2Q?CQ1\f8Q1]f2Q?D!#]V%!%29$!3';$`Q1a!&1n$!#;2$!#Ls;!#;2I!s+$[S?Nf0Q>y!#M0-!#;;4!}:$!#M50A!#M:$;!v&$!#;:~!#;:H!$S02!$;B-g03KoS?O!$Rp%9!$RpV6!$Rp16!$Rp=5!$RpF?PQ8sO2S?Q!xX%?QQ=~!#6T&!$>S'?OQ?PQ8tO2S?R!sO&R!sO>uO2S?S!sO&S!#vs$!sO8vO2S?T!sO&T!#fQ$!sO8wO2S?U!sO&U!#Uv$!sO8xO2S?V!sO&V!tr>zO2S?W!sO&W!sx'!$M%2S?XeQ?Xeg03M3S?YQ?PQ!$Lb$2:Q1DO2S?ZQ79!%d~%8sQ=~O4S?[Q4\Q!s@0t!s@&\!s@4uQ>5O4S?]!s@4vQ>9O4S?^!s@4wQ>=O4S?_!s@4x!t6&`!s@4z!sZ&aQ4^Q?ZO1S?!%Zd1S?cO2S?deQ?dQ1RQ6KeQ6KeS?eg03N<S?f!zz&:!zzW7!zz27!zz>6!zzHgQ?bO2S?heQ?hQ<|g03OES?i!&S~&!t|&;!t|W8!t|28!t|>7!t|HjQ79g03PMS?kQ6}g03QSS?lQ!&MD$5RO3S?mQ8YO4S?nO4S?oQ1\Q!uD-!sh$Q!sc$Q?l!&Lz%!$IL%!/<s$?pO3S?q!sk&rO4S?s!skB5Q52!$N\,1Q4q!$L&'?tO3S?u!su&vO4S?w!su?uQ6!z:$xO4S?y!$IC$?!|v${!$I4$!}7%4~O2S?|!#o7%2@Q5RO2Q9GO2S?}!#\C~!#\C}!$>MQ]Q!$7o%!%aG$}O2O3S?~!#>`&!#\=H@!#=_&!$>9'1UQ>Y!su%!$,k6@1!$>70d!#\;~!#\;~!#\;?9cQ9eQ9fQ!&EtNQ9h!xs$i!xs`!$=XI!xm25RO!#[2%!%Qw+!xpJ2!xp']!|\&>Y!|\,!xp73f0Q!$=U,g!xp0Q!wn-!xv/!xR%!xv~!xv$!&2q1!#=G+!%#7$?jQ93O2S@4!{G&!uh&@4!uh,O2eg03RYS@5Q?jQ?mO2eQ6}p-0g03S^S@6!#4Y&nO3S@7g03T;S@8!#4},g03U?S@9!sO0:O4Q!sy%@:O2!&gx,101eQ?oeQ<|Q?sQ?{!#5<+58O2S@;!tt&55Q?p!#5<&@!,+J'!{S%!{_%!#XY~!#XY:!%;58!#d662Q9jO4!#XG1!s2+!#NtC!#aLV!$-,$q!#WII!#6uF!$V#,!&Z:&1O3S@=O!#}55O8!#eF\<g!ss/>!%9UPS@>!#N`,!{i&f1!%2H$@?O2S@@!&_u'f!s;$A!#N5-Q1\Q@Af!|;$B!sg,!%0Z%!%95AS@C!#XV+55fDp+04`!&YQ~!&YQ@!s+$!#8w&!&<@$54O2S@D!&<@+54!&<@$@EO1S@F!s<'!%^\&54Q55!&<5'!sd%G!&8_,@HQ!&<0$!sA%IQ6G!#4'+@G!#JA$@!,AB$!v]'S@JQ!&;x$!s[%KQ1d!tV&2S@!%%|$!s7$!sf%]Q@G!&8p0@MQ!&;s$!sf%NQ@E!u-'5!&8o-@OQ!&;n$!sN%P!sN,@G!&;n-@QQ55!s=&1DQ:]Q:_Q:`Q:aQ:bQ:cQ:dQ:eQ:fQ!&9?0Q:iQ:kf=!&9E/!u`%Q6GeS@RO1S@SQ1\Q!&8j&!tX%TO2S@U!#4w&!#4k-!#4eF!#=:8!$'>B!$=C'!&&U'JO3!$=W,GO3S@VO3!#fFI!#rG2jO4f3!sC;S!sC$!$'^+@W!#5YQ!$<`\l!#g%&@XQ<i!#]>E!s=9!&$@V@=Q!&$01@Y!#@sH!%|$4@=Q9WO3S@ZQ!&#e0@[!#_`Z!#vKA!%vL$!$g3+@\!$,cK!#w,&!#C%$?p!#C%3S@]!$,n_@^!{T3@BQ@EQ!%lT'@_!~G&1Uf3!%kl-54!#8C$`!%l_1f6!#?S$f!%VM$!$Z~%!s:+!#?f'!#`7K!#t=&@af0!$wr$f!,Ox%@bfGp,1SfHf>!#j1$h!$,~/!#8SjK!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!sJ-e!s+$!,M/$g!s+$!$Lz$i!s+$j!sz-k!#E>88O2S@c!%No'!#E>$c!v`,O2e!#D>%?q!#E9'Q!#E4+rO3S@dQ!#E//Q!#E&+!sE$e!#E&+e!#E&5s!#E&$wQ?zQ<|Q6?!tU%p,1SQ?t!#Dx'f!#S6~!#S6}!%c_,!#5XE!%Md+@g!#M1Jh!tj&<\Q@@!#Ly6i!$wi/`!$wi~!$wiM@j!#Rm~!#Rm~!#Rm4M!#6jXtO2S@k!#6m3l!xhKm!#Rs&R!#5R%1!|@/n!xz7o!$vu/cO3S@!,Y<$!#Rw~!#Rwm5O2S@q!#J@%r!#4b+q!up,O2S@s!#4e'u!#4e6vO3S@t!#4e;!sE$u!#4e+u!#4e5w!#4e$y!$'~%1\Q6?Q@fO2S@v!u/&52!xQ&wQ!,^'%3U\S@x!tC+7]Q4aO4Q6~O3S@yO2!{x~!{xXQ!$>vn<XQ>L!#CZ-!sM9@gQ@l!#[_DS@!$O\$\Q:jQ>Q!#oa$@@Q@n!#[V0S@{!%[`$!{V%!$OZ-!{S~!{SSQ<|Q@wQ@y!$U-~!$U-E!x[3!#Ik%!x`+!#E[@pQ9\Q@k!#Vb&!x-:Q@w!%r_~!%r_M@|g03V\S@}!}I+53Q4aQ!#::~!#::~!#::c<o!&=l&qO2S@~O3SA0!#f/VA1!#::1Q@?!s{$!#f/:A2Q!#:$~!#:$^Q5~g03WkSA!,iG+4aO!$@d-!vN%A!,i|,A3Q2BQ1]g03XE!s]+1!,i~+4aQ1q!&d,&!sd$5!,j%8!~]~!~]p!$Es$@~!~]CA4!~]~!~]OA6O4SA7Q1=!#=G&3g03XgSA8Q1<f0O2SA!$Wj$QA9Q1UQ5!xB$4aO1SA:O2SA;O2O2SA<p+05Ff1g03Y!&t7&53Q!sm%1O2SA=O2SA>!sp$=QA;O2SA?!#:Q$!s<+!t-%1q!$&m%A@Q:wQA>QA?!sJ4!&hO,qO1SAAO2SABO2Q:xQA>O1!&mU=:y!tP$=!z7&A=O2QA;QAB!&k>9U!&k>EU!sS&!&k>5U!&k>953Q5!,rc&53O2QA:QAAQ!&k6M;0!|P&A5O<!&jt$f0O4QA@!$j9~!$j9H!#n-<j!#_/-SAC!#_2v<o!$G5/!#8EA^Q6yQA!$d;&!#B}D!stAW!tIT!%x^,!#\PH!y5'!|t$<q!'a'$df1Q1UQ<q!#6I%!$=#%\Q1]!';?$!$G2$1Uf1Q37!|q%!#[X4f0!}j&HO2p,1SfF!#S2~!#S2Li2m3Hx!#63$mSAEO2i2n2Hx!v/$!&vM$5O8!$<5&@s!s+$!#K;%Q!#K6,1TQ@rO1g03Z8Q2<Q?tQ52O2O1SAF!#KM%!#[9%!#M//?uO4!#MZ4xO3SAG!#MZ;!sE$H!#MZ'AH!#MZ5ye!$>F,g03ZXSAI!su/!$97$!sx$O2SAJQ?nQ4\QAJQ?r!s/'v!s/'xQ4^QAJ!$3c+SAKO4SALeQALQ8NQ76Q76Q=xQ1DO2SAMQ2:O2SANQA!sB$!s7$p-0f0!sM+p-0f1g03[aSAO!'e1%79Q1=Q2:Q!&FG1A!$6;V>!$6;1>!$6;==!$6;8SAP!$6>/f1O2!&~Q$f!&|l%o1si2p1kn200112T00012112o12p!s:&2!s:'T12V!yg$2SAQQ79!v4%Q79!v/%!$7&$O4Q4eO4SAR!wB$N!sN78Q57O4!&$]+SAS!sS=5Q52O4Q4aO4SAT!x6$NO1SAUO3SAVO3SAWg03\fSAX!wL&3mQ3j!'4b%:Dg03^!-A:&:D!#SNs!#A}~!#A}9!&lC'!#A};!#ES,4y!&AJ~!&AJN!#<j~!#<jH!#M8>!#:pV!$[M&;uO3SAYQ9\Q!$9u'!#MhF?~Q;f!#`q%!s7$AY!sr$!#<_+!#;:?Q!#;1'2<f0!&Zh$AZQ!&Z}$0Q2?!&Qk%SA[!#^K'A[!y$$!s1$Z!&;j%O2!#;/$f0!%Kb$!t?%!$On~!$OnF:SA\Q!#6XC<!#6XV9!#6X19!#6X=8Q!$EmEA]!&Uy3O2SA^eQ!s&'8NQANQAQQASQAVQ!#4Z'1U!'<W&5!sY$_!&^q$A`!x5%Q50Q2<Q38!'L?,Aa!sR&bQA_O2!s@/cQ58!#P^'2B!#6`'1SAdg03_KSAe!#IT&dO2SAf!#5d~!#5d~!#5d+6z!#5dM!vJ+!#Pu~!#PuNg!'Bk&!xA%hQ!$10&!$Z]$!$11&!xW$!-Z:%!sP%i!$12,Aj!'Bk&!sB%k!$13/Ai!#Q^%i!$130Al!'Bs&!s\%mQ!$1%-!s\%]QAi!$1%0An!'Bs&!s\%o!$0Z+A_!$1&-Ap!'Bs&!sO%q!sO-ip!'Bs-ArQA_!s>%Q1DQ@DQ@HQ@IQ@JQ@KQ@MQ@NQ@OQ@PQ!$1V2HQ!{s+s!vX+QAa!vW-b!$4b$!sN+t!vV/uQ:O!sA,v!vU1t!vU&t!vU2wQ:S!s[,x!vT1t!vT&t!vT2yQ:W!s[,z!v&-b!vS0{Q:Z!sN,|!sN-tQAa!sN,}QAb!s=&!$4WTQ@SQ@UfEQ@RO1SA!'Er+!&lD$df@!ui&SB0fM!sL%B1!sL,H!sL%H!sL+2!$4pY!$4d=!s%5!'8g;=O3SB!$4p'Y!%$L,!sI+KO3SB4!#7a%!'8Y5Q!%%%3!sa+^O3Q;M!#8F'!'8l$Q!$6S2!':,-!s/%?!sp4SO3SB5Q;G!ss0!$6^+!$6`G9!s64!'7^%2!sOB4!&eq%8O2SB6!#Mn$f1!t2J!sa%7O2SB7O4SB8!$83;9Q;dO4!si<9O2SB9!$fX'!$FpX!'7FQPO2SB:!'3I6!sF$2|O2!'3Q3B;!$6LZ;!tbG5?O2SB<Q6yQ!$G^'SB=!$:4[!$9FJ!'oD-B:Q;xO3Q6zO3!$9\6YO3QB<!v30>!v3Z!$-\E!':@%<O2SB?!#GjGB?!v]0O7SB@!v]~!v]$!vW+p!vR9^O3QB?!vR0A!vR};!#vM&SBBQ!'+k0!uux!|S/@ZQ;k!u_0C!tLC!t&@;n!$AZ/!#bI_<=!#Mi+9^!'/,$BD!#NWMBD!{|%!sl+<=!su'!|O%Y!'?e$6zO3!#Nm,O8SBEO!'/TA!s+$!$yg@W!s+$Xi2q4__x7!s4$qi2r4__x8!s4$ri2s4__x9!s4$!&yK$!$AJ&BF!#<:D!'-{'4Q!'-3'9O2SBGf5!$AE0:Q@TO2Q!$A~'!'y#$6!&ef$BH!#Gx+!#BR'f5O2SBIf:!'/o6!%I-%9!#>y%Q!$B~-8!$11$BJ!sq,6O2SBKf;!sq1<If?!sb-f:!sW,!td$Lf<!sW/!sJ$;!'/h$!tW%!t;%!sR$MQ!',u$]Q1UQ<J!uF1BM!#ST%:f8!#N$-!#gK1!s+M!$DO6!'-?4q!s+$r!s+$s!#{J$!s+$ZSBNf0Q1dfU!#DO$BO!vu&GO2SBPfAfGfNfUf@p!$E,$OfVfFf>fMf=fTf<f[p+02RO!#L:$!$E;d!$E//i2t3H1!#Mm$ti2u3H1!$X>$ui2v2r!$0'$vi2w2q!s2%wi2x3H1!$Fp$xi2y3H1!&jh$yi2z3H1!'-%$z!sk'{3H1!'-&${i2|2r!|d%|i2}2q!s2%}i2~3H1!#k^$~i303H1!t:$30i313H1!sM$3!sS%ti322H!}K$3!t_%!$G<r:!#We>A]!&eq8O2SBQeQ!s&'!#V6+TQAU!#V6'p,!'+8&Q4aQA:g03`f!#U0&:O2QA6!#_U~!#_Uz!&lUB!$,F$!#ru'SBR!#^bI<rQ1]QADQ<lO2SBS!#^1-!&lG~!&lGNO:SBT!yIC5O2!#qN%Q4a!yD%UeQ!s&'<u!yD%!&j&&g03b@SBV!sy&A]!#k,%ARQAWO3SB!s'$XeQBXQ64Q6n!#jz$BYQBWO2SBZQ1KQBYg03cFSB[Q1fg03dMSB\Q8qQ6~Q4\Q6}Q8Y!s/36~!xl$!,>o$3SB]O3SB^Q4\Q1?Q=xO1Q<SQ=xQ9:!#Mb$!s<2!&mS&Q4^!sA'!sp'_g03e`SB`Q22Q=zQ?cQ3GQ!#a8R:!#a81:!#a8=9!#pj9BaO2QAKO5O7Q!vg%bdQBbg03flSBcp,2fxQ1fQ!vK%B^QB_!u#&AKp+06>!u%Q;!u%2;!u%>:!u%;dQ8S!#c<$Q!2~n&6<Q24g03h7SBeQ96Q8BO1SBfQ4\Q=xQ8\!$4C%!s4+!#b2'Bg!s<&93!sE,4`O1SBh!s7-aO1SBi!s7-bO1SBj!s7-cO1SBk!ss'9!s/&=!sZ'97!s/'!+P[%!s4&0!s/38\Q8!tz,=u!s=-b!u9/8c!s40d!sY,q!sy'?!s8'l!s/'!u#'=o!s/'!u$'=m!s/'n!s/'p!sn'5!s8'r!s/'t!s/'s!tQ-rO1Q4^!{O%3!s$ISBl!sA=mQ4\g03i@SBng03jFSBo!%,}%4a!&W,%^QBnO1O3SBpQ2_Q8zO1SB!uw$?ZQ!%6;'!%6&'!%5q'!%5`'!%5O'!%5>'?aQ!%5G12!5EL&=!5;q$B!&Y=%!sJ0!#i#%!sB8d!s=84`!s=9a!s=9b!s=9c!s=9!tA:e!s=872!s=88]!s=9^!s=9_!s=9!u\98!u\98!u\98!u\98!u\98!u\98f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=%!%=W2!s$cSB!~x$?kQ?m!s/'q!s/'u!s/-^Q?k!}w%t!s`'!s<$!$/=$?kO2O1SBvQBtQ!$/S$ANQ=xO2SBwQ79!s4%QAS!#<]'!uX$!sB0RQ9:O!#31$w!#<o&xO9SByQ<z!#?;%64Q76g03kLSBzQ6n!'%:$2SB{Q79Q!s9,Q!s[$O4SB|O2SB}Q1KQB{g03lUSB~!#;o+6~!#;r%!#=y4Bd!#<`%SC0Q!'&L&8QB|O3dQ70g03mVSC1Q16f0O!s,$!1py&KQ16f2O1f1f0O!'-x&A8f3f2O2!s/%1O2O3SC2!#PD-QA8!&,J$!s/%0O2!sc&6f3O1!sA$!#kX&C3QC!'Yd$6f4O1!t$$!'ZZ+n!,rq&3f0n20!$4[&12!s-%0i332b2pB0133i342b1!s2$!']B$VSC4Q!uM4C3pB113!s+%4pB1!sO$5f0Q1<Q23Q1TQ22O1SC6!++k&2O2!uM+!sK%!uO$Q1<QC6O2O3dO!#Mv$kSC7!5HH&f2Q9EQBYQBW!s+$!#Dz&!#|m$?!#|mV<!#@X1<!#@X=;!#|mFC8f0O3i351l!vU$5f1QB[!yi6C0O7f0O6ON!+u=,\g03nXSC9QC8g03o]SC:QByO1SC;!yD%\Q16Q15O1SC<Q!$_U%40aSC=f0g041hSC>g0430Q=zg0448O2SC?QC;O2O2Q8YO3SC@!wA$=Q1L!&44%CA!'&$%A!z9%!#Uz,f!tc$45;SCB!$:Q%=QC8QByO4!+w1:!,bl%6!,bl10!&sx%C8g046?SCC!uQ&DO2O1g047ASCEQC8!sb$g048HSCF!sJ&GO!/q@$O!+aY%!zL$4O!+xr-\QC!%IX&@!xzW=!xz2=!xz><!#FT9CH!x}2IQ!x$,C<Q!wB+!w9+B!w98Q!w4+>QCI!w4@@!w4&>!w4:IQ!w#%QCEQCI!sy&!vm9!+|_O!35[%6!35[$SCJ!+|_,8C!+|F%SCK!,&7W!35M'6?!wd&?O!+|FC!350Z6!350-6!3504!tO,1!,NoD!zG1B!zGW?!zG2?!zG>>!#4CGL!zDCD!#9j&M!zG<@QCL!zG5!xe-!z0+L!z0/L!sb&!z03SCN!vH0C!vHW@!vH2@!vH>?!vHHOQC;f1!vH51L!#=-$SCP!vQ&E!s5%Q!}r>AQCO!vQ$SCR!|U;!,jx%6!,jx$SCS!|U-!vn&O!vn&SCT!vq$O!t&&GO3SCU!vt-!}vP!3<>%6!3<>$SCVQ!}bZ!3;t'6C!w]&C!}bE!3;{Z6!3;{-6F!}b:C!}bH!z:+E!z:WB!z:2B!z:>A!z:HWQC;f3!z:86!z'%X!z:&H!s5%Y!z:>D!uR&F!uRWC!uR2C!uR>B!uRHZ!{n&[!#3D0V!{T+4!{T'Z!{T+\!{T$Z!uD%!{T%]!{T0!vE47!v6%^!vE&I!#<JAE!vB&G!vBWD!vB2D!vB>C!vBH_!#=~?!,p0%6!,p01!'=n&C_!#6t-!tp$E!#6t0!~|P!3DK%6!3DK$SC`!~|[!3D%'6G!vW&G!~|E!3D0Z6!3D0-6J!~|:G!~|I!yq19!yq%a!yq&K!s5%b!yt>H!yt&J!ytWG!yt2G!yt>F!ytHc!}8&d!}81`!y`+8!y`'c!}8+e!yc$c!uD%!}8%f!yf-!uc-I!uc&K!ucWH!uc2H!uc>G!ucHg!|Y@!,sj%6!,sj1!'FU&Cg!|Y/g!sP%!|Y-!|WP!3J3%6!3J3$SCh!|W[!3Ii'6K!vU&K!|WE!3IpZ6K!|W/N!|W:K!|WI!y:'K!y:&M!y:WJ!y:2J!y:>I!y:Hi!{w&j!{w1h!x~+<!x~&!u+%N!u+WK!u+2K!u+>J!u+Hk!}S+l!z]$kp!ys$!}S%m!z`+!zK9!,vc%6!,vc$SCn!ub+=Q1T!#p}$Cog049KSCp!sP%7]g04:MSCqQ4a!uM&L!z8$!{v'SCr!$ti+!vi/!t,2!vi+O!viWL!vi2L!vi>K!viHsQBf!~E+s!ud%Bp!~E-!vc9P!vc&N!#3D0>QCoQ!vS%NQ7]Q!vN/M!vN0!}?%ef0O1QCrQC4Q!#^j&8CQC!+hW&8B!#^b18C!#^b+o!#^b1t!#:G&M!sP$B!670&<!sm$dO3QCoO3SCuQ9EQ1=QCo!sT$!uW9!3S}%6!3S}$SCv!uZ+@f0!uY&P!uY3O!uY%SCw!u\&i361bpB0136!#Uh%O6!t@;!1Nf%6!1Nf$SCx!t@+?!v2$!tA$O!tA3N!vt1!x-$!#6SQ!zM$P!u6%<g04;JSCy!shC!z[%!0/J7!v]$!t#,!tw&PO1Q53f0!$/-~!$/-c!$?m@oQ;g!%N5+!$-gE!zw$<qQ<qO3pB!$-_~!$-_VSCzOC!yCSR!zG&Q!zG3P!{b'{!#=8%P!s?0<!zk$!3RiE6RO8g04<kSC|!zCT!3su+!4>L+p+06SQ53!t|0!'_S$C}!zN~!zNI@hQ!%S{05:O!&#g~!&#gL9EQ2:Q4aQ2!3Tr%!%5&$!+t`$SC~!%=4%012VSD0!%KU~!%KUWA1QA2!%Qx-5=O!%}n~!%}n]Q1]QA;!%T9$D1eQ3GQ1@QC}O2SD2g04>DSD3!zz3D4O6!wj/g04?TSD5!4WLF!|#%O8SD6!xC-3!x;'7g04@]Q!']R$1DQ2uQ2<!sd%O2!#z5$77!sE+p,!3Dz&!s>1!#?y+1c!sC5!3'R0!sC3e!sC&3?!sC6!2lj/!sC3!2bL/!sC2!2`=,I!#|5$77!#AU0SD8O3Q53QA:g04Al!uR&QD8!s;%!#:[~!#:[c<p!#:1D<r!#9~~!#9~XQ1!3Y7$53O2SD9eQD9e!w/~!w/eBR!w/EBS!w/~!w/]QA;!%jO&3oO2O2SD:eQD:eO7O5QD5Q!~p%A:O3eSD;QD2QD4O!$KC~!$KCE!&0i<!%ALx!$cH%!%@%'!&-7/!$\]@!%@c$s!$_,'!$[vKYSD<!$[',\Q<]!%?r$]f1Q9!0Gg0!&,r0D=f0Q5}Q3JQ3I!$Ug$!#M%$!$Ln~!$LnFE!6QNB!#Dy%SQ7]QC}O3SD>O8g04C:SD?!#\LL!-DF%6!-DF%!#\IY!-Cy'6U!#<V%U!#\ID!-D$Z6!-D$-6X!#\I9UO1O1SD@!#\L>fDQD?!vAD!/{p%6!/{p1E!$$3,DA!vUX!/{_'6!u+'T!vUE!/{fV!vH$!/{f-6WfE!vU+1LfE!+40$DB!v_,T!v_%C!v_7!z;&T!#L62S!#L6%DDQ<|!vn;!4#&%6!4#&1DQ8CQDD!#Y2'!vlTU!sd$!vm$S!t^/SDEO<SD!+9b$!#MY@QDDO8SDG!w@9!4#J'SDHQ2AQ!6Z7&!v+&Z!v+3!+%1$DIO3!6ZW6!x&;SDJ!x,3D!uB%4SDK!x0,VfDO2SDL!x3,D!x3&M!x3,S!x3%NO3SDOO2SDPO2SDQO2SDRO2SDSO2f4Q<|QDFQDSg04CTSDT!w=UDEQDEf2Q64Q1CQDEO2O?!s}$GQDRf0!s1$JQDQ!vt,!va'g04DjSDU!w&&Z!vI%Q53QDIf!%&&'7f5O1!%,c%2B!6n,$SDV!#<C~!#<CA!&8eHJQ;FO!%$l4SDW!%$m1@W!&w]3!%#:'j!&85/DX!$~lF!${@E;tQ>U!$r7%!'CU3!$~#Q:!&8UH!&Eu<j!&Fj3!&4v[DY!$rR3]Q>Yf0!#sx$<mf4!&mo$?7!}F:!&4#<DZ!'%>$3h!}T,LfHp+04fp+05!':{~!':{Gi375cst!+ty$3!$mY$K!|T1!|En!%p}f!$wD2!|%4!%0$64!&A5$!'%+6!sO4QO4SD[!'5G-!|McsQ!,:+/!|BZ!&>iBiQ!'6'g!%,FK4iO2SD\!uL'!&yv/!v-F!%th,!&xlbSD]!$}M6!'5/$f1O2SD^!#IW$\f5Q1]f3!'58,<C!,'U,!'Wy$D_!&?MP!'4j0D`!~R%!+d>$3mO2SDa!~]+Q2BfNO1fOfJp+04ip+05E!'&g/!#^k~!#^kO!~m+!v:%5Q2Bf4!#<8$b!#_#%ce!#32{!#f[dB!#f[~!#f[J!vc+!#au'!#f>+!#6^~!#6^X!#fH5E!#fH~!#fH\!vv+!#fC+DIO2SDdQ!#f>-!#Gz%e!#f>0Q!,7s&f6!#DM'!%uF$1]QC~f6!#L%'VSDf!{I~!{I2!'3PE!%H1-FO3SDgO!,X%9?!sP-KO3SDh!%FtEj!#;^'D[!#Du-!#;Ig!#8{'SDi!%:O_!#Eg$D\!#Eg4SDj!t$C!,Q9bD\!%bS$Dk!s-$!tM$Y!%;#M9Y!%D&$9\QD!%?'&O7SDl!#=Gv!,GD$!t6+SDm!#Gb0!#>Zt!v%'SDn!#>R0!w>Xs!%?4,Y!+tH$Do!w3NDoQ@~!y:2O7SDp!%>ea!#?`'q!#?`8D^!-Ck$]!,D]$2?!'X6&!,Dt,5!%g]$Dr!,Dt$4!#?l'4!&XM$Dr!#@2&!+|I'6!,CI&7O2SDs!sB&33f6!7>4%!#5/'5f6O2Q1Uf7!%=p$D!%Xl%1UQDtQ1q!,F5$O!%<7D!#A#Eu!#LS+!+}7%Q2BfFO1fGfBfCp+02Tp+04a!#xh$!':J-!#<f~!#<f$!v0%Db!#8-'A;!up%SDveQDdQDeO6O=i383Ha!$m]$8i393Ha!$m^$9i3:2Hc!s2$:i3;2v0!s2$;i3<2w!s2%<i3=2a!s2%=Q<|QDKQDP!&J^%1\!#Yi-7MO2SDwQ7OO3SDx!sD3QO2SDy!+sf$Dz!sD3TO2SD{!+sc$D|!sD3WO2SD}!+s`$D~!sD3YO2SE0!+s]$E1!sD3\O2SE!/v~$SE3!sD3`O2SE4!+sW-E5!sJ3bO2SE6!+sT$E7!sD3eO2SE8!+sQ$E9!sD3hO2SE:!+sN$E;!sD3kO2SE<!+sK$E=!sD3nO2SE>!+sH$E?!sA0qO2SE@!+sB$EAO2SEBO2SECO2SEDO2SEEO2SEFO2SEGO2SEHO2SEIO2SEJO2SEKO2SELO2SEM!tC3!sd$N!+s{$EO!sD3!ss$P!+sx$EQ!sA0!t#$R!+sr$ESO2SETO2SEUO2SEV!sn3>O2SEW!+s~$EX!sA0!uD$YQDNO3SEZ!'3c$EMQEU!z<$xQE!-Y&$=!$Od%V!0b-$1=!sk%f0!z>$!zn$6SE[p+022QDwf<Q7MQ64Q6}QC=Q7MQ4\QC<!0ii,pO!-ml$!s?&2FQ4^QC<!#?3$SE\!#ft$SE]O6!tX$zQEK!tX3Q!tX2R!tX,^p+01nQDyf<Q7Q!tX-QQ!t&,_!t&&|QEJ!t&3T!t&2U!t&,`p+01jQD{f<Q7T!t&-T!t&-a!t&&~QEI!t&3W!t&2X!t&,bp+01fQD}f<Q7W!t&-W!t&-c!t&%E1QEH!t&3Y!t&2[!t&,dp+01bQE0f<Q7Y!t&-Y!t&-e!t&&3QEG!t&3\!t&2]!t&,fp+01^QE2f<Q7\!t&-\!t&-g!t&&5QEF!t&3`!t&1!#3$+!t0'hp+01ZQE4f<Q7`!t0-`!t0-i!t0&7QEE!t03b!u42c!t&,jp+01VQE6f<Q7b!t&-b!t&-k!t&&9QED!t&3e!t&2f!t&,lp+01RQE8f<Q7e!t&-e!t&-m!t&&;QEC!t&3h!t&2i!t&,np+01NQE:f<Q7h!t&-h!t&-o!t&&=QEB!t&3k!t&2l!t&,pp+01JQE<f<Q7k!t&-k!t&-q!t&&?QEA!t&3n!t&2p!t&,rp+01FQE>f<Q7n!t&-n!t&-s!#N%$!sy/q!sy2r!sy,tp+01EQE@f<Q7q!sy-q!sy-uO!%jR%!s$5!u=$OQET!tB3D!tB2E!tB,vp+01AQENf<Q7D!tB-D!tB-w!vA&QQES!t&3G!t&2H!t&,xf|QEPf<Q7G!t#-G!t#-y!v>5J!sv2K!sv,zf{QERf<Q7J!sv-J!sv-{!v;'!t}$XQEZ!t,3>!t,2?!t,,|fwQEWf<Q7>!t,->!t,-}!t}5A!sv1DC!sv'fvQEYf<Q7A!ss-A!ss-~!tz%QDKeQ<|QDLQDOQ!,6A,fD!#9a&^!,/Q$F0O2SF1!tJ+!s6%!%2h&!sY1q!sY&3O2SF4!sY,!s6$5O3!u=&F!#4_0!sL$W!t#$!u='Q64!sO%O2QF1f<QF0!uF,F0!uF,F6!v;+F5!s|83!s|55O2QF4f<QF3!s|-3!s|-7O6O4QDLeg04F8SF8Q1=QDM!$W8/V!$W8VS!$W81S!$W8=R!$W8Eg04FVSF9QBm!#yA$F:O2O1QDNf@Q2FO1SF;!um&DNO2O6QDO!vN&DC!yY0@!vD2DCO2QDBf0O6i3>1ApB213>!~[3i3?4HAF!%\H$?i3@4HAF!#o0$@i3A4HDI!sB%Ai3B4HDI!sB%Bi3C3Hms!s3$!#KA$ki3D4__rc!s:$D!tZ$Ci3E4Hinv!s4$E!&RP$n211100001012!s/$0!$\8$ki3F3Hfr!sS$F!sSEG2HR!sR$G!sRC!s+$4!sL'0!sL-125000i3H1e!u-$Hi3I5Hacc!uQ%Ii3J4Hac!uK%Ji3K4Hsok!s4$Ki3L3Hfb!s3$Li3M3Hv!s3%Mi3N5Hpin!sk%Ni3O4Hsc!%`Z$Oi3P4Hsc!vu%Pi3Q2L!x$%Q!%;f$!+vn&2O!+B>$g04GZSF<!$hQD!/-?/8D!/,~+F=Q!/'K6!$;,~!$;,G!&f9[!$:4B6yQ9m!#s3I!+S|-g!#WtI!+Hz4df0!/3G%\Q?Kf2O2f4!#U]9!+Gu+<!7a~$!x]$IO!+T4/IO1fFp+06A!'An~!'AnL!yL%!zb%n2002136!|T%2!|]$!s'$i3R2b!#3$$R!s+$6i3S2L!#UP$S!{E%]Q8!/@{&!6j1$!/8I$!/8m$n!#6U$!/7p$SF>!/8V-!s4$1dQF>!/8H-F>O!/8A+!sk%o!#7B%0O1O2!/8K18!&2A$Q8@!/8==!/7=c!/@%$4!tV&!$/a$F?!$8u0!/6k$!/6V$!/6J1F?!$pq0SF@!$pt5!/6@&!t;%!+=S&2!t;%AO2g04H9!yd&3!/Af'2!sN&!&Ai$FB!sN%YSFC!tQ$D!sW-FBO3SFDQ2SQFD!wq$!sK24!s|+!,'z&4!$9D%FE!s\$EO1!$v7O!5Xp%68!$@i_!5XK'67!tm&6!tm&7!uk%F!$=GB!5X_Z6!5X_-6!5X_4FF!$v:E!w$/5O1QF?O3SFG!,V'&!,TQ&7Q?PO3SFH!,U'$Q9!/2l95O!/2l6!44f%SFI!#eD%!t>%7O1Q9H!t]&!/2R&!sJ5f!/2Rt!$Qo[!#rE+!&g~2T!#9<b;gQ!/004!/-x>!#8p,!#if/!tv0!xN$f0Q9`O3Q!/-4K!-yQ3!wT&LO1fF!'Sa~!'SaM5tQFI!$$e$FJQ9b!s4%!$dY~!$dYW9xQ!-}J,O!vw%N!|C0DO4SF!%~^$!$dm~!$dmWO3SFLO6Q!-}0$FIO2SFMQ!-}-$FIQ!-xj7:5Q:8Q:9Q!-w8~!-w8;:<Q:>Q!vn6!zi~!zi@!';T1SFNO6Q!,eM$?P!-s>$FO!s4&8~O2SFP!,e[/7!sM$!-sA,FH!-sA$Q!-s<'7!-s<2Q!#6L%58Q:BQ:CQ!-rJ,Q:IQ:NQ:PQ:RQ:TQ:VQ:XQ:YQ:[Q!-n{2!&LZQ:lQ!-kG$:rQ:vQ!-dL[;2Q;3Q;4Q!-c8KQ;6Q;A!&K56H!&JU<^Q;LO3SFQ!#S4'!&K89I!$&y,J!$H~,!sM%!-_--!-^;@!&Kw,!tC<]!s}4UQ!-\l;!-CTB!s+$!&;%%!s+$!+5v/!s+$\!s+$]Q!-<^,<LQ<MQ!-<<?;p!5gk%4@p+04Dp+04H!'wI$!|F%!#x}dK!$_Q%!'SS~!-;C'!,r?:8Q!&,%'?g!&bW3!,r:8?g!-9>'!vz$lO2SFR!~04;O4SFS!~3/<Q9BQ!-99'7p,!-99-GQ>JQ!--i7<aQ<cQ<dQ!-,BrQ<kQ!,}#<7p+04?!,}#~!,}#;!,w=B!w|2!,w=L?g!,w=C!x'%<O4eSFT!x'-!,w@3?P!,w@,FUQFU!,w@/!sn%=!sn$V!sn-!,wC'!$m-~!$m-K!#X|T!#X0,>b!#X-I!'?I%fQ?K!#Wg4Q!,+G~!,+GM!#=I+?O2SFWQFO!y/6@O4eQ!,{n$FHO2SFX!,{q+!,z;+!sR$<wO4SFYeQFYQ!,{Y18Q?gO3SFZQ!,zu28Q?g!%xj$F[eQF[Q!,zp1;!$-0$F\!,zp7;!$-0$F]!$-0$F^!sG6TO2SF_!$-3$F`!sG6WO2SFa!$-6$Fb!sG6YO2SFc!$-9$Fd!sG6\O2SFe!$-<$Ff!sG6`O2SFg!$-?-Fh!sM6bO2SFi!$-B$Fj!sG6eO2SFk!$-E$Fl!sG6hO2SFm!$-H$Fn!sG6kO2SFo!$-K$Fp!sG6nO2SFq!$-N$Fr!sG6qO2SFs!$-T$Ft!sG6DO2SFu!$,s$Fv!sG6GO2SFw!$,v$Fx!sG6JO2SFy!$,|$Fz!sG6>O2SF{!$,p$F|!sG6AO2SF}!$g?+!4Rv$3SF~!sS5=QO2SG0Q!,zn:8O1O!,zn,G1!si52FO2SG2Q!,zn4!,r'%SG!,kt$SG4O2SG5O2SG6O2SG7O2SG8O2SG9O2SG:O2SG;O2SG<O2SG=O2SG>O2SG?O2SG@O2SGAO2SGBO2SGCO2SGDO2SGE!,zn$WQ<|QF^QGEp+01S!s4$`QGDp+01O!s4$bQGCp+01K!s4$dQGBp+01G!s4$fQGAp+01C!s4$hQG@f~!s1$jQG?fz!s1$lQG>fv!s1$nQG=fr!s1$pQG<fn!s1$rQG;fj!s1$tQG:fi!s1$vQG9fe!s1$xQG8fa!s1$zQG7f`!s1$|QG6f\!s1$~QG5f!~f$G1QG4p+062!s4$3!,zn$61!,znWF\!#to%?jQ!,y24F]!sD-!,xz3F_!sD,!,xz4Fa!sb-!,xW3Fc!sD-!,xG3Fe!t$-!,xG3FgQ1TQ@q!s<2i!sx-!,x?3Fk!sD-!,x/3Fm!sD-!,ww3Fo!sD-!,wg3Fq!sD-!,w\3Fs!tz$4!s<2u!uV-!,wT3Fw!sx-!,wD3Fy!sD-!,w13F{!sD-!,vy3F}!tF-!,vy3G0!sb-!,vi3!}~%!sD%!,viVGFeQGFeQ=wQ?j!#3i%zO3SGGeSGHQG!,HE$1Q1\Q!,m=$!,lr79O1O2SGI!#u&+9O1!,9=$GJO2SGK!s[1W!s[-LQ!,le'!s[$=O2SGMO2SGN!t>$!,lA38O2SGO!,lA%8!sW&PO2SGQ!#4e%RO2SGSO2SGTO2SGUO2SGVO2SGWQ!,lD~!,lD_aO!+|Z~!+|Z~!+|ZmQ>PQ!,hd1!v6~!v6OO4SGX!{r$4QGVQ!,hg~!,hgLQ>WQ!,e62e!y^~!y^~!y^s\Q>^!+KD0e!y_~!y_RY!yV$7QGUQ!,av~!,avcF!yb~!yb~!ybs`Q!,^_5F!ye~!yeRZQ<|QGKQGT!s/$IQG!,}0~!,}0EQ>dQ!,\$0O!$-r%SG[!s8,p+06G!ve~!veNSG\!$5:~!$5:N!s%+!,[L,!,Z[d;gQ!,ZM4!,W$v!#{:%>tO3Q!,V2]OO!,V2+NO2SG]!,V2,N!sK/!yd'fI!$c}&6D!,V2~!,V2RGNQGS!s/$LQGM!}O~!}OHzQ!,T4,!}:&FO!,T4~!,T4~!,T4mQ?4Q!,L]A!vM%2;!y~+E!,L]~!,L]NSG^Q!,L`$GRQ!,L`~!,L`LQ?;Q!,J26]!#?:~!#?:~!#?:o?BQ!,Am7OO!,Am7!$r0'6!&Ep$!,Am~!,AmNSG_Q<|QGQ!+<p%GOQGP!#<7~!#<7W!,MQ,!,@tb^Q;gQ!,?ox!$~\P?H!$~/0!%G~&!#=gy1Q2<!2xq$O3Q>vQ1!,Jj+!&=C%1]Q1^f4O2f8O2!,@d[!#>J'G[!,@m0!#>%/p+06N!#>-,Fp+06G!{{~!{{N!#3_~!#3_FMQ?Nf0QG]!,:<3!#3b/!va$!#:l0D!#:q$!,:<~!,:<KSG`O!,:?@Q?OQA]!,8^$Ga!$Nj$Ga!,6A9A]!,8^$Gb!sO&b!sO>uO2SGc!sO&c!,8^9A]!,8^$Gd!sO&d!,8^9A]!,8^$Ge!sO&e!,8^9A]!,8^$G!31`%Gf!tr>zO2SGg!sO&g!,8^;GheQGheQ?YQA]Q?cO2SGieQGiQ?eQ!,5w'=!$cf%Ba!$bP/!,4^$GjeSGkQGjQ<|!,0Z+<!sa&>!sa'd!&;E0GlQ?nO4SGmQ!,19-<QGlQ?rO4SGn!s?6vO4SGo!s?6xO4SGp!#f\%qO2SGrO2SGs!tb$|Q!,1?~!,1?FQ@0Q!,-m2g!#@v~!#@v~!#@v?!$Gzd@2Q!,+F2jO!&,V~!&,V]!#3x%]!+XM+Gl!,+F$Gt!,+F0Gt!,+F/Q@5!zv$!,+A+Q@7!+1]+!{;$!,'n&!s1%!+1O3GmeSGuQ<|QGnQGrQ<|Q@;Q!,'S~!,'SFQ@>Q!+}J6c!$Pg~!$PgLSGv!'o}N!'l|V!wF'!w:/!w4G!|G:@^Q!+oW&!+oM4k!+oM~!+oM~!+oM2Gl!+oM$Gw!+oM0Gw!+oM-SGx!|H+qO2SGy!|K+d!|K3e!|K,!+o73SGzeQGne!|K$oQGqQ!+o:$!+n~~!+n~F!%XE44c!#d,~!#d,N{!#8w~!#8wXmQ!+jH1fO3SG|!u$$!#8y~!#8ym5O2SG}!%IK$G~!{],}!+jH/H0!{]+!+jH-t!{Z3u!{Z,!+j+5G!,=o$Gp!#T:%!+iy$!+EY4<!+ii0H1!+ii~!+iiY@zQ!+gY-fO!+gY~!+gYdH1Q@|Q!+cH'<!'\]%!|c~!|c[A1QA2Q!|S~!|S`Q!+[O$!+Zj$If1QAE!$O,%!+Mw3H0!{D;1TQG~O1Q!+Me:!#Jp$!+Me,!+MW-!sC$!+MI&!s1%!|w5p!+MI&SH2!t^$!+MG'!se%KO4SH3eQH3!'bu&!+LJ?!+<kDD!%3GVA!%3G1A!%3G=@!%3GEf!+LB1!+L8QH4!'_4$Q!+?T@C8!+=x6H5eQ!s&&SH6!vt&H4!+={2A`Q!+=10AdQAeQAfQAgQAhQAjQAkQAlQAmQAnQAoQApQAqQ!+5o[AsQAuQAvQAwQAxQAyQAzQA{QA|Q!+3@fQA~QB0QB1Q!+2XfQBFQBNf0QBOQ!'ojJU!'ojx!s+$!3[1$u!s+$v!s+$w!s+$x!s+$y!s+$z!sJ-{!s+$!#4i$}!s+$~pB213!%+u$1!sz,!'ne~!'ne:C8!'ne;H7eQ!s&'!zx,TQAUQ!'i>@C8!'i>6H8eQ!s&'!'i>$H4O2O6SH9O6O6!'K@+C8!'eE$H:eQH:Q!'hs&!'Ih8!'PS4CH!'PS&H;!'f8&H<dQH<Q!'f3EAQAP!'dr5?Q24Q!'Rt-!'R>&Q!'R9IAP!td+=Q!'R94Q!'NODCL!0do&35SH>!'Lq:H=!'Lq4C!#jW$!'IP5!'=1$!'@S8CQO3SH!74B+!''Q&!'<d0!'<J,0QCTQ!'<&/!%'}&!%/JO!3~?%6!3~?$SH@!%/MZ!3}u'6B!%/M%A!#9J%!/CS$H!1J;C!3~1Z6!3~1-6!3~14H!1J;CSHB!'Fw-!':e$!'EC>G!'7=$SHC!ww4!'#Q&CQCW!'+14H@!x/-!$Mj$CW!''r-W!sb&!'EC2!ti'Z!'Cd9CPQCYO3SHD!t`4!':O;1QC\Q!':/1!yQN!5`O%6!5`O$SHE!yQ[!5`,'6F!yQ&E!yQ&!/Py$H!%5xC!5`AZ6!5`A-6!5`A4H!%5xCSHG!'Bf-H!#BcVE!#Bc1E!#Bc=D!'#>FHH!'Bf9CXQCbO3SHI!zv<!'\{&I!u@WF!u@2F!u@>E!u@HJ!|R6E!{$+!'BQ&HJ!|R-HJ!u>%!|R2!v&4!'BB&L!~''K!v34!'9`;5QCeQ!'9@/!|GN!5\:%6!5\:$SHL!|G[!5[p'6J!|G&I!w?&J!|G%M!|GC!5\+Z6!5\+-6!5\+4HM!|GEN!'@11!'@$'N!wW'O!wW4!'5@0HL!wW+!'>9'i!#6L-i!w,%!'Ds1!{T-LQCk!'Ui5!'6@+9QClQ!'4D,!xUCCx!x;[!5T,'6N!x;&M!x;&N!x;%P!x;C!5TAZ6!5TA-6!5TA4HP!x;EQ!';m-N!#3J%P!#3JVM!#3J1M!#3J=L!#3JGR!xP6!'1V+!';j0Q!u%WN!u%2N!u%>M!u%HS!#4~-Sp+06O!'CF0!uB/!'54+=QCoQ!'4n'SHT!':t8!sW/!us/R!usWO!us2O!us>N!usHU!':t%SHV!uv$U!yb%!':wE!3pR%6!3pR$SHW!u_+!':z${!sf&!|+%!':^$HTQCtQ!'9NH!5SR%6!5SR$SHX!t-+@f0QD>!t,+0!'9&F!23j%6!23j$SHY!st+!'9&,R!&aK2QO!'9&2P!#3qRT!u:$!t+$O<SHZQ!'9$cU!s},!tu&S!'9$&CzOCQDF!w]%!'3HEUO8SH[Q!'3FmV!'3F2U!#6O$\!'3F~!'3FY=!#rJ~!#rJMH]Q!&Kf5!#hq~!#hqT!#rV-5@!$+N~!$+N^QD1eSH^!&KY%H\O2SH_!&KY/!zM&`!&KY-D7QD;QH_Q!s=$!zd~!zdFD<Q!&{,3U!&{,~!&{,LSHa!&{0KVQ7]QH\O3O8Q!&{$N!3fv%6!3fv%!#CeY!3fQ'6X!#Ce%W!#;w%X!xm%!6PiB6!3feZ6!3fe-6!3fe4HbO1SHc!#Ch>SHd!&{1H!7sT%6!7sT%!&zuY!7s/'6W!vJ&V!vJ&W!vJ%!6%LB6[!&{&Z!7sC-6Z!&{&,!&zx$H!6%L9SH!&wk&W!#=F2V!#=F$SHgQ!&zq<!5`#%6!5`#$SH!#KG+DQ8CQHg!#A/'!vkTX!sd$!vl$V!vl&!$d-&!ti$SHiO2SHjO<SHk!t-$!&{%AHgO8SHl!w?9!5`W'SHm!&{%5]!v<3\!tQ%n!&{%QHo!x+3D!uG%4SHp!x/,YfDO2SHq!x2'M!x2$iO1O3SHrO2SHsO2SHtO2SHuO2SHv!&zm&HkQHvQ!&zhQ!w10!xl-QHjf2g04I9SH!,_[$C!sM'O1!s0-!sY+QHiQ!,[w%!#b@%!sL,O2SHx!#8`~!#8`E1!%YQ'!%i\2k!%i\f!+lE$!1qi$SHy!&V>&H!1&K`Hy!&zH8Hz!$WxPSH{!uw,!$nI&2<!1eN%H|O3Q1]Q9!2H>+D!-qS$3!--[-!{@-!$WN/SH}!$jX'l!#F=$k!y-&lO1fffm!%|o~!%|oM8!'&~$HlQHu!'&~$HoQHt!~q,!~^+!'&y']!'&y+Hn!'&y2!&m?~!&m?ADYQ!&},=!&qG%!$kK~!$kKI!&Wh&SH~!vZ|!#HidD]Q!&uG&!&u<<lp+05H!&u<~!&u<eDceSI0!ze~!zeQ!#P;4EO!&t~~!&t~QSI1Q!&u%~!&u%~HO!&u%~!&u%gSI2!#PQ&nO2SI3!#PQ/!#A}$I!'\D/!&tV~!&tV2QDqQ!&ftFWp!3h>%5@!&ft~!&ft5DveQI3QI4O6O=pB0138!s+$9!s+$:!s+$;!s+$<!s+$=Q<|QHpQHsQ<|Q!&_q$!&_Y'EYQ!%XW'VO1O1SI5O3SI6!&_^CY!&_^$!&_H$5QDwQ!&^X<Y!&^X$E^p+021QDyQ!&^$<!45j%!&]j$mQD{Q!&]P<!45{%!&]:$iQD}Q!&\x<!464%!&\b$eQE0Q!&\H<!46E%!&\2$aQE2Q!&[p<!46V%!&[T$]QE4Q!&[:<!46a%!&Z|$YQE6Q!&Zb<!46r%!&ZL$UQE8Q!&Z2<!47'%!&Yt$QQE:Q!&YZ<!47<%!&YD$MQE<Q!&Y&<!47M%!&Xl$IQE>Q!&XR3!47X%!&X<$HQE@Q!&WzTY!&Wz$!&Wd$DQENQ!&WJ<Y!&WJ$Exp+01@QEPQ!&Vu3Y!&Vu$Ezf~QERQ!&VE3I!sU4>O2QE|fzQEWQ!&Um3Y!&Um3!|@+W!|@%7!$5w%6fyQEYQ!&Ub'HpeSI8Q<|QHqQHrQ!%i6'!&UM'Y!&UM$I9O!&UM&!&U5'Y!&U5$I:!&U5'I9!tS0!sL$Z!&U56I9O2QF1Q!&Ts,I:!sb8!&Ts4I:O2QF4Q!&TY%HqeSI;Q!&TW7Y!#psVV!#ps1V!#ps=U!#psFI<Q!&TJ%I5Q!&TC'I5O2O6!#S4+I!&Xt+I7!v%/H!&eK+I=Q!#R3%=!xQ$!xT-QH!,]7&1=!#Q}%1TO2SI!/hd~!/hdFH{Q!#M~,m!#M~$l!u/&mO1fgfn!#M~~!#M~N!&XD%pB!&X?6!s<$!t%$3!t;$3!tM$3!t_$!&Wp&!s2$!&Wh%!s+$E!&V_F!&WYD!sL$!&WSc!tl$!uu$3!uu$3!uu$3K!s+$L!s+$M!s+$N!s+$O!s+$Pi3T2Le!tP$Tf0O1Q2SQFGO1!%{m+8XQ6~Q8ZQ8~Q90O4SI?Q!0rD2!0rV'!2Q|/Q9>!s[$?O4SI!2Qo-IAO3SIBO3SICO3SI!&E|&!&E$%dQ9H!yY&7O!1r6&!&EL1df0!sI6!{s~c!'8S$!#WW,!#ZV8!'7S$R!'UZ;;df5!'7c-O!11CD!-e2U9ZQ;gQ!#[8'O6!#[7fZ!%5_I!'VY<!'KPMtQ6y!tA,!,JUcY!&:06KQ1Df3QH|O3!-dJ'!#\a%4O2QDsQ1dQ2<QD_!'KH$5O2O2f!2:+-!#\o=!s+$!,FD-Yf0!#II&!zy&G!%EC'G!%Hj%!%>C+A!#Y'$=!#U1/!#5v}QFJQFLO6QFMQ!&A-$dQFP!&&X7I?!&@p2I!&@p~!&@p~!&@pr!~v,!,em::Q1DQ8`O2SIE!-sg+!&?^'QQ!1|1&!&@,6!sc%aO2Q!1zX$!&?w%SIFQ!&A?2!&B''XQ!1v/5B!tG3B3Q!1w35!u55H!u&,!,gD'=Q!1yI&!u&6IEQ!1y80IG!t+&!s/+!t\9T!u'=!uR/!sM4IFQ!'Gl,!s$/!'\|E3!s626Q!,em$!,gn'B8f9!#7e-!']C+Q!,f\'!si15QB6O4!s\1!#8CE!1uMC!1t#D!1rWC!#9QX^!#mq,!,gq$4O2!/`C$IH!#9g'SII!#9j_IHQ!+#d-SIJ!uCD!#o<C!1r4[!1pc;Q<;Q!1o[w<Q!1nkU=O6Q<!1FQx>O6SIK!t#\!1kh<?O6SI!-c'-!1j<6!#>;a!&Mg$q!s+$r!s+$!,aR/!s+$!&My/!#87M!,aj'6Q1UQBG!1hm-Q:n!1iG+!,`O$<D!,a80!sa$4Q2<f6f5O2SIM!#?r12<f7f6O2SINf5!'Km19!'Km$IO!'Km$:!%$A&f:!'Km$I!&Qe$!t3%<Q!1ic3<O2SIP!sZ&<!,cC$IQ!1J',@Q1]QIQ!1if2B!tQ,<!1if,IR!sa-C!sa$R!1Jf8=!'MC&E!s?+33f?O2fG!s7-Q1Uf;!,bo$I!/ZP%IS!%&e%!#B`7!s+S!#C8B!,bVA!s+$!1j%/f!&TFAp!$BZ$Wp!+EV$!#D5%RO1!&T_&fLfS!&TcA!#CB$!$rAe!&Tc~!&Tc/FReQ!&SE2IBQ!&NR1IAQ!&Mt-!#P?+!#O_0]Q1^!&nJ:>e!s;&!#Xc~!#XcC!#37/!$'^T!#6@99o!'}/0!#=:@!/wF$!0L}&!'|oU!#5K/\Q9y!'Y'&1^Q9}O2!|R@Yf0Q1]p!&nV$!0IN/Y!~i%!s7'p+!2iL4!&nr~!&nrL!#L|3]QFWQ!&fn6I@O4eQ!&PK=!#X`$I?QIDO3O4SITeQIT!&PV%FZ!sF'@Q!1L|CI?Q!1L|4IU!&Q,5IUO4SIVeQIVQ!&=/-GWQ!&4G-!&,r-!&#?7!%{o~!%{oL!zL0!0F33!'j8,!#I=+>~O4SIWO!0Et{^Q9\Q?!-`T6!t69!0W0[!0VmCWQ9\!0Eu,^!-LX-!tA'!0VC$!+0WZ!#AW%!wR5?6Q?8!0Ut'2Q?!%^S$!0Uc0!#31@!#<9-!%~T%!3=T&OO1O2!%wH8!sF'!%cZ0G!%~H~!%~HX!%wQ-!%pM~!%pM[!|g-!0a~2DXf1Q!|RG!#:&E!%pTK!{l;!#;E1!01:$!#:u`!'5=%!+,_$!#EN$?7!'l['!%oW%3O2!+8mO!%X|+!$e\'p+06NfL!ze+F!&kP/!#;&~!#;&@!%k<8!%gl&!%ga%!%g4'GmQGsQ!%];7!%Y~~!%Y~v!#O<;!#\W2!'}i&B5Q!/Tj\;d!#\-,!#\M2;c!2UV;9Q!s?1!#:hY@XQ<!03EE!/RGD!#ZoD!#ZBD!#<\:4Q!/R^/!/Qv&!#UNg!%{4=!#:c$L!-6-/6!/R-'@`!#T{/!#mE&2<f5!$J`$!#TW/IM!%{c%!2=|$1Uf8!/RJ55!/RJA!#QUT!%|4+!%b4,p+06X!#40%Y!#;w'YO1!%bM$fSfZ!%bQ$!#3&$!#mtp!%bQ~!%bQ&GxeQGyeQ!%a3&!%NZ%!%NG/!%KK'!%Jc~!%Jc~!%Jc~!%JcG!#^=D1!#69:!#m4-!s/%!'1L'@!-T[4!#n,1!2m`'!'0U,!-Vg>!#m#'!+5p'Z!-V\6!-UiO4!s62<!#ly2!#lO+!s617!-TC%;O!zR$!+KW;<!s65!s^$:!s^%!-U`9<!#me$6!sc:<!tC'!#8~D!-T;[IKQ!-S[F!-R6D!-PhD!-ON[BBQ!#g|/!t-;!-MuC!$&\\!#p1/OO2!s1'gO2O3SIX!#p9,Y!tTC!#p9@X!$&}/SI!/]W+!-MO2!#jgti3U5__x1!+01$Ui3V!s5$!+0p$Vi3W!s5$2!s5$W!#<~G!s%5!#k&'7Q!-Mn'<!&92$!#=4+\f=Q1df;!-Lr3!-Mr$9!#<{$!-KO0If=!si0QIPQ1df<!-M^6;!#>V'BKf>!s]1!#i6$=O2fB!-MX-=!sT$Lf?!#?+3:Q2<f<!-N@$!#l]2=!uR$;O!#l#&@!-Mz-:oQ!#j&$]Q1UQIS!uG1:o!#k]&!#l{$!-Mpc!#?uT!#jL33U!s+$V!s+$W!#@A1!%]35p+06g!#@I%h!#@I'hO1!%]L6fbfi!${L$!#?a$!#j5e!s+$!%]P~!%]P~!%]P$!%\r-!%[n%!%[]A4!-E6&B]O3SI[QB_Q!%[O+I\dQI\!%[O4!sN%!%[OKeQ!-A69!-A%4!-@y'!-@q'!-@i'!-@aT8}Q!-=l=I]Q4\QBnQ!-=b-8}O!-=b-I^QBqQBsQBuQ!-2Y$BxO9SI_QIU!#Dw%64Q!-1R3!sF$O4SI`!~'%!%^74!w0&!%]s-I`!%]s?!%]Z6!sl'!-'M6QC9QCLQC:QI_O1SIa!%X^,!%p\$C=f0QC>QC?QI!6FI$8YO3SIbQ!,w%BI_O!,w%GC!tJ&cO!,w12F!s@&d!-&2ICOQ!u80IbQ!%_R5!,uK/!ts5S!ts5OQ!tk-!,u'%!tc:Q!%\R3!t`4!%\;A!t`4!%\;8!t`-W!sb%!t`4!tR'ZQIa!%\;,IbQ!%\,5!,qE+CZ!v46!%\=-!tR&Z!tR/!,oc%!tR2Q!%Y,&HHQIa!%WQ,IbQ!%WC?HJ!u~6!%Ug7!tR,!%Ug&!tR3!t@,K!t@<HQCc!ul6!%U`-!ul&c!ul/!,h?%!t@0Q!%RP&IbQ!%R95!,bB+Ci!uZ6!%RI7!t@-!%RI%!t@11!%RI2!u@5!%RI-!s~&k!s~/!,`+%!s~-Q!%OS2HR!s~6!%Mw4HS!wZ/!%LC%!s~/!%Kj;!,],'!,ZR,!'bN$!'mw4NO!'mw6O!#@]+!t>+SIe!%M5D!%KI0I^!t|9!%K/3!,Sl2!t|;O!t|8P!t|6!yF%!%Ky$Ie!%KyA!%K_1!,7P-!t]@Q!t]8R!t]8!%LQ<!%L7C!tM;P!tM8Q!tM7!wU$!%L$r!tf;R!tf8S!tf'SIf!%LY,!,3;S!,4y3If!u`%!,3P%!s5$<!v$$Q!%M/{!uq;T!uq8U!uq,gO2SIhf0Q!%JP1!%Fp'IhO2SIi!$uE%!sV%j!%Fi4IiQ!s=$!%CWRIh!%CW,!%@5,!%=#6!u[;U!u[8!%=O$2SIkO2SIl!#T,$mQ!%=[1!%=A2Im!%=A^ImQHjO<SI!'Px$!%<xAImO8SI!%;Q$!%1,3!%<e9!uz;[!uz8\!xW,pO2SIq!%=>QIrQHtO2SIsO2SIt!%<L&InQIt!%<LTIm!%<L'Il!%<E%Q!%<@?IlQHiQHx!$7V%Ik!sR$!%7Z%He!$i{$!'~v~!'~vP!$7]=!$]MB!$_^-!%:jMIu!#Y%,!#XF&D^!,%_$!#D[$H|O!,iv%!s+$!%:G&Iv!%:G5!yT&O!&],~!&],LIl!'z#%Ik!'z#~!'z#_!vc+o!vc%n!}L0d!%Sm/Q!u`-!vn~!vn:!&KQ1O6!%>B&IoQIs!%>B$!~N$Q!%>BHIqf2QH~QI0Q!%3A1!%/Q'IqO2SIw!#92&pO2SIx!%/J~!%/J>!#bX>!#o,2>Q!+|K,!sB2IQ!+}9,!#mrBQf2!#~H$!#l{87QB7O4f3!/Df%!#l&B!+|TD!+{tD!#hDD!#go,!t4;!+zyZDmQ<4!$2+[DnQ<6!sd-!+xC-!#iYm!#hxF]QD^!+w7$!$Sr$!+x_+!#:<$5QIN!#fb48f7!$lx$!$T>/:!$Rf%y!$T>$!s|&BHQI!3@'$!$Ra-;!$Ra&<!s?%:mf>!+xt-7!/5r$Uf9!&VO$IzO!#g\'z!+xt$!0da6!s+A!#g%N!$#~,!%9A++06!4Ya%6n!#fZ'nO1!%9Z3fhfo!%9^2!#5P$!%9^~!%9^3wQIx!%9^T!%/[-!%,T4I<QF9QI]Q2FO2O2O1Q1TQIlO1SI{!%+0,{!%+01{!%+0'1T!#D';V!#D'7W!#G#&|O2SI}O1Q!%+Z4I}QHeQI>!#B?&|Q1!#B?,b!#B?~!#B?MIuQ!#@=,!%+^+!#@=~!#@=U}!#@=&|!#@=~!#@=g70!vc%o!y^0e!#@=~!#@=d!%0Y~!%0Y~!%0Y~Pi3X2Ln!tP$X!+X]&112o!+XZ$13H1112V!uv$o!sL$!+`g'FA!+Vt$!+`[:F=Q!+UA6!$U1~!$U1J!#<u%!%/m8<ff2Q<!$KGb>n!+`FO!#@A9!#O]@n!%/G0!0|R0i!#@aO!#@C7d!%c^$0O2!+aD'!#>e$!=O}%2O2f3O2f5!#>/?!+aX1p!4Vm$!$`/&I!$`/'!s?&!s<'!+ag$>!}f%!$Sc~!$ScG2!{b,!+ag;pB!+aa+!sU$S!sUL!&D/O0!#{f$5!<Ui8p+05mp+05lO2SI!5VJao!%w1&5mQI!5VJB61!%zAY5m!%vu-0!%zA3I!5VJCei3Y2B!+nR$Yi3Z3AM7!wI$Zi3[3AM!wV%[!#6;'0!#6a8i3\3AM5!sS$\!sSE]3AM!#j%$]!sSE^3AM!%G[$^!#7j6!sS1_3AM!z1%_!sSE`3AM!$5P$`!sSEa3AM!$64$a!sS?!+uZ$b3Q!$6C%bi3c3Q2!#FE$c!#:I'!ud<d3Q3!t5%di3e3Q2!#G,$e!#;'Bi3f2Q!x%%f!sREg2Q!tm%gi3h3Q1!t3%h!tmEi3Q2!t4%i!t4Ej3Q2!yW%j!sSEk3Q2!yW%k!sSEl3Q2!yW%l!sSEm3Q2!yW%m!xUEn3Q2!v9%n!sSEo3Q2!yW%o!sSEp3Q2!xH%p!u&Eq3Q1!yJ%q!t$Er2Q!sR%r!t#Es2Q!x[%s!s~C!sF_!{l%t3A01pB213ti3u3Wao!s3$ui3v4Wlb!+{^$vi3w3Ww!s3%wi3x3US8!s3$xi3y3L4!t}%yi3z3L5!ye%z!u^E{3L6!y8%{!sSE|3L7!xc%|!sSE}3L8!x6%}!sSE~3L8!u7%~!x6D403L9!uW$40!t$D414L10!uX$41!sTE24L14!sT%2!sTE34L!#<y%43!sTE44L15!v]$44!sTE54L1!#5'$45!sTE64L16!s4$46!sTE73L1!u,%7!w4E82L!tU%8!sRE93L!#3v$49!sSE:3L4!u%%:!u%E;3L3!vZ%;!sSE<4L1!#9N$4<!tV?!}5$4=2G!sR%=i4>2G1!s2$>!s^+0!s^82i4?3_H!s_%?i4@3SST!s3$@!upEA3SPB!sS$A!sSEB3_H!tb%B!sSEC3_H!vr%C!sSED2_H!sR$D!sREE3SSS!sS$E!sSEF3RTC!sS$F!wEC!#EoN2!8gp%2!8gp;2Zp+02YO2SJ!;IMa!8gp'2ZQJ!5nBB2!8gpZ2!8gp-2!8gp4J!5nBCe!z?'G2A!~1%G!zx?!wf%H2A5!sR$H!sRC!z62!sL?!z/D!z%KI2A!{V%I!sREJ2A!{U%J!z#p!/C9%2>!z#<=p+02<O2SJ!5oJX!;\''?!z#+=QJ1!z#'!;\':A!z#[=!z#/@!z#5!-y^Cei4K3HHIpB214Ki4L3Hfl!s3$Li4M3HKF!s3$Mi4N3HIN!w[$Ni4O4HOU!#5o$O!zWEP5Hstrm!sU$P!xlEQ3H!#6F%Q!sSER3HHD!sS$R!sSES3HPV!sS$S!sSET2HW!sR$T!sREU2H!#6E$U!sREV3Hsp!sS$V!{DCi4W2H!#6q$Wi4X4HGR!vd%Xi4Y2MF!s2$Y!tAEZ3_H!#3M$Z!sSE[3_H!#3N$[!sSE\3_H!#>Y$\!sSC!y>E]3_H3!ss$!#RwC!sL$?!syE^2Zs!sR$^!sxH!#<zC!sL$!#5je2!sL']i4_2MP!s2$!#TcD4`2M!z#%`!tRH?!sLH!ul~!ul1!u:%a4Hsc!s4$4!#VK'1!{h<b4El!4-r$4bi4c3Eh!s3%c!xkEd3Ew!sS%d!sS=i4e3HS!z5%ei4f3HRZ!s3$f!t/Eg2H!#4W$g!u>+0!u>;h3Hsc!sS$hi4i5Hs25!#HO$ii4j3Hs!#;c$ji4k3Hla!s3$ki4l3Q!$hm$4li4m3Q1!|{%mi4n3HRG!s3$ni4o4HSPL!s4$oi4p3HA!~z%pi4q3HDI!s3$qi4r2!tR&ri4s1X!s1$!%Uu$Ui4t2m!t9%ti4u4reg!vZ%uo").
Qed.

(** * The no-run test: f + 0x388 -> the literal (match_length < 3) or the match tally, a1 = match_length *)
Lemma norun_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X -> 0 <= ds_match_length X <= 258 -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0x388)) : word) m s6a_rom)
           (mkst R (ml_pcR (ds_match_length X)) m s6a_rom)
    /\ SREGSR R X /\ K34 regs R /\ getr R 11 = zw (ds_match_length X).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hml Hlk. open_m HDI HAF HSPL.
  pose proof HRG as (((Q8 & Q9 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q18 & Q2) & Q7 & Q28 & Q30)
                     & Q29 & Q12).
  pose proof (ds6a_match_length _ _ _ _ Hsc) as C160. unfold cell in C160.
  unfold ml_pcR. destruct (Z.leb_spec 3 (ds_match_length X)) as [L3|L3].
  - run_gen JPINSR 20%nat [false; false]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 65537); (36%nat, 259)] [ds_lookahead X; ds_match_length X].
    all: try solve [spill_rd | region_sep | bcond_close].
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      split; [unfold DRlA6a_1.SREGSR, DRlA6a_1.TREGSR, DRlA6a_1.FRETR; repeat split; reg1 HR Hfr|];
      split; [k34 Hfr | reg1 HR Hfr]
    end.
  - run_gen JPINSR 20%nat [false; true]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 65537); (36%nat, 259)] [ds_lookahead X; ds_match_length X].
    all: try solve [spill_rd | region_sep | bcond_close].
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      split; [unfold DRlA6a_1.SREGSR, DRlA6a_1.TREGSR, DRlA6a_1.FRETR; repeat split; reg1 HR Hfr|];
      split; [k34 Hfr | reg1 HR Hfr]
    end.
Qed.

End Walk.
End FXG.
