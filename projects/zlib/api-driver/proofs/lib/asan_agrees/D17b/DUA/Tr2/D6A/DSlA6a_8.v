(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 58e993a74bd29b8a920ba0e518cba6f5 *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, the
   dispatch: prev_length read (f + 0x550 -> f + 0x55c), MIN_MATCH <= prev_length && match_length <= prev_length to
   the match arm (f + 0x764) else the match_available test (f + 0x580) to the literal arm (f + 0x598) or the
   match_available arm (f + 0x720); and the lookahead < MIN_MATCH path's setup (f + 0x4c0). U's DeflSlow6u_2 dispatch
   blocks on the ASan code. Kit: DSlA6a_1's (               ). *)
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
Ltac2 kr_t_DSlA6a_8 () := KReplay.lz_vm "#%NwC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DSlA6a_1=DSLOW_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp6DREGSL!z>25Logic2eq00C8!z6UPropExec4getrK!{dD!|y>1Z!|r/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!}3r>ds_prev_length!wD83and00C56Stdlib6ZArith6BinInt1Z2le!vU@1!u&s?ds_match!u'&!vvY7BitsLib2BR!{-g6Segs6a8s6a_segs!#4tqFd!wF<3mul!y,wlit_bufsize!uCrRZ!t~s9ds_windo!|/t7!|/&!s~whead!s~wstrmI!}I?0!wFx_!yA$!t$r<ds_hash!t'$!#8k9x00I!~bU4LibA5ExecF7mstepsF!#9[amkst!#3Rm7s6a_romC>!sye!#<U&83FXG4Walk8disp_pc!#=\qI!#=\6!#Dt+4bool00!uI~_goLK!tMA1!#6J<ad!#6g=div!sC=pow!#:#X9!#=w$Tac6reg_in!u4=list!#?m3!sF31!utB2!#;v`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!#4'e9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#EU7notK!#QLB2!v2`5cell!xUc8p!#?i%!t{<3na!}u?!sE$!#GTf6ZIface7arr_len!sxrge!~[c6p!#B1$!sldhea!{/[Z!#47&z!#47k6p_strm!t_b9zsl_inpu!#?1g<DeflBlkApi6a:zsl_outA!#Uch!#IH+6RZmisc!s{q3CST!uyt5rod!uts3GDo!#>V<sub!t=q<region_facts!#TD=t!zGb6zp_out!t0<6of_natC!#7A;!#TL%!#J/q:cs_out_!#NRu<cs_avail!#@o]!v\'5zp_in!tps8cs!~zm!yi,5dsh_K!szq9dsh_flush!#cSq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}_&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#CC^!{J'8z!#D3&!#PQfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#Ix75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#p3A7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#R#_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#b2<6modulo!#=cY@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_ao!v~q8apart_ijC4!w%&9micromega;ZifyClasses;rew_iff_rev!#9[2Peano2lt!siB5mkrelI!#Z]?!#{m34Znat5Nat2Z6inj_lt!$#+72eq!#he4!sb-9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!z:;>pow_po!t#'!#pk7!$$l$!#~;<:pow!tgJdiv!tg1!vh<:comparison!tI>7!sL%eI!tF5:ZM!x/,!s\$!y~$!$4L=!#jY$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#bIY:FillWinMem5apar!#Y$,5Lists7ListDef3n!$0O3!v@-prod00!#71^!#^B%_free:zr_!#QU%K!tAA1!#7Vf4DS6aAds6a!$100!~:;8leb_spec!v-<8BoolSpec!#3$=3leb!#]5;4andbK!wQ:6Forall02I!#BlX!#wy$8sidecon!w~Y!sn/c_deno!#]&Y!#yW+3mkE!v/<3app!t/c6NoVa!#pXZ!sm,2F0!uadF0'K!x'i5!snY!$<g,4expr02!snj3!snj1!v>j1K!$L>?5Instr;branch_!vpp:!tHT2!sXT6!zHc=symex_read_le!#X/78eq_ind_r!#?f?2!#<wD3!sIE2!#=BH!$/J<9mod_small!#GVA9and_morph!sOB6eq_if!#~<88!#I&$f!t;C6mkapp2!sLB3in!#JG68ZifyInst7Inj_Z_Z!#J$Dapp!#CwE8!sJF5!wWI!xIF7!$9t^3rdnC!}Mc2ed!$'1C1!$XM:?!s<26BvBase=bytes_le_to_Z!#PLg!#V?$Sym6sh0_rd!wlF3!}Q@3!shF6!x/E4!$@/8or00!#@8B1!#?H_9scs!#?Ih=!t^%_of_rev!#RJ73and!t~[!t7,7pins_okI!#9Ah0!{bevv!uJc8vb_go!#Awe8f!soj7rg!so$!#G-_6!#K0$!#gjW!sl5!{Pa7flat_ok!#G,<s!#OOZ!tv'sok!t/@fs!$&3<7div_mo!#ag<=mod_pos_boun!sMBneg!sM25!#;5$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4t5!#Ye:!#?QD5Psatz!#5q7!sO8!sxL4!#6k=3Pol!$`9A3!t6K5!sOK7!vVN1!#9DE7!#9DD5!#9D75False0!#Mwc8!~x&!#3iV!$SA,6acc_in!ska<rng_acc_litZ!$P&x3FRf!t$y4FRsd!y4N3!uW|!#8|Y7!y&%F7accs_ok!sla8run_acc!#{Qh!$VV&5dslCA!{Zc;entry!$so$!u\a<symexF!#c%$!#;]_9sym!$uQ%1!#=<`s!uT$!$^JW!t]8!#^3`3run!$bc=N00!$#4@;bv_unsigned!sPA5bv_eq!#?<`reg!{a]!wG+_reg!#C9dchang!$TPZ!sn-sr_pi!$WdZ!uJ&5sr_i!#B-ainv!vyc4s_pc!sh`9mem!#M8^!v-+_log!#xQ9x01!#[e;tra!wQb6s!$T&]!y,,:!$bC$_sub!t{86!#]b$!sB89False!sE$!$swu!#mp$start!#;ix9noins_pcL!$hNy!t-%!$lsh!$jq+HREGSL!#q}k@!#q},!w3$!#gmi3!ulp9sh_apartS!#\]J>Riscv!sE+8store!#4#[!|?,>!#f~$!su'!#Hc2!$,S%e!$+iEe!#buA7!$-b%!$34<to_na!wwa!#>e&1!#l2i<!#c;U7CatExec6wbytes!#b/RZ_to_le_!sc%!u=c6szwrap!~qy7le4_sxL!$5KpADI_st!%1/-!%02sse!t-1!u6pB!u6%!$#1/!u7r@se!t/2!u8p@!wH-!t4$!#;Ws!wG+!t,%!u4f!$O+,9AF_!}2&!}t]D!vw%_!}Ef!$F=%;sub_frang!sobA!so-_later!su`@!su/her!%5#q7DI_eqst!$q_l3arr!stf4Prog3blk!%I&r5cstrm00K!s~r!%J&11!xdacell_write_other".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*              #[local] per the lead's GLOBAL-LEAKS        (class A,                ) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DSlA6a_1.
Import DSlA6a_1.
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
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := DSLOW_FRAME6a.
Local Abbreviation FR := DSLOW_FR6a.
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
Lemma FRf : rng RNG (sp - 5088) 5088.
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

(*             (C5 relabel): r2's shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals); lia
   cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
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
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

(*             speed (C5             ,    ): the computed frame-offset branch before the two lia same-cell branches (each frame store paid two failing full-context lia before it) *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSLOW_FRAME6a in H.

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
  unfold DSLOW_FR6a, DSLOW_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSLOW_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L256 & L240 & L232 & L216 & L208 & L224 & L80 & L8 & L56 & L88 & L104 & L0 & L200
                      & L112 & L64 & L40 & L192 & L136 & L128 & L120 & L160 & L152 & L184 & L176 & L168 & L48
                      & L144 & L72);
  unfold cell in L96, L256, L240, L232, L216, L208, L224, L80, L8, L56, L88, L104, L0, L200, L112, L64, L40, L192,
    L136, L128, L120, L160, L152, L184, L176, L168, L48, L144, L72;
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


Local Abbreviation FRMSL := (DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (DSlA6a_1.LREGSL S sp).
Local Abbreviation DREGSL := (DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (DSlA6a_1.FNREGSL S sp).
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DSlA6a_1.SPLL in K;
  destruct K as (K96 & K256 & K240 & K232 & K216 & K208 & K224 & K80 & K8 & K56 & K88 & K104 & K0 & K200
                 & K112 & K64 & K40 & K192 & K136 & K128 & K120 & K160 & K152 & K184 & K176 & K168 & K48
                 & K144 & K72).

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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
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
        (*             speed (C5,    ): a frame store (its address mentions sp) tries the frame lemma first; any other
           store the GDo lemma first; the 11-15 first alternative stays as the last fallback *)
        first [ lazymatch a with context [sp] => idtac end; pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
              | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DSlA6a_1.SPLL; repeat split; frame_cells|];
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

(* IREGSL as pins *)
Definition IPINS8 : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164));
   (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (6, EShr (EAdd (EVar 32%nat) (ELit 172)) 3); (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3);
   (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3); (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3);
   (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3); (7, EShr (EAdd (EVar 32%nat) (ELit 160)) 3)].

(* DREGSL as pins *)
Definition DPINS8 : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (9, EAdd (EVar 32%nat) (ELit 172)); (23, ELit 2147450880);
   (26, EAdd (EVar 32%nat) (ELit 184)); (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176));
   (5, EAdd (EVar 32%nat) (ELit 164)); (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (6, EShr (EAdd (EVar 32%nat) (ELit 172)) 3); (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3);
   (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3); (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3);
   (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3); (7, EShr (EAdd (EVar 32%nat) (ELit 160)) 3);
   (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880));
   (8, EAdd (EShr (EAdd (EVar 32%nat) (ELit 184)) 3) (ELit 2147450880));
   (18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 176)) 3) (ELit 2147450880))].

Local Ltac nost_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    repeat match goal with |- _ /\ _ => split end;
    first [ unfold DSlA6a_1.DREGSL, DSlA6a_1.IREGSL, DSlA6a_1.HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr
          | let Hc := fresh "Hc" in intros Hc; discriminate Hc | intros _; reg1 HR Hfr ]
  end.

(** * f + 0x550 -> f + 0x55c: prev_length (a3) *)
Lemma disp0_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> DREGSL regs -> 0 <= ds_prev_length X <= 258 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x550)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_slow + 0x55c)) : word) m s6a_rom)
    /\ DREGSL R /\ getr R 13 = zw (ds_prev_length X)
    /\ (forall r : reg, reg_in r [10; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hpl. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q9 & Q23 & Q26 & Q17 & Q16 & Q5 & Q2 & Q19 & Q22 & Q6 & Q25 & Q27 & Q20
                     & Q21 & Q7 & Q24 & Q8 & Q18).
  pose proof (ds6a_prev_length _ _ _ _ Hsc) as C184. unfold cell in C184.
  run_gen DPINS8 10%nat [false] [RVal (ELit 0); RVal (EVar 35%nat)] [(35%nat, 259)] [ds_prev_length X].
  all: try solve [spill_rd | region_sep | bcond_close].
  nost_fin.
Qed.

(** * f + 0x55c -> the match arm (f + 0x764) or the match_available test (f + 0x580) *)
Definition disp_goL (X : deflate_state) : bool := (3 <=? ds_prev_length X) && (ds_match_length X <=? ds_prev_length X).
Definition disp_pcL (X : deflate_state) : word :=
  if disp_goL X then ((waddr! (AddrA.f_deflate_slow + 0x760)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x580)) : word).

Lemma disp1_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> DREGSL regs -> getr regs 13 = zw (ds_prev_length X) ->
  0 <= ds_prev_length X <= 258 -> 0 <= ds_match_length X <= 258 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x55c)) : word) m s6a_rom)
           (mkst R (disp_pcL X) m s6a_rom)
    /\ IREGSL R /\ getr R 13 = zw (ds_prev_length X)
    /\ (disp_goL X = true -> getr R 12 = zw ((S + 160) / 2 ^ 3 + 2147450880))
    /\ (forall r : reg, reg_in r [8; 10; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_8 ()) [] "#:U4p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg008:S1Ef2f1f0O<g009RS1F!s]:Q1DQ1Ef2O8g00:fS1G!sO%5flush!sI$f3O4g00<8S1H!sC%2spf6O3g00=LS1I!uM%=fS1Jf7g00>gS1KQ!vW$?JS1LQ11!vH$1!vK+MO1S1NO1S1Og00?hS1Pg00@DS1QQ15Q1OO2dO3O2g00@gS1Rg00AkS1Sf4O1O1!tH$CJS1Tg00CeS1Ug00DAS1VQ1Sf5O1O2Q1U!s2&Q1L!tK'!wU$W!tP%XO2O2Q1T!sO$Vg00D_S1Yf6!sc+!s2$Q!sN%f6Q!wJH!vk&9f8f7O<Q!tn$F?S1Zg00G@S1[!t['!s%/1!s+1!s//!s5+!vN$\O1S1]!uw$!s$&S1^!s,%_!s</!s9%`!t::1Q!sT7a!th=!s/%^!sZ3!s^%bg00HT!v,=O6S1c!vR1g00IeS1dg00JBS1e!sV$!wn&!|S$fO2S1gf9f8O;!vb%KaS1h!wFM:f9g00M2S1if8O1g00NLS1j!s2&OdS1k!s2&Q<S1lf8O1O?!xz$Ig00RTS1mg00S2S1nf8O1Q1n!tr&O3!sL%Q!sG$TLS1o!sG%o!sG-IQ1mQ1e!s?%!uT'O3O2O2!{7$UiS1pQ1>!s%$Tg00VCS1qQ1[p,3RNGg00WKS1rp,2fxf=Q1KQ1<!wd7!wj2!s584O1S1sO1S1tO1S1uO1S1v!x&'w!x5,x!xF3yQ1PO3S1zf;g00XLS1{O5Q!td'0g00Y_S1|f:O1f;Q1{O5O4!uD%[>S1}!#3,+0O3S1~!vU'=Q1Jf0!uJ$5Q1O!t3%20O2S21Q1RQ1Sf:!tQ$3!wU+\RS22g00]2S23f:!w}$^QS24!w2&!sy$1!sy'LQ1\O1!s~&5O2Q1Rg00_1S26g00_NS27Q26p,1S!vq'!v,$S28O2S29g00_kS2:!sC'!#4]$2;Q!#4s%!s6&<O2S2=O2S2>!w`=!s%;1!s%O!t?&?O1S2@O1S2AO1S2BO!}A4O1S2C!s=7!sE,D!s,%EO2S2FO1S2GO3S2H!#9k$Q16Q15O1S2IQ1IQ!w9$`HS2J!x[$aOS2KQ2I!w,-8O1S2L!w0&MQ!sE3s!wL+N!sB&25!sK4!v+%7O1S2OO1S2PO1S2Q!s^&Rg00aoS2SQ2IO1O3S2TO3O3O3S2U!|W$bOS2VO3S2W!xw,2f1O2S2XQ1Jf?f1O2O3!uV%i201rpB1120!}@%O2i211RpB0121O2f0Q1ZQ1[Q1`Q1aQ1bQ!#4f2Q1gf;f:O;!zY$!#4=M=f<Q1if;O1Q1j!s,%k!s,%lf;!#4%+Q1mQ1n!s?%!#3w5Q1o!sB%!#3r6;!#3r6!tvS>f=Q1if<!tv%!s,$k!s,%lf<!tv4<!tv><!tv;<!tv5Q!#5c,Q!#5^,!#3s'AQ1zf?Q!#4/0Q1|f>O1!s>&O4!sc$!#3m,!#3U'>!{d$!tm'22Q23f>O1Q24O3Q!{c+2IQ!y\+!yS%C!yS/!yN1!yI/!v}N@f?Q1i!tK$1j!s,%k!s,%l!tt$!v}1?!v}>?!v};?!v}7!s{-@!s{>@!s{;@!s{3!wxDEQ1zfC!wx6BO1!s>&!wx>B!wx6B!wxFG!wxI!v&'B!v&>C!v&;C!v&5!s]-D!s];D!s]1!v_DIQ1zfG!v_6FO1!s>&!v_>F!v_6F!v_FK!v_Oo!sy$!ud8G!ud1g00bo!#6XCIfHf=!#GZ&d4S2Y!sY/fI!sR'fHO8!sK%e?S2ZQ1[!sB%fH!#?g&fIS2[fHO1!s5%g`S2\!sM'p!sM,hiS2]!tY+fI!vO$g00j0S2^!sz%g00k4S2_!vj%2^fIg00l<S2`p,1pO1Q1gO3!#Lk$mIS2a!uy$A!sw&0O1g00mbS2bQ1@O1S2cO3O1S2dQ!sP'!w8$1Q!s?%!#:E&21x!wB$!w@&!s$'!tP$!v21J!v2+I!v2$Q!v,%!s=$fI!y7%2[fI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{XDNQ1zfL!{X6KO1!s>&!{X>K!{X6K!{XFP!{XH!w=2L!w=+K!w=/M!w=$L!w=+L!w=/M!sV$L!w=5M!w++M!w=3M!w=AO!w=H!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!y%DRQ1zfP!y%6OO1!s>&!y%>O!y%6O!y%FT!y%I!vs$P!vs$O!vs+P!vs/Q!vs$P!vs5Q!vb+Q!vs3Q!vsAS!vsF!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!xJDVQ1zfT!xJ6SO1!s>&!xJ>S!xJ6S!xJFX!xJI[!ss$!v^+U!v^$T!v^5U!vM+U!v^3U!v^AW!v^D!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!x%DZQ1zfX!x%6WO1!s>&!x%>W!x%6W!x%F\!x%I!vR$X!vR$W!vR5Y!vA+Y!vR3Y!vRA[!vRB!t61Z!s}+Z!t63Z!t6A\!t6>!w`D^Q1zf\!w`6[O1!s>&!w`>[!w`6[!w`F`!w`I!v=-\!v++]!v=3]!v=A_!v=@!sh$^!sy3^!syA`!sy<!w6DbQ1zf`!w66_O1!s>&!w6>_!w66_!w6Fd!w6I^f`!v$3a!v$Ac!v$>!sf$b!sfAd!sf:!vfDfQ1zfd!vf6cO1!s>&!vf>c!vf6c!vfFh!vfKd!umAg!um:fV!#UtOgffQ1ifeO1Q1j!s,%k!s,%lfe!#Ut%g00nDS2eQ1[fgg00oGS2f!ti'LQ13O1g010OS2gg010nS2h!s8$1MS2iQ1mQ1iffO1O2g012_S2j!s:/O7!xU$!t''141S2k!t'&2;Q2g!s%$h!#az$lQ!sw&j!sc%Q!sr&j!sr957S2m!sr-!se+k!se1k!se-g016=S2n!sj'7HS2o!sj%!v`&1SQ1l!sX$6!sV%8NS2p!sV$!sH$!sD'4!sD%9WS2q!sA23!sA%;3S2r!wrMhfg!sg'<g01<HS2s!sK$!vk&!u~&!uF&!sQ'5!yu'!#7sGkQ1zfi!{{6hO1!s>&!{{>h!{{6h!{{Fm!{{I!xG$iQ!z;3!y8'!xL'i!tV$!xL+!s5&!y3/jQ!yz0!ym-i!ym1i!s`6!yh:!s`0k!s`0n!s`&!y^7i!y^&Q!yY%j!y>+i!yY&Q2q!s<2!#6W$!yONkfj!sb'<Q!yJ-i!yJ%!s,$!u$$!sL'!yJ2!us'k!vU<j!vU1j!vU3k!vU<!s`0k!s`0n!s`&!vU7j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!|wNoQ1zfm!|w6lO1!s>&!|w>l!|w6l!|wFq!|wNm!x\<l!x\1l!x\3n!x\<m!x\1m!x\3n!x\9m!x\1n!xF+m!x\-!s<1!x\Tofn!sb'!x\0m!x\%!s,$!u$$!sL'5!|17o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{MLsQ1zfq!{M6pO1!s>&!{M>p!{M6p!{MFu!{MNq!wx<p!wx1p!wx3r!wx9q!wx1r!wb+q!wx-!s<1!wxTsfr!sb'!wx0q!wx%!s,$k!s,%!sL%5!zi0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$k!s,%!sL%5!z,JwQ1zfu!z,6tO1!s>&!z,>t!z,6t!z,Fy!z,I!w<$u!w<9t!w<1v!v~+u!w<-!s<1!w<Twfv!sb'!w<0u!w<%!s,$k!s,%!sL%5!yI-!te$w!tO+v!te-!s<1!teT!w|$!sb%!te0v!te%!s,$k!s,%!sL%5!xyH{Q1zfy!xy6xO1!s>&!xy>x!xy6x!xyF}!xyI!vl$y!vV+x!vl-z!s<+y!vlW{fz!sb'!vl0y!vl%!s,$k!s,%!sL%5!xQ+qf{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$k!s,%!sL%5!x6Ep+01@Q1zf}!x96|O1!s>&!x9>|!x96|!x9Ep+01B!x<Iqf}!vW+|!vWV!uZ$f~Q1lf}!vZ3}!vZ%!s,$k!s,%!sL%5!w|&!t5QA!vn&lf~!t83~!t8%!s,$k!s,%!sL%5!wjGDQ1z!vQ$!wm5!tF$O1!sD,!ws=!sQ&!wv3!s=&!wyGF!wyI!vTQC!u2&l!tn'!#~o$1=ZS2t!sG$O1Q1T!sz&!s6+Q2]g01?1S2u!t1@!t#&BO1O8!vj$!si%!y]%^!s3$g01@CS2v!s\'O2S2wQ1DO!#[_2p+01E!#g]@!xb,!ty+j!s0+k!s0+l!s0&!xnIH!xn&F!xn9E!xn%F!xnFE!xn9E!xnIJ!xnE!sB%f0Q!x&%E!x&2F!x&'Q!w}IE!w}'G!sd%!w}-FQ!wk=H!#lJB!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#i]>!yK1G!yK+G!yK+G!yK+G!yKKL!yK&J!yK9I!yK%J!yKFI!yK9I!yKIN!yKM!w\,I!w\RI!w\'K!uK$!w\/J!w\>L!#n;B!tNKJ!tN'L!tS$!tN/K!tN>M!#kf<!y&1K!y&+K!y&+K!y&+K!y&KP!y&&N!y&9M!y&%N!y&FM!y&9M!y&IR!#3ON!wJKL!wJ'N!tX%!wJ-N!wJ>P!#p2Ap+01O!sf>Q!#p2:!x01O!x0+O!x0+O!x0+O!x0KT!x0&R!x09Q!x0%R!x0FQ!x09Q!x0IV!x0O!vb$Q!vb>T!vbIR!vb+R!vb+R!vb+RO1O5g01@`!#?fB!$cO'ra!#?s-,2HHO<!v/$!$a:$D!sD$O2Q1U!sN%2:Q!$UO$2BO1S2xO2S2yO2S2zO2S2{!sa-Vp,1SO2S2|Q1U!$V]1!$UM-!$`u14O1S2}O1S2~O1S30!wj$!s$-S31O2S32Q!tE$33O2S3!xT%Tg01B;S35Q1V!#l4'!u1$Q26!#lE,d!u8$!$Fc'2S36O!su%O2S37!u9/!#c&'!sm,!#c;&!s[08!s[1m!s[3m!tJ1o!tJ-9!sm-:!sm1`!sm3!#wX,!s[,;!s[1o!s[3!s7&!wA32?O1S3<O1S3=O1S3>O1S3!s:$@!t'-A!t'/g01BWS3B!y_$!t1-!s8+Q26g01C]S3Cg01D=S3DQ1mg01D]Q1l!uk'!um$EO1S3Fg01F8!sA/S3GO2S3HO2S3I!tT+J!tQ/GUS3K!tQ,35!tQ$!s8'!#_F$g01HZ!tA3LO2S3M!s{+NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3U!#5X%{Q3U!#4IFY!#4I%W!#4I8V!#4I$W!#4IEV!#4I8V!#4IH[!#KlH!uM%TQ34Q3T!uVG]!uV&[!uV9Z!uV%[!uVFZ!uV9Z!uVI_!uVH!uM&TQ37Q3S!uVGa!uV&_!uV9^!uV%_!uVF^!uV9^!uVIc!uVI!uM%TQ38Q3R!uVGe!uV&c!uV9b!uV%c!uVFb!uV9b!uVIg!uVI!uM%TQ3:Q3Q!uVGi!uV&g!uV9f!uV%g!uVFf!uV9f!uVIk!uVI!uM%TQ3;Q3P!uVGm!uV&k!uV9j!uV%k!uVFj!uV9j!uVIo!uVI!uM%TQ3AQ3O!uVF21!uV&o!uV9n!uV%o!uVFn!uV9n!uVH23!uVI!uM%TQ3JQ3N!uVG5!uV%23!uV822!uV$!sD&!uV@22!uV822!uVI7!uVIJQ3Ng01J3!#D|dUQ1VQ1E!#>q$1EQ1DO2O2g01KG!t'i!sN'O2S3VQ1U!s6'Q1L!#E&$3WO2S3X!tC$L_!tC]A!tC'g01N5S3YQ2w!#GF611Q!#F@$ZO1S3[O2S3\O2S3]!tP$OH!tPUL!$v3>2OO1S3^O1S3!%$W43`!u3,S3a!#GQ$PdS3bQ!#a&&3`O2S3c!s-&d!{=$bp,1Sg01R5S3eO2S3f!s=%!#Gr+36O2S3g!s='!#GB-S3h!s='!#F|&39O2S3i!s='!#FL-S3j!s='!#F-%g01S9S3kO2S3lQ3b!#E<,!#DM$mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3t!sz$dQ3s!}TG=!}T&;!}T9:!}T%;!}TF:!}T9:!}TI?!}TI!uM%TQ3fQ3r!uVGA!uV&?!uV9>!uV%?!uVF>!uV9>!uVI!$sKH!uM&TQ3gQ3q!uVGE!uV&C!uV9B!uV%C!uVFB!uV9B!uVI!$q%H!uM&TQ3hQ3p!uVGI!uV&G!uV9F!uV%G!uVFF!uV9F!uVI!$oxH!uM&TQ3iQ3o!uVGM!uV&K!uV9J!uV%K!uVFJ!uV9J!uVIO!uVI!uM%TQ3jQ3n!uVGQ!uV&O!uV9N!uV%O!uVFN!uV9N!uVIS!uVI!uM%TQ3lQ3m!uVGU!uV&S!uV9R!uV%S!uVFR!uV9R!uVIW!uVIlQ3m!s|$Q!%CM<!#<#$+02U!$v^%1TAS3up+02VO!$vI$1UXS3vQ1[!s;$p,1SQ3e!uU%!s=,!#;x/!sB4k!sB>!#<&,!sB4!#</,!sB4!#[<&3k!w1&m!s%$U!#<5+f1O2S3w!#Zb$!%2A%3xQ3IO2S3yQ35Q1Vf2O2S3zg01VeS3{!t,&[f4f3O4!w#%S3|!w0+000i234len'!w>$3i242P!s2%4!vL%X1S3}!tu,!#yh&EO2S3~Q2v!w9%O2S40O!sY&YAS41!w9,!uA-K!uA/42!s:$xQ3MO2S43Q!tg1!t_%!tY/Z]S44!we5!z5$!s?+!$X30!s?,!#?t/3!vL%Q3LO2S45!sK&W!#]+,3L!zO'!zI'!s$5!|rGZ!|r&X!|r9W!|r%X!|rFW!|r9W!|rI!$hHH!|8%X!w}%!z\+Y!|39Y!|3>Y!|3>Y!|3>Y!|3>Y!|3;3wQ3yQ3zQ!{W+^!{W046!yn>Q!{D+YQ3~Q!{+&Q!{#%Y!{#/42Q43Q!ssA!y_%Y!z^;Y!z^;Y!z^3!zS+Z!zST!vQ-Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$17!x$HZ!x$5Z!x$67!x$EZ!x$;Z!x$;Z!x$<[!x$P!#3SF^!#3S%\!#3S8[!#3S$\!#3SE[!#3S8[!#3SH!$p;H!xm+\!zD9]!zD>]!zD>]!zD>]!zD>]!zDMb!zD18!zDH]!zD5]!zD68!zDE]!zD;]!zD;]!zD<^!zDR!vO-^!wg>^!wg>^!wg>^!wg>^!wgMc!wg19!wgH^!wg5^!wg69!wgE^!wg;^!wg;^!wg<_!wgN!#3'Fb!#3'%`!#3'8_!#3'$`!#3'E_!#3'8_!#3'Hd!#3'P`!z'>a!z'>a!z'>a!z'>a!z'Mf!z'1:!z'Ha!z'5a!z'6:!z'Ea!z';a!z';a!z'<b!z'P!vM-b!wI>b!wI>b!wI>b!wIMg!wI1;!wIHb!wI5b!wI6;!wIEb!wI;b!wI;b!wI<c!wIL!~LGf!~L&d!~L9c!~L%d!~LFc!~L9c!~LIh!~LQd!ye>e!ye>e!ye>e!yeMj!ye1<!yeHe!ye5e!ye6<!yeEe!ye;e!ye;e!ye<f!yeN!vK-f!w'>f!w'>f!w'Mk!w'1=!w'Hf!w'5f!w'6=!w'Ef!w';f!w';f!w'<g!w'J!}hGj!}h&h!}h9g!}h%h!}hFg!}h9g!}hIl!}hQh!yG>i!yG>i!yGMn!yG1>!yGHi!yG5i!yG6>!yGEi!yG;i!yG;i!yG<j!yGL!vI-j!ve>j!veMo!ve1?!veHj!ve5j!ve6?!veEj!ve;j!ve;j!ve<k!veH!}+Gn!}+&l!}+9k!}+%l!}+Fk!}+9k!}+H30!}+Ql!y%>m!y%L32!y%1@!y%Hm!y%5m!y%6@!y%Em!y%;m!y%;m!y%<n!y%J!vG-n!vGM3!vG1A!vGHn!vG5n!vG6A!vGEn!vG;n!vG;n!vG<o!vGF!|HF32!|H%30!|H9o!|H$!sD&!|HAo!|H9o!|HI4!|HP30!xcM6!xc1B!xcG31!xc431!xc6B!xcD31!xc:31!xc:31!xc;32!xcFg01\1!~w'g01]Kg01]f!s8'!|K$g01_8!s83`F!s\-aKQ2Kg01baS4Cg01ceg01diQ1<g01eOO2O1Q2SQ4CO1O3!vD$g01f\!sw%1g01h5!s2&!td%fIO3!uZ$g01iMS4D!t:-jOS4E!%HJ&!s%/lO1S4FO1S4GO1S4HO1S4IO1S4JO1S4Kg01k_S4LO5Q!sv,Q4LQ!sA$loS4M!$uN&!sF+3Q4EQ4KQ!s\13!s\%Q4MO!$]JF37!|C&5!|C834!|C%5!|CE34!|C834!|CI9!|CH!u]+5!us86!us-!v'%!&@m5!ul$!{t&!s_'8Q26!#y%+!$:m,!$[+$S4NO1S4OO1S4PO2S4Q!$;:0!sD$R!sP%SO1O2S4TQ4K!$>8'5!t;5!si0;O1S4UO1S4V!sd%WQ4K!$]/,!sB%XO2S4Y!ssD!$Y:$@O1S4ZO1S4[O1S4\!wc$2S4]!t$1!sW,P!u5%!&?G$4_O2S4`!t:G1Q3<O1S4a!t0$!t4&b!t48!$>P$8O1S4c!sT'S4dO2S4e!t9I!w0%f!t9/g!vI2\O1S4hO2S4i!sz@!wo$!sh$j!sh-3@O2S4k!s`@3?!s`'l!vk;}O1S4m!uV%nO1S4oO2S4p!s}>vO1S4qO2S4r!s{:12Q1!uS$sO1S4tO1S4u!t0%vO2S4w!t':2LO2S4x!s{;!&E6'S4yO2S4z!tr=3>!ul%{!sr;!&?s&!$Cn32S4|!s~=4uO1S4}O2S4~Q4KQ1LQ2CO1S50!sZ:!wk$51!vF>1Q4N!tP252!tP;VO2S53!tH'?O1S54!sR:!vB$55!tH%Q!&?B3!tH%m!vq+56O2S57Q2=O2S58Q2EO2S59!t';hO2S5:!|I:!#3f$!uC';!ya>;O1S5<O2S5=!vA:3!&IT'S5>O2S5?!su>u!t@%@!v?&11!s%Q!&@4@!tT'A!v2;vO2S5BQ4Kp,1S!sK;_O2S5C!uc-!yd$5D!#3[E!#48+O2S5E!#4f<4O!t~/FO2S5G!t^;XO2S5H!z^=!sr1IO2S5J!}u;8O2S5K!}%>sO1S5L!su,MO2S5N!su:!x]%OQ4KQ57!}I>NO1S5PO2S5Q!tI$9!vi@4n!tI%RO2S5S!tz-!s8%T!t[;!ty$U!w:;t!uJ,!}Y$W!t~>t!x-%X!xr/qO2S5!#;v:4oO2S5Z!tJ:!vn/[O2S5\!#?M-!tG/^!tG%!#<E-!vV%^!%[S0!s$M!#C<F<!#C<%:!#C<89!#C<$:!#C<E9!u]$!#C<39!#C<H>!#C<P:Q!#AN>;Q!#A-$!#@r3;Q!#@E$!#?w3;Q!#?P$!#>}3;Q!#>V$!#>B3;Q!#>,$!#=y3;Q!#=d$!#=;3;Q!#=$$!#<O3;Q!#<D$!#;y3;Q!#;i$!#;:3;Q!#;#$!#:w3;Q!#:l$!#:B3;Q!#:7$!#:/3;Q!#9|$!#9C3;Q!#98$!#8p3;Q!#8]$!#8:3;Q!#8&$!#7&3;Q!#6w:;Q!#6l$!#6`3;Q!#6A$!#5q3;Q!#5f$!#5>3;Q!#53$!#4`3;Q!#4U9;Q!#4B9;Q!#4&$!#3v3;Q!#3k$!#3H3;Q!#38$!#3+3;Q!~y%!~V1;Q!~F%!~:_!t3-<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V<<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V;<!{V8<!{Vb!#:hF@!#:h%>!#:h8=!#:h$>!#:hE=!#:h8=!#:hHB!#:hP>!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r<?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r;?!}r8?!}rd!t1-@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;<@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;;@!{;8@!{;`!#:,F!%_t%3!%_t83!%_t$3!%_tE3!%_t83!%_tH3F!#:,PB!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W<C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W;C!}W8C!}Wb!t/-D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx<D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx;D!zx8D!zx^!#9OF!%lU%3!%lU83!%lU$3!%lUE3!%lU83!%lUH3J!#9OPF!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<<G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<;G!}<8G!}<`!t,-H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z]<H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z];H!z]8H!z]\!#8qF!%w{%3!%w{83!%w{$3!%w{E3!%w{83!%w{H3N!#8qPJ!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y<K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y;K!|y8K!|y^!t'-L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB<L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB;L!zB8L!zBZ!#8;F!&'4%3!&'483!&'4$3!&'4E3!&'483!&'4H3R!#8;PN!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^<O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^;O!|^8O!|^\!t%-P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#<P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#;P!z#8P!z#X!#7]F!&6a%3!&6a83!&6a$3!&6aE3!&6a83!&6aH3V!#7]PR!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C<S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C;S!|C8S!|CZ!t#-T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd<T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd;T!yd8T!ydV!#7#FX!#7#%V!#7#8U!#7#$V!#7#EU!#7#8U!#7#HZ!#7#PV!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$<W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$;W!|$8W!|$X!s}-X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI<X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI;X!yI8X!yIT!#6IF\!#6I%Z!#6I8Y!#6I$Z!#6IEY!#6I8Y!#6IH^!#6IPZ!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e<[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e;[!{e8[!{eV!s{-\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-<\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-;\!y-8\!y-R!#5kF`!#5k%^!#5k8]!#5k$^!#5kE]!#5k8]!#5kHb!#5kP^!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J<_!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J;_!{J8_!{JT!sy-`!xk;`!xk;`!xk;`!xk;`!xk;`!xk;`!xk;`!xk<`!xk;`!xk;`!xk;`!xk;`!xk;`!xk;`!xk;`!xk;`!xk;`!xk8`!xkP!#55Fd!#55%b!#558a!#55$b!#55Ea!#558a!#55Hf!#55Pb!{/;c!{/;c!{/;c!{/;c!{/;c!{/;c!{/;c!{/<c!{/;c!{/;c!{/;c!{/;c!{/;c!{/;c!{/;c!{/;c!{/;c!{/8c!{/R!sw-d!xP;d!xP;d!xP;d!xP;d!xP;d!xP;d!xP<d!xP;d!xP;d!xP;d!xP;d!xP;d!xP;d!xP;d!xP;d!xP;d!xP8d!xPN!#4WFh!#4W%f!#4W8e!#4W$f!#4WEe!#4W8e!#4WHj!#4WPf!zl;g!zl;g!zl;g!zl;g!zl;g!zl;g!zl<g!zl;g!zl;g!zl;g!zl;g!zl;g!zl;g!zl;g!zl;g!zl;g!zl8g!zlP!su-h!x5;h!x5;h!x5;h!x5;h!x5;h!x5<h!x5;h!x5;h!x5;h!x5;h!x5;h!x5;h!x5;h!x5;h!x5;h!x58h!x5L!#3yFl!#3y%j!#3y8i!#3y$j!#3yEi!#3y8i!#3yHn!#3yPj!zQ;k!zQ;k!zQ;k!zQ;k!zQ;k!zQ<k!zQ;k!zQ;k!zQ;k!zQ;k!zQ;k!zQ;k!zQ;k!zQ;k!zQ;k!zQ8k!zQN!ss-l!wr;l!wr;l!wr;l!wr;l!wr<l!wr;l!wr;l!wr;l!wr;l!wr;l!wr;l!wr;l!wr;l!wr;l!wr8l!wrJ!#3CE40!#3C%n!#3C8m!#3C$n!#3CEm!#3C8m!#3CG42!#3CPn!z6;o!z6;o!z6;o!z6;o!z6<o!z6;o!z6;o!z6;o!z6;o!z6;o!z6;o!z6;o!z6;o!z6;o!z68o!z6L!sq,40!wW:40!wW:40!wW:40!wW;40!wW:40!wW:40!wW:40!wW:40!wW:40!wW:40!wW:40!wW:40!wW:40!wW740!wWH!~eG4!~e%42!~e841!~e$!sD&!~e@41!~e841!~eI6!~eP42!ys;3!ys;3!ys;3!ys<3!ys;3!ys;3!ys;3!ys;3!ys;3!ys;3!ys;3!ys;3!ys;3!ys83!ysJ!so-4!w<;4!w<;4!w<<4!w<;4!w<;4!w<;4!w<;4!w<;4!w<;4!w<;4!w<;4!w<;4!w<84!w<F!~/G8!~/&6!~/95!~/%6!~/F5!~/95!~/I:!~/Q6!yX;7!yX;7!yX<7!yX;7!yX;7!yX;7!yX;7!yX;7!yX;7!yX;7!yX;7!yX;7!yX87!yXH!sm-8!vy;8!vy<8!vy;8!vy;8!vy;8!vy;8!vy;8!vy;8!vy;8!vy;8!vy;8!vy88!vyD!}QG!%hS%4!%hS84!%hS$4!%hSE4!%hS84!%hSH4!%hSP4:!y=;!%cv;4!%cv:4!%cv:4!%cv:4!%cv:4!%cv:4!%cv:4!%cv:4!%cv:4!%cv:4!%cv74!%cvD!sk0!%^~;4!%^~:4!%^~:4!%^~:4!%^~:4!%^~:4!%^~:4!%^~:4!%^~:4!%^~:4!%^~74!%^~B!|sG!%^^%4!%^^84!%^^$4!%^^E4!%^^84!%^^H4!%^^P4>!xz<!%Z-:4!%Z-:4!%Z-:4!%Z-:4!%Z-:4!%Z-:4!%Z-:4!%Z-:4!%Z-:4!%Z-74!%Z-B!si0!%U5:4!%U5:4!%U5:4!%U5:4!%U5:4!%U5:4!%U5:4!%U5:4!%U5:4!%U574!%U5@!|<G!%Tm%4!%Tm84!%Tm$4!%TmE4!%Tm84!%TmH4!%TmP4B!x^;!%P<:4!%P<:4!%P<:4!%P<:4!%P<:4!%P<:4!%P<:4!%P<:4!%P<74!%P<@!sg0!%KC:4!%KC:4!%KC:4!%KC:4!%KC:4!%KC:4!%KC:4!%KC:4!%KC74!%KC>!{]G!%J{%4!%J{84!%J{$4!%J{E4!%J{84!%J{H4!%J{P4F!xC;!%FJ:4!%FJ:4!%FJ:4!%FJ:4!%FJ:4!%FJ:4!%FJ:4!%FJ74!%FJ>!se0!%AQ:4!%AQ:4!%AQ:4!%AQ:4!%AQ:4!%AQ:4!%AQ:4!%AQ74!%AQ<!{#G!%A1%4!%A184!%A1$4!%A1E4!%A184!%A1H4!%A1P4J!x$;!%<X:4!%<X:4!%<X:4!%<X:4!%<X:4!%<X:4!%<X74!%<X<!sc0!%7_:4!%7_:4!%7_:4!%7_:4!%7_:4!%7_:4!%7_74!%7_:!zIG!%7?%4!%7?84!%7?$4!%7?E4!%7?84!%7?H4!%7?P4N!we;!%2f:4!%2f:4!%2f:4!%2f:4!%2f:4!%2f74!%2f:!sa0!%,m:4!%,m:4!%,m:4!%,m:4!%,m:4!%,m74!%,m8!ykG!%,M%4!%,M84!%,M$4!%,ME4!%,M84!%,MH4!%,MP4R!wJ;!%$t:4!%$t:4!%$t:4!%$t:4!%$t74!%$t8!s_0!${{:4!${{:4!${{:4!${{:4!${{74!${{6!y5G!${[%4!${[84!${[$4!${[E4!${[84!${[H4!${[P4V!w/;!$w&:4!$w&:4!$w&:4!$w&74!$w&6!s]0!$r1:4!$r1:4!$r1:4!$r174!$r14!xWG!$qi%4!$qi84!$qi$4!$qiE4!$qi84!$qiH4!$qiP4Z!vl;!$m8:4!$m8:4!$m874!$m84!s[0!$h?:4!$h?:4!$h?74!$h?2!wyG!$gw%4!$gw84!$gw$4!$gwE4!$gw84!$gwH4!$gwP4^!vQ;!$cF:4!$cF74!$cF2!sY0!$^M:4!$^M74!$^M0!wCG!$^,%4!$^,84!$^,$4!$^,E4!$^,84!$^,H4!$^,P4b!v6;!$YT74!$YT0!sW0!$T[74!$T[-!veG!$T;%4!$T;84!$T;$4!$T;E4!$T;84!$T;H4!$T;P4f!us8!$Ob-g01n;p!'u9%g01oNp!+3CR!+2`'HO<O!,nT%g020bS5_p,1S!&og$5`Q1VO3g021B!sp&3HWF!wt%1U!&cN&VO1S5aO!,s0-!+7~$!s5'!&fH2!s%%5!&uS'S5b!s,%cO1O2O2g022Q!t?;3O!,pG-2Q35!s5,!+6m,9O1S5dO2S5e!sy&3`!sy8VQ3G!sm%3G!sf-:O1S5fO2S5g!sf&4n!w,^Q2h!,D#&g026ES5hg0270S5i!sA-!uE&V!u_'O2S5jg027HS5kg027mS5lQ1mQ5iQ3CQ35g028LS5mQ2hQ1Vg028nS5nQ1m!&qW%o!,ED'!vY'!sD&!t-,pO<g029HQ3EO1S5q!v3'FO2S5rg029m!y$-sQ!+Z^$1V!s7$!s1&5`O2S5t!{I+000S5ug02:^S5vQ2;Q2<O2S5w!uU&2;O2S5x!so'<!un+!&rR$y!si'z!s/'{!sQ'!s_$|g02;FS5}g02;bS5~!t0%f1O3pB0000i252Ha!|l$5S60Q5|Q5}!si'=O2S6!+_;-5S62Q!tu&xO2S63Q!tj,x!tj,yO!+`P%S6!'2l&65!t&&!tR&x!tR,!tL'6!tL1!sk+!tI'7!tI&!z'$68!tI,5f!tI+5g!tI,!'b^%S6:!tI05f!tI5;!tI0!sk,!tI'<!tI&3[O2S6=!tI,3[!tI+3\!tI,!'GL%S6?!tI03[!tI5@!tI0!sk,!tI'A!ul'dO2S6B!ul-d!ul,e!tI,C!s/'D!ul1d!tI5E!ul1e!tI3Fg02<FS6GQ!&y[&6H!sS'7O2S6IQ61!s7'8!sd-!tN$Jf2Q5ng02=7S6Kg02=]S6L!zZ'O2Q5xeS6MO1S6NQ6Cf5Q!s3%OQ6>f8!s3&PQ69f;!s3&QQ64f>!s3&RQ5zQ2Sg02>>S6SO1g02>jS6TQ!s3&?JS6UQ1m!s3%hS6V!s3'@FS6Wg02@jS6X!s;'AUS6Yg02B4S6ZQ6Zg02BTS6[g02C4S6\!#8F$C_S6]!#3<'6^g02DBS6_Q!s<&!#34'6`O4g02DiS6aO7g02EIQ!t;&Q6!y\$bg02Ekf0!vE$Q22Q24O2S6c!#<$$g02F]f0f2O!s?$3dg02G!-%I$Vf1O3O4S6di264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5jf0i297__arith!s<$9i2:8__sat267!s8$:i2;!s8'5!s8$;i2<!s8'3!s8$<i2=!s8'1!s8$=i2>!s8&59!s8$>i2?!s8'!t$%?i2@!s8'8!s8$@!sP'A!st'0!s8$A!sz'B!s>'2!s8$B!tL'C!s>'4!s8$C!tv'D!s>'6!s8$D!uH'E!s>'!tF%Ei2F4cstr!s4$FO4Q5hQ5i!,Vq+gQ4KO1S6e!|s&!#<>&L!+JO$6fO2S6gQ5kQ!#9^0Q5m!#9@4pQ6eQ6f!#9I%6fO2O<Q5qQ5rQ5sQ5uQ5wQ5{Q60Q62Q63Q65Q66Q67Q68Q6:Q6;Q6<Q6=Q6?Q6@Q6AQ6BQ6DQ6EQ6FQ6HQ6JQ!|R$Q!|K$Q!|D$Q!|=$Q!|6'!{|$Q!|+&Q!|#&Q!{z&Q6W!z[,YQ!{f$Q6[Q!{\$Q6`Q!{G+!u2$4Q6aO7Q6bQ6d!v^$!w2%!xR%8Q6gf!x3%!xu%:!wa%!x#%!xE%!s+$>!s+$?!s+$@!s8-A!sJ-B!s\-C!sn-D!t$-E!s+$FO4O@g02Ghg02HoS6hg02IKS6!,Il$mO2S6jQ2!s<$kQ3`!#?|$2sp!#@%0O6S6kg02K>S6l!'EX%1VQ1VO4S6mO4Q6hQ6j!xP+6kQ6mO4O2Q3aQ!+MLP5!'J-%5!'J-84!'J-$5!'J-E4!'J-84!'J-H5!'J-I!+MLR56!uV&4!uV853!uV%4!uVE53!uV853!uVI8!uVI!+MLR5:!uV&8!uV97!uV%8!uVF7!uV97!uVI<!uVI!+MLR5>!uV&<!uV9;!uV%<!uVF;!uV9;!uVI@!uVI!+MLR5B!uV&@!uV9?!uV%@!uVF?!uV9?!uVID!uVI!+MLR5F!uV&D!uV9C!uV%D!uVFC!uV9C!uVIH!uVI!+MLR5J!uV&H!uV9G!uV%H!uVFG!uV9G!uVIL!uVI!+ML%5EQ!-i,,!sf$!tH+1=!sy&M!-W;+4aO1S6n!-W'$6oO2Q1Rp,1S!u#-!s]8ZO1S6p!s]&q!s]$Q5DO1S6r!s_@2AO1S6s!s_&t!s_&GO1S6u!s_@!#AU$!s\$v!s\&JO1S6w!s\=6f!sW&x!sW&\O1S6y!tnA~O1S6z!s_&{!s_%2EO1S6|!v0ARO1S6}!s_&~!t@&^O1S70!s_AcO1S7!uR&72!t@&9O1S73!s_=5d!sW&4!t8&TO1S75!sW=3W!sW&6!sW&WO1S77!sW=2;!sW&8!sW%4QO1S79!uB@3!uf$:!s_&;!uB&7Q4Y!#OF$7<O1S7=!v-AmO1S7>!sj&?!sj,`!sj&@O1S7A!yCAMO1S7B!sj&C!sj+5\!sj&DO1S7E!sjA]O1S7F!sj&G!tV,e!sj&HO1S7I!uBAfO1S7J!sj&K!sj,i!sj&LO1S7M!tVAtO1S7N!sj&O!sj,k!sj&PO1S7Q!sj@5!t6$R!sj&S!sj,p!sj&!yT$U!z,>4!sb&V!sb&>O1S7W!usAsO1S7X!s_&YO2Q2G!sW72M!sz&6!wi$^!ta&ZQ2EO2O1S7[O3!sY3R!sY0T!sY&\!sY+]!-aL&!s$E!#8ZFO!#8Z%M!#8Z8L!#8Z$M!#8ZEL!#8Z8L!#8ZHQ!#8ZG!vJ/OQ!#7{APQ6qO2Q!#7]6PQ6tO2Q!#7?6PQ6vO2Q!#6|6PQ6xO2Q!#6f6PQ6{O2Q!#6H6PQ6~O2Q!#6&6PQ72O2Q!#5d6PQ74O2Q!#5N6PQ76O2Q!#586PQ78O2Q!#4z6PQ7;O2Q!#4Q6PQ7?O2Q!#4$6PQ7CO2Q!#3W6PQ7GO2Q!#3-6PQ!~p$!~]7PQ!~G$!~47PQ!}v$!}c7PQ!}U$!}M7PQ!}7<P!}7%!|t4P!|t%!|YQ!t%1Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr=Q!yr:Q!yrS!#7KFS!#7K%Q!#7K8P!#7K$Q!#7KEP!#7K8P!#7KHU!#7KSS!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6=T!|6:T!|6U!t#1U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU=U!yU:U!yUQ!#6cFW!#6c%U!#6c8T!#6c$U!#6cET!#6c8T!#6cHY!#6cSW!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q=X!{q:X!{qS!s}1Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8=Y!y8:Y!y8O!#6%F[!#6%%Y!#6%8X!#6%$Y!#6%EX!#6%8X!#6%H]!#6%S[!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T=\!{T:\!{TQ!s{1]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs=]!xs:]!xsM!#5GF_!#5G%]!#5G8\!#5G$]!#5GE\!#5G8\!#5GHa!#5GS_!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7=`!{7:`!{7O!sy1a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV=a!xV:a!xVK!#4eFc!#4e%a!#4e8`!#4e$a!#4eE`!#4e8`!#4eHe!#4eSc!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr=d!zr:d!zrM!sw1e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9=e!x9:e!x9I!#4'Fg!#4'%e!#4'8d!#4'$e!#4'Ed!#4'8d!#4'Hi!#4'Sg!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU=h!zU:h!zUK!su1i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt=i!wt:i!wtG!#3IFk!#3I%i!#3I8h!#3I$i!#3IEh!#3I8h!#3IHm!#3ISk!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8=l!z8:l!z8I!ss1m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW=m!wW:m!wWE!~gGo!~g&m!~g9l!~g%m!~gFl!~g9l!~gH61!~gTo!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys<60!ys960!ysG!sq11!w:=1!w:=1!w:=1!w:=1!w:=1!w:=1!w:=1!w:=1!w:=1!w:=1!w:=1!w::1!w:C!~,F63!~,%61!~,860!~,$!sD&!~,@60!~,860!~,I5!~,S63!yV=4!yV=4!yV=4!yV=4!yV=4!yV=4!yV=4!yV=4!yV=4!yV=4!yV=4!yV:4!yVE!so15!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu:5!vuA!}KG!,7W%6!,7W86!,7W$6!,7WE6!,7W86!,7WH69!}KT7!y9=8!y9=8!y9=8!y9=8!y9=8!y9=8!y9=8!y9=8!y9=8!y9=8!y9:8!y9C!sm19!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX:9!vX?!|iG;!|i&9!|i98!|i%9!|iF8!|i98!|iI=!|iT;!xt=<!xt=<!xt=<!xt=<!xt=<!xt=<!xt=<!xt=<!xt=<!xt:<!xtA!sk1=!v;==!v;==!v;==!v;==!v;==!v;==!v;==!v;==!v;:=!v;=!|/G?!|/&=!|/9<!|/%=!|/F<!|/9<!|/IA!|/T?!xW=@!xW=@!xW=@!xW=@!xW=@!xW=@!xW=@!xW=@!xW:@!xW?!si1A!uv=A!uv=A!uv=A!uv=A!uv=A!uv=A!uv=A!uv:A!uv;!{MGC!{M&A!{M9@!{M%A!{MF@!{M9@!{MIE!{MTC!x:=D!x:=D!x:=D!x:=D!x:=D!x:=D!x:=D!x::D!x:=!sg1E!uY=E!uY=E!uY=E!uY=E!uY=E!uY=E!uY:E!uY9!zkGG!zk&E!zk9D!zk%E!zkFD!zk9D!zkII!zkTG!wu=H!wu=H!wu=H!wu=H!wu=H!wu=H!wu:H!wu;!se1I!u<=I!u<=I!u<=I!u<=I!u<=I!u<:I!u<7!z1GK!z1&I!z19H!z1%I!z1FH!z19H!z1IM!z1TK!wX=L!wX=L!wX=L!wX=L!wX=L!wX:L!wX9!sc1M!tw=M!tw=M!tw=M!tw=M!tw:M!tw5!yOG!%,\%6!%,\86!%,\$6!%,\E6!%,\86!%,\H6!%,\S6O!w;=!%$^<6!%$^<6!%$^<6!%$^96!%$^5!sa3!${F<6!${F<6!${F<6!${F96!${F3!xmG!$z~%6!$z~86!$z~$6!$z~E6!$z~86!$z~H6!$z~S6S!vv=!$v-<6!$v-<6!$v-96!$v-3!s_3!$pn<6!$pn<6!$pn96!$pn1!x3G!$pN%6!$pN86!$pN$6!$pNE6!$pN86!$pNH6!$pNS6W!vY=!$kV<6!$kV96!$kV1!s]3!$f><6!$f>96!$f>/!wQG!$ev%6!$ev86!$ev$6!$evE6!$ev86!$evH6!$evS6[!v<=!$`~96!$`~/!s[3!$[f96!$[f,!voG!$[F%6!$[F86!$[F$6!$[FE6!$[F86!$[FH6!$[FS6_!uw:!$VN,g02K^!sR$!%~o'+06!s8$B!&'f,6_Q29Q4GQ1Y!sF$!/Yo$2M9S7^Q2<!uV&_O1O2g02M[S7_Q1U!s@2Q35!s5,Q2<!sR$N?S7`!sO2O3Q!s:/`!sc$22Q!s{2a!s{1a!s{&!xBG!$Ev%6!$EX$S7a!xE-22Q1=g02N\S7bf2Q7`!ul&dO1!t9&dO1O2S7cO2S7dQ1!16[1!16L71Q!16%+!s$1S7e!%J'%f!sq=1Q!16]37g!s]&hn010!s#$20000!uN,!zLA!$H$%S7i!zO,7d!zHG!$G|5S7j!zK41!wt0b!wt$7^!vk&c!vk+c!s?%!xJ$!sB9!xQ+!s?$Y!s[-`!sX9O3Q7c!yH,!sJ%e!sJ+e!s|1e!s|+!s?%!yVF!$@'%6!$@'3!yS$f2Q7fQ!w^7!$@=E6!$@=2f2!wZG!$@5F1!v',f!v'+!0Ub%2O:S7kg02O[S7lg02PcS7m!~\&hg02QiS7np+06jg02RmS7oQ1mQ2KQ1!&0N%KQ1mQ4Q!s9'!/Ef%!s=%!t9%gO1!s6'Y!s6+SQ1mO1!17;$O3O3g02SJS7p!s0$TQS7qg02UTS7rO4S7sO3S7tg02VXS7ug02W`S7v!-5s6!s%X6eO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@Q28Q4Kg02XhS8AQ7vQ!sD%Bg02Z0S8CQ5MO1O2S8DO4S8EQ2KQ7lQ7uQ8@Q5>Q4KQ8AQ8BQ8CQ56!sP%FO4S8G!sP%g02[8S8HQ2Vg02\@S8IQ!v\+!tR%JO1S8KO1S8LQ8CQ2!tv$MO4S8N!t<+g02]2S8O!t;,28!t;%P!&5_$8QQ2!-:P$hO1Q8CQ1VO1O4S8R!sj&!tQ'^:!sD'!sL/S!uN-B!v2$G!tu&!th%TO1S8UO4S8V!sv-4g02^lS8WQ8LQ!sE%XQ2SQ7lO1O3S8YO3S8ZO3S8[O3S8\O3S8]O3S8^g02_^S8_!{T'!&_\'Q5Np+02Jg02`lS8`Q1mQ5N!{#$I!s2%f0O3i2G1z!|s$GS8a!&#H%6G!%ZR'8b!&0|&^O2!&12+7ZO!&1208cQ6GQ29!s\&d!sN&29O2S8e!s_,2>!s_3f!t=$!%`T%8g!t='\!t=0D!s\3h!&%7/!&%I$!&%=GG!%^`'8i!t+&4p!t:0T!t:3j!s\$!%`&%8k!s\'k!s\0P!s\3l!s\$!%aL%8m!s\'i!s\0L!s\3n!&'/0G!%dR'8o!sh'`!sh0@!sh3p!&'e&G!%_+'8!&>w&5T!sb0\!sb3!xi$!%d<&8s!t@'e!s\0H!s\3t!s\$!%g6%8u!s\'Y!s\0<!s\3vf6!&6V$8wQ6Cf<!s3&xQ6>f?!s3&yQ69fB!s3&zQ64fF!s3&{Q5zQ1m!&,}2g02aJS8|Q1mf!~3$}!&-/Gg02ahS8~!s1%bKS90!|7$3O2S91!&-G%5MO2S92O3S93g02bnS94Q93!&-ZAi2H4__x1!|r$H!}5,26f0!sy&5Q95O3pB112Hf0!%`d$!sc$9i2I!&3K%7!&5m$Ii2J!s8'!&4M$Ji2K!s8'!&/j$K!&-b,!&/-$!&/Xei2L!&4}&!&0r$L!t:%i2M!tL'!u&%M!s+$Ji2N!s>'!&7e$Ni2O!s8'!&6?$O!s+$Ii2P!s>'!vW%Pi2Q!s8'!vc%Qi2R!s8'!&6K$R!s+$FS96Q5_Q5N!&J;&dQ2LQ3C!&6H$97O2S98O2S99O2S9:g02cUS9;Q5NQ99Q5hQ1!&K-&5NO2S9<Q35!sC%O2S9=O2S9>Q1TQ!s?+!t5/2LO2S9?O2S9@O2S9AO2S9Bg02d8S9CQ9<Q9=!s+$Ag02daS9D!s4$<Q5np-0Q9<O2O3Q5k!&2R%35Q1mf!&A`$!#Cg$m!zM%eGQ35f1f0O2O1i2S1y!sJ$S!sP%S9E!#8;$!&89%5NO2Q99Q9@g02eeS9F!t-&!s%/2:!t:/!s19!sJ$!sx$n!tV%fKS9G!td+fnS9HQ2:!tg&4O2i2T1m!sc$Ti2U1n!s1$US9IQ2;Q2;!tn&2;O2S9JQ98Q9?Q!tl81d!tlE!sJ$!tl+Q!tg'Q9HQ1d!tb,!t]%!tX'K!w}%!tX'!x-$LQ97Q2Lg02gRS9M!&<J%!s%%3CQ3C!tO:5l!sm&3Cf0O1!t9&2S9NQ4!t6$9LO<OBOBS9OO<O6S9P!#<L%8bQ8cQ8dQ8fQ8gQ!#:i[8iQ8jQ8kQ8lQ8mQ!#911!&I9$!z]%Q!&I9+9?!&I9'9!#91'S9R!s/'S!&I9/9?!&I939T!&I9/9!#9v-!sF$UQ8oQ!#9|'8qQ8rQ8sQ8tQ8uQ8vQ8wQ9Rf9!#7n$9VQ6CQ8yQ6>Q8zQ69fE!s?&WQ64fI!s3&X!#8<8Q!#8,+g02h7S9Y!#826g02h[S9Z!#8N8!&?n?^g02i?S9[Q91!#87%S9\!s[A8~!zG$!#9,&31O2S9]O3S9^Q9[g02ifS9_!t,$!sG$!{x%`Q10Q2BO1O3S9a!t:+bO7S9cQ2bQ6ZO1Q!u;YQ9[!#:G-!sS?93Q6_Q!tm%9`Q1<O3S9d!sa&O7O8!#;-:!y5$HS9e!|J$!#6U%f0O2S9fQ!/Qn$0!v&&g!02-$9hO2S9i!#7&+26f1!#;Y%j!zd%9j!#6p%5<O2S9k!#Ox$!z++HS9l!#;w$p+05]O2S9m!t\$!#:A$Q!#9],J!s+$!#;a$!&DG-!&D;jL!t--!#;I%!s+$N!s+$!#;1%!s+$P!s+$!tj%Ri2V!#:w&!u&%Vi2W!s8&8!#=e$W!s+$FO4O3O6O8Q1pQ6T!1Mg$9nQ9n!#T7&?Q9nO1S9og02jIS9p!#J0%iQ1RQ26g02kIS9qQ!#Rg$kQ!#RbUh!#Rb1h!#Rb6Q7pO3Q7qQ7rO4S9rQ8@O2S9sQ28O2O1Q4KO4g02lMS9tQ9n!y9%u!#`t%mg02loS9vf0O1Q9qQ9rQ8DO2O3O2i2X2bs!y~$XO2eQ!#U8+Q7sQ8EO4eS9wQ7kQ7lQ7tQ8GQ8]Q!#M0-!&~y%Q57p+02FQ!#M'%7!uH$!#M'$7f0O3!t2$GS9x!#7X~!#7X3!#65C6CQ8xQ6>Q8yQ69Q8zQ64Q!#G0:Q!#FyI!#4]256O2O3S9yQ94Q9y!#F\A!~T%!v^,!#FT$6O2S9zQ9z!#FT8!{s-!}M/!#F0q!s+$!}MZ!s+$FS9{Q5_Q57!#D>%|Q9;!s4%!#Di%6IQ35!sF,}O2S9~!s?1@O2S:0O2S:1Q9CQ6IQ9}Q6IQ:0Q9DQ6IQ6I!#D>%6I!#D>A9E!zz%!#Co&7!#Co&Q!#?H%:2!zn~!zn59QQ9SQ9TQ!#>1HQ!#>&3Q9WQ64Q!#=tEQ!#=o8Q!#;`hy!#;`HyQ6_Q!#;RN:3!s^$!#;$36O2S:4!#;$$:4Q!#:u5:5Q!#:h~!#:hv!s+$V!s+$!#:P5!#:H-9oQ!#:;2Q9sQ5>!#8m'Q!#8^+Q!#8Y0F!#8Y$!#8S;GO4eS:6!#8S,NQ8\f4Q1UQ9q!sI$MO2!s1'LO2S:7!sm6N!sm$8!sm-RQ8[g02ml!sN'p,1SQ31Q29p!'dG$!#8x~!#8xlp-0!|yZ!|n99\g02oAS:9!sE7f3O6S::O7S:;!}`,\!|HCi2Y4__p!#Y&$YS:<!u+&1TQ9ff1O2S:=!#E7%!s3$>!|K/!s+$YS:?f0Q33!#DK&ZO!#W,$!#9s~!#9so!#?a~!#?ao!&fg`^Q6_Q9]!&f_B!&uF%1O2!&fg/!x6~!x6~!x6&vQ!'$]$4[O1S:@O2!#TT+!s4$!&zx%:Q2;!s7$S:A!#dr0!#TY/:@!#TY2!#TV/!sb0!sC$!y]~!y]8p-0!s%%!#@n%!#f84oeS:BQ1mQ!s+%!y_&f2!s6&!#fT$2O2S:Cf2!sE'O4O4S:Df!z7+O4!#4yAg030C!#5:N!#5294O6S:E!#>sA^Q9[!#U>&EO2S:F!#>~'!t=R5O6S:G!t=G!#Tl+0Q3ZO!/1;$!#@B%7!#7,+!#86O!}|A!&z$'2!s%O!-v6Q!'3O$!s$_S:HO2Q9!xp$gS:!#?F$!zN%sO2!#ZN&`O2S:J!vS+!wV;6O6S:K!vo-!w`R4[!w`/8!#;ZDZ4__x!#A1$Z!#;`$i2[4__p!s:%[i2\4__p!#Qt$\!|}2g031JQ1Tf2Q1UQ9g!&Ru$2Q1Tf3!s8&3\O!$B?+UQ:HQ2vf2!v-$O2f5O!0a9%f2Q31O2Q!#4<2!#<l,Z!#<r$!s+$[!s+$\f0Q3]Q1UQ3Yp,1SO2Q2|!&uc&Sp+053p+05;O!uj%!#8+$!#FP~!#FPW!#Ue~!#Ue~!#Ue1!~AW91Q9[!#V&228O2S:LO3S:M!#c8&:N!soA:MQ6_Q9^!#5]+!#VYDTQ1Uf0!#V[$!tB%OO2S:PQ35Q:OQ9g!#MW%!#Vh~!#Vh~FO:!#M;G!#Lr$QO2!&]k%!$,|&!#MH>!$,p%!#MM@RO4eS:Q!#L^,SQ8ZQ5o!sy'!#MF$!sr'S:RQ:RO3!sn4S!sn$S!sn-VQ8Y!#_j-!$B$-g!$9r'gO1f8!#_u%!sB-!#\D&!#bL'!#`'+!#`$~!#`$~!#`$N91Q94!#n7+!#_jIf0!vD%!{t%!vZ%7DO1!{z~!{zxQ5_!$;q-!#}v1GO1S:TO2S:UO2S:VO2Q9;!sV-:V!#}u/!s?+O2S:WQ35!sQ0O2S:X!#;?$!sC3!tF/1fO2S:YO2S:ZO2S:[O2Q9CQ:WQ:X!s+$[Q9D!s/$W!#`b%:W!#`bD!{r6!'I?&!u',Q:VQ:ZQ!#}c^!#|v'9JQ:UQ:Y!#|k_!#|:'9LQ:TQ1fQ!#|&M9N!~c$!'9T&1fO2!#{r$O<O6!~8~!~8%!#N7$:Y!#N//Y!#N/':!$:9'S:\!#N#6Y!#N#@Z!#N#1!#3OR9VQ:\!#dUq!#ZZ:!#>2F!#IS%X!'<4'S:]!#Je-!t&\!#y^/0Q1:!#Kp08!#>WG9f!#>Z$1XO2S:^!}{&>Q35f1Q5g!#e02!#5g'!''2$!$;D$!#e=~!#e=~!#e=U!#>R$BO2!#w4'G!#>{>U!#>vAVO4eS:_!#>-,!$EL'f0!#eJ,UO2S:`Q!#eB7XO4eg031dS:a!sl%O2S:bO6!s$/g032ES:c!s`/!$F|%EQ8^O3O4S:deQ:dg033LS:e!sq$!t8'iQ9rO3S:f!s['X!s/'!$Gk'!$HF&!$Hu+!$Ij&!$J_&Q8E!$Gy+O3S:g!#{9&S:hO3S:if0O4Q!ts+iQ9rQ:iO4S:jeQ:jg034ZS:k!$Qt%!$Qq$lQ6oO2S:l!&w6<6lQ6qO2S:mQ6!u<$n!sG6!vS$oQ6uO3S:p!sG6vO2S:qQ6wO3S:r!sG6xO2S:sQ6yO3S:t!sG6{O2S:uQ6|O3S:v!sG6~O2S:wQ70O3S:x!sG572O2S:yQ7!vQ$z!sG64O2S:{Q75O3S:|!sG66O2S:}Q77O3S:~!sG68O2S;0Q79O3S;1!sG6;O2S;!%C_$S;!w167?O2S;4Q7AO3S;5!sG6CO2S;6Q7EO3S;7!sG6GO2S;8Q7IO3S;9!sG6KO2S;:Q7MO3S;;!sG6OO2S;<Q7QO3S;=!sG6SO2S;>Q7UO3S;?!sG6VO2S;@Q7WO3S;A!sG6YO2S;BQ2GO3S;C!sG52MO2S;DQ7[O3S;E!sG6RO2S;FQ7]O3S;G!sG60O2S;H!$Z{+!,3K%S;IQ5}O2S;JO2S;!v'$LO2S;!t@$NO2S;!uv$PO2S;QO2S;!t8$!ui$TO2S;UO2S;!uW$WO2S;XO2S;!uE$ZO2S;[O2S;\O2S;]O2S;^O2p+01MQ:kQ:nQ;^p+01I!s4$pQ;]p+01E!s4$rQ;\p+01A!s4$tQ;[f|!s1$vQ;Zfx!s1$xQ;Yft!s1$zQ;Xfp!s1$|Q;Wfl!s1$~Q;VfhQ:kQ;1Q;Ufd!s1$3Q;Tf`!s1$5Q;Sf\!s1$7Q;RfX!s1$9Q;QfT!s1$;Q;PfP!s1$=Q;OfL!s1$?Q;NfH!s1$AQ;MfD!s1$CQ;Lf@!s1$EQ;Kf<!s1$GQ;Jf;!s1$IQ5}p+06dQ1PO4!s$O!x=,:lQ1RQ!$2W'l!$2WVi!$2W1i!$2WD;_Q8BO2!#5f0:m!tZ&;_!$Yv+4}O1O2S;`!sT4o!sT65F!sT%a!sT4q!sT7I!sT%b!sT4s!sT7[!sT%c!sT4u!sT-C!'>;$;d!sL4w!sz7P!sz%e!sT4y!sT-P!sD4{!sr7R!sr%f!sT4}!sT7!#UB$;g!sT3;0!sT-@!sD42!sD-!$^e,4XO1O2!$^b$;h!s\44!s\:_!s\-i!s\46!s\0;c!sO&j!sO48!t,:d!t,-k!s\4:!s\:h!s\-l!s\4<!s\93@!s\-m!s\4>!t::o!s\-n!s\4@!s\-Q!sD4B!xE1QQ;dO2S;o!sO4D!sO1OQ;e!$sV$!sW%p!sW4F!sW4f!sW/q!sW4H!sW-L!sD&5}!$km&!s$IS;reQ;reg0355S;sQ;_!#9a%KQ6!1IB$36=S;tO2S;uQ!'^M$;tQ6nQ8BO4Q2KQ!s=0pQ;`!s=6sQ;a!s=5!'JO&;b!sY6fQ;c!s=6zQ;d!s=6}Q;e!s=571Q8P!s=55dQ;f!s=53WQ;g!s=52;Q8@!t&6:Q;h!s=6>Q;i!s=6BQ;j!s=6FQ;k!s=6JQ;l!s=6NQ;m!s=6RQ;n!u\64Q8Q!sT6XQ;o!u\6LQ;p!s=6QQ;q!s=51OQ8LO4Q2SQ;uO!#9h,!s$GS;vO3S;weS;xQ;wQ:kQ1TQ2|Q35p!/hW5!s%~!s%L5cO1!s$~1O1S;yO1S;zO2S;{O2S;!#Hz$!#_T&4QO2S;}Q35Q4QQ!sM%~O2S<0!sM&3V!v]$!#>h%7BO2S<1O2S<2!sn0!#>{$jO!sA$!0vw$!s8'!w>$1Q!3?3%<4O2S<5O2S<6!sh1Y!sh-7!#`i+jO1Q!s[%8O2S<9!#Eg$<:O2S<;O2S<<O2Q:kQ2|Q;{!#h:~!#h:o:<Q!$4e1]!$4e~!$4e~!$4e~!$4ef!$;Nr::Q9bO7S<=!$#6I1!'u8+!|o$<>!$#1'!#^w@!s+$YS<?!$;['f1Q9hO2S<@!#^u$;z!#^s0!$;X%<Af0Q2|!yq~!yq~!'{x$:kQ<0Q<!#M>$}Q;~!z,~!z,~!z,e!#}9@JQ!$c7-Q::O7S<B!zWI!$M&$!$0&%!#~g&4PO2O3S<C!zbRD!$C?+1UQ3`f0O!14'$<E!#8/%2vf1!t,$S<F!zt9Gf0Q2z!'i2'a!#5h~!#5h~!#5h~!#5h~!#5h]!#n\E!$ia'O7S<H!zaI<CQ6_Q!#6/SI!#6/-!$,g$!1m5$<JQ35Q<F!#67;K!#j'$3`!zD$O2S<L!zN~!zN~!#6E,2Q<;Q:kQ3VQ<1!#AX~!#AXxX!+H`'+05B!~r~!~r~!~r~!~r~!~r~!~r&!$Bf%W!#zP'!$BCK!#B3,7B!se,!#3#IM!#3#3!tR$2!#B4$7B!~{9Nf0Q3V!zM~!zM~!zM&!~q&6Q<:!s/$3Q<5!~q~!~qy1U!#Pl$7GO!3hD$!s5,p+07A!#3&~!#3&~!#3&~!#3&~!#3&]!$,w/!~PL<4!~PTO!~P/:^!~I'<4!~I9P!y}&V!yq,!y}~!y}~!y}-!~Z&9Q5}!s/$7Q<8!~Z~!~Z}Y!~Z1!$2D0!$f{~!$f{~!$f{~!$f{f<OQ!{|/Y!{|-!wG~!wG~!wG&O4!#|`/!#br-g037ES<Q!#|>%m!#|>Vj!#|>1j!#|>D<RQ8>O2S<S!$@8$<SQ;zO!$ZM&!#d^&<QQ<RQ8?O2S<T!sO&T!sO>JO2S<U!sO&U!#Ak$!sO8KO2S<V!sO&V!#6j$!sO8TO2S<W!sO&W!sO'!#s0-S<XeQ<Xeg038IS<YQ<RQ!#r_$5lQ1mO2S<ZQ6l!$D|%8>Q;zO4S<[Q2KQ!s@0?!s@&\!s@4JQ7BO4S<]!s@4KQ<4O4S<^!s@4T!s@&_Q2SQ<ZO1S<`!#m],<aO2S<beS<cQ<bQ1PQ5}eQ5}eS<dg039RS<e!y%&n!y%Wk!y%2k!y%DQ<`O2S<feS<gQ<fQ:kg03:[S<h!$9w%m!t^&o!t^Wl!t^2l!zaFiQ6lg03;cS<jQ22g03<iS<k!%`/%5MO3S<lQ2VO4S<mO4S<nQ1TQ!t~-!sh$Q!sc$Q<kQ!%_1$!#m@$!3v{%<oO3S<p!sk&qO4S<r!skBBQ28Q5VO3S<s!s^&tO4S<u!#mK%v!#mA$!{+%5OO2S<wQ1UQ5UQ9kO2S<x!#Bi~!#Bi~!#BiK!#aSP!$a<$<C!%8@&>!#aS$y!#B[Q!t}'!#aB+6Q<F!su%!#B]7{!#a@0c!#=l~!#=l~!#=l{!+q,%<O2S<|!+q,,!+w&+9k!$R;'<}!s/'~!+q,0<!%Nr3=!+vd0!sk,!$RA$S=1!$RDV<}!$RD:!{-]!#axI!{$+92O3Q9[!%7=,!z{I=2!z{'JQ!2R7$<FQ5MO2!v;3!z{'=3f0Q!#am,f!z{0!$Q/~!$Q/}!#>;+!$Pj$<i!%H{$=4!}|&!v:&=4!v:,O2eg03=oS=5Q<iQ<lO2eQ22p-0g03?4S=6!#7a&mO3S=7g03?QS=8!#8,,g03@US=9!sO0:O4Q!sy%=:O2!%yt,101eQ<neQ:kQ<rQ<v!#8;+2F!tq+2>Q<o!tq&!}^'!}X%!}d%!#8=~!#8=a!|86!%%w01Q:DO!%%LB!s=;!#8^K!$|7$2}O2S=;Q:LO3S=<!#t1&!%#[A!t3F!$[q/!47>&O3S==!t24\O8O8!%$vw!tX$=;!#vW'E!#WNJ!vG01Q:FO3S=!#o#+!#3|G!$~3%!xd,!}1'f1!$Zl$2S=?!%p@'f!s6$!1B@/Q1TQ=@f3O2S=A!sd,!$sT%!$}cA!$,m'Q2>fKp+05_O!%mj$!#<n~!#<nog03A2S=B!%y]'=C!2jv&mQ2=Q1VO3S=DO1S=E!s<'9Q26Q1dQ2=Q2>O2Q5_!sd,F!&,K+S=Gg03ASS=H!sF,IQ5y!#5y+=F!#<t$=F!sE$!#<v'=Jg03B:S=K!s`,LQ35!t`&2S=MQ1T!s7&=!#4`%=F!sB$!sk,Ng03BaS=O!sk,PQ=D!u='>!uS$!sS'Qg03CGS=R!sS,S!sS,=FQ29!sS,T!sd$!s=$1mQ=Bp!,8?'=U!v]-L!v]&VO1!s9%!sN%6!%oS&7!s^-WO2Q5`!v\/XQ=H!sG-Y!#@=%!s4%ZQ1TQ5tQ35Q5`!s:$!un,[Q=K!s_-\!vF$!tZ$2!vT'L!t:$Q1UQ!,@B$!sd-]Q=O!sd-^Q=V!u{'W!vP0_Q=R!sO-`!sO,5`p,1S!sP,a!sa$m!t:$mf5Q5nQ6KQ!,2d%!u1$Q=ZeO1S=bQ!$i6$35f0!sA&S=cf=!sY1!yA$Q5yeS=dO1S=e!yh+f8!#c6$8!x1&fO2S=g!#:[%!#:I-!#:CF<|Q<~Q=0Q!#CR0!%<`/!#PQ$6Sg03CmS=hg03DYS=!$HG%EBS=jQ1mQ4FO2S=kQ!s?+kS=l!s1%FT!s-%G5!,3;&=mQ!s\%2lO2S=nO3!s^%!s<'!,A2&S=og03GSS=p!si%H<!z5%O2S=q!sT'hO2O3S=r!#QT$g03HeS=sO2!#;g&O3!#;i<!%>x,!sB13!%>x%3O2O4f3!%>f+f3!sV'C!s=/O4!#<[E!%Vl\!wT%]O2S=t!#:#'G!%=/E!%@[:IQS=u!t]U==Q94Q6!%1?'6S=v!#;SH=<Q94!#;S$g03J5S=w!sw'1O3S=xQ=t!%:x,!#=`Y:K!#IzF=;Q9]!#Iz%a!#yeQ!%4|1<oO!#Jl4!#=rJi2]4__x!%-\$]!#>$%B012[!}93=AQ=Dg03JXS=!,G3&=z!#7,&6f3Q28O2!#:U'f2O2f4!#6j+Q1Tf6!#Fs$f3!%<x$!$/,$!s:+!#G-'!#>O1!#>U6]!#>[$!s+$[f0!$M-$fGQ2=O2fGp,1SfHf>fMp+05`O!&&Z$9i2^6__sat!#>x$^i2_7!s6$1!%NZ$_i2`!s7&!%-2$`i2a!s7&!$wU$ai2b!s7&!#M]$bi2c!s7&!&+K$ci2d!s7&!#@4$di2e!s7&!wK%ei2f!s7&!wV%fi2g!s7&!tw%gi2h!s7&!tx%hi2i!s7%2!tx%i!s+$Fi2j2H!s8%ji2k2H!tA%ki2l2r!s>%li2m2q!s2%mi2n2H!t2%ni2o2H!tO%oi2p2H!tl%p!sh'q2H!uH%q!s+$0i2r1!s1%ri2s2H!uv%si2t2H!v;%ti2u2H!vX%u!tc'v1H!s1$v!#Nt8QO2S={!%C['!#Nt${!xy,O2e!#Mt%<p!#No'Q!#Nj+qO3Q!#Nb/Q!#N]+qO3S=|!#N]+|!#N]5r!#N]$u!#t4%8eQ1UQ5W!#NM/!#_d~!#_d~!#_dC!%]r,!#8OE!%Aa'!#WQH!td&:=Q=?!}{4Y!$P;/_!#_7~!#_7~!#_7{!#AL9!#]x~!#]xB=!#::W5VO!#^$X!#]}&@!#8m%1!sq$!#]|9!$P-/b!#]x~!#]x~!#]xBBO2S=}!#Sy%!#6&&}!v6,!#6&,s!#6&6t!#6&=tO3S=~!#6&+~!#6&5ue!#z:'g03K5S>0!ss/!#vI$!sv$O2S>1Q<mQ2KQ>1Q<q!s/'tQ2SQ>1O1S>2!#u6%>3O4S>4eS>5Q>4Q7kQ6iQ6iQ;tQ1mO2S>6Q5lO2S>7Q>7Q6iQ!s7$p-0f0!sM+p-0f1g03L>S>8!&[?%6lQ1=Q5lQ!%3H'7np+075!#tCU72!#tC0!s6%!#tC?f1O2!&@H$f!&>c%w1si2x1kn200112S00012112w12xi2y1a!s?&y!s?'S12U!{s$yS>9Q6l!up%Q6l!uk%Q8@Q28O4Q4KO4S>:!w&$7!sN95>!sN+;!sN=QQ2EO4!%N[+S><!sS=B!tK&GO4S>=!xF$7O1S>>O3S>?O3S>@O3S>Ag03MCS>B!w]&3cQ!/UO'97g03NNS>C!&@\&7O2S>D!$,\~!$,\o!%mY``!$Db+2LO2S>E!#Mm&!%md:1!,n++2L!%mi~!%mixS>!%\x~!%\x~!%\xf!$]1':JO3S>G!#zp/:LO3S>H!xo+!#<QD>HQ>E!#<I$!s7&G!t$&I!#P]+!%]9HQ2vf0!%gf$>JQ26!s6%4PO2S>K!%]O$>L!#9i'>!&Oh$!s1$J!s\&MO!%]_/2sp!%]`~!%]`xS>NQ!#94C0!$-QVm!$-Q1m!$-QD>O!#u$$>P!&>}-O2S>QeQ!s&'7kQ>7Q>9Q>;Q>@Q!#6b2O!#6b$Q>CQ>DQ!}2~!}2~!}2j!||%<y!|nN<y!|n+!|`V!|V%>K!1e=$>R!|L,R!|L%!|A~!|A~!|A4S!|A<>P!&50-O2S>TeQ!s&'!zx,<Q>?!zx,26!#kw'=O2S>UQ2E!#3q$2vQ27Q2vQ32Q!,rY+>!,|%%>WQ>UO!s@-Q2F!&o1'3C!#@a'1S>Xg03Oh!#?W%>X!#U=~!#U=p!#?Tg`!#?IM!vk+!&-9~!&-9w!#s3&=O2Q!#vQ&!#ru-=!yD%!-2u&!yX$Y!#c1,!#rr&=O2!#vI/>!%_T%>Y!#vI/!#ri'!t>$!#v4,!sV$1UQ>Y!#r^/!#r['!sV$!#uU&>U!#rX,!#rU'!sI1Y!#rR-!sX$m!t'$mQ=CQ=GQ=IQ=JQ=LQ=NQ=PQ=QQ=SQ!#vH3Q!|E&!v:+!s7$!v9+W!#ye$!|j+Z!v80!sc+!v70Z!v7&Z!v73!t:,!v6/Z!v6&Z!v63!sU,!uj+W!v51!sH6ZQ>!sH,>W!s:&1mQ=UQ=XQ=YQ=[Q=\Q=]Q=^Q=_Q=`Q!#v-0Q=bQ=cQ=eQ=gfEQ=dO1!#uE+!&4B$f@!uQ&fM!sF2H!sF%H!sF&!#u_Y!#uS=!s%5!#ue&QC!#td&l!s+$!#tm&6eO2!#u$14HO2!s71GO2S>[!sa-o!#?r'=h!sQ'r!sZ07w!sk+>[!tI4k!tA,nQ=p!s/$q!s}-!t%%s!vC$!u8$!t6-!ta%K!tr3J!s73I!s7,!tF'>[O3Q!#vz&!t0&!#vw+!#vy3!#vi69!s64!#vy$7O2O4O4!&71'!sL95O2O4!sj<9!sj%O4!#x;1!tJ;4!s^&8!tJ&3!tJ@6!tJ&!#xTP!s=9!#w4V>E!#w41!$d-I!{E%NO2S>\!#w<'Q!#w7$>E!sF&4Z!#at$!s3%RO2S>]!#wGe!&5-8;O6!u&G4aO2S>^Q6_Q!$7i'!#{KZQ!#zXJ!#PJ$!#ON%\!#y0$6`O3!vX3==!vx'1!#AY'_O3Q>^!vUe!#m9E!tJ%3=O2S>`!#H:G>`!vg~!vg6!va+:L!v\?2!v\+aO3Q>`!v\~!v\34fO2S>b!v\'!zk:<O6!vJ~!vJ%!}O0xQ>b!u|N!t#A]!#3:/!sr,!vYV=>!#XP,a!$@/$>c!#Y>Nc!|X&!sl'=>!s/&!}'%>_Q91!|}&!%x5/!s$1!$A>K]i2z4__x4!s4$zi2{4__x5!s4${i2|4__x6!s4$|i2}4__x7!s4$}i2~4__x!sx%~i304__x9pB013!$RN$!$'>9!s%5=VQ!$'H&!#Ay$f4!#D,&Lf9!&A&$!$'=-:Q=fO2Q!$'s+vQ26f6!$'K$!#N1,!$+$&5O2f:!si0!#A`%9!#A`$9!#A`&!$+m-8!$+m16O2f;!sk7:O2f?!sc-f:!s[,7O2f<!s[/!sG$;Q1!5/[%!#sR$!2Au%>dQ26f9!s3&e!#TQ+e!uK1!sN$Q2vf:f8!ug/!s$%!#t<'!s+M!$-I6z!s+${!s+$|!s+$}!s+$~pB1!xO$!$-m/35fU!#G+$!v2%GO2fAfGfNfUf@!$-|%OfVfFf>fMf=fTf<f[p+02bO!#N6$!$,-%!s+$ii31!$,4%1pB2131i32!s7&2!s7$2i33!s7&3!s7$3i34!s7&4!s7$4i35!s7&5!s7$5i36!s7&!{v$36i37!s7&!|%$37i38!s7&8!s7$!$,o$F!s+$j!s+$ki393H!$0l$39i3:3H!$/|$3:i3;2r!tl%;i3<2q!s2%<i3=3H!$/n$3=i3>3H!$04$3>i3?3H!$0R$3?!sk'@3H!$1/$3@i3A2r!uw%Ai3B2q!s2%Bi3C3H!$1e$3Ci3D3H!$2'$3Di3E3H!$2I$3E!tr'F2H!v{$3!u?%l!s+$!&iJ$n!s+$o!s+$!$06%!s+$!$00%!s+$!-Fd$s!s+$!-J&$!$/q%!s+$vO:!#c&>>O!&A\8O2S>feQ!s&'!#Yt+=Q>>!#Yt'p,!&fX&Q4GQ:Tg03Qo!#Xw%:T!#Xw~!#Xw~!#XwY!&2[$fO2S>g!#Y&Nf!&`8~!&`8~!&`86!#g>~!#g>~!#g>-!&NVB!#>&%MQ>g!$-#%!&NaQ:P!#9-%:O!xm$!&NU~!&NU~!&NU0!#3lA!&6H1O2S>heQ!s&':a!#3g$O2!&4v,SIS>i!s{&>O!$#?%>:Q>AO3S>jO3S>keS>lQ>kQ5nQ6T!$#7%mQ>jO2S>nQ1IQ>mg03TOS>oQ1[g03UVS>pQ82Q24Q2KQ22Q2V!s/44Q2SQ22O1O3S>qO3O3S>rQ2KQ1?Q;tO1Q9tQ;tQ8DO2S>s!s?6FO2S>t!s?6!&P#&!sA6U!#W'$!s<&O1S>u!#WH&S>vg03ViS>wQ1yQ;vQ<aQ3DQ!#s^Rn!#s^1n!#s^6O2Q>3O5S>xO7Q!w,%ydQ>yg03X5S>zp,2fxQ1[Q!vf%>rQ>v!ta&>3p+072!tcQo!tc2o!tc7S>{Q7p!#uD$Q1y!'e/$70Q1{g03Y@S>|Q8CQ7eO1S>}Q2KQ;tQ7v!-[6%!s4$;b!s/&8@!sF,4FO1S>~!s7-GO1S?0!sZ'g!s/'j!sc'Q!s/'D!sA'c!s8'U!sm,7xO1S?!tI+o!sI'L!sI-{!ti+7vQ7|!tw,f!sT'P!s/'F!sA'h!s/'m!s/'n!s/'i!s/'d!tD3;k!s/'e!s/'l!tH,8:!tH+8B!sF'`!s/'aQ2S!zN%3!s$GS?2!sC?3Q2Sg03ZIS?4!#?U$8TO1S?5Q!%,z$!%-y'!%-h'!%-W'!%-F'<_Q!%-O12!4-N$2Q;y!|F$?6!%up$!sJ0!#r9%!sB8l!s=84F!s=9G!s=9H!s=9I!s=9J!s=9K!s=86e!s=87w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!wd982!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=%!%6_-!s$YS?7!s3/8!t8$jQ<l!s/'p!s/'sQ2SQ<j!~Q'S?9Q2S!$BH%<jO2O1S?:!sJ'Q!$Bc$>7Q;tO2S?;Q6l!s4%Q>=Q8U!uI%!s=0<!#;L'!sB5;Q8F!s=6:Q8DO4Q2SQ?;!tf%S?<!s,%=O9S?>Q:!#>g&5nQ6ig03[OS??Q6T!&KL$2S?@Q6lQ!s9,Q!s[$O4S?AO2Q1IQ?@g03\XS?B!#:z+24!#:}%!#<f4>{!#;n&?CQ!&L[&8Q?AO3dQ6cg03]YS?DQ16f0O1Q16f!3-x&IQ16f2O1f1f0O!'H['3^7S?Ef3f2O2Q!s/$1O2O3S?F!#W@-Q?E!3z3$!s/%0O2!sh&6f3O1!sA$!$kf&?GQ?F!sB&4O1!t$$!sB&g03^a!6BS%3f0n20!$HH&12!s-%0i3G2b2pB013Gi3H2b1!s2$!#]-$US?HQ!uR4?GpB113!s+%!#WV$US?If0Q1<Q1zQ1RQ1yO1S?J!&]d&y!w@%!uM$!sK%!uO$Q1<Q?JO2O3dO!$[X$vS?Kf6f5f4f3f2Q8`Q>mQ>j!s+$!xg'!$6,$3!$H;V0!$H;10!$6,D?Lf0O3i3I1l!v7$IS?Mf1Q>o!yS6?CO7f0O6O!4FM/g03_ES?NQ?Lg03`JS?OQ?>O1S?P!y-%TQ!656&Q!651$3aNS?Qg03bVQ;vg03c^O2S?RQ?P!#ux$VO3S?S!vq$!'~2+75f!{f$TO3S?U!#\A,0!tS%daS?V!$Mm$71Q?LQ?>O4!+$`97!,&u%7!,&W$S?W!+4W-RQ9q!uD%eeS?X!uD&YO2O1g03fgS?ZQ?L!se$g03gnS?[!sJ&\O!4Hm&!#^a&!+#r$!+&C/?N!xR&4!xRW1!xR21!xRF]Q!wR0!vy5!0BI%S?^!vv2Q!vq+2Q?]!vq@!0De%7!0DG$S?_!vq5]Q!vd%Q?ZQ?]!s|&!vR9!+,mE7!4MG%7!sf%S?`!t@-7f!s@,!+,W?72!%,m%?a!sF&!#MO%4O3S?b!+,^'S?c!+,a77!4ME5S?d!#dS+!+9b+!xl16!xlW3!xl23!xlFe!xlC8!|g%fO3S?g!xo<4Q?e!xo@!-vJ%7!-v+$S?h!xo5e!xo/e!s|&!xo3!vD07!vDW4!vD24!vDFiQ?Pf1!vD51J!#:a$S?j!vM&9!s5%kO3S?l!vM<5Q?i!vM@!,,[%7!,,=$S?m!vM+1!vM'i!vM/i!s|&!vM1!|6G9!t8&7!t8&n!|647!|6F6!|6'o!u^$!{t:;!v;%p!{w3q!{w6!xS+9!xSW6!xS26!xSFrQ?Pf3!xS86!u/%s!u>&!-zO%S?t!xP<8!u4&:!u4W7!u427!u4Fu!yf@!-~%%7!-}c$S?v!xT+!&So&?u!yf/u!sS%!yf4!v847!v8%w!v8&!,&8%S?x!v8<9!v8&;!v8W8!v828!v8Fy!v8@!,,j%7!,,L$S?z!v8+5!v8'y!v8/y!sS%!v80!|vG!4Uy%7!4U[$S?{!|v4!4UuE7!4Uu%S?|!|v??!w[%}!|v3~!|v6!x>2!#4n$@0Q?}O3S@1!x5<<!x5&>!x5W;!x52;!x5E@2!x5@!/'r%7!/'T$S@3!v}+!&[1&@2!x5-@2!sS%!x52!uV-=!uV&?!uVW<!uV2<!uVF4!uV@!,+H%7!,+&$S@!+GO+9!uV'4!uV/4!sS%!uV-!zcG!4[-%7!4Zh$S@6!zc4!4[&E7!4[&%S@7!zc?!4Zj5S@8!#8X6!wY'?!wY&A!wYW>!wY2>!wYF9!wY@!/0M%7!/0/$S@:!vK+!&a$&!t}%B!t}W?!t}2?!t}F;!xo/;!ti%!xo0!u>9!,&l%7!,&N$S@<!u>+=Q1R!#h=$@=!sH,O4S@>!'1>+!s{-!sa3!uy+C!uyW@!uy2@!uyF?Q>}!uy+?!u&%2SQ?4!zO%@!v%B!0@m%7!0@O$S@A!uF+>Q!uy%!0@i&!zu%ef0O1Q@>Q?HQ!#U[&7fQ@=!#US%7e!#US17f!#US'@=!#US/!#7%&K!sM$eQ1PQ1Q!s2%O2dO3Q@=O3Q8`Q1=Q@=!sQ$!u:9!/5L%7!/5-$S@B!u:+@f0!s?,O4i3J1bpB013JS@Cf1Q7ff0O6!s~;!4dR%7!4d4$S@D!s~+?!~z&!4dN&g03i1S@E!#3uC!,&9%7!,%s$S@F!#3u3!,&5E!'?s$S@GO3S@H!#3x>!,%x5S@I!#3x0!&v>$!{;0!v_-!td&!/9%/!6jz,@O3S@J!tt,1Jf@!&{>$@K!t~,!/9C%S@L!t{$b!sS,AQ25O2S@M!&|v$@N!#Pl%@O!uG01JfB!#==$P!uP&!/9X5S@QO2S@RO2S@SO2f0Q:kQ@JQ@S!uW$!tq06oO2S@T!',J,S@U!sJ3qO2S@V!',J$@W!sD3tO2S@X!',G$@Y!sD3vO2S@Z!',D$@[!v?3MO2S@\Q1RQ5NO1S@]O3S@^!sj3xO2S@_!',g$@`!sj3!u^$a!sj$7O1S@bO3S@c!sj3{O2S@d!'-2$@e!sD3~O2S@f!'-/$@g!sD272O2S@h!'-+$@i!sD34O2S@j!'-%$@!v~376O2S@l!',~$@m!sA08O2S@n!',x$@!wN$pO2S@!w4$rO2S@sO2S@!v}$uO2S@!vi$wO2S@!v/$yO2S@zO2S@{!tC3;O2S@|!'-Y$@}!sD3?O2S@~!'-V$A0!sD3CO2SA1!'-S$A2!sD3GO2SA3!'-P$A4!sD3KO2SA5!'-M$A6!sD3OO2SA7!'-J$A8!sD3SO2SA9!'-G$A:!sA0VO2SA;!'-A$A<O2SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SAC!{W$UQ@z!#64%!|9%F!/-,%=!t'%f0!{\-!#5c%ADp+01gQ@Tf8Q6oQ!/]3%JQ6oQ2U!#36%6!t,$WQ@y!t,3q!t,16r!t#,Ep+01cQ@Vf8Q6q!t#-q!t#3YQ@x!t#3t!t#2u!t#,Fp+01_Q@Xf8Q6t!t#-t!t#3[Q@w!t#3v!t#2w!t#,Gp+01[Q@Zf8Q6v!t#-v!t#3^Q@vg03iKSAHQ1=Q!~0%!#>A'F!#>AVC!#>A1C!#>ADAIg03iiSAJQ?3Q2M!tp$1Q@]f<Q2MO1SAKQ5n!to$]O2SALO6Q@^!#<G&]!u~/@]!u~'QALQ!#7F$MO2f0O6SAMi3K1ApB213K!uv$`Q@u!vw3x!vw2y!vw,Np+01WQ@_f8Q6x!vw-x!vw3cQ@tQ!vr&a!vr&AIQ!uW&R!uW'bf<Q2RO1SAO!uW'bO2SAPO6Q@c!uW'b!uW0b!uW,P!uW&R!uW'Q!uR-eQ@s!uR3{!uR2|!uR,Rp+01SQ@df8Q6{!uR-{!uR3gQ@r!t#3~!t#170!t#,Sp+01OQ@ff8Q6~!t#-~!t#3iQ@q!t#272!t#23!t#,Tp+01KQ@hf8Q7!/h]'JQ72!t#3kQ@p!t#34!t#25!t#,Up+01GQ@jf8Q74!t#-4!t#3mQ@o!t#36!t#27!t#,Vp+01CQ@lf8Q76!t#-6!t#/!sv28!sv29!sv,Wf~Q@nf8Q78!ss-8!ss-O!'8$7!&Cw$@}QAB!t<3;!t<2=!t<,XfzQ@|f8Q7;!t<-;!v22A0QAA!s|3?!s|2A!s|,YfvQ@~f8Q7?!s|-?!s|32QA@!s|3C!s|2E!s|,ZfrQA1f8Q7C!s|-C!s|34QA?!s|3G!s|2I!s|,[fnQA3f8Q7G!s|-G!s|36QA>!s|3K!s|2M!s|,\fjQA5f8Q7K!s|-K!s|38QA=!s|3O!s|2Q!s|,]ffQA7f8Q7O!s|-O!s|3:QA<!s|3S!s|2U!s|,^fbQA9f8Q7S!s|-S!z}>V!ss2W!ss,_f^QA;f8Q7V!ss-V!z}>Q@JeSA`!z|$LQ@R!t;220!t;1@G!t;'p+07>Q@Kf8Q20!t;,20!u0/@LeSAa!t'$OQ@QQ?b!#7i&M!#;]/G!#;]VD!#;]1D!#;]C!#8|&!0>;$1Q2Gf=Q25!'aR%=Q2GO2SAbO6Q@N!v#&2G!uu/2!uu+QAbQ1JfB!#Kr$Acf0O!$UT$Ki3L2_H!sL$L!#Kw$f:f1g03jmSAdf1Q2UQ2UQ6cf0O5O2i3M2Hr!sU$MpB0120Q@QeSAe!wj,i3N3Hms!t,$!$H1$vi3O4__rc!s:$O!sd$Ni3P4Hinv!s4$P!+_U$n211100001012!s/$0!#WY$vi3Q3Hf!tG%Q!sSER2HR!sR$R!sRC!s+$1!sL'0!sL-122000i3S1e!u-$Si3T5Hacc!uQ%Ti3U4Hac!uK%Ui3V4Hsok!s4$Vi3W3Hfb!s3$Wi3X3Hv!s3%Xi3Y5Hpin!sk%Yi3Z4Hsc!$Y/$Zi3[4Hsc!$['$[i3\2ML!u=$\f0O1Q!'/c'f!'gP'!6UP$!'Yr+!+{Y&!'WW+!'Wi'!'W{'SQ!'XG2HQ2VQ!+y/,Af!$2W'3SAgO3SAhO3SAiO3SAjO3SAkO3SAlQ!+S21AkQ!+Ao1AjQ!+A:1AiQ!'sl1AhQ!'s61AgQ!'\@-!t],f0Q35Q:7Q:`!'\54AfO4eQ!'[}2Q!'[x9AlO3O4SAmeQAmQ!'[s$!'[c'AfQ:!uh$n!'Zn5AnO4SAoeQAoQ!'8_$!&J-$!&HQ$!%T&$!$Nz$!$Ng&!$0L2!$N];VQ!$N]'O3O3SApQ>vQ!$Kv+AqdQAqQ!$Kq3!sN%!$Kq0!$Jv;Q!$Jq%gO1SArQ?3!#_T&Q?5Q?8Q?9Q!$;M,?=O9SAsQAn!#YR%5nQ!$9i3!sF$O4SAtO!$9i%Q!$9d1!tp%!$9H/At!$9H$Q!$5Y8!$3}6!sl'!$3}6Q?NQ?LQ?OQAsO1SAu!$3s7Q?QQ?RQAuO!$3_'AvQ!$3E3Q!$3@0As!#b^1!$2~7Q?X!tJ&w!#t%'!$2t$Q?[!s@&x!$2oI?]Q!u80AvQ!$1BB!ts5!$1$7!tk-!$1$%!tc:!#n;;!$0f0hp!$0f7!$0L/V!$0L$Ay!$0L+AzQ!$/{4SA{!$/~-?e!u{5!$-NA!u{5!$-47!u{-!$-4%!u{4!tR'iQAu!$+v,AvQ!$+SB!tR5!$+97!tR-!$+9%!tR2!wG=n!wG4!$'w4!$']$AzQ!$'14SA|!$'4$?rQAu!$%v,AvQ!$%V??u!uS6!$#~7!uS-!$#~%!uS4!t@+!$#^>?y!t@6!#~-7!t@-!#~-%!t@0!vk={!vk4!#}l4!#}R$AzQ!#|~4SA}!#}%$AvQ!#|j?@2!uA5!#{:8!uA,!#{:&!uA2!#{:/@4!s~6!#yb7!s~-!#yb%!s~-!v?<!#yH0!v?$!#yH4!#y-$AzQ!#x]B@9!t|6!#w,4@;!t|/!#uo%!t|0!sf/!#uU2gO1SA~p!#uU-B0!#uUJ@?QAr!#Z>$!#t&7!#sh/!t4%!#sh6B0!#sh/hQA~Q!#sh%gO!#sh1h!#sh'A~!$J=0B!&<9$!#sk'g!#sk,g!#sk$A~O3SB2!#Iy%A~Q!#rw$h!#rw3!#r]0!x7$!5X,'!#rX:!#r>0!sZ$!#r>4!#qy$AzQ!#qPR!sv$!#qP-!#q@$!#pt$AyQ!#p\'B3Q@QO2SB4O2SB5!#p&,B5Q!#Ow'B4Q!#N~$!sU$QAyg03l8!#9x&2!%q}$f0Q=yQ5}n0113J!,J|'B013SQ1PQ24!vW$=!sc$!#i`&AcQ2GO3f0O2!#LA&]2Hc!s\$]SB6Q!#Lp-!#Li-!#La-p!#LYGp!#LRGp!#LLg!#LG$!#L>$!#L6$!#L-$!#L#$!#Kx$!#Ko$!#Kg$!#K_$p!#KY'n2002!vd%0102!t-$!s'$i3^2b!t,%^!s+$J!#3e;!,V;4Q7bQ24Q7cO2SB7!,Or:!,TR4!,T8-B7!,O\1!,Sg4ei3_2P!#S$$_!#Mw0bO!,XZ%!#KJ%!#K-&d!#UX$6f!%cBVc!#UH4!#i}0B8O3SB9!#O+6HQ24Q8IQ8LQ8MO4SB:!#N`,B;O3SB<!+AZ+d!,HP2!+zF'NQ8aQ96Q9:Q!,9z-9>Q9BQ!,2}~!,2}5!+r[p9eQ!,'P-YO2SB!$xx$!&$L~!&$L~!+1OIeQ!%jw06g!z[Wd!z[D>!%je$B?!%je-!+2V8B>!,&P'!|{$!+2V0dQB8!,&J$!|m&B9Q8GQB;!{#0!,&G0B!{#'7Q9xQ9{Q!+|819~Q:1Q!+z\~!+z\~!{#$:3Q:5Q!zr~!zr~!zr[B?!+wZDB>!+wZ>!yc%G!yc0!#5s+!#[v$9q!sK$L!+w\$B8Q8MO2!sl5B:O4eQ!+98$B!%'7'!#[C+!sK$!#\-'B<O3O4SB@eQB@Q!+8{1eQB>O3!sS&B:Q:gO3SBA!#\;0eQB>QBAO4SBBeQBBQ!+7~1h!$1Z$BC!+7~=h!$1Z$BD!$1Z$BE!sG6tO2SBF!$1]$BG!sG6vO2SBH!$1`$BI!sG6xO2SBJ!$1=$BK!sG6{O2SBL!$0r$BM!sG6~O2SBN!$0u$BO!sG572O2SBP!$0x$BQ!sG64O2SBR!$0{$BS!sG66O2SBT!$0~$BU!sG68O2SBV!$1+$BW!sG6;O2SBX!$0K$BY!sG6?O2SBZ!$0N$B[!sG6CO2SB\!$0Q$B]!sG6GO2SB^!$0T$B_!sG6KO2SB`!$0W$Ba!sG6OO2SBb!$0Z$Bc!sG6SO2SBd!$0]$Be!sG6VO2SBf!$0c$Bg!sG6YO2SBh!$:-$Bi!sG52MO2SBj!+7~$Bk!sG6RO2SBl!+7~$Bm!sG60O2SBnQ!+7~'!0|1%SBo!'&p$BpO2SB!{A$rO2SBsO2SB!{/$uO2SB!zp$wO2SB!zY$yO2SBzO2SB!zG$|O2SB!sl$~O2SC0O2SC1O2SC2O2SC3O2SC4O2SC5!+7~$IQ:kQBEQC5!+7p'BGQC4!+7p'BIQC3!+7p$BKQC2!+7p$BMQC1!+7p$BOQC0!+7p$BQQB~!+7p$BSQB}!+7p$BUQB|!+7p$BWQB{!+7p$BYQBz!+7p$B[QBy!+7p$B]QBx!+7p$B_QBw!+7p$BaQBv!+7p$BcQBu!+7p$BeQBt!+7p$BgQBs!#N-$BiQBr!+7p$BkQBqf8!s1$mQBpf7!s1$o!+7{%`!+7{]BC!#uk-6h!#?\Ve!#?\BC6!+7i5B!+-%&C6Q!+7Y4BF!sD-!+7I3BH!sD-!+793BJ!sD-!+7%3BL!sD-!+6y3BN!sD-!+6i3BP!sD,!+6i4BR!sb-!+6Y3BT!sD-!+6I3BV!t$-!+6I3BX!sb-!+613BZ!sD-!+5q3B\!sD-!+5f3B^!sD-!+5N3B`!sD-!+563Bb!sD-!+4v3Bd!sD-!+4^3Bf!uf-!+4^3Bh!sb-!+4S3Bj!sD-!+4@3Bl!sD-!+4,3!#4]$!tF&!+4,[C7eQC7eQ;sQC6!|F%;vO3SC8eQC!}^$!+&#$!+%^$!+%C7fO1O2SC9!#x^0<4O2SC:O2SC;!#6B$C<O2SC=!+$T~!+$T~!+$T0YO!'N>~!'N>~!'N>~!'N>g?Q!'}m1!w2~!w2y!'}m'C=Q!'}m~!'}mvQ<DQ!'z?2!+1%~!+1%~!+1%~!+1%gQ<IQ<K!'<50!+-C~!+-C~2QC<Q!'v|~!'v|~!'v|1>!{W~!{W~!{W~!{WlMQ!'se5>!{Z~!{Z~C;!&r{%C9QC:!{Z~!{Zy1U!$X1,!'se,!0z3$!$MA$!{k~!{k~!{k~!{kh!'h10!w;'!wG~!wG~!wG-O!'h1-!#JH/!'h&'i!#TEVf!#TEC>!'gp$C!,}a%C?!'gG9C>!'gp$C!,P\%C@!sO>JO2SCA!sO&A!'gp9C>!'gp$CB!sO&B!'gG4SCCeQCCeQ<YQC>Q!%V9$!%_%@!%VF+SCDO2SCEeQCEQ<dQ!'ej'j!viWg!viB!'eX$CFeQCFQ:k!'bc+i!tD&!,u|\!x/@GQ<mO4SCH!'w[&wQ!'c'~!'c'pQ<zQ!'`Y2!'$H~!'$H~!'$H~!'$HyQ=2Q!'\{2!&~%~!&~%~!&~%?CG!#{:$CI!'\{0CI!'\{/Q=5QCG!'\v-Q=7!&}v+iQCGQ!'\K&!s1%!&}h3CH!&}h$Q!&}_'!s\$!&}B%mQ>2O3SCJO4SCKeQCK!&,O&!&|u?!&jbD1!#3cVn!#3cAf!&|^1!&|T6!&|O=CLQ!&|0'>;Q>>O3SCMQ!&m%E!+yO]!#6&?N!xt&O!&lo1CPeQ!s&'!wV%CL!u%%Q!&ed=CO!&ed1CQeQ!s&'!%~,$CL!#yt$!%`R+CN!v0':QCMO3SCRO3SCSeQCSQ5nQ>mQCR!$>T$!$V,4>q!ug$!%|C%!%},0>tQ!%|<$SCT!%fK+CD!%|3V!+#i62QCJO5O7Q!u#%UdQCU!$V~4>qQCT!tG&CJ!y{$!tIQ!'{15SCV!$Wg46l!$Wg%ArQ!%x7'!%{R?!%{J'!%{BYM!se'1!t?,7yO1Q!%x_?CW!$YK'8TQ!#@OF!%o++Q!%o#+!%nm&!$Z//<O9SCXQBA!yr&!$Z/6!sF$O4SCY!$Z/:!wy%!yH5CV!xb&SCZ!$ZK,CY!$ZK<CR!%h~4!+#X]!~&@[!,Tn&3I!%hd5!uJ$CZ!$[e:C[Q?OQCXO1SC\!$[e>C\O!$[e'C]!#mW%!%9J'!/tx5Q!$NQ,6mQC[QCXO!%?Y:6!/w9%6!/w94!#n_$[Q?X!tu&^O!$Lr%C!t%&?[!s@&_O!$\8H!#8x$!&|\\!wU@`Q!vg0!vJ52!vJBnQC`!vJ?7!39:%6n!vJ:`Q!vB-`!sy&!v:9!%L|F!78b%6!78b37h!s=,O!%@&>6!78[,Az!%?|8!78@H!x122!x1Wo!x1Da!x1C4!x1A70QCa!x1@2!$hK,!x17a!x1/a!sy&!x13!v%0!%uc\!v%@bQC\!$`y,!v%+?jQ?T!ux>1QCb!ux5!$gJ,!$a+&Cb!ua/b!sb&!ua1QA{!%d9-!'A[\!#Ql>C\!$a+,!u^,sQ?f!u^>4!tb&!%nh\!wE@c!vb6!$f<+!$b;&Cc!vb/c!tf%!vb3!uO3wQ?k!uO>5!uO&!%ms\!uO@d!uO6!$g9+!$cJ&Cd!uO/d!tf%!uO0QA|!$bI$!uO+@0Q!%jy2!uO0!%had!uO@e!uO6!$g5+!$cX&Ce!uO/e!tf%!uO1!$fs0!u&%!%gS\!u&@f!u&6!$gw+!$d\&Cf!u&/f!tf%!u&-QA}!$c^-;!u&&=!u&W:!}dD!u#3!$g],!%\f0!%ep\!vR@g!v'/gp+07<!v'0!tj0!#80+=!$dM%!/hK&SCh!$e[8!sY/!uE/!%e_\!uE@i!$f_&?ZQCi!tp%!%[x'!uJ7!#:k,!2~z%7!2~z1!$g0&!2~s&!$g0-ChQB1Q!$ex-1!%Zh0!$iv,!%ZN%!$hG&pB013J!$fM9!$k^+?!$k^2!$fM;<!#@a27!/daE7@O1O1SCj!#@d@!/dIC!$g55!up-!t^&!1n:-!%YO-!%YE-!1n:%SCkQ1TQB3!t^0!%Xp'!1mz5SClO2SCmO2SCn!$gl,Cn!s/${Q!%PQ:B!%PQ$!%P5$c!%P58!9AX$!9A}&2NQ!9@{$SCo!u}&!%PN9B!%PN$!%P8$_!%P87!si2!%P83B!%P8$!%Oz$[!%Oz7!si2!%Oz3B!%Oz$!%Od$W!%Od7!si2^Q@vQ!%O_7!%iu\!}n@pQAJQCW!%OH-QAKQ!%O6&AMpB!%NY<B!%NY$!%NC$S!%NC7!uV2!%NC6!tR,!%NC+QAOQ!%N1&!%MY@B!%MY$!%MC$O!%MC7!tR2!%MC3B!%MC$!%M,$K!%M,7!si2!%M,3B!%M,$!%Lo$G!%Lo7!si2!%Lo3B!%Lo$!%LY$C!%LY7!si2!%LY3B!%LY$AVf~!%L@7!sf-!s]28O2QAWfz!%L&7!s],!$L1;:!%L&6B!%L&$AXfv!%Kl7!uE1!%Kl4B!%Kl$AYfr!%KV7!sf2!%KV3B!%KV$AZfn!%K@7!sf2!%K@3B!%K@$A[fj!%K&7!sf2!%K&3B!%K&$A\ff!%Jl7!sf2!%Jl3B!%Jl$A]fb!%JV7!sf2!%JV3B!%JV$A^f^!%J@7!x}=VO2QA_fZ!%J&7!x}=Q@JeQ:kQCkQCm!sz2!%J#2CjO!%J#,:!%J#7!to-Ck!t$$B3QClQB6Q!%G>'QAdf1QCo!%G9-!s~$!%G3&Cl!$y>~!$y>~!$y>U!$xaRV!$xa$Cq!$xaXCq!$xaDp!$x['!$zy;p!$zsF!#D_+6!0~G%6!0~G86!0~G$6!0~GE6!0~G86!0~GH6!0~GEei3`4C1!2D|$3`i3a3Q18!v2$ai3b2Q!s2%b!%MWDc3Q2!#F;$c!sSEd2Q7!sR$d!sREe3Q2!&Sx$e!sSEf3Q2!%'`$f!sSEg3Q2!tU%g!sSEh3Q25!sS$h!sSEi2Q6!sR$i!sREj3Q2!~q%j!sSEk3Q1!'3}$k!sSEl2Q!t#%l!}~7!sR1m2Q!uT%m!sREn3Q1!uU%n!tSEo3Q1!w'%o!sSEp3Q2!t$%p!sSEq3Q2!#7J$q!sSEr2Q!vV%r!uVEs2Q!z/%s!s~Et3Q3!sS%t!sSEu3Q!'8}$3u!tTEv3Q2!u%%v!sS?!%3a$w3AM!w+%wi3x3AM!vd%x!s`+0!t5;y3AM!xh%y!sSEz3AM!~C%z!sSE{3AM!wf%{!udE|3AM!zk%|!sSE}3AM!w;%}!sSE~3AM!w;%~!vfD403A01pB2140i413Wao!s3$1i424Wlbs!s4$2i433Ww!s3%3i443US8!s3$4i453L7!u?$45i464L14!vO$46!y5D473L48!sS$7!sSE84L16!sT%8!sTE94L17!y&$49!sTE:4L18!u,%:!sTE;4L15!ui%;!sTE<4L16!s4$4<!sTE=4L1!#7w$4=!sTE>4L!',7%4>!sTE?4L13!v2%?!sTE@4L19!u\%@!z3D4A3L4!u,%A!t%EB3L6!w4%B!sSEC4L11!tV%C!sTED4L2!s4%4D!sTEE2L!sR%E!uXEF4L10!u+%F!t$EG3L8!w_%G!sSEH3L5!w^%H!sSEI2L!t#%I!sREJ3L8!uW%J!sSEK4L2!#@`$4K!sTEL4L20!tW%L!sTEM4L2!#<1$4M!sTEN4L23!xa%N!sTEO4L2!z:&O!sTEP4L2!w3&!%jqD4Q3L9!sS%Q!y8?!#6J$R2G!u'%Ri4S2G1!s2$S!s^+0!s^8yi4T3_H!s_%Ti4U3SST!s3$U!zREV3SPB!sS$V!sSEW3_H!tb%W!sSEX3_H!vr%X!sSCpB013L!syEY3SSS!sy$Y!sSEZ3RTC!sS$Z!w?C!#KhE2!3;0%2!3;082!3;0$2!3;0E2!3;082!3;0H2!3;0Ee!xx'[2A!z9%[!yY?!vM%\2A5!sR$\!sRC!xo2!sL?!xhl]2A!z7%]!sRE^2A!z6%^!xfg!&]]%2!0dI82!0dI$2!0dIE2!0dI82!0dIH2!0dIEei4_3HHIpB214_i4`3Hfl!s3$`i4a3HKF!s3$ai4b3HIN!vB$bi4c4HOU!#37$c!y>Ed5Hstrm!sU$d!wSEe3H!#3f%e!sSEf3HHD!sS$f!sSEg3HPV!sS$g!sSEh2HW!sR$h!sREi2H!#3k$i!sREj3Hsp!sS$j!z'Ci4k2H!#4?$ki4l4HGR!vd%li4m2MF!s2$!#PYD4n3_H!~4%n!sSEo3_H!~5%o!sSEp3_H!#=T$p!sSC!y>Eq3_H3!ss$q!sSC!sL$T!syEr2Zs!sR$r!sxH!#:BC!sL$!#4Qe2!sr'qi4s2MP!s2$s!w6Et2M!z#%t!txHT!sLH!ul~!ul1!u:%u3Hsc!sy$!#TN'1!{g<v4El!/U0$4vi4w3Eh!s3%w!xjEx3Ew!sS%!#TO=i4y3HS!z4%yi4z3HRZ!s3$!#T%D4{2H!#4V$!#T$'10!u>;|3Hml!sS$|i4}3Hp!s3%}!vS$Ci4~3HRG!s9$~i504HSPLpB0150i513HA!~I$51i523HDI!s3$2i531X!s1$!u5$2Ti542m1!s8$4i554reg!uv$55o").
Qed.

(** * f + 0x4c0 (lookahead < MIN_MATCH, no insert): the setup's three stores, then the match arm when the old
    match_length (the new prev_length) is >= MIN_MATCH (match_length is now 2), else the match_available test *)
Definition noins_st (X : deflate_state) : deflate_state :=
  set_match_length (set_prev_match (set_prev_length X (ds_match_length X)) (ds_match_start X)) 2.
Definition noins_pcL (X : deflate_state) : word :=
  if 3 <=? ds_match_length X then ((waddr! (AddrA.f_deflate_slow + 0x760)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x580)) : word).

(* sw of lw's sign-extended match_start stores match_start's own four bytes (match_start may be >= 2^31) *)
Lemma le4_sxL : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof. intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.
Lemma le4_sx64L : forall x, Z_to_le_bytes 4 (szwrap 32 x mod 2 ^ 64) = Z_to_le_bytes 4 x.
Proof.
  intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. change (8 * Z.of_nat 4) with 32.
  rewrite DeflSlow6_5_free.mod_pow2_le by lia. apply szwrap_eqm. lia.
Qed.

Local Ltac noins_fin HDI HAF X :=
  lazymatch goal with Hms : mstepsF _ _ _ _ |- _ => rewrite ?le4_sx64L, ?le4_sxL in Hms end;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KPrevLength; KMatchLength; KPrevMatch]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold noins_st; rewrite ?(szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
            destruct X; reflexivity |];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    split; [unfold DSlA6a_1.IREGSL, DSlA6a_1.HREGSL; repeat split; reg1 HR Hfr |];
    split; [reg1 HR Hfr|];
    split; [first [let Hc := fresh "Hc" in intros Hc; exfalso; lia | intros _; reg1 HR Hfr] | fr_weak Hfr]
  end.

Lemma noins_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> IREGSL regs ->
  0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x4c0)) : word) m s6a_rom)
           (mkst R (noins_pcL X) M s6a_rom)
    /\ DI m1 M (noins_st X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ IREGSL R /\ getr R 13 = zw (ds_match_length X)
    /\ (3 <= ds_match_length X -> getr R 12 = zw ((S + 160) / 2 ^ 3 + 2147450880))
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_8 ()) [] "#@jlp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5p'6g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Eg008:S1Ff2f1f0O<g009RS1G!s]:Q1EQ1Ff2O8g00:fS1H!sO%5flush!sI$f3O4g00[>S1I!sC%2spf6O3g00CJS1Jg00CeS1Kg00DAS1Lg00D_S1Mf4O1O2Q1KQ!s2%g00?JS1N!vX$1Q!v@%O!uz%PO2O2Q1J!sT$Lg03m3S1Qf5O1O2g01B;S1RQ!s7%g00_kS1SQ!sp&!wJ&T!s6$!wA$UO2S1VO2O2f5Q!v\H!u}&8f7f6O<Q!uJ$F?S1Wg00G@S1X!t;'!s%/1!s+1!s//!s5+!s8%!tq&YO1S1ZO1S1[O1!s$,S1\!s,%]!s</!s9%^!tG:1Q!sT7_!tu=!s/%\!sZ3!s^%`g00HTS1a!v==O6S1b!vb1g00IeS1cg00JBS1d!sV$O1!tR$!{x$eO2S1ff8f7O;!vr%KaS1g!wVM9f8g00M2S1hf7!xh$NLS1i!s2&OdS1j!s2&Q<S1kf7O1O?!t8%=LS1lg00RTS1mg00S2S1nf7O1Q1n!tw&O3!z/$lQ!sG$TLS1o!sG%o!sG-lQ1mQ1d!s?%!uY'O3S1pO2O2O2g00UiS1qQ1>!s%$qQ!}x$!tS%VCS1rQ1Xp,3RNGg00WKS1sp,2fxf=g00>gS1tQ1<!w}-1!xS11!yh7!s%+4O1S1uO1S1vO1S1wO1S1xO1S1y!xV7!x\'zg00?hS1{O3S1|f;g00XLS1}O5Q!tk'1g03nRS1~f:O1f0Q1}O5O4!vM$!|]N<f0g0402S20f:O1!|g$Q!#49B0O8S21!sP$mg027mS22!s1$1iMS23Q1Xf>!#53%5Q1Kg01@CS24!si&N!{b41!vE%25O1S26O1S27!u}$28O1S29O1S2:O2S2;f3O2S2<!sz$0_1S2=f4g01C]S2>f3O1O2!t2$O2S2?Q!tW%6f5f4f3O5!#7c$!#7i%2@!s/%i201vpB1120i211w!s1$1i221a!s1$!#5F$!#6R,1O3S2A!zS'=g00=fS2Bf1Q1tQ15!uT$1Q1YO1S2CO1Q!x0$2DO2S2Eg00@gS2FQ1M!w2$!{D'K!s\'!#42$2G!sG'2!t3%Q2Bf2!t--Z!s~+HO2Q2FQ2=g00_NS2IQ2=p,!#6v%yO1S2JO2S2KQ1SQ1TQ2GO2S2LO2S2M!#456!s%A1!s%O!uA&NO1S2OO1S2PO1S2Q!{T82R!s=7!sE,S!s,%TO2S2UO1S2VO3S2W!x0%Q16Q1!yO$XQ1lg00\RS2Yg00`HS2Zf0g00aOS2[Q2X!va-u!va+\Q!sB225!sB+]!sB&2H!s/'Dg00aoS2^Q2XO!xz$_O3O3O3S2`O2g00bOS2aO3S2b!x&,3f1O2S2cQ2Bf?f1O2O3!z<'31r!y~$3!#4X$!s$'i241MpB0124O2i251R!s3$5O2f0Q1WQ1XQ1^Q1_Q1`Q!#8A2Q1ff:f9O;!yr$!#7pM<f;Q1hf:O1Q1i!s,%j!s,%k!zL$?!#71'Q1n!s?%!#7M5Q1o!sB%!#7H6:!#7H0!uc%!tvS=f<Q1hf;!tv%!s,$j!s,%kf;!tv4;!tv>;!tv;;!tv5Q!#966Q!#91,!#7?'AQ1|f?Q!#7S0Q1~f>!#7N]@f0Q20f>!#7I&!#6}&Q22!s+$3Q1XfB!#6s'!#56&!#51$!#5+$!#5#+!#4o,Q2EQ!#4@$>!|}$!#4@&!#43$>O1O2Q!|y+2XQ!{>,!{5$C!{5/!{07!{''!z~/!xZN?f>Q1hf=!xZ%!s,$j!s,%kf=!xZ4>!xZ>>!xZ;>!xZ7!s{-?!s{>?!s{;?!s{3!yUMEQ1|fC!yU6B!yU^D!yU%B!yU@F!yU_B!yU6B!yUCG!yUW!w_'A!w_>B!w_;B!w_5!s]-C!s];C!s]1!x<MIQ1|fG!x<6F!x<^H!x<%F!x<@J!x<_F!x<6F!x<CK!#;-$d!x?YofE!wD;F!wD1g00bo!#;JCHfGf=!#P7&d4S2e!sY/f!#SK%1pfGO8!sK%e?S2fQ1X!sB%fG!w_$g00fIS2gfGO1!s5%g`S2h!sM'p!sM,hiS2i!tY+fH!v]$g00j0S2j!sz%g00k4S2k!vx%2jfHg00l<S2lp,1pO1Q1fO3!#E,$mIS2m!uy$A!sw&0O1g00mbS2nQ1@O1S2oO3O1S2pQ!sP'fJf1O1Q!s?%!#?J&61x!wP$6!wP1!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!zf%2gfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!}8MNQ1|fL!}86K!}8^M!}8%K!}8@O!}8_K!}86K!}8CP!#6NU!xr2K!xr+J!xr/L!xr$K!xr+K!xr/L!sV$K!xr5L!xa+L!xr3L!xrAN!xrH!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!z^MRQ1|fP!z^6O!z^^Q!z^%O!z^@S!z^_O!z^6O!z^CT!z^W!xP$O!xP$N!xP+O!xP/P!xP$O!xP5P!x?+P!xP3P!xPAR!xPF!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!z#MVQ1|fT!z#6S!z#^U!z#%S!z#@W!z#_S!z#6S!z#CX!z#WgfR!x;/T!x;$S!x;5T!x&+T!x;3T!x;AV!x;D!tK'U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!y^MZQ1|fX!y^6W!y^^Y!y^%W!y^@[!y^_W!y^6W!y^C\!y^W!x/$W!x/$V!x/5X!wv+X!x/3X!x/AZ!x/B!t61Y!s}+Y!t63Y!t6A[!t6>!y=M^Q1|f\!y=6[!y=^]!y=%[!y=@_!y=_[!y=6[!y=C`!y=W!wr-[!wa+\!wr3\!wrA^!wr@!sh$]!sy3]!syA_!sy<!xkMbQ1|f`!xk6_!xk^a!xk%_!xk@c!xk__!xk6_!xkCd!xkWjf_!w]3`!w]Ab!w]>!sf$a!sfAc!sf:!xCMfQ1|fd!xC6c!xC^e!xC%c!xC@g!xC_c!xC6c!xCCh!xCYc!wJAf!wJ:fV!#dDOffeQ1hfdO1Q1i!s,%j!s,%kfd!#|N+nDS2qQ1Xffg00oGS2r!ti'NQ13O1g010OS2sg010nS2t!s8$1MS2uQ1mQ1hfe!$'a%2_S2v!s:/O7!w4$!t''141S2w!t''TQ2s!s%$t!#qn$xQ!sw&i!sc%Q!sr&i!sr957S2y!sr-!se+j!se1j!se-g016=S2z!sj'7HS2{!sj%!v`&1SQ1k!sX$6!sV%8NS2|!sV$!sH$!sD'4!sD%9WS2}!sA23!sA%;3S2~!wrMgff!sg'<g01<HS30!sK$!vk&!u~&!uF&!sQ'5!z%/!}XMkQ1|fi!}X6h!}X^j!}X%h!}X@l!}X_h!}X6h!}XCm!}XW!y|$hQ!{p3!zm'!z%'hfg!z%/!s5&!zh/iQ!{W0!{J-h!{J1h!s`6!{E:!s`0j!s`0z!s`&!{;7h!{;&Q!{6%i!zs+h!{6&Q2}!s<2!#9i$!{+Njfi!sb'<Q!{#-h!{#%!s,$!u$$!sL'!{#2!us'j!vU<i!vU1i!vU3j!vU<!s`0j!s`0z!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!~TWoQ1|fm!~T6l!~T^n!~T%l!~T@p!~T_l!~T6l!~TCq!~T\l!z9<k!z91k!z93m!z9<l!z91l!z93m!z99l!z91m!y{+l!z9-!s<1!z9Tnfm!sb'!z90l!z9%!s,$!u$$!sL'5!}f7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!}&UsQ1|fq!}&6p!}&^r!}&%p!}&@t!}&_p!}&6p!}&Cu!}&\p!yU<o!yU1o!yU3q!yU9p!yU1q!y?+p!yU-!s<1!yUTrfq!sb'!yU0!u<$i!s,%j!s,%!sL%5!|F0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$j!s,%!sL%5!{bSwQ1|fu!{b6t!{b^v!{b%t!{b@x!{b_t!{b6t!{bCy!{bW!xq$t!xq9s!xq1u!x[+t!xq-!s<1!xqTvfu!sb'!xq0t!xq%!s,$j!s,%!sL%5!z~-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$j!s,%!sL%5!zVQ{Q1|fy!zV6x!zV^z!zV%x!zV@|!zV_x!zV6x!zVC}!zVW!xI$x!x3+w!xI-y!s<+x!xIWzfy!sb'!xI0x!xI%!s,$j!s,%!sL%5!z-+}fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$j!s,%!sL%5!ykNp+01@Q1|f}!yn6|!yn^~!yn%|!yn?p+01A!yq_|!yq6|!yqBp+01B!ytW}f|!x7+{!x7W~f}Q1k!v1&!x7-|!x7%!s,$j!s,%!sL%5!yY&!t2M!x=$f~Q1kf}!t53}!t5%!s,$j!s,%!sL%5!yDPDQ1|!vb$!yG5!x>$!yJ]p+01C!yM$!so&!yPAE!yP^!t/'!yS2!s='!yVCF!yVW!x4Q!t6$AQ1k!xA$!v&&g01=ZS31!sG$O1Q1J!sz&!s6+Q2ig01?1S32!t1@!t#&AO1O8!w>$!si%!{:%j!xN%!$]$'EO2S33Q1EO!#fp2p+01D!#w]@!z@,!tt+i!s0+j!s0+k!s0&!zLRH!zL&F!zL9E!zLaG!zL+E!zLCI!zLbE!zL9E!zLFJ!zLS!sP%f0Q!y`%D!y`2E!y`'Q!y[ID!y['!vR$E!y[/EQ!yN=G!#~,B!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#yc>!{-1F!{-+F!{-+F!{-+F!{-TL!{-&J!{-9I!{-aK!{-+I!{-CM!{-bI!{-9I!{-FN!{-[!y?,H!y?RH!y?'J!ts%!y?-I!y?>K!$#|B!tNKI!tN'K!tS$!tN/J!tN>L!#{r<!ze1J!ze+J!ze+J!ze+J!zeTP!ze&N!ze9M!zeaO!ze+M!zeCQ!zebM!ze9M!zeFR!#6m[!y,LK!y,'!tc$L!y,/M!y,>O!$%yA!x$%!sf=P!$%y:!yk1N!yk+N!yk+N!yk+N!ykTT!yk&R!yk9Q!ykaS!yk+Q!ykCU!ykbQ!yk9Q!ykFV!yk]!wF$P!xE>S!xEIQ!xE+Q!xE+Q!xE+QO1O5g01@`!wDC!%0F'ra!wQ/,2HH!wE%!v=%1E!sD$O2Q1K!sN&SQ!%/%$2QO1S34O2S35O2S36O2S37!sa-Lp,1SO2S38!w/$!$wz+!$w61!s+$!${s$!s$/S39O2S3:Q!t,%;O2S3!th+RQ1L!#|/'!tl$Q2=!#|@,c!ts$!$e-'2S3=O2!sp$O2S3>!tt/!#qH'!sm,!#qY&!s[0?!s[1y!s[3y!tJ1o!tJ-@!sm-A!sm1l!sm3!$10,!s[,B!s[1{!s[3!s7&!v|32NO1S3CO1S3DO1S3EO1S3FO1S3G!t'-H!t'/g01BWS3I!yB$!t1-!s8+!t>$>g01D=S3J!%%g$D]Q1k!uf'!uh$KO1S3Lg01F8!sA/S3MO2S3NO2S3O!tO+P!tL/GUS3Q!tL-R!tL$!s8'!#l&$g01HZ!tA3RO2S3S!s{+TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[!#6q$37Q3[!#5bOY!#5b%W!#5b8V!#5b`X!#5b'V!#5bBZ!#5baV!#5b8V!#5bE[!#SdU!w0&JQ3<Q3Z!w9P]!w9&[!w99Z!w9a\!w9+Z!w9C^!w9bZ!w99Z!w9F_!w9W!w0%JQ3>Q3Y!w9Pa!w9&_!w99^!w9a`!w9+^!w9Cb!w9b^!w99^!w9Fc!w9W!w0%JQ3?Q3X!w9Pe!w9&c!w99b!w9ad!w9+b!w9Cf!w9bb!w99b!w9Fg!w9W!w0%JQ3AQ3W!w9Pi!w9&g!w99f!w9ah!w9+f!w9Cj!w9bf!w99f!w9Fk!w9W!w0%JQ3BQ3V!w9Pm!w9&k!w99j!w9al!w9+j!w9Cn!w9bj!w99j!w9Fo!w9W!w0%JQ3HQ3U!w9O21!w9&o!w99n!w9`20!w9+n!w9B22!w9bn!w99n!w9E23!w9W!w0%JQ3PQ3T!w9P5!w9%23!w9822!w9a4!w9'22!w9C6!w9a!t/$!w95!s=$!w9C7!w9WPQ3Tg01J3p!#QzcKQ1LQ1F!#L4$1FQ1EO2O2g01KG!t'i!sN'O2S3\Q1K!s6'Q1N!%O5$3]O2S3^!tC$L_!tC]A!tC'g01N5S3_Q33!#TD611Q26O1S3`O1S3aO2S3bO2S3c!tP$OH!tPUN!%LrB7O1S3dO1S3eO1S3fO!#Tw3g!u;,S3h!#uy$PdS3i!#tl'3gO2S3j!s-&k!}$$ip,1Sg01R5S3lO2S3m!s=%!#U=+3=O2S3n!s='!#Te-S3o!s='!#TG&3@O2S3p!s='!#So-S3q!s='!#SQ%g01S9S3rO2S3sQ3i!#R_,!#Qu$tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!sz$kQ3z!#3?O=!#3?%;!#3?8!%X7X!wJ%+02<!#3?'!%X8E!s\$f0O8S3|Q!#3c7>!#3ca:!#3c8:!#3cE?!#3cV!wT%JQ3mQ3y!w]PA!w]&?!w]9>!w]a@!w]+!%LL'!w9;B!w9b>!w99>!w9F!%LXV!w0&JQ3nQ3x!w9PE!w9&C!w99B!w9aD!w9+B!w9CF!w9bB!w99B!w9F!%J<V!w0&JQ3oQ3w!w9PI!w9&G!w99F!w9aH!w9+F!w9CJ!w9bF!w99F!w9FK!w9W!w0%JQ3pQ3v!w9PM!w9&K!w99J!w9aL!w9+J!w9CN!w9bJ!w99J!w9FO!w9W!w0%JQ3qQ3u!w9PQ!w9&O!w99N!w9aP!w9+N!w9CR!w9bN!w99N!w9FS!w9W!w0%JQ3sQ3t!w9PU!w9&S!w99R!w9aT!w9+R!w9CV!w9bR!w99R!w9FW!w9WsQ3tp!zr%G!u~E!%Tu%1TAS3}!w>$O1!s8%UXS3~!uz&!%;|$3l!w2%!s=,!#H%/!sB4w!sB>!#H3,!sB4!#H8,!sB4!#th&3r!xf&m!s%$K!#H>+f1O2S40!w3$=f2!s5%1Q3OO2S42!#xY$f2O2S43g01VeS44!t,&Zf4f3O4!w5%S4!%uS/i274len'!wL$7i282P!s2%!v^&X1S46!tu,!$A[&FO2S47Q24!w9%O2S48!u/$g01YAS49!w9,!uA-Q!uA0:Q1KQ41Q3SO2S4;Q!tg1!t_%!tY/Z]S4<!we5!z@$!s?+!%'70!s?,!#K}/3!#|#%3RO2S4=!sK&V!#v],3R!z]'!zW1!s$/!~UPZ!~U&X!~U9W!~UaY!~U+W!~UC[!~UbW!~U9W!~UF!%AvV!}s%W!y`%!|?+X!}n9X!}n>X!}n>X!}n>X!}n>X!}n;40Q42Q43Q!}:+]!}:1>!{Q>Q!}#+XQ47Q!|g&Q!|b%X!|b/4:Q4;Q!ssB<!v853!s?0!|A9X!|A3!|6+Y!|6T!vQ-Y!x$9Y!x$>Y!x$>Y!x$>Y!x$>Y!x$M^!x$1?!x$HY!x$5Y!x$6?!x$EY!x$;Y!x$;Y!x$<Z!x$P!#56O^!#56%\!#568[!#56`]!#56'[!#56B_!#56a[!#568[!#56E!%IoV!zP+[!|#9\!|#>\!|#>\!|#>\!|#>\!|#Ma!|#1@!|#H\!|#5\!|#6@!|#E\!|#;\!|#;\!|#<]!|#R!vO-]!wg>]!wg>]!wg>]!wg>]!wgMb!wg1A!wgH]!wg5]!wg6A!wgE]!wg;]!wg;]!wg<^!wgN!#4fOb!#4f%`!#4f8_!#4f`a!#4f'_!#4fBc!#4fa_!#4f8_!#4fEd!#4f^_!{f>`!{f>`!{f>`!{f>`!{fMe!{f1B!{fH`!{f5`!{f6B!{fE`!{f;`!{f;`!{f<a!{fP!vM-a!wI>a!wI>a!wI>a!wIMf!wI1C!wIHa!wI5a!wI6C!wIEa!wI;a!wI;a!wI<b!wIL!#4/Of!#4/%d!#4/8c!#4/`e!#4/'c!#4/Bg!#4/ac!#4/8c!#4/Eh!#4/^c!{H>d!{H>d!{H>d!{HMi!{H1D!{HHd!{H5d!{H6D!{HEd!{H;d!{H;d!{H<e!{HN!vK-e!w'>e!w'>e!w'Mj!w'1E!w'He!w'5e!w'6E!w'Ee!w';e!w';e!w'<f!w'J!#3KOj!#3K%h!#3K8g!#3K`i!#3K'g!#3KBk!#3Kag!#3K8g!#3KEl!#3K^g!{&>h!{&>h!{&Mm!{&1F!{&Hh!{&5h!{&6F!{&Eh!{&;h!{&;h!{&<i!{&L!vI-i!ve>i!veMn!ve1G!veHi!ve5i!ve6G!veEi!ve;i!ve;i!ve<j!veH!~gPn!~g&l!~g9k!~gam!~g+k!~gCo!~gbk!~g9k!~gE30!~g_k!zd>l!zdL31!zd1H!zdHl!zd5l!zd6H!zdEl!zd;l!zd;l!zd<m!zdJ!vG-m!vGM2!vG1I!vGHm!vG5m!vG6I!vGEm!vG;m!vG;m!vG<n!vGF!~'O32!~'%30!~'9o!~'`31!~'+o!~'B33!~'bo!~'9o!~'F4!~'_o!zFM5!zF1J!zFG30!zF430!zF6J!zFD30!zF:30!zF:30!zF;31!zFFg01\1!#4Z&g01]Kg01]f!s8'!~-$g01_8!s83`F!s\-aKQ2[g01baS4Kg01ceg01diQ1<g01eOO2O1Q2^Q4KO1O3!vD$g01f\!sw%1g01h5!s2&!td%fIO3!uZ%!z9+1g01jOS4L!&#-&!s%/xO1S4MO1S4NO1S4OO1S4PO1S4QO1S4Rg01k_S4SO5!sv-Q4SQ!sA$loS4T!%JT'!sF'2Q4LQ4RQ!s\12!s\%Q4TO!%'tO37!}y&5!}y834!}ya6!}y'34!}yC8!}ya!t/$!}y5!s=$!}yC9!}yV!u-+4!wV85!wV-!wf%!'465!v@$!vv%!s_+7Q2=Q2;!$T</2CO1S4UO1O1S4VO1O2S4WQ4R!$W:'5!siB;O1S4XO1S4Y!sd%ZQ4R!%'/,!sB%[O2S4\!ssD!ta%!{1$]O1S4^O1S4!#f[$2S4`!t$1!sZ/3dO1S4a!u=%b!s,%cO2S4d!tBG1Q3!u}$e!t8$!t<&f!t<8!$WT$8O1S4g!sT'S4hO2S4i!t9I!w8%j!t9/k!vQ2_O1S4lO2S4m!sz@!ww$!sh$n!sh-3GO2S4o!s`@3F!s`'p!vs:25O1S4q!uV%rO1S4sO2S4t!s}>xO1S4uO2S4v!wp=1ZO1S4wO1S4!sV$y!t0%zO2S4{!t'>!w9$|O2S4}!t';!'8v'S4~O2S50!su=3E!ut$51!sr;!'3E&!$\x32S52!s~=4yO1S53O2S54Q4RQ1NQ2RO1S55!sZ:!ws$56!vN>1Q28!tP37!tP;LO2S58!tH'NO1S59!sR:!vB%:!tH%Q!'-o0!tH'!xn%!vq$5;O2S5<Q2!t1$=Q2TO2S5>!t';lO2S5?!|Q:!#3v$!uC'@!xd>;O1S5AO2S5B!vA:3!}k+S5CO2S5D!su>w!t@%E!v?&11!s%Q!'0,@!tT'F!v2;zO2S5GQ4Rp,1S!sK;cO2S5H!uc-!yd%I!#3cE!#4@+O2S5J!#4n<29!t~/KO2S5L!t^;[O2S5M!z^=!sr1NO2S5O!sr:2JO2S5P!}%>uO1S5!'4I'S5RO2S5!vI;!x]%TQ4RQ5<!v==28O1S5UO2S5V!tI$K!vi@4r!tI%WO2S5X!wN/!s8$Y!t[;!ty$Z!w:;v!uJ,!vo$!#;Q=4x!x-%]!sr-4uO2S5^!wj;sO2S5_!tJ:!vn/`O2S5a!#?3-!tG/b!tG%b!uk/!vV$c!&9{0!s$M!#D]O<!#D]%:!#D]89!#D]`;!#D]'9!#D]B=!#D]a!{x%!#D]39!#D]E>!#D]^9Q!#CA>:Q!#By$!#Be3:Q!#B8$!#Ab3:Q!#A;$!#@h3:Q!#@A$!#@,3:Q!#?p$!#?d3:Q!#?O$!#>~3:Q!#>k$!#>:3:Q!#>#$!#=\3:Q!#=L$!#<u3:Q!#<b$!#<Z3:Q!#<O$!#;}3:Q!#;r$!#;j3:Q!#;_$!#:~3:Q!#:s$!#:S3:Q!#:@$!#9u3:Q!#9e$!#8e3:Q!#8Z::Q!#8O$!#8C3:Q!#7|$!#7T3:Q!#7I$!#6y3:Q!#6n$5!t26!#688:Q!#5}9:Q!#5e$!#5Y3:Q!#5N$!#5'3:Q!#4s$!#4g3:Q!#4\$!#490:Q!#4%$!#3u^!t3-;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V<;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V;;!{V8;!{Vb!#<KO@!#<K%>!#<K8=!#<K`?!#<K'=!#<KBA!#<Ka=!#<K8=!#<KEB!#<K^=!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U;>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U:>!#3U7>!#3Uc!t1-?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;<?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;8?!{;`!#;hO!&9d%3!&9d83A!#;h`!&9d'3A!#;hB!&9da3!&9d83!&9dE3F!#;h^A!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3:;B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3::B!#3:7B!#3:a!t/-C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx<C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx8C!zx^!#;2O!&FJ%3!&FJ83E!#;2`!&FJ'3E!#;2B!&FJa3!&FJ83!&FJE3J!#;2^E!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w<F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w;F!~w8F!~w`!t,-G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z]<G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z]8G!z]\!#:TO!&Qp%3!&Qp83I!#:T`!&Qp'3I!#:TB!&Qpa3!&Qp83!&QpE3N!#:T^I!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\<J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\;J!~\8J!~\^!t'-K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB<K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB8K!zBZ!#9vO!&]%%3!&]%83M!#9v`!&]%'3M!#9vB!&]%a3!&]%83!&]%E3R!#9v^M!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A<N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A;N!~A8N!~A\!t%-O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#<O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#8O!z#X!#9@O!&hV%3!&hV83Q!#9@`!&hV'3Q!#9@B!&hVa3!&hV83!&hVE3V!#9@^Q!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~<R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~;R!}~8R!}~Z!t#-S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd<S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd8S!ydV!#8bOX!#8b%V!#8b8U!#8b`W!#8b'U!#8bBY!#8baU!#8b8U!#8bEZ!#8b^U!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c<V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c;V!}c8V!}cX!s}-W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI<W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI8W!yIT!#8+O\!#8+%Z!#8+8Y!#8+`[!#8+'Y!#8+B]!#8+aY!#8+8Y!#8+E^!#8+^Y!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H<Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H;Z!}H8Z!}HV!s{-[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-<[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-8[!y-R!#7NO`!#7N%^!#7N8]!#7N`_!#7N']!#7NBa!#7Na]!#7N8]!#7NEb!#7N^]!},;^!},;^!},;^!},;^!},;^!},;^!},;^!},;^!},<^!},;^!},;^!},;^!},;^!},;^!},;^!},;^!},;^!},;^!},8^!},T!sy-_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk<_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk8_!xkP!#6pOd!#6p%b!#6p8a!#6p`c!#6p'a!#6pBe!#6paa!#6p8a!#6pEf!#6p^a!|j;b!|j;b!|j;b!|j;b!|j;b!|j;b!|j;b!|j<b!|j;b!|j;b!|j;b!|j;b!|j;b!|j;b!|j;b!|j;b!|j;b!|j8b!|jR!sw-c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP<c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP8c!xPN!#6:Oh!#6:%f!#6:8e!#6:`g!#6:'e!#6:Bi!#6:ae!#6:8e!#6:Ej!#6:^e!|O;f!|O;f!|O;f!|O;f!|O;f!|O;f!|O<f!|O;f!|O;f!|O;f!|O;f!|O;f!|O;f!|O;f!|O;f!|O;f!|O8f!|OP!su-g!x5;g!x5;g!x5;g!x5;g!x5;g!x5<g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x58g!x5L!#5\Ol!#5\%j!#5\8i!#5\`k!#5\'i!#5\Bm!#5\ai!#5\8i!#5\En!#5\^i!|4;j!|4;j!|4;j!|4;j!|4;j!|4<j!|4;j!|4;j!|4;j!|4;j!|4;j!|4;j!|4;j!|4;j!|4;j!|48j!|4N!ss-k!wr;k!wr;k!wr;k!wr;k!wr<k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr8k!wrJ!#4~N40!#4~%n!#4~8m!#4~`o!#4~'m!#4~A41!#4~am!#4~8m!#4~D42!#4~^m!{q;n!{q;n!{q;n!{q;n!{q<n!{q;n!{q;n!{q;n!{q;n!{q;n!{q;n!{q;n!{q;n!{q;n!{q8n!{qL!sq-o!wW;o!wW;o!wW;o!wW<o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW8o!wWH!#4HO4!#4H$42!#4H741!#4H_43!#4H&41!#4HB5!#4H`!t/$!#4H4!s=$!#4HB6!#4H]41!{V:42!{V:42!{V:42!{V;42!{V:42!{V:42!{V:42!{V:42!{V:42!{V:42!{V:42!{V:42!{V:42!{V742!{VJ!so-3!w<;3!w<;3!w<<3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<83!w<F!#3jO8!#3j%6!#3j85!#3j`7!#3j'5!#3jB9!#3ja5!#3j85!#3jE:!#3j^5!{;;6!{;;6!{;<6!{;;6!{;;6!{;;6!{;;6!{;;6!{;;6!{;;6!{;;6!{;;6!{;86!{;H!sm-7!vy;7!vy<7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy87!vyD!#34O!&';%4!&';84!&';`4!&';'4!&';B4!&';a4!&';84!&';E4!&';^49!zx;!%~^;4!%~^:4!%~^:4!%~^:4!%~^:4!%~^:4!%~^:4!%~^:4!%~^:4!%~^:4!%~^74!%~^D!sk0!%yf;4!%yf:4!%yf:4!%yf:4!%yf:4!%yf:4!%yf:4!%yf:4!%yf:4!%yf:4!%yf74!%yfB!~VP!%yF%4!%yF84!%yF`4!%yF'4!%yFB4!%yFa4!%yF84!%yFE4!%yF^4=!z]<!%tn:4!%tn:4!%tn:4!%tn:4!%tn:4!%tn:4!%tn:4!%tn:4!%tn:4!%tn74!%tnB!si0!%ou:4!%ou:4!%ou:4!%ou:4!%ou:4!%ou:4!%ou:4!%ou:4!%ou:4!%ou74!%ou@!}wP!%oU%4!%oU84!%oU`4!%oU'4!%oUB4!%oUa4!%oU84!%oUE4!%oU^4A!zA;!%j|:4!%j|:4!%j|:4!%j|:4!%j|:4!%j|:4!%j|:4!%j|:4!%j|74!%j|@!sg0!%f':4!%f':4!%f':4!%f':4!%f':4!%f':4!%f':4!%f':4!%f'74!%f'>!}@P!%ec%4!%ec84!%ec`4!%ec'4!%ecB4!%eca4!%ec84!%ecE4!%ec^4E!y~;!%a2:4!%a2:4!%a2:4!%a2:4!%a2:4!%a2:4!%a2:4!%a274!%a2>!se0!%\9:4!%\9:4!%\9:4!%\9:4!%\9:4!%\9:4!%\9:4!%\974!%\9<!|bP!%[q%4!%[q84!%[q`4!%[q'4!%[qB4!%[qa4!%[q84!%[qE4!%[q^4I!yc;!%W@:4!%W@:4!%W@:4!%W@:4!%W@:4!%W@:4!%W@74!%W@<!sc0!%RG:4!%RG:4!%RG:4!%RG:4!%RG:4!%RG:4!%RG74!%RG:!|+P!%R#%4!%R#84!%R#`4!%R#'4!%R#B4!%R#a4!%R#84!%R#E4!%R#^4M!yH;!%MN:4!%MN:4!%MN:4!%MN:4!%MN:4!%MN74!%MN:!sa0!%HU:4!%HU:4!%HU:4!%HU:4!%HU:4!%HU74!%HU8!{NP!%H5%4!%H584!%H5`4!%H5'4!%H5B4!%H5a4!%H584!%H5E4!%H5^4Q!y,;!%C\:4!%C\:4!%C\:4!%C\:4!%C\74!%C\8!s_0!%>c:4!%>c:4!%>c:4!%>c:4!%>c74!%>c6!zpP!%>C%4!%>C84!%>C`4!%>C'4!%>CB4!%>Ca4!%>C84!%>CE4!%>C^4U!xj;!%9j:4!%9j:4!%9j:4!%9j74!%9j6!s]0!%4q:4!%4q:4!%4q:4!%4q74!%4q4!z:P!%4Q%4!%4Q84!%4Q`4!%4Q'4!%4QB4!%4Qa4!%4Q84!%4QE4!%4Q^4Y!xO;!%/x:4!%/x:4!%/x74!%/x4!s[0!%'#:4!%'#:4!%'#74!%'#2!y\P!%&_%4!%&_84!%&_`4!%&_'4!%&_B4!%&_a4!%&_84!%&_E4!%&_^4]!x4;!$~-:4!$~-74!$~-2!sY0!$y5:4!$y574!$y50!x~P!$xm%4!$xm84!$xm`4!$xm'4!$xmB4!$xma4!$xm84!$xmE4!$xm^4a!wq;!$t<74!$t<0!sW0!$oC74!$oC-!xHP!$n{%4!$n{84!$n{`4!$n{'4!$n{B4!$n{a4!$n{84!$n{E4!$n{^4e!wV8!$jJ-g01n;!vI'g01oN!vbC!+{A3!vo%!+~0$O!/0X%g020bS5dp,1SQ4|O2S5eQ1LO3g021B!sp&3HWF!yW%!/K]%2Q4YO1S5fO!/6l-!,#|$!s5'!'=42!s%%5!'FC'S5g!s,%!-M%$2g022Q!t?;3O!/2K-!+Xt$!/W^+!+~k'9O1S5iO2S5j!sy&3`!sy8LQ3M!sm%3MQ1VO2S5k!sV$4n!vu^Q2t!-Q'&g026ES5lg0270S5m!sA-!u5&L!uO'O2S5ng027HS5o!{7&5mQ2>Q1Rg028LS5pQ2tQ1Lg028nS5qQ1m!'H-%r!-RC'!vD'!sD&!t%,sO<g029HS5tQ3KO1S5u!uy'!si$vg029m!xn-wQ!,WH$1L!s7$!s1&5eO2S5x!{E+000S5yg02:^S5z!/PW'5{!uS'TO2S5|!sd&2G!ul+!'I+$}!si'~!s/&60!sQ&!s_$61g02;FS62g02;bS63!t0%f1O3pB0000i292Ha!|Z$9S64Q61Q6!tz'!t1$6!+\u+!sI$6Q!tu%34O2S67Q!tj+34!tj+3!,]:'S68!s/'9!t&&!tR%34!tR,!tL':!tL0!sk,!tI';!tI&1UO2S6<!tI,1U!x{,V!tI,=!s/'>!tI01U!tI5?!tI0!sk,!tI'@!ul'aO2S6A!ul-a!ul,b!tI,!+;V%S6C!ul1a!tI5D!ul1b!tI3E!tI&!}G$6F!tI,5i!tI+5j!tI,!'xD%S6H!tI05i!tI5I!tI0!sk,!tI'Jg02<FS6KQ!'P5&6L!sS'<O2Q65!s4'=!sa-!tK$Mf2Q5qg02=7S6Ng02=]S6O!zW'O2Q5|eS6PO1S6QQ6Gf5Q!s3%RQ6Bf8!s3&SQ6=f;!s3&TQ68f>!s3&UQ5~Q2^g02>>S6VO1g02>jS6WQ!s3&?JS6XQ1m!s3%hS6Y!s3'@FS6Zg02@jS6[!s;'AUS6\g02B4S6]Q6]g02BTS6^g02C4S6_!#81$C_S6`!#3<'6ag02DBS6bQ!s<&!#34'6cO4g02DiS6dO7g02EIQ!t;&Q6^O2S6eg02Ekf0!vE$Q2Yg00^QS6fO2S6gQ1l!s9$2F]f0f2O2Q6fO3dg02GI!tM%f1O3O4S6hi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q5nf0i2=7__arith!s<$=i2>8__sat267!s8$>i2?!s8'5!s8$?i2@!s8'3!s8$@i2A!s8'1!s8$Ai2B!s8&59!s8$Bi2C!s8'!t$%Ci2D!s8'8!s8$D!sP'E!st'0!s8$E!sz'F!s>'2!s8$F!tL'G!s>'4!s8$G!tv'H!s>'6!s8$H!uH'I!s>'!tF%Ii2J4cstr!s4$JO4Q5lQ5m!-cu+sQ4RO1S6!|u'!#<-&N!'bz$6jO2S6kQ!#9c3Q5p!#9E4sQ6iQ6j!#9N%6jO2O<Q5uQ5vQ5wQ5yQ5{Q60Q64Q66Q67Q69Q6:Q6;Q6<Q6>Q6?Q6@Q6AQ6CQ6DQ6EQ6FQ6HQ6IQ6JQ6LQ6MQ!|W$Q!|P$Q!|I$Q!|B$Q!|;'!|%$Q!|1&Q!|+&Q!|#&Q6Z!z`,\Q!{k$Q6^Q!{a$Q6cQ!{L+!u2$4Q6dO7Q6eQ6!yZ%:!s+$;!s+$<Q6kf!x3%=!wC%!wa%!x#%!xE%!s+$B!s+$C!s+$D!s8-E!sJ-F!s\-G!sn-H!t$-I!s+$JO4O@g02Ghg02HoS6lg02IKS6m!|B$mO2S6nQ2tg02IkQ3g!#?|$2sp!#@%0O6S6og02K>S6p!s`%Q1LQ1LO4S6qO4Q6lQ6n!xP+6oQ6qO4O2Q3hQ!,=2Y5!'{a%50!#Io8!'{a`51!#Io'!'{aB5!'{aa4!'{a84!'{aE5!'{aW!,<f[56!w9&4!w9853!w9a5!w9'53!w9C7!w9a!t/$!w95!s=$!w9C8!w9W!,<f[5:!w9&8!w997!w9a9!w9+7!w9C;!w9b7!w997!w9F<!w9W!,<f[5>!w9&<!w99;!w9a=!w9+;!w9C?!w9b;!w99;!w9F@!w9W!,<f[5B!w9&@!w99?!w9aA!w9+?!w9CC!w9b?!w99?!w9FD!w9W!,<f[5F!w9&D!w99C!w9aE!w9+C!w9CG!w9bC!w99C!w9FH!w9W!,<f[5J!w9&H!w99G!w9aI!w9+G!w9CK!w9bG!w99G!w9FL!w9W!,<f%5D!0-y-!u?$!tS$g041QS6r!sA0!-=[%!tM&!tJ%!0&3+3eO1S6s!0&6$6tO!0-5$IQ4\!#Tb%uO1S6v!sj@4qO1S6w!sj&x!sj,d!sj&yO1S6z!sj@1YO1S6{!sj&|!sj+5a!sj&}O1S6~!sjA[O1S70!sj%71!tV,i!sj%72O1S73!uBAjO1S74!sj&5!sj,m!sj&6O1S77!tVAvO1S78!sj&9!sj,o!sj&:O1S7;!sj@5QO1S7<!sj&=!sj,t!sj&>O1S7?!#gi%!sg359!s_&@!s_&MO1S7AO!yy2!}kPO!}k&M!}k9L!}kaN!}k+L!}kCP!}kbL!}k9L!}kFQ!}kV!}E2N!xe5O!z=-eO1S7B!x+&C!x+$p,1S!u#+!s]:]O1S7D!s]&E!xc%5IO1S7F!s_@2PO1S7G!s_&!09l%5LO1S7I!s_@!#Wt$!s\$J!s\&OO1S7K!s\=4|!sW&L!sW&SO1S7M!sW=6j!sW&N!sW&aO1S7O!v$A!sJ$P!s_&Q!s_&<O1S7R!v$A!~7$S!s_&T!|F&TO1S7U!t@AUO1S7V!s_&W!t@&cO1S7X!s_AgO1S7Y!s_&Z!t@&KO1S7[!s_=5i!sW&\!t8&YO1S7]!sW=3]!sW&^!sW&\O1S7_!#3@1!tf+T!sT&`!t^&;O1S7a!#3@2!#3H+!tC1PQ6tO2Q!#9#6PQ6xO2Q!#8V6PQ6|O2Q!#8,6PQ71O2Q!#7\6PQ75O2Q!#736PQ79O2Q!#6b6PQ7=O2Q!#693PQ7@O2Q!#5{aS!#5{%Q!#5{8P!#5{`R!#5{'P!#5{BT!#5{aP!#5{8P!#5{EU!#5{R!sP%f0!wV0QQ!#5UARQ7EO2Q!#576RQ7HO2Q!#4q6RQ7JO2Q!#4V6RQ7LO2Q!#4@6RQ7NO2Q!#4&6RQ7QO2Q!#3d6RQ7TO2Q!#3F6RQ7WO2Q!#3$6RQ!~j$!~b7RQ!~T$!~L7RQ!~>$!~64RQ!~$$!}xMS!vu=S!vu=S!vu=S!vu=S!vu=S!vu=S!vu=S!vu=S!vu=S!vu=S!vu:S!vuA!sm3T!#5m<T!#5m<T!#5m<T!#5m<T!#5m<T!#5m<T!#5m9T!#5mgW!#5m%U!#5m8T!#5m`V!#5m'T!#5mBX!#5maT!#5m8T!#5mEY!#5mgU!}U=V!}U=V!}U=V!}U=V!}U=V!}U=V!}U=V!}U=V!}U=V!}U=V!}U:V!}UQW!vX=W!vX=W!vX=W!vX=W!vX=W!vX=W!vX=W!vX=W!vX=W!vX:W!vX?!sk3X!#5,<X!#5,<X!#5,<X!#5,<X!#5,<X!#5,<X!#5,9X!#5,g[!#5,%Y!#5,8X!#5,`Z!#5,'X!#5,B\!#5,aX!#5,8X!#5,E]!#5,gY!}8=Z!}8=Z!}8=Z!}8=Z!}8=Z!}8=Z!}8=Z!}8=Z!}8=Z!}8:Z!}8O[!v;=[!v;=[!v;=[!v;=[!v;=[!v;=[!v;=[!v;=[!v;:[!v;=!si3\!#4K<\!#4K<\!#4K<\!#4K<\!#4K<\!#4K<\!#4K9\!#4Kg_!#4K%]!#4K8\!#4K`^!#4K'\!#4KB`!#4Ka\!#4K8\!#4KEa!#4Kg]!|s=^!|s=^!|s=^!|s=^!|s=^!|s=^!|s=^!|s=^!|s:^!|sM_!uv=_!uv=_!uv=_!uv=_!uv=_!uv=_!uv=_!uv:_!uv;!sg3`!#3i<`!#3i<`!#3i<`!#3i<`!#3i<`!#3i<`!#3i9`!#3igc!#3i%a!#3i8`!#3i`b!#3i'`!#3iBd!#3ia`!#3i8`!#3iEe!#3iga!|V=b!|V=b!|V=b!|V=b!|V=b!|V=b!|V=b!|V:b!|VKc!uY=c!uY=c!uY=c!uY=c!uY=c!uY=c!uY:c!uY9!se3d!#3/<d!#3/<d!#3/<d!#3/<d!#3/<d!#3/<d!#3/9d!#3/gg!#3/%e!#3/8d!#3/`f!#3/'d!#3/Bh!#3/ad!#3/8d!#3/Ei!#3/ge!|9=f!|9=f!|9=f!|9=f!|9=f!|9=f!|9:f!|9Ig!u<=g!u<=g!u<=g!u<=g!u<=g!u<:g!u<7!sc3h!~M=h!~M=h!~M=h!~M=h!~M=h!~M=h!~M:h!~Mhk!~M&i!~M9h!~Maj!~M+h!~MCl!~Mbh!~M9h!~MFm!~Mhi!{t=j!{t=j!{t=j!{t=j!{t=j!{t:j!{tGk!tw=k!tw=k!tw=k!tw=k!tw:k!tw5!sa3l!}k=l!}k=l!}k=l!}k=l!}k=l!}k=l!}k:l!}kho!}k&m!}k9l!}kan!}k+l!}kB60!}kbl!}k9l!}kE61!}khm!{W=n!{W=n!{W=n!{W=n!{W:n!{WEo!tZ=o!tZ=o!tZ=o!tZ:o!tZ3!s_260!}1<60!}1<60!}1<60!}1<60!}1<60!}1<60!}1960!}1g63!}1%61!}1860!}1`62!}1'60!}1C4!}1a!t/$!}15!s=$!}1C5!}1g61!{:<62!{:<62!{:<62!{:962!{:C3!t==3!t==3!t=:3!t=1!s]34!|O=4!|O=4!|O=4!|O=4!|O=4!|O=4!|O:4!|Oh!,`i%6!,`i86!,`i`6!,`i'6!,`iB6!,`ia6!,`i86!,`iE69!|Oh5!zu=6!zu=6!zu:6!zuA7!sx=7!sx:7!sx/!s[38!{m=8!{m=8!{m=8!{m=8!{m=8!{m=8!{m:8!{mh;!{m&9!{m98!{ma:!{m+8!{mC<!{mb8!{m98!{mF=!{mh9!zX=:!zX::!zX?;!s[:;!s[,!sY3<!{3=<!{3=<!{3=<!{3=<!{3=<!{3=<!{3:<!{3h?!{3&=!{39<!{3a>!{3+<!{3C@!{3b<!{39<!{3FA!{3h=!z;:>!z;=?!z;=?!z;=?!z;=?!z;=?!z;=?!z;=?!z;:?!z;=!sg1@!uY=@!uY=@!uY=@!uY=@!uY=@!uY=@!uY:@!uY9!|lPC!|l&A!|l9@!|laB!|l+@!|lCD!|lb@!|l9@!|lFE!$edU!wN/B!yX=C!yX=C!yX=C!yX=C!yX=C!yX=C!yX:C!yX;!se1D!u<=D!u<=D!u<=D!u<=D!u<=D!u<:D!u<7!{lPG!{l&E!{l9D!{laF!{l+D!{lCH!{lbD!{l9D!{lFI!{lbF!y;=G!y;=G!y;=G!y;=G!y;=G!y;:G!y;9!sc1H!tw=H!tw=H!tw=H!tw=H!tw:H!tw5!{2PK!{2&I!{29H!{2aJ!{2+H!{2CL!{2bH!{29H!{2FM!{2bJ!xv=K!xv=K!xv=K!xv=K!xv:K!xv7!sa1L!tZ=L!tZ=L!tZ=L!tZ:L!tZ3!zPP!$~0%6!$~086!$~0`6!$~0'6!$~0B6!$~0a6!$~086!$~0E6Q!zPbN!xY=O!xY=O!xY=O!xY:O!xY5!s_1!$v,<6!$v,<6!$v,96!$v,1!ynP!$u{%6!$u{86!$u{`6!$u{'6!$u{B6!$u{a6!$u{86!$u{E6U!ynbR!x<=S!x<=S!x<:S!x<3!s]1!$mN<6!$mN96!$mN/!y4P!$mB%6!$mB86!$mB`6!$mB'6!$mBB6!$mBa6!$mB86!$mBE6Y!y4bV!ww=W!ww:W!ww1!s[1!$du96!$du,!xRP!$dg%6!$dg86!$dg`6!$dg'6!$dgB6!$dga6!$dg86!$dgE6]!xRbZ!wZ:[!wZ,g02K^!sR$!vR++06Yp+06>O!&$2+6ZQ2KQ4N!u3&Y!0S7$42e!su$!sa/Zp+06?!sa/[Q5Y!sa$Q!sF$!sa%2M9!v&,[O1O2g02M[S7b!vD0!/Bf$1R!s5,Q2G!sR$N?S7c!sO2O3Q!s:/!$[E%YQ!s{2]O1O2S7d!s~,]!s~&!z`P!&4V%6!&4V32YQ1=f3Q1!2UR:!s5/!2Ug-!1+|$1S7!-O=+!s$0S7f!%69%g!t'=!s}1!sq=h!sq&in010!s#$20!#b7%!|d[!&6Z'6!&6ZB6!&6Za6!&6Z86!&6ZE6!&6ZT1!t20^!zl&O:S7jg02O[S7kg02PcS7l!uU&`g02QiS7m!y7$g02RmS7n!ux$[Q1!vh$!s0%Q2;!s9'!0/i%!s=%!t9%_O1!s6'Q!s6+^Q1mO1!2PI$O3!}y$SJS7o!s0$TQS7pg02UTS7qO4S7rO3S7sg02VXS7tg02]2S7ug02XhS7vg02W`S7w!-`=6!s%U6iO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@g02Z0S8AQ!/q,$S8B!&,~$8CQ2!1br$tO1Q8AQ1LO1O4S8DQ2[Q!w}$[8S8EQ2ag02^:!sI'!sQ/F!sQ%Q7tQ7uQ7vQ8@Q8AQ5U!t8%G!t8&H!t8:I!se,8@Q2JQ4NQ!w7/!u8%JO1S8KO1S8LO1S8MO4S8N!s`&!tP'g044?S8Og03<iS8P!t]1W!t]%Q!t]&RQ2!050'!2XS$8SO3S8TQ8P!tW&!#3C'3!$]s$1S8UO3S8VO2S8W!u,-R!uQ:X!to2Q8OQ!te3[!te%Y!te&ZQ2TQ!tX%[Q!t8%\!t8-Z!t8:]!vc05W!vc,!vN%^O1S8_O4S8`!tb4EQ6fg02^lS8aQ8MQ8AQ2GO1S8bO4S8c!u10!yF%!tn%d!tn&e!sx8Q!ss+1TO1S8fO4S8gQ2^Q7kO1O3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vg02mlS8w!#3`&p,1SQ39Q2Kp!'Oa$uQ5vQ6KQ2K!%Tf$8xQ!&56%KO2S8y!&/,+2MO!&/,08zQ6K!%XO'8{!sN&5aO!&/c,6}!s\3|!%~L/!%~^$!%~RGK!%V['8}!t+&4t!t:/7>!t:3~!s\$!%W}%9!&8L&4o!s\0:!s\291!s\$!%YG%9!&2`&4m!s\06!s\33!&$D0K!%\M'94!sh'd!v80y!sh35!&$z&K!%[Y'96!sb'i!tL02!sb37!s\$!%^S%9!&<J'\!t@0u!s\39Q6RQ6GQ6TQ6BQ6UQ6=fA!&3L$9:Q68fE!s3&;Q5~p-0Q1m!&&J2g02aJS9<Q1mf1O2S9=Q!&3U+h7S9>!&&Y6g02h[S9?!&&u8!&'4?ag02i?S9@g02bKS9AQ1mQ13O2S9B!&'A%S9Cg02oAS9D!sp7f3O6S9EO7S9FQ2nQ6]O1Q9CO8!&'y:i2K4__x1pB012Ki2L4__p!s4%LS9G!v7&!#?4$1Lf0O2S9H!v+%I!s:&!s3$!-xk+12K!s+$LS9Kf0Q3!&HD$+05QO!&3G$=i2M!&1I%7!&1y$Mi2N!s8'!&3Y$Ni2O!&1m&!&3Y$O!&+f,!&,2$!&,VjOi2P!tL'!&-|$P!s+$Ni2Q!s>'!&41$Qi2R!s8'!uB%R!s+$Mi2S!s>'!&65$Si2T!s8'!&4=$T!s+$JS9L!#4H%8xQ8zQ8{Q!#3=[8}Q8~Q90Q91Q92Q!}]294Q!},+96Q97Q98Q!{}7Q!{v$Q!{o$!&35aa!&35+39O2S9M!&38B!&Ay%9O2!&3@/M!wH%!wf%!s+$!xhx!s+$!x\&!s+$Q!s+$!xD&!s+$S!s+$!x++N!x+7!&Et$NQ4^O1S9OO2!&C3+!s4$!&Ey%SQ1T!s7$S9P!#4]0!&C8/9O!&C82!&C5/!sb0129!yS~!yS4p-0!s%%!~s$!#6/6oeS9QQ1mQ!s+%!yU&f2!s6&!#6K$2O2S9Rf2!sE'O4O4S9Sf!z,+O4!z/+!#6c:30CS9T!zK8!#6z9!#6094O6S9U!{?@g02ahS9V!u8$BQ9MO3S9WQ9@!{R&2TO2S9X!{R&O7!tPR5O6S9Y!|iA!t=$g02ifS9Z!vx$!&EQ$!tH$[Q10!#F'$3S9\!tU+O7!#8Q+>!vHO!~CA!&Fr'2!s%O!-qWQ5g!#TN8!s$MS9]O2S9^!vV$30gS9!vg%!#<C$uO2S9`!#4Z&gO2S9aO3!#<S'b!wr;6O6S9c!vx-!w|EQ!ww%!wl%4^O1!t6+O8!#=/<!#=#&U4__x!#Sy$U!#=,$i2V4__p!s:%Vi2W4__p3!s4$W!}W2g031JS9dQ1Jf!1&Y%f0!#7A%e!zu$O2Q1Jf3Q1KQ9eQ3b!#U@$!#>/%9]Q24f2!v>$O2S9ff5O!sm'2!sm$Q!#4x2!#>?,U!#>E$!s+$V!s+$Wf0Q3cQ1KQ3_p,1SO2Q38p,!&Bi$Sp+04jp+052O!&JR$!#8Y$!#8;~!#8;9i2X!#=S&!tX%Xi2Y!s8'!&Jd$Y!s+$JS9g!#=e~!#=ec!#7J4Q!#FD+!~]X9B!{9$!#5b&!#5W%JO2S9hO3S9i!|R+j!soBiQ6bQ9W!#64+!{p@Q!#E]&f0!{+%!tB%kO2S9lQ1RQ9kQ9e!#]=$112Kf0!yx$!#D}$!#?;~!#?;emO:Q1qQ6W!2nB$9nQ9n!#`m&?Q9nO1S9og02jIS9p!#RN%aQ!33k%2kIS9qQ!#_9$cQ!#_4U`!#_41`!#_46Q7oO3Q7pQ7qO4S9rQ8CO2!#3I$!289'O4g02lMS9sQ9n!#JJ$t!#k%%mg02loS9uf0O1Q9qQ9r!#Wn'2O3S9vO2i2Z2bs!x]$ZO2eQ!#al+Q7rQ8DO4eS9wQ7jQ7kQ7sQ8FQ8uQ5r!t/%Q9q!sM$!s{'S9xQ9xO3!sn4F!sn$y!sn-IQ8tQ!#VH45c!#VH$9LQ9NQ!~H~!~H~!~Hs5UO2S9zO3S9{!~H+|!soB{!~Ha!tB%}O2S9~!~H$}!~H~!~H~J!~E%!~=/9oQ!~03!|''H!|m6Q!|^$9v!#kJ%!|47IO4eS:0!{D-NQ8sg02_^S:1!sQ+!#td-_O1!s0,f5g02`lS:2Q!#k5/1!1J;$!#3:,f0O3i2[1z!tZ$[!|+~!|+~!|+$!{mBg02bnS:3Q!#Y|'!{#AS:4!vM+f0f0O3!zg%S:5f0!v^%7:O1!zp~!zplQ5d!xr/!&xx$cQ4|Q2>Q4NO1S:6O2S:7O2S:8O2g02cUS:9!s[-:8Q5l!#\0'!s?,O2S::!#ya+!sQ%O2S:;!#EV$!sC3!tK/1eO2S:<O2S:=O2S:>!tH$d8S:?Q::Q:;!s+$>g02daS:@!s4$:Q5qp-0Q::O2O3Q5o!wj$m!t3$mf!#Sp$6!s4%!#:M$eGS:AQ1Rf1f0O2O1i2\1y!sM$\!sS%S:B!|P7!&y:&!u_,Q:8Q:=g02eeS:C!tF'!s%/S!tR0!s19S!sS&!t,$g02fKS:D!t|+fnS:EQ1S!t|&4O2i2]1m!sc$]i2^1n!s1$^!vc$T!tr'TO2Q:7Q:<Q!tf9c!tfFc!tf/Q!ta'Q:EQ1c!t\,!tW%!tR&4|Q4|!sW&4|O2Q:6Q1eg02gR!#{W%!s%%2>Q2>!tF:22!sg&2>f0O1!t0&6Q4NQ1e!uV'!y>$FO<S:GOBOBS:HO<O6!#4Y}!#[R$!zY%I!#[M+:<!#[M':!&v2'S:!#dd%S:K!#[H/:<!&wZ3:L!#[K/:=!#[K0S:M!#5|NSQ:JQ6UQ6BQ9:Q6=fD!#j'$:NQ68fH!s3&O!#?>E!#VVO9C!#?XF!#V_%P!&n,'S:P!#Wq-!t&\6b!#T9/1:!#T9,S:QO7S:R!#T?B!ti$JQ9H!#@-$1PO2S:S!#4`$9JQ1Rf1Q!3dr$S:T!#Rq-!#8H'=O1p+078O!#gz$=!#6m,R!#7?,!#7Q$!#7u$!#8S~!#8SDX!s+$!#RO%O4O3O6O8!#@WM@O2S:UQ2JO2O1Q4N!#@U&!#I+%!#J0/MO2O3!#@l=NO4eS:V!#Iz0rQ!#ID/WQ8qg045GS:WQ5YQ2!1`|'8UO2S:!0^4&!s,'+01]!#IQ~!#IQ~!#IQoWO2S:YO3S:Z!{|+[!soA:Z!#IQa!tB$\O2S:]Q1RQ:\!#Ts~!#Ts~:^!uP%!yl$5Y!#8=$5Y!z9'3lO2S:_O2O2e!z0~!z0~!z0-j!xTE9l!x0~!x0x!x&'2KO2S:`eS:a!#LA~!#LA~!#LAC!~W1!#5m$bO3S:c!~v$W!#LUG!~'$!#gy%8UO2!}p$!xd~!xd{Q:XQ:_O2eS:dO<Q9d!uL%!#\>&RO2S:eQ8SO2!s<-@O2S:f!#bc$:g!#j4&Q:f!vl&h!s4$!#k&&!#:h5WO4eS:i!#:V,XQ8p!#\t6Y!#\t1:^!#VFOR!#VFXX!tn$j!#<X0o!#<X0\Q8nQ:WQ5\Q2KQ!#<G~!#<G~!#<G~!#<G$[O2S:kO3S:l!#<G'm!#<GAl!#<Ga!tB$nO2S:oQ1RQ:n!#<G~!#<G~:p!#<G-\O2S:qQ1RQ5\Q!#<>/:aQ!}v8ZO2S:r!}v%!}`'!}U&r!}U=\!{e$s!{S-]Q8m!}U7\!}U3p!}UPZ!}UY]!tn$t!tn-`Q8lQ!#`p,!$Us-_O1!s0,f4Q!#`k%!sB,!#`k'!#lo&!#]L$!#`f~!#`fg:4Q!#_;$Q!#_;~!#_;v!wB+:8O2Q:9!s80!#^p0!s?'O2S:uQ1R!sc2S:v!#^p%!sC3=O2S:wO2Q:?Q:uQ:v!s+$wQ:@!s/$u!#^P&u!#^PA:B!y^7!#YZ&!tm,!#]~$Q!#Y[~!yN$:IQ:KQ:LQ!#XD`Q:NQ68Q!#X6]:R!#W='!#V9ORf0!'^5$:xO2Q!#V#4Q!#V#,7!#V#~!#V#~!#V#L:UQ5W!#UtE_!#UtA`O4eS:y!#@B0k!#@B0cQ8jf0Q1K!#8n&bO2S:z!s4'MO2S:{!t&6cO4e!sm-eQ8iQ:WQ2K!#A1<9!x^$:`Q1R!sK$!#:LFCO2S:|!#:L7|!#:L<e!tk1FQ8h!ul1!$SG'!#Bn~!#Bn~!}:=!$9cE2GO2S:}Q9@!#qy+S:~!$7&I[!s^0!~DHKQ2Gf0O2S;!$S_$Tf1!#f-/K!#rf-fK!~@0!#M?~!#M?a!zb&fO2Q!|28gO4eg031dS;1!z8%O2S;2O6!s$Ag032ES;3!sr/!$[X%DQ8vO3O4S;4eQ;4g033LS;5!t'$!tJ'aQ9rO3S;6!s['g!$\G3!$\Y'c!sA4!$]n'!$^I&!$^v'!sJ,!$_v'W!sA4!$b&'I!sA4D!$]K+!s$9S;7!s1,8f0O4Q!u{+aQ9rQ;8O4S;9eQ;9g034ZS;:!$sv/dQ7CO2S;;!&vj<6dQ7EO2S;<Q7FO3S;=!sG6HO2S;>Q7IO3S;?!sG6JO2S;@Q7KO3S;A!sG6LO2S;BQ7MO3S;C!sG6NO2S;DQ7OO3S;E!sG6QO2S;FQ7RO3S;G!sG6TO2S;HQ7UO3S;I!sG6WO2S;JQ7XO3S;K!sG6ZO2S;LQ7[O3S;M!sG6\O2S;NQ7]O3S;O!sG6^O2S;PQ7_O3S;Q!sG6`O2S;RQ7aO3S;S!sG56tO2S;TQ6vO3S;U!sG6xO2S;VQ6zO3S;W!sG6|O2S;XQ6~O3S;Y!tR61O2S;ZQ7!ym$[!sG65O2S;\Q77O3S;]!sG69O2S;^Q7;O3S;_!sG6=O2S;`Q7?O3S;a!sG6@O2S;bQ7AO3S;cQ62O2S;dO2S;eO2S;fO2S;gO2S;hO2S;iO2S;jO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;!vj$uO2S;vO2p+01CQ;:Q;=Q;vf~!s1$?Q;ufz!s1$AQ;tfv!s1$CQ;sfr!s1$EQ;rfn!s1$GQ;qfj!s1$IQ;pff!s1$KQ;ofb!s1$MQ;nf^!s1$OQ;mfZ!s1$QQ;lfV!s1$SQ;kfU!s1$UQ;jfQ!s1$WQ;ifM!s1$YQ;hfI!s1$[Q;gfE!s1$]Q;ffA!s1$_Q;ef=!s1$aQ;df9!s1$cQ62f8Q1{O4!s$K!wY,!~{$Q!$=w'd!$=wVa!$=w1a!$=wD;wQ8@O2!#4@0;<!tZ&;w!$o0,!'oa$;x!sT4>!sT7K!sT%y!sT4@!sT7N!sT%z!sT4B!sT7R!sT%{!sT4D!sT7`!sT%|!sT4F!sT7;!sT%}!sT4H!sT,8A!'9m$;~!sL4J!sL-G!sD4L!sD-B!sD4N!sD-Q!sD4P!sD-Y!sD4R!uB-wQ8JO1S<0!sL4T!sL-!$tS,4!1H}%GO2S<1!s\4V!s\:c!s\-2!s\4X!s\0;|!sO&3!sO4Z!t,:h!t,-4!s\4\!s\:l!s\-5!s\4^!s\93G!s\-6!s\4`!t::s!s\-7!s\4b!ww-C!sD&6!%&G/!s$AS<8eQ<8eg0355Q;w!~u%2[Q6!$2i$36=S<9O2S<:Q!'o0$<9Q7BQ8@O4Q2[Q!s=0DQ;x!s=6GQ;y!s=5!'Dk&;z!sB54|Q;{!s=56jQ;|!t/6PQ;}!s=6SQ;~!s=6VQ8G!s=6YQ8B!s=55iQ8Q!s=53]Q8Y!uJ6TQ<0!u-6sQ<1!s=6wQ<2!s=6{Q<3!to60Q<4!s=64Q<5!s=68Q<6!s=6<Q<7!u\69Q8CO4Q2^Q<!$//$!s$JS<;O3S<<eS<=Q<<Q;:Q1JQ38Q1Rp,!0Vt5!s%~!s%K!&J'%!$`}@<>!sKE!s$?S<?O1S<@O2S<A!$^A%!#`Q&2;O2S<BQ1RQ2;Q!sJ%CO2S<D!sM&3\!v]$!#<j%6{O2S<EO2S<F!sn0!#<}$!0Mt$<G!$@n+b!'~q%1Q!4r7%<HO2S<IO2S<J!sh1Q!sh-K!#af+!sh&<>O1S<LO2S<MO2S<N!#CA$<OO2S<PO2S<QO2Q;:Q38Q<A!#VK~!#VKc9GQ!$y71T!$y7&!#RB,!#gC~!#gCY!vr~!vrb!%$u8!$=f]E!$iuR2QO1O3S<R!#Zd&<SO7S<T!#ZiIB!$yV+!};%U!#ZtI!s+$L!%$\'!%?`$9e!2r'$<VO2S<W!$=S$<@!#[00!$i;$f0Q38!zF~!zFuO4Q;:Q<DQ<Q!s/$BQ<C!zZ~!zZ~!zZY!y_Aa!#aJ/Q9E!$r0J6!s`%!zM+!#b~$:O2S<XO3S<Y!zOYQ1KQ3gf0O2f1O!+Gn'4f1!t&&Z!zS;6!$pM$+05X!#5t~!#5t~!#5t~!#5t~!#5tcBQ9@Q!#5a'!z@K<YQ6bQ!#5P_f0!2z6%Q1RQ<Z!#5J<!zT$!yx$!4}\%!z#~!z#q!#5U%FQ<PQ;:Q3\Q<E!#@}~!#@}l^!+X2'+059!~3~!~3~!~3~!~3~!~3m!%,,%]!$Wi'!%+_K!#@p,6{!se,!~CZ]!~C&f1!st$!#998\!z/~!z/y!~;&JQ<O!s/$GQ<I!~;~!~;m1K!$[K+Q1PO2!$[Z2!~L~!~L~!~L~!~L~!~LI!$bZ/!#KdLH!}r^!$b-$Rf1!sm$!#=/:!#VM&7!,iW$!y_~!y_z!}|&NQ62!s/$KQ<M!}|~!}|nR!$7H+Q1VO2!$7W2!}|~!}|~!}|~!}|~!}|JQ!}|XL!}|_x!}|+L!}|AQ!}|-!y_~!y_yO4!#zw/!#c3-g037ES<[!#zY%e!#zYVb!#zY1b!#zYD<\Q8?O2S<]!#LO%]Q<@O2!#fQ1<[Q<\Q8JO2S<^!sO&^!sO>KO2S<_!sO&_!#B{$!sO8LO2S<`!sO&`!#8X$!sO8^O2S<!+re%<a!z'%2!#rh/S<beQ<beg038IQ<\Q!#rC$22Q1mO2S<cQ6p!${v%8?Q<@O4S<dQ2[Q!s@0J!s@&e!s@4KQ6{O4S<f!s@4LQ<HO4S<g!s@4^Q<LO4S<hQ2^Q<cO1S<i!#ms-jO2S<keS<lQ<kQ1{Q62eQ62eg039R!xx&f!xxWc!xx2c!xxDQ<iO2S<meS<nQ<mQ;:g03:[S<o!$6c%e!t^&g!t^Wd!t^2d!zXFpQ6pg03;cS<qQ2YQ8dQ2aO4S<rO4S<sQ1JQ!tk-!sU$Q!sP&PQ!%u`$8SO3S<t!s^&uO4S<v!s^?V!sP&wO4S<x!sP?T!sP&yO4S<z!sP?[!sP&!yS$|!u+B@Q5UQ8UO3S<}Q6fO4S<~O4S=0!s^D2JQ5[O3S=1!s^%=2O4S=3!t>E[Q5RO3S=4!s^&5O4S=6!#oq$=7O2S=8O2S=9O2S=:O2S=;O2S=<!#p$$!#_b%UO!$fR&2M!$H]$!%3G$5AO2S==O2!#<0~!#<0i!#<36!%_=/1Q9SO4S=>!#<HC!$HJVa!$d:,A!t[$5O2S=?Q9hO3S=@!#eT&!%\SA!t3G!%']-!5WP&O3S=A!t24CO8S=BO8!%]qw!t[$=?!#oC&=CQ9U!#h$Q!%a['XO3S=D!#?e'S=E!#?jGU!#?p0m!{6'=f1!$nl$=FO2S=G!%uR'f!{|$!1ud%S=!1rL%Q1JQ=Hf3O2S=!#{L'=f!$c2%!%4/&=K!%ZT:!#w_'Q2MfIp+05VO!%oA$!#@\~!#@\cg03A2S=L!%~3'=M!3iM&mQ2LQ1LO3S=NO1S=O!s<'KQ2=Q1cQ2!%~G$Q5d!sd,P!&5$+S=Qg03ASS=R!sF,SQ5}!#>W+=P!#>L$=P!sE$!w,,Tg03B:S=U!s`,VQ1R!t`&2S=!$DW$!s7$!sk%KQ=P!sB$!sk,Xg03BaS=Y!sk,ZQ=N!u='M!uS$!sS'[g03CGS=\!sS,]!sS,=PQ2K!sS,^!sd$!s=$1mQ=!5>V$4|O2S=_!v],4|!v]&`O1!s9%!y6%=!%D@&I!s^-aO2Q5e!v\/bQ=R!sG-cQ!%;U$!s4%dQ1JQ5xQ1RQ5e!s:$!un,eQ=U!s_-fQ1R!tZ&!#Bu$!s4$5e!vT%!,Au$!sd-gQ=Y!sd-hQ=`!u{'a!vP0iQ=\!sO-j!sO,5ep,1S!sP,k!sa$m!t:$mf5Q5qQ6NQ!,4T$!u1%Q=deO1S=lQ!$ag,!sA%S=mf=!sY0!yA%Q5}eS=nO1S=o!yh+f8!yg$f8!x1&pO2S=q!#:X%!#:L-!#:FF!,8]%AO2S=r!,8],AO!%@%&=!%@%+=s!s/'t!,8]0A!%@%3=u!%@%/=!%@%2=v!#;W-!%sF/!#C:$6Vg03CmS=wg03DYS=x!$:f$EBS=y!z8$MO2S=zQ!s?+kS={!s1%FT!s-%G5!,6B&=|Q!s\%2xO2S=}O3S=~!sa%!s?'!,D7&S>0g03GSS>1!sl%H<!{O%O2S>2!sT'tO2S>3O3S>4!#DC$g03HeS>5O2!#=5&O3S>6!#=:<!%ug,!sB13!%ug%3O2S>7O4f3!%uX+f3!sY'R!s=/S>8O4O4S>9!#|Gv!#:c%!%p2$[O2S>:!#;S&>;Q9YO7S><!#<iC!s=8g03IQS>=!tcU=AQ:3Q6a!#<:&6S>>!#=&H=@Q:3!#=&$g03J5S>?!sw&9BO3S>@Q>:O3S>A!#U|+!#?=X9c!#W<AV!tF$?Q9MO3!#y,/S>B!#X%K!%1m1SO2!ss%!#Au+<O3S>C!t%+DO8S>E!%smD!#?`$i2_4__x!$y-$_!#?n%B012V!}k3=JQ=Ng03JXS>!2Ak%S>G!#:$&=f3Q2J!%0=$1cQ2Lf2O2f4O2S>H!#6D&Q1Jf6!#Ho$f3!%sQ$!#zq&!s:&8SO2!#4@->!2464!#@@-_!#@F$!s+$Vf0!$@_$fG!#67$>JfGp,1SfHf>fMp+05YO8S>K!uz$=i2`6__sat!&30$`i2a7!s6$1!&,i$ai2b!s7&!$z<$bi2c!s7&!$fx$ci2d!s7&!#[9$di2e!s7&!&4Q$ei2f!s7&!#A}$fi2g!s7&!&2?$gi2h!s7&!%s{$hi2i!s7&!%sz$ii2j!s7&!tx%ji2k!s7%2!tx%k!s+$Ji2l2H!s8%li2m2H!tA%mi2n2r!s>%ni2o2q!s2%oi2p2H!t2%pi2q2H!tO%qi2r2H!tl%r!sh's2H!uH%s!s+$3i2t1q!s1$ti2u2H!uv%ui2v2H!v;%vi2w2H!vX%w!tc'x1!#Ct$x!#\a%!#Ew%Q9qQ<p!$pU$>L!%z@'KQ2=Q>L!y&,O2eg03=oS>M!sV$dO2eQ2Yp-0g03?4S>N!#P`%<rO3g03?QS>O!#Q%,g03@US>P!sL-S>QO4Q!sv%>QO2!&Tm,101eQ<seQ;:Q<vQ=<!#Pv,=Q2IQ5c!y~&R!&+:$>S!u+,R!u+,!#=O%6K!sW'!#<q&cO2S>T!&?u+>R!#<2,000!#Q\~!#Q\v!#QG~!#QG$=?Q9zO3S>U!#P02!#P'/!#N3e5UO2S>VO2S>WQ!#Mu'!#MPF>RfJp+05W!#MP~!#MPi!$~:$JQ=L!{3,XQ!#M;'5c!#M;+>R!#M;$!sN+Y!#I],>ZQ=R!sA,[!#M6/>!%M,%>Y!#M60>\Q=U!s[,]Q!#L~-!s[%KQ>Y!#IP0>^Q=Y!s[,_!#LL+>R!#IO->`Q=\!sN,a!sN-YQ5c!sN,b!s_$!s=$1mQ=_Q=bQ=cQ=eQ=fQ=gQ=hQ=iQ=jQ!#Iw0Q=lQ=mQ=oQ!#Hh[=rQ=tQ=uQ!#GQ@!#E9,!#D+D!#C,ZQ!#B:J>UQ:3Q!#Aq6!#?XL!#?PG!#??05UO2Q!#?-,!#>UNQ!#>0&!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!,Xn$g!s+$!uB%i!s+$j!s+$!#<]%!s+$l!s+$m!s+$n!s+$o!s+$!,YF$!#;h$r!sJ-!#<,%!s+$!,Y[$u!s+$v!s+$w!sz-!#;i9HO2S>c!#;i1c!#;i/!#:l%<t!#;d'Q!#;_+uO3Q!#;Z/Q!#;U+uO3S>d!#;U+d!#;U5v!#;U$xQ=;Q;:Q8yQ!%Ma$==O2S>e!#z?~!#z?~!#z?@F!#aBO!&4z'>f!#yvHS>g!tj&9IQ=G!{:4LS>h!$Xa/VO3S>!zQ%!#_~~!#_~cS>j!y#~!#6>9!%>ND=s!%>N:!y9\!$WrJ!%Ya$!#Nj,k!$$1O<W!#M?%1!%Yr$!}+%l!yH5!$W`/YO3S>!#4-$!%?5~!%?5w!#5Z6@O2S>n!#j6$>oO2S>p!#5`&n!v6/q!#5c+8V!#5c6w!#5c=wO3S>r!#5c+r!#5c5x!#5c$zQ=:!#J:3!#@{$S>s!#J:%t!#7U+s!#J:3!#6-~!#6-26K!tk'!#KN&Y!&dB->s!#KK1!|Q-f6!%xr$>uQ6Gf<!s3&vQ6Bf?!s3&wQ6=fB!s3&xQ68fF!s3&y!#JZ~!#JZH:!{p$z!#JZ~=f1!%FT$2!#JTQsf8!#JT4S!|?-!|Q%!|c%!}/%!#JT~!#JTJ!{M'{!#JT,Y!#JT,s!#JT%!sN'|!#JT-}Q=R!sA,~!#JT0|!#JT%|!#JT0?0Q=U!s[+?1!#JT0|!#JT%|!#JT0?2Q=Y!s[,3!#J+,s!#JT-?4Q=\!sN,5!sN-|Q5Y!sN,6!s_$!s=$!#JT~!#JT~!#JT~!#JT3z!#JT~!#JT<W!#JT~!#JT~!#JTqRO2S?7!#JT0?7!#JT68T!#;o6y!#;o=yO3S?8!#;o'?8!#;o5z!#;o$|Q=9!#;o3!&wI%?9!#;o$?:!tp,9!#;o~!#;oG\!#;o/\O2S?;!#;r+?9!#;r<Q>uQ6GQ>vQ6BQ>wQ6=Q>xQ68Q!#;O~!#;OKkO3S?<!#;O~=f1!%nM$?=O2S?>!#;UP?9!#;U~!#;U|!{3'?!#;U,\!#;U+?9!#;U%!sN'@!#;U,?AQ=R!sA,B!#;U/?@!#;U$?@!#;U1CQ=U!s[,D!#;U/!s[%KQ?@!#;U1EQ=Y!s[,F!#;,+?9!#;U/GQ=\!sN,H!sN-@Q5\!sN,I!s_$!s=$!#;U~!#;U\!|z&!$#\%QCS?J!#~[/4OO2S?K!s:1NO2S?L!s:'{!s+$|Q=zO3S?MQ=}!$Cs%=w!sI&>4!sR4!so%PO2S?NO3!sE&?M!sN'}Q>1!s`$2Q>0O3S?OO3O3S?P!t#$>!#uq$!$#T'!$#Q1!$#G<5Q>7O4f5!$#=,5!sO:!$#p$5O2S?Q!sY1O4!$$S?!sa'4O2S?R!t<;R!sx1O4!#53Y!$##V!#{v$4|O2S?S!$#22?!#T_I=?!$#2'Q!$#,$?S!$%`%4UO2S?UO3!s6'wO2S?V!&q^,!#B4C!$#=8>;!&sN:!u0$W!&wHE!#C5`?<!#C5:!#9rV?V!wC0!v3Z!v0:8O6Q!$&&/>DO8!s$'!#E,Li2y4__x4!s4$yi2z4__x5!s4$z!#EI>!#EO%`Q!$%G'?X!#5y$f!$%?&4|f5O2f3!#88+!$7O+4O2f6O2S?Y!#F8/4Q5[!$&#-3!sM%!sf,!t/$5Q!50~%f:!#Ag$f5!$&155!$&12!s+>!#G56y!s+$z!#GA-!$&F$>JfAfGf@!$&@%F!$&B%2L!#\a$<!w1$!#Gd~!#Gd~!#Gd/ZO2S?Z!#Gd1Z!#Gd7[!#Gd6{!#Gd={O3S?[!#Gd+[!#Gd5|eQ;:Q=0Q=8Q!%HF$>TQ>eO!&|_&!$Sp$2S?\Q!-IA%46^S?]!$X>+X!%va$6fO3S?^!#Gt~!#elvQ1!$g=nCQ<SO7S?_!#47+!$;9\!&o4'?`Q>k!%s-IJQ9HQ<VO2S?a!x<$WQ>l!$A5/!&6h%!|X%2S?!|C%!#f;~!#f;uQ;:Q?\Q?^!$r=~!$r=c!yo3!'?aO9zQ9@Q:b!#:y&!xj:Q?\!'?N~!'?Njg047^S?c!#3>'5cQ4N!#wy~!#wy~!#wyJ?`!#wLI?d!#wL+>W!#;{3LS?eQ!#w<~!#w<j!#w9~!#w9~!#w9y!$GF%{!&gh&eO2S?fO3S?g!#wR/!y<Kh!#wR1Q>V!s{$!$RA2!yL+iQ!#wC~!#wC|Q5lg048mS?j!'a['4N!#^l%!-+_&!vl$!-]M,?jQ2>Q1Kg049G!s]+!-]O,!&q?$:F!-]G'!#9,~!#9,~!#9,=6cQ9@Q?f!#9,Ck!'QU~!'QUk?lO4S?mQ1=!#Eg&cg03^7S?nQ1<f0O2S?o!#]U%oQ2=Q5cQ:6O2S?pO2O2p+067f1g049iS?q!sj+Q!se%1O2S?rO2S?s!sh$rQ?pO2S?t!#F~$!s<+!s~%1eO!$|3$?uQ:?Q?sQ?t!sJ4!&E},eO1S?vO2S?wO2Q:AQ?sO1!&FS@?rQ?r!&FE%!tg%xQ?pQ?w!&{T82=!&{TD!sJ$Q!&{T72=!&{T8S?yQ5c!s%$!sZ$5c!&{W$?vQ:GOBO<O6f0O4Q?u!|V~!|Ve!vB&!$t^79R!'TJ-S?z!$]Rv9{!$]R,!7]7%2S?!#IO&!#X%A{Q6bQ?g!#8q&7!#Jr_!%I|$!tIP!&[1,S?|!#X@H!w:&!|u%9}!%\%$Rf1Q2=Q9}!#7Y%}O!%->&Kf1f!s2$Rf2!#lE$39!|r'~!#V94f0!}n&MO2p!7,@$3S@!#4u~!#4uii2{3Hx!tw%{O2i2|2Hx!vP$|!}\%O8!%4Y2Q!$39$5UO2S@1O2Q>q!#4C%!#T8%Q!#T3,2FQ@1O1g04:PS@2Q24Q8U!sb$!'\h$f!+<y$e!#V%1<}O4!#VQ4~!#VQ=~O3S@3!#VQ'@3!#VQ4=0!#VQ$3Q=7!#VQ%!$Bh$5\!#Wx%!uZ&!%&k$2S@4!uG57[!#VT,@5!#VT~!#VT~!#VTP!#V5D>f!$=YAl!#E,0!#V2G!#V#$=GQ1KQ?=!wj&!}3/Q!#Uz~!#Uz~:Q@4Q@5!#Uz~!#Uz~!#UzEhQ9@Q:k!#CsB@4!#Cs~!#CsjQ!#Uu,!'ID$!$Hr~!$Hr~!$Hr{!#P_%iQ?fO3S@6!#PTV@7!#PT2=F!#PT?@8!#PT~!#PT~!#JW-2KQ!#JH02K!#JH$@9!#JH,Q!#JC'2K!#HP$@:!#IW%@9O2S@!'IB%!s<+!so%!#J9'@<Q:?Q@:Q@;!sJ3?vO2S@=!#J%$@:!#J%H?xQ@9Q@=!#Iv_?y!&aL%!'E5%K!#IE8@<!#IE~!#IEy!#I0yi!#GUS@6!#Hx4!#G]Xk!#G]0k!#G]$@>O2O2Q!#G>6Q!#G&~!#G&j!s+${!#Pw%!#Fu6!$S0-!#DG$?!#D_,!#DT62FQ>oO1Q!#Fp$5[!'Bp%!#Fp==1!#Fp5=2!#Fp<=2O3S@@!#Fp+@!#Fp53!#Fp$6!%an%1JQ?;Q1KQ5S!#Fp0!%I}$2S@A!#Fp5_!#Fp-B!#Fp~!#Fp~!#Fpr!#v#E!'-A+@C!#<+G!'/+'!wR$D!%-0$!#G[W?>Q!$^2&5R!#}H'!#Gb~!#Gb~!#Gb2AQ@B!#Gb~!#Gb~!#GbD:kQ9@Q@D!#GbCA!#Gb~!#Gbv5\!#vY~!#vY~!#vYM@C!#FmJE!#vY+?>!#F]6F!#vY~!#vY~!#vY~!#vY~!#vYl:l!#Lx%G!#LxWH!#Lx2?=!#Lx@I!#Lx~!#Lx~!#Lx-5\!#Lx15\!#Lx%J!#Lx75\!#Lx%K!#Lx&JO2S@!%Qd%!s<+!so%!#Lx+MQ:?Q@KQ@L!sJ3!#Lx$N!#Lx%K!#LxLJQ@N!#Lxb5\!s%$!#o?$\!#Lx9M!#Lx~!#Lx~!#Lxs!#b1$!#LxPG!#Lxi:n!#Lx/:n!#Lx%O!#Lx~!#Lx~!#LxI!#lo$@?O2!#M$,!#E6+!}+$A!#lt8?!#L}+RQ5[!#L}B4!#L}65!#L}=5O3S@P!#L}+P!#L}56e!&xh5g03K5!sz/!%y0$!s}$O2S@QQ<rQ2[Q@QQ<u!s/'w!s/'y!s/'{!s/'~!s/&=2!s/'5Q2^Q@Q!&g`4S@RO4S@SeS@TQ@SQ7jQ6m!tK$9Q1mO2S@UQ22O2S@VQ@VQ6mQ!s7$p-0f0!sM+p-0f1g03L>S@W!+x1%6pQ1=Q2!/,r$!';7$mp+06m!%wdVj!%wd1j!%wdCf1O2!'}_$f!'{e%}1si2~1kn200112\00012112}12~!s:&2!s:'\12^!z:$2S@XQ6p!uk%Q6p!uf%!+iW$O4!'O&+S@Y!w1$V!sS7H!sS4Z!sS=@Q2JO4Q4NO4S@[!sN?5U!sN+\!sN=R!tK4]!sS=Z!sS4^!tP@W!tP+_!sN&!u%B[!sW+`!sW'Y!s`-^Q@VO1S@aO3S@bO3S@cO3S@dO3S@eO3S@fO3S@gO3S@hO3S@iO3S@jO3S@kg03MCS@l!z=&2=!%hp&2LO2S@!+S}%@n!s@$4Q2IQ24Q3:!$4q&O2S@!+j=%@pQ@mO2!s@/qQ2U!$5K'2>!v?+1S@rg03OhS@s!#;}%@rO2S@t!$5[~!$5[~!$5[J6c!#P&B!$9D-!vh'!$5m~!$5mk@u!%o{&!x}%v!$m&'p!%oh+2L!y;%!01C%!sP%w!$m+,@x!%oh&!sB%y!$m,/@w!#E:$@w!$m,0@z!%oe&!s\%{!$m-/!s\%KQ@w!$m-0@|!%o]&!s\%}!$l_+@m!$m/-@~!%o]&!sO$A0!sO-wp!%o]-A1!sa$m!t:$mQ=MQ=QQ=SQ=TQ=VQ=XQ=ZQ=[Q=]Q!%sV3Q!|W'A2!$p\+@o!vW-p!$p\$!sN+!$_J,SA4Q=R!sA,5!vU0A3!vU%A3!vU1A6Q=U!s[,7!vT0!s[%KQA3!vT1A8Q=Y!s[,9!v&-p!vS/A:Q=\!sN,;!sN,A3Q@o!sN,<!s_$!s=$!$p\ZfEQ=nO1SA!#KV&1Lf!$sH$f!$sG&SA>fM!sL&?!sL,H!sL%H!sL+@!#41%!#3}-!#3wF!#3e,!$dd8!#Jy/[Q6VQ!$qK+!$pO06iO2SAA!$pO+!$q_&?L!sQ,>0!#=W'!$qH5!sn$7xO2SAB!sc,!$pw$!$py'SAC!tX&!sh+!$qx%RO2SAD!s:1QO2!sp'N!u-3?LO3SAEQ!%r[&!t1&!#60&O3O3SAF!$;62!$pu59!s65<Q1mf7O2O4O4!+iY+!sL2?QO4!sc<9!sc%!$r@3!tC;4!s^&8!tC&3!s\;!sL$6O2!tJ$!$rV/SAG!#MPC!#i69!#WSJ!&33$CO2SAH!$qk<]O2O3Q?U!$q],SAI!$nSp;O6!tzG4eO2SAJQ6bQ!&3y'O7SAK!t\D!s=9!$r=J9!#Z{,AH!%sc$6cO3!vS3=A!$AN&!&5s%2SALO3QAJ!v[0M!v[Z!#n5E!tM%3DO2SAN!#R|GAN!vm4O!vm~!vm$!vg+h!vb8?{O3QANO3SAP!#^z+!vR~!yr$jO2SAQ!vR'!zg:<O6!$yC~!wX%!}C/@QAQ!${gM!#XW@U!$yN9!vYV=DQ!%56'?{!&<5$AR!z0H!xm&R!|Q%!%5|+D!#ua&!u|%LQ9B!|v&!uw,7!$zF$SAS!$zSV!s+$!+P&$zi304__x6pB0130i314__x7!s4$1i324__x8!s4$2i334__x9!s4$!%}L$!$z{?!s%/!$z{'4Q!$z{'9O2f5!#BW-T!$z1$=pO2SAU!$zw,4Q2=f6!$zB$!#IA'!#CU'f5O2f:!so/V!#?|+!sY$Rf9!#?|'W!${w/8!%~x16O2f;O2SAX!$|b4:O2f?O2!sf+f:!s^,7O2f<!$|W3;!$|W&!#z#%8!#Oj$AYQ2=f!%?]%AZ!#\7'AZ!uT1!sN$Q24f:!&6W$!sB'!s$%!#_F'!s++SA[!s;5!s+2!#_s'!s+$!$}@33!sJ$31!s+$2!s+$3!#j}$!s+$Vf0Q1RfU!vl$!v5&GO2fAfGfNfU!$}j'OfV!$}n$f=fTf<f[p+02[OCSA\!zR$!#N>$!$}8%i34!&#<%1pB2134i35!s7&2!s7$5i36!s7&3!s7$6i37!s7&4!s7$7i38!s7&5!s7$8i39!s7&6!s7$9i3:!s7&7!s7$:i3;!s7&8!s7$!|<%!$~h/i3<3H!&&t$3<i3=3H!&&+$3=i3>2r!tl%>i3?2q!s2%?i3@3H!&%v$3@i3A3H!&&<$3Ai3B3H!&&Z$3B!sk'C3H!&'7$3Ci3D2r!uw%Di3E2q!s2%Ei3F3H!&'m$3Fi3G3H!&+3$3Gi3H3H!&+Q$3H!tr'I2H9!s2$!#Q3$!%$ur:Q!#_FCh!#_FVe!#_F1e!&X+DA]!+r28O2SA^eQ!s&&SA_Q7jQ@VQ@XQ@ZQ@jQ!#ZA'@nQ@qQ>S!#YO'@rQ@sQ@tQ@uQ@vQ@xQ@yQ@zQ@{Q@|Q@}Q@~QA0Q!#QQ1>XQ>ZQ>[Q>\Q>]Q>^Q>_Q>`Q>aQ!%x31A2QA4QA5QA6QA7QA8QA9QA:QA;Q!#NzfQA=QA>QA?Q!#N:~!#N:+!#KN,!#HsD!#GQD!#F=D!#D`D!#C:~!#C:1z!#C:$!#By6!#=+d!#<|$!#<t$!#<l$!#<dVATQAUQAVQ!#;<35UO2Q!#;',!#90~!#90$Q!#8I6pB213!#5W$!#6W$!#5v$!#61$!#6D$!#4|$!vY$!#7I6!s>$<!s+$!t$$3>!s+$?!s+$@!s+$A!s+$B!sJ-C!s+$D!s+$E!s+$F!s+$G!s+$H!sz-!#6D~!#6D9A]!+vK8O2SA`eQ!s&&SAa!#5-,[Q@i!#5-'p,!,Up&Q4NQ:6g03QoSAb!$m:&6O2SAcQ?l!#|5~!#|5f!$,v>!#S]9!,1;A!$SZ$!$ir'SAd!+F$I9lQ1KQ@>Q9eO2SA!+PH~!+PHy!z3E@O2SAf!+d#-O2SAgeQ!s&&SAh!z1-\Q@h!z14!%1n$:6QAbQ!yy~!yy~!yyE!,+lA!%+'$!yy-i!yyK~Q1KQ?!,+[$SAj!yy~!yy~!yy:Af!$no%!yn+keQ!s&&SAl!yn-]Q@g!#C%3t!#C%b{Q>}Q>~Q?0Q?1Q?2Q?3Q?4Q?5Q!%p`1!#C%~!#C%~!#C%~!#C%~!#C%~:Y!#C%~!#C%~=f8!%sJ$!#C%~!#C%~!#C%~!#C%~!#C%LR!#C%9meQ!s&&SAn!#5-,^Q@f!#5-2?:!#5-a??Q?AQ?BQ?CQ?DQ?EQ?FQ?GQ?HQ!%j91!#5-~!#5-~!#5-9!#vk$!#vt'!#xN'AA!#vX2AE!#x/'!%jO>AB!#xs'!sj+!#w^+~Q!%j?$!#xC/!#w:-!#6d~!#6d~!#6dfk!#6d~!#6d~=f8!%cv$!#6d~!#6d~!#6d~!#6d~!#6dLZ!#6d9oeQ!s&&SAp!#6d,_Q@e!#K\4Y!#K\~!#K\~!#K\K!,-wB!$YG%ZQ?f!#sr%!+qaQ:]!#nc%:!$U\$!,QI~!,QI~!#Ki@W!#Ki/qeQ!s&&SAr!#Yd0dQ!#Rk/`Q@c!z55\!z5~!z5~!z5O!+xeA!$`H$!#Rk,s!z,KoQ1KQ@O!#Rk%t!z$~!z$~!z$>[!z$0ueQ!s&&SAv!yn-YQ@bQ!#o$/[Q@aQAhQ;1!s8%O2SAw!+]>;SISAx!tS&A]!$Kw+@kO3SAyO3SAzeQAzQ5qQ6W!$L&$A{QAyO2Q1lQA{g03TOSA|Q1Xg03UVSA}Q2!-C1,8^O1SA~!+9I%B0Q6fQ2[Q2YQ2a!s/E!sS56fQ2^Q2Y!$U>2SB!#r~$?Q<9O1Q9sQ<9!,d&,B2!sD/!s41!sR&MO!sJ>!sX8_!#Ci$!s<&!t`1SB3g03ViSB4Q1zQ<;Q<jQ3!-Kh$[!#uNMf!#uN1f!#uN6O2Q@RO5SB5O7Q!w|$B6dQB6g03X5SB7p,2fxQ1XQA}QB0QB1QB3!ta&@Rp+06j!tcQg!tc2g!tc7SB8Q7o!#w4$Q1z!-Q{%hQ1}g03Y@SB!wf$7fO1SB:Q2[Q<9Q7w!$Q7%!s4$;z!s/&<0!sF,4MO1SB;!s7-NO1SB<!s7&8Y!sZ'3!s8'C!su'{!s/'|!sA'f!s/37vQ8CQ;~!xz%!y,$!t8,7|!ti+7wQ7}!s4+8Q!s/'B!t1'}!tU'!sJ'<6!s/'7!s/'!t2';~!s|,87!s|+<4!s|'G!s8'5!sO-;!tM,@!so'x!s/'yQ2^!zT%3!s$GSB=!sC?>Q2[g03ZISB?g04;0SB@!'QO%4Ng04<6Q1U!+t}$!u&$B?Q!sG%!-KL$8f!s=25U!s=$M!+H}$B?!tu'SBAQA!v'%cQ!'[@'!'[/'!'Zv'!'Ze'<h!s/&!'Zn'2t!+I#%<?!#3x$!+M#&!sJ/!#SY%!sB8x!s=84M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=86i!s=87!u-97y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!wM982!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=%!'b~-!s$cSB!#5t$qQ8!|}%qQ<t!s8'V!s/'T!s/'[!sJ'!#55$qQ=1!s/'!+T$$q!~%,D!t4/EQ!$l_'<qO2SBFQ!']{$!tH%8V!ue%!s=0[!s=9T!s=&^QBF!$Qf%BGO3QBD!t2&@VQ<9O2SBHQ6p!s4%Q@_Q8_!ss&!s=/^!#>b'!sB5]!sB>[!#4l%!s=2Z!sY>Y!sB/^QBH!#>o2IO9SBJQ;8!#Bn%5qQ6mg03[OSBKQ6W!+vz$2SBLQ6pQ!s9,Q!s[$O4SBM!#Bt$BLg03\XSBN!#>2+6f!#>5%!#?v4B8!#>~'OQ!+x1&8QBMO3dQ6gg03]YSBPQ16f0O1Q16f1O!6Ed$lQ16f2O1f1f0O!,-a&?nf3f2O2!s/%!-$\$BQ!#Y4%!sI+!+C^$!s/$0O2!sc&6f3O1!sA$!$BH&BRQBQ!sB&4O1!t$$!sB&g03^!1|8&3f0n20!$t8&12!s-%0i3J2b!#[V$Ji3K2b!#[h$!#\:$^SBSQ!uM4BRpB113J!s+$!#Ze$^SBTf0Q1<Q1|Q2FQ1zO1SBU!,8=&z!w;%!uM$!sK%!uO$Q1<QBUO2O3dO!'>_$xSBV!:=A&f2Q:2QA{QAy!s+$!#HR&!$;$$k!$;$Vh!#Bs1h!$;$DBWf0O3i3L1l!v7$LSBXf1QA|!yN7OO7f0O6ON!-n{,Jg03_ESBYQBWg03`JSBZQBJO1SB[!y%%JQ2XQ!$zJ$!::H$3aNSB\g03bVQ<;g03c^O2SB]QB[!#db$aO3SB^!vq$=Q!7d|$O2SB_!+w3%!0$[%SB`!#_V,3!tY%daSBa!$y\%iQBWQBJO4!-pe:!0+H%6!0+H$SBb!-ph'0!+h_%!uJ$eeSBc!uJ&dO2O1g03fgSBeQBW!se$g03gnSBf!sJ&gO!7yH$O4!$Gl&!-lK$!vT/QBY!xX&l!xXWi!xX2i!xXFhQ!wX0!w#+!vv+!3ZE%SBi!vv2Q!vq+jQBh!vq@!3^,%6!3^,$SBj!vq5hQ!vd%QBeQBh!s|&!vR9!-u{O!6c$%6!6c$$SBk!-u~,7g!-ss%SBl!-svW!6c#'6!6c#B6!6c#a6!6c#86!6c#E70!|7%m!#5w&!x0%O!'|n-Bn!v{&!-}b1!zS1n!zSWk!zS2k!zSFo!zS=BmO3SBp!zJ<lQBo!zJ5!xe-!z0+o!z0/o!sb&!z03!uv0o!uvWl!uv2l!uvFqQB[f1!uv5!xA+!0+3%SBr!v#<mQBq!}K@!0/s%6!0/s$SBs!/#$-!vA%q!vA/q!s|&!vA1!}CO7!1e]%7!}+'tQ!}/Y71!}/+!1eHB7!1eHa6!1eH86!1eHE74!}/%u!}/?v!}/8!z1'71!z1Wn!z12n!z1FwQB[f3!z16Bf6f1O2QBuO3SBx!z-;70!u$&2!u$Wo!u$2o!u$Fy!~E6t!{&+4!{&'y!{&/y!tx%!{&4!uj47!uj$!x5%!0'}%SBz!us<1!us&3!usV70!us1!s6%!usB{!~9?7!00{%7!00{$SB|!v5+5!v5'{!v5/{!sS%!v50!~7P!1l[%7!1l[$SB}!~7[!1lF'7!1lFB7!1lFa7!1lF87!1lFE7!1lFASB~!~48!yz29!yz-!8;x%SC0!yz<4!yz&6!yzW3!yz23!yzEC1!|o6}!y`+8!y`&C1!y`-C1!tx%!y`2!u<-5!u<&7!u<W4!u<24!u<F2!|8@!00d%7!00d$SC3!uV+9!uV'2!uV/2!sS%!uV-!|6P!1qX%7!1qX$SC4!|6[!1qC'7!1qCB7!1qCa7!1qC87!1qCE7!1qCASC5!#;D8!yC'7!yC&9!yCW6!yC26!yCF6!yC5C4!y%+!,Bt&!tc%:!tcW7!tc27!tcF7!z?/7!yU%!z?0!z&9!008%7!008$SC8!u>+=Q2F!#po$C9g04=>SC:Q!s%$!w3&Xg04>@SC;!-Qr'78O!/Ev%[Q!s=&TO2SC<O3Q7_!s9%g04?=SC=Q1U!uT&!s[%2O3SC!3Ft$O4SC?!%Y;+!w,/!tm2!w,+;!w,W8!w,28!w,F@QB:!w,+@!v$%BAO3SCA!w0B!3U$%7!3U$$SCB!uA+>QC9Q!v{/:Q7XQ!vv/9!vv-!vk/Q!vf/9!vf,!8;Z$!6~x&ef0O1QC?QBSQ!#\{&7gQC9!#\s%7f!#\s17g!#\s'C9!#\s/!}r&!/He$7fQ1{g00@DSCD!s7%O2dO3QC9O3Q:2Q1=QC9!sV$!v19!1{^%7!1{^$SCE!v1+@f0!v00<!v03;!v01SCF!v39!sN%2SCG!{q+i3M1bpB013MSCH!#U8%O6!ts;!8H@%7!8H@$SCI!ts+?!vd$!tt-;!tt3:!w~G:!w~,!30e$O4g03l8SCKQ9nQCGQ9n!tk;!02z%7!02z$SCL!tk+A!tk3=!tk3<!tk4f0O3SCM!yS+013Lf0!s['!vn,SCNg04@E!s:-1SCO!vb2!x=/!t['!wl%NO3SCP!t5'!vz%!#:xP>!uH$!u<%<SCQg04Ac!shC!~a%!2Qc7!vj$!t#,!v@&=O1Q5cf0!$5p~!$5p~!$GKC{Q:3!&wS+!$5QEl!s]$}Q9}O!$Dd$!$5I~!$5IrCSCR!z#S?!|L&>!|L3=!|L%g04CCSCS!yM2O2O<SCTg04D!zUc@!tP&?!tP3>!tP%SCUQ!tN%>!s?/SCVQ1TQ2K!z}~!z}~!z}Hi!z}$i!z}SkQ9k!z}~!z}~W!z}S@QC:QCU!#82&g04FDSCXQ!y3$!zc%Yg04Ge!zcbA!#9^+@!zf3?!#=A2ZQCX!zq&?!sJ/!#D\%[!#9M%?O1Q5\!z}~!z}~!z}G:lQ:3!&8P+!z}K:nQ:n!z}~!z}~\!z}S!ym%Z!#An+!y0+!#6z%IDSC]Q!yI/!{;%^!#5f%!8G;C7AO8SC_g04JcSC!9@h]A!99%+p+07BQ5c!{l0A!#7;$a!{6~!{6g?dQ?e!'{[-63O!+|o~!+|oj:2Q22Q4NQ2!%EE&5c!-nJ'SCb!&/|%012^SCc!&4>~!&4>tQ?hQ?i!'yq-66!w[0!&2%~!&2%p1KQ?p!'y=$CdeQ3JQ1@QCaO2SCeg04L<SCf!|B4gO6!xN/g04MLSCh!9SPF!}G%O8SCi!y#-!$eu$^g04NUSCjQ!,fE$1mQ33Q24!sd%O2O4SCkQ2[Q6n!sH+p,!-at$4!s>2!8+^1!sC3w!sC?!7kj/!sC3!7`F/!sC3!7U^/!sC2!7SO,L!$8B$6nO!$8B0ClO3SCm!'#]$g04OdSCn!uX&QCl!s>%!$[\~!$[\~O1Q9|!#<BD9~!#<7~!#<7v!-T''cO2SCoeQCoe!wk~!wk~!wk$Ai!wkEAj!wk~!wk{Q?pQ:_O2SCpeQCpeO7O5QChQ!#48$:6O3eQCeQCgO!|r~!|re!$ti+!&=J~!&=J+!%f'$!&=J+!+xAL!-`|1?{O3SCq!$xD+!$x/JLSCr!$wW,JQ9J!''o$Kf1!'3=$2O!&Xx1!s+$!'p{%SCsf0Q5kQ3MQ3Lp+02c!#dl%!#Hn~!#HndESCt!;]-B!#OI%BQ7XQCaO3O8SCuQ!#G]i!t'&C!#PN2B!#X6&vQ2KQC<!#Gh~!#Ghe>gQ!+DE064!#Gh~!#Gh}2K!#Gh,w!#Gh/x!#Gh~!#Ghu@7Q@8!#Gh/7!#Gh~!#Gh~KQ@9!#Gh%y!#Gh'<O2SCzQ!#Gc%TO2SC{!#G\0!#9q%!xB,!#G'%QCjQCkQCm!&yJ$Q!#D0/!s9%:aQ:`!#?J~!#?J~mO1QAd!#?JEe!#?J~!#?Jz@9!#?J%|eQC|!#?J-!&~`$3eQCzQ!xz$!x,~!x,dCrQ!#;|3d!#;|~!#;|n}!#;|EQCv!#d-&O8SC~!#;zm!#;}%D!#;}2C!#eM1D0Q5\!#_,/!sH$SD1!#<?~!#<?e@EQ@F!#<?/5!#]%~!#]%~\!#<?+D2!#<?-D3!#<?~!#<?vHQ@I!#<?/8!#<?~!#<?~KQ@J!#<?$D4!#<?&D!wi$5!#<?&!|=/6!#<F7!xI,!#<F35\!#<F3!s9%!#<?~!#<?~1Q:m!#<?D:o!#<?~!#<?w:qe!s&$!#@x~!#@x~1QAs!#@xEt!#@x~!#@x{J!#@x$D7eQD7!#YD/\!#@x%D5Q!}T$!#@x~!#@xve!#@x~!#@xmD8!#@xFD0Q7_QD1O3O8SD9g03i1SD:!$L,L!9P4%7!9P4$SD;!$L,Z!9Ow'7!9OwB7!9Owa!t/$1SD<!$L04!9OzE7!9OzASD=!$L02fIQD:!vhD!4Qx%7!4Qx$SD>!$<?'J!$nU+!vyX!4Qt'7!4QtB7!4QtJ!<7j-!:L5%!$Wk'JQ2DO2SD?!w8,E!w8%@!w85!4R6$!sb+KQ2HO2SDAQ2V!w&'!wM1BfL!$Xs,!4RQASDB!wS'!$AU/E!#HN2DO!$CB9!#?4$!sE&SDCQ;:!x/;!1<E%7!1<E$SDD!x/+IQ7gQDC!x0]FQDC!x1&DO1O<SD!-xV$!$%h@QDCO8SDF!xY9!1<k'SDGQ2<Q!<=y&!vG0K!vG3!0bj$DHO3SDI!#Ku+J!vP3!sN&KO3!<>o6!yq;SDL!yt3IO3SD!-yh/fI!yw&N!yw,D!yw%OO3SDP!yz3!x+$SDQ!za0!y}$R!y}$SDS!t_%SDT!z'1d!y}&!1>l5SDUO2SDVO2SDWO2SDXO2SDYO2SDZO2SD[f8Q;:QDEQDZg04Q2SD\!xbUC]!$6=+D!uE/!/sF$!z\-SD]!y8,f4Q1C!#3,S!tD$f0O<SD!/_8%Q1LQ1Mf1!t@%K!s2&!/m7$2SD_!sL-Qf2!sL%R!s2&!/kR&D`!<<Q3!<N3;3gO6SDa!u#1Q1f!wJ%3O;SDb!;P%I!uM+K!zM$Q1hf4O1Q1i!s,%j!s,%kf4O1O?SDc!$6o%1nf5O!</o/SDd!sB'of6O!<&r/SDeQ1p!;y&1p+07N!te'f8O8SDf!;%{$p+07O!#~H'!u$&1SQ1kf9O1O6SDg!:qx-!<>y;5SDhQ!/=g07Q!'nI'9sQ9n!}k+f!$Rs%O3SDi!s[3RQ7]!s[6Qf<!s[,j!|Z+f!-&G$!$t8'V!$Y~Rf>!$Y{,!s3%!$Yx@DkQB>fXO3!$a7+U!tK&W!tKT?!tK/?!tKFl!$gN?!4E<%7!4E<$SDm!#8='Z!$T<2V!#6D-f@!#9b<!sB'SDn!#8{'!}{Q!#7e0W!tG0A!tG>!sB'!#3w&fA!sX+!#3q&!sJ&<!#_$G!tP'X!tP0B!tP>!sB&O8!||$!#5Q+fCQ1Mf!#T~%o!t[+!3Mw$CXQC]QDo!s8,1TO2O3i3N4HAF!%o_$Ni3O4HDI!s4%OSDpi3P4Hms0!s7$Pi3Q4Hinv!s4$Qi3R2H!%=1$Ri3S2M3!s2$Si3T4C176!s4$Ti3U4C16!sh%Ui3V2HC!s2$Vi3W2Zs!s2$Wi3X3Hsc!s3$Xi3Y4Elb!sA%Yi3Z3Eh!s3%Zi3[3Ew!s3%[i3\3HRZ!s3$\i3]2HB!s2$]i3^3Hm!sL%^i3_3Hml!s3$_i3`3HDI!s3$`p!#8z$mg04RHSD!%>y$!s%@!sJ%DqQ!sSG!s%;!se%!s%/!sA2!s2+!sn@g04SVSDrQ1?QDrO1!s-;g04TbSDs!s\$!|2P9Lp+09Kg04V:SDtfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9!<eM$!%B~&f1f0OsO<SDu!#<e-QDtfs!tl~!tlLOsO1SDv!#>A$Dv!#>='w!#>=-QDtf!t~~!t~M!t|%!->@$QDx!#?m'y!#?m2!#?N89NQDtfu!uB~!uBLOsO;SDz!#A#Q9Pp+09OQ1hQDtfv!uA~!uALOsSD{O1Q1iQ!s-%j!s-&k!s-$O?SD|!#B^'QDtfw!u-~!u-LOs!#D72}!#D7'QDtfx!tu~!tuL!ts%!#Eh-~!ts'dQDtfy!tu~!tuL!ts%!<ma,E0!#GZ49S!}?+Dtfz!u0~!u0LOsO8SE1!#I3'9T!#I37QDtf{!u$~!u$LOsO1O6SE!:~U-QDtf|!tm~!tmLOsSE3!~c%!s-%j!s-&k!s-$O5SE4!#Kf19V!#LC9QDtf}!uM~!uML!w8$!#M?$E5!u43W!#Mt9QDtf~!u6~!u6L!u4/6!#OM'QDtp!;DF$!tr~!trJOsO1SE7!#Q+,9[!#O_R!uF&A!uK~!uKOOsSE!%,c-QE!%,aEE9QB>p+02^!#Rj,9Z!v1&\!v1ZB!v6~!v6ROsSE:!v40:!v4F;!#TP>9!:rH%9!:rH$SE<!sC-2`!#TS19[!#Q`-!v?&C!vD~!vDUOsSE=!#SH<Q!sC'SE>!#V<X9]!v00\!v06D!v5~!v5XOsSE?O1SE@!v6=!sF$A!#X-/QE?QE@!#X'&!sC$!#X#O9]!v;6E!v@~!v@[OsSE!#Ym=QE!#Yn+5qQ1C!#YI%CS!uJ&F!uO~!uO^OsSECQ1MQE!#[=%Q!s0+!-M<%013N!s+$OSED!s/$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`i3a7ds_slid!s7$ai3b!s7$trm!s7$bi3cBds_pending_buf_blk!sB$ci3d;ds_head!s;+di3e;ds_prev!s;+ei3f=ds_window!s=+fi3g;ds_sel!s|,gi3h=ds_high_water!s=$hi3i;ds_bi_va!t}'ii3j9!s;%buf!s9$ji3k9ds_insert!s9$ki3l:ds_matches!s:$li3m=!u_$atic_len!s=$mi3n:ds_opt!s:+ni3o:ds_sym_en!tG%oi3p;!s:&nex!t6%pi3q>ds_lit_bufsize!s>$qi3r8ds_depth!s8$ri3s!vX&p_max!s;$si3t!s;+!tK'ti3u7!s;&!s7$ui3v!u~$l_coun!tH%vi3w>!s;%max_cod!tH%wi3x=ds_d!s=1xi3y=ds_!sT2yi3z=!sl%tree_d!%uO$zi3{!s=/fc!s=${i3|?ds_dyn_d!sV/|i3}!s?1!sX&}i3~!s?'l!sX/~i40!s?1!sX%40i41=ds_nice!x,%!s=$1i42=ds_good!s=-2i43!w[$trategy!s;$3i448ds_leve!t<$44i45A!x}$x_lazy!sh-5i46C!sA&chain_leng!w{%46i47>!{@'!s>-7i48<ds_lookahea!y8$48i49>!z3'_sta!zK%49i4:!ts&!s;,:i4;B!sS+availabl!w\$4;i4<=!tE'!ty,<i4=?!sY+!t]-=i4>!xz%ock!tG->i4?!|f$ash_shif!s=%?i4@<!s='mas!};$4@i4A!s<+bit!|C$4Ai4B!s<+!{E'4Bi4C8!}$%_!tQ%Ci4D!zs&!v'%Di4E7!u:&!s7$Ei4F>!~o,!sr+Fi4G9!s>+!s9$Gi4H!s9$!tl,Hi4I!s9%!ti+Ii4J!s9%!sr+Ji4K!{L$ast_!$Kt$B014Ki4L9ds_metho!tm%Li4M:ds_gzinde!}D$4Mi4N9!s:$!u<+Ni4O7ds_wr!}B%4Oi4P:!#5s+!s:$Pi4Q>!#6/,ou!w-%Qi4RC!#6G1!ty+Ri4S>!sC1!s>$Si4T9!#4T%u!u_%T!#^W~!#^WD!#f|+i4U1dn0114U0101s114T14S14R14Q14P14O14N14M14L14K14J14I14H14G14F14E14D14C14B14A14@14?14>14=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13ap+07Cp!%GY/:p+076p+072p+06np+06mp+06ip+06@p+05c!w/$UfEf=f8f4f0OC!#rv%!$$v-O3SEEeO?Q;:QDFQDYf0!s1$LQDXQ!$-q'!$-^&g04WZSEFQ1XQDJ!wF%Q5\QDKQ!s;&I!s;&2KQC<!s;%p+07K!sR'cQDHf!+Kw&5t!#~i$!+o'$>!=T$$SEG!$r9~!$r9_!&h#/!'ey2!-ZA%Q=}Q>!#N%$!-Xt1EH!$EZ+!'c?53Q>8!'d:,!s=,!s6%>7!-XX-O!,W'E!$r]@!s+%`Q<X!&a:%B!'Wh3!$tUO9bQ9Y!sd\=CQ!1J8/9C!&m>W!&lr:KQ<Zf0O2Q1JQ9ff4O2Q?Y!z7%f3O2!$5p9!&lH4!,PI,;Q3cp!$5{'Q!-S`$ap+06=O!-P]$!$Ew~!$Ew]i4V5cst!-Rj$4V!s;$JSEI!}K1!}<z!+Dnx!&rO2!|x:!'me2?RO4!1Y?-SEJ!}544!}5,4!}5nCqQ!-vl-!}&[!-_`A=?!~8$!1W|+!t6Z!%#iE!'ki%ZO2SEK!uL'!,`s/!v-F!+Hd,!&xs[!&xU=KQ2=f!&68$EL!%$3$Jf5Q1Kf3!1Tl%!#|~'f5O2f7O!,\m&3f4!,\l>!&xS<!#37/!1Ul$3j!,,i$!#Xf$2>fSO1fTfOp+05dp+06@O!-]x$!$aQ~!$aQs!#3O&!vO&5Q2>!=kR$SEM!vW$eSEN!#3i~!#3i'!%Hdv=O3SE!v<%!$Vu~!$Vua!wJ+!$eG'!%HJ'!#7|~!#7|w!%HT5@O3SE!v'%!|%~!|%~!%HR+DHO2SEQQ!%HM-!$No$ER!$jO1!0Xs&f6!#GI,!%?v$Q1KQCbf6!#`=&2^!|o~!|oP!#6|5!#GU1!+/c-!#GU/!sM2N!sM-0!#G|5O3SET!#>+1EJf1Q>7O4SEU!#=<e!#:n'SEV!#</B!#HBEEK!#HB4SEW!#=1CT!t?VV!tE09aO3SEX!s-$Q9@QAL!%^K'!'7CEL!-wf'E!1qd+SEY!#?:v9^!t60Q9cO7SEZ!#@M|!v%,?WO7SE[!t9,T!yN[!vV,zO3SE\!w3NE\!'0j+!y:'!#AL&!#APxELf3O2SE!'1P$4f4Q2:!/}#$SE^!0f$+24f5!1rQ$E_!s-$f4!#A['4!'|B$E_O2O2SE`!#B'%!1oo$6!1oo%f7O2SEa!#BG+6O2f9O2SEb!#5A+5f6O2SEcQ2=f7!,Eo$Ed!t6'QEdQ1e!'~,%!#Bn8!#BzU3cp,!1pZ%Q2>fKO1fLfGfHp+02gp+05\!$}L$;SE!,x8$!#9y$!#>$~!#>$F!vQ%EM!#8^'?p!v6%eQEQQERO6O=QEIQ!#BZ~!#BZo>gQ>hQ!#BJ~!#BJ{x!#BJ~!#BJ~!%C6$Q!#B:~!#B:~!#B:$y!%<j+!#Au4E!1@%$Q1KQCw!#Ag~!#Agm!#@e,!#@UD!#@$D!#?HD!#=aD!#<pD!#<#qhO3SEf!#<#Nf!#<#~!#<#3E]QE^QE`QEaQ!#:_'!#:V&2JO2SE!1@n+Eg!#:VoQ!#:#~!#:#\!|v'@9!#:#&!}M&!#:#~!#:#u@EQ@F!#:#~!#:#{!%@l'!#:#~!#:#yHQ@I!#:#~!#:#~!#:#$!%@d,KO2SEh!%@d/!#U;%i!#:D:5\!$`s%2!#:D~!#:D~!#:D~!#:D~!#:D\:kO3SEj!#:DNj!#:D~!#:DP5[O2SEk!#:D+k!#:D~!#:D~!#:DN!|v'@J!#ME'hQEiO6O=i4W3Ha!}0$4Wi4X3Ha1!s3$Xi4Y2H!$7p$Yi4Z2v0!s2$Zi4[2w!s2%[i4\2a!s2%\SElQ;:QDMQDW!,Nl%!%/i,7CO2SEm!1-=,SEn!sJ3EO2SEo!1-=$Ep!sD3HO2SEq!1-:$Er!sD3JO2SEs!1-7$Et!sD3LO2SEu!1-4$Ev!sD3NO2SEw!1-1$Ex!sD3QO2SEy!1--$Ez!sD3TO2SE{!1-'$E|!sD3WO2SE}!1-$$E~!sD3ZO2SF0!1,}$F1!sD3\O2SF!3ce$SF3!sD3^O2SF4!1,w$F5!sA0`O2SF6!1,q$F7O2SF8O2SF9O2SF:O2SF;O2SF<O2SF=O2SF>O2SF?O2SF@O2SFAO2SFBO2SFC!tC26tO2SFD!1-R$FE!sD3xO2SFF!1-O$FG!sD3|O2SFH!1-L$FI!uE31O2SFJ!1-I$FK!sD35O2SFL!1-F$F!%6\27!uO$N!1-C$FO!sD3!uY$P!1-@$FQ!sA0!ue$R!1-:$FSO2SFTO2SFUO2SFVO2SFWO2SFXO2SFYO2SFZQ;:QEnQFB!&\0%!%6m$G!{D%F[Q1=!t-%f0!{O-pB013MSF\p+01fQEmfAQ7CQ5q!'8I$Q7CQ2`O!%>A$6!t0$pQFA!t03EO2SF]!t0/7F!t&,^p+01bQEofAQ7E!t&-E!t&3rQF@!t&3HO2SF_!t&0I!t&,`p+01^QEqfAQ7H!t&-H!t&3tQF?!t&3JO2SFa!t&0K!t&,bp+01ZQEsfAQ7J!t&-J!t&3vQF>!t&3LO2SFc!t&0M!t&,dp+01VQEufAQ7L!t&-L!t&3xQF=!t&3NO2SFe!t&0O!t&,fp+01RQEwfAQ7N!t&-N!t&3zQF<!t&3QO2SFg!t&0R!t&,!<cL$QEyfAQ7Q!t&-Q!t&3|QF;!t&3!{$$i!t&0U!t&,!<l&%E{fAQ7T!t&-T!t&3~QF:!t&3!{u$k!t&0X!t&,lp+01FQE}fAQ7W!t&-W!t&2F1QF9!t&3ZO2SFm!t&0[!t&,np+01BQF0fAQ7Z!t&-Z!t&33QF8!t&3\O2SFo!t&0]!t&,pf}QF2fAQ7\!t#-\!t#35QF7!t#3^O2SFq!t#0_!t#,rfyQF4fAQ7^!t#-^!t#/!sv2`O2SFs!sv0a!sv,tfxQF6fAQ7`!sv-`!sv-!,>Y0!s$,!u7$EQFY!t?2!#7w$u!t?/6v!t?,vftQFDfAQ6t!t?,6t!v83GQFX!t#3xO2SFw!t#0z!t#,xfpQFFfAQ6x!t#-x!t#3IQFW!t#3|O2SFy!t#0~!t#,zflQFHfAQ6|!t#-|!t#3KQFV!wB31O2SF{!wB03!t#,|fhQFJfAQ71!wB-1!t#3MQFU!t#35O2SF}!t#07!t#,~fdQFLfAQ75!t#-5!t#3OQFT!t#39O2SG0!t#0;!t#+G1f`QFNfAQ79!t#-9!t#3QQFS!t#3=O2SG2!t#0?!t#,3f\QFPfAQ7=!t#-=!{=>@O2SG4!sv0A!sv,5f[QFRfAQ7@!sv-@!{=>QDMeQ;:QDPQDVg03iKSG6Q1=QDN!&vx/G!&vxVD!&vx1D!$m/DG7g03iiSG8QB>Q2D!u+$1QDOfEQ2DO1SG!&t}$=QDOO2SG:O6QDP!vD&D@!v7/D<!v7'!sX'@O2QD?f0O6SG;i4]1ApB214]!uw$TQDUQDQQ!uu&R!uu0H!uuWE!uu2E!uuDQ!um&H!um&2VfFQ2H!1fu%=Q2VO2SG<O6QD!z$+V!uj/!%Y2$!uj$G<QDAf0O6!uZ%i4^2_HpB014^!%RI$fCf1g03jmSG=f1Q2`Q2`Q6gf0O5O2i4_2Hr!sU$!#P:$3!#5a4pB213Ni4`4HAF!$C\$`!s:%!s2-Oi4a4HDI!sF%a!s:%!s2-P!s+,2xi4b4__rc!sF$!&wc$!$fy%!-I<$n211100001012!s/$0!&~~$xi4c3Hf!u#%c!sSC!sy$R!sLG25!sL'0!sL-126000i4d1e!tx$di4e5Haccs!s5$ei4f4Hac!u=%fi4g4Hsok!s4$gi4h3Hfb!s3$hi4i3Hv!s3%ii4j5Hpin!sk%ji4k4Hsc1!s4$ki4l4Hsc!vd%!$ad$S!'\A$!14=&^O!3I,%!1b_+!3=n%!1Xm,!1Y#'!3<=2!1Y],!3:g4!1Z;'!1ZM'!39O62a!38U&bO4SG>Q!38M+G?O3SG@O3SGAO3SGBO3SGCO3SGDO3SGEO3SGFO3SGGO3SGHO3SGIO3SGJQ!2aq1GI!1e90IQGHQ!2Y/1GGQ!2?S1GF!2?S2GEQ!2+51GDQ!2&W1GC!2&W2GBQ!1z<1GAQ!1x^1G@Q!1j'1G?!sn0!v7,!0]l$:{Q:z!1`f4G>O4eQ!1`V>Q!1`K9GJO3O4SGKeQGKQ!1`F$!1`6'G>Q;7O3SGL!1^95GLO4SGMeQGMQ!1?N$!0P_$!0O0$!,W@'!++E'!+'P%!,SM&!,Q''!,Rg'!,RC'!,Qw'!,QX4@`Q@aO3SGNO3SGOO3SGPO3SGQO3SGRO3SGSO3SGTO3SGU!+,]0ZQGTQ!+gi1GS!+5'0\QGRQ!+Z:1GQQ!+LD1GPQ!+<p1GOQ!+6,1GN!+6,3aQAvQ!+-x6Q!+-o7GUO3SGVO3SGWeQGWQ5qQA{QGVO!+-g%!'dD2!+-CL2aQ!+-13SGXQB3QB5O7Q!tD%YdQGYQ!+'23!sN%!+'20!+&7;Q!+&2%hO1SG!xi$!+&2E!+&&'!+%zYb!s/'!+%z'wQ7zO1Q!+#:?G[Q!'~'$BCQBEQBGQBDQBIO9SG\QGL!wh&5qQ!'oT3!sF$O4SG]!wa%BLQ!'oO1!vz&!'o3-G]!'o3$Q!'kI5GVQ!'im6!sl'!'im6QBYQBWQBZQG\O1SG^!'ic7QB\QB]QG^O!'iO'G_Q!'i/3Q!'i&0G\!'H[2!'hh6QBc!tJ&`!'OE'!'h^$QBf!s@&aO!'hYHBhQ!u80G_Q!'g+B!ts5!'fj7!tk-!'fj%!tc:!'H+D!'fP0i!'fP&GbO4Q!'c]BBo!uW5!'b9A!uW5!'b97!uW-!'b9%!uW4!tR'qQG^!'`{,G_Q!'`dB!tR5!'`J7!tR-!'`J%!tR2!v{FtQ!vg%!']=;BwQG^!'\#,G_Q!'[k?By!u56!'ZU7!u5-!'ZU%!u54!t@+!'Z8>B{!t@6!'X`7!t@-!'X`%!t@0!vMF}!vM&!'UV;G_Q!'U9?C1!t{6!'S{7!t{,!'S{&!t{2!'S{/C2!s~5!'RK8!s~-!'RK%!s~-!uyEC4!uy%!'OADC6!ta6!'N'4C7!ta/!'Lm%!ta0!sf/!'LS2hO1SGcQ!'KE+Gd!'KEJC@QGZ!tG$!'Iw8!'I]/GcQ!'Hi7Gd!'Hi/iQG!-n|&7hO!'Hi1i!'Hi'GcO!'Hi<hQ1{Q!'Hd%h!'Hd$Gc!'Hd'GcQ!'Fx$i!'Fx3!'F^0iQ!'Ej'Q!'Ee:!'EK0iQ!'Do5NQ!'DLAiQ!'D>1CQQCRQCTQCWQCYQC\Q!'+B&C_QCtQCuQC}QC~QD8QD9Q!&4NCD;!z0%!&1AO!&1#0i!&1#+!&,Z,!&+n4!&+T0i!&+T,!&#$/Q!%~{V!%~P4D^QD_QD`QDbQDcQDdQ!%z_$DfQDgQDhQDiQDj!#P\$f=!#PY&BYQDkQG[!%w/2Dl!|}5!%u]0iQ!%tw+DppB113P!s+$Q!s+$!%pt$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!%oz$[!s+$\!s+$]!s+$^!s+$_!s+$!%oe'Q!%o`~!%o`vQ!%o[DQ!%oV$DuQDwQDyQDzQD|QD}QD~QE0QE1QE2QE4QE5QE6Q1RQE7!x1+E9QG[!%PQ5E;!x45!%MA3iQ!%Jr+!%B+~!%B+-!s+$a!s+$!#[K$!%;>$!%>q$!%<R$!%@3$g!s+$!%>J$i!s+$j!s+$!%A8$!#Xu$!%B^$!%>D$o!s+$!%>?$q!s+$!%AK$!%@Z$!%>B$u!s+$v!s+$w!s+$!#[v$y!s+$!+l9${!s+$|!s+$}!s+$~pB014!$'F$!$'|$!$+7$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!w^$4E!s+$F!s+$G!s+$!#`~$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!xH$4!xH$4!xH$4!xH$!%6'~!%6'P!%5~~!%5~~!%5~~!%5~,!%5i<!$2p1FCQ!$&a4F[Q!$&8?!?N8$!?Nf&2]Q!?N2$SGeO!#om,!$&Q-F]Q!$&->!s_2!$&-,F_Q!$%c>!s_2!$%c,FaQ!$%@>!s_2!$%@,FcQ!$$u>!s_2!$$u,FeQ!$$R>!s_2!$$R,FgQ!$$/>!s_2!$$/,FiQ!$#d>!s_2!$#d,FkQ!$#A>!s_1!$#A-FmQ!#~v>!s_2!#~v,FoQ!#~S;!s\2!#~S,FqQ!#~0;!s\-!sS&sQ!#}e;!sS,!#n|4!s$%Q!#}e1FuQ!#}B;!u#2!#}B,FwQ!#|w;!s\2!#|w,FyQ!#|T;!s\2!#|T,F{Q!#|1;!s\2!#|1,F}Q!#{f;!s\2!#{f,G0Q!#{C;!s\2!#{C,G2Q!#zx;!x,4G4Q!#zU;!x,=!#zU/Q!#zP1G7QG8QG[!#y5-QG9Q!#x{&G;p!#xE3g03lTQDS!&\D~!&\Db!$H,%!'@Y>!$K=8!2S<,!$y5WBQ6bQ:}!%8B3!02[J!0$,&;0!-LW%GO2f3!$IH9Lf0Q>!&N\&`O1fKfq!&^x~!&^xk!#Cw$Y!#|K+QG=f1QGe!#|F-!sJ$!#|@Ap!#|89p!#|0Ep!#|$S!t`$!#{y~!#{y,!tl$d!s+$!#|$$f!s+$g!s+$!yZ$4i!s+$j!s+$!#{y$!#{4,n200213M!s}%2!t-$!s'$i4m2b!t,%!,2b$M!+/qN6!7Y+%6!7Y+86!7Y+`6!7Y+'6!7Y+B6!7Y+a6!7Y+,7d!4CAA!7XuS!wy$3!{U$3Ui4n2Q!#L4$ni4o3Q2!#Le$o!$'0Dp3Q2!#M@$p!sSEq3Q2!t5%q!sSEr3Q2!#M|$r!sSEs2Q!#NJ$s!sREt3Q2!}r%t!sSEu3Q1!#O:$u!sSEv2Q!t#%vi4w2Q!u4%w!|Q+0!s^;x3Q1!u5%x!t3Ey3Q1!vc%y!sSEz3Q2!t$%z!sSE{3Q2!#RB${!sSE|3Q1!#RQ$|!sSE}2Q!vc%}!#3V6!sR1~2Q!s~%~!sRD502Q!zh$50!tRD513Q!,BO$51!sSE23Q!,C&$52!tTE33Q2!uU$53!sSC!sF?2!ss$43AM!xM$54i553AM!x,$55!y\D563AM!z1$56!sSE73AM4!sS$7!sSE83AM!y/$58!v+E93AM!{l$59!sSE:3AM!w[%:!sSE;3AM!w[%;!vfE<3A01pB215<i5=3Wao!s3$=i5>4Wlbs!s4$>i5?3Ww!s3%?i5@3US8!s3$@i5A3L7!u?%Ai5B4L!#[A%5B!yUEC3L!#[V$5C!sSED4L16!sT%D!sTEE4L17!y&%E!sTEF4L18!u,%F!sTEG4L15!ui%G!sTEH4L16!wV%H!sTEI4L1!#8x$5I!sTEJ4L12!v2%J!sTEK4L13!v2%K!sTEL4L19!u\%L!z3EM3L!#aA$5M!t%EN3L6!w4%N!sSEO4L11!tV%O!sTEP4L2!s4%5P!sTEQ2L!sR%Q!uXER4L10!u+%!#DCCi5S3L8!w_%S!sSET3L5!w^%T!sSEU2L!t#%U!sREV3L8!uW%V!sSEW4L22!uW%W!sTEX4L20!tW%X!sTEY4L2!#=R$5Y!sTEZ4L2!,UF$5Z!sTE[4L2!z:&[!sTE\4L2!w3&\!sTE]3L9!sS%]!y8?!#6J$^2G!u'%^i5_2G!#7W$_!s^+0!s^82i5`3_H!s_%`i5a3SST!s3$a!zREb3SPB!sS$b!sSEc3_H!tb%c!sSEd3_H!vr%d!sSCpB014^!syEe3SSS!sy$e!sSEf3RTC!sS$f!w?C!#LeN2!&nG%2!84]82!84]`2!84]'2!84]B2!84]a2!84]82!84]E2Z!#LtU!z[%g2A!{t%g!{<?!x0%h2A!#BE$h!sRC!zR2!sL?!zKli2A!{r%i!sREj2A!{q%j!zIp!+Uw%2!5_182!5_1X!=zH'!5_1'2!5_1'!=zH:!5_1a2!5_182!5_1E2!5_1Sei5k3HHIpB215ki5l3Hfl!s3$li5m3HKF!s3$mi5n3HIN!w}$ni5o4HOU!#6U$o!zyEp5H!&?l&5p!y6Eq3H!#7+%q!sSEr3HHD!sS$r!sSEs3HPV!sS$s!sSEt2HW!sR$t!sREu2H!#71$u!sREv3Hsp!sS$v!{fCpB013Vi5w4HGR!v^%wi5x2MF!s2$x!t;Ey3_H!#3i$y!sSEz3_H!#3j$z!sSE{3_H!#@l${!sSC!y8E|3_H!#OQ$|!sSC!sL$`!sLG3W!srH!#=TC!sL$!#6$e!x@'5|i5}2MP!s2$!#WAD5~2M!ys%~!txH`!sLH!ul~!ul1!wT+!#FU?!{T+!$1Z%!xNH[!sL=i603HS!yi$!#P;$3\!syH!#Em'10!ts>!$31%i613HRG!t3$1i624HSPL!s4$2i633HA!}]$6!$j,$`i641X!s7$!0\S$]i652m1!s8$5i664regs!s4$6o").
Qed.

(** * f + 0x580 -> the literal arm (f + 0x598) or the match_available arm (f + 0x720) *)
Definition avail_pcL (X : deflate_state) : word :=
  if ds_match_available X =? 0 then ((waddr! (AddrA.f_deflate_slow + 0x71c)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x598)) : word).

Lemma avail_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> IREGSL regs -> 0 <= ds_match_available X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x580)) : word) m s6a_rom)
           (mkst R (avail_pcL X) m s6a_rom)
    /\ IREGSL R /\ getr R 10 = zw ((S + 168) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hma. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HRG as ((Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q17 & Q16 & Q5 & Q2)
                     & Q19 & Q22 & Q6 & Q25 & Q27 & Q20 & Q21 & Q7).
  pose proof (ds6a_match_available _ _ _ _ Hsc) as C168. unfold cell in C168.
  unfold avail_pcL. destruct (Z.eqb_spec (ds_match_available X) 0) as [Ma0|Ma0].
  - run_gen IPINS8 10%nat [false; true] [RVal (ELit 0); RVal (EVar 35%nat)] [(35%nat, 2 ^ 31)]
      [ds_match_available X].
    all: try solve [spill_rd | region_sep | bcond_close].
    nost_fin.
  - run_gen IPINS8 10%nat [false; false] [RVal (ELit 0); RVal (EVar 35%nat)] [(35%nat, 2 ^ 31)]
      [ds_match_available X].
    all: try solve [spill_rd | region_sep | bcond_close].
    nost_fin.
Qed.

End Walk.
End FXG.
