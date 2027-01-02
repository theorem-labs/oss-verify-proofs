(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a8c784efa781767e7f2fb924a4a61f55 *)
               
(*                       (ASan deflate side, footprint form;           item 3, the huff lz arm): deflate_huff on the
   dsl ASan image, the tail's entries: tl_blkH f + 0x580 (lookahead = 0 after the fill: flush == Z_NO_FLUSH ? return
   need_more (f + 0x9a4, a0 = 0) : insert := 0, then flush == Z_FINISH ? f + 0x5ac : f + 0x5e8); fb1_blkH f + 0x5ac ->
   FLUSH_BLOCK(s, 1)'s _tr_flush_block call (ret f + 0x658); tn_blkH f + 0x5e8 (sym_next == 0 ? block_done f + 0x9a0 :
   FLUSH_BLOCK(s, 0)'s _tr_flush_block call (ret f + 0x810)). Kit: DHuA6a_1's (                          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DHuA6a_6 () := KReplay.lz_vm "#%;QC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DHuA6a_1<DHUF_FRAME6a!t$p9!t$&!s}i:!ux&A6a4AF!tyr4SPLL!sxp6HREGSL!z<25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!|s>Z01C!zor;ds_strstart!td>!sB=3pow!u%@2!sa=opp!uFs>ds_block_!uI%!vMwym_nextC9!t&T2E17BitsLib2BR!z3g6Segs6a8s6a_segs!#3wqFd!x+=mul!x+wlit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!#5K72eq!#<{-!#3'50!w`x_!y[$!t$r<ds_hash!t'$!ue:x00I!~|U4LibA5ExecF7mstepsF00C8!u5UPropExec4mkstK!#A^C!#Bs,!u<-4True01!#4Sm7s6a_romC>!sye!#<[&63FXG4Walk6tn_pcHC!#<d7not!vg`getr!#8>X:SymEx2Expr2zw!sjV3D6S@DeflSlow6_6_free7fb_bufp!svk6fb_len!#8;<ad!#8X=div!#H9;4bool00!v[Y9!v[%Tac6reg_inK!t5<list!#JX-!sF81K!tuA2!#=j`6BR_ou!#>WY8DSLayout;dsl_scalars!sqb:dsl_arrays!#5]e9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufK!#R&B2!uq`5cell!x<c8p!#AD%!t{<3na!}\?!sE$!#LRf6ZIface7arr_len!sxrge!~Bc6p!#Cd$!sldhea!zn[Z!#3v&z!#3vk6p_strm!t_b9zsl_input!#?cf<DeflBlkApi6a:zsl_outA!#VCh!#J{+6RZmisc!s{q3CST!uyt5rod!uts3GDo!#>]<sub!t=q<region_facts!z'b6zp_ou!#X-<6of_natC!#6};length!#K+r:cs_out_!#Oiu<cs_avail!#@:]!v\'5zp_in!tps8cs!~^m!yM,5dsh_K!szq9dsh_flush!#coq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}C&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#Bf^!{J'8z!#CV&!#gKfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#WK75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje1C!#_X?7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#Qc_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#aX<6modulo!#=cY!#c4,1!#c4$wf_wsz!suolbs!suk5wf_ao!v~q8apart_ijI!#kq<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#9w2Peano2lt!siB5mkrelI!#Z]?!$$k34Znat5Nat2Z6inj_lt!#n-72eq01I!tN5:ZM!tY,!sw$!vl$!$1T=!#fj$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#l,A1!sxA=!sx0C!xo<4fin!#_;Y:FillWinMem5!}i$!|w,5Lists7ListDef3nth!xe=prod!#pBW!#4?'!#[4%_free:zr_!#Nc%K!tAA!#x<g4DS6a=ds6a!$/Q+!s}k@!s}$!$1W-!t$k;!t$$!$'S%!u|r!$5v&!#9Wc!x>%8bs!#^9$!#58?2!#4rE8!sJF5!#39D6!sIE7!#3\H3!spE!#oNY!#|v,6szwrap!#m'l6wrap32!xNlle!#cb$!tpr64!tpk=!ug%_range'!#R+76eq_in!#DA<4land!s`88!s`%_r!sb=ones!sD<9land_!sI$!#K'^<cell_read_a!$+k_3rdn!#wdC1!$M^:?!s<26BvBase=bytes_le_to_Z!v&<8eqb_spec!#9b;7reflect!$E'=3eqb!sC=ltbK!#;'96Forall02I!wOY!}i%8sidecond!$+tZ!sn+c_deno!#ijY!$,b+3mkE!#l~;3app!t/c6NoVa!#||Z!sm,2F!$0Ec3F0'K!x'i5K!#7^b4expr02!snj3!snj:!snj1!w-j1K!$Z0?5Instr;branch_!sX$2!sXT1!ync=symex!#6\$le!#7q<mod_small!sI<7div_mo!#9_<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#6y;:comparison!#6|=7!sL%eK!#LJ?!#Ry/3!#BKC5Psatz!#C?7!sO84!#Bv=3Pol!$`#>1Z!t_M2!u\N2!s{K5!sOK7!tLN1!#HK?3!#H#E!#G9I!#TaE!#G\E5!t_F!#I=E4!smF3!#]:75False!#ZT3!#[B%or!#=sZ!$GF-ed!#_\g!#eO$Sym6sh0_rd!#@mB1!#?}_9scs!#?~h=!t^%_of_rev!#_K73a!#7df7pins_okI!#;@h!xhfvv!uJc8vb_go!#BTe8f!soj7rg!so$!#Gc_6!#[?$!#u/W!sl5!{Pa7flat_ok!#Gb<s!#_^Z!tv'sok!t/@fst!#hm=9is_nonneg!#aS59SatDivModCZ_div!sP&!sW'!#=U:>pow_pos!sNC:pow!tKJmod!tK2!zqc!z$&!zqW!$\c,6acc_in!ska<rng_acc_litZ!$[0x3FRf!t$y4FRsd!u'|!#3XY7!xV%F7accs_ok!sla8run_acc!$'Jh!$uI&5dhuCA!{-c;entry!$|&$!u\a<symexF!#n4%!#4A^9sym!$}d%1!#7p`s!uT$!$g@W!t]8!#YD`3run!$kY=N00!$/,@;bv_unsigned!sPA5bv_eq!#9p`reg!{a]!wG+_reg!#=mdchang!$[lZ!sn-sr_pi!$_$Z!uJ&5sr_i!#<bainv!vyc4s_pc!sh`9mem!#Gl^!v-+_log!zNA4BvWf!$$Q9x01!#iJ79False_!#yN[!xe,:!$i?$_su!#ej<8lt!#ftA8BoolSpec00!#[CS!#^wj<!snj4!#m\;tra!|-b6sr_get!txj;C3!yo%7tactics<f_equal_help".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_1.
Import DHuA6a_1.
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
Local Abbreviation SP := (sp - 288).
Local Abbreviation K := DHUF_FRAME6a.
Local Abbreviation FR := DHUF_FR6a.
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
Lemma FRf : rng RNG (sp - 5008) 5008.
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
    symexF s6a_segs dhuCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
                | lazymatch goal with HB0 : 0 <= sp - 288, HB1 : sp - 288 + 288 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DHUF_FRAME6a in H.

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
  unfold DHUF_FR6a, DHUF_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DHUF_FR6a; lia | lia]|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 288, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DHUF_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L32 & L8 & L24 & L152 & L144 & L160 & L16 & L136 & L176 & L168 & L120 & L112
                      & L104 & L96 & L88 & L80 & L72 & L64 & L56);
  unfold cell in L40, L48, L32, L8, L24, L152, L144, L160, L16, L136, L176, L168, L120, L112, L104, L96, L88, L80, L72, L64, L56;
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


Local Abbreviation FRMSL := (DHuA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DHuA6a_1.SPLL S flush sp).
Local Abbreviation SPLLT := (DHuA6a_1.SPLLT S flush sp).
Local Abbreviation HREGSL := (DHuA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DHuA6a_1.fp_towerL S p zp).
Local Abbreviation FRETH := (DHuA6a_1.FRETH S sp).
Local Abbreviation FREGSH := (DHuA6a_1.FREGSH S sp).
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DHuA6a_1.FRMSL in F;
  destruct F as (F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DHuA6a_1.SPLL in K;
  destruct K as (K32 & K40 & K24 & K0 & K16 & K152 & K144 & K160 & K8 & K136 & K176 & K168 & K120 & K112
                 & K104 & K96 & K88 & K80 & K72 & K64 & K56 & K48).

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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 288) by lia; assert (HB1 : sp - 288 + 288 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DHuA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DHuA6a_1.SPLL; repeat split; frame_cells|];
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

(* the loop-head registers (HREGSL) as pins: S = var 32, SP = var 33 *)
Definition TPINSH : list (Z * expr) :=
  [(8, EAdd (EVar 32%nat) (ELit 212)); (9, EAdd (EShr (EAdd (EVar 32%nat) (ELit 96)) 3) (ELit 2147450880));
   (22, ELit 2147450880); (19, EAdd (EVar 32%nat) (ELit 160));
   (18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (21, EAdd (EVar 32%nat) (ELit 172));
   (23, EAdd (EVar 32%nat) (ELit 152)); (20, EAdd (EVar 32%nat) (ELit 96)); (24, EAdd (EVar 32%nat) (ELit 5888));
   (25, EAdd (EVar 32%nat) (ELit 180)); (26, EAdd (EVar 32%nat) (ELit 5900)); (27, EVar 32%nat);
   (28, EAdd (EVar 32%nat) (ELit 5904)); (15, EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880));
   (2, EVar 33%nat)].

(** * f + 0x580: the tail's entry *)
Definition tl_pcH : word :=
  if flush =? 0 then ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word)
  else if flush =? 4 then ((waddr! (AddrA.f_deflate_huff + 0x5a4)) : word)
  else ((waddr! (AddrA.f_deflate_huff + 0x5e0)) : word).
Definition tl_stH (X : deflate_state) : deflate_state := if flush =? 0 then X else set_insert X 0.

Lemma tl_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x578)) : word) m s6a_rom)
           (mkst R tl_pcH M s6a_rom)
    /\ DI m1 M (tl_stH X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 288 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ (flush = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q15 & Q2).
  Local Ltac tl_keep HDI HAF :=
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      di_fwd HDI M (@nil DeflSlow6_1_free.skind); af_fwd_rec HAF M;
      exists R, M; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
      split; [intros a0 w0 v0 Hkc _ _; exact Hkc|];
      split; [unfold DHuA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
      split; [intros _; reg1 HR Hfr | fr_weak Hfr]
    end.
  Local Ltac tl_ins HDI HAF :=
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      di_fwd HDI M [KInsert]; af_fwd_rec HAF M;
      exists R, M; split; [exact Hms|];
      split; [eq_DI; reflexivity|];
      split; [the_AF|];
      split; [intros a0 w0 v0 Hkc Ha1 Ha2;
              repeat (apply cell_write_other;
                      [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                      | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
              exact Hkc |];
      split; [unfold DHuA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
      split; [intros ?; exfalso; lia | fr_weak Hfr]
    end.
  unfold tl_pcH, tl_stH. destruct (Z.eqb_spec flush 0) as [F0|F0]; [|destruct (Z.eqb_spec flush 4) as [F4|F4]].
  - run_gen TPINSH 20%nat [true] [RVal (EVar 34%nat)] ([] : bounds) ([] : list Z).
    all: try solve [spill_rd].
    all: try solve [region_sep].
    all: try solve [bcond_close].
    tl_keep HDI HAF.
  - run_gen TPINSH 30%nat [false; false; false] [RVal (EVar 34%nat); RVal (ELit 0)] ([] : bounds) ([] : list Z).
    all: try solve [spill_rd].
    all: try solve [region_sep].
    all: try solve [bcond_close].
    tl_ins HDI HAF.
  - run_gen TPINSH 30%nat [false; false; true] [RVal (EVar 34%nat); RVal (ELit 0)] ([] : bounds) ([] : list Z).
    all: try solve [spill_rd].
    all: try solve [region_sep].
    all: try solve [bcond_close].
    tl_ins HDI HAF.
Qed.

(* FLUSH_BLOCK's block_start / strstart facts (the loop flush's, DHuA6a_4.fb_blkH) *)

Local Ltac fb_finT :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
  end.

(** * f + 0x5ac: FLUSH_BLOCK(s, 1)'s arguments, to the _tr_flush_block call (ret f + 0x658) *)
Lemma fb1_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x5a4)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
    /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 1
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_huff + 0x650)) : word)
    /\ getr R 8 = zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hstr Hbs. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q15 & Q2).
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152; pose proof (ds6a_window _ _ _ _ Hsc) as C96;
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172;
  let Hsx := fresh "Hsx" in let Hw32 := fresh "Hw32" in let Hbsu := fresh "Hbsu" in
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start X) ltac:(lia)) as (Hsx & Hw32 & Hbsu);
  pose proof (DeflSlow6_6_free.len_fact (ds_strstart X) (ds_block_start X)) as Hlen;
  pose proof (DeflSlow6_6_free.wrap32_range' (ds_block_start X)) as Hw32r;
  let HwL := fresh "HwL" in
  assert (HwL : Z.land (ds_block_start X mod 2 ^ 64) 4294967295 = wrap32 (ds_block_start X))
    by (rewrite <- Hw32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity);
  let RD152 := fresh "RD152" in
  assert (RD152 : exists bs, rdn s6a_segs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at s6a_segs m (S + 152) 8 _ _ C152 eq_refl);
  unfold cell in C96, C172.
  unfold DeflSlow6_6_free.fb_bufp, DeflSlow6_6_free.fb_len.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
  - run_gen TPINSH 30%nat [false; true; false]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 2 ^ 64); (36%nat, 2 ^ 31)] [ds_block_start X mod 2 ^ 64; ds_strstart X].
    all: try (rewrite Hsx in *; lia).
    all: try solve [spill_rd].
    fb_finT.
  - run_gen TPINSH 40%nat [false; false; false; true]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 4294967295); RVal (ELit 0);
       RVal (EVar 37%nat)]
      [(35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31)] [ds_block_start X mod 2 ^ 64; W; ds_strstart X].
    all: try (rewrite Hsx in *; lia).
    all: try solve [spill_rd].
    fb_finT.
Qed.

(** * f + 0x5e8: sym_next == 0 ? block_done (f + 0x9a0) : FLUSH_BLOCK(s, 0)'s _tr_flush_block call (ret f + 0x810) *)
Definition tn_pcH (X : deflate_state) : word :=
  if ds_sym_next X =? 0 then ((waddr! (AddrA.f_deflate_huff + 0x9b0)) : word)
  else ((waddr! AddrA.f__tr_flush_block) : word).

Lemma tn_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> 0 <= ds_sym_next X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x5e0)) : word) m s6a_rom)
           (mkst R (tn_pcH X) m s6a_rom)
    /\ (ds_sym_next X = 0 -> HREGSL R)
    /\ (ds_sym_next X <> 0 ->
        getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
        /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 0
        /\ getr R 1 = ((waddr! (AddrA.f_deflate_huff + 0x834)) : word)
        /\ getr R 8 = zw ((S + 152) / 2 ^ 3 + 2147450880))
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_6 ()) [] "#<:ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg0089S1Ef2f1f0O<g009PS1F!s]:Q1DQ1Ef2O8g00:dS1G!sO%5flush!sI$f3O4g00<6S1H!sC%2spf6O3g00=JS1Ig00=eS1Jg00>AS1Kg00>_S1Lf4O1O2g00@;S1MQ!s7%g00@WS1Ng00A4S1O!vb/PQ1OQ11!s%-!s?&QO1S1RO1S1SO1S1TO2S1UO2O2Q1IQ!tG$ARS1VQ1NQ!sk&2Q!sQ%WO1S1XO2S1YO1S1Zg00AoS1[f5O1O2Q1MQ!s2%Q1Y!sv,Q!u:$CNS1\f6!sN+!s2$Q!tF%f6Q!w\H!v}&9f8f7O<Q!vJ$DjS1]g00EkS1^!t{'!s%/1!s+1!s//!s5+2!v=/_O1S1`O1S1aO1!s$,S1b!s,%c!s</!s9%d!tG:1Q!sT7e!tu=!s/%b!sZ3!s^%fg00G?!v:=O6S1g!v_1g00HPS1hg00HmS1i!sV$O1!tO$!|r$jO2S1kf9f8O;!vo%JLS1l!wSM:f9g00K]S1mf8!zO$M7S1n!s2&NOS1o!s2&OgS1pf8O1O?!t8%Q?S1qg00QYS1rg00R7S1sf8O1Q1s!tw&O3!yZ$qQ!sG$SQS1t!sG%t!sG-qQ1rQ1i!s?%!uY'O3O2O2!|?$TnS1uQ1>!s%$Ig00UHS1vQ1^p,3RNGg00VPS1wp,2fxf=g00WQS1xQ1<!wn-1!xD11!x'7!sA+!vx$yO1S1z!x$%{!s,%|O1S1}!xK7O1S1~g00X4S20O3S21f;g00XPS22O5Q!tk'0g00YcS23f:O1f;Q22O5O4!vA+Q1\f:O1Q1KO3S24Q!#3h-1O3S25!#5j$!u|%[@S26Q24O1!sg'=g00[YS27f1Q1xQ15!uw'4O1S28O1Q!tk%9!vu$\ZS2:p,1SO!t&$;!sl+Q!sg21!sg&<!sg+=O2S2>Q2:g00]^S2?p,1pf;O2!x`/!sn4`!sf+@O2S2A!sf%^nS2Bf;!vd$3!tR?_O1S2C!sj+DO2Q2:Q1K!s^@3!sV+EO2Q!y+3!x~5!s2%!xR;2F!ss&G!zv&!t>48O1S2H!sL&I!tq$g00`=S2Jg00`ZS2KQ2Jp,1S!tU1zO1S2L!t5'MO2S2N!#7g,!#54'2OO2S2PO2S2Q!#456!s%A1!s%CSO1S2R!ur9S!s=7!sE,T!s,%UO2S2VO1S2W!}y%S2X!~$%!zz'6Q15O1S2YQ1qg00a7S2Zg00aWS2[!|0$b^S2\Q2YQ2EQ!s/&I!s/'9!s/'=!s/'@!s/'Dg00c>S2]Q2YO1S2^O3!s$,S2_!{[$c^S2`O3S2a!x-,2f1O2S2bQ27f?f1O2O3!tz%i201rpB1120!u9%i211RpB0121O2f0Q1]Q1^Q1dQ1eQ1fQ!#7d2Q1kf;f:O!|i%!#7;M=f<Q1mf;O1Q1n!s,%o!s,%p!|8$?!#39,s!s?%!#6p5Q1t!sB%!#6k6;!#6k6!tvS>f=Q1mf<!tv%!s,$o!s,%pf<!tv4<!tv><!tv;<!tv5Q!#8\,Q!#8W,!#6e'AQ21f?Q!#6y0Q23f>O!s>'!#6t1>!#6t'cQ!#6d,Q26Q2c!#6_$!#5w/>Q2:Q!#5M%?!#5M3A!sD$Bf?!|&$3Q!{h22YQ!z=,!z4$C!z4/!z//!z&/!w^N@f?Q1m!uL%n!s,%o!s,%pf>!w^4?!w^>?!w^;?!w^7!s{-@!s{>@!s{;@!s{3!xYDEQ21fC!xY6BO!s>'!xY2B!xY+d!xY4d!xYBC!xY<C!xYKG!xYG!vc'B!vc>C!vc;C!vc5!s]-D!s];D!s]1!w@DIQ21fG!w@6FO!s>'!w@2F!w@+e!w@4e!w@BG!w@<G!w@KK!w@Mt!tz%!vE7G!vE1g00d>!#8SCIfHf=!#L`&eCS2f!sY/fI!sR'fHO8!sK%fNS2gQ1^!sB%fH!vi$g00gXS2hfH!vL$g00hoS2i!sM'p!sM,j8S2j!tY+fI!vX$g00k?S2k!sz%g00lCS2l!vs%2kfIg00mKS2mp,1pO1Q1kO3!v\$6!ut$A!sr&0O1g00nXS2nQ1@O1S2oO3O1S2p!sP+!w1$1Q!s?%!#<9&21x!w;$!w9$!s$,!tK$!v,1J!v,+I!v,$Q!v$%!s=$fI!yk%2hfI!yI&i!sC'p!sC+!uq-J!uV+!#BT$!ug-JQ!ub5!u;-L!u;4!u65!|4DNQ21fL!|46KO!s>'!|42K!|4+q!|44q!|4BL!|4<L!|4KP!|4F!wv2L!wv+K!wv/M!wv$L!wv+L!wv/M!t~&!wv4M!we+M!wv3M!wvAO!wvH!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!ybDRQ21fP!yb6OO!s>'!yb2O!yb+r!yb4r!ybBP!yb<P!ybKT!ybG!wT$P!wT$O!wT+P!wT/Q!t^&!wT4Q!wC+Q!wT3Q!wTAS!wTF!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!y'DVQ21fT!y'6SO!s>'!y'2S!y'+s!y'4s!y'BT!y'<T!y'KX!y'Gh!tt%!w?'U!tK&!w?4U!w-+U!w?3U!w?AW!w?D!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!xbDZQ21fX!xb6WO!s>'!xb2W!xb+t!xb4t!xbBX!xb<X!xbK\!xbG!w3$X!tA$W!w35Y!vz+Y!w33Y!w3A[!w3B!t61Z!s}+Z!t63Z!t6A\!t6>!xAD^Q21f\!xA6[O!s>'!xA2[!xA+u!xA4u!xAB\!xA<\!xAK`!xAG!vv-\!ve+]!vv3]!vvA_!vv@!sh$^!sy3^!syA`!sy<!woDbQ21f`!wo6_O!s>'!wo2_!wo+v!wo4v!woB`!wo<`!woKd!woGkf`!va3a!vaAc!va>!sf$b!sfAd!sf:!wGDfQ21fd!wG6cO!s>'!wG2c!wG+w!wG4w!wGBd!wG<d!wGKh!wGId!vNAg!vN:fV!#[`OgffQ1mfeO1Q1n!s,%o!s,%pfe!#r9+o:S2xQ1^fgg010=S2y!ti'!#jr$g011ES2zg011dS2{!s8$2CS2|!w:$mff!#{3$13US2}!s:/O7!w6$!t'+4gS2~!t''PQ2z!s%$!#q#$30Q!sw&n!sc%Q!sr&n!sr95mS31!sr,!se,o!se1o!se-g0173S32!sj'8>S33!sj%!v`&1SQ1p!sX$6!sV%9DS34!sV$!sH$!sD'4!sD%:MS35!sA23!sA%;iS36!wrMhfg!sg'<g01=>S37!sK$!vk&!u~&!uF&!sQ'5!ys%O!#9nHkQ21fi!|\6hO!s>'!|\2h!|\'38!|\338!|\Bi!|\<i!|\Km!|\G!y$$iQ!zt3!yq'!y,'mfh!y,/!s5&!yl/jQ!z[/!zN/i!zN1i!s`5!zI;!s`0o!s`/!zD%jQ!z?8i!z?&Q!z:%j!yw+i!z:&Q35!s<2!w/$!z0Okfj!sb'<Q!z'-i!z'%!s,$!u$$!sL'!z'2!us'k!vU<j!vU1j!vU3k!vU<!s`0o!s`/!vU%k!vU9j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!}XNoQ21fm!}X6lO!s>'!}X2l!}X+9!}X49!}XBm!}X<m!}XKq!}XLm!y=<l!y=1l!y=3n!y=<m!y=1m!y=3n!y=9m!y=1n!y#+m!y=-!s<1!y=Tofn!sb'!y=0m!y=%!s,$!u$$!sL'5!|j7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!|-LsQ21fq!|-6pO!s>'!|-2p!|-+:!|-4:!|-Bq!|-<q!|-Ku!|-Lq!xY<p!xY1p!xY3r!xY9q!xY1r!xC+q!xY-!s<1!xYTsfr!sb'!xY0q!xY%!s,$o!s,%!sL%!xY-!u5's!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$o!s,%!sL%5!zfJwQ21fu!zf6tO!s>'!zf2t!zf+;!zf4;!zfBu!zf<u!zfKy!zfF!wu%u!wu9t!wu1v!w_+u!wu-!s<1!wuTwfv!sb'!wu0u!wu%!s,$o!s,%!sL%5!z&-!te$w!tO+v!te-!s<1!teTxfw!sb'!te0v!te%!s,$o!s,%!sL%5!yZH{Q21fy!yZ6xO!s>'!yZ2x!yZ+<!yZ4<!yZBy!yZ<y!yZK}!yZG!wM$y!w7+x!wM-z!s<+y!wMW{fz!sb'!wM0y!wM%!s,$o!s,%!sL%5!y2+5f{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$o!s,%!sL%5!xoEp+01@Q21f}!xr6|O!s>'!xr2|!xr+=!xr4=!xrB}!xr<}!xrJp+01B!xuG5f}!w8+|!w8V!v;$f~Q!u+$!w;2}!w;%!s,$o!s,%!sL%5!x]&!t5QA!wO%1pf~!t83~!t8%!s,$o!s,%!sL%5!xKGDQ21!vO$!xN5!tF$O!sD-!xT1!sE&!xW&>!xW4>!xWA!s}$!xZ;!sC%!x]MF!x]G!w8QC!un%!tw%A!w;$1Ig01>PS3?!sG$!uV$!sz&!s6+Q2jg01?gS3@!t1@!t#&BO1O8!wN$!si%!v&$2k!s3$g01A9S3A!s\'O2S3BQ1DO!#`92p+01E!#n2@!yF,!ty+n!s0+o!s0+p!s0&!yRIH!yR&F!yR9EO!sD-!yR5E!yR+C!yR4C!yREF!yR?F!yRNJ!yRC!s@%f0Q!xf%E!xf2F!xf'Q!xaIE!xa'G!sd%!xa-FQ!xO=H!#s[B!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#p5>!z/1G!z/+G!z/+G!z/+G!z/KL!z/&J!z/9IO!sD-!z/5I!z/+D!z/4D!z/EJ!z/?J!z/NN!z/K!x@,I!x@RI!x@'K!tk%!x@-J!x@>L!#uOB!tNKJ!tN'L!tS$!tN/K!tN>M!#rA<!yf1K!yf+K!yf+K!yf+K!yfKP!yf&N!yf9MO!sD-!yf5M!yf+E!yf4E!yfEN!yf?N!yfNR!#4oK!x-LL!x-'N!u_%!x--N!x->P!#wIAp+01O!sf>Q!#wI:!xl1O!xl+O!xl+O!xl+O!xlKT!xl&R!xl9QO!sD-!xl5Q!xl+F!xl4F!xlER!xl?R!xlNV!xlM!wF$Q!wF>T!wFIR!wF+R!wF+R!wF+RO1O5g01AV!#BNB!$tS'ra!#B[-,2HHO<!v8$!$r+$D!sD$O2Q1J!sN&!$bE&2RO1S3GO2S3HO2S3IO2S3J!sa-Kp,1SO2S3KQ1J!$cN7!$qg32<O1S3LO1S3M!wN$!s$-S3NO2S3OQ!t=%PO2S3Q!t='MQ1K!#r`'O2S3R!tB%!#rt,h!u-$s!uv$!sJ%SO2!ss&TO2S3U!u2/!#h{'!uq$!sp$!#i4&!s^+O2S3V!s[0!#`P&!s[+!#`a+!tM%t!tM-W!sm-X!tJ1m!tJ3!s7&Q1k!s[-Y!tJ13!tJ3!s7&!w:4QO1S3ZO1S3[O1S3\!v|%]!t$-^!t$/g01C1S3_!yU$!t-/!s8'Q2Jg01D7S3`g01DWS3aQ1rg01E7Q!z4$!uh$!uj$bO1S3cg01FR!sA/S3dO2S3eO2S3f!tT+g!tQ/GoS3h!tQ-M!tQ$!s8'!#d[$g01I4!tA3iO2S3j!s{+kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3r!#P5%JQ3r!#4{FY!#4{%W!#4{8VO!sD-!#4{4V!#4{'!$B@33s!#4{DW!#4{>W!#4{M[!#O-F!v1%IQ3QQ3q!v:G]!v:&[!v:9ZO!sD-!v:5Z!v:+!$?p33t!v:E[!v:?[!v:N_!v:G!v1%IQ3UQ3p!v:Ga!v:&_!v:9^O!sD-!v:5^!v:+!$=i33u!v:E_!v:?_!v:Nc!v:G!v1%IQ3VQ3o!v:Ge!v:&c!v:9bO!sD-!v:5b!v:+!$<433v!v:Ec!v:?c!v:Ng!v:G!v1%IQ3XQ3n!v:Gi!v:&g!v:9fO!sD-!v:5f!v:+!$;#33w!v:Eg!v:?g!v:Nk!v:G!v1%IQ3YQ3m!v:Gm!v:&k!v:9jO!sD-!v:5j!v:+x!v:4x!v:Ek!v:?k!v:No!v:G!v1%IQ3^Q3l!v:F21!v:&o!v:9nO!sD-!v:5n!v:+y!v:4y!v:Eo!v:?o!v:M23!v:G!v1%IQ3gQ3k!v:G5!v:%23!v:822O!sD-!v:422!v:+z!v:4z!v:D23!v:>23!v:N7!v:GgQ3kg01JM!#JBdJQ1KQ1E!#DA$1EQ1DO2O2g01Ka!t'i!sN'O2S3{Q1J!s6'Q1O!%3-$3|O2S3}!tC$M9!tC]A!tC'g01NOS3~Q3B!#Ld611Q3LO1S40O1S41O2S42O2S43!tP$Ob!tPU!#M#7{O!#Lj044!tv0g01Q>S45Q!#hp&44O2S46!s-&7Q1IQ45p,1Sg01ROS48O2S49!s=%!#M&+3SO2S4:!s='!#LO-S4;!s=&!#L1'3WO2S4<!sT'!#KY-S4=!sT'!#K;%g01SSS4>O2S4?!s?$!#JL'3eO2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!#HQ$47Q4F!}uG=!}u&;!}u9:O!sD-!}u5!%;M'4G!}u34G!}uE;!}u?;!}uN?!}uF!v1&IQ49Q4E!v:GA!v:&?!v:9>O!sD-!v:5!%-k'4H!v:4H!v:E?!v:??!v:N!%-tF!v1&IQ4:Q4D!v:GE!v:&C!v:9BO!sD-!v:5!%+L'4I!v:4I!v:EC!v:?C!v:N!%+UF!v1&IQ4;Q4C!v:GI!v:&G!v:9FO!sD-!v:5!%'F'4J!v:4J!v:EG!v:?G!v:N!%'OF!v1&IQ4<Q4B!v:GM!v:&K!v:9JO!sD-!v:5J!v:+K!v:4K!v:EK!v:?K!v:NO!v:G!v1%IQ4=Q4A!v:GQ!v:&O!v:9NO!sD-!v:5N!v:+L!v:4L!v:EO!v:?O!v:NS!v:G!v1%IQ4?Q4@!v:GU!v:&S!v:9RO!sD-!v:5R!v:+M!v:4M!v:ES!v:?S!v:NW!v:G?Q4@!u'$Q!%^@<!#@e$+02U!%49%1T[S4Np+02V!uF$g01V2S4OQ1^!s;$p,1SQ48!v9%!s=,!#@a/!sB4~!sB=!#@k-!s^4!#@p,!s^4!#e2&4>!wm&r!s%$!#dD,f1O2S4P!#d[$!%Im%4QQ3fO2S4R!#i%$f2O2S4Sg01W?S4T!t,&[f4f3O4!v}%S4U!w-+000i234len'!w<$3i242P!s2%4!vL%XKS4V!tu,!$-?&EO2S4WQ3A!w9%O2S4XO!sY&Y[S4Y!w9,!uA-h!uA0ZQ1JQ4QQ3jO2S4[Q!tg1!t_%!tY/[7S4\!we5!z>$!s?+!w&-!s?0!#D]/3!#lO%3iO2S4]!sK&W!#f},3i!zM'!zG%!s$7!}VGZ!}V&X!}V9WO!sD-!}V5!$|#'4^!}V4^!}VEX!}V?X!}VN!$|0F!|t%X!td%!{@+Y!|o9Y!|o>Y!|o>Y!|o>Y!|o>Y!|o;4PQ4RQ4SQ!|;+^!|;1_!zR>Q!|$+YQ4WQ!{h&Q!{c%Y!{c/4ZQ4[Q!ssB\!v853!s?0!{B9Y!{B3!{7+Z!{7T!vQ-Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$1`!x$HZ!x$5Z!x$6`!x$EZ!x$;Z!x$;Z!x$<[!x$P!#47F^!#47%\!#478[O!sD-!#474!%'u'4a!#473a!#47D\!#47>\!#47M!%'~F!yQ+\!{$9]!{$>]!{$>]!{$>]!{$>]!{$Mb!{$1b!{$H]!{$5]!{$6b!{$E]!{$;]!{$;]!{$<^!{$R!vO-^!wg>^!wg>^!wg>^!wg>^!wgMc!wg1c!wgH^!wg5^!wg6c!wgE^!wg;^!wg;^!wg<_!wgN!#3gFb!#3g%`!#3g8_O!sD-!#3g4!%3m'4!%]n34d!#3gD`!#3g>`!#3gMd!#3gN`!zg>a!zg>a!zg>a!zg>a!zgMf!zg1e!zgHa!zg5a!zg6e!zgEa!zg;a!zg;a!zg<b!zgP!vM-b!wI>b!wI>b!wI>b!wIMg!wI1f!wIHb!wI5b!wI6f!wIEb!wI;b!wI;b!wI<c!wIL!#30Ff!#30%d!#308cO!sD-!#304!%;V'4g!#303g!#30Dd!#30>d!#30Mh!#30Nd!zI>e!zI>e!zI>e!zIMj!zI1h!zIHe!zI5e!zI6h!zIEe!zI;e!zI;e!zI<f!zIN!vK-f!w'>f!w'>f!w'Mk!w'1i!w'Hf!w'5f!w'6i!w'Ef!w';f!w';f!w'<g!w'J!~LGj!~L&h!~L9gO!sD-!~L5g!~L+j!~L4j!~LEh!~L?h!~LNl!~LOh!z'>i!z'>i!z'Mn!z'1k!z'Hi!z'5i!z'6k!z'Ei!z';i!z';i!z'<j!z'L!vI-j!ve>j!veMo!ve1l!veHj!ve5j!ve6l!veEj!ve;j!ve;j!ve<k!veH!}hGn!}h&l!}h9kO!sD-!}h5k!}h+m!}h4m!}hEl!}h?l!}hM30!}hOl!ye>m!yeL32!ye1n!yeHm!ye5m!ye6n!yeEm!ye;m!ye;m!ye<n!yeJ!vG-n!vGM3!vG1o!vGHn!vG5n!vG6o!vGEn!vG;n!vG;n!vG<o!vGF!}+F32!}+%30!}+9oO!sD-!}+5o!}++p!}+4p!}+D30!}+>30!}+N4!}+N30!yGM6!yG1q!yGG31!yG431!yG6q!yGD31!yG:31!yG:31!yG;32!yGFg01\K!#3[&g01]eg01^@!s8'!}/$g01_R!s83``!s\-aeQ2\g01c;S4rg01d?g01eCQ1<g01eiO2O1Q2]Q4rO1O3!vD$g01g6!sw%1g01hO!s2&!td%fIO3!uZ$g01igS4s!t:-jiS4t!%^?&!s%-30O1S4uO1S4vO1S4wO1S4xO1S4yO1S4zg01l9S4{O5Q!sv,Q4{Q!sA$mIS4|!%/M&!sF+3Q4tQ4zQ!s\13!s\%Q4|O!$laF37!}#&5!}#834O!sD-!}#434!}#+}!}#4}!}#E5!}#?5!}#N9!}#G!vA'5!vW86!vW-!vg%!&a05!vP$!|X&!s_'8Q2J!#~Q+!&NM4!xP$~O1O1S50O1S5!$Dj$52O2S53!sX,28O1S54O1S55O1O2S56Q4z!$H9'5!tC5!sd/1`O1S57O1S5!sn$9O2S5:Q4z!&PJ&!s%O!&ON@!s$%S5;!tb>:O1S5<O2S5=!tR'QO1S5>!sZ:2HO2S5?Q4zQ2O!s~=!uW%@O2S5AQ4zQ!sv=MO2S5B!sv$JQ!&Sw555O1S5C!u@%DO2S5EQ2PO2S5FQ2UO2S5G!tU>1!wg%H!t-=!s%2!$pG$S5IO1S5J!vd/KO2S5L!tJ&M!tJ&N!tJ:!tx%O!tE>!x-$!t01!t$$Q!t0&R!t0&S!x'>9O1S5TO2S5U!w'@1!&Y;1!z7$VO1S5!$iX$!vB$X!t{$U!siG2!$sp$5YO1S5ZO1S5[!sl'\!ui%!$t[95IO!zX0]O2S5^!u+I!},%_!sc,`O2S5a!w%@5Y!sU,bO2S5c!v|&d!v|&e!tJGRO1S5fO1S5g!u]'h!~P$1!wc;3!uO$i!tj$N!t1F2CO1S5j!wS,k!uMA!u|-lO2S5m!uM&n!uM&o!tB@5!&qq$5pO2S5q!ww-!s8%r!|^>[!tm%s!tm,5r!tJ&t!tJ&u!se>C!se%v!zl$c!sO>0!sO%w!sO$Q!uD>;O1S5xO2S5y!sR$E!#8y-!sO-3\!sx%z!z^81Q!wC+1S5{O2S5|!%k60!s$=!#=SF<!#=S%:!#=S89O!sD-!#=S49!#=S&5!#=S35!#=SE:!#=S>:!uk$!#=SH>!#=SN:Q!#;]>;Q!#;:$!#::3;Q!#:#$!#4z3;Q!#9l9;Q!#9Y9;Q!#9N$!#8o3;Q!#8_$!#7d3;Q!#7Y$!#6s3;Q!#6`9;Q!#669;Q!#5a$!#543;Q!#4b$!#4%3;Q!#3\:;Q!#3Q9;Q!#3/$!~N4;Q!~6%!~&4;Q!}r%!}\4;Q!}L:;Q!}<:;Q!}%7;Q!|q%!|NO!s{-<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-<<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-8<!y-R!#6TF@!#6T%>!#6T8=O!sD-!#6T4=!#6T'~!#6T3~!#6TD>!#6T>>!#6TMB!#6TN>!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-<?!|-;?!|-;?!|-;?!|-;?!|-;?!|-;?!|-8?!|-T!sy-@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk<@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk8@!xkP!#5qF!%cb%3!%cb83!%cb$3!%cb93!%cb'60!#5q260!#5qD!%cb>3!%cbM3F!#5qNB!{k;C!{k;C!{k;C!{k;C!{k;C!{k;C!{k;C!{k;C!{k;C!{k;C!{k<C!{k;C!{k;C!{k;C!{k;C!{k;C!{k;C!{k8C!{kR!sw-D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP<D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP8D!xPN!#5;F!%kK%3!%kK83!%kK$3!%kK93!%kK'61!#5;31!#5;D!%kK>3!%kKM3J!#5;NF!{P;G!{P;G!{P;G!{P;G!{P;G!{P;G!{P;G!{P;G!{P;G!{P<G!{P;G!{P;G!{P;G!{P;G!{P;G!{P;G!{P8G!{PP!su-H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x5<H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x58H!x5L!#4]F!%qy%3!%qy83!%qy$3!%qy93!%qy'62!#4]32!#4]D!%qy>3!%qyM3N!#4]NJ!{5;K!{5;K!{5;K!{5;K!{5;K!{5;K!{5;K!{5;K!{5<K!{5;K!{5;K!{5;K!{5;K!{5;K!{5;K!{58K!{5N!ss-L!wr;L!wr;L!wr;L!wr;L!wr;L!wr;L!wr;L!wr<L!wr;L!wr;L!wr;L!wr;L!wr;L!wr;L!wr8L!wrJ!#4#F!%x:%3!%x:83!%x:$3!%x:93!%x:'63!#4#33!#4#D!%x:>3!%x:M3R!#4#NN!zr;O!zr;O!zr;O!zr;O!zr;O!zr;O!zr;O!zr<O!zr;O!zr;O!zr;O!zr;O!zr;O!zr;O!zr8O!zrL!sq-P!wW;P!wW;P!wW;P!wW;P!wW;P!wW;P!wW<P!wW;P!wW;P!wW;P!wW;P!wW;P!wW;P!wW8P!wWH!#3IF!%~o%3!%~o83!%~o$3!%~o93!%~o'64!#3I34!#3ID!%~o>3!%~oM3V!#3INR!zW;S!zW;S!zW;S!zW;S!zW;S!zW;S!zW<S!zW;S!zW;S!zW;S!zW;S!zW;S!zW;S!zW8S!zWJ!so-T!w<;T!w<;T!w<;T!w<;T!w<;T!w<<T!w<;T!w<;T!w<;T!w<;T!w<;T!w<;T!w<8T!w<F!~kGX!~k&V!~k9UO!sD-!~k5U!~k+5!~k45!~kEV!~k?V!~kNZ!~kOV!z<;W!z<;W!z<;W!z<;W!z<;W!z<<W!z<;W!z<;W!z<;W!z<;W!z<;W!z<;W!z<8W!z<H!sm-X!vy;X!vy;X!vy;X!vy;X!vy<X!vy;X!vy;X!vy;X!vy;X!vy;X!vy;X!vy8X!vyD!~5G\!~5&Z!~59YO!sD-!~55Y!~5+6!~546!~5EZ!~5?Z!~5N^!~5OZ!yy;[!yy;[!yy;[!yy;[!yy<[!yy;[!yy;[!yy;[!yy;[!yy;[!yy;[!yy8[!yyF!sk-\!v^;\!v^;\!v^;\!v^<\!v^;\!v^;\!v^;\!v^;\!v^;\!v^;\!v^8\!v^B!}WG`!}W&^!}W9]O!sD-!}W5]!}W+7!}W47!}WE^!}W?^!}WNb!}WO^!y^;_!y^;_!y^;_!y^<_!y^;_!y^;_!y^;_!y^;_!y^;_!y^;_!y^8_!y^D!si-`!vC;`!vC;`!vC<`!vC;`!vC;`!vC;`!vC;`!vC;`!vC;`!vC8`!vC@!|yGd!|y&b!|y9aO!sD-!|y5a!|y+!'Am368!|yEb!|y?b!|yNf!|yOb!yC;c!yC;c!yC<c!yC;c!yC;c!yC;c!yC;c!yC;c!yC;c!yC8c!yCB!sg-d!v$;d!v$<d!v$;d!v$;d!v$;d!v$;d!v$;d!v$;d!v$8d!v$>!|CGh!|C&f!|C9eO!sD-!|C5e!|C+!'@X369!|CEf!|C?f!|CNj!|COf!y$;g!y$<g!y$;g!y$;g!y$;g!y$;g!y$;g!y$;g!y$8g!y$@!se-h!ue<h!ue;h!ue;h!ue;h!ue;h!ue;h!ue;h!ue8h!ue<!{eGl!{e&j!{e9iO!sD-!{e5i!{e+!'@736:!{eEj!{e?j!{eNn!{eOj!xe<k!xe;k!xe;k!xe;k!xe;k!xe;k!xe;k!xe8k!xe>!sc-l!uI;l!uI;l!uI;l!uI;l!uI;l!uI;l!uI8l!uI:!{-F40!{-&n!{-9mO!sD-!{-5m!{-+!'@W36;!{-En!{-?n!{-M42!{-On!xI;o!xI;o!xI;o!xI;o!xI;o!xI;o!xI8o!xI<!sa,40!u-:40!u-:40!u-:40!u-:40!u-:40!u-740!u-8!zOG4!zO%42!zO841O!sD-!zO441!zO+!'AL36<!zOD42!zO>42!zON6!zON42!x-;3!x-;3!x-;3!x-;3!x-;3!x-83!x-:!s_-4!tk;4!tk;4!tk;4!tk;4!tk84!tk6!yqG8!yq&6!yq95O!sD-!yq55!yq+!'BK36=!yqE6!yq?6!yqN:!yqO6!wk;7!wk;7!wk;7!wk;7!wk87!wk8!s]-8!tP;8!tP;8!tP;8!tP88!tP4!y;G!$|l%4!$|l84!$|l$4!$|l94!$|l'6!'C/36!'C/D4!$|l>4!$|lM4!$|lN4:!wP;!$x6:4!$x6:4!$x674!$x64!s[0!$s=:4!$s=:4!$s=74!$s=2!x]G!$ru%4!$ru84!$ru$4!$ru94!$ru'6?!x]4?!x]E!$ru>4!$ruM4!$ruN4>!w5;!$nD:4!$nD74!$nD2!sY0!$iK:4!$iK74!$iK0!x#G!$i'%4!$i'84!$i'$4!$i'94!$i'+@!x#4@!x#E!$i'>4!$i'M4!$i'N4B!vr;!$dR74!$dR0!sW0!$_Y74!$_Y-!wIG!$_9%4!$_984!$_9$4!$_994!$_9+A!wI4A!wIE!$_9>4!$_9M4!$_9N4F!vW8!$Z`-g01nUp!&MZ%g01ohp!&h5R!&gg'HO<O!+\P%g021<S6Bp,1S!%G>$6C!v]$g021\!sp&3HW!&ec%1J!%?<0!&c`$1S6DO1S6E!'5r-!sR$!s5'Q!%F%76D!se%O1S6!vy$S6GO1O2S6HO2g022k!tO;3O!+^S-!,+O$!,$:+NQ1PQ5TO2S6IO2!sq$4:!sq8KQ3d!se%3d!s^'<O2S6J!s^&5H!w,^Q2{!++p+0g026_S6Kg027;S6Lg027fS6M!sL-!u@&K!uZ'O2S6Ng028>S6Og028cS6PQ1rQ6MQ3`Q1Mg029BS6QQ2{Q1Kg029dS6R!{s$KO2S6S!tN+!vT'!sD&!t-,TO<Q2]g02:>S6UO1g02:jS6VQ!s3&;JS6WQ1r!s3%hS6X!s3'<FS6Yg02<jS6Z!s;'=US6[g02>4S6\Q6\g02>TS6]g02?4S6^!z2%?_S6_!tu,`g02@BS6aQ!s<&!tm,bO4g02@iS6cO7g02AIQ!t;&Q6]O2S6dg02Akf0f2Q6RQ2Zg02B]S6eO2S6fQ1q!s9%C=f0f2O2Q6eO3dg02Ci!tM%f1O3O4S6gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q6Nf0i287__arith!s<$8O4i297liafas!sO%9Q20Q6KQ6LQ6M!x|,zQ4zO1S6h!xa&!{:'O!%Tq$6iO2S6jQ6OQ!x_1Q6Q!xA5TQ6hQ6i!xJ&6iO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q6Y!vg,[Q!wr$Q6]Q!wh$Q6bQ!wS+!sv$4Q6cO7Q6dQ6g!v@%!v4%!v''jf0!ux'!um%O@g02DHg02EOS6kg02EkS6l!w;$rO2S6mQ2{g02FKQ44!|f%2sp!|k1O6S6ng02G^S6o!s`%!|'$KO4S6pO4Q6kQ6m!v-+6nQ6pO4O2!#9;$!,-K,p+04O!#7{/7p+04PQ!,%h%Q5|O1S6q!sI7!,&I$6i!,&A$6r!sW&uO1S6s!sW=1OQ5YO1S6t!s_&u!s_%2UO1S6v!s_@1!y1$w!s_&x!t@&EO1S6y!s_@4~O1S6z!s_&{!s_&oO1S6|!tyA_O1S6}!s_&~!s_&mO1S70!s_@3LO1S7!,-q%72!uZ&NO1S73!t@A4O1S74!s_&5!t@&rO1S76!s_=5@!sW&7!sW&!tM$8!vlAaO1S79!s_&:!s_&cO1S7;!tqAjO1S7<!s_&=!s_&QO1S7>!t@A1!%Rk$7?O1S7!u%'A!sg$p,!,4n$!vr?[O1S7B!s]&C!tF&^O1S7D!tFARO1S7E!s_&F!s_&eO1S7!,2^-!s\0P!sT&H!sT&3O1S7I!,&~&!s$7!#CIFR!#CI%P!#CI8OO!sD-!#CI4!+gl'7!&s>37!&s>D4P!#CI>P!#CIM!+guF!vs/R!#3V$!#3N6SQ6rO2Q!#386SQ!~z$!~r7SQ!~\$!~T7SQ!~>$!~67SQ!}x$!}p7SQ!}Z$!}R7SQ!}<$!}47SQ!|~$!|v7SQ!|`$!|X7SQ!|B$!|:7SQ!{tBSQ!{^$!{V7SQ!{@$!{84SQ!{&$!zzC!ss1T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]CT!w]=T!w]:T!w]E!#3WFV!#3W%T!#3W8SO!sD-!#3W4!+n@'7!&|[37!&|[D4T!#3W>T!#3WMX!#3WQV!z]=W!z]=W!z]=W!z]=W!z]=W!z]=W!z]=W!z]=W!z]=W!z]=W!z]CW!z]=W!z]:W!z]G!sq1X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@CX!w@=X!w@:X!w@C!~uG!&wR%4!&wR84!&wR$4!&wR94!&wR'7!',>37!',>D4X!~u?!&wRM4\!~uRZ!z@=[!z@=[!z@=[!z@=[!z@=[!z@=[!z@=[!z@=[!z@=[!z@C[!z@=[!z@:[!z@E!so1\!v{=\!v{=\!v{=\!v{=\!v{=\!v{=\!v{=\!v{=\!v{C\!v{=\!v{:\!v{A!~;G!&uV%4!&uV84!&uV$4!&uV94!&uV'7!'5?37!'5?D4!&uV>4!&uVM4`!~;R^!y{=_!y{=_!y{=_!y{=_!y{=_!y{=_!y{=_!y{=_!y{C_!y{=_!y{:_!y{C!sm1`!v^=`!v^=`!v^=`!v^=`!v^=`!v^=`!v^=`!v^C`!v^=`!v^:`!v^?!}YG!&sH%4!&sH84!&sH$4!&sH94!&sH'7N!}Y4N!}YE!&sH>4!&sHM4d!}YRb!y^=c!y^=c!y^=c!y^=c!y^=c!y^=c!y^=c!y^Cc!y^=c!y^:c!y^A!sk1d!vA=d!vA=d!vA=d!vA=d!vA=d!vA=d!vACd!vA=d!vA:d!vA=!|wG!&q7%4!&q784!&q7$4!&q794!&q7'7O!|w4O!|wE!&q7>4!&q7M4h!|wRf!yA=g!yA=g!yA=g!yA=g!yA=g!yA=g!yACg!yA=g!yA:g!yA?!si1h!u|=h!u|=h!u|=h!u|=h!u|=h!u|Ch!u|=h!u|:h!u|;!|=G!&o$%4!&o$84!&o$$4!&o$94!&o$'7P!|=4P!|=E!&o$>4!&o$M4l!|=Rj!x|=k!x|=k!x|=k!x|=k!x|=k!x|Ck!x|=k!x|:k!x|=!sg1l!u_=l!u_=l!u_=l!u_=l!u_Cl!u_=l!u_:l!u_9!{[G!&ls%4!&ls84!&ls$4!&ls94!&ls'7Q!{[4Q!{[E!&ls>4!&lsM50!{[Rn!x_=o!x_=o!x_=o!x_=o!x_Co!x_=o!x_:o!x_;!se050!uB<50!uB<50!uB<50!uBB50!uB<50!uB950!uB7!zyF5!&jh%5!&jh84!&jh$5!&jh94!&jh'7R!zy4R!zyD50!zy>5!&jhM54!zyQ52!xB=3!xB=3!xB=3!xBC3!xB=3!xB:3!xB9!sc14!t}=4!t}=4!t}C4!t}=4!t}:4!t}5!z?G6!z?&4!z?853O!sD-!z?453!z?+S!z?4S!z?E4!z??4!z?N8!z?R6!w}=7!w}=7!w}C7!w}=7!w}:7!w}7!sa18!t`=8!t`C8!t`=8!t`:8!t`3!y]G:!y]&8!y]97O!sD-!y]57!y]+T!y]4T!y]E8!y]?8!y]N<!y]R:!w`=;!w`C;!w`=;!w`:;!w`5!s_1<!tCC<!tC=<!tC:<!tC1!x{G>!x{&<!x{9;O!sD-!x{5;!x{+U!x{4U!x{E<!x{?<!x{N@!x{R>!wCC?!wC=?!wC:?!wC3!s]1@!sx=@!sx:@!sx/!x;GB!x;&@!x;9?O!sD-!x;5?!x;+V!x;4V!x;E@!x;?@!x;ND!x;RB!vx=C!vx:C!vx1!s[1D!s[:D!s[,!wSGF!wS&D!wS9CO!sD-!wS5C!wS+W!wS4W!wSED!wS?D!wSNH!wSRF!v[:G!v[,g02H>!sR$p!$Vi&+05Ep+04i!$[`,5FQ5QQ4v!v/&E!+ky$2IU!su$!sa/Fp+04j!sa/GQ2NQ4zQ1[!sF$!sa&Jo!uH$!sa/G!#Pd$!sa-HQ5rQ4z!'0g'!s`$LDp+05I!s`/H!#PB$!s`-IQ5m!t~$L!sF$!sa&M[!tT&IO1!$S,%1r!$Qo2g02NlS7XQ1rf1O2S7YQ!$W%+OJS7Z!$Q~6g02OnS7[!$RB8!$RY=g02PRS7\!s1%Q5S7]Q1r!$W>&PO2S7^Q10Q1WO1O3S7_O2g02QXS7`g02R?S7a!sP$3O2S7b!$S>'!$Ss>7bQ6aQ7_!sS&O7Q2nQ6\O1Q!u6VQ!u1$Q!u+%!ty%2R!ty%cO2Q7`Q!tdQc!td+O8!$UU:i2:4__x1!{^$:!uu$!$_E$Zf0O2Q1Mf0!-ew1VQ3H!+,&$Q1Mf1!+jx%!|X-:f0!y2&K!~k%EO2!$V_$i2;;!$YW%_de!$Z;$;!#4X+rg02RbS7dQ5xQ6B!yw-!$`m%xO2S7eO2S7fO2!sE,!~o,rQ6BQ7fQ6J!xI$SjS7g!sN-!sP'JQ1KQ!sj%MQ7fQ7eO!#Fw1rQ!tT2JO1!sM$S7h!tI+J!tI5h!tI$Q!tD+J!tD4!$[|%7h!tD+!#6tFO!#6t%M!#6t8LO!sD-!#6t4L!#6t'i!#6t3i!#6tDM!#6t>M!#6tMQ!#6tI!wD4L!wD&!wA+L!wA4!sR+M!wp+j!wS2M!wS4j!wS&j!wS-!sz7N!sz+k!sz2N!sz4k!sz&k!u$+!xMES!xM&Q!xM9PO!sD-!xM5P!xM+l!xM4l!xMEQ!xM?Q!xMNU!xML!vz/P!vz&!vw2P!vw3!sW+Q!wS+m!w1&m!w1&g02U;!#:G%RO1!sV&R!$kc$!tz%:Q3A!sH-!s{+R!yx+O1Q2:g02VLS7n!sT1!sv-!tl%g02W]!s=&SO!'Fl&!xv%g!s>/S7o!tz&oQ!$n_'Y3!v&3T!uQ+p!sM$S7!xU%!#5s%YOS7r!sT,U!sT+sQ5;O2f0O3i2<1z!w6$<g02YmS7t!|^$!sn,f0Q6BQ7s!tV%3!sR%!$hN%7qO2Q7rQ7pg02ZKQ5<O1!ty$ZiQ7pQ5<!#>%%!$ho``Q7`!#=+%5<!$hoD!vn%5<O2S7u!$hz&!$hx%3O6!w0,!-g<$7vf3O6!#3N&r!u-$;O2Q7v!wv$[L!#@f%V!#B'/U!x{/U!#9i'1hQ2HQ3`!$la$7wO2O2S7xO2S7yf>!vT'yO2O8Q1uQ6V!-Q]$7zQ7z!|_'?Q7!sc${g02\VS7|!tO&WQ73Q4zO4g02]VS7}Q7zf0O2S7~!#E<%rg02^8S80f0!tm/V!zj'3O2i2=2bs!x3$=!wp$_5!~t&!,#?%!s:$WS81!#39/!,#\&g02`:S82!sZ2O2Q!s:+!$H8%2Q2ZQ!sl2X!sl&!#59F!$>P%5!$>P4ZQ1=f!-p>4!-|t4!s>+|!}4$!s$6S83!$dB$84!sv4!sj2!t#75Z!t#;!t,'5!t,&6n010!s#$20000!uO,!#7D4!$@['8!%pF38!%pF<Z!xl%`WS88!xe&\!wO'1KQ!,4I-!{f+!$@i$2!ti1!#8%6!#5--\!#5-'\!#5-+!#8=G!$ATD!yD1!%}x'89g02a4S8:g02aUS8;g02b]S8<!|$&[g02ccS8=p+05]g02dgS8>Q1rQ2\Q1rp,1S!s0%Q53!s9'!+m/%!s=%!t?%Z!'Sw$1!'Sw$!s$$g02eDS8?!s0$fKS8@g02gNS8AO4S8BO3S8Cg02hRS8Dg02iZS8E!'Sm5!s%Y6hO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^Q5DQ4zg02jbS8_g02kjS8`Q8_Q8EQ!sO%ag02m2S8bQ5PO1O2S8cQ2OO2S8dQ8b!$uW$8eO2S8fO4S8gQ2\Q8;Q8DQ8dQ2U!u^${O1Q8bQ1KO1O4S8!wY$!xP$n:S8iQ2`g02oB!sI'!sQ/j!su-aQ5PQ4vQ!wE+!u;%kO1S8lO1S8mO4S8n!sX'iQ6eg0304S8oQ8m!s|/pQ2]Q8;O1O3S8qO3S8rO3S8sO3S8tg030fS8u!z7'!&6e'Q5Sp+025Q!#<-$5S!#<-'Q5Sf0!#;~&S8v!#8S%5SO2S8wQ6BQ5SQ7xO2S8xg0324S8y!s9%g032WS8zQ5Q!%0~$8{Q!,CJ%rQ2H!|'&|O1S8}!t:'QQ2J!#9|%2K!s_,~O2!t8$!s6&90!}@,S91g0338S92!sF,!+SI&!s4%4!#@5+9!#OL$Q90!sB$!~P'S95g033_S96!sk,7Q1M!tv&2S98!sk$!s7$!sk%JQ90!#94%!sk'9g034FS9:!sk,;Q8|!uS&8~!ui$!sS'<g034lS9=!sS,>!sS,90Q5Q!sS,?!sd$!s=$1rQ8!#=]&a!#D{&!vv+7e!vv%9@O1S9A!#4@&!sT$bO1!v}&7eQ2K!s<-!#I1%!#<a'!s:'S9B!w0,Q92!sE2!w+&!sP%C!#F:5c!sn+DO2S9E!wA$D!s9&F!#6n'96!sV2Q1M!u@&2S9G!w@&7e!t#,d!t#+H!wR&H!wR0Q9:!sP2Q9@!z9'!up'e!t<+!w]+Q9=!sC3!s^+!tK+f!tK+I!s8,!sh+!t,+!sM,J!se0g!s>+K!x;%f0!#F|$9L!x6,6J!x6&MO!#9M%f!x''6JQ2Kf1!#H#%Q6B!s2+!yF,NQ92!s=&S9O!wn&!s4%P!wn/f!#KN$S9Q!{~&Q!sq&!so'RQ96!sK+SQ1M!th&!#PH$!s4$6Bf3!sG&T!wS&T!|#2UQ9:!sK+VQ9M!wQ+f4!#Lw$!|$/WQ9=!s>&S9X!sT,6Bf5!s<$f5!sS,YQ2K!s=&S9Z!sM&6!s6&[!w#%p!%>1'9\Q!#3s&!s;%!#3t+!sK-]O2Q6C!vn/^Q92!sG-_Q!#3[-6CO2S9!%4b$C!#3^1aQ96!s_-bQ!#3O-6C!vN%!%?o$!s\-cQ9:!s\-d!~v-]!vI0eQ9=!sO-f!sO,6Cp,1S!sP,g!sa$r!t:$rf5Q6Rg035RS9hg0368S9i!#6/&O2Q94eS9jO1S9k!u]+f0O2S9l!#^b$!sN%S9mf=Q6RQ9hQ!sf%!zR&9PeO1S9n!sc,8!yv$f8!sH&S9ofE!s`0!#41%9C!s`$p!s`,@!s`%@!sH&S9qfMQ!tk%!#`L'Kf!uu$sQ1MfH!tk+t!#N}$p-0!s%/Q1r!s%32\Q6Ug036YS9ug037ES9vQ1rg037nS9w!s1%8W!s-%98!%=I&9xg039VS9y!y~$GO2S9zO3S9{Q!sf$Q!s?%6hO2S9|!s:04zO2S9}Q!t'$Q9x!s='xO2S9~O3S:0!#CI&3:?S:1Q!t`':kS:2!s1%;TS:3!u7$HO2S:4!sk&2{O2S:5O3S:6!tC08!sM$7!tW1yO2S:8!s:030O2S:9Q!t6$Q!s~,!%CA&S::O3S:;O3S:<!tu+<=S:=!w@$:>!vq%Q9u!s~'z!tW1FO2S:?!s:'!uz+}O3S:@Q9~!/8h%:AQ!up'Q!uB,!sU':7O3S:B!s=48O3S:C!u\1wO2S:DQ!u&%EO3S:FO3O3Q!u$%!t}3!ti,!w|':CQ:D!td'G!td7!xb':0Q:E!sP%!t+:!tx,?O3S:H!s='}!sh'8!sI-DO3S:I!sv'!tE5!vw+~Q!wR'!tE&S:J!tH&!s/+9uQ!u3B8!u<,!sA&!v^%vO2S:K!v^&L!t6%!uW6!ww8!wi,!uX+CQ!sk;:>!#Ye&!sF'!sN+!#pu'3<iS:M!so$!s+:!#q;$5O2S:Nf6!#ZO&O4!s22!sM%3O2S:O!s7$!sj/!sO&!sM+4O2S:P!sj1S:QO4f1!sX4!t`;6O2S:R!sh1Sf2!to9O4O4!#\R'!#sC8!s=:g03=GS:T!#qJT!#]>$!#3V$Ug03=kS:VQ6`!#pj&6S:W!#rS'!#qL@!#sd$`O2S:XQ:Vg03>RS:Y!#4i$?5S:Z!v<$U!sP'1Q5V!#3d$[O3!s;&5jO2S:\O3!tN'8S:]!#s{+!v2:!#t:U!#`4$!tX&:O2S:^!#t&G:^Q6aQ:U!#t&'S:_!tnD!s=9!vwK!va$Q:X!#b2&PO2S:`O3S:aQ:V!sE'!v{+bO3Q:^!v`0b!tpBg03?XS:c!veU!xM'@<S:d!xt,2<O2!t}&4!|U$eO3S:fQ!s-%gQ7`Q:X!w6I!us13NO2S:hO3S:i!sl$f!wO-j!wOC!t8A\Q!{`/S:k!suC!vO:!zM]!v2+S:l!t{Bi!#h3+2UO2S:m!v#-n!tR:g03@_S:o!sB7f8O6S:p!tEG!#}X-40O1O3S:q!u0+r!#~f0!vYg!u$:9O6S:s!u$B!z'%!v<'S:tO7!t5R:O6S:u!t5H!u|,v!u|G!y@X!%\5'2!s%O1!s%Q!%c;$!s$_S:wO2S:x!}\0S:y!w+;;O6S:z!vR\:l!t#;<O6S:{!$-9a!}V&Y!{_$bQ:mO3S:|!uL+}!y4B|Q6a!|E-<O3S:~!}g,;0O8!s$3!#s6:!$-H$i2>4__x!#hZ$>i2?4__x!#`C$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__p!$/D$Ci2D4__p!sz%Di2E4__p!sz%Ei2F4__p!sz%Fi2G4__p!sz%G!#N-D8|g03ACS;!,}R%S;!#zO$rf3!#T@'f6O2f4!#T2,;!#{c+f5O2S;4Q1Mf5!#Qi&!si'Q2Jf5!#;[$;5!st,3O2S;6f7!sw,g03A`S;7Q!,wF%Af4!#:;$;8!s-$f5!#TK$!sv$3NO2S;9Q;8!t;$!t{%7!#ZA$;:Q;7!tj,7O2S;;!s`&7!s`&<Q2!/re&f!sB$;<Q4!$0S&!sd$f=!tW,7!tO$!t\&=!sa->!sa$=!sa,!tD%:wQ3Af!u,%O2!#S8$!t]':O2S;>fB!s:-Q2Jf9!#8u$;?!#[>$;?!#Se%!v:%!s+V12:!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q3PQ43Q1JQ3~Q46O2S;@!t~&!s4%A!sB%p,1SO2S;Bf7fKf6p!%d$&fLf<f2fQp+01ap+01ep+03np+042p+046p+04ROD!#|?,;i2H2H!#|Q$Hi2I2H!|i%Ii2J3H1!s?%Ji2K3H1!s@%Ki2L2r!$7F$Li2M2q!s2%Mi2N3H1!s}%Ni2O3H17!s3$Oi2P3H1!}d%P!sk'Q3H1!%ge$Qi2R2r1!s2$Ri2S2q!s2%Si2T3H13!s3$Ti2U3H1!t:%Ui2V3H1!sM%V!tr'W2H9!s2$Wi2X2r!u2%Xi2Y2q!s2%Yi2Z2H!tp%Zi2[2H!to%[i2\2H!tn%\!s+$Ii2]2H!tm%]!s+$0i2^1q!s1$^i2_2H!te%_i2`2H!td%`i2a2H!tc%a!s+$Hi2b1H!s1$bO3O6!#~r$!#~j-7{Q!#~]'\Q2:Q2Jg03B:S;CQ!#ud$^Q!#u_U[!#u_4Q8?O3Q8@Q8AO4S;DQ8^O2Q!$GG$Q4zO4Q!$#l+Q!$#g%;CQ;DQ8f!$#`$!$#Z&eQ!#w^+Q8BQ8gO4eQ8:Q8;Q8CQ8hQ8sg03C>S;E!sN'!u/$3NQ5Q!+TB$!#],&Q!$D24Q!$C{+!#LMu!$AF&S;F!#;e:3O6S;GO7S;H!#;h';F!#9vB!#9$$S;I!#8?&IQ9lf1O2S;J!#47%!s3$K!#363CS;L!~[$!~#$+042O!ys%!}Y&!$0Qi6aQ:h!#K$'!$0I:!,G^$NO2!$0F0S;M!#b%1!#:g%!td3!#U]0!s632!#Ua/2O2S;N!#UR-O4S;OO4S;P!xqC!#GUg4O6S;Q!#N,F7bQ:hO3S;R!#Gc/!#G`S5O6S;S!t@A!t2&!#G`&!#G]]!#E2<6O6S;TO7S;U!#SyH!tc%!#LV-5gO1!#SZ,!|-H>!|4%!#B-$!#A~$S;V!yj3!#>L$!#?a&0!#?#%W!#>D,3Q1JQ;W!#>D8!#>u$O2S;X!#@P,2!sm$!,qO+!u5$!#>,4!#=[0!#=C/S;Yf0Q43Q;BQ3K!%za&Sp+03Np+03VO7!}m6!#57A!$O[Vb!#HH0`O3S;Z!#5-'[!x7BZQ6aQ;R!{$,!w}@!wY$IQ1Jf0!wS%!#E-$\O2S;]Q1MQ;\Q;W!vg&12:f0p,1SO1!v$/S;^O:!#;@E!#9f&dO2!xZ%!/5j'!#:<>!$+#%!#:A@h!#:A0jQ8rQ6S!sv&;C!sJ$!so'S;_Q;_O3!sk4j!sk1nQ8qQ!$+x-!$ZD,ZO1!s0,fD!$,'%!sB-!$,2&!#=F'!$,9+!yOH!y8C:V!$UR-!xP?S;`!t]+f0!tU%1!s>$af0!tn&\O1!xA1Q6B!uD/!$A11vO1S;b!}:%cO2Q8y!sS-;c!|$I!#5@O;F!v0D!#P~/0Q!$if$!|D+d!#RmD!t2V:!#5y-7!#5yBS;e!|}&!#y[&1UO2S;f!#57$;K!$Y6$!$$,-!wq'g!wq/p+05UO2!wv/!#ETK!|d'aO2!~I$O1Q4v!}5?m!}0Bn!|C1!$6['!$OA'!}4&mO2!}+9pO4eg03DSS;h!sl%O2O6!s$'g03E4S;i!sY/!$81%gQ8tO3O4S;jeQ;jg03F;S;k!sB$!t1'\Q;DO3!sX'p!s/'!$8u'!$9X'h!s|,!$8l'!s$%S;lO3S;mf0O4Q!tW+\Q;DQ;mO4S;neQ;ng03GIS;o!uk$!$g3&_Q2IO2S;p!&#,65_Q6rO2S;qQ6sO3S;r!sG6uO2S;sQ6vO3S;t!sG6xO2S;uQ6yO3S;v!sG6{O2S;wQ6|O3S;x!sG6~O2S;yQ70O3S;z!sG57!~E${Q7!v&$|!sG65O2S;}Q76O3S;~!sG67O2S<0Q78O3S<1!sG6:O2S<!%%2$S<!vG67=O2S<4Q7>O3S<5!sG6AO2S<6!$u@,S<7!sM6CO2S<8Q7DO3S<9!sG6FO2S<:Q7GO3S<;!sG6HO2S<<Q7IO3S<=Q6KO2S<>O2S<?O2S<@O2S<!t[$BO2S<!t>$DO2S<EO2S<!t+$GO2S<!sm$IO2S<JO2f|Q;oQ;rQ<Jfx!s1$tQ<Ift!s1$vQ<Hfp!s1$xQ<Gfl!s1$zQ<Ffh!s1$|Q<Efd!s1$~Q<Df`Q;oQ<1Q<Cf\!s1$3Q<BfX!s1$5Q<AfT!s1$7Q<@fP!s1$9Q<?fL!s1$;Q<>fH!s1$=Q6KfGQ20!#wN$!s$;!vB,;pQ2:Q!#R8'_!#R8V\!#R8B<KQ8_Q8aQ8bQ5!$'2$<!/yp3;q!tX&!sT&`!sZ-!-Zo$<M!$FF$<NQ8eO2S<!,xw3;s!sj-e!sD4u!t01!t&%D!t&%!&3{3;w!t^=l!sZ%Q!t^&R!t^&!,wC3;y!sj,<!$`13;{!t^62M!t&%!&%&3;}!sr-!$fL3<0!uR7!#Ar$<U!sT42!sT7b!sT%!'Xk3<4!sT-!-M-3!}x$!sD'a!sD48!t87]!t8%!-W^3<:!w:3<V!w&$!w#&!%x@3<<!sW-!'E4&6K!#KH$!s$;S<YeQ<Yeg03GdS<ZQ<K!{b%2\Q6l!#xy$HlS<[O2S<\Q!&F9$<[Q2HQ<LO4Q2\Q!s=/6iQ<O!s=6tQ8e!s=6wQ<P!s=6zQ<S!s=6}Q<Q!s=571Q<T!s=64Q<M!s=55@Q<U!sT69Q<V!s=6<Q8c!s=6@Q8a!s=6BQ<W!s=6EQ<X!s=51PQ8^O4Q2]Q<\O!$/r3!s$1S<]O3S<^eQ<^Q;!-R}$KQ1!0'l$!#saS!s%~!s%&6G!#stC<_!sIC!s$CS<`O1S<aO2S<bO2S<c!{s$!#jb&53O2S<dQ1MQ53Q!sM%!|H$f!sM&3{!v`$!-Gh,_O1S<gO2S<hO2S<i!sv0!#8/$!}e&jQ1M!s8,Q1OQ<!sc$kO2S<lO2S<m!#<J%nO2S<oO2Q;oQ3KQ<b!#J}%;IQ!#_>15!#_>6!#bcr;G!#Y?G!$|Y+S<p!$2mI!&Sn,!w4%!#|K'<r!#b}I<s!#b}'f1!#Y;%!-hx%<t!#J}$<a!#J{0!#c&%<uf0Q3K!vj:O4Q;oQ<fQ<o!s/$dQ<e!#fc~!#fc9:e!#fc/Q;GO7S<v!v~I!#zp%d!w2'!$2z$2O2O3S<w!#^#'!w-Ix!#g,+1JQ44f0O!-1I$<y!{U&3Af1!t,$S<z!w89{f0Q3I!&W;'9!z}~!z}L!#\k$!z}0|!v}I<wQ6aQ!zr+!vgK}!zo1f0!zn+~Q1MQ<z!zo;=0f0!wB%!v`$O2S=1!vj;!z}&iQ<nQ;oQ3{Q<h!#3M2}!&f='+03Z!wR~!wRR!$7m%|!$un'!#Wp,!#3VLg!se,!w_I=2!w_5|O2!$Py$1!sw$!w[73f0Q3{!vi>!wQ&m!wB$oQ<jQ<l!wQ2!#8h'_O!0q[$!s5,p+05X!wb~!wb/!#[z/!w0Mk!w0T4!w0/!#[T$!w%$k!w%95!{^%!#<@'_O1!vABO4!#O+,!#=&-g03J4S=6!#Np%`!#NpV]!#NpB=7Q8\O2S=!$X0$Q=8!~1$!#lD%!#>\&=6Q=7Q8]O2S=9!sO&9!sO>kO2S=:!sO&:!{G%!sO8lO2S=;!sO&;!wf%2!#IN,S=<eQ=<eg03K8S==Q=7Q!#I3$6PQ1rO2S=>Q6o!&kB%8\Q<aO4S=?Q2\Q!s@0]!s@&@!s@4kQ<gO4S=A!s@4lQ<kO4S=BQ2]Q=>O1S=C!#F2'=DO2S=EeQ=E!{K%eQ6KeS=Fg03LAS=G!w}&a!w}W^!w}BQ=CO2S=HeQ=HQ;og03MJS=I!#^=%`!tI&b!tIW_!yHDJQ6og03NRS=KQ2Zg03OXS=LQ!$tb$5`O3S=MQ2`O4S=NO4S=OQ1IQ!tl-!sh$Q!sc$Q=L!$t;%!&ed%!%+D$=PO3S=Q!sk&RO4S=S!skBaQ5PQ5]O3S=T!s^&UO4S=V!#F$$=W!#E{$!#Gd%OO2S=XQ1JQ5a!$iD$=Y!#4Za!#@xQYQ!#=,%!#@x$DO2O3S=Z!#4LQ[!t}&!#@g'2JQ<z!su%!#4N7\!#@e0;!#7Uo!#?tJ!us3`O2O3!v4$~!uvR]!uv'~!#y`$!us$`O2!xB$!uv7^f0Q!#?q,;!#723!#4P'!#kU$=JQ8^O2S=_!vs&!t6&=_!t6,O2eg03P^S=!zU$=MO2eQ2Zp-0g03QcS=a!zf'NO3S=bg03R@S=c!{2-g03SDS=d!sO0eO4Q!sy&e!%+W/101eQ=OeQ;oQ=SQ=W!{@-SO2S=f!tt&5RQ=P!tt&S=gg03SaQ3bO1S=h!#G0&cO2S=ig03TFS=jQ!,B|&=k!sx'm!uk%1K!s?&l!s?'n!#}W0S=mQ=jQ!,L`&=n!sN'EO2Q!s\,F!s\3og03U7S=pQ1P!#_N$=q!$/2%1!so$r!tM'OO!$wZ&!t0%s!so1t!sN&!s\%uQ6Kg03U_S=v!t$%f1O3pB0000i2c2Ha!y[$cS=wQ!sS$Q=!,ml+!s>$xg03VCS=yp!$na'=zQ!/@0$!$n'%Q9!-ES/S={Q!u>%3GO2S=|Q!u3+3G!u3+3H!uy3}!tP'!tx$3G!tx,!tr'~!sH&!ss&!sh/12cS>0!tF&5<O2S>1Q=rQ7uQ9P!t60>2!t605<!t64>3!t606JO2S>4!t915!t9&41O2S>6!uY,4!'/=+4!$'c1S>7!tI041!tI58!tI0!sh0!sF$9!tF&1XO2S>:!tF,1X!tF+1Y!tF3;!tF01X!tF5<!tF0!sh0!sF$=!{<$!,RH%>>!{-'QO2S>?!{?-R!tI3@!s_$!,T3%>A!sN'L!{u0M!s\3B!s\$!,Kn%>C!sN'rO2S>D!s_-t!s_3EQ=y!$}='60O!$}=%>F!$zA%!s]$>FO2Q>4!xN'!%Ed+62!sW+G!#{+2000Q=y!sN&1!sN&!vN'!s;'!s8+!sk%H!t1,!sI%3!t-+I!t%3p!%UF'>J!xE,5xO2Q9C!u[1K!{$1x!x=5L!sH&>H!x51M!t6'TO2S>N!t6-T!yU+6!ti2S>O!t>1T!t>5P!|@1I!yU3Q!zu'!tF$R!zu-!tF,1U!tF3S!zu1!tF6T!zu1U!tF3U!y^$!,VA%>V!uc'c!z<0d!tF3W!$RT2!$>b8!$n#63Q:OO4f3!$l|,1!sI5!s6$;N!sM/O!$m?[!#BHGa!#]#&!$<vA!srF!$,6/!15P&O3S>X!t23;FO8S>YO8S>Z!$>?\;SO7S>[!$\3\;T!tb-:}!$Z&F!s+$!$>&$?!#BE$!s+$D!$X]3!yX$2Jf!$-&%!ym,f2O2S>\!yi']!~E&1IQ;Xf4O2S>^!#BE'f4O2f6O2S>_!sx,3!$>l%!zY/!{C-!$TX4!$>%%!$T4&!$S['Q5Rf<p+044p+04PO!#Cm$8i2d9__sat590!$5p$di2e!s9+!$13$ei2f!s9+!#DT$fi2g!s9+!$Po$gi2h!s9+!vl%hi2i!s9+!vy%ii2j!s9+!$?O$ji2k!s9+!tf%ki2l!s9+!$Rl$li2m!s9'!$U#%mi2n!s9+!u4%ni2o!s9+!u4%oi2p!s9+!u4%pi2q!s9+!u4%qi2r!s9+!u4%ri2s!s9+!u4%si2t!s9+!u4%ti2u!s9+!u4%ui2v!s9+!u4%vi2w!s9'2!u4%wi2x!s9+!u4%xi2y!s9+!u4%yi2z!s9+!u4%zi2{!s9+!u4%{i2|!s9+!u4%|i2}4cstr!s4$}Q!%B]%PO2S>`!%B],P!$^:$>aO1S>b!s<&!%B]+PQ5R!%BR+!sd$c!$`Z,>dQ!%BM%!sA$eQ=s!#JV+>c!#7}$>!#6y$!{+'S>fQ!%B=%!s[$gQ1M!tV&2S>h!sf$!s7$!sf%JQ>c!%5l0>iQ!%B8%!sf$jQ>a!u-'R!%5k->kQ!%B3%!sN$l!sN,>c!%B3->m!s_$!s=$!%B3-!%=N&Q!%Au1g!%Au7!%=d&O2Q9K!%Ac6!sG'Q!%AX7h!#>S'n!vT&n!$`X/!%AR+!sP'Q!%AG7i!sn+o!v\&o!%AG9!sP'!%AG5j!sk+p!%AJ7jO!%AJ;k!sa+q!s8,O!%AJ3!sM,r!se0l!s>+sQ1rQ9LQ9NQ9OQ9RQ9SQ9UQ9VQ9WQ9XQ9YQ!%=}$!%=s$9\Q9^Q9_Q9aQ9bQ9cQ9dQ9eQ9fQ!%;90Q9kQ9mQ9nQ9oQ9pQ9qfM!%9w/!zj%Q=seS>tO1S>uQ1IQ!%9J'!sD$S>v!$VG-Q1!%9>5!%3L,D!s/'K!%/g&!%8<1uO2S>wO3S>xQ:9!#\[%!%0O5!%1C&>xQ:<O3S>yO!%0G-!%0>&!#@2E5Q;NO4f5!sI6:Nf5!#@I,!s2:!#@c,!t-9:O!sc4!sI4!s63P!#f}'!#A<X!%&YKX!%&@6!%-$$WO2S>z!%-8'1aO2S>{!%&V->|!#?nY!#B7F!tC%SO2S>}!#|G&>~!$XP:7O6S?0!$YQE!vN:!%2xU>XQ!%2h1?1!w<J!%-V3>XQ7bO3S?2Q>}O3S?!w+-?4!#E~_>{!%'}0?5!#DkZ!%%rH!#z&&S?6!#qGJ!$XK'!#a4$=P!#a43S?7!$y0J!#F+3@!s+$A!#F8?!$]?$!$u^&2!$ve+5O2f3!#:d,>_Q>aQ!$x6'?8!#9%&Jf4Q5PO!sa+Pf3O2S?9f6!sd-!t,%5Q!%jS$If:Q1JQ;9!/sM$?:O!$wF+!#`3+?;!#Fs7!#G#B!$tY-!#G3,KQ1Mf!#^l%?<!$sx+!$ss-jp+04WO<!vt$!#d6%!s+$!$ob$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!sJ-Q!s+$R!s+$S!s+$T!s+$U!s+$V!sz-W!s+$X!s+$Y!s+$Z!s+$[!s+$!$r0%!s+$!$r&%!s+$^!s+$_!s+$`!s+$!$qk%!s+$b!#fF8dO2S?!$z-+JQ2JQ?=!wC,O2e!#eF&Q!#fA'Q!#f<+RO3S?>Q!#f7/Q!#f2+!sE$?!#f2'??!#f25S!#f2$VQ!#|O$>?Q1JQ5^!xj&@!#kFa!$oZ,!#6rE;!#n'P!td&!$ow&Q2Jf1!#O`%!zY4C!$7a/7O!#m{op!#3mW5]!#m{Z?A!#m{&t!}g&1!st$!w{$!uq5S?B!$6k/!ut2!zY9aO2S?C!#SO&!zY&C!t5,!zY-T!zY7UO3!zV<UO3S?D!zV,D!zV6Ve!$#k'g03W4S?E!ss/!#|a$!sv$O2S?FQ=NQ2\Q?FQ=R!s/'UQ2]Q?FO1S?G!#{j%?HO4S?IeQ?IQ8:Q6lQ6lQ<[Q1rO2S?JQ6PO2S?KQ?KQ6lQ!s7$p-0f0!sM+p-0f1g03X=S?L!%y\%6oQ1=Q6P!$^1+!#{4$h!#{4Ve!#{4Af1O2f0O2O1f2O4O2i2~1yi301si311kn200112~000121130131i321ai331n!sD%32!sD&2~133pB0132S?MQ6o!uh%Q6o!uc%!#|/$O4Q4zO4S?!w$%K!sN7dQ2UO4!$j~+S?O!sS=aQ5PO4Q4vO4S?P!wk$KO1S?QO3S?RO3S?Sg03YBS?T!w$&46Q44!%p&%7wg03ZMS?U!&%5&wO2S?V!$24%!$zv`!$or$!%J[&!$zv<!'xY+2H!$z{3?W!$haH!$?xV!$?5&:eO3S?XQ7`Q!#}9'!#4+F=ZQ:U!#3|%!s7$?X!sr&Y!#42&!$qyJQ3Af0!%5j$?ZQ!%6#$0!$?i$?[!-B`$?\!#3B+\!#tM$2JQ?Z!s\&]O!$rG/2sp!$m,0O:S?^Q!|vDc!|vW`!$,+B?_!%-R3O2S?`eQ!s&'8:Q?KQ?MQ?OQ?RQ!zl+2J!%i4'PO2S?a!%8%$?b!vC%Q2KQ3AQ3OQ!'yb+?!#j4%?dQ?aO2!s@/eQ5!'|9+3`!|r+1S?fg03[gS?g!{p&?fO2S?h!{pm6b!{pN!u&+!{u3i!%l`'!uY$jQ!#]v&!s;%!#]w&!uo$!++=&!sP$k!#]x,?l!%l`'!sB$m!#]y/?!&@D%?k!#]y0?n!%l]'!s\$oQ!#]o-!s\%JQ?k!#]o0?p!%l]'!s\$q!#]H+?a!#]p-?r!%l]'!sO$s!sO-kp!%l]-?t!sa$r!t:$rQ>`Q>dQ>eQ>fQ>gQ>iQ>jQ>kQ>lQ!#^D4!y3+u!vX+!s:$!vW+d!#aP$!sN+v!vV/wQ92!sA,x!vU1v!vU&v!vU2yQ96!s[,z!vT1v!vT&v!vT2{Q9:!s[,|!v&-d!vS0}Q9=!sN,~!sN-vQ?c!sN+@0!s_$!s=$!#aE,65O!#aE766!#aE6!s<$7!%|<0!s:+S@1!#aW5!sE+!#aW767!sc+2O2S@3Q1MQ@!#AJ&!sq'6!sS2!#aZ768!sq+4!vq%@4!#aZ8!sP+!#aZ469!sA'!#aW5!sC,!#aW36:!tK+5!s8,!#aW3!sM-6!se0;!s>+7Q!#aW~!#aW-Q>uQ>vfUQ>tO1S@8!#qj+P!{-$fP!{,&S@9f]!sL&:!sL,!$&t$fX!sL+;!#as>1!#b#<!#am+|O3S@<!#b>6!%mG':!#9V'!#b#5?!sX,!#az$!%nc<!%t^'~!tT3:KO3S@=!t9+!t77H!sm4}!sm49O3S@>Q:;!u$'!#cY5!#c[9!%<A2!s+/!%<M$7O2S@?f9!#bg,!s21!sY59O2S@@!sM04!#};0!#d%7!s+&R!t:>!s2,3!u#<8O2S@A!ts3N!sf1!#dR~!#dR%!#bh$3ZO2S@B!#d];2L!#P\$!s3$7?O2S@C!#dZ-@D!#_]Zz!#E-A[Q6aQ!$#V'S@E!#d4[!#cFKd!s+$!u}$@BQ:hO3Q6bO3!#c\6!%o1&!#B,%@FO3Q:[!v80G!#gl|>z!#HjG>z!vb0O7S@H!vb~!vb$!v\+`!vW?2!vW+IO3Q>zO3S@J!vZ-K!#kH~!x%'9!tP%L!yy+MQ!%ag0!v@x!|{/?2Q@L!yK0N!#j3_@C!#j30@O!su,!#O}V|!#O7+@I!%d+$@P!#O}M@P!|O%!sl+:|!s/'!|z$@F!%tf$6bO3!%99,S@Q!%dEP!#j;?Bi344__x!sR$34i354__x8!s4$5i364__x9!s4$!%dM$!#jk?1!#jw64!#jw+9!%b/$!#j9+If:!&5#$!#>[$Q!#jy'3AQ2Jf6!%I#%!#LS&!#k-+5O2S@Rf:!ss0!#?X%9O2S@SQ1Mf9!#Fm$@T!t%/2Jf8!#k|16O2S@Uf;!st1;>f?!s_-f:!sW,7O2S@Vf<!#lU3;!#lU&!#aZ%8!#Q=$@WQ!%bC$JQ2JQ;?!uI1@W!#Tx%:!&80$!sB'!s$%!t-%!s+P!#m2BBpB1134!s+$5!s+$6!#mJ11Mf[!v[&X!vu&MO2S@Yf9fMfTf[f8p,1SfNfUf\f>f4fSf3fZf2fap+02;OC!#VR-!s+$!#m_5i373H!#l:$37i383H!z~%38i392r4!s2$9i3:2q!s2%:i3;3H!s}%3;i3<3H27!s3$<i3=3H!{_%3=!sk'>3H!$2D$3>i3?2r3!s2$?i3@2q!s2%@i3A3H!$2|$3Ai3B3H!$3D$3Bi3C3H!$3d$3C!tr'D3H!$4E$3!%dr$!#om~!#omj:!#Zm>?_!%N+8O2S@ZeQ!s&'!#Yn+PQ?Q!#Yn'p,!%`c&Q4vQ;bg03]BS@[!#Xk%;bO2S@\!#Xkm!%x7$jO2S@]!#XvNj!#Xq3@^!#ah^!%SjB!#7o$;ZQ@]!#81$!%SuR;]!#34&\!u4$!%SiCO:S@_!xXC!%IJ1O2S@`eQ!s&';h!xS%!%H+&g03^\S@a!sy&?_!#h-%?NQ?SO3S@bO3S@ceQ@cQ6RQ6V!#g{$@dQ@bO2Q1qQ@dg03_bS@eQ1^g03`iS@fQ8PQ6eQ2\Q2ZQ2`!s/&6eQ2]Q2Z!#L_$S@gQ2\Q1?Q<[O1Q7}Q<[Q8fO2S@h!s?6!%Tg'@i!sD6mO2S@jQ2]!s?'O1S@k!#N'$S@lg03b<S@mQ1~Q<]Q=DQ3!#IU$!#cbNa!#cb4O2Q?HO5O7Q!vG%ndQ@ng03cHS@op,2fxQ1^Q!v-%@gQ@l!tL&?Hp+05e!tNQb!tN5S@pQ8?!#e3$Q1~!&jk%cQ22g03dSS@qQ8bQ83O1S@!ud$<[Q8E!+\`%!s4+!#d%&!s9'^!sB,4uO1S@s!s7-vO1S@t!s7-wO1S@u!s7-xO1S@v!s7-yO1S@w!s7&<L!s/'O!sI'm!sR,8G!th/8H!s40I!s40J!s4+<X!s=-L!sK0M!sK,S!s/'P!s/'M!s/'Q!sX'e!s8'T!s/'U!s/'V!sJ'c!s/'a!sA'W!t?-Y!tM0Z!s40!%qg%!z]$3!s$ES@x!sE?Q2]g03e\S@y!#7|$8lO1S@zQ!$tM$!$u2'!$ty'!$th'=BQ!$tq12{!%;F%<`!|I%{!%<Y$!sJ0!#jK%!sB730!s=84u!s=9v!s=9w!s=9x!s=9y!s=9z!s=86h!s=88F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!$}%+!s$[S@|!s1'!t3$KQ=M!s/'Q!s/'TQ2]Q=K!~@'Q2]!$&0%=KO2O1S@}!sG'Q!$&K$?KQ<[O2S@~Q6o!s4%Q?PQ8m!uA%!s=0O!&o$+!sB4NQ8fO4Q2]Q@~!tL'SA0O9SA1Q;m!#>r&RQ6lg03fbSA2Q6V!%]{$2SA3Q6oQ!s9,Q!s[$O4SA4!#=}$A3g03gkSA5!#:p+6e!#:s%!#<G4@p!#;a%SA6Q!%_2&8QA4O3dQ6fg03hlSA7Q16f0O1Q16f!'/M&qQ16f2O1f1f0O!'%#'3iJSA8f3f2O2Q!s/$1O2O3SA9!#N[-QA8!0G:$!s/%0O2!sh&6f3O1!sA$!#om&A:QA9!sB&4O1!t$$!sB&g03j4!3&M%3f0n20!$/l&12!s-%0i3E2b2pB013Ei3F2b1!s2$F!s+$3SA;Q!uR4A:pB113E!s+$F!s+$3SA<f0Q1<Q21Q2:Q1~O1SA=!+w8&~O!&7R&A8!sK%!uO$Q1<QA=O2O3d!+pi%bSA>f6f5f4f3f2Q7tQ@dQ@b!s+$!#C`&!#}j$f!#}jVcO!#}jAA?f0O3i3G1l!uw$Gf1Q@e!y>6A6O7f0O6ON!'+J-g03jXSA@QA?g03k]SAAQA1O1SAB!xq%IQ2YQ1qQ2ZQ!2pn$3laSACg03miQ<]g03o!{&$DQAB!#ju$`O3SAE!v\$!'$%,!+-'5!tM$404SAF!$4v%dQA?QA1O4!'-1:!+1/%5!+1/4:Q;C!u;$418SAG!u;&HO2O1g042:SAIQA?!sb$g043ASAJ!sJ&KO!0rc&!#Uh&!'%b$!'/i/A@!x4&g!x4Wd!x4DLQ!w70!v^5i!v^8Q!vY+eQAL!vY@g!vY&e!vY:LQ!vL%QAIQAL!sy&!v:9!'2{F!,fx%5!,fx384!s=,!'0i4!,fq'A!+JF3AM!'0i?Q!'0d'f!'0dB!,fz$!'0dQf!'0d'!28L$1!sW$!'0dF!,geF!y|2i!y|Wf!y|DN!y|Ck!y|BgQAN!y|@!1-H%5g!y|:N!y|/N!sy&!y|3!v%0j!v%Wg!v%DOQABf1!v%67!#:~$SAP!v2&!&8r$AQ!v5>hQAO!v5@!+5X%5!+5:$SAR!v8+1!v8'O!v8/O!s|&!v81!}-G!,hA%5!,g{$SAS!}14!,h=95!,h='A!'p>+SAU!}4'TO1SAV!}7Hj!}7C!,hL$2SAW!}:Qj!}:+j!}:2SAX!}=C!,i=5SAY!}@4!z7+l!z7Wi!z7BQABf3!z486!y}%Z!t|&o!s5%[!z4>k!tw&m!twWj!|0D\!{8@!16U%5!167$SA]!y~+!%mv&A\!{8/!tC$k!{85!u~47!uo%^!u~%60!s5%_!u~>l!u~&n!u~Wk!u~D`!u~@!+85%5!+7o$SAa!u~+5!u~'`!u~/`!sS%!u~0!~6F6!,kI%5!,k'$SAb!~64!,kE95!,kE'A!3,s+SAd!~6'cO1SAe!~6Hn!~6Cn!~6'f!~6Qn!~6+n!~64g!~6B6!%a+$Ah!~93i!~94!z$29!s_%jQ!sb3!yt0o!yt%61!ytWn!ytDk!yt?6!1=7%5!1<q$SAl!xd+!%w0&Ak!yt/k!sS%!yt2!uD,60!uD&2!uDWo!uDDm!uD@!+9N%6!+90$SAn!uD+9!uD'm!uD/m!sS%!uD-!|8G!,m2%6!,ll$SAo!|836!,m-96!,m-'A!/~B+SAq!|8'pO1SAr!|8G!-|,$!|8>62!|8's!|8P!t#%!sh+!|81t!|8C!#9Y%u!|83v!#;K4!yF'2!yF&4!yFV!vn$!#;S@!yC>!1B^%6!xi%SAw!x5+!%~d&!th%5!thW2!{0Dx!zG/!t_$3!zG1!u+9!+:X%6!+::$SAy!u++=Q2:!#l|$Az!sH,O4SA{f!%>-$2!s{0!sa3!ug+6!ugW3!ugD|Q@r!ug+|!tp&]Q@!268$!ulA!/~H%6!/~H1>Q!ua%!/~A&!z4%ef0O1QA{QA;Q!#Yz&84QAz!#Yr%83!#Yr184!#Yr+z!#Yr/!{G&!'[^$83Q20g044DSA}!s7%O2dO3QAzO3Q7tQ1=QAz!sV$!u<99!u<&7!x&&~!u?+@f0!s?,O4i3H1bpB013Hf1Q84f0O6!s{;!,sU%6!,s7$SB0!s{+?!#4<%!,sQ&g044gSB1!#57C!+:u%6!+:W$SB2!#573!+:q96!+:q'B!-|g3B3!#SdH!-ED$!#51>8!#SdU!s|%!se+!#SdM6!+;eAf@Q;o!|g1!xF-!vN&7!vN:6!vN+!3X\0AO3SB!#8o&B6!va'4O1SB!&@C/fAQ29O2SB8!&@g-B9!sJ3=O2SB:!w467!w4C7!w4F!t1$@O2SB;!w>37!w>+7!w>-!sa2DO2SB<Q!3X='SB=!sI3EO2SB>Q2GO3SB?!sA0IO2SB@Q2WO3SBAO2SBBO2SBC!wl%SBD!vf'E!xO17fBf1O2SBF!xX&;!#O#5BGO2SBHO2f0Q;oQB6QBHQB4Q!&I>'B@!&I13fA!&I-$BI!&I-$BJ!sD3uO2SBK!&I'$BL!sD3xO2SBM!&I$$BN!sD3{O2SBO!&H}$BP!sD3~O2SBQ!&Hz$BR!sD27!v-$S!&Hw$BT!sD35O2SBU!&Ht$BV!sD37O2SBW!&Hq$BX!sD3:O2SBY!&Hn$BZ!sD3!z=$[!&Hk$B\!sD3!wz$]!{#0^!sJ3CO2SB_!&He$B`!sD3FO2SBa!&Hb$Bb!sA0HO2SBc!&H\$BdO2SBeO2SBfO2SBgO2SBhO2SBiO2SBjO2SBkO2SBlO2SBmO2SBnO2SBoO2SBpO2!#83%!yD%:!,N}$1=!t=%f0!xv$!#7\$p+01XQB@f9Q2I!,bG$Q2[!3[-0^O3SBq!zc%O6!ys$JQBp!t226r!t22s!t2/TQBIf9Q6r!t2,6rQ!s|2LQBo!s|3u!s|2v!s|/PQBKf9Q6u!s|-u!s|3NQBn!s|3x!s|2y!s|/LQBMf9Q6x!s|-x!s|3PQBm!s|3{!s|2|!s|/HQBOf9Q6{!s|-{!s|3RQBl!s|3~!s|170!s|/DQBQf9Q6~!s|-~!s|3TQBk!s|272!s|23!s|/@QBSf9Q72!s|,72!s|3VQBj!s|35!s|26!s|'f{QBUf9Q75!sy-5!sy3XQBi!sy37!sy28!sy+wQBWf9Q77!sy-7!sy3ZQBh!sy3:!sy2;!sy+sQBYf9Q7:!sy-:!sy3\QBg!sy3=!sy2>!sy+oQB[f9Q7=!sy-=!sy3^QBf!sy3A!sy1!#3{+!t#%SBrfkQB]f9Q7A!t&-A!t&3`QBe!t&3C!t}2D!t}+gQB_f9Q7C!sy-C!sy3bQBd!sy3F!sy2G!sy+cQBaf9Q7F!sy-F!sy/!sp2H!sp2I!sp+bQBcf9Q7H!sp-H!sp-O4!s$=QB5ei3I2_H!ss$I!u?$EQBGQB7g045ASBsQBDQ=hQ=iQ=kQ=mQ=nQ=oQ=qQ=tQ=wQ=xQ=zQ={Q=|Q=}Q=~Q>0Q>1Q>2Q>3Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q><Q>=Q>>Q>@Q>AQ>BQ>CQ!%i21HO!$jL%Bt!%i2-Bt!%i2:!+<^&!%i/?I!sK'!sf%!s;+O2Q!%h|4K!sS&!ss2>JQ>KQ>LQ>MQ>NQ>OQ>PQ>QQ>RQ>SQ>TQ>UQ>VQ!%du&!$Sp+!%du8;Of2Q7YO4SBu!$dFB!%F3V@F!$Y/0BvO6SBw!$Z'BBv!$]>v!'A3%!'M--8O2Q:e!$Xq'Q;Q!'DTy`Q7`Q@F!u~+xQ;S!%f+-TO8O8SBy!&{Q\!'>/3qQ1rf0!#JB%z!%Ds'!s?&!#J[&{Q1IQ!&{D'3!':b&!#`&%!$Tn$3O2SB|f6O2f8!zL/SB}!s5/pB!$V=1!&{G/f0Q;1Q!&<l&6RO!&<l%43!0P1%!s='fKfhp+04L!{m%9!$Kp,d!s+$e!s+$!,|,$!vE%!,{Z$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!+IB$!'6O$!%`8$s!s+$!,|7$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!#O6%b!#JB$f:f1g045`SB~f1QBqQ2_Q6ff0O5O2i3J2HrpB013J!s[$!&<$'i3K3Hm!tV$3!$US$bi3L4__rc!s:$L!s[$Ki3M4Hinv!s4$Mf1f0O2n211100001012!#N&%!t`%i3N3Hf!t>%N!sSEO2HR!sR$O!sRC!s+$1!sL'0!sL-122000i3P1!wn$3Pi3Q5Hacc!uQ%Qi3R4Hac!uK%Ri3S4Hso!wu$3Si3T3Hfb!s3$Ti3U3Hv!s3%Ui3V5Hpin!sk%Vi3W4Hsc!$YX$Wi3X4Hsc!$[T$Xi3Y2Z!tu$3Yf0O1Q26Q89O1g046k!#l9%!26i%2g047MSC!&DD$!s@0!#7K-5ZO1O2!#n&+!sJ'O3!s:,!+66%2Q2ZQ!sv/\!sv7\O!$1:2!#qx9!,Ft%5!,Ft386!s=,!#pe4!,Fm'C!/qc3C1!#YB?f3!#pO;`!$,pV`!#Tr&!se$!$,pN!,GQD1!w+,!/'t%2!&xz&!&wH&_!&@Sc!s6$!%dV'^!#>W&C2!sQ'Lp!&@~2SC!#cL%!#cP4C4O3SC5Q!+4:+hQ!&x{2!+3+,2`Q!+3#2C6Q!+3}+`Q<T!&3x$C7!+5#8C8!t-4DQ8aQ2MQ4zQ8EQ@zO1SC9O4SC:Q!+4M/481SC;g048cQ5xQC9O2SC<!t&/=!sy,<R!tN:>!tN95l!+6,+!tQ%?O1SC@O4SCA!$C_'3SCBO3SCCO3SCDO3SCEO3SCFO3SCGO3SCHO3SCIO3SCJO3SC!{Y$L!'/}+_!+5w29Q7!+5w&8vQ8wQ8xQ!+5F&Q8{Q91Q93Q95Q97Q99Q9;Q9<Q9>Q!+1w:!+,|+!%nj0fO!%4K,9JO2Q9IO!%4&4!%oR,!%4&,9KO2Q1MQ9K!%3m8!%o9,!%3m,!%o#$JQ>nQ!%n78!%o#+!%n73!%nR'!%n46!%no4!{u+!%no'CM!s8,!sh+>pQ1rQ>!sY$!%37~!%37+9rQ!+#\9!$sy;!%1,2!'{f$IO2SCN!%0[&7!%0d+:8!~5%SCO!'{a>!sm&JO2SCPO3SCQ!sQ'@!%25+:;O3SCR!#3-%!'zJACNO3SCS!s='!'ym&:?Q:!$Q7%!t^6CP!%2\2>w!tE&T!tE0SCU!tH3!'y+'!'|{-!+%L&!t:7!vM+8Q!t+4V!t+47!u@3@<!+#^+CW!t/7!us':CQ!vT<!s`A9}Q!+#^$!s`3!to+!u~/!xQ8!x8+!+$%+@!+#W'!%6?7!s$/!%s$=!%4{17!%46,!s2/2Q:P!s9$!sV/!%75&7!%4_$!sV-!&4r57!t?6@?!t303!tK9O!%5TE!'xmD!'wGD!'uwC!#QBW!%,w%7O2SC!%pZ3CY!tAD!'t}C!'tP[!'s#;Q:sQ!'qwwuQ!'q/?zQ!'p?_:y!%1gH!&8D;!%vt9=O6SCZ!#TP~C!%:v'C[!tT;>O6SC\!#Tk-!'mE5!%0&bpB013!'lM$!#U<0B012F!s+$Gi3Z4__p6!sR$Z!#;7J!%0+67!%0+3!#UP%6O2SC]Q1Mf6!'lW66!%/4';6f8!%-Q34Q1KO3!%tm+C^Q!'l^-!2CG%C_!'l^$7!#@N$;<QC_!t8$!sk%9!sk&7Q1IQ@S!se%f9!'TF$C`!'TF,=Q1JQC`!'lG2?!t@,9!'lG,Ca!sa-@!sa$a!'U%8:!#Xc&!'l3-f<O2SCbfD!s:/;O2SCcfFO!'l[0;!%1A$C!-Z_%Cd!#`h5!s+\!%1$M!'lm<!sJ$Z!&p+,!-g&$UO2!'m,%;@Q;AQ!'lc3!sS,!%wx&fV!'lj&1i!'lj0:p+04Vp+069O!%,6$!%x;~!%x;~!%x;23O6O8SCe!'LP>`Q!%cM1!&iS\!#QI0_!#HR'fQ!#QI-!&i~/SCg!#?k,!#QI0h!'kSICh!'kS>_QC4!'kS/C5Q8hQCKQ!'kN'_!u\$!'kN&33!&w?1!%wV+6O!%t`/SCiQ!'g$&Q;VQ!'^H<R!&xa$!'^H/SCjQ;^O:SCk!wfJCh!'[LNCh!%+r+O3SCl!v=>h!v=1jQCJ!'[O/C4!%,f,CmQCm!'QI/!sk%jO4eSCn!sn-nQCI!#RS/!'[R,^O1!s0,fH!#R^%!sB-r!#\$2!'[R3;`Q!'Z+,`O!'Z+;^O1Q!'Yi0^!'Yi-;eQ!'V%,`!&yC$YO!'V%5SCo!wrNaO2SCp!'V/DCh!'V/>!v{%n!wh0C6QCHf4!&HF+!wj&mO2!wb$O1!sg3C6!sg18QCG!{h62N!{h%!{@%Cj!%sH{!'f,1!+9X%MO2SCqO3SCr!#@~'!+6wACr!'f8`!tB%tO2SCuQ1MQCt!%9MFCv!xvMC7!}j<!}K?C8!}K4FQ!|m/C:QCEf8!tWGCp!u^$!#6EBC9!zDAC:!y[1=QCD!%cA;!+N5%!#Q_'!%bs&>wQ:5!#QI'Q!&E;AO!%_Q-SCw!'v;;:P!sP1xO4O4SCy!#O~B!#xuB6a!#NN+!#IVB!#NkD!{zC:V!#w3,Cz!suC!'tV,!#K9PC[Q?0O7SC{!sg+!tiC!v#/!#Jja!%S8=Mf!#nU&q!#ld&!#Hx/!+be%f2f3O3SC}!#G7+C_!#Hz$SC~Q1IQC]f9O2SD0!+7t$1K!#FUE!#F1<!%Om-!#8v+!'hX$D1!#xz0!#mr0!,<22`!#AM&D2O2f2f6fCp+03Z!#9j$;SD!&7y01M!#8&%C<!#8&$!}K5=!}K1>QCC!#@j6m!#8$~!#8$B5lO2SD4O3SD5!{E'D6!soAD5!'w:a!tB$7O2SD8Q1MQD7!#8$FD9!#8$L<R!#8$X>!#8$3B!#8$0!#n$'!#At/!,Of,^O1!s0,fE!#At&!sB,!#At'!#HB&!#At<!#uf&!#At5!sv+!#At'!s8-!#At2!sn'p+05[!#At7D:!#:KI5l!#AiDC@!#:KAAO4eQ!'p+$C5O!'p+,!s$1!'n\+!s]$!'o7'CLO3O4SD;eQD;Q!'p01`QChO3!sS&CAQ!#sR1!#sd'!#t9'!#ts+!sJ+!#uX&C6Q;l!#Lr&SD<!s1,=!'pL0`QChQD=O4SD>eQD>Q!'pG1c!$O^$D?!'pG7c!$N?$D@!$N?$DA!sG6uO2SDB!$NB$DC!sG6xO2SDD!$NE$DE!sG6{O2SDF!$NH$DG!sG6~O2SDH!$NK$DI!sG572O2SDJ!$NN$DK!sG65O2SDL!$NQ$DM!sG6!~Q$N!$NT$DO!sG6:O2SDP!$NW$DQ!sG6=O2SDR!$NZ$DS!sG6AO2SDT!$N]-DU!sM6CO2SDV!$N`$DW!sG6FO2SDX!$Nc$DY!sG6HO2SDZ!$Ni$D[!';y$D\O2SD]O2SD^O2SD_O2SD`O2SDaO2SDbO2SDcO2SDdO2SDeO2SDfO2SDgO2SDhO2p+01AQ;oQDAQDh!'pU$DCQDg!'pU$DEQDf!'pU$DGQDe!'pU$DIQDd!'pU$DKQDc!'pU$DMQDb!'pU$DOQDa!'pU$DQQD`!'pU$DSQD_!'pU$DUQD^!'pU$DWQD]!'pU$DYQD\!'pU$!uV$fK!'pJCSDi!vH,D?!$f#-!&<3]!s6$D!$%u0!&<L/SDj!#WR:DkQ!'p]4D@!th&DkQ!'p74DB!sD,!'p74DD!sb-!'p#3DF!sD-!'oY3DH!sD-!'oY3DJ!sD-!'oI3DL!sD-!'oI3DN!sD-!'o93DP!sD-!'o%3DR!uf-!'o%3!|Z$!sD'!'o%3DV!t$-!'nq3DX!sD-!'n^3DZ!t$-!'n^KDleQDleQ<ZQDk!yn%<]O3SDmeQDmQ;oQ!'fu$!'fT$!'f17aO1O2SDn!#D`+aO!'QU$SDoO2SDp!s[0!#DO'!,6:&SDqO2SDrQ1MQDqQ@{O2SDsO2SDt!t<1L!t<-u!t<$L!t<1vO2SDw!#3B%xO2SDyO2SDzO2SD{!'gIF!'_J7Q<sQ!'d,1!'\-3SD|!vJ$fQD{Q!'d00Q<xQ!'`Z2=!t69}Q=0!'DL0=!t75}!t-$iQDzQ!']BG^!t:8=2Q!'Z'5^!t=5~Q;oQDpQDy!s/$nQDo!t=2!xe+c!#JG&E0!s8,p+05\!tQ94Q!'WS3cO!'WS+!sc9O4SE1!tY$tQD!#7m$rQDs!#TL5!#Ie2!+J4D!%l^:F!$JuG!'04,;F!$I}W!#P5/IQ9lf2O2Q>^Q!'/1&!#O#9!#Ns+43Q9F!#Na$9DfAp+03]O6!wC5!vGzQ!#ScF!&kk+E2!vtP!#TgF_Q1rQ@{!'_K,!wNdf2!+<<$!#s9$Q>^Q1Mf2!t3$!w\NE!w\@O4SE3!{3$w!|i$oQDuQDv!|x6L!|x/!s5,p+05^!|uGL!|u-!sc>O!'aJ$SE!#?u,!#74/!'aL'd!#?oVa!#?o+q!#?o/!%pY/SE5!#?o:E6!'al$E7!#wy$E7!'aC9E6!'al$E!'b=%E8!sO>kO2SE!'b=%E9!'al9E6!'al$E!'b=%E:!'al&!sO5@zO2SE!'b=%E;!zX%!sO7C?O2SE<!sO&<!'bf4O2O2SE=eQE=eQ==QE6Q!%cV$!%l=O@!%i{$SE>!s@3C?!'bJ$E?!%d?1SE@O2SEAeQEAQ=FQ!'b6'e!xgWb!xg+9B!xg0!%tr/SEB!xg:!'bV$ECeQECQ;o!'_v+d!td&!%]_\!td%D!td0!%]x/SED!zM<EQ=NO4SEFQ!'a[-dQEEQ=RO4SEG!s?5!'at12M!'at$EH!'at$EIO4SEJ!s^A!$JU$=PO3SEK!s^&LO4SEM!s^A!$Ie$!s^%N!s^&OO4SEP!#Au$EQO2SERO2SES!#Ap$=XQ!'c$&Q=[Q!'`V2?O3SET!#4-6]Q!'^22?!#yU1E!5#g%!$'6&Q;CQEE!'^5$EV!'^50EV!'^5/Q=`!w&$!'^0+Q=b!&o/+!wG%!']]%!s1%!&ny3EFeQ;oQEGQES!u_$fQ=g!$i&~!$i&94!#G6&EW!'XE$E!&6=%QEW!$i,1@1!$hv5SEY!$hy+!&Yk&SEZ!#8H&!s>'!$h|$@3!sb1[!$hh\!#?+8!$@24!#o0,PO4SE\!#o/-!#oV34QCwO4O4SE]!#?uB!'LOD!#noD!#mx[:lQ!'2gG!#n^;:pO7SE^!sg+!'M;&O8SE_!#n7aB!$h#7!s%%!$53&3!&y'&!'M>+!#n8$!#nQ1E!%&X$JQ:wQ;8!'MK$Q!#n?$8!s0%;4f:O2SEa!t',5!'M_>!s|$b!#nTL!s+$E!$5;->!#K9'c!'N72!sG,5Rf<fTp+048p+04Tp+067!'-,/!$heGSE!sM%!$hh~!$hh3!&hHP!$U'1Ee!$W}2k!$W}->rO2Q>q!$>4+SEf!$X$+!'DX'Eg!$X'/>s!#@3$>s!$;K/SEh!$X-+!'D|'Ei!'GT8m!sG+j!#8$$Ej!$XC/SEk!$XF+!sS,l!$XI5nO!$XI3SEm!$XL+!sF'SEn!$XO5o!sD+o!s8,!sn,p!t6,!sP,!sh$>FQ1!&du~!&du3!#Nw-!$DJ8!$TP2!,VR'!&b_&:IQ>w!#@M%!&bQ5!$X$&@=!$UV2!$$K+SEr!#80HOO4SEs!,NH2S!,Or:!&aQ-Q!s\+!sv'!s66N!#dS'Et!#8nC!'DfZ>~!#7D%u!sgC!'AkD!#9yD!'A`\sQ!'A3/!#9yTuO7SE!$}J+!'A4+SEw!$Lzh!#:1G!s%$!,9^$;4f7O2SEx!&T++!,9E$?9!s?%y!}\'QC^Q;:Q1If<Q!$KE$!+=y$!sl$;f>!#Di&f7!'<W+!#:,<z!sA8!$HrG!#:E<E!#:E'{Q3KQ!'A?-!sH,!$HO'[p+01np+04[!#:a$@SE!#8]$!#GW%!s+$!$H>~!$H>~12bSE}!#Ig8dO2SE~!'AV0E~!'AV3EE!'AV/!'AH-dQEEQ!'A:&!s1%!#Ig4G!#Ig$JQERQ!+$F'2NO2SF0Q!'A:~!'A:5!$=W'!'A:]2M!#BA/!zk'!'A:0;O3SF!$%00!#N_$?AQ!'>o1!+,j1SF2!wu9aO2SF!2Pb$!wu+F3!'>r3EEQEH!'>r5EI!'>r-!#Ni$d!sB-SF4!x6+F4!x66J!x6%MQEQ!x6-VO2SF5!t]&2Q!'LI,F6!#O=~!#O=,EXQEYQEZQ!#MmNQ=jQ2NQ2PO2QF0!'uy+2Q!#4^1-0!#6=;!#NC>E\!'[PFNO4SF7O!$hF6!']J'O!'\~0O!'v:~!&iK$XQCqO3SF8!$?G2>YO8!#<hd!$bN\!']R%f!-DE+!#Os]:yQ:p!$eM_s!sdE!#=},!#Px+O!'X5hB!$ch,!zd>!#Q1,!#3B%!#Q1'!#Ps$C]!$b'$!#P}&3Af5!,6U&F9f9!#=s';!#Q9'=O2!s~,6!#Q+A!#=tQ!$_\5!#=t-?!$_P01M!#Zr+?!#JS&F:!#Kk$F:!#QX2?O1Q2Qf1fUf]p+049p+04Up+068O?!#7,,!%;AMSF!#>a$!#QZ~B212|i3[!'uU'!&j]$!#>V$}Q8z!#4z&SF<!':e+2NQ!':e'2Q!'7J$!sN+=!#Q@,F>Q92!sA,?!':e/F!x[$MQF=!':e0F@Q96!s[,A!':e/!s[%JQF=!#Px0FBQ9:!s[,C!':=+2Q!#Pb-FDQ9=!sN,E!sN,F=Q2N!sN,F!s_$!s=$1rQEeQEfQEgQEhQEiQEkQElQEmQEnQEpQ!#PZ~!#PZY!$QE:@=!s8'9Q:6!#P,,!#P',FG!#9p8s!#`xA!s6D!'n^'SFH!#z;Y>~Q;TO7SFI!#6^C!#N]9!'#nIF8Q:VQ!'jp,!#:>{?0!#O^G!#b:,!#O?&SFJO8!#b:}IQB|f4O2SFK!&|+/4Q2M!&|+-2!$tf$SFL!#O4+|Q1If8Q?:O2QEaQ!'h^6SFM!#7iK!#NS2!#NA'K!#N=3!#N;&!#N6&<SF!#MX$!#N6~!#N6~!#N62FO!#I?7C7O2SFP!#N60FP!#N66EK!#I?6LO3SFQ!#IB;!sE$R!#IB+R!#IB5M!#IB$P!$%5%!tp%5oO2SF!$y%%Q5n!#IB-T!#IB~!#IBb!#6Y9!#Hl1!#o@D!#G_eD4O3SFU!#G_?!#m~~!#m~-l!#Cs1!#ljV!#lX?nfI!#lXfF!}A%!#lX~!#lX48z!+Wa'FW!#Ai+5m!#Ai+5n!+7z%!sN'X!#Ai-YQ92!sA,Z!#Ai0!+Pp%FX!#Ai1[Q96!s[,\!#Ai0X!#Ai%X!#Ai1]Q9:!s[,^!+7o,n!#Ai/_Q9=!sN,`!#Ai,XQ5m!sN,a!s_$!s=$!#Ai~!#Aiz!s%%!#j8,!#haf!#hBD!#@6bU!#@6:!#fr~!#fr;!#fh-!,y9$lO2Q!#fe,!#eqlQ!#d}~!#d}~!#d}9Fb!#=m7<RO2SFc!#=m1c!#=m7N!#=m6OO3SFd!#=m;!sE$!$0&+F!$0&6Pe!$WL/Q!'w|'!sr$!'w_%!'wq3EI!s/'L!s/'OQ?GO3SFf!$6?&SFgO4SFheQFh!'8q&!'wl?!'moD!&Xc\!s6$>o!$8J/!&X|/SFi!$8J9f!'x/1!'wx6!'wn=FjQ!'wO'!'w''?PQ!'w4:C7!'wa2FkQ!'wa=2M!'x^&Fl!sN<<R!s{4m!s{?5l!'x^&FnQ?QO3SFoO3SFpO3SFqO3SFrO3SFsO3SFtQ!'rrF!&nx\!$=M$H!x%0!&o9/SFu!x%:SFv!'s:6FweQ!s&'!zW%FjQ?OQFs!'s:+?bQ!'rH0?fQ?gQ?hQ?iQ?jQ?lQ?mQ?nQ?oQ?pQ?qQ?rQ?sQ!'mn[?uQ?wQ?xQ?yQ?zQ?{Q?|Q?}Q?~Q!'k?:!'gs&SFx!'kB2:!$+v-@6O2Q@!%Dm,SFy!'j|+!'gw'Fz!$+v/@!$HH%@7!#4:%!sb'{!'jm+!'hC'F|!'jp8<!sG+}!#@9%}!#@91~!'js+!sS+G0!'jv5=O!$+v4G1!'jy+!sF'SG!'j|6>!sD+3!s8,!sn,4!t6,!sP,5Q1rQF:Q!#@W~!#@W5@8Q@9Q@:Q!'j,0!#=/8!s%/!%]02!-W`'!-Ul'0!+Ls?B!s_3!%\G'>x!'hS8!t?2!-X339~Q@>!t?=!%\Q'!$/#,!$-X&!$-Z6G6O3SG7!#]Z7!$-Y,!s<-!s+%@Af:!#]v,!s2/4!sO0!'h7$:O2!sJ0!#p[1!'iZ=@?!t7<!s2/!'iZ6@@!sU2:R!s\1O4O4SG8!#F7B!'g~\{Q@EO7SG9!sgC!'ewD!'d\D!'c/[@MQ!%V`F!'aFD!%]8]_O2SG:!%]82G;!tcDO!ukZ!#VNEG:!$_\&G<Q!%XL/!'aJ-SG=!#sWg!%XM,35!s+$6i3\5__x1!%}o$\!#J~P!s%/!%XN'!-E4,:!$Ee$!#7W+>Q1If;Q@TO2SG?!'aS/;<!'_%1R!'`L-SG@Q1IQ;>Q1Mf:!#Ss%SGA!#LK/9!%Y,'@Uf<O2SGB!#LU'1IQCcf@!'a4-;!sP$Vf=!%YW3:!$H20!s<&=!s<%1IQCbfE!#vG'2Jf:!%W/$GCQ!%W2$JQ2JQCd!uG1GCQ!%X|$<f:O!'aJQSGD!sGA!#NpJ!'aY43\!#O04!#w,-V!$5{&GEQ@XQ!'af2!sL,!'ap6flp+02?p+06OOGSGF!zi$!#P/E3!'a:$!sP$3!'`+$:!s+$!s\$3<!s+$=!sJ->!s+$?!s+$@!s+$A!s+$B!s+$C!sz-!'`t~!'`tqSGG!#Hr>Fv!'`w;GHeQ!s&'!#GS+PQFrQ!'\A@Fv!$3G$GI!'\D1GJeQ!s&'!sx+FkQFq!#HM22V!#HMaF<QF>QF?QF@QFAQFBQFCQFDQFEQ!#xU1!#HMLFxQFyQFzQF{QF|QF~QG0QG1QG2QG4Q!#Dc~!#Dc}!#B{+!-w?3!#Dl/6!#B{/Q!#Bo$K!#Bo'!#@,f!#?f~!#?f+!#`&a!'}D'CqO3Q:VQ!'|s,!sh+!#<Z|!#<QbG>QG?QG@Q!#;>32MO2Q!#;4,!#8}~!#8}4Q!#7~~!#7~~!#7~~!#7~@L!#7&A!%Yk7O2SGMeQ!s&'!#7++lQFp!'qw3!/W>$7wQ@[Q?VQ!+Rm`!%]]B!|h%Cr!+R5'!%LfRCu!#Am&t!+QX$!%LZEGN!vd<GI!%[x-O2SGOeQ!s&'!vW,mQFo!#\+3o!#:]bWQFYQFZQF[QF\QF]QF^QF_QF`Q!#qI1!#:]~!#:]~!#:]c!#Ud,!#9s~!#9s~!#9s\D4!#9s~!#9s~!#9s85l!#9s~!#9s~!#9s~!#9s~!#9saP!#9sA!%[^7O2SGQeQ!s&'!#6B+n!++l7m!++l$Q@[Q@\Q!+&x`!%_PB!|h%D5!+&x[D8!#9s%D7!+&xKGR!#9s>!%[H,O2SGSeQ!s&'!+&p$Fj!%Zp2!'f9+Fv!#sv&NQFtO3SGTO3SGUeQGUQ6RQ@dQGTO!+&k%!'eO+2!/aW&C?O1SGVO1SGWO1SGX!+&y5!s/5!sJ0!+'<+!s$%SGYQ2!+&c+!+'70!+'#0@j!sB=!+'C$C9O2SGZ!sMD@O2SG[Q!+']&!tZ,\!'n?+E@!+'`VeO!&'u3!&P@&SG]Q!#tb-!+rg/SG!7YX-2QFgO5O7Q!wf%_dQG_Q!++50GXQGYQG\!ty&Fgp!']F$!t{Of!#vM+I!ti0!'_b/SG`!vA/a!++U5gQ22Q!++P%5O1SGbQ!+$:'!++P-bQ2FO1SG!+%/'!++N&!++F'!++>'!++6'!++-'!+'~'8_QC7!-Al$Gd!s:&!++1+a!t;,1!'ur%<[g049kSGeQC@!y;$!sJ2@xO3SGf!x|1!s$/SGgQ!'>}%QGVQ!%<7L!%;~'E?Q!'xC+O3!%dQ$!'xG7EH!s/'K!s/'NQ!'xY'SGh!sh+!'xP0!'wj-FnQC@!'x%4F!&\F-Gi!sE4lQC9!s\6k!'x{,A0!v-%!%[8$9SGkQD=!#4[&RQ!'xL3!sF$O4SGl!#3^$A3Q!'xG'!#3F$!{,%!}-5Ga!{n&SGmQ!'xG+Gl!'xG$Q!'tX5GT!'tX5!'eI\!|%%KQ!|%/!'eb/SGn!x?-!$#P/Go!%mn&!'ts0!uj/Gm!'ts6QA@QGoQAAQGkO1SGp!'ti7QACQADQGp!#ui$`O3SGqQ1!%dR$bQAQO3SGr!#AM,!'fb2GoQGk!'G'1!'fH,!'iZ&GoQAG!tX&sO!'Gx%Go!sj%AJ!s@&tO!'s|Nk!wXWh!wX+>n!wX0h!wX1!$+&;GvQ!vj0!vM/!%g|$!6|=%SGw!vV<iQGv!vV5!&l-,k!#5i%!6~m$SGx!vp5vQ!vh-v!s|&!v`9!&mH;!'j$06p!'j$,SGy!u%$U!s+$!'iZ9!'A1%GzQ!'h9/!'gh5!x&2!'eu\!s6$CM!x&0!'f6/SG{!x&<|!x&=A[O3SG}!wy<kQG|!{Q6]!w_5|!w_/|!sb&!w_3!v+0!'e{\!{0%!%R&0!'f</SG~!v+;H0QGp!'rM,!v++APQA_O3SH1!v+<lQH0!v+6!'fg+!'qy&H0!v+-H0!sb%!v+2!z]=b!z]4!'fO&SH!va%d!s+$!'f%,GzQ!'dM/!'cy5!w>'60!w>Wm!w>+Ej!w>0m!w>0H3!w>:QGp!'oT,!w;,!'oK%6!+2h&H4!wD<!'eUd!s6$!#E2'!%:J'H5!uH0!'f$/SH6!y`<7!xz6!'em+!'oc&H7!xz/7!u@%!xz4!v52!'oZ&!0th%SH8!v5;!'fFe!xE%!$Bn0!'f_/SH9!u{<:!u{6!'fL+!'o`&H:!u{/:!u-%!u{0!{u=o!{u3!'f4'SH!{c$!'en$!'ef-GzQ!'d2/!'c^5!w50jQAuO3SH<!w+<3!w+&!'bB\!s6$>G!w+/!'b[0SH=!w+<>!w+6!'d5+!'lp&H>!w+/>!u-%!w+2!uJ-4!uJ&!'a}\!uJ%!#Ln/!'b>0SH?!uJ<@!uJ6!'cp+!'lv&H@!uJ/@!u-%!uJ-!yN<!'_F,!yN'!'_F&SH!&,}'!uE'!2St'HB!'l_+HC!yi$6QHBO1SHD!yw0!#>S+!']Y36!&<Y&66!''M1SHE!zU-!']\7!2Sv5SHF!#7u4!x4'!%gA%68!x4W5!#5m3!%Ws+H!zj15!xF1H!xF:!xC6!'_L+!'kv09!u$W6!u$+@1!tn06!tn1I!z6<J!yg/Jp+067!yg1!y[/!'e$+!'k|$5O1SHKp!'e0,SHL!'k|&SHM!sd@!up+:!upW7!up,!&+~/!s?%!up,N!up<OQGb!up+O!u;&!'lGI;!'h9%9!sN$!uN+>Q!v+%9!v++!-9:%!'lJ$HL!'lJ/6QHKQ!'lJ%5O!'lJ16!'lJ'HKO!+G>/HQ!|3&!'lM%5Q20Q!'lH%5!'lH$H!}r$R!'Ma%HK!sT$!u@9!6+>%6!6'x$SH!#J++!'lK%!6+9&pB!'lF&6f0O6SHT!sy;!2Zc%6!2Zc1?!#3~%!2Z\&SHUQ!'lDE!0z>%6!0z>3!st%!0z7&SHV!#4t2!0z:'H!0pP+SHX!#4t&WO1SHY!#4tJ<!#4t'<!#4t3Z!#4tB!0z<5SH[!#4t-!'kU4!wP/!ub&!wQ'SH\!ub3!60g'H]Q!'kH'H^!ub']O1SH_Q1IQ!'k&-!'jx$!#O#%H!'b|,!'j-4;!uu+;!uu,SHaQBCO2SHbO2SHc!$SA'Hd!u~0!'hx'!61,5SHeO2SHf!'hx&H^QHfQH]QBsQB5!%j&~!%j&9!0do&SHg!%j&$H!-Id&Hg!'T1:!0c{'Hi!%j<6Hj!%j<+!0eJ&!sl&!s;+!'T77O!sS&!sv1!'T7l!'T#D!'RlD!'SX,!'PQnBzQB{!%g$+HkQ!'OWTGE!'OH1VO1fKflp+04P!v~%!'OHSSH!$w{$!'OK~!'OK<;oQHdQHeQH_Q;oQB9QHcg04;3SHm!|x$8!#<H/>!#<HV;!#<H+7!#<H/;!#<H0!#c7;Hog04;QSHpQGgQ29O2!#wL$!&HW%f=Q29O1SHqQ6RQ1=!&Hp+2SHrO6QB9!'a:&!s?&QBrQHrQ27fB!su$!#9v$si3]1!#{2$]!v7$`QHbQ!u~&!//I&HoQ!tU&=!tU+Q1K!tT%=O1SHt!tT+!#5`$2SHuO6QH`!tS+!#lH$!'eS/!#63%!#;Z$SHvQHu!tm&=O2SHwf0!&03$!th&aQBC!th';!th4@!th,!#6n/@7O2O1SHxf=Q2@O1SHy!tz&HxO2SHz!0f:%!s{$HxO3SH{!u',!#:X/F}!t0$!u:1!#8--=!#8-'=!#8-+!#>1%Y!uQ&@!w@'|!uQ,B=QBB!uQ'<!uQ4D!w;5DO1SH}Q!w'$B=!w'2!vh/D!t='~!t=-?QBA!t='>!t=4E!t=,2FO1SI0f=Q2EO1SI!2Zr$=QI0O2SI2!vY,>QI0O3SI!+/1&I0!vE0!'i/'!#CA-I0Q2G!#CA%2F!#CA1I0!#CA'2G!#CA/!uO&E!uO&I!,1Z$]!uF'@!uF4I!uF'Wf=Q2IO1SI5!zm'WO2SI6O6QBA!vc'W!u00W!u0+I6!tH&I!tH'!$+?$]!$v\+!sP$I!'\3+QB~f1Q2_!'\--!sJ$!'\$%SI8!sa,!'[|+!s2$!'[t%!s+$M!'ZkF!'[eD!sL$!'[_c!tl$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$Xi3^4Hneg!tR$^!+iu$!#=R+!/1m$Q!'URx!'U@'!'X`'!'U5-!#6v2I9O3SI:!'U7G!'Ty'!'TS4!'T:-2`QC;Q!'T$/I;!sE'DQ<N!'T$8I<!tG4!'T$$pQ4zQC@O4SI!'To,8^Q59Q4zQ8bQ5;O1SI>O4SI?!t_'!'Tv'iQ6eQ8o!#|\'!t@-@!t71!'U9&GVO1SI!v<$B!#xI'3SICO3SIDO3SIEO3SIFO3SIGO3SIHO3SIIO3SIJO3SIKO3SILO3SIMO3SINO3SIOO3SIPO3SIQQ!'1/~!'1/4!'0u'!x~,g!x~>R!&46$IS!'0oDIR!'0o@I9!'0o/I:Q8hQIPQ!'/?KIR!'/?NIR!'/?/IT!te>h!te1jQIO!'/?/I9!'/?,IUQIUO3eSIV!sn3jO4eSIW!sq-nQINQ!'+}KIR!$\D$IX!'+}DIR!'+}@I9!'+}/I:QC6QIM!'+}1I9!'+}$IU!'+}3I9!'+}/I:QC8QILQ!'%KKIR!'%K>!wW?!'%K-!wW&KQ!vv/C:QIJ!'%KHIX!'%KDIR!'%K@I9!'%K/I:QI;QII!&P\5!#M;%!'%K:xQ:5O3SIY!'%N<!'$ZDBx!#MgB!%TBD!'#[f!'#<,!&UI$!$H^]!&~j<;KQC|QC}QC~QD0Q;4!#O%1!s+5!%H\CQ!&|l2JQIU!{t&C<O2!xl5I;!xl1<QIH!&|l6r!&|l~!&|lCpO2SIZO3SI[!$v,&I\!soAI[!&|la!tB$]O2SI^Q1MQI]!$DCE!#3FL<N!#3FWI<!#3F3G!#3F/I=QIF!&|d/!1N-/!s/+fF!&|b%!s@+1!&|a&!sI+!&|`:!1N{'!&|_3!'tK+x!&|^$!s7-!%ccN!0dN$3!sD$PO2SI_Q:DO3!sE'9!#3s%`!'6CH;Nf4!-SE$!&Ec5!'5~$Ia!#4JB!%t\y!{F$6EO2!$~K/!%dA$Ib!tAZ:y!'54$Ic!u&x`Q6a!05J,Id!$N\F7b!,iK%7^QG:O3!$Ng$!-OM+Ie!%d`O!u/:;FQE2!'7FkB!$Xn<H!0qw&6Ef3!%d\%IfQ1IQF!&4w$I!7>6$M!+0v%!$~g%3Q1hQ1Pf!3?=$3HO2SIh!%e#$1IQ!0HI&7!'W+H!%Z;LD1Q43Q6H!#`~%!35j+\p!&xt&!~S'6p!7Ze%3Zp!'U}%5Y!-O'0!/y,D!#@1,5p!#@1E@!#@1@I=!#:C0?QIE!#5:/!57s%Q5;p+02Q!'yC&;Q!#5''5;!#4}3!#:X2!~s&!~g+!}oF5;O2SIiQ:VQIi!}r'!z0:!tW+Q5;O3!,\h0Q6BQ5;!#64'!s1$!ttJ!%3A\!u$-!#<7?i!&lL/!uW?!%Dr&5!&dH%5;!{1&!1GU4!yVJSQ59!yVEI>!yVB?!#Id0>QIDQ!';/KIR!';/>!#Id?>!zv1@QICQ!#Ms3I@!sL1!#T:'Q!'8~HIX!'8~DIRQIA!vCBB!'8~+I:!'8~<!$]F'!'9-,I9!#V`&gQIQO3O4SIjeQIj!'9-4IR!'9-'I!0&s&!#WG'!#Wt'!#X-'!#XY+!#X|&!#Y6'I;Q!'8{+!s$'SIk!'9'2IRQIkO4SIleQIlQ!'0K~!'0K%!#A+'!'0@-!#W$3m!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0B>Im!'0BMIneQIneQ<ZQImp!'0B+IoeQI!/iw$!'0B3!'/k$!'/81!#H-'2SIpQ1M!yf,<aO2SIqO2SIrQDxO2SIsO2SItO2SIuO2SIvO2Q!'-3'IvQ!',-'IuQ!''{'ItQ!'&K'IsQ!&zA$!sx$!s/$pQIq!&GSa!#:49IdQ;G!'wH-F!&GEO1!#B/&!/jU%Q!0RV6f0Q3T!vQ+p!/r@=!#KRMI_Q:KO3Q!#K9>!#Jbf!#IiD!#IJ[:pQ!#H2F!%+-:[!&?l0<r!#H2oB!&?B?HkQIfQIgQ1If9QIhO!&he&!#?N$f5!/l\0!#GVa!s+$Ff0QE0Q3R!#G_>c!#G_-9p!7v+%3]!z3$p+05\O=!z8/O4Q!'&W-O!'&Y~!#9}-!'&N-!#9}3w!'&P$Ix!#C:$Ix!'&#9Iw!'&P$Iy!sO&y!sO>kO2SIz!sO&z!'&P9Iw!'&P$I{!sO&{!'&P9Iw!'&P$I|!sO&|!'&P9Iw!'&P$I}!sO&}!tr=GVO2SI~!sO&~!'&y8O2SJ0eQJ0eQ==QIwQ!$mjU!'&j/aO4SJ1!s@3GV!''+$J2!,hE3SJ3O2SJ4eQJ4!''-w!y<,B!y<<!'&}$J5eQJ5Q!'&}~!t[,D!zq=J6Q!'&B/^Q59!/f]$J7!'%&$J8O4SJ9Q!'%b0J6!'';$J:!s?5!/f12p!'';$J;!sw&<O4SJ=!s^5ELO4SJ>!swA!#xY$=PO3SJ?!sw&@O4SJA!sw6OO4SJB!''5$J!w=$DO2SJEO2SJF!/gR/:O2Q!/gD~!/gDE9O2O3SJG!%47+!#=dL!/gA29O!#XC-!#=f'Q!',U1!',+6J6!#wt$JH!sm&!#Ye$QJH!',+3J6QJ7!%|D5J8!&]L0J6!%|A+J8O3SJI!%|A$J6QJI!%|A4J9eQ;oQJ:QJFQ!',E~!',E5!&:j$!'+S1fGO3SJJ!$A0+@!7}a'SJKQ!&{<~!&{<;!&gG6J6!&gG$JL!&%H0JL!&%H3J6!&gG=J6!&gG'!s1%!wi5:!wi%=QJEQ;oQ>D!&g<~!&g<6!#n}'!&g<]5p!|6:!&g+1!&f\6J6!#|u$JM!sm&!w2'M!&f\3J6QJ;!|67<!|6><O3SJN!|6,N!wK6=!wK%>QJDQ;oQF5Q!&f>~!&f>5JJQJKQ!&YB~!&YB-pB!&Y5,!&Hw6J6!&Hw$JO!{f2O!{f7!&Hw-!&Hi0J6Q!&H[&!s1%!wA5>!wA%AQJC!#9=,u!tA+5t!tA,!wY~!wY;!&HU~!&HUzIZO3SJ!-TR'!~j'!&HU~!&HU;!~0%!&HU}tf:!&HUe!s+$!&HR~!&HR8!/nw%JQ!&HR,rQ!&HR+t!&HR%!sN'R!$YD+SJSQ92!sA,T!&HR/JR!#Jb$JR!&HR0JUQ96!s[,V!&HR/!s[%JQJRQ!&/?/JWQ9:!s[,X!&HR,tQ!&/%,JYQ9=!sN,Z!sN,JRQ5r!sN,[!s_$!s=$!&HR~!&HRz!&bY,!&aYD!&a:~!~[$JP!&H&:!&__~rQ!&_U35pO2Q!&_D,!&^wZQ!&^H~!&^H~!&^H8!#<L7<NO2SJ\!#<L1\!#<L6J?!#A$6@!#A$=@O3SJ]!#A$+]!#<e5A!#<e$B!&^B%FSQ!&]|~!&]|5!#A$%!&XL~!&XL:F!wZ:RO2SJ^!wZ2^!#A$7!&L2,!&K|0J6Q!&Kn&!s1%!wA5B!&Kn0!&Kp0J6Q!&KL$J8Q!&Kp1J<Q!&Kp1J@Q!&Kk+O3SJ_O4SJ`eQJ`Q!&Km~!&KmT!#Y:'!&Kb-!#Y:1!&KdaJa!&Kd>!&K@'!&Jy>N!&Jy2JbQ!&Jy>p!&Kv&Jc!sN=^Q59!sN+dQFpO3SJeO3SJfO3SJgO3SJhO3SJiO3SJjO3SJk!&KN~!&KN3!wb,u!#]v=l!#Wt%m!&KH1JneQ!s&'!z2%JaQ?OQJjQ!&'o@Jl!&'o;JoeQ!s&'!sz,PQJi!&'oAJl!#PZ%p!&'o1JqeQ!s&'!sx+FkQJhQ!%te@Jl!%te;JreQ!s&'!sz,lQJgQ!%q{=Jp!%q{1JseQ!s&'!sm+JbQJf!%q{3u!%q{aJQQJSQJTQJUQJVQJWQJXQJYQJZQ!#Br1!%q{~!%q{~!%q{d!&+p~!&+p~!&+pfIZ!%q{~!%q{~!%q{9p!%q{~!%q{~!%q{~!%q{~!%q{_!#7-A!$Pm7O2SJteQ!s&'!#6?+cQJe!%qx4r!&+mm!$T\B!|e%I[!&+m[I^!#E[%I]!&+mJ!#9m>!$F4,O2SJueQ!s&'!vT,d!&0C-!/]r&:!vS&?U!vSe!vP@!/[{$!#qp'!v}GJG!v}+!/[mU!/[c$?[Q59O2SJv!#Im+v!w8%!/[NE!w9=m!$Co-O2SJweQ!s&'!#>o+mQFoQ!%z]@Jl!%z];JxeQ!s&'!sz,nQ?QQ!%ws=Jp!%ws1JyeQ!s&'!%ws$Ja!$Ae8!%iZ+J!#Gp&?NQJkO3SJzO3SJ{eQJ{!%wy%JzO!%wy<!s%8G!4+P$!s$2SJ|!%x>G2`Q@!$p/'SJ}Q2!%x-d!%w{>G[!s4/!%x1$I>!%rC$!%xU>IAO2!%xR3!u+'~!%nP+J3!%xX`!%xF'!#IZ'!%x;/3O2QJ_O5O7Q!x&$K0dQK0!%x=1J|QJ}QJ!t^'J_p!%x=g!t`,`!uu0K1!%x4=!%x+9!%w|a!%wq>_QC@g04<UQ5<!$n5$!%wh&GeQIA!%wy$!%wf?K2Q!%wf'WQ!$0zU!$0i'J2!%wo1!%wq'J7!s/&!%wq'J;!s/&!%wq'J?Q!%wg+!%wiBIA!%w3'!%wS4JdQI>!%wS4Jc!%xH7Jb!%wj,G!$J[-9SK3QIk!#4Q&!%wi5!sF$O4SK!-q7'!%wi+!~q%!zY%!|?5K1!{B&SK5!$~F'8QK4!%wi<Jz!%wi}!{U,n!x-0!#Sk/K6!%w`8!ua/K5!%w`:K6QAAQK3O1SK7!%w`>K7!{,%`O3SK8Q!%wR?K6QK3O!%wRCK6QAG!tJ&!#;:$AIQK6p!%wR&!s@%:!%wR~!%wR;!wA,!#X-=K;Q!vS0K8Q!%w2?K;!v65!%vp5K;Q!v--;!sb&:!%vpD!%vHFAWO1O3!%vE~!%vE>!vu,{!vu><!vu5!%v->K<!z,6!%v-4K<!vu/<!sb&:!%v-~!%v-&!um,~!um>=QK7!%u},K8Q!%uo?K=!um6!%uo4K=!um/!#ew%!um2!y\0!%uG:!y\0!:$h$!%uW~!%uW7!vg+!%uL-!$C&2K7!%uN,K8Q!%u7~!%u7$!%t}'!tn,6!xW>>!x#6!%tt4K>!x#/>!t}%!x#4!u[+!%t]~!%t]0!u[,9!u[>?!u[6!%tT4K?!u[/?!t}%!u[0!zZ1!%t+9!zZ0!:_\$!%t<EK8Q!%t-~!%t-1!vU,=!vU>@!vU6!%s}4K@!vU/@!t}%!vU2!%s}}!uA,?!uA>A!uA6!%st4KA!uA/A!t}%!uA-!xn1A!s+$C!s+$D!xn9!-N$7!5Ge$!$cG$!%ro/!%rF~!%rF%H!xp5H!vU<!vR6!%r'~!te1I!x<>B!wm/Bp+067!wm0!%q?~!%q?6!u+,N!u+>C!%q6,KCp!%q68!%pO3HQQHRQHTQ!%mT1!%lm$!%lL$!%lD-!z=D!3gL$2SKD!z@%!%l;-!%kj6!%kB$!%jy$!%jq:!t78;!{N,SKEQHbO2SK!11G'SKGQHeO2SKH!%j%,KH!%j%~!%j%6HhQ!%h}4f_O3!$Nc+Hi!v?,!%d;~!%d;E!vS$!%d;+KFQ!%d6~!{?-!#O\>IQHpQK2!%d$4QHqQ!%ch&H!-2l$]!u<$E!%c@5!sm,!%c@,!yo/6BQ@7!%n,%O1SKJQ!%cR'KJO!%]x,:QKJ!-f$'!sk5F}!2|G&K!%cn4!{08=!{0,pB013Hg04=]!vX$!t/%:QKKQKD!%^`%1=!yD&2:O2!%HE;!we%!$o=$IY!%;:@E\!%;,'F7!1%D0!#x2B!':iD!#ht?@I!,I6/!$nhY!#j#@!-Cq4C!-Cq1!+1_]G<!+1_0!%:uH@IO!/}P,7bQ@F!2@P/O!+1;h!y+8!%J_-!$?E+f5O2!s/%6!%yI/!#xQT!#x3%!$Jw$!%s60>!{\/>O1!|?%G!33T$!|#+fT!+/e$8!#;U$!#xh$!#mf&8Q!%l|G!~L,!%l|&HxQHyQHzO6QH{Q!%k:C!sg,!%k:1Q!%k3,!%jiC!sl,!%ji&I0QI1QI2O6QI3Q!%i%:!s^,!%i%+QI5Q!%ho&!%h?;!%gm~!%gm~!%gmV_4Hpos!tR$_f0O1n200213H!t,%2!t6$!s'$i3`2b!t5%`!s+$!-Vc$Y!s[$1!sZ$12!sZ&13P11133!sN'2120Q!-B|E!4xb%5!4xb85!4xb$5!4xb9!3WP&3SK!4xb3K!4xbD5!%-L3!3d6-!4xbM5!4xbCei3a5RD15!/z|$ai3b3HwL!s3$bi3c5Hw3!#?{$3ci3d4Hlen!s4$di3e4Hbsu!wA$ei3f4Hw3!s~$3f!y27!yX/i3g3Hsx!sS$g!sS?2132i3h4C17!to%hi3i3C9!#35$ii3j4C!u2'ji3k5C59!s^&ki3l2Q!t_%li3m3Q1!$0O$m!{F+0!tl;n3Q2!0-k$n!-MoDo3Q!#7k$3o!unEp3Q2!$1x$p!t$Eq!-{t$013q!sSEr3Q2!#3<$r!sSEs3Q2!#@&$s!u&Et3Q2!vf%t!t$Eu3Q2!/]o$u!sSEv3Q2!s3$3v!sSEw3Q1!03:$w!sSEx3Q1!x0%x!sSEy2Q!t#%y!sREz2Q!s~%z!zvA2bi3{3A!1=Y$3{i3|3Wao!s3$|i3}4Wlb!#F`$}i3~3Ww!s3%~i403US8pB2140i413L5!yE$41i423L6!xP$42!tvD433L7!w{$43!sSE43L8!s3$44!sSE53L8!uy$45!sSE63L9!u7%6!sSE74L10!uX%7!sTE84L11!uY%8!sTE94L1!z&%49!{YD4:4L16!u[%:!t&E;4L17!u\%;!sTE<4L!$=\%4<!sTE=3L1!sS%=!u,E>4L16!u[%>!t%E?4L14!w5%?!sTE@4L15!w5%@!sTEA3L!#4<$4A!u,EB2L!w2%B!sREC3L!#9\$4C!tTED3L4!t$%D!sSEE3L4!vZ%E!tU?!~9$4F2G!tT%Fi4G2G1!s2$G!s^+!#9P52132i4H3_H!s_%Hi4I3SST!s3$I!uoEJ3SPB!sS$J!sSEK3_H!tb%K!sSEL3_H!uo%L!sSCpB013!t{FM3SSS!sy$M!sSEN3RTC!sS$N!w?C!#C@E2!6w:%2!6w:82!6w:$2!6w:92U!#C@'!/fG3K!9@$E!6w:>2!6w:M2!6w:Ce!y\'O2A!#3#$O!z=?!w1%P2A5!sR$P!sRC!yS2!sL?!yLlQ2A!zs%Q!sRER2A!zr%R!yJg!&Vn%29!yJ98O!sD-!yJ58!yJ+!5,X3K!5,XD29!yJ?9!yJN=!#IdD4S3HHIpB214Si4T3Hfl!s3$Ti4U3HKF!s3$Ui4V3HIN!v~$Vi4W4HOU!#4W$W!yzEX5Hstrm!sU$X!x7EY3H!#5-%Y!sSEZ3HHD!sS$Z!sSE[3HPV!sS$[!sSE\2HW!sR$\!sRE]2H!#53$]!sRE^3Hsp!sS$^!zgCi4_2H!#5_$_i4`4HGR!vd%`i4a2MF!s2$a!tAEb3_H!~p%b!sSEc3_H!~q%c!sSEd3_H!#=l$d!sSC!y>Ee3_H3!ss$e!sSC!sL$H!syEf2Zs!sR$f!sxH!#;bC!sL$!#55e2!sr'ei4g2MP!s2$g!w6Eh2M!z#%h!txHH!sLH!ul~!ul1!u:%i3Hsc!sy$i!sS'1!{g<j4El!42b$4ji4k3Eh!s3%k!xjEl3Ew!sS%l!sS=i4m3HS!z4%mi4n3HRZ!s3$n!t/Eo2H!#4V$!#U='!#V?6!u>%p3Hsn!sS$pi4q3H!uJ&qi4r4Hstr!s4$ri4s3HRG!s3$si4t4HSPL!s4$ti4u3HA!~Q%ui4v3HDI!s3$vi4w1X!s1$wi4x1!#3$$xi4y2m!#<'$yi4z4reg!tA%zo").
Qed.

End Walk.
End FXG.
