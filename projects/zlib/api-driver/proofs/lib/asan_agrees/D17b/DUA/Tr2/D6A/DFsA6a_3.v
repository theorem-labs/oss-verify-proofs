(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 820b3811641392b02770ae59275abd77 *)
               
(* pc-inflate            (ASan deflate side, footprint form;          , the fast lz arm): deflate_fast on the dsl ASan
   image, back from fill_window (f + 0x180): lookahead's shadow and value, flush, then need_more (f + 0xef8), the break
   (f + 0xf00), the dispatch (f + 0x324, lookahead < 3) or the insert (f + 0x1d4), the loop registers reloaded on the
   last two. DSlA6a_3.fillr_blkL's shape. Kit: DFsA6a_1's (                    ). *)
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
Ltac2 kr_t_DFsA6a_3 () := KReplay.lz_vm "#%1HC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DFsA6a_1=DFAST_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp5FRETL!z=25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!|t>Z01C!zpr<ds_lookahead!te<3mul!tf@2!tfs9ds_w_sizeC9!t$T2E17BitsLib2BR!xIg6Segs6a8s6a_segs!~7rFd!v^s>ds_lit_buf!vc$!t~qRZ!x^xindow!t$s7ds_prev!s~w!|C$!s~vstrm!#3E72eq!#:v-!}@60!#3$vhash!}C$!tc:x00I!}]U4LibA5ExecF7mstepsF00C8!u5UPropExec4mkstK!#>WC!#?l,!u<-4True01!#34m7s6a_romC>!#9Rl33FXG4Walk9fillr_pcL!#@v;4bool00!tNy8!tN%goK!tMA1!#<Io6IREGSL!tBB2!tBqT!tB$!#:#X9SymEx2Tac6reg_in!u1=list!#F|-!sF81!|/`getr!#<?`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!#5Qe9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#GX7notK!#O0B2!v2`5cell!xUc8p!#@O%!t{<3na!~>?!sE$!#IWf6ZIface7arr_len!sxrge!~[c6p!#Bo$!sldhea!{/[Z!#47&z!#47k6p_strm!t_b9zsl_input!#:bf<DeflBlkApi6a:zsl_outA!#SGh!#J-+6RZmisc!s{q3CST!uyt5rod!uts3GDo!#S@<sub!t=q<region_facts!tF=pow!sC=ad!#UB<2lt!{%b6zp_out!t0<6of_natC!#7{;length!#L7r:cs_out_!#Oru<cs_avail!#AQ]!v\'5zp_in!tps8cs!#3\l!zK,5dsh_K!szq9dsh_flush!s~g!#aq,6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!~A&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#C}^!{J'8z!#Dm&!#NffRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#JZ75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje1C!#`c?7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#Ra_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!#GC<div!wig7TrApi6a6ubt_S8!#BVqUBT_!#I:<6modulo!#>$Y@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_ao!v~q8apart_ijC4!w%&9micromega;ZifyClasses;rew_iff_rev!#9x2Peano2lt!siB5mkrelI!#[\?!#~o34Znat5Nat2Z6inj_lt!#o:72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!z:;>pow_po!t#'I!#pz<!$%=<:pow!tgJdiv!tg1!vh<:comparison!tI>7!sL%eI!tF5:ZM!x/,!s\$!y~$!$3/=!#ky$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#cHY:FillWinMem5apar!#YE,5Lists7ListDef3nth!xE=prod00!#71^!#_A%_free:zr_!#Qr%K!tAA1!ulZ!#vL$Expr2zw!#8Bf4DS6a>ds6a!$4vE8eqb_spec!vo<7reflect!#3h=3eqb!#^:;4andb!sa=lt!sC?e!s~>neg!sa=8lt!uNB8BoolSpec00K!z#:6Forall02I!#E_X!xI%8sidecon!zTY!sn/c_deno!#_uY!#}M+3mkE!vu<3app!t/c6NoVa!#t,Z!sm,2F0!uadF0'K!x'i5K!~>c4expr02!snj3!snj:!snj1!w-j1K!$N??5Instr;branch_!sX$2!sXT5!ync=symex_read_le!#ZH78eq_ind_r!#4R;9mod_small!#CB<div_mo!#7f<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#>I4!#J&-9and_morph!sOB6eq_if!$%g88!#KV$fl!sjCmkapp2!sLB3in!#Ls68ZifyInst7Inj_Z_Z!#LTDappK!#Al?!#G{/3!#D'C5Psatz06!sOK4!#EH=3Pol!$V\>1Z!t_M2!u\N2!s{K5!sOK7!tLN1!#K_?3!sD@2!#K_E8!sJF7!#I[H!#JME2!sIE3!sIE5!u&F5!u&I3!sqF6!t`E4!smF!uOF7!#T875False!#Qy3!#V=%or!$Gw`3rdn!#I_ded!$7fC1!$bf:?!s<26BvBase=bytes_le_to_Z!#\&g!#b:$Sym6sh0_rd!#GMB1!#F]_9scs!#F^h=!t^%_of_rev!#\573an!#Np[!t7,7pins_okI!#Axh0!yoevv!uJc8vb_go!#I4e8f!soj7rg!so$!#NC_6!#Ts$!#qrW!sl5!{Pa7flat_ok!#NB<s!#Y:Z!tv'sok!t/@fs!|td8!w]&!xNW!$X6,6acc_in!ska<rng_acc_litZ!$U3x3FRf!t$y4FRsd!u'|!}5Z7!xV%F7accs_ok!sla8run_acc!#}jh!$mk'dfsCA!{-c;entry!$tN$!u\a<symexF!#d}$!#3n_9sym!$v0%1!#5M`s!uT$!$bkW!t]8!#]Y`3run!$f&=N00!$%M@;bv_unsigned!sPA5bv_eq!#7M`reg!{a]!wG+_reg!#;Jdchang!$WKZ!sn-sr_pi!$Z_Z!uJ&5sr_i!#:?ainv!vyc4s_pc!sh`9mem!#EI^!v-+_log!zNA4BvWf!#zp9x01!#XE76!#\0$!sB89False!sE<8eq_tra!xWb6s!$X']!z3,:!$fe$_su!#kv>e!#kv$!#`ZS!#uc+4Bool!s'$<andb_f!vA$r".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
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
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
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
Lemma FRf : rng RNG (sp - 5040) 5040.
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

(*             (C5 relabel): r2's image-shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals);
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a in H.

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
  unfold DFAST_FR6a, DFAST_FRAME6a in *.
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
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L136 & L128 & L208 & L112 & L120 & L48 & L40 & L32 & L104 & L8 & L16 & L192 & L200
                      & L24 & L144 & L176 & L168 & L160 & L152 & L184 & L88 & L80 & L72
                      & L64 & L56);
  unfold cell in L96, L136, L128, L208, L112, L120, L48, L40, L32, L104, L8, L16, L192, L200, L24, L144, L176, L168, L160, L152, L184, L88, L80, L72, L64, L56;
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 320) by lia; assert (HB1 : sp - 320 + 320 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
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

Definition fillr_pcL (X : deflate_state) : word :=
  if (ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (AddrA.f_deflate_fast + 0xef4)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrA.f_deflate_fast + 0xefc)) : word)
  else if ds_lookahead X <=? 2 then ((waddr! (AddrA.f_deflate_fast + 0x320)) : word)
  else ((waddr! (AddrA.f_deflate_fast + 0x1d0)) : word).

Definition fillr_go (X : deflate_state) : bool :=
  negb ((ds_lookahead X <? 262) && (flush =? 0)) && negb (ds_lookahead X =? 0).

(* the registers fill_window keeps (FRETL) as pins: S = var 32, SP = var 33 *)
Definition RPINSL : list (Z * expr) :=
  [(2, EVar 33%nat); (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3); (19, EShr (EAdd (EVar 32%nat) (ELit 172)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 160)) 3); (24, EAdd (EVar 32%nat) (ELit 180));
   (22, EAdd (EVar 32%nat) (ELit 5900)); (9, EAdd (EVar 32%nat) (ELit 152)); (23, EAdd (EVar 32%nat) (ELit 96));
   (26, EVar 32%nat); (25, EAdd (EVar 32%nat) (ELit 172)); (27, ELit 2147450880)].

(* lookahead's shadow and value, flush, &sym_buf, and the five reloads; the exits read only the first five. A load the
   run made before from the same address takes no entry (symex reuses it): the second shadow check and lookahead
   re-read *)
Definition RRDSL : list (option expr) :=
  [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 35%nat);
   RVal (EVar 34%nat); RVal (EAdd (EVar 32%nat) (ELit 5888));
   RVal (EAdd (EVar 32%nat) (ELit 128)); RVal (EAdd (EVar 32%nat) (ELit 144)); RVal (EAdd (EVar 32%nat) (ELit 140));
   RVal (EAdd (EVar 32%nat) (ELit 88)); RVal (EAdd (EVar 32%nat) (ELit 80))].
Definition RRDS5L : list (option expr) := firstn 5 RRDSL.

Local Ltac fr_end :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [ first [ intros Hgo; discriminate Hgo
                   | intros _; unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr ] |];
    split; [ first [ intros Hgo; discriminate Hgo
                   | intros _; unfold DFsA6a_1.TREGSL, DFsA6a_1.FRETL; repeat split; reg1 HR Hfr ] | fr_weak Hfr ]
  end.

Lemma fillr_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETL regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x17c)) : word) m s6a_rom)
           (mkst R (fillr_pcL X) m s6a_rom)
    /\ (fillr_go X = true -> IREGSL R)
    /\ (fillr_go X = false -> TREGSL R)
    /\ (forall r : reg, reg_in r [1; 5; 7; 10; 11; 17; 28; 30]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_3 ()) [] "#?>\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg008:S1Ef2f1f0O<g009RS1F!s]:Q1DQ1Ef2O8g00:fS1G!sO%5flush!sI$f3O4g00<8S1H!sC%2spf6O3g00=KS1Ig00=fS1Jg00>BS1Kg00>`S1Lf4O1O2Q1JQ!s2%g00@=S1Mg00@ZS1N!v]/Og00A8S1P!ti$O1O2S1QO2O2f4Q!uvH!u?&7f6f5O<Q!td$BRS1Rg00CSS1SQ!t?&!s%/1!s+1!s//!s5+!s8%!tu&TO1S1UO1S1VO1!s$,S1W!s,%X!s</!s9%Y!tG:1Q!sT7Z!tu=!s/%W!sZ3!s^%[g00Dg!v:=O6S1\!v_1Q!wP$F8S1]!w;&!tJ$!{/$^O2S1_f7f6O;!vj%GWS1`!wNM8f7g00HhS1af6!xi$JBS1b!s2&KZS1c!s2&M2S1df6O1O?!t8%NJS1eg00NdS1fQ1Pf6O1Q!y/,3Q1IQ1eQ1fg00OBS1g!sG%g!sG-eQ1fQ1]!s?%!uT'O3O2O2O2g00P_S1hQ1>!s%$Ig00Q9S1iQ1Sp,3RNGg00RAS1jp,2fxf;g00SBS1kQ1<!wd-!y=82!y[71!vs&lO1S1mO1S1n!x#,o!s,%p!xC7qg00SeS1rO3S1sf9g00TAS1tO5Q!tk'0g00UTS1uf8O1f9Q1tO5O4!vA%g00W4S1vg00WTS1wf8!w7$Y3S1x!}t$YSS1y!~1,1O3S1z!#43$!w''vQ!s^+ZgS1{!s^$[GS1|!s^2}!s^'6Q15O1S1~!sf%g00\[S20!tx$]bS21Q1~Q1kQ15!vk$3O1Q!uW$22Q!sB34O1S23!sE&4!sE4!vy%!}P%25O1S26!sR&7!sR42!st&8!t=+9!sv7!sJ$:!sJ+;!sJ78O1S2<!sJ+=!t:72Q!t_%>O1S2?!sR+@!sR71!sR&AO1S2B!sR+Cg00^BS2DQ1~O1S2EO3!s$1S2FO2Q1{O3S2G!w3$=g00^bS2Hf2f1O2S2IQ2Hf=f1O2O3!wf%i201rpB1120!{t%i211RpB0121O2f0Q1RQ1SQ1YQ1ZQ1[Q!#3;4_f9f8!~t$Q!~oO;f:Q1af9O1Q1b!s,%c!s,%df9!~[&!}o'P!s?%!~Q6Q1g!sB%!~L79!~L7!tvS<f;Q1af!xr$b!s,%c!s,%df:!tv4:!tv>:!tv;:!tv5Q!#4=,Q!#48,!~F+?Q1sf=Q!~Z1Q1uf<O1!s>&!~U'!}k&!z`$xO3Q!~18!sD${O3Q!}o,~Q!y]'Q!yO%A!yO/!yJ/!yE/!vyN>f=Q1a!tI%b!s,%c!s,%df<!vy4=!vy>=!vy;=!vy7!s{->!s{>>!s{;>!s{3!wtDCQ1sfA!wt6@O1!s>&!wt2@!wt@@!wtFE!wtG!u~'@!u~>A!u~;A!u~5!s]-B!s];B!s]1!v[DGQ1sfE!v[6DO1!s>&!v[2D!v[@D!v[FI!v[Mg!sw%!u`7E!u`1g00_c!#6LCGfFf=!#F0&`hS2J!sY/f!#H^%1pfFO8!sK%b3S2KQ1S!sB%fF!v+$g00c=S2LfFO1!s5%dTS2M!sM'p!sM,e]S2N!tY+fG!xm$g00fdS2O!sz%g00ghS2P!y0%2OfGg00i0S2Qp,1pO1Q1_O3!#9f$j=S2R!uy$A!sw&0O1g00jVS2SQ1@O1S2TO3O1S2UQ!sP'!w6$1Q!s?%!#:7&21x!w@$!w>$!s$,!tP$!v21H!v2+G!v2$Q!v,%!s=$fG!y3%2LfG!v$$Q!u{%H!sV&!sC%!uv-H!u[+!sf$Q!ul-HQ!ug3Q!u;/J!u;4!u65!{TDLQ1sfJ!{T6IO1!s>&!{T2I!{T@I!{TFN!{TF!w92J!w9+I!w9/K!w9$J!w9+J!w9/K!sV$J!w95K!w$+K!w93K!w9AM!w9H!tl'L!tl$K!tl+K!tl/L!tl$K!tl5L!t[+L!tl3L!tlAN!tlD!x}DPQ1sfN!x}6MO1!s>&!x}2M!x}@M!x}FR!x}G!vo$N!vo$M!vo+N!vo/O!vo$N!vo5O!v^+O!vo3O!voAQ!voF!tW$O!tW/P!tW$O!tW5!tF,P!tW3P!tWAR!tWB!xFDTQ1sfR!xF6QO1!s>&!xF2Q!xF@Q!xFFV!xFGL!sq%!vZ'!~B%R!vZ5S!vI+S!vZ3S!vZAU!vZD!tK'T!tK$S!tK5T!t:+T!tK3T!tKAV!tK@!w}DXQ1sfV!w}6UO1!s>&!w}2U!w}@U!w}FZ!w}G!vN$V!vN$U!vN5W!v=+W!vN3W!vNAY!vNB!t61X!s}+X!t63X!t6AZ!t6>!w\D\Q1sfZ!w\6YO1!s>&!w\2Y!w\@Y!w\F^!w\G!v9-Z!v$+[!v93[!v9A]!v9@!sh$\!sy3\!syA^!sy<!w2D`Q1sf^!w26]O1!s>&!w22]!w2@]!w2Fb!w2GOf^!u|3_!u|Aa!u|>!sf$`!sfAb!sf:!vbDdQ1sfb!vb6aO1!s>&!vb2a!vb@a!vbFf!vbIb!uiAe!ui:fV!#UPOefdQ1afcO1Q1b!s,%c!s,%dfc!#fx+k8S2VQ1Sfeg00l;S2W!ti'!#a_$g00mCS2Xg00mbS2Y!s8$nAS2ZQ1fQ1afdO1O2g00oSS2[!s:/O7!xQ$!t''10eS2\!t''OQ2X!s%$Y!#b%$]Q!sw&b!sc%Q!sr&b!sr91kS2^!sr-!se+c!se1c!se-g0131S2_!sj'4<S2`!sj%!v`&1SQ1d!sX$6!sV%5BS2a!sV$!sH$!sD'4!sD%6KS2b!sA23!sA%7gS2c!wrMffe!sg'<g019<S2d!sK$!vk&!u~&!uF&!sQ'5O!#=f'!#3[EiQ1sfg!{w6fO1!s>&!{w2f!{w@f!{wFk!{wG!xC$gQ!z73!y4'!xH'aff!xH/!s5&!y//hQ!yv0!yi-g!yi1g!s`6!yd:!s`0c!s`0_!s`&!yZ7g!yZ&Q!yU%h!y:+g!yU&Q2b!s<2!#6O$!yKNifh!sb'<Q!yF-g!yF%!s,$!u$$!sL'!yF2!us'i!vU<h!vU1h!vU3i!vU<!s`0c!s`0_!s`&!vU7h!vU1i!v?+h!vU-!s<1!vUTjfi!sb'!vU0h!vU%!s,$!u$$!sL'5!|sNmQ1sfk!|s6jO1!s>&!|s2j!|s@j!|sFo!|sLk!xX<j!xX1j!xX3l!xX<k!xX1k!xX3l!xX9k!xX1l!xB+k!xX-!s<1!xXTmfl!sb'!xX0k!xX%!s,$!u$$!sL'5!|,7m!uq<l!uq1l!uq3m!uq9l!uq1m!u[+l!uq-!s<1!uqTnfm!sb'!uq0l!uq%!s,$!u$$!sL'5!{ILqQ1sfo!{I6nO1!s>&!{I2n!{I@n!{IFs!{ILo!wt<n!wt1n!wt3p!wt9o!wt1p!w^+o!wt-!s<1!wtTqf!sb+!wt0o!wt%!s,$c!s,%!sL%5!ze0!u5$q!u59p!u51q!tw+p!u5-!s<1!u5Trfq!sb'!u50!wK$b!s,%c!s,%!sL%5!z%JuQ1sfs!z%6rO1!s>&!z%2r!z%@r!z%Fw!z%G!w8$s!w89r!w81t!vz+s!w8-!s<1!w8Tuft!sb'!w80s!w8%!s,$c!s,%!sL%5!yE-!te$u!tO+t!te-!s<1!teTvfu!sb'!te0t!te%!s,$c!s,%!sL%5!xuHyQ1sfw!xu6vO1!s>&!xu2v!xu@v!xuF{!xuG!vh$w!vR+v!vh-x!s<+w!vhWyfx!sb'!vh0w!vh%!s,$c!s,%!sL%5!xM+bfy!tJ+x!tJWzfy!sb'!tJ0x!tJ%!s,$c!s,%!sL%5!x2F}Q1sf{!x26zO1!s>&!x22z!x2@z!x2Ep+01@!x5Gbf{!vP+z!vPW}f|Q1df{!vP3{!vP%!s,$c!s,%!sL%5!wr&!t2N~f}Q1df|!t23|!t2%!s,$c!s,%!sL%5!wZCp+01BQ1s!vF$!w`6~O1!sA,!wc2~!wc@~!wcID!wcG!vAMp+01A!u$&df~!vG$1Ig01:NS2e!sD$O1Q1I!sw&!s6+Q2Ng01;eS2f!t-@Q1d!t+$O1O8!vZ$!si%!#^G%!s3$g01=7S2g!s\'O2S2hQ1DO!#['2p+01C!#fu@!xR,!ty+b!s0+c!s0+d!s0&!x^IF!x^&D!x^5!ta$!xa%D!xa6!sE&!xd=!sG+!xgEH!xgC!s@%f0Q!w~%C!w~2D!w~'Q!wyIC!wy'!y:$D!wy/DQ!wg=F!#k^B!t`,E!t`RD!t`'F!sd%!t`-E!t`>G!#hu>!yG1E!yG+E!yG+E!yG+E!yGKJ!yG&H!yG9G!yG%H!yG:G!yGCG!yGIL!yGK!wX,G!wXRG!wX'I!uG$!wX/H!wX>J!#mOB!tNKH!tN'J!tS$!tN/I!tN>K!#j~<!x~1I!x~+I!x~+I!x~+I!x~KN!x~&L!x~9K!x~%L!x~:K!x~CK!x~IP!#3GL!wFKJ!wF'L!tV%!wF-L!wF>N!#oFAp+01M!sf>O!#oF:!x+1M!x++M!x++M!x++M!x+KR!x+&P!x+9O!x+%P!x+:O!x+CO!x+IT!x+M!v^$O!v^>R!v^IP!v^+P!v^+P!v^+PO1O5g01=T!#?SB!$_I'ra!#?`-,2HHO<!v,$IQ1JQ1D!sD$O2Q1J!s0$g01>oS2iQ1O!$Re+2A!#ob$jO1S2kO2S2lO2S2mO2S2n!ss-Kp,1SO2S2oQ1Jg01?LS2!#P}%N!$\c6!s+'2:O1S2qO1S2r!$WO32sO2S2tQ!tB%uO2S2v!tB%g01?iS2wQ1K!#k['!u@$Q2p!#kl,QO2!sc$O2S2x!t|/!#bC'!s[,\!s[7y!s[1^!s[3!#Zf'M!vT$!$CC'2S2z!sm-{!sm1Q!sm3!#vi,!s[,|!s[1`!s[3!s7&!$Uq,?O1S2}!vY%~!sp,30!sp/g01@ES3!#Ug$!sv-!s8+Q2pg01AKS32g01AkS33Q1fg01BKQ1d!uX'1O2S34O1S35g01Cf!sA/S36O2S37O2S38!tT+9!tQ/ECS3:!tQ,2w!tQ$!s8'!#^P$g01FH!tA3;O2S3<!s{+=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3D!#5>%nQ3D!#4/FW!#4/%U!#4/8T!#4/$U!#4/9T!#4/BT!#4/HY!#K?F!uI%IQ2vQ3C!uRG[!uR&Y!uR9X!uR%Y!uR:X!uRCX!uRI]!uRG!uI%IQ2xQ3B!uRG_!uR&]!uR9\!uR%]!uR:\!uRC\!uRIa!uRG!uI%IQ2yQ3A!uRGc!uR&a!uR9`!uR%a!uR:`!uRC`!uRIe!uRG!uI%IQ2{Q3@!uRGg!uR&e!uR9d!uR%e!uR:d!uRCd!uRIi!uRG!uI%IQ2|Q3?!uRGk!uR&i!uR9h!uR%i!uR:h!uRCh!uRIm!uRG!uI%IQ30Q3>!uRGo!uR&m!uR9l!uR%m!uR:l!uRCl!uRH21!uRF!uI&IQ39Q3=!uRF23!uR%21!uR820!uR$!sD&!uR420!uRB!sG%!uRE5!uRG9Q3=g01Ga!#DFdJQ1KQ1E!#>Q$1EQ1DO2O2g01I5!t'i!sN'O2S3EQ1J!s6'Q23O2S3F!t;$JM!t;]A!t;'g01KcS3GQ2h!#F`+Q!#F[-2qO1S3HO1S3IO2S3JO2S3K!tP$M6!tPU!#Fd4!#Fa$nO1S3L!#FW13M!t~0g01NRS3NQ!#_|&3MO2S3O!s-&P!zy$Np,1Sg01OcS3QO2S3R!s=%!#Fm0S3S!s='!#FO-S3T!s='!#F1&2zO2S3U!s='!#EY-S3V!s='!#E;%g01PgS3WO2S3XQ3N!#D\,!#Cm$YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_!#Ba$3PQ3_!}5G;!}5&9!}598!}5%9!}5:8!}5C8!}5I=!}5G!uI%IQ3RQ3^!uRG?!uR&=!uR9<!uR%=!uR:<!uRC<!uRI!$q:F!uI&IQ3SQ3]!uRGC!uR&A!uR9@!uR%A!uR:@!uRC@!uRI!$npF!uI&IQ3TQ3\!uRGG!uR&E!uR9D!uR%E!uR:D!uRCD!uRI!$mgF!uI&IQ3UQ3[!uRGK!uR&I!uR9H!uR%I!uR:H!uRCH!uRIM!uRG!uI%IQ3VQ3Z!uRGO!uR&M!uR9L!uR%M!uR:L!uRCL!uRIQ!uRG!uI%IQ3XQ3Y!uRGS!uR&Q!uR9P!uR%Q!uR:P!uRCP!uRIU!uRGXQ3Y!sz$Q!%>2<!#;]$+02S!$tA%1QoS3`p+02TO!$t+$1SFS3aQ1S!s;$p,1SQ3Q!uQ%!s=,!#;Y/!sB4\!sB>!#;c,!sB4!#;h,!sB4!#Z&&3W!w,&f!s%$J!#;n+f1O2S3b!#Yc$!%/n%3cQ38O2S3dQ2wQ1Kf2O2S3eg01TSS3f!t,&Yf4f3O4!v}%S3g!w-+000i234len'!w<$3i242P!s2%4!vL%U_S3h!tu,!#xC&EO2S3iQ2g!w9%O2S3jO!sY&VoS3k!w9,!uA-:!uA0l!s:$cQ3<O2S3mQ!tg1!t_%!tY/XKS3n!we53!vi$n!w&5!s?0!#?U/3!vL%Q!#[R$o!sK&U!#\,,3;!zM'!zG%!s$7!|nGX!|n&V!|n9U!|n%V!|n:U!|nCU!|nI!$f7F!|4%V!wy%!zX+W!|/9W!|/>W!|/>W!|/>W!|/>W!|/;3bQ3dQ3eQ!{S+\!{S1p!yj>Q!{@+WQ3iQ!{$&Q!z{%W!z{/3lQ3mQ!ssBn!v853!s?0!zZ9W!zZ3!zO+X!zOT!vQ-X!x$9X!x$>X!x$>X!x$>X!x$>X!x$M]!x$1q!x$HX!x$5X!x$6q!x$EX!x$;X!x$;X!x$<Y!x$P!#3OF\!#3O%Z!#3O8Y!#3O$Z!#3O9Y!#3OBY!#3OH!$n&F!xi+Z!z@9[!z@>[!z@>[!z@>[!z@>[!z@M`!z@1r!z@H[!z@5[!z@6r!z@E[!z@;[!z@;[!z@<\!z@R!vO-\!wg>\!wg>\!wg>\!wg>\!wgMa!wg1s!wgH\!wg5\!wg6s!wgE\!wg;\!wg;\!wg<]!wgN!#3#F`!#3#%^!#3#8]!#3#$^!#3#9]!#3#B]!#3#Hb!#3#N^!z#>_!z#>_!z#>_!z#>_!z#Md!z#1t!z#H_!z#5_!z#6t!z#E_!z#;_!z#;_!z#<`!z#P!vM-`!wI>`!wI>`!wI>`!wIMe!wI1u!wIH`!wI5`!wI6u!wIE`!wI;`!wI;`!wI<a!wIL!~HGd!~H&b!~H9a!~H%b!~H:a!~HCa!~HIf!~HOb!ya>c!ya>c!ya>c!yaMh!ya1v!yaHc!ya5c!ya6v!yaEc!ya;c!ya;c!ya<d!yaN!vK-d!w'>d!w'>d!w'Mi!w'1w!w'Hd!w'5d!w'6w!w'Ed!w';d!w';d!w'<e!w'J!}dGh!}d&f!}d9e!}d%f!}d:e!}dCe!}dIj!}dOf!yC>g!yC>g!yCMl!yC1x!yCHg!yC5g!yC6x!yCEg!yC;g!yC;g!yC<h!yCL!vI-h!ve>h!veMm!ve1y!veHh!ve5h!ve6y!veEh!ve;h!ve;h!ve<i!veH!}$Gl!}$&j!}$9i!}$%j!}$:i!}$Ci!}$In!}$Oj!x}>k!x}L30!x}1z!x}Hk!x}5k!x}6z!x}Ek!x};k!x};k!x}<l!x}J!vG-l!vGM1!vG1{!vGHl!vG5l!vG6{!vGEl!vG;l!vG;l!vG<m!vGF!|DF30!|D&n!|D9m!|D%n!|D:m!|DCm!|DH32!|DOn!x_M4!x_1|!x_Ho!x_5o!x_6|!x_Eo!x_;o!x_;o!x_;30!x_Fg01Y_!~s'g01[9g01[T!s8'!|G$g01\f!s83^4!s\-_9Q21g01`OS3}g01aSg01bWQ1<g01c=O2O1Q2DQ3}O1O3!vD$g01dJ!sw%1g01ec!s2&!td%fIO3!uZ$g01g;S3~!t:-h=S40!%F,&!s%/]O1S41O1S42O1S43O1S44O1S45O1S46g01iMS47O5Q!sv,Q47Q!sA$j]S48!$sO&!sF+1Q40Q46Q!s\11!s\%Q48O!$[mF35!|?%33!|?832!|?$!sD&!|?432!|?B!sG%!|?E7!|?G!uY'3!uo84!uo-!v#%!&;25!uh$!{p&!s_'6Q2p!#xa+!&7D328O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O2S4?!s^1UO1S4@O1S4AO1S4BO1S4CO2S4DQ46!$=R'5!tT5!so22<!$;2'2S4EQ46Q!$[S22!t'$FO!yq$GO2S4H!t#A!u5$IO1S4JO2S4K!s{-2~O2S4L!tgF!$=0%TO1S4MO1S4N!tO%O!tz'P!tz1!vN%QO2S4R!t,:!tK%S!uZ711Q!t/%!t+'T!sj:!uw%U!sj8!vL%!x0$V!t{%!&=i$4XO2S4Y!uk=4A!tC%Z!s}44B!sh%[O2S4\!sh>:!sh%]!tg;1Q12Q!$@k12S4^!wP>!u?$_O2S4`Q46Q!$bF'!s%;2j!t+0!s$&S4aO1S4b!u2>O!tZ%c!vs=!$C#%2Q!$bX$S4d!u?3e!u?>!|l$fO2S4g!t1$6!sR>!};$hO2S4i!uk-!&8o$4j!y';!we$k!u6%g01kiS4l!yz8!&Cy'S4mO2S4n!$Ff%4jO2S4oO2S4!#3#6!s%A4aO1!s$=S4q!s,%rO2S4s!}1G!tt-tO2S4u!uP%Q!uK,!~8%vQ!u%%wQ!t'%x!xS>@O1S4yO2S4z!ydH!s%5!u]A!u#'{!#3bIlO1S4|!sZ%!$e^$4~O2S5!#8E$v!xX;XO2S51!zh-!s\%2!tDG1!#87$53!t|+54O2S55!#4@9!#7B+S56O2S57!td;QO2S58!#5g1WO1S59O2S5:!tlGm!t;,;O2S5<!su2;O1S5=O2S5>!xU>dO1S5?O2S5@!~,>2!sO&A!x$-5BO2S5C!t&:!u?%D!vH:!vq/EO2S5F!sm;!u7$G!sm-!uc%!#:p=!y4$2S5I!xc/CO2S5J!vu>!vL$KO2S5L!yg$n!#?--!sO-2!t+&M!uP:11Q!vD1NO2S5O!%Y30!s$G!#C/F:!#C/%8!#C/87!#C/$8!#C/97!#C/B7!#C/H<!#C/N8Q!#A$>9Q!#@a$!#@@39Q!#?}$!#?q39Q!#??$!#?'39Q!#>x$!#>X39Q!#>M$!#=w39Q!#=g$!#=N39Q!#=>$!#<l39Q!#<Y$!#;t39Q!#;d$!#;,39Q!#:r99Q!#:_$!#:R39Q!#:G$!#8X39Q!#86$!#7l39Q!#7Y$!#6Y39Q!#6+99Q!#5y$!#5m39Q!#5C$!#4x39Q!#4m$!#4Y39Q!#47$!#3{39Q!#3h$!#3839Q!#3,$!~b49Q!~W%!~K49Q!~;%!~/49Q!}t79Q!}d%!}<Y!t,-:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\;:!z\8:!z\\!#8pF>!#8p%<!#8p8;!#8p$<!#8p9;!#8pB;!#8pH@!#8pN<!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t;=!|t8=!|t^!t'->!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA;>!zA8>!zAZ!#85F!%Y~%3@!#858?!#85$@!#859?!#85B?!#85HD!#85N@!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y;A!|Y8A!|Y\!t%-B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~;B!y~8B!y~X!#7WF!%dw%3!%dw83!%dw$3!%dw93!%dwB3!%dwH3H!#7WND!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>8E!|>Z!t#-F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc;F!yc8F!ycV!#6yF!%nQ%3!%nQ83!%nQ$3!%nQ93!%nQB3!%nQH3L!#6yNH!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{8I!{{X!s}-J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH8J!yHT!#6CF!%wn%3!%wn83!%wn$3!%wn93!%wnB3!%wnH3P!#6CNL!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`8M!{`V!s{-N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,8N!y,R!#5eF!&%O%3!&%O83!&%O$3!&%O93!&%OB3!&%OH3T!#5eNP!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E;Q!{E8Q!{ET!sy-R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj8R!xjP!#5/FV!#5/%T!#5/8S!#5/$T!#5/9S!#5/BS!#5/HX!#5/NT!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&;U!{&8U!{&R!sw-V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO8V!xON!#4QFZ!#4Q%X!#4Q8W!#4Q$X!#4Q9W!#4QBW!#4QH\!#4QNX!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg;Y!zg8Y!zgP!su-Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x48Z!x4L!#3sF^!#3s%\!#3s8[!#3s$\!#3s9[!#3sB[!#3sH`!#3sN\!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL;]!zL8]!zLN!ss-^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq8^!wqJ!#3=Fb!#3=%`!#3=8_!#3=$`!#3=9_!#3=B_!#3=Hd!#3=N`!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z1;a!z18a!z1L!sq-b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV8b!wVH!~_Gf!~_&d!~_9c!~_%d!~_:c!~_Cc!~_Ih!~_Od!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn;e!yn8e!ynJ!so-f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;8f!w;F!~%Gj!~%&h!~%9g!~%%h!~%:g!~%Cg!~%Il!~%Oh!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS;i!yS8i!ySH!sm-j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx8j!vxD!}KGn!}K&l!}K9k!}K%l!}K:k!}KCk!}KH40!}KOl!y8;m!y8;m!y8;m!y8;m!y8;m!y8;m!y8;m!y8;m!y8;m!y8;m!y8;m!y88m!y8F!sk-n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v]8n!v]B!|mF42!|m%40!|m9o!|m$!sD&!|m5o!|mCo!|mI4!|mN40!xu:41!xu:41!xu:41!xu:41!xu:41!xu:41!xu:41!xu:41!xu:41!xu:41!xu741!xuD!si-2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB82!vB@!|7G6!|7&4!|7843!|7%4!|7943!|7B!sG%!|7E8!|7O4!xZ;5!xZ;5!xZ;5!xZ;5!xZ;5!xZ;5!xZ;5!xZ;5!xZ;5!xZ85!xZB!sg-6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#86!v#>!{YG!%I{%4!%I{84!%I{$4!%I{94!%I{B4!%I{H4!%I{N48!x?;!%EF:4!%EF:4!%EF:4!%EF:4!%EF:4!%EF:4!%EF:4!%EF74!%EF>!se0!%@N:4!%@N:4!%@N:4!%@N:4!%@N:4!%@N:4!%@N:4!%@N74!%@N<!z{G!%@-%4!%@-84!%@-$4!%@-94!%@-B4!%@-H4!%@-N4<!w|;!%;V:4!%;V:4!%;V:4!%;V:4!%;V:4!%;V:4!%;V74!%;V<!sc0!%6^:4!%6^:4!%6^:4!%6^:4!%6^:4!%6^:4!%6^74!%6^:!zEG!%6>%4!%6>84!%6>$4!%6>94!%6>B4!%6>H4!%6>N4@!wa;!%1f:4!%1f:4!%1f:4!%1f:4!%1f:4!%1f74!%1f:!sa0!%+n:4!%+n:4!%+n:4!%+n:4!%+n:4!%+n74!%+n8!ygG!%+N%4!%+N84!%+N$4!%+N94!%+NB4!%+NH4!%+NN4D!wF;!%#v:4!%#v:4!%#v:4!%#v:4!%#v74!%#v8!s_0!$z~:4!$z~:4!$z~:4!$z~:4!$z~74!$z~6!y1G!$z^%4!$z^84!$z^$4!$z^94!$z^B4!$z^H4!$z^N4H!w';!$v-:4!$v-:4!$v-:4!$v-74!$v-6!s]0!$q6:4!$q6:4!$q6:4!$q674!$q64!xSG!$pn%4!$pn84!$pn$4!$pn94!$pnB4!$pnH4!$pnN4L!vh;!$l>:4!$l>:4!$l>74!$l>4!s[0!$gF:4!$gF:4!$gF74!$gF2!wuG!$f~%4!$f~84!$f~$4!$f~94!$f~B4!$f~H4!$f~N4P!vM;!$bN:4!$bN74!$bN2!sY0!$]V:4!$]V74!$]V0!w?G!$]6%4!$]684!$]6$4!$]694!$]6B4!$]6H4!$]6N4T!v2;!$X^74!$X^0!sW0!$Sf74!$Sf-!vaG!$SF%4!$SF84!$SF$4!$SF94!$SFB4!$SFH4!$SFN4X!uo8!$Nn-g01l!':&'g01mYp!'O]R!'O/'HO<O!,1$%g01nmS5!+xY$4fO2S5QQ1KO3g01oM!sp&3HWF!wp%1J!%}r+4I!%}f$RO!,5]-2S5S!sM$!s8'Q!&2'75R!%~O+T!s,%UO1S5VO2O2g020\!tJ;3O!,2~-2Q2w!s5,!&3R&hO2S5W!sq&1k!sq8KQ36!se%36!s^'_O2S5X!s^&39!w$^Q2Y!+^n&g024PS5Yg025;S5Z!sA-!u5&K!uO'O2S5[g025SS5\g0268S5]Q1fQ5ZQ32Q2wg026WS5^Q2YQ1Kg0279S5_Q1fQ1KO2S5`!+`3'!vI'!sD&!t-,aO<g027SQ34O1S5b!v''5O2S5cg0288!x{-dQ2o!sH&4fO!'Yb$KQ5QO2S5e!{B+000S5fg028iS5g!&7u'5h!uU'OO2S5i!so'j!un+4oO2S5j!si'k!s/'l!'Z~&!s_$mg029QS5ng029mS5o!t0%f1O3pB0000i252Ha!|g$5S5pQ5mQ5n!t<'!t1$!'1K+!sI$rQ!tu%2kO2S5sQ!tj+2k!tj+2lO!'|#%S5!&w-%S5u!t&&!tR%2k!tR,!tL'v!tL0!sk,!tI'w!tI&!z'%x!tI,4_!tI+5X!tI,!&_B%S5z!tI04_!tI5{!tI0!sk,!tI'|!tI&3IO2S5}!tI,3I!tI+3J!tI,~!s/&60!tI03I!tI461!tI0!sk,!tI&62!ul'hO2S63!ul-h!ul,W!tI+6!&T,&65!ul1h!tI56!ul1W!tI37g02:QS68Q4n!x|%69!tK'nO2S6:Q5q!s7'p!sd-!tN$;Q68Q!&=~&6<!sN'vO2S6=!s_-w!s_3>f3Q5_g02;BS6?g02;hS6@Q!{;&O2Q5ieS6AO1S6BQ64f6Q!s3%CQ5~f9!s3&DQ5yf<!s3&EQ5tf?!s3&FQ5kQ2Dg02<IS6GO1g02=5S6HQ!s3'US6IQ1f!s3$>3S6J!s3+QS6Kg02?5S6L!s;'?`S6Mg02@?S6NQ6Ng02@_S6Og02A?S6PQ1fg02AjS6Q!#3u'6Rg02BMS6SQ!s<&!#3m'6TO4g02C4S6UO7g02CTQ!t;&Q6OO2S6Vg02D6f0f2Q5_Q1vQ1xO2S6W!#<Z$g02Dhf0f2O2Q1xO3dg02ET!tH%f1O3O4S6Xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5[f0i297__arith!s<$9i2:8__sat220!s8$:i2;!s8&18!s8$;i2<!s8'6!s8$<i2=!s8'4!s8$=i2>!s8'2!s8$>i2?!s8&09!s8$?i2@!sJ'!t:%@i2A!s8'1!s8$A!sb'B!s>'3!s8$B!t4'C!s>'5!s8$C!t^'D!s>'7!s8$D!u0'E!s>'!tR%E!uZ'F!ul'!tF%Fi2G4cstr!s4$GO4Q5YQ5Z!+rS+XQ46O1S6Y!}f&!#<y&N!&Dx$6ZO2S6[Q5\Q!#:Q0Q5^!#:34aQ6YQ6Z!#:<%6ZO2O<Q5bQ5cQ5dQ5fQ5hQ5lQ5pQ5rQ5sQ5uQ5vQ5wQ5xQ5zQ5{Q5|Q5}Q60Q61Q62Q63Q65Q66Q67Q69Q6;Q6<Q6>Q!|j$Q!|c$Q!|\$Q!|U$Q!|N'!|<$Q!|D&Q!|?&Q!|:&Q6K!zs,MQ!{~$Q6OQ!{t$Q6TQ!{_+!u8$4Q6UO7Q6VQ6X!vd$!yB%!wV%8Q6[f!xc%!wO%:!wg%!x,%!xK%!s+$>!s+$?!s+$@!s+$A!s>-B!sP-C!sb-D!st-E!t--F!s+$GO4O@g02F3g02G:S6\g02GVS6!wp$1fO2S6^Q2Yg02H6Q3M!#@{$2sp!#A$0O6S6_g02IIS6`!&c_%1KQ1KO4S6aO4Q6\Q6!x\,6_Q6aO4O2!#Hc%!,o_+p+04aO3!#H$&=!#GY%b!,`b&O!,`M$6bO2g02IiS6cQ4?O1S6d!s\>NQ4|O1S6e!sd&fO2Q6cQ4lQ5J!#7f%gO1S6h!sj@1mO1S6i!sj&j!sj,F!sj&kO1S6l!tVA9O1S6m!sj&n!sj+4R!sj&oO1S6p!sj=4y!sb&q!sb&nO1S6r!tCAVO1S6s!s_&t!s_%5OO1S6u!s_=6Z!sW&v!sW&HO1S6w!t8@2qO1S6x!s_&y!s_&JO1S6z!tqANO1S6{!s_&|!s_$p,1S!+[&&!wY;!uP$}!s]&~!t>&FO1S70!#L7%!s\71Q4MO1S71O1S72!sd%73!vo&rO1S74!,cg&!s$/!#PqF!'5n%4!'5n84!'5n$4!'5n94!'5nB4!'5nH4!'5nF!v;/dQ6bO2Q!|S7eQ!|=%h!sA8!{l$l!sA8!{C$p!sA8!zz$r!sA8!z\$u!sA8!zF$w!sA8!z$$z!sA8!ybAeQ!yL$!yD4eQ!x~$!xv;!sk1f!vA=f!vA=f!vA=f!vA=f!vA=f!vA=f!vA=f!vACf!vA:f!vA=!|7G!'4A%4!'4A84!'4A$4!'4A94!'4AB4!'4AH4j!|7Rh!xY=i!xY=i!xY=i!xY=i!xY=i!xY=i!xY=i!xYCi!xY:i!xY?!si1j!u|=j!u|=j!u|=j!u|=j!u|=j!u|=j!u|Cj!u|:j!u|;!{UG!'2n%4!'2n84!'2n$4!'2n94!'2nB4!'2nH4n!{URl!x<=m!x<=m!x<=m!x<=m!x<=m!x<=m!x<Cm!x<:m!x<=!sg1n!u_=n!u_=n!u_=n!u_=n!u_=n!u_Cn!u_:n!u_9!zsF5!'1E%4!'1E84!'1E$4!'1E94!'1EB4!'1EH52!zsQ50!ww<51!ww<51!ww<51!ww<51!ww<51!wwB51!ww951!ww;!se12!uB=2!uB=2!uB=2!uB=2!uBC2!uB:2!uB7!z9G4!z9%52!z9851!z9$!sD&!z9451!z9B!sG%!z9E6!z9R4!wZ=5!wZ=5!wZ=5!wZ=5!wZC5!wZ:5!wZ9!sc16!t}=6!t}=6!t}=6!t}C6!t}:6!t}5!yWG8!yW&6!yW95!yW%6!yW:5!yWC5!yWI:!yWR8!w==9!w==9!w==9!w=C9!w=:9!w=7!sa1:!t`=:!t`=:!t`C:!t`::!t`3!xuG<!xu&:!xu99!xu%:!xu:9!xuC9!xuI>!xuR<!vx==!vx==!vxC=!vx:=!vx5!s_1>!tC=>!tCC>!tC:>!tC1!x;G@!x;&>!x;9=!x;%>!x;:=!x;C=!x;IB!x;R@!v[=A!v[CA!v[:A!v[3!s]1B!s~CB!s~:B!s~/!wYGD!wY&B!wY9A!wY%B!wY:A!wYCA!wYIF!wYRD!v>CE!v>:E!v>1!s[1F!s[:F!s[,!vqGH!vq&F!vq9E!vq%F!vq:E!vqCE!vqIJ!vqRH!us:I!us,g02Jm!sR$p!$/Z&+05G!#J%$!$4L+5HQ4nQ42Q1L!sF$!+~1$2LES75!+^i'1KO2g02LgS76!t>$f!sA/3S77g02MJS78!sY0S79O2Q79Q1vQ76Q77!wWGP!wW&!-2?$S7:!wZ/vQ1=g02MgS7;g02NES7<!u0&MO!$4R'!'<W$:!$4I'7=O2S7>f2O2S7?Q1!-Wd4!+^|-!s+-4=!'4`+!sp%@!s3/A!#iC%B!tg%Q78!tZ/!uw$C!t<71Q!sn1D!sn&E!uW+NbS7F!ss/OO2!sp42!sy0!u-,o!u'1!t6,G!t6&H!sq:!-Z\-!-Y{67I!sg&Jn010!s#$20000!s401S7K!s71!x<,!|O/!x/$O?S7LQ7?O1Q7LQ7CO1S7MO2S7N!|e;7N!|^G!-7m5S7O!|a21Q!zv$O]!w/&LO1Q7=!{P$P?S7PQ2w!s@2Q1JQ7=!s;,O2Q!z>+!sJ'S7QO3Q7>!t{$!sj-N!sj7N!sj$!{|FT!{|&!-5u$S7R!{|3Q7;f2!$'C$7SQ!zQ5Q!zQ+TQ!z#'Q!yz+Q!yz&S7UQ7HQ!xO3S7V!xR3W!xR5!-7a47;!xE$S!xM&TO1S7XO2S7Y!xM<Y!xMG!-7t5S7Z!xM4!wB+O!xH-cS7[g02QDS7\g02RLS7]!#5a%Qg02SRS7^p+05Sg02TVS7_Q1fQ21Q1fp,1S!s0%Q4?!s9'!+mc&!s=$!t<%P!'^c$1fO1!-]6&g02U3S7`!s0$V:S7ag02W=S7bO4S7cO3S7dg02XAS7eg02YIS7f!'^Y6!s%X6YO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80Q4[Q46g02ZQS81g02[YS82Q81Q7fQ!sO$83g02\aS84Q4mO1O2S85!$?a$86Q84!#xt$87O2S88O4S89Q21Q7\Q7eQ86Q4r!u^$YO1Q84Q1KO1O4S8:!sJ%g02]iS8;Q1{g02_1S8<!sL'!sT/=!sx-3Q4mQ42Q!wH+!u>%>O1S8?O1S8@O4S8A!sX-0Q4CQ46Q7fQ!sM%BO4S8C!sH05?Q46Q81Q83Q84Q5B!u^%DO4S8E!sP&!tu$Q8<Q8B!tk/F!sE-xg02_cS8GQ8@Q84Q7=O1S8HO4S8IQ2DQ7\O1O3S8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8Pg02`US8Q!{_'!%HV'Q4sp+01Yg02acS8R!{S$s!{B$e!s2%f0O3i2H1z!|w$HS8S!$2]%4sO2S8TQ5PQ4s!+uM&MQ4fQ32!$3{$8UO2S8VO2S8WO2S8Xg02bAS8YQ4sQ8Wg02bdS8ZQ4n!$F5$8[!,?z&fQ4f!#?Q$8\O1S8]!s<'nQ2p!t4&4l!s_,^O2!tV$!s6'_!#35+S8`g02cES8a!sF,b!$FG&!s4$cQ1!$J{&8!$CT%8_!sB$!$@h'8dg02clS8e!sk,fQ2w!tv&2S8gQ1I!s7&!sk$1JQ8_!sB$!sk,hg02dSS8i!sk,jQ8\!uS&8^!ui$!sS'kg02e9S8!u]-m!sS-_Q4n!sS,n!sd$!s=$1fQ8!+Mo$!s[%oQ!v]'!#5#$!v^,!sK-pO2Q5Q!vT/qQ8a!sG-rQ!vE%5eQ2wQ5Q!v=2sQ8e!sT-tQ!v-/5Q!v-%!$QZ$!s\-uQ8i!s\-v!uU-p!v&0wQ8!t|/x!sO,5Qp,1S!sP,y!sa$f!t:$ff5Q5_Q6?Q!$CH$!u%%Q8ceS8zO1S8{!xg+f0O2S8|Q2wf0!sN&S8}f=Q!sO%~!sO,8O2S90Q2wf8!sO'91Q5Y!yZ,2pf:!'\G$9!sD$3Q2wQ92Q!{k$94O2S95Q1IQ!s?+!|J/!uW$96O2S97O2S9!t=$9g02e_S9:Q93Q94!s+$8g02fHS9;!s4$3Q5_p-0Q93O2O3Q5\!}y$!z`$1ff!$HC$!$>?$f!$DA$fnQ2wf1f0O2O1i2I1y!sJ$I!sP%S9<Q92Q9!$Ck$fQ9!vV$WQ97g02gLS9=!t-&!s%/2i!t:/!s19!sJ$!wf$_!tV%h2S9>!td+hUS9?Q2i!tg&4O2i2J1m!sc$Ji2K1n!s1$KS9@!vQ$O!$S/&OO2S9AQ8VQ96Q!tl81M!tlE!sJ$!tl+Q!tg'Q9?Q1M!tb,!t]%!tX'B!w}%!#5l&!x-$CQ8UQ4fg02i9S9D!$B:%!s%%32Q3!tO;5]!sm&32f0O1!t9&2S9!'D8$fQ9CO<OBOBS9FO<O6S9G!$B^&!$BLQ!$O>$!z#%H!$O>+96!$O>'97!}_+9I!s/'J!$O>/96!$O>39K!$O>/!sk,!$O>%9Lp-0!s%/!wq621Q6Gg02i^S9Mg02jJS9N!y7%k3S9O!s1&\!s-%l=!$L+&9Pg02l[S9QQ1fQ7hO2S9RO3S9SQ!sf$Q!s?%6YO2S9T!s:04!v#$UQ!t'$Q9P!s='!}d$VO3S9W!-yp%9Xg02mDS9YQ!tc'n0S9!,J'$2nYS9[Q!xv+\!sn&2!tA$]O3S9^!tF07iO2S9_!s:'U!tc15O2S9`!s:1!u_$aQ!t?$Q!t/,!$]0&S9bO3S9cO3S9dO3S9e!#Eh'oBS9!#5X$!w#$Q9M!t$'R!tb1gO2S9g!s:'!v0+UO3S9hQ9V!sx%Q!ux'Q!uJ,!sR+_O3S9i!s=4`O3S9j!uG13O2S9kQ!u%%lO3S9m!t,%!#6[%n!t}4!ti+!x2+jQ9k!td=!xm+WQ9l!sM'!t+&o!t+4!t{+gO3S9p!s='!wa+`!sI-kO3S9q!y0'r!tK7R!s^-!s/%VQ9d!#JG&Q!wX4!skAV!s/'!xd%]O2S9s!vZ&t!sy8!uW+!vf/X!t37_!tx-tO3S9u!su0!$N3$O!/&f/O3Q!$Wa+onS9v!sg$!s+4!$N`%f6g030LS9wQ1ff!|j$xO4f6!sF'!s2$!s^73Q!sY%!}\$yO4S9z!s\/O4f1!tD>2!sd&!|]${!t?4!sm-!$PQ&g030jS9|!$PV7!s=9g031NS9}!$Q18!$QH?!{n%fO2S9~g0322S:0Q6R!$QP%O6S:1Q2SQ6N!$R:Ag032YS:2!y1$8O2S:3Q:0g033<S:4!sG%3_S:5!vA$~Q!sP%4NO2S:6O3!s6'@O2S:7O3!tN'8S:8!tN+!us<4BS:9!usVRg034fS::!tM&1VO2S:;!$TE'!sc?:;Q6SQ9~!tx'7S:<!txB!s=;!w%JQ!vf$Q:3!w|'mO2S:=O3S:>Q:0!sE'!w$113O2S:?O3Q:;!vu0@!vuE5MS:A!vuU!x]'61S:B!s7$!tX%lO2S:C!u3&3MO2S:DO3S:EQ!s-%FQ::Q:3!wDI!v%12sO2S:GO3S:H!sl$E!w]-I!w]C!t8A7Q!{x/S:J!suC!vR:!z`Y!v20S:K!t{B!ut$!y5&rO2S:L!v#-M!tR:g036TS:N!sB7f8O6S:O!tEFg0378S:!#3],1OO2S:QQ10Q3HO1O3S:!ve,SO7O7!viq!u8:9O6S:T!u8B!z;%!vL'S:UO7!t5R:O6S:V!t5H!u|,W!u|H!yPW!wH%!+/<Q11!s%Q!$|w$!s$_S:XO2!}i0S:Y!w%;;O6S:Z!vO\:K!t#;<O6S:[!t#-!}c^!#4H$?Q:LO3S:\!uL+]!y1B\Q6SQ!|M%:QQ1<O3S:^!}t-_O8!s$3!$g_:i2L4__x1pB012Li2M4__x!#O6$Mi2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__x5!s4$Pi2Q4__x6!s4$Qi2R4__p!sz%Ri2S4__p!sz%Si2T4__p!sz%Ti2U4__p!sz%Ui2V4__p!sz%V!#N?D8\g037[S:`!#O^%:a!#Ye$f3!#\-'f6O2f4O2S:b!#Yt':!#_0+f5O2S:dQ2wf5!#Yo&!sl'Q2pf5!#<%%e!sw,3O2S:ff7!#\t+g0388S:gQ!,sU%gf4!#:S%h!s-$f5!#\G$!sv$!#9v$iQ:h!t;$!t~%7!#a|$:jQ:g!tj,7O2S:k!s`&7!s`&lQ4r!s`%If;Q1JQ:lQ3JO!$1%$!sd$f=!tW,7!tW&m!s-&n!sd->!sd$n!sd,!tG%:XQ2gf8!sW&oO2f@!sB+1Kf:O2S:pfB!s:-Q2pf9!#9;%q!#TG$:q!#[u%5KO2S:!tB$!#Sg'!s+S12L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q2uQ3KQ1JQ3GQ3OO2S:s!u1&!s4%t!sB%p,1SO2S:uf?fEf>p!$mh&fFfDf<fKf~p+01Cp+03`p+03dp+03hp+04DO!$p2$!$w1%!s+$!$pnXGO4i2W2H!$r+$Wi2X2H!$w3$Xi2Y2r!s>%Yi2Z2q!s2%Zi2[2H!$yC$[i2\2H!~:%\i2]2H!~L%]!sh'^2H!$yI$^!s+$0i2_1q!s1$_i2`2H!$x^$`i2a2H!$y`$ai2b2H!$wn$b!tc'c1H!s1$cO3O6O8Q1hQ6H!/>J$:vQ:v!#v9&?Q:vO1S:wg038RS:x!#lI%RQ6cQ2pg039RS:yQ!#u3$TQ!#u-UQ!#u-4Q7`O3Q7aQ7bO4S:zQ80O2S:{Q4[O2O1Q46O4g03:VS:|Q:vf!sD$}!$-3%fg03;8S:~f0O1Q:yQ:zQ88O2O3O2i2d2bspB012dO2S;0eQ!#wM+Q7cQ89O4S;1eQ7[Q7\Q7dQ8:Q8Og03<5S;2!sQ'!uR%sQ4np+02g!#^[%68!$qz';3!z^&4RO2!%+7+6o!|U1S;4Q68!$sD';5!sN&5F!s\0k!s\36!${I0!${[$!#`%F8!$uD';7!t:'J!t:0g!t:38!$|,@f7!%,J$;9Q5~f:!s3&:Q5yf=!s3&;Q5tfA!s3&<Q5k!#8]%!$|O2!#SE$1O2S;=!$|T'!#A_n!#=L$?!#=>&;>!#>c:3O6S;?O7S;!#MR+;>!#<t<!#<l$!#;v$S;A!#;5&IQ8|!uF%B!#6|%!s3$C!#5p3RS;Df0Q2up,!%B{$?O!~#%9i2e!%&i&!~,%e!s+$!$}\$!#3~$!#48$!$~Xvei2f!tL'!t^%fi2g!s8'!#46$g!s+$!#gF&;3Q;4Q;5Q!za\;7Q!z1CQ!z&$Q!y{$Q!yt$Q!ym$!%'8aRQ6SQ:G!#QK'!%'09!%=V%sO2!%'8/!w^~!w^5!s+$!%4H$!wF&S;E!wI7gQ!,rD$4FO1S;FO2S;G!#kM+;F!%?v+iQ1O!s7$S;H!~a3I!#kU/;F!#kU3;J!#kU/!sh0!sF$K!x|w!#E22!#3V3!#`,/!#`I1wQ1ff2O2S;Lf2!#`'+S;M!s5/O4!#47C!#Qnf4O6S;N!#XVG?Q:GO3S;O!#Q|/!#QyS5O6S;P!t@A!t2&!#aX'!#Qv\!#ON<6O6S;Q!t#-!t`G!#MP'0!{?$!#^',!#7IGM!#7O$!#L?$!#L7$S;R!yd3!#HZ$!#Io&0!#I5$;S!#HO,3Q1JQ;S!#HO82Q3MO2!#J[/2!sj$Q!|n3!#GH3!#G0/S;Tf0Q3KQ:uQ2o!%66&Sp+03Xp+03`O!uW%!#F8d!#3nAi2h!#8H&!#FN$hi2i!s8'!w1%i!s+$!#8Z~!#8ZL!~n6!#?<,!#>}V:?!#UK0=O3S;U!#?3'!#[VA;UQ6SQ;O!}g,!zg@!zC$IQ1Jf0!z=%4mO2S;WO2S;XQ2wQ;WQ;S!#NU%12Lf0p,1SO!#I]$!#:0~!#:0MYO:Q1hQ!#Jo-:wQ!#Jb2!#Hq&6O2!|j%!/7r'O4Q!#IL+Q!#IG0!$9~%2O3!$$L%dO2!#IC3:O4eS;Z!#IC,=Q8NQ5`!sy'y!sM$!sr'S;[Q;[O3!sn4=!sn$\!sn-AQ8MQ!$:G-!$Qc,PO1!s0,f8Q!$:M$!sB-!$:T&!#Ln'f0O!#YG$HS;]!|L~!|Lk!|5D0!#H4+!{MAS;^!v-+f0!u~%1!s>$_f0!v?&gO1!{>~!{>V`Q5P!$G{-!$?:12O1S;aO2S;bO2S;cO2S;dQ8Y!sY-;c!$71/!s?+O2S;e!$J?+!sQ%O2S;fO2S;gQ1IQ!sF3!tL/1^O2S;hO2S;iO2S;jO2S;kQ9:Q;eQ;f!s+$jQ9;!s/$e!$72%;e!$72A9<!{?7!$5%&!u1,Q;cQ;iQ!$6s^!$6-'9AQ;bQ;h!$5{_!$5J'9CQ;aQ1^Q!$5:M9E!~0$^!u^'^O2!$5&%;lO<O6S;m!}`r!#H{$!x,%n!#Hs,!%]Z+;i!$5B';o!s/'p!#Hk0!%]Z4;q!#Hk0i!#Hk2r!%R?D;oQ;:Q5~Q;;Q5yf@!#T{%sQ5tfD!s3&t!#U0<!#T~D!#3YB!%Rk'7=O2S;u!#<e'v!#EiB!#Tq,!#>49;>!tMG!#EL-1:!#EL-7S;wO8S;x!#UwH!vB'wf0!uD&y!~7$Cf2!#f#-2O2S;zQ2wf2Q!%mM$!x`'{!#V>4f0!s\$!}C$jO1Q1QO2S;|!s8,fJp+05eO4S;}!ta$9!#5&,F!#5T,!#5f$!%V+|!#6P4!%^i$!#Dj%O4!#bp+!#>wI3O2Q4m!#aO$2!#>r>@!#>m0S;~!#>$3AO4S<0!#a5-CQ8L!#>$/D!+ov,!s-++02I!#>#$!$h9+!#:u%!s7'!#={,<1!#={~!#={K;^Q;_f0!+r;'!#<S~!#<SR<2Q5P!vj+8WO2S<3Q8Y!s9-!#<1%3EQ2w!sP24O2S<5!sD597O2S<6O2S<7Q9:Q3EQ<4!s+$6Q9;Q3EQ3E!#;]%3E!#;]C!xt3!#8y$!vm+!$KQ%Q!$G&%<8!xc~9HQ9JQ9KQ9L!xo39IQ6C!xu$!#7g+Q;s!xu$t!#CrD!#U?P!#6IE!$-4'23!%c]'S<9!#}$D!#7MI!#|7+!#75BS<:!xK$IQ8|!#N$%3O2S<;!#7,$;CQ2wf1Q!#uT1!s_$<!|E,p+03gO!#es$!#6S~!#6S~!#6S-{Q4C!#pt'!#6K<B!#N:ACO4eS<=!#6H,EQ8K!#6H-!&@3&Q5Cfx!#M<%5C!#66'Q5C!#61->!#M-~!#M-~!#M-'!#V7&!{d%5!v_$S<?Q:0Q<!#MDH!v:,2pf0!si$S<@Q<@!#MM&!#U\~!#U\Y<AQ5PQ5C!#7@%BQ8Y!s4%!#Lp/5CO2S<CQ2w!sQ,DO2S<EQ1IQ!s?+!#7f$FO2S<GQ9:Q<CQ<D!s+$FQ9;!s/$C!#7f%<C!#LED!z:$!#IW%5C!#7W3H!#7W~!#7W~!#7Wm!#eH42jO1O3S<I!#7b'JO7S<K!$5ge!{m-!sS?<!#87T!|I%!#87%Q;S!/%?$<MO2S<NQ!$//-1!|e&O!#N4$<O!#8N7P!|x%p+04B!#8J~!#8J~!#8J75?!#8JED!#8JAEO4eS<Q!#8J,FQ8Jf4!#_]0BO2Q;[O3S<R!sh4FO4!#HS-!$sK'f0Q2w!sg'@O2S<S!s4'HO2!tY6IO4eg03=JS<T!st%O2S<UO6!s$1g03=kS<V!sb/!$u5%9Q8PO3O4S<WeQ<Wg03?2S<X!ss$!t:'RQ:zO3S<Y!s['I!s/'!$u|'!$vL'!$w#&!$wR'!$x5'!$xl&Q89!$v3+!s$,S<ZO3S<!vP$\f0O4Q!t~+RQ:zQ<\O4S<]eQ<]g03@@S<^!w7$!%6D&UQ6bO2S<_!%qZ65UQ6fO2S<`Q6hO3S<a!sG6jO2S<bQ6lO3S<c!sG6nO2S<dQ6pO3S<e!sG6qO2S<fQ6rO3S<g!sG6tO2S<hQ6uO3S<i!sG6vO2S<jQ6wO3S<k!sG6yO2S<lQ6!wW$m!sG6|O2S<n!%=O,S<o!sM6~O2S<pQ70O3S<q!sG573O2S<rQ74O3S<sQ5!us$!u6$uO2S<!tw$wO2S<xO2S<!te$zO2S<{O2S<|O2f`Q<^Q<aQ<|f\!s1$cQ<{fX!s1$eQ<zfT!s1$gQ<yfP!s1$iQ<xfL!s1$kQ<wfH!s1$mQ<vfD!s1$oQ<uf@!s1$qQ<tf<!s1$sQ5nf;Q1rO4!s$7!uR,<_Q6cQ!$76'U!$76VR!$76B<}Q80O2!%Ai0<`!tH&<}Q!%&e$!%#x$4CO1O2S<~!%&X$=!s_5b!s_95E!s_$=1!s_&2!s_4d!t@:QO1O2!s\&3!s\4f!s\-5!sD4h!sD-!tX+N!tX%4!sT4j!sT7;!sT%!t&5l!sT,<~!sD4n!sr-!u+5p!sD,=1!sD4r!sb-7!sD&5n!#zs$!s$3S=6eQ=6eg03@[S=7Q<}!yA%21Q6]!$<,$AcS=8O2S=9Q!&1A$=8Q1OQ80O4Q21Q!s=/6eQ=!s=7iQ=2!s=6mQ=3!s=54yQ85!sT6sQ=4!s=6ZQ=!sT7xQ<~!s=6{Q8!tA66!vg$!s=472Q87O4Q2DQ=9O!$hU3!#7o%=:O3S=;eS=<Q=;Q<^Q1IQ2oQ2wp,!,T=7!s%~!s%I5UO1!s$~1O1S==O1S=>O2S=?O2S=@!z_$!#Bx&4!s:$AQ2wQ4?Q!sM%BO2S=C!sM&!#[/01N!,hj$=DO2S=EO2S=F!sv0!#4Z$S!|z%G!#pa+S!%H>%1!ui&S=HO2S=IO2S=J!#82$=KO2S=LO2S=MQ<^Q2oQ=?!#`_~!#`_LAQ!$>F1B!$>F&!#DY,!#Or~!#Or?!vB~!vBL!#n_[!#MV:?Q<JO7S=N!$k_I!#o1,!{+%!$+@'!$DLH=P!$DL'f1Q<MO2S=Q!#]?$=>!#Km0!$DI%=Rf0Q2o!y%~!y%]O4S=SQ<^Q=CQ=L!s/$AQ=B!y@~!y@~!y@A!y,AD!$Jy/Q;?O7S=T!yjI!$K^%BQ!#\N-4>O2O3S=U!yuRV!$KC+1JQ3Mf0O!-va$=W!#S'&gf1!t,$S=X!z/9Yf0Q2m!&Gs'F!#43~!#43~!#43~!#43q!#k<E!#ZP'O7S=Z!yqI=UQ6SQ!#4RS[!#4R-!#jx$!/U|$=\Q2wQ=X!#4Z;]!#zh$3M!yT$O2S=^!y^~!y^^O4S=_Q<^Q=FQ=KQ<^Q3EQ=E!#>F~!#>FS3F!#nc0!#>J~!#>J~!#>J~!#>Jq9!$KQJ!#>G/D!#u`'!|pK`!#>D/;O2!#>A%D!|e9af0Q3E!x|~!x|aO4S=b!|[$JQ5n!s/$GQ=I!|[~!|[U!$/t-p+05e!v_~!v_TS=c!#uv~!#uvi!$6`:v!|AVH!#~{+=d!|DCQ1fQ;y!|1&HO2S=e!|4/!$DY'jO1fJO2S=!v{%!|&~!|&O!#`G,!#Qz-g03BkS=g!#`;%V!#`;VS!#`;B=hQ7}O2S=i!#ov$=iQ=>O!$9_&!#ST&=gQ=hQ7~O2S=!&|-%=j!sO=8>O2S=!&zk%=k!#5V$!sO8?O2S=l!sO&l!xd%2!#]2,S=meQ=meg03CoS=nQ=h!#\w%5]Q1fO2S=oQ6`!$C<%7}Q=>O4S=pQ21Q!s@0~!s@&q!s@38>Q=DO4S=r!s@4?Q=HO4S=sQ2DQ=oO1S=t!#[&+uO2S=veQ=vQ1rQ5neQ5neS=wg03E8S=x!w}&W!w}WT!w}DyQ=tO2S=zeS={Q=zQ<^g03FAS=|!#mJ%V!tO&X!tOWU!tOD}Q6`g03GIS=~Q1vg03HOS>0!%g}&tO3S>1Q1{O4S>2O4S>3Q1IQ!tl-!sh$Q!sc$Q>0!%j1%!&dh%!-;9$>4O3S>5!sk&6O4S>7!skB3Q4mQ5?O3S>8!s^&9O4S>:!#Zy$>;O2S><Q<^!#\e&DO2S>=Q1JQ4uQ:rO2S>>!#@J~!#@J~NQ6OQ!#PcQ4Q!#I|%!#Pc$CO2O3S>?!#@<P>@!t}&!#PR+pQ=X!su%!#@>6>A!#PP0H!#F9~!#F9~!#F9E!$Nu$5KO2S>B!$Nu+5K!$Nu':r!$I2'>!$xJ%S>D!$Nu/5K!$Nu3>E!$Nu/!sk,!w&$5S>F!$NuD>C!$,[:!z>]!#Q0I!z83tO2O3!zQ$^!z;RG!z;'\Q!%5-$=X!su$!v13!z;+Hf0Q!#Q,,K!z;0!$'g~!$'gY!#;|+!$LC$=!#v_$S>I!-@X$>J!$mY&Q>I!uq,O2eg03IUS>KQ=}Q>1O2eQ1vp-0g03JZS>L!#67&!~R$Mg03K7S>N!#6[,g03L;S>O!sO0PO4Q!sy&PO2!&&/,101eQ>3eS>QQ<^Q>7Q>;!#6i,sO2S>R!tw&4pQ>4!tw&S>S!#6q~!#6qQ1!$xw:!%Z+2;MO4f!%#''O!$xXC!$X$V!#7L%>!#an&!$WrA!srG!$7Q,1!-Rz&O3S>T!t23;>O8O8!$wxZKQ;N!$I&-]!$v{PS>U!wV,!$6{,4mO2O2S>VQ5qQ;z!~=+!&0]%;zf3O2!sW,!$mI%!$vNAS>W!#pd'Q4pf7!%=I$!$tu$!#Of~!#OfL>XQ!&#I%oO2S>Y!&#I,o!%DK$>ZO1S>[!s<'!&#I'oQ4p!&#>+!sd$\!%{h,>]Q!&#9%!sA$^Q5j!#3v+>\!#:C$>\!sE$!#:E+_Q!&#%%!s[$`Q2w!tV&2S>aQ!%{y%o!sf%1JQ>\!%{y0>bQ!%~|%!sf$cQ>Z!u-'!%{x/>dQ!%~w%!sN$e!sN,>\!%~w->!s_%!s=$1fQ8oQ8qQ8rQ8sQ8tQ8uQ8vQ8wQ8xQ!%|H0Q8{Q8}f=!%|N0!u`$Q5jeS>gO1S>hQ1IQ!%{s'!tX$iO2S>j!#4d%!#4X/!#4RE>BQ>DQ>EQ!#=90!%L68!%lF2k!%jY/4!{s$k!%lc3aO3S>lQ9s!#I2%!%jF5W!s/&>l!%jF$>!%nn-!#5Y&!%j8+Q!%j3B5Q9xO4f5!%hc,5!sI&;L!s=/!%i]A5Q9{!sn:!sI-!%0s,3O2S>n!t01O4!#76[!%dqK3!%dX6;!%hO'2qO2S>o!%dX->p!#6LY!#7~F7!#X}&>q!%/s:7O6S>r!#9=D!s=;!%m+U>TQ!%lt1>s!v~J!%hX3>TQ:?O3S>tQ!%lG0>u!#;__>o!%en0>v!#;;Z!%ccF!#q^+S>w!#gtK!$Us0>4!#GT3S>x!%ZlD!#<V3N!s+$O!s+$P!#<h$!s+$S!#4;8!%Y7'2!%X>+5O2f3!#9G+!#93'f4O2f6O2Q>ZQ!%Yx'>y!#7f%2pf4!%-2$>z!#:H'!~%%{f6!su/!t>$5!#;&%|Q1If:Q1JQ:i!#sz%Q!%Y0&!#D~'!#>'1!s+5!#>=0!%V/4!%5w%f0!$6s$fG!#8D%}fAfGf@p,1SfHfFf>fMp!0_J%4KO!#=q$9i2j6__sat!#>w$ji2k7!s6$!'ML%ki2l!s7&!$Y~$li2m!s7&!$P8$mi2n!s7&!#K`$ni2o!s7&!%G;$oi2p!s7&!#@3$pi2q!s7&!x_%qi2r!s7&!xj%ri2s!s7&!%Ua$si2t!s7&!tx%ti2u!s7%!'PZ%u!s+$G!s+$W!s+$!yi%Y!s+$Z!s+$[!s+$\!s+$]!sJ-!%V=%!s+$_!s+$`!s+$a!s+$b!sz-c!#LO86O2S>~!%[|$?0!#LO+~!xV,O2S?1e!#KR&5O2S?!#LP&Q!#LK+6O3S?3Q!#LF/Q!#LA+!sE$4!#LA'?4!#LA2S?5eQ>7eQ<^Q>:!#n}%6!zB$!-hR&?!#L7&?6!#\&~!#\&~NQ!${Q0!#9hE;!$,QQ?7!tg&;BQ>V!}C4RS?8!$::/D!#[[~!#[[~!#[[E!#D19!#ZD~!#ZD0N!#9nW5?O2S?9!#ZGX?:!#ZG&Q!#7Z%1!|I,!x}7;!$:6/G!#ZE~!#ZEz3O2S?<!#;/$?=!#4t'?<!up,O2!#4q'8O!#4n59O3S?>!#4n;!sE$?!#4n+?!#Z15:eQ1rO4S?@O4O4g03LXS?A!sv/!#pb$!sy$O2S?BQ>2Q21Q?BQ>6!s/'9Q2DQ?B!#m$&S?CO4S?DeQ?DQ7[Q6]!si$8Q1fO2S?EQ5]O2S?FQ?FQ6]Q!s7$p-0f0!sM+p-0f1g03MaS?G!&a3%6`Q1=Q5]!%'I+!#o+$^!#o+V[!#o+4S?H!#o/0?If1O2!&Iw$f!&H:%v1si2w1kn200112I00012112v12wi2x1a!s?&x!s?'I12K!{L$xS?JQ6`!ud%Q6`!u_%Q80Q4[O4Q46O4S?K!vp$F!sN76Q4rO4!%Ew+S?L!sS=3Q4mO4Q42O4S?M!sN=0Q4C!tK+N!sN?5?!sN+O!x\$FO1S?PO3S?QO3S?RO3S?SO3S?Tg03NfS?U!w~&3OQ!,{&'8Ug03P1S?V!$pJ%8UO2S?W!$$P~!$$PK!#6&2!%`RPTQ::!&6h+!#5M:!~e$!'gT%4f!%`W~!%`WU?X!$+x~!$+xi!$GJW!$F_&:DO3S?Y!#u66[O2O3S?Z!x/+!#;CD?ZQ9~!#;8%!s7%Y!t0&[!#;F&!%SrJQ2gf0!%|#$?\Q!%|p$0!$GQ$?]!/9=$?^!#8s+^!yS$!s1$\!s\&_O!%T@/2sp!$}c~!$}cRO:S?`Q!#7rCY!#7rVV!$#xB?a!#o|$?b!%wm-O2S?ceQ!s&&S?dQ7[Q?FQ?JQ?LQ?SQ!#4p'2p!&aB'oO2S?e!#KB%f!wo%Q4lQ2gQ2t!~8'O2S?g!sR&hQ?eO2!s@/iQ4s!&kg'32!#7x'1S?jg03QKS?k!#5t%?jO2S?l!#5t~!#5t~!#5t26T!#5tM!vP+!#5y~!#5yTm!&gb'!xM$nQ!#jv&!zl%!#jw&!xc$!+95&!sP$o!#jx,?p!&gb'!sB$q!#jy/?o!#jy$?o!#jy0?r!&gj'!s\$sQ!#jo-!s\$1JQ?o!#jo0?t!&gj'!s\$u!#jH+?e!#jp-?v!&gj'!sO$w!sO-op!&gj-?x!sa$f!t:$fQ>YQ>]Q>^Q>_Q>`Q>bQ>cQ>dQ>eQ!#kD2ZQ!|#+y!vX+Q?g!vW-h!#nP$!sN+z!vV/{Q8a!sA,|!vU1z!vU&z!vU2}Q8e!s[,~!vT1z!vT&z!vT1@0Q8i!s[+@1!v&-h!vS/@2Q8l!sN,3!sN-zQ?g!sN,4!s_$!s=$!#nETQ>hQ>jfEQ>gO1S@5!#_0+@!$I5$@!ui&S@6fM!sL&7!sL,H!sL%H!sL+8!#n^Y!#nRC!#n^>!#nA'TO3S@9!#nu2>k!sI-b!#7p'!#n^5g!sX,!#nY$!&[m6!sQ%!&^?'V!tT3>kO3S@:!t9+!t77p!sm4U!uC4sO3S@;Q9c!u$'!&[X7!#p:=!#ny&9!s624!#o'%8O2S@<O4S@=O4f2!sb;yO4f9!#pYK9!#pY$9!s=5!tB$9O2S@>!sl$3!sf;!sO$7O2S@?!tI3!#pp~!#pp$!&T[$UO2S@@!&VU<1Q2>!%kq$!&VW1@A!#l6ZZ!tgG2?O2S@BQ6SQ!$%s'S@C!#pm[!#p#K!#Ff$!v&$@@Q:GO3Q6TO3!#p=6!v@'!#?}%@DO3Q@B!vC0E!#tB}!tM$7!tH$F!#HAG@F!vm0O7S@G!vm~!vm$!vg+=!vb?2!vb+HO3Q@F!vb0I!vb~6!yq+JQ!&P#/!v,y!|x/>tQ:6!u_0K!#vg_:;!#vg0@L!su+!#OWW\!#NS+@H!&RD$@M!#OAM@M!|G&!%|e'\!s/'!|r$@DQ:?!|l&!%ee-@N!&R]J!#voEQi2y4__x7!s4$yi2z4__x!s`%zi2{4__x9!s4${!#dw$!s+$S!#=0D!#wS'4!#wS+9!&+_$!#wS,f:Q>iO2Q!#w@+gQ2pf6!&,f$@O!#LC,@P!#wP+5O2S@Qf:!#xG69O2S@RQ2wf9!#Ah%S!t/0pf8!#d@$@T!sw,6O2S@Uf;!sw1:pf?!sb-f:!sW,7O2S@Vf<!#xz3;!#xz$@W!#S{&!t>$rO2S@XQ:q!#Sf':q!uR,Q2pQ@X!#TA%:f8!#O3-!s$%!#ho'!s+M!#y]B!&Pf$y!s+$z!s+${!#yu2wfU!va&Y!v{&GO2S@ZfAfGfNfU!#z''OfV!#z/$f=fTf<f[p+01YO!#Lv$!#x-%!s+$ui2|!#x4%!#V8$|i2}!s7&!#yu$}i2~!s7&!#k8$~i30!s7&4pB2130i31!s7&5!s7$1i32!s7&!{e$32i33!s7&!{p$33i34!s7&8!s7$!#zg$!#yS/i353H!#{l$35i363H!#z|$36i372r!tl$37i382q!s2%8i393H!#zn$39i3:3H!#{4$3:i3;3H!#{R$3;!sk'<3H!#|/$3<i3=2r!uw$3=i3>2q!s2%>i3?3H!#|e$3?i3@3H!#}'$3@i3A3H!#}I$3A!tr'B2H!v{$3!#Q3$!#{`r:!#YC>?a!&-S8O2S@[eQ!s&'!#X>+MQ?R!#X>'!#R$$s!&,0%;ag03R!'14&;aO2!#W5~!#W5~!#W53!&hL$^O2S@\!#W@N^!#W;~!#W;T!#f3~!#f3~OQ!&9pB!#<`$;UQ@\!#<z$!&9{R;X!#7x%;W!w}$!&9o~!&9oeO:S@]!~7C3O2S@^!%yn-O2S@_eQ!s&'!~5,NQ?QQ!#q?2D!#q?$Q?VQ?WQ!#lb~!#lb~!#lbC!#lT$>?!#C{M>?!#l>'!#l0U!#k~$?]!$Y0$@`!#?4'@`!#kt$!#ki~!#kih@a!z;<?b!%qS-O2S@beQ!s&'!z0,OQ?P!z03!%p|$!z0~!z0~!z0U!#s^'?9O3S@c!#K;Nc!z>h5?O2S@d!z>,d!z>~!z>qe!z>?!%gG,O2S@feQ!s&'<T!z>%O2!%e&$S@g!%e1%T@S@h!sx&?a!$$o%?KQ?TO3S@iO3S@jeQ@jQ5_Q6H!$$d$@kQ@iO2S@lQ1eQ@kg03UFS@mQ1Sg03VMS@n!'aH28?O1S@!'m>'S@pQ1xQ21Q1vQ1{!s/4xQ2DQ1vO1O3S@qO3O3S@r!sC$?Q=8O1Q:|Q=8Q88O2S@s!s?6!&In'@t!sD6@O2S@u!s?6BO2S@v!s?6DO2S@w!td$!s?%O1S@x!#cX+S@yg03W`S@zQ1qQ=:Q=uQ33Q!#wQRW!$0E5@{O2Q?CO5S@|O7Q!w[%}dQ@}g03XlS@~p,2fxQ1SQ@nQ@pQ@rQ@y!tR&?Cp+05[!tTQX!tT6A0Q7`!#y$$Q1q!'m3%YQ1tg03Z7SA1Q84Q7AO1SA2Q21Q=8Q7f!+lq%!s4+!#wp'A3!s<&80!sE,4!s@$4!s7-2O1SA5!s7-3O1SA6!s7-4O1SA7!s7-5O1SA8!s7-6O1SA9!s7&=!ss'8@!s/'H!sR,7iO1SA:!s7-jO1SA;!s7-kO1SA<!s7-lO1SA=!s7-mO1SA>!t+'D!tG'!u^'=!v<'=3!s[-rO1SA?!s@'!uy'<~!sm'!u,'=!vl'8!v_+!us-7y!w4/7zO1SA@!s7-{!sE0|!xT%!{4$3SAA!{4,!s$?SAB!sA=CQ2Dg03[@SADO1Q@o!t=$oQ!%+D'!%+3'!%'z'=s!s/&!%+''2!3Yk&==!yB%E!%`[%!sJ/!#~]%!sB8]!s=84!sT942!s=93!s=94!s=95!s=96!s=86Y!s=87g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!%4;+!s$cSAF!t3$~Q>1!s/'5!s/'8!~>$~!$De'AGQ2D!$ED%=~O2O1SAH!sJ'Q!$E_$?FQ=8O2SAIQ6`!s4%Q?OQ8D!uD%!s=0NQ8B!s=6MQ8@!s=6L!'si+!sB4KQ88O4Q2DQAI!%kb-SAJO9SAKQ<\!#@3%5_Q6]g03\FSALQ6H!%|z$2SAMQ6`Q!s9,Q!s[$O4SANO2Q1eQAMg03]OSAO!#;p+1x!#;s%!#=M4A0!#<d&APQ!%~1&8QANO3dQ6Wg03^PSAQQ16f0O1Q16f1O!0_^$eQ16f2O1f1f0!'-7,^nSARf3f2O2Q!s/$1O2O3SAS!#eX-QAR!1RU$!s/%0O2!sh&6f3O1!sA$!$%h&ATQAS!sB&4O1!t$$!sB&g03_X!3mZ%3f0n20!$K]&12!s-%0i3C2b2pB013Ci3D2b1!s2$DpB012KSAUQ!uR4ATpB113C!s+$DpB1!sO$Vf0Q1<Q1sQ6cQ1qO1SAW!&YO&q!w@%!uM$!sK%!uO$Q1<QAWO2O3dO!#cR$cSAXf6f5f4f3f2Q8RQ@kQ@i!s+$!#Et&!$:_$\!$:_VY!$:_BAYf0O3i3E1l!u}$ESAZf1Q@m!yA6APO7f0O6ON!+/m-g03`<SA[QAYg03aASA\QAKO1SA]!xt%IQ!3e'&Q!3d~$3bESA^g03cMQ=:g03dUO2SA_QA]O2O!3aR%A!&iF$!+,`,!1Eu%SAa!#jK,0!tP%eXSAb!$Pj%ZQAYQAKO4!+1W:!1H<%5!1Gv$SAc!+1W,!%yj$!uA$f\SAd!uA&eO2O1g03g^SAfQAY!se$g03heSAg!sJ&hO!0b,&!#lk&!+/D$!+3:/A[!x=&]!x=WZ!x=DiQ!w=0!vd5_!vd'j!vd2Q!v_+[QAi!v_@]!v_&[!v_&k!v_5iQ!vR%QAfQAi!s|&!v@9!+6RF!-pB%5!-o|$SAl!t@-7B!s@,!+C}/{Q1xO3SAm!+4k'SAn!sF1!z$$o!+4q'SAp!+4t8!-p<9SAqO!+C~/!xR1_!xRW\!#KI6r!xU2s!xUC!23-%SAt!xU<]QAs!xU@!25H%5!25&$SAu!xU5s!xU/!sS&!xU4!v20`!v2W]!{^DvQA]f1!v/6H!#9f$SAw!v8&b!s5%!y0$y!v;<^QAv!v;@!1H`%5!1HB$SAz!v;+1!v;'v!v;/v!s|&!v;1!{bG!-lg%5!-lI$SA{!{b4!-lc-!{H%!{-;!-l,5SA|!{1%}!{10!ww+b!wwW_!{'7~!wz1B0QA]f3!wz86!wk$B1!u,&e!s5%2O3SB3!wz<a!u$&c!u$W`!u$6B4!u$25!y%@!2<4%5!2;n$SB6!wo+4!y%&B5!y%-B5!sS%!y%4!v+47!uu%7!v+&!'D=$B8O3SB9!v+<b!v+&d!v+Wa!}#CB:!v%@!,7T%5!,76$SB;!v%+5!v%':!v%/:!sS%!v%0!|&G!-j2%5!-il$SB<!|&4d!|&Lh!vu%=!|,2B>!|,$B?!#880!wh19!sb%@QB=O3SBA!w\<e!w\&g!w\Wd!w\DB!w\@!2AA%5!2@{$SBC!vL+8!w\'B!w\/!v_$e!w\3!uD-f!uD&h!uDWe!uDDD!uD@!,5?%5!,4y$SBE!uD+9!uD'D!uD/D!sS%!uD-!yxG!-f%%5!-ec$SBF!yx4h!yxLl!y<%G!yx3H!yx%I!#7#0!w''h!w'&j!w'Wg!w'DJ!w'@!2E8%5!2Dr$SBK!uu+<!w'&!tk%k!tkWh!tkDL!x//!sZ$i!x/1!u+9!,2s%5!,2U$SBM!u++=Q6c!#f'$BN!sH,O4SBO!'%g+!s{-!sa3!ug+l!ugWi!ugDPQA2!ug+P!tp%2DQADO1O3SBQ!uoBm!uo&!3A^$SB!+Vz+>Q!ug%!3Ax&!z@%ef0O1QBOQAUQ!#R/&7BQBN!#R#%7A!#R#17B!#R#'BN!#R#/!{S&!+]E$7AQ1rg03ihSBS!s7%O2dO3QBNO3Q8RQ1=QBN!sV$!u?9!2It%5!2IV$SBT!u?+@f0!s?,O4i3F1bpB013FSBUf1Q7Bf0O6!s~;!-fc%5!-fE$SBV!s~+?!~,&!-f_&g03jKSBW!#3$B6!,2'%5!,1e$SBX!#3$3n!#3$J6!,1I9SBY!~z'!&Rg$!za0!v:-!t?&!2M+-AmQ!4;4-AO3SBZ!#L]%B[!sH$oQ!4:v-!sH$\!sH']!tw1HfB!#4s$^!u$&!2'u$B_!#5&2`O2SBaO2SBbf0Q<^QB[QBaQAmg03jeSBc!#NA&v!%#c$f0Q:`Q5nn0113F!+]d&i3G1e!xL$GQ1rQ1x!xJ$:`g03kASBd!uQ0BO3f0O!$?6$ci3H3Hgo!sb$HSBe!tQ$]QB`QAo!&Kc%!uI+A!&\3$BfQ6dO3SBg!sD3fO2SBh!&\3$Bi!sD3jO2SBj!&\0$Bk!sD3nO2SBl!&\,$Bm!sD3qO2SBn!&\&$Bo!sD3tO2SBp!&\#$Bq!sD3vO2SBr!&[|$Bs!sD3yO2SBt!&[y$Bu!sD3|O2SBv!&[v-Bw!sJ3~O2SBx!&[s$By!sA/73O2SBz!&[m$B{O2SB!sw$}O2SB~O2SC0O2SC1O2SC2O2SC3O2SC4O2SC5O2SC6!ss/2=O2SC7Q6cQ5CO1SC8O3SC9!ww$gQC5!#35%!z,%0!,SW$1=!sh%f0!wy$!~^&C:f{QBff9Q6bQ5_!#\`$Q6bQ21!{+$!4A2&!4@o'2=Q!4?G&SC;!#Qd$O6!tH$iQC4!tH3f!tH2h!tH,<fwQBhf9Q6f!tH-fQ!s|2kQC3!s|3j!s|2l!s|,=fsQBjf9Q6j!s|-j!s|3mQC2!s|3n!s|2p!s|,>foQBlf9Q6n!s|-n!s|3oQC1!s|3q!s|2r!s|,?fkQBnf9Q6q!s|-q!s|3qQC0!s|3t!s|2u!s|,@fgQBpf9Q6t!s|-t!s|3sQB~!s|3v!s|2w!s|,AfcQBrf9Q6v!s|-v!s|3uQB}!s|3y!s|2z!s|,Bf_QBtf9Q6y!s|-y!s|3wQB|!s|3|!s|2!}M+!t&'Cf[QBvf9Q6|!t&-|!t&3yQB{!t&3~!t&170!s|,DfWQBxf9Q6~!s|-~!s|/!ss173!ss24!ss,EfVQBzf9Q73!ss,73!ss-O!&e~5SCFg03k`SCGQ1=Q!~f%!#BD&60!#BDVm!#BDBCHg03l>SCIQACQ2=!tl$1QC8f=Q2=O1SCJ!u8$=QC8O2SCKO6QC9!v%&C8!uw/C8!uw'QCKQ2HfB!sv$f0O6SCLi3I1!$Nu$IO4QB\ei3J2_H!sW$J!#<G$f:f1g03mBSCMf1QC;Q2FQ6Wf0O5O2i3K2Hr!sU$!%7Q$0SCN!vX'i3L3Hms!t,$L!#;;&M4__rc!s:$M!s^$Li3N4Hinv!s4$N!+XX$n211100001012!s/$0!#F{$ci3O3Hf!tA%O!sSEP2HR!sR$P!sRC!s+$1!sL'0!sL-122!sL$213Gi3Q5Hacc!uL%Qi3R4Hac!uF%Ri3S4Hsok!s4$Si3T3Hfb!s3$Ti3U3Hv!s3%Ui3V5Hpin!sk%Vi3W4Hsc!$SK$Wi3X4Hsc!t>%X!#Oh;!+w\7Q1x!+w]$COQ7BQ!+vWNCOO1Q7XO2SCP!+vO:CP!+vO1!+u~2ei3Y2L!#t^$Y!#tO$!+z?,OO1O2Q75!s5&P!+y<%Q!,+6&!s>13!+yf+!sP'O2Q7T!u%$!sX1R!sX'!#S5E!2FQ%5!2F3$SCQ!ve3f2!+zr5U!+zr&CR!+zr6!w,5!2G:47Lf2O!,1X1SCS!sG5!w$/SCT!#TX8!2G:5SCU!wT1f1!vD0S!vD&SCV!%SV~!%SV~!$itE?!$jk0CW!$kb_;uQ!&[h-SCX!su+;?O8SCY!'PLO!wU$f0!wM&Z!|+%f1O2f!#~y&C[!xA-!'P5,!{?:!#Mq,0Q7E!#Mq2!yo'Q1x!z95\!sH6!z:1!#Mq1IQ!#M\2!z-1!y~&kO1fGfK!#S}%!$H-~!$H-Ki3Z2Z0pB013Zf0O1Q2RQCVO1g03nMSC^!u0&T!~D&Q7PQ1J!s;32wQ1O!s;,O2!~},!sJ'O3QCR!vo$!sg-V!sg7VO!,0{>!#~0/!#4D'!,/r5C_p!#~f'!xa3{!xa5`!sH6!xa1a!xa&!$$R0O2O2SCb!#3a0!uV'W!uV'!#3[~!#3[~!#3[G:Q:Q!~d+c!~d+!~_SJf0!#9?%dQ!~JR!#Zp,!2}5%6!2|o$SCe!~d/H!s@,!y%%!xe%!xI+!#9@065f1O2SCf!~8Fo!~8$O!~8~!~8V[2T!$5C$[!~8%!|s-W!}\%[!'8D/Y!#dN%[!#I0%A0!#HJ1gO3SChQ!,28'!'8/+!'8A'!'8S'!'8e'!'8w'!,0/-{Q!,0&%HO4SCi!s@/g03noSCj!,0I%!,0m%Ck!t93!,21%~!,1g/4JO!wz$lO4SCm!sP1X!sP1~!sP%nO4SCo!sP054!,2c06!sP%pO4SCq!sz1Q!sP19!sP%rO4SCs!sz1;!sP1=!sP%tO4SCu!v774Q4jO1SCvO4SCwQ!,3;+CxO3SCyO3SCzO3SC{O3SC|O3SC}O3SC~O3SD0O3SD1O3SD2O3SD3O3SD4O3SD5O3SD6O3SD7!'Qq+Y!,3^2a!'Qt%4sQ8SQ8TQ8XQ!,2]&Q8[Q8`Q8bQ8dQ8fQ8hQ8jQ8kQ8mQ!,/62!%?vQ8~Q!,'Z$95Q99Q!+|S[!'KR,!+S{1!%%8;!%=x2!td$7jO2SD8!s:'_!%=W,`!#\h%D9!+w6?!sm%kO2SD:O3SD;!sH'h!%?$,cO3SD<O3SD=O!%=~+SD>Q!%@z:D8O3SD?!s='!+tU'gQ9j!tg'@!tg6D:!%?X,dO3SDA!t@0B!t@4i!t%-!s/%TQ!+}&'DC!t278Q!+{C$!s|+D!s|4_!u03@9!+z~'SDE!s|7!uc+jQD<!#Uo%!t/'F!t/,!scBUQ9!%Ca0SDG!sc&!tu+!u|/!xM8!x4,!%CG'h!+{$'!%C-5SDH!sB'!sH&!&4QJ7!%B-$7!%A<+SDI!%C394Q@?!sR1!%C34z!sE/!sQ1!#>DB!+t:CQ!+rbD!+q/C!&1hW@H!&1h2D!+nfD!%</D!+oR[!+n%:Q:TQ!+li$SDK!t'[!t$:VQ!+k|?ZQ!+k4$SDL!%>wY:YQ:[O7SDM!sg[!+hO;=O6SDN!+lyyRQ::Q@H!#Eu&D!+D-;>O6SDP!&Iw-!+hC5!%<hb!s+$!,=H$!+BL/!s+$U!s+$Vi3\4__p6pB013\!#:^J!%<j67!%<j$SDQO!%;y36O2SDRQ2wf6!,AE&DS!+gP/6!%;y$DTQ2pQ:!%P?$DUO!%;A04!#\K$!&6,'DVQ!+g]-6!%gl$DW!+g]$7O2Q!+f_$DWO2!$$+&f9!#UK$DX!+gS%@!&Sz%f9!%>R$DY!+E:,=Q1JQDY!+gI2?!tC,9!tC&Z!s-&[!sd-@!sd$[!+Ex8:!sW&\O2!+g5/f<O2SD]fDO2SD^!s=,;O2SD_f!-oL/2pf;!%>:$D`!#R6$D`!&2Z&D!#PG+!s+_!%=|N!+gj;pB113\!+&D,64O!+&D$!+h&%:sQ:tQ!+g`3!sS,!+gj'Pp+01Gp+01K!+ge&3lp+040p+04!#M4%!+e4$!#M-$!#Lh^G!#Mx%!&8,~!'b=CZQ!%0I'AY!%ls$D!%ls/!'bH8AY!+eN'!~I$!'bH0YQCgQ89!'a^+ChQ8:QD6Q!+e='Yp!%<2'!2?0$!%%h~!%%hJ!'Hr4!&/_0!%:e~!%:eF!+[N7;GQ;IQ;JQ!+Z#xQ;RQ!+Q]<`!|5$!+Q]~!+Q]-!s+$!&2X/Q!+KOB!{F26O2SDc!#5+%dO!+KUCAYQ!+KUB!{S%:!{S1=QD5!+KR/Cg!%$b,DeQDe!+KR/!sk%=O4eSDf!sn-AQD4!#R;/!+KR,XO1!s0,f@!#RF%!sB-!+KR0Y!+KR-!|}~!|}N!+4R$!#\e+!%0{~!%0{R!+I~+XO!+Hx$!+I]+!s8%!+I]5X!xM%gQ!'WZ'!sc'SDh!#<J$!sC4iO2SDiO2Q9:QDgQDh!s+$iQ9;!s/$g!'{z%DgO!+IAI!y-0!$l8&!tm,!+IA%!+Fh$!xvr;nQ;pQ;qQ!+ENT!&B91!#DL/!#Qz%!#Qt'!,Q/$!4Tn$OO2SDjQ>kO3!sE'bQ9]O3SDk!#Qw%Q!&_7:;L!#Pd1>nf3!#Pd,!s2-O4SDl!#PgC!%I;9P!#O\D!%N'&5V!'?U+7SDm!#Jh|:C!%<g&;QO7SDn!t9Z!+8eH!%g9$:QQ@H!%aD'SDo!&oY-w!#K[W!#KC%SDp!#Jr3!+fD$f1!vs%2SDq!#Fo+3O2SDr!#Jr$sQ1IQ;zQ1Jf!,_g$Of3!sW%t!}j&rQ2wf3!+Hy/!#FHE!#F0%SDuf0Q2uQ5Sp,1S!/:?-Lp+06!2T3$1Hp+04Jp+05mO!&U|$!&H<~!&H<_!#E,S!w4$v!#ND%w!+IC?AY!+IC3!#;n3A!#<[0CQD3!#;k/!+I=:Q!#;j$!$6l'<1Q<2Q!+ER6<5Q<7Q!+C]~!+C]_<:Q!+@52oO!+-i~!+-i~!+-i'!yK'D!%M`$SDx!#KJCB!y@BC!y@1EQD2!y@/!+@5,p+01A!#Az%5CQ<>Q<AQ!+:q1<EQ<GQ!+92~!+92_<LQ!+4k-JO2SDy!wE$!y'~!y'~!y'3!+4nCAY!+4n>!y$%E!y$1FQD1f<!#Hv0BO2!#Hn8F!sb0CiQD0f8Q1J!s_'HO2!s1'@O2SDz!tN5Ci!sj1kQC~f4!'#8+Dz!tI$O1!s_4k!#K$2C}Q!#JJ-CmQC|!{C0!0-J%Q4vp+01U!#u_&vQ!#J8'4v!+HU,D{!%Vu~!%Vui!%U{E!'k,+JO2O3SD|Q:0QD|!%i7A!#?F$!v:,!+w@$!|S$}QD}O3!#=|$!+HU~!+HUYD~Q5PQ4v!+H&$E0Q8Y!s4%!#Kh%6=Q2w!sF,1O2SE2!s?097O2SE3O2SE4Q9:Q6=QE1!s+$3Q9;Q6=Q6=!#KN%6=!#KND!z2$!#K@%4v!+HJ2E5!#6>~!#6>]!$2qW!+GCg!z[-!sS?D|!+GCRE6Q1fQ!+G,3!{=$E7!#fT$E7!+G,6E8Q!#93~!#93~!#9374~!#93DCl!#93@Cm!#7c0oQC{!#6p/!05a%Q52p+01!#EE%Q52!#3\+52!#6p,E9!#6p~!#6p~!#6p:~O2SE:O3SE;Q:0QE;!#6sW!sl$<QE<!#6s~!#6saE=Q5PQ5!-5j%E>Q8Y!s4%!+XJ02O2SE?Q2w!sQ,@O2SEAQ1IQ!s?+!#6~$BO2SECQ9:QE?QE@!s+$BQ9;!s/$?!#6~%E?!#6~D!z@$!#6~%52!#6~3D!#6~~!#6~~!#6~{E!,x;HE;!#6~SEQ!#6~7!{H$!,H0%EF!#6~7G!#6~~!#6~~!#6~9X!#6~En!#6~Ao!#6~0qQCz!#6~/!0=d%Q57p+01M!#6~&7!#3g+57!#6~-H!#6~~!#6~~!#6~956O2O3SEIQ:0QEI!#6{V56O2SEJQEJ!#6{~!#6{bKQ5PQ57!#6P%LQ8Y!s4%!#6{07O2SEMQ2w!sQ,NO2SEOQ1IQ!s?+!#6{$PO2SEQQ9:QEMQEN!s+$PQ9;!s/$M!#6{&M!#6{E7!s%$!#6{$7!#6{3R!#6{~!#6{~!#6{|I!#6{HI!#6{SSQ!#6{6!{H%T!#6{%T!#6{7U!#6{~!#6{~!#6{854!#6{Ep!#6{Aq!#6{0sQCy!#6{/!0FB%Q5:p+01!,/Y%Q5:!#3g+5:!#6{-V!#6{~!#6{~!#6{:9!#6{$WQ:0QEW!#6{W9O2SEXQEX!#6{~!#6{bYQ5PQ5:!#6P%ZQ8Y!s4%!#6{0:O2SE[Q2w!sQ,\O2SE]Q1IQ!s?+!#6{$^O2SE_Q9:QE[QE\!s+$^Q9;!s/$[!#6{&[!#6{E:!s%$!#6{$:!#6{3`!#6{~!#6{~!#6{|W!#6{HW!#6{SaQ!#6{7!{H$b!#6{%b!#6{7c!#Fx~!#Fx~!#Fx9Q!#6{Er!#6{As!#6{0uQCx!#6{/!0OV%Q5>p+01E!#6{&>!#3g+5>!#6{-d!#6{~!#6{~!#6{:=!#6{$eQ:0QEe!#6{W=O2SEfQEf!#6{~!#6{bgQ5PQ5>!#6P%hQ8Y!s4%!#6{0>O2SEiQ2w!sQ,jO2SEkQ1IQ!s?+!#6{$lO2SEmQ9:QEiQEj!s+$lQ9;!s/$i!#6{&i!#6{E>!s%$!#6{$>!#6{3n!#6{~!#6{~!#6{|e!#6{He!#6{SoQ!#6{7!{H$p!#6{%p!#6{7q!#Fx~!#Fx~!#Fx9;!#6{Et!#6{Au!#6{0!$n@'!#6B~!#6Bi!z}:!%,x,!zfA!#fU$jO2SEr!%-c0Es!zECQ1fQ!%-:$!'a:%!/ou$SE!%w3-L!$CG-fO!$-D/!#6k~!#6kE!#}p+CvO2Q!#}e7wO4eQ!,3E$Ch!&M4&!s$=!,1M+!se$!,21'D7O3O4SEueQEuQ!,3H1ZQAYO3!sS&Cw!s/'!$v%&!$v\'!$w7'!$wj'!$xE'!$xx'!$y2'CiQ<[!$kR0O3O3SEv!,3E0ZQAYQEvO4SEweQEwQ!,3@1]!%V3$Ex!,3@7]!%V3$Ey!%V3$Ez!sG6!ys${!%V6$E|!sG6nO2SE}!%V9$E~!sG6qO2SF!%NE$SF1!sG6tO2SF!/XE$SF!ts7vO2SF4!%VB$F5!sG6yO2SF6!%VE$F7!sG6|O2SF8!%VH-F9!sM6~O2SF:!%VK$F;!sG573O2SF<!%VQ$F=!+F9$F>O2SF?O2SF@O2SFAO2SFBO2SFCO2SFDO2SFEO2SFFO2fhQ<^QEzQFFfd!s1$|QFE!,3V$E~QFD!,3V$F1QFC!,3V$F3QFB!,3V$F5QFA!,3V$F7QF@!,3V$F9QF?!,3V$F;QF>!,3V$!tk$fC!,3@EExQ!&/5'80O2SF!$Gs$!sG,y!sG,!,1|4E{!sD-2!sD4}!sD-!,/C3F!&0X,!,1I4F2!sb-!,193F4!sD-!sb56!sD,!,1%4F8!tF-!xA$H!sG2:!t'-!,1+3F<!se-!,1+CFIeQFIeQ=7!&3&%]Q=:O3SFJeQFJQ<^Q!,&O$!,&-$!,%c7[O1O2SFKQ!$Pj'[O!+YE%FLO2SFM!zH&NO2SFOO2Q!,%S~!,%SeJO!+j/~!+j/~!+j/yQ=PQ!+~l1!vB~!vBUO4!zg$CQFOQ!+~i~!+~iRQ=VQ!+{;2N!ys~!ys~!ys~=[Q=]!+Mq0N!yt~!yt[FQFNQ!+wu~!+wuio!yw~!yw~!yw~=`Q!+u?5o!yz~!yzZFM!+,=%FKQFL!yz~!yzU!$z~'2!$z~&!$\/-5m!z3~!z3~!z3}!%,>5!$gp7DjQ9aO3Q!$gW>!$f{D!$f&D!$e9[>rQ!$dY/=d!$dY^!s+$TSFP!v>6DqQDsQ1If7QDt!']j$3Q=H!$c{T!s+$TSFQ!zv&K!zj,!%&v$!$d;L!{6%!#3%~!#3%N!+x>8Q=gQ?I!+w5$FR!#`/$FR!+vd9?I!+w5$FS!sO&S!sO=8>O2SF!$${%FT!+w59?I!+w5$FU!sO&U!+w55FVeQFVeQ=nQ?IQ=uO2SFWeQFWQ=wQ=xQAs!+tF$FXeQFXQ<^!+qc+^QAvQ>2O4SFYQ!+q|-!s?%6O4SFZ!s?69O4SF[!#KA%\!#K<$>=Q!+q]~!+q]LQ>@Q!+o32PO!+:V~!+:V~!+:V~!+:V/Q>GQ!+kM2SO!+8-~!+8-uAv!#Wp%!'9C$O!'2$&F]!+kJ/Q>K!{-$!+kE+Q>M!+7u+!{K%!+jr%!s1%!+7g3FYeQ<^QFZQF\!{e$RQ!+jQ~!+jQLQ>UQ!+dj6L!+dj~!+djR!'uQN!'rPV!wO&!wC0!w=F!+a<?!%Eo8!%UN2!/Mb-!s/%qQ9a!#fC%F^!%YA6!%Xw&@:!/N='!+a%\6Q!/Jf2SF_!%SV'>n!s@1`!'oTA6!'p,$!/Lu6!sI-!s_%x!/Kw0O4SFaO!%S{C!+_f[>qQ:OO7SFb!sgC!+\yD!%STD!+\n\TQ!+\A/!sdQDOQ:V!sd-!+\?-!%Nhg!%Nb0!{N>!/6?$:df7O2SFc!'bY+!/5~$>{!s?%dO!%MT&DVQ:jQ1If<Q!%M#$2lO2SFe!#@t$:kf>!#7D&f7!+yn,Ff!#Ei7!s+;!%JHH!#F;/!#N0-;!%J0'oQ!+\9-!sE,!+\C&fWp+01Rp+04Sp+066O!#5u$!#6M$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!1+r$!/1/$!1%K$s!s+$!'az%!s+$!+Zw~!+Zw9Av!%A5$Fg!%PS'!#;y$g!+Zt-!#;y'5!#;y+!+Z`-^QAvQ!+ZR&!s1%!#;y4Z!#;y$[!+ZO+!+Z;~!+Z;LQ?7Q!+X71L!#D_~!#D_~!#D_~!#D_1?:Q!+Uf1O!#D^~!#D^z3O2SFh!,$T%!{c'h!+Uc3Av!+Uc/!+UU-!{c%?!{c,!+UG5F[e!#Pr'Q!+U?'!s`%CO4SFieQFiQ!'Ug%!+TM?!+CTDf!&E-Vc!&E-BFjf!+TE1!+T;6!+T6=FkQ!+So'!+SK'!+S+'!+Re'?O!s/'!sS=!+SY8~!+S1&Fl!sN@X!sN+m!sN?54!sN+n!sv@Q!sN+o!sv@;!sN+pQ?PO3SFqO3SFrO3SFsO3SFtO3SFuO3SFvO3SFwO3SFxO3SFyO3SFzO3SF{O3SF|Q!+IKFa!xuW^!xuD!,:I%F~!+IK1G0eQ!s&&SG1!{1&FkQ?LQF{!']r+?fQ!+HY0?jQ?kQ?lQ?mQ?nQ?pQ?qQ?rQ?sQ?tQ?uQ?vQ?wQ!+A3[?yQ?{Q?|Q?}Q?~Q@0Q@1Q@2Q@3Q!+>\fQ@5Q@6Q@7Q!+=tlp!+#m@!#K>5R!%xN,!s/%W!,,A?i!s_4!+=s'l!+<B8!t?2S!#L`5@;!t?=!%{W'!#M/-dO3SG2!#Lb9O3SG!+=VF4!s625Q!+<0%!%y<8:!%y<$:!#Lv,G!+=LB:!#Lv$:!s=5wQ1ff:O2SG5O!+=L<:Q@<!tB1O4SG6!#M5D!+;v\[Q@CO7SG!#KAC!+9dD!+8>D!+6l[@JQDNO7SG!%|jC!+5>D!%|HV!+9@%7O2SG9!%|S2G:!tcD!%ycZ!$JdEG9!$Bq&G;Q!%w^/!+5B4O!%w\l!0AD${i3]5__x1!&Fv$]!#P;P!s%/!%w]'5Q!%w]':!,,]$SG<!#P='1If;Q@SO2SG=!+5O/:l!+5E,G>Q2pQ@Qf;O2SG?!sd-Q:pQ2wf:!+1Q$G@O2SGA!+57/9!%Pv$GB!si$Uf<O2SGC!si/D_f!s^$D!+53+;!sS$Vf=O2SGEO!%xi0:!%xi1GF!s?&=!%x=$GG!s|$]fE!%v>'92QD!'u7+D`!+5E09!s+$2gf<f:O!+5E3SGH!#RzO!#S4Z!+5T33]!#SL@J!#SL&@YQ!+5^2!sI,!+5h6ffp+01ap+06EO!#R[$!#JZ$!#Rs-|!s+$!-za$~pB213!&]u$!&^1$!+2i$!+2|$!+4o5!s>$!+4a%!s+$!{|$3!+4N%!s+$:!s+$;!sJ-<!s+$=!s+$>!s+$?!s+$@!s+$A!sz-!#Kn$!+3j~!+3j3F}!+3j;GIeQ!s&&SGJ!#B`,MQFzQ!+%X@F}!-|E3O2SGKeQ!s&&SGL!sx-NQFyQ!'{==F~!'{=1GMeQ!s&'!sm,OQFxQ!'tl=F~!'tl1GNeQ!s&'!sm,KQFwQ!#EJ2vQ!uz3uQ!u:/FlQFt!'|b30!'|b~!'|b~!'|b_E:O3SGO!$]NG!s[%GO!+'zh~O2SGP!#5i'GP!'|b~!'|bnGQ!{c@~!zt0ReQ!s&'!z>,mQFs!z>41!z>~!z>~!z>b!$]#%XO2O3SGS!zFOS!zFiXO2SGT!zF,T!zF~!zFqU!zF@X!zF0VeQ!s&'!zF,nQFr!zF45!zF~!zF~!zFh54!zF%W!zFOW!+3Jh!wm$X!zF,X!zF~!zFqY!#=\?4!zF0ZeQ!s&'!zF,oQFq!zF48!#5f~!#5f~!#5ffQ!zF%[!zFO[!#5fhQO2SG\!zF,\!zF~!zFq]!#5f?Q!zF0^eQ!s&'!zF,p!+B&6<!#5f~!#5f~!#5ff;!zF%_!zFO_!#5fh;O2SG!#S9+G!+IJ~!+IJoG!#M3?!$z_,O2SGbeQ!s&'!+B2$Fk!$s|>!'{D+F}!#p;+F|O3SGcO3SGdeQGdQ5_Q@kQGcO2SGeQ1eQ@k!'zZ+2X!s%]@!1/{5!s$9SGf!+Bp?!s/A!+C3&!#g3$g!s/'!#np$!+B$%!+C-0!+Bv0!+Bk0!+B`0@w!s4/!+Bn$Cl!#i`$!s<2n!s<8p!s<8r!s<8tO2Q!+C^-!s$,SGi!+,<6~!+,<%O7Q!x@%jdQGjQ!+Br0GfQGhQGi!+Br/cQB4!+B15aQ1tQ!+B+%IO1SGkQ2!+=I&!+B+,Cl!s/&!+Aw'!+Ao'!+Ag'Ct!s8'!+>b&Cn!s8'!+AG<Cv!sJ'!+A?&!+A7'!+A/'!+A#'!+@wO!+@oaCp!sn'!ty+rQ!+@EJ!s$;SGlQ!']0%Q@oQAFQAGQ!+5k0!+4W-FpQCt!+4n4FoQCr!s=6nQCp!s=6mQCn!s=6lQClO4QAJ!tm/mO9SGnQEv!#3O%5_Q!+5A3!sF$O4SGoO!+5A%Q!+5<'!~6%!z=%!z~5B4!+5<&GpQ!+5<+Go!+5<$Q!+1M5Gc!+1M/B!%O{'3E!+0A-!tF/Gp!+0A6QA[QB:QA\QGnO1SGq!+077QA^QA_QGq!$'}${O3SGr!$wN%2IQB8O!'$a/Q!'sC0B:QGnO4SGs!'5h0!'r$+!$z@&B:QAd!tX&tO2O1SGu!'r3/g!sC&vO3SG!7h;&!#fp$pB0!+/J=e!#}uVb!#}uBGxQ!vP0!v3/!%$\$g!'><4!v<0cQGx!v<$!'A<:e!#4A%c!uc$!vP4GxQ!vH%QAfQG!'y2%GvO!+/DO!'uB0Jp!'uB1!xv%!'F/$3SGy!'4U+Gz!sF1!y/${!'4S+G|Q!'uJ%G!'~Q,SG~f!+-_,BB!vcCif1O2SH0!vf>e!sm$nO4SH1!uR1C!y|5B!vR&SH2!'tK-!yl$H!+,G7BDQGq!++C,!tr+!++:'!%7=$H4!tr>f!sm$!tr$5!tr1!'sv+!+'x&BD!tr+6!'sy-!tr%7!tr-!xD=F!xD4!'sf-!x&%G|Q!'s:%H8!wh-H9!+'>$BJQGq!+&7,!un+!+&-'m!{GBiQBL!uk&:!tm1!'r^+!+$b'L!uk+;!'q]-!uk%<!uk0!t]2!+$_&n!t]BjQBP!t]&!'mG0!'qT,!+#>'P!t]+>!'pS-!t]%?!t]+!wH=V!wH4l!wH7!'8<70!yg%@!uC1!wq%A!wq/Bf0!v&1@Q!s\3!uy0m!#5i%o!#5iVl!#5iBHC!#4}4!'Fz,!%22&HC!vz+DQAfQHC!ti%!vz%E!vz-!u0-nQCH!t+6!'p4+!'}D&CH!#5l,C!y/%!#5l-!'=PF!3P3%6!3Om$SH!|\460!x:L!3OQF!u\'60!']G%2!wfWo!wfB!v]5!'?y,!'|v/63!tNV60!y6DG!wa-HGp+061!wa1!wU9!1yc%6!1yE$SHH!u++!'|v$IO1SHI!sH,O4SHJ!'|v7!sa3!ug+4!ugW1!ugDKQGk!ug+K!tp%!'|v'!ulB!6+j%6!6+j1>Q!ua%!se'!yo%!'|p$HJ!'|p/JQHI!%VN%7IO!'|p1J!'|p'HIO!+Oq/HL!{&&!'|s%IQ1rQ!'|n%I!'|n$HIO3SH!%~_$=QHIQ!'|q;67!u=&5!x'&N!u@+!'|q$!s?&O4pB013Ff1Q7J!'|i=6!3QN%6!3QN1?!}O&!3QG'!'|aE!1yz%6!1yz3!sq%6!~BL!1y=A!'|[4!u|/!t<&5!t</yQ!'|K'HO!s8${Q!'|;'HP!tT0!'|2'9!'\\5HQO2SHRO2!'|+$HOQHRQGyQ!'zY322O2SHSQ6cQ4vO1SHTO3SHU!sL34O2SHVQ6cQ5>O1SHWO3SHX!sL37O2SHY!sL$2O1SHZO3SH[Q1IQC9Q1IQ!'zA$!'z%$!'yi$!'yQ$!'y3$By!s+${!s|3@O2SH\!s|$7O1SH]O3SH!u>4CO2SH_!sL$:O1SH`O3SHaQBgO2SHbO2SHcO2SHdO2SHeO2SHfO2SH!sD$hO2SHiO2SHjO2SHkO2SHlO2SHmO2SHn!td$i!s+$kQB!s:$oO2SHp!vx$UQHmQ!'n<$!ve%!#3b'8!#3bV5!#3bCqQCIQGl!x$&!$-c$HTf=Q2!w:$s!'n:%HTO2SHtO6QHU!}f'TQ!'n:,HT!#PM%FQHt!'n:%2!'n:%HupB213I!uX$XQHl!uX'V!#=b&!tT+!y0$v!tT%Wf=Q24O1SHw!tT'WO2SHxO6QHX!tT'W!tT0W!tT,x!tT&4!tT'y!tT-[QHk!tT'Y!tT4!z8$z!tT%Zf=Q2!y@${!tT'ZO2SH|O6QH[!tT'Z!tT0Z!tT,|!tT&7!tT'}!tT,C9QHjQ!'sr1!tT,=O2SH!$$g$C8QCJQ!'rZ&CL!sj,BoQHi!'uo/8!'{`$C?fs!'{J72F!#3\$SI0!'{M'Hh!si3tO2QC@fo!'{77!si,1!'{:'Hg!si3vO2QCAfk!'z|7!si,!'{#+Hf!si3yO2QCBfg!'zi7!si,3!'zl'He!si3|O2QCCfc!'zP7!si,4!'zS'Hd!si3~O2QCDf_!'z=7!si,5!si&{QHc!si273O2QCEf^!'z37!si,6!si%H^QHb!z]'\!y/4@O2SI7!z]%]f=Q2@O1SI8!z]']O2SI9O6QH^!z]']!z]0]!z]+I9!z]&@!z]&I:!|3-aQBg!tT'_!tT4CO2SI!#jv$H`f=Q2CO1SI<!tT'`O2SI=O6QHa!tT'`!tT0`!tT,=!tT&C!tT'!$=]$I!wO3bO2QC:p+01D!+0%8!vg+?!'}w8!$``%!+/z$Ho!t-3fO2QC<p+01@!+/g7!t-,@!+/j'Bm!sl3jO2QC=f{!+/T7!si,A!+$_18!+/N$C>fw!+/87!s`,B!uS'QBZ!+9G$J!wv$PQHQQG{Q!+:-%xQ!+:-,5nQ:`!+:-0!s`$!+:%${!+:%%QBd!+<,/!+9|/!sV$HSIC!'~k+QCMf1Q2F!'~f-!sM$!'~`&ID!w;'!x@$!'~Y%!s2$!'~Q%!s+$N!'}HF!'~BD!sL$!'~<i!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!'}T<!'lO/!#Tr$!'l3'!'k--!x8%[f0O1n2002!wp%0102!tp$!s'$i3^2b!to%^!s+$F!s[$Z!s[$1!sZ$12!sZ&13G1112K!sN'212!'h?<!+#I9{!+#I$IE!+#IRIE!+#I&IF!+#I:IF!+#IB!uS$Y!v0@!v&/i3_2F!{=%_!'rY&77O!+8G$!+C#'!'~vDQ!#d`%O!#IH2!'qU$1!1{,5NO!1{,%IG!+#95N!'pE&!+#6C!w$5O!w$9f1!1z{$IGO1O2SIH!w+<H!1zxFS!#V^B!vt$F!+'X+LO!+'X8!s>&!+'X,!sP'O2Q7CQ!+'X4!vY&3!zZN!+'>$!1~[2!zN3!+&O$CTQ!1}95!tO/O!tO&SII!%yV%7d!'m%Z;Q1x!1vH3IJ!sE0!'lx2IK!#qj'3SILO3SIMO3SINO3SIOO3SIPO3SIQO3SIRQ!1v;=!{N$!'i[~!'i[~!'i[\!'g~-!'gLD!1]40SIS!sc-!'f}:!1\o-SIT!tF'!'e}&!'eI'!sA+ISQ!'dRGDIf7!$hQ73Q@?O4SIU!sF,x!'de/IVO!1\]Ey!'dD0!'dP~!'dP~!'dP2!1[g%VO2SIW!$g-2IX!tcD!'d[e!'cxD!'byD!'bZ[!$h^EI!$G4&SIYQ!'bl]:KQ!'a|~!'a|KpB!'atW3Q!'ac+SIZQ!'aJ-:eQ!'a636!$gK0!'a3/5!'_5$I[!'a3$6!$;+$@OQI[O2O2Q!'`~'90!s[%f8!'`~$I\!'`~2I\!'`~::o!t4&]!'`t2I]!'`t5DZ!'`j%!'`V$D]fFO2Q!'`#~!'`#[2uQ3F!'_p6!'=9&1!1HZ1P!1H\;3ip+04D!'_k~!'_ky;0eQ!1Dl2IQQ!0za1IPQ!0z'1IO!0z'Z;]Q;`Q!0tN8;gQ;kQ!0oNs!'OglQ1!&;^W!+CO+!0kyQCZQ!0kC6Q!0jq~!0jqm;~eQ!0iS2INQ!0ZC1IMQ!0I1-IJQIL!'9t$<R!'9i/QQ7cQIJ!0Hx/!#F'+f!,F'&<S!1&37IKO4eQ!0HX4Q!0HS9IRO3O4SI^eQI^!&<+%!0H>'IK!s/'JQ<ZO3SI_O3SI`!0GL5I`O4SIaeQIaQ!06}'=@Q=MQ!0$X-!/rz-!/iQ7!/f/~!/f/~!{h2!/eRHCZQ!/eH0Q!/e8~!/e8`!/b0%Q!/`J%!/^|&Q>3Q><Q!/L%1!%`8$>X!%\r~!%\r~!%\r=!%\ND!2&h2!%\N?F_!%Z|';Lf6QF`!#K$%!%Zwh!%ZXf!#IQD!%ZX[IYQ:T!#GL\V!%[>0!%ZX~!%ZXA!/8/+!1j/+Q!%Za->zQ!%ZW,>|!#Fk,jQ!%ZK$<!#EM$>QFeO2Q!%ZC~!%ZC'2oQ3F!%Z4,!#DC+!%Z20Jp!'|w&K!%Z2~!%Z2~Q?1eQ?2eQ!/4F&!-~T$Q!-}`+!,~d%KQ?TQ!-jO=!%H&~!%H&~!%H&~!%H&TG!%k5L:!%k5$!%DG24!%EY+!%E2%!%Csh!%CT~!%CTN!%C5}:JO6SI!#8iC!%BX[>q!%B'~!%B'8pB!%Azi4Q!%Ai,!%A_-@PQ!%AE,!%A0-@TQ!%@t,!%@j-:Q!%@`,@W!#8D+!%@F$1JQ1Kf=O2SIcfEO2Q!%?e~!%?eU3F!%?V4!#8r/!%?T9Yp+04?!%?T~!%?T~!%?Tw!-Kb-!-1x$Q!-1T%!-1A&!,ii22!-0g3!-0]%IdQ@yQ!-,g+IedQIeQ!-,b3!sN%!-,b0!-+y;!$in&DO1SIfQ!$fc$!$in0!-+g4!$in4!-+O'!$in'!-+?'!-+7>BQ!-$i=Ig!$gM?AJO9SIhQI`!#=8%!$e}6!sF$O4SIi!$e}4!w5%!vL%!,sw/Ii!$ea<@iQ!,nf6!sl'!$eK:AYQA\QIhO1SIj!$eK>IjO!$eK'IkQ!,n13!$R}+ZQAYQIh!$Jl1!,mj7QAd!tJ&l!$Ka&!,m`%QAg!s@&mO!,m[HAiQ!u80IkQ!,l@B!ts5!,k~7!tk-!,k~%!tc:!$++<!,kd/Ep!,kd-!,jO:As!uF5!,i1A!uF5!,ho7!uF-!|}$]!uF5!tR'vQIj!$bN,IkQ!,gHB!tR5!,g-7!tR-!,g-%!tR2!vj={!vj4!,fl'!,f04B0QIj!$ap,IkQ!,d^?B5!u85!,c=8!u8,!,c=&!u84!t@+!,br>B:!t@6!,aT7!t@-!$nG%!t@0!$jvI!vP$!$jv'!,`S4IkQ!,`<?BB!t~6!,^v7!t~-!$iQ%!t~2!$hc2!s~5!,]X7!s~-!$h]%!s~-!$hVI!u|$!$hV'!,\W<BJ!td6!,[94BL!td/Lp+05i!td1!sf/!,Ys2DO1SInp!,Ys-Io!,YsJBPQIf!tI$!,XZ8!,X@/!t4%!,X@6Io!$ZN/EQI!$>w$fQ7D!$ZN2E!$ZN'InO!,X@<D!$ZK,D!$ZK$In!,X;'InQ!,WD$E!$YY3!,W&0!wq$!$i#'!$YB:!,Vc0!sZ$!,Vc'!,V&L!,/70!,TW0!,S84C!$M_$F!$N<2CHQCIQIg!,B#-!$N96!,A8$p!$BZ$!,@U+!sC$!$@s~!$@s~!$@s^!$7J/!wR%!$71/\!s+$]!$=y9!,0w'IIO1Q!,0r'PO!,0r5!s;+!+~<-!1hm$!$<^'!sJ'O3Q7UQ!,0r1R!sg7RO!,0r>!,>8/!,0V$!,=K-!$`e'!,<D6!tE'S!uC+!#qA$!#pz&UQ=yO3SIp!$9iY!$9S'!,#74!',O'!',a+!',s'!'-,'!+}B-x!+}B%CvO4SIq!$:5-rO3SIsO3SItO3SIuO3SIvO3SIwO3SIxO3SI!u=$zO3SI{O3SI|O3SI}O3SI~O3SJ0!#{G+U!$:X2]!$:X~!$:X~!$:XE!#V->!%}<2!+|U1lO2SJ1O3SJ2!$:',!%}7'h!#m4&!#m[4!sf%mO2SJ!+M#'T!&K62SJ4!tP3J1!$;y3iQ9U!#MT%J5!+~Z>J!sI$6!#n}&!/?_'`!+~O$J7!tK0!tH3!t?+!uY,S!,#|+J8!tH6!v4+9hQ!t+C!+{$'!+}@-j!v_<J1Q!,#00J9!sy&!s/+9MQ!tdBTQ!,%6$!td6!vh8!vZ+!&'c'@9!+~Z'!sk3J4!#rm+!s$1!#d<K8!$>^$8!$>^,!&&b&@=f8!sZ'{!sH/!$?[5IU!si08!$?I~!$?IX!&OWD!$>r~!$>r+!+|OTVQ!2j:wZ!+|L@[Q!2hZ_:!$?W_IY!#fp0!tJR!+}+;?O6SJ:!&TJ_!t#9@O6SJ;!$AYE!#hxs!$AcAi3`4__p7!s4$`!#:8P!+|m68!$A'$!$Ah+IQ:kQ2wf7!2e/3!+|S'9!sV-DV!sz&8!$BC7:n!/8D$JQI\Q:!&Hn$@W!$B1%:p!$B1%:!$B1$J<!$AU,?Q1JQJ<!$B12A!$B1%D!/f:%J=!sZ-B!sZ$=!+|#8;!2By&D!s?+1Kf>O2SJ>!+{e&J>fH!s0%IcfJ!sN-Q2pf!t8%SJ?!#E=$J?!'TT2!s+k!#kkT!$C/A!s+$`!&+^-0O!+|6,!$CGF!s^,!$CQ,T!$CQ&1G!$CQ0lp+03mp+04Hp+05kO!#MU$!$C[~!$C[r!'Wk=VQ!%\2$>I!+|=D=}!+|=>UQ=y!+|=$SJ@!#Jc%IpQ8:QI~!+|@+Up!+|@/k!$:a~!$:aK!'C_4CO!+|@~!+|@~!+|@~!+|@+\!|2$!+|@~!+|@a!{>$?0!+|&D=}!+|&C!{@%:!{@$A!{@-=QI}!+|,/=y!+|,,JBQJB!$EL/!sn%=!sn$C!sn-AQI|!#Q3/!$MT,T!$MT'TO1f<!$MT/!sB$!+|,0U!2HY/JD!|m~!|mN!+|0/kO!2G3~!2G3TJE!+|3+TO!+{N%JF!$QE+TO!+|69T!xV%!1Tj,!sf,HO2SJIQ1IQ!sF4iO2SJJO2SJKQ9:QJGQJH!s+$JQ9;!s/$G!'ou%JGO!+|<I!y=0!#e3%!ts-!+|</SJL!$SV~!$SV~!$SV:!,cJ+!$SVRdQ!2?sBn!#?E%SJM!s8,!2?s$i!,at/!$S}~!$S}`!#5~C=O!+uC>=}!2?`4JN!#5/3AO4SJOe!#5/,CQI{!#5//!+uI:!+G&%!%=y'!+uI~!+uI~!+uI6kO!+uI~!+uI~!+uI'!y;$>J!#DKCB!#<1ACO4eSJP!y8-EQI!+M2,U!26P/!-6v$!+u>~!+u>~!+u>2FO2SJQ!w:$!xx~!xx~!xx,!#JM$!+u>C=}!+u>>!y$%E!y$$R!y$,IJQIyf8!+sq+!#B5%BO2QJB!+sy1!sj$IJ!sj$S!sj,CkQIx!+t]-!sj&@O2SJT!sm:Ck!sm$U!#Cf0wQ!#C0-CmQIv!zm0!+tk0!+dy&4vQD{QD~Q!+oL1E2QE4Q!+mp~!+mp_E6QE8Q!zc~!zc~!zc:!+jnC=}!+jn>!y0%m!y0$V!xv-oQIu!xv01!+jq/!+Zq'2QE9QE=Q!+eO1EAQECQ!+ch~!+ch_EEQEG!xv~!xv~!xv<X!xvFn!xvBo!xv$W!xv-qQIt!xv0!+`i0!+Pl'7QEHQEKQ!+[J1EOQEQQ!+Yc~!+Yc_ESQEU!xv~!xv~!xv;!+VaC=}!+Va>!xv%q!xv$X!xv-sQIs!xv0!+Vd0!+Fg':QEVQEYQ!+QE1E]QE_Q!+O^~!+O^_EaQEc!~n~!~n~!~n<Q!xvFr!xvBs!xv$Y!xv-uQIr!xv0!+L_0!,<h'>QEdQEgQ!+G@1EkQEmQ!+EY~!+EY_EoQEq!~n~!~n~!~n<;!xvFt!xvBu!xv$Z!#FC,!$3`'!$}8~!$}8~!#YJ/!%@9@?Q6SQEr!%@-&!$}bFd!1d6$4jO!+IM/!#aY-fGO2SJ!#oi$!#kK~!#kKL2wQJT!#Ji%CvO2SJ\!xz5Iq!+BH+IpO2SJ]O6!s$?!%+J+!sf$!$:I%9QJ0O3O4SJ^eQJ^!+BI2VQ=}O3SJ_!sV&Iq!$;32!+BLRI_!$0r0SJ`O3SJa!%-=0VQ=}QJaO4SJbeQJbQ!+BD1Y!+BD$Jc!+BD7Y!+BD$Jd!+BD$Je!sG6jO2SJf!+BD$Jg!sG6nO2SJh!+BD$Ji!sG6qO2SJj!+BD$Jk!sG6tO2SJl!+BD$Jm!sG6!xJ$n!+BD$Jo!sG6yO2SJp!+BD$Jq!sG6|O2SJr!+BD-Js!sM6~O2SJt!+BD$Ju!sG573O2SJv!+BD$Jw!'n_$JxO2SJ!tQ$zO2SJ{O2SJ!t?$}O2SJ~O2SK0O2SK1O2!+B9$JeQK1!+B9$JgQK0!+B9$JiQJ~!+B9$JkQJ}!+B9$JmQJ|!+B9$JoQJ{!+B9$JqQJz!+B9$JsQJy!+B9$JuQJx!$K|$!tk$f?!+BDEJcQ6cQ?bO!+?0/J!2L8&?a!+B95Jf!sD-2!sD4h!sD-!+B93Jj!sD,!+B94Jl!sb-!+B93Jn!sD-!sb5p!sD,!+B94!xm$Q@^!s<2t!sx-!+B-3Jv!tz-!+B-CK2eQK2eQ=7Q?a!yG%=:O3SK3eSK4QK3Q!+B1FWO1O2SK5!#nb+W!+B1&K6O2SK7!z5%K8O2SK9O2SK:Q!+B4~!+B4e!27T~!27T~!27T{!+B45!248~!248VK!%@T$CQK9Q!+B7~!+B7f!+I+~!+I+~!+I+}!+B74!+I,~!+I,USK<!yn$FQK8Q!+B:~!+B:ikO!+B:~!+B:~!+B:~!+B:4k!y}~!y}X=Q<^QK7!%N$%K5QK6!y}~!y}U!$$T-p+05i!v_~!v_TSK>!#S8~!#S8~!#S8/!%QJIdQ!27l9n!27l$!sW$!{@~!{@O!+>Q=!&X;$Z!&B^%@{!&Ax0K?!+>o$K!0yZ$QK@!+>F9K?!+>o$KA!sO&A!sO=8>O2SKB!sO&B!+>o9K?!+>o$KC!sO&C!+>o5KDeQKDeQ=nQK?!+>o$KEeQKE!+>o%Cg!+>o$KFeSKGQKFQ!+>r-ZQAY!+>r$KHQ!+>Y-!s?%6O4SKI!s?69O4SK!2ee%KK!+>r~!+>ri!'y9~!'y9~!'y9~!'y92!+>r5!'y:~!'y:qDxO!'Zh'b!+>_4Y!+>_;!{8%!+>_&Y!+>_7KHeQ<^QKIQKKQ!+>_~!+>_jH!+>_~!+>_~!+>_~!+>_Q!&-VA!10,5!'rM'!-@:$O!$r]9pQ!'pu$!+>W\7!&+j4!+>T,7Q!&,UE7!-kF3!&-J'!t4-!$mz&!&,p/O4O!+>I~!%`xG!+>Ff!%c6~Y!+>&0!$jEQZ!+?Nb[!%ct=O!&+>~U!|MEIZQ1IQDRf8!0{<-!+?a'8!$hb0:j!$hX+DXQ1IQ@R!+?U$!-dM&Y!1tW'!sB$B!#8V&f9!1taM!$f@f!$f:5!$f$-7!$f$'!%d{;!sP,!%e,+!0zI$Np+044p+04Op+062!4Kv/!+@@~!+@@{D!0`&+Dc!+@,4Y!+@,;ZQAY!+@,+Y!+@,7KI!#=G$J!+@,~!+@,iHO!+@,~!+@,~!+@,~!+@,B!2J4~!2J4qDw!{P,v!+?r4Y!+?r;!{P%?!{P,!+?r5KJ!+?r6!s`%CO4SKLeSKMQK!'pz&!+?u\B0!+>qaKN!'M/$!+;6>FG!+:#1KOeQ!s&&SKP!u;&KN!+:#~!+:#~!+:#~!+:#E!%iUD!#F^4!/3U+!#Fg,>l!#F^;!&NN/!#G6&!s/%>k!+:,F!%8r+!/7+'h!+_^'!t?7;!s_4!%8V&@:!1Pb]!#G40;!#HB$!+:?4!+8{%!+:?8;!+8{$;!#Gf-!#Hf?;!#Hf$;!tL5wQ1ff;O2O!+:9<;Q@>!t<3O!+:6|DNQ!1NNF!+:3~!+:3G!%3wE!%uyD!+97D!%v#~qQ!%54]G;Q!%4q/!%ve8O!%viyi3a5__x1!/g3$a!#JW\!s%/!+:$6;!/1&$!%4p,f<QG@!#K+-!+9j'!1FU/IQD_Q2wf;!1`i%!sV-!+9W&=!sV2]fA!1G^-!+9Q&>!sM-GFQGG!#L'+!sO%?!&d;%!%3|&?O2fG!%3y'I!%3o'2pf!%5Z$SKQQJ?!#?#'J?!+9\0KQQ!&Qu$>!&25$!1G{c!#Lwf!%x~33a!#M7FF!#M7&!%yD@!sT,!%yN8fjp+01]p+04Cp+06AOK!{'$!#DX$!+:'~!+:'~!+:'~!+:'%Ai!+:';KReQ!s&&SKS!#Bd,!+:'BFH!+9{1KTeQ!s&&SKU!sp-!+9{CG!+9{1KVeQ!s&'!sm,!+9{CG!+9{1KWeQ!s&'!sm,KQFwQ!#EF2vQ!ur3uQ!u:/!+9{$!+3R>G!+3R1KXeQ!s&'!sm,mQFsQ!++y>G!++y1KYeQ!s&'!sm,nQFrQ!'~H>G!'~H1KZeQ!s&'!sm,oQFqQ!'wo>G!'wo1K[eQ!s&'!sm,pQ?PQ!'q>>G!'q>1K\eQ!s&'!'q>$KN!'q>HAi!'kn$K]eSK^QK]Q!'q$4!'oq8xQ@rO3O3SK_!'dz8?H!'dz&K`!'l}&KadQKa!'l}4!sj%!&&5-_QAr!&&55]!&&5,GO1SKbQ!'i$AGmO9SKcQJa!ui&!&$Y6!sF$O4SKdO!'gX9!u\;Ar!u\+e!&$u,Kd!'gXKA!-hD'3ESKf!'g[4!tI%Ke!&%6;vQA\QKcO1SKg!&%6>Kg!#a3${O3SKh!$D{%2IQAxO3SKi!#:_,!%{[5KcO!%{[;!%}/'vQAd!tX&j!z_$!0ck-g!s@&kO!&%DHF}Q!uF0!u%/!$Li$c!&}C$SKl!u2<_!sm$!u23!u/&p!'sg$!yp$_!tb$SKm!uL4F}Q!uD,F}!sS%!u<:Q!%~1H!u4$`!%jX6!0eN%KnO!%wt-!v2+B5!v2=B!v%$o!v%<a!sd$!v%3!%~X,!'el'5!ug-!%~X&!ug4!t`':QKg!&&>,!t`+AwQB8O3SKp!t`<b!sd$!t`4!%~x+!'eZ':!t`/!%~x%!t`2Q!%~zH!wA$!%~z'G!&&L3FjQKg!&&L,!uF+B1QH0O3SKq!uF<eQBB!uF6!&#@+!&&Z'B!uF/!&#@%!uF4!tN27QH4O3SKr!tN<fQBD!tN6!&#h+!&&h'D!tN/!&#h%!tN0Q!&#jH!vl$!&#j'!'i/-!&&h$!u4,@QBGO3SKs!u4<iQBL!u46!&$8+!&&v'L!u4/L!sb%!u42!s~-jQBP!s~6!&#m+!&&v'P!s~/!'h1%!s~-!v2=V!v24!%~''!'gH-!&&v-l!$5e%n!'b:Vk!'QEBKt!uh6!%~e+!&'z&HC!uh-!'fw&!uh0!sf/!&$,+!&'z$GO1SKup!&$5,SKv!&'z8!sa2!&#G$Kb!tI'!'g?&!0]k+Kw!tQ7!#7^+61!#7^%!<p$$SKx!t0+>Q!tc%!<pB&!z/%!&+Q$Kv!&+Q/HQKu!&+Q&GO!&+Q1H!&+Q'KuO!&+Q<G!&+Q,G!&+Q$Ku!&+Q'KuQ!'_s1!'fd,!'_Y%!0#^&pB013FSKyf1Q7H!&,%3!'in,?!0$@%!'in'!&,%:!'e8,!0$t&!6`T-!'_-@!6_v9SKz!{9'!&,b4!uT/!0&55!'^}$!'^q4!0&%2SK{O2SK|O2SK}!'^k'K|!'^k%HnQ!'[-=HKQ!'Yw'QHsQ!'Ye&!'Y5DKQ!'Y&'QHwQ!'Xp&!'X@DKQ!'X5'QH{Q!'W{&!'WKDKQ!'W@U4!'W@'oQBnQ!'V~<4!'V~'kQBpQ!'Vd<4!'Vd'gQBrQ!'VJ<4!'VJ'cQBtQ!'V0<4!'V0'_QBvQ!'Un<4!'Un'[QBxQ!'UT<4!'UT'ZQBzQ!'U:@KQ!'U/'QI8Q!'Tu&!'TEDKQ!'T:'QI<Q!'T$&!'SP74!'SP-@QBfQ!'S6V4!'S6&f{QBhQ!'Rq<4!'Rq'wQBjQ!'RW34!'RW'sQBlQ!'R==K{QICQ!'Pb$SK~O!&6p~!&6p~!&6pM!tJ$!04]4SO!04]+!&3A^D0O3SL!s'$1O3SL2O3SL3O3SL4O3SL5Q!%hz1L4Q!%`r1L3Q!%`<1L2!%`<ZJDQJEQ!%\K8JIQJKQ!%Z:~!%Z:^QDpQ!/OH@!$W7%1Dp+04Fp+05i!/OH~!/OHmJNeQ!%W_2L1Q!%Q_1L0Q!%Ko1D0Q!%K=1C~Q!%J`1C}!%J`2C|Q!%Dz1C{Q!%?<1CzQ!%9V1CyQ!%3p1CxQ!%-2-!-If~!-If~!-If-!%-#@QQ6S!4,w,!#ri&!-IXH2wQ1Of0O2Q!-IN0Q!%,z~!%,zS1JQJ\QJT!%3k5wO4eQ!%,dZL5O3O4SL6eQL6!%,d%!%,T'CwQJ`O3SL7!%+\5L7O4SL8eQL8Q!$z4-K:Q!$rQ-!$kd-!$dq7!$aO~!$aOMFPQ!,x;25n!,x;@!#5-6!yD%!$`h~!$`hY!$^K&!$^@%!$^-$!$5S$!#gmR!+X-$SL9QGiQ!#gQ+L:dQL:!#gQ4!sN%!#gQJGnQL7!#Ka%!+OQ9!z8%;!#fw:!tf&!#f[-L;!#f[?!#fB6!sl'!#fB=!+G`2!#egB!+8M3!#eg8!+7I+!#e_&!+Jr9!#eW7!tc4!#e@A!tc4!#d~8!tc,!#d~&!+LWR!#d~0Jp!#d~-!#dk=!uF4!#d]A!+@14!#d]7!uF,!#d]&!uF4!tR':!+KE3!#dO4!+Se<1QGuQ!+S5/QG~!#c?'!+IW2!#c14!+Mi<4QH2QH!#b_5GrQ!#bQ4!+Le<5QH6Q!+LE,QH9f!+FT&!#a34!+Jh<8QH;Q!+JH,!sT$!+I_;9QH>Q!+I?'QHB!#_Q0Kt!+FI?<QHDQ!+F%'!#]P<HIp!#^'-L<!#^'M!+>x%!#]n8!#]T/!t4%!#]T6L<QHLQ!+=?-!#[r$J!#[rAJ!#[rUJ!#[r/!#[9LJ!#[9/K}f0Q!#Po~!#Po~!#PoZ!'vbGQ!&a8HVp!&a82!0b7&!&a8=!'z``!6|_-7Kp!6wc9!0iC'7MO2SL=!'v5:L=!'z;2!6w,1e!ss$QQ1{O2g03oaQ7QO1O!0E}$_!uEd!uB&p+05L!#>X%!>8p5p+05I!%$w$!>8v6!sE&Q!7'q?!>8|E!vk$!'xpBei3b4C18!yE%bi3c3Q2!&KC$ci3d3Q2!v:%d!{NCi3e3Q25!sS$e!{U7!sS1f3Q2!#hR$f!sSEg3Q2!$$C$g!sSEh3Q2!uU$3h!u&Ei3Q2!$@O$i!sSEj3Q2!s3$3j!sSEk3Q19!sS$k!sSEl3Q18!sS$l!sSEm2Q!uV%m!v'?2!sR$n3A0!$;=$ni3o3Wao!s3$oi3p4Wlb!1,v$pi3q3Ww!s3%qi3r3US!$;6$ri3s3L5!xq%si3t3L6!w|%t!tvEu3L7!tw%u!sSEv3L8!vz%v!sSEw3L8!vM%w!sSEx4L18!u'%x!sTEy4L15!u+%y!sTEz4L16!u,%z!sTE{4L16!u-%{!sTE|4L17!w@%|!sTE}4L14!u\%}!sTE~3L!}4&~!sSD404L2!s4%40!sTE14L19!v_$41!sTE23L1!uZ$42!{3?!sS%32L!v\$43!sRE44L10!uY$44!tUE53L3!u&%5!sSE63L4!v,%6!sSE73L4!u'%7!sSE84L1!#3h$48!sTE94L11!u+%9!sTE:4L20!tX%:!sTE;4L!#\X%4;!sTE<4L13!x5%<!sTE=3L9!sS%=!x6?2!sS$>2G!uY%>i4?2G1!s2$?!s^+0!s^8xi4@3_H!s_%@i4A3SST!s3$A!yPEB3SPB!sS$B!sSEC3_H!tb%C!sSED3_H!xL%D!sSCpB013J!syEE3SSS!sy$E!sSEF3RTC!sS$F!w?C!#@pE2!8V4%2!8V482!8V4$2!8V492!8V4B2!8V4H2!8V4Ce!xt'G2A!z5%G!yU?!vI%H2A5!sR$H!sRC!xk2!sL?!xdlI2A!z3%I!sREJ2A!z2%J!xbg9!xb&7!xb96!xb%7!xb:6!xbC6!xbI;!#FTD4K3HHIpB214Ki4L3Hfl!s3$Li4M3HKF!s3$Mi4N3HIN!v>$Ni4O4HOU!#3/$O!y:EP5Hstrm!sU$P!wOEQ3H!#3^%Q!sSER3HHD!sS$R!sSES3HPV!sS$S!sSET2HW!sR$T!sREU2H!#3c$U!sREV3Hsp!sS$V!z#Ci4W2H!#47$Wi4X4HGR!vd%Xi4Y2MF!s2$Y!tAEZ3_H!~0%Z!sSE[3_H!~1%[!sSE\3_H!#>{$\!sSC!y>E]3_H3!ss$]!sSC!sL$@!syE^2Zs!sR$^!sxH!#::C!sL$!#4Me2!sr']i4_2MP!s2$_!w6E`2M!z#%`!txH@!sLH!ul~!ul1!u:%a3Hs!sy%a!sS'1!{g<b4El!6Q$$4bi4c3Eh!s3%!yeFd3Ew!sS%d!sS=i4e3HS!z4%ei4f3HRZ!s3$f!t/Eg2H!#4V$!#Ss'10!u>;h3Hlk!sS$hi4i3HRG!s3$ii4j4HSPL!s4$ji4k3HA!~6%ki4l3HDI!s3$li4m1X!s1$!75}&4n2m!#:{$ni4o4reg!uc%oo").
Qed.

End Walk.
End FXG.
