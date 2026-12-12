(* COMMENT EDIT cf (          ,                  ): 2 comment pc name(s) of the first edit that the text's own `f + off` does not confirm written as `<11-15 pc>` *)
(* PROOF-ONLY EDIT e1 (          ,                   ): HIS at numerals for lia (hisN), keep_arith before div_mod_to_equations; no statement, Definition or Lemma changed *)
(* RETARGET     (                            ,                          ): R1 x1 R2 x1 : the 11-15 image's decimal literals -> the AU image by name (         / R2 of              's                ; meanings in the rules file) *)
(* COMMENT EDIT (          ,                      ): 2 absolute 11-15 image address(es) inside comments written as the containing Both function / object + offset; code unchanged *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
                   
(*                    (both;           's piece                               section 3): deflate_slow on the BOTH
   image, the finish path's end behind flush_pending (kit edition 5; listing l.110736 .. l.110797):
   fend (f + 0x16c4 for Z_FINISH, f + 0x1794 otherwise; the return addresses are word parameters fixed by a
   disjunction): strm = s->strm (UBSan's null and alignment checks), avail_out read; Z_FINISH: avail_out != 0 ?
   finish_done (3) : pending != 0 or wrap != 0 ? finish_started (2) : finish_done (3) (<11-15 pc> .. <11-15 pc>); otherwise:
   avail_out == 0 ? need_more (0) : block_done (1); to the epilogue f + 0x17cc.
   The both image CALLS flush_pending (the template's fpc2 / fpd2 are ASan's inline flush_pending and have no both
   text). Template D6A/DSlA6a_21.v (fend_code is the template's; its run lists do not apply). Kit: Both/D6A/DSlA6a_1
   edition 5 (                   ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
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
Ltac2 kr_t_DSlA6a_21 () := KReplay.lz_vm "#%B7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4bool00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t?G1!t?<6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tV25Logic2or!s@:3and!s[;eq00K!xAD1!xA>Z!wt/!t%-4True01C!t'@4BvWfK!x6A1!sFB2C<!w;Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DSlA6a_1=DSLOW_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLLC8!|P[PropExec4getrC9!smZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=po!s}>sub!sC<2le!}A@1C!#4/w:ds_pending!ti>t!tKy7ds_wrap!xA_7BitsLib2BR!zxn6Segs6a8s6a_segs!#47xF!y|>mul!w;y>ds_lit_bufsize!uPyRZ!u3y9ds_window!zP}prev!t+}head!t+}strmI!#3M>0!w^~_!yf$!t-x<ds_hash!t1$!#@~9x00I!#3OZ4LibA5ExecF7mstepsF00!#:Oemkst!#4Et7s6a_romC>!}rn!#=A$213FXG4Walk9fend_code!#7F^9!#<a$Tac6reg_in!#Cz<list!#EI3!sF31!#8{f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!|[l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#BQ&_bufC!#O?7notK!#QJB2!vDf5cell!xyi8p!#=1%!u/<3na!~??!sE$!#Ffl6ZIface7arr_len!s~xge!#3Kh6p!#?]$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_inpu!#<Qn<DeflBlkApi6a:zsl_outA!#Ruo!#GN+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_out!#O&;6of_natC!#7n;length!#U/ycs_out_!#L;{<cs_avail!#B$c!vn'5zp_in!t|y8cs!#31s!yr,5dsh_K!t%x9dsh_flush!#a&x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#Dfd!|-'8z!#E\&!#eymRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#Kt75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#xHA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T_e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#HB;4lxor!#vG?3!xRn7TrApi6a6ubt_S8!#E2xUBT_!#s/<6modulo!#@9_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#P?x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;e2Peano2lt!siB5mkrelI!#^W?0!xq34Znat5Nat2Z6inj_lt!$0|72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'!#qg7!$2d$0!sj<:pow!tgJdiv!tg1!vh<:comparison!tI>7!sL%eI!tF5:ZM!x/,!s\$!z,$!$6C3!#nu20K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#f'_:FillWinMem5apar!#\_,5Lists7ListDef3nth!xK=prod00!#7Dd!#aZ%_free:zr_!#TW%K!tGA1!#7im4DS6a<ds6a!$4I'!t'r9!t'$wrap!#mlr3arrK!#3}L2!|,D5Psatz06!sOK2!tLN1!#5'?3!sD@2!#5'E8!sJF5!sJF3!#3nD2!sIE7!#49H!t;F3!spI!{zo!#l,/9zrh_strm!t0~!t0&8!}1y!#sJk=zsl!#i=,!#@766eq_ind!$2+d3rdn!#}kC1!$QR:?!s<26BvBase=Z_to_le_bytes!#@a<add_0_r!$>o<eqb!#nh;3or!sC=4negb!vX88!vX%!tD>8eqb_spec!#:6;7reflect!$V;-!#:u06Forall02I!#Sd^!$3m$8sidecon!#;P^!st/c_deno!#p,_!$5W+3mkE!wi=app!t5i6NoVa!$+B`!ss,2F0!usjF0'K!xOo5!st_!$Oo,4expr0:!stp2!stp1!vVp1K!$^{?5Instr;branch_!sX$2!sXT1!uvp;!stp!#\-n9!#]i$Sym6sh0_rd!#@[E6!#?FD4C!ugi2ed!#:+Rbytes_le_to_Z!~Xi=symex_read_le!#9A;9mod_small!#YcA9and_morph!sOB6eq_if!$<O88!#[7$f!t;C6mkapp2!sLB3in!#\T68ZifyInst7Inj_Z_Z!#\5Dapp!yZF7!#Z075False!#<WD1!#;ae9scs!#;bn=!tj%_of_rev!#^G73and!u2a!t=,7pins_okI!#3`n0!}mkvv!u\i8vb_go!#>Jk8f!sup7rg!su$!#C}e6!#WK$!#uz]!sr51!#HZ<div_mo!#lB<=mod_pos_boun!sMBneg!sM25!#3B$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#V'J4!#:&=3P!$qX$!spI5!sOK7!#;ED5!#4Ne7flat_ok!#H><s!#`D`!yD'sok!t5@fs!#5xi8!|=&!}4]!$]{,6acc_in!sqg<rng_acc_litZ!$]$~lk4FRsd!t1~alk3FRs!u;~!u;%z!#DV6!#`3:3!ug~!ug%z!z__7!z_%F7accs_ok!srg8run_acc!$0ho!$z&&5dslCA!}Ji;entry!%'C$!uog<symexF!#n]$!#:je9sym!%,1%1!#<Ufs!uf$!$k-]!ti8!#ZIf3run!$o_=N00!$4c@;bv_unsigned!sPA5bv_eq!#:Afreg!|@c!w_+_reg!#Bvjchang!$dh`!st-sr_pi!$h<`!u\&5sr_i!#=Kginv!w?i4s_pc!snf9mem!#Med!vF+_log!$+{9x01!#fj;tra!woh6s!$dHc!yW,:!$s=$_sub!sw\!$3A12_free;sx32_u64_n!#;H_!#Nx,6szwrap!#]Fo<".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m a n _ |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DSlA6a_1.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Local Ltac unfold_frame6 :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a.
Local Abbreviation FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 5104) 5104.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*            's                 edit (    , proof only; carried by           ): keep only the Z-arithmetic facts before
   a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
(*            (proof only): HIS at a numeral type for lia, the numerals computed here by vm_compute (     no
   address literal in the text;               's frisN form) *)
Local Ltac hisN :=
  let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  constr:(HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_div FRpd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_div FRwd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_div FRvd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p] => acc_div FRhd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => let F := hisN in acc_div F
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_by FRw
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_by FRv
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p] => acc_by FRh
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs).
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
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.sh_apartS a lo hi _ _ _ _ H1);
                  [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia | exact H2 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia
                  | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
            | first [ lia
                    | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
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
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.mod8_offS by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold_frame6.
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
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MF;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; unfold_frame6;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in G1, G2;
  pose proof HSPL as (L64 & L256 & L248 & L240 & L224 & L232 & L184 & L128 & L168 & L72 & L48 & L16 & L56 & L24
                      & L200 & L8 & L0 & L208 & L88 & L96 & L32 & L40 & L80 & L176 & L120 & L112 & L136 & L104);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in L64, L256, L248, L240, L224, L232, L184, L128, L168, L72, L48, L16, L56, L24, L200, L8, L0, L208,
    L88, L96, L32, L40, L80, L176, L120, L112, L136, L104;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_S8 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.


Local Abbreviation FRMSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LREGSL S sp).
Local Abbreviation LSPL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LSPL S sp).
Local Abbreviation DREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FNREGSL S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Abbreviation LTREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LTREGSL S sp).
Local Abbreviation FLREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FLREGSL S sp).
Local Abbreviation MAREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.MAREGSL S sp).
Local Abbreviation FBREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FBREGSL S sp).
Local Abbreviation FFREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FFREGSL S sp).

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
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL in K;
  destruct K as (K64 & K256 & K248 & K240 & K224 & K232 & K184 & K128 & K168 & K72 & K48 & K16 & K56 & K24
                 & K200 & K8 & K0 & K208 & K88 & K96 & K32 & K40 & K80 & K176 & K120 & K112 & K136 & K104).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel.wrap8_mod', ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel.wrap16_mod', ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32_mod; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm16_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm32_16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm32_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm16_16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm8_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.addm16
               | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.addm8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.sxaddm16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff]; lia) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize]; lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                            ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ?a ?a => reflexivity
  | |- @eq OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo; repeat first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *; lia
                                              | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= PB.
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
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m ?a0 8 _ |- _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; lia);
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.length_code_bound i); lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ ?a0 _ _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(* the code deflate_slow returns at its end (the template's, unchanged): Z_FINISH: avail_out = 0 -> pending != 0 or
   wrap != 0 -> finish_started (2), else finish_done (3); otherwise need_more (0) when avail_out = 0, else
   block_done (1) *)
Definition fend_code (fin : bool) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Z :=
  if fin then (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) =? 0
               then (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X =? 0) || negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X =? 0) then 2 else 3) else 3)
  else (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) =? 0 then 0 else 1).

(** * both: behind flush_pending (f + 0x16c4 / f + 0x1794): the end code, to the epilogue f + 0x17cc *)
Lemma fend_blkL : forall (k1 : word) (fin : bool) regs m1 m X,
  (k1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x16c4)) : word) /\ fin = true)
  \/ (k1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x1794)) : word) /\ fin = false) ->
  DI m1 m X -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X < 2 ^ 63 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs k1 m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x17cc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (fend_code fin X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_21 ()) [] "#C_2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;g002[Q!sz$3GS1<!sq$!si&=O1S1>Q1:O2S1?Q!s[$3lS1@Q10Q11Q15!sN%AO1S1BpB1!tu$CQ1Cg004Ng0064S1Dg006NS1Eg006iS1FQ1:f5g007CS1GQ19g007fS1H!u?'<Q!uQ4!s;'<!s%4!u]$IO1S1JO1S1KO1!s$'S1LO1S1M!s8,!s@,Ng008DS1Og008`S1PQ19Q1NO2dO3Q1:eO3Q1FQ1;f4g009CS1QO3O2Q1EQ!u5&Q!u0$Q!u'3!tt/!tG8RQ1OQ!t=&R!t=:cS1SO3O2O2g00:CS1Tp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg00;[S1Ug00==S1Vf3f2f1O<g00>\S1W!s]:Q1UQ1Vf3O8g00@7S1X!sO%5flush!sI$f4O4!um%g00APS1Yf7!uu$>!uu$!wB$Z!uM'>Q1Z!uM$!u3$BWS1[g00CaS1\g00D>S1]p,1Sg00D[S1^!v_'!z/&_!s6$<!s6+`O2S1aO2S1b!w1-!s%J<!s%O!t?&cO1S1dO1S1eO1S1f!x15O1S1g!s=7!sE,h!s,%iO2S1jO1S1k!xN&:Q1Yf8!vZ-2!v]&lO1S1m!vb-m!vb&Q1[p,1SO1!sh/9!sh-!~?$n!s`-n!s`,Q1iO1S1o!sb/:!sb'_!sZ-_!sZ,g00E8S!y=$sp!w:4!vJ%!~u$qO1S1rO1S1s!ue%tO1S1uO1S1vO2S1wO1S1xO3Q!~V$EUS1yg00F1S1zg00FOS1{f8O1!y=$H0S1|Q!s7%Q1^Q!xv&fO1S1}O2S1~O2!}4&yQ!sf$HLS20f9O1O2Q1|Q!s2%!sa-eO1S21O2S22O2O2f8Q!|SH!{t&<f;f:O<!u1%IjS23g00K1S24!zD:<!z2@!sA+!y{%25O1S26O1S27!yQ228O!yf529!{b=<Q28O1S2:!s\5;!tz<!sT7<g00LL!v5=O6S2=!vZ1g00MdS2>g00NAS2?!sV$O1!tE$4O1S2@O2S2Af<f;O;!vj%OfS2B!wNM=f<g00Q>S2Cf;O1g00R^S2D!s2&T<S2E!s2&UZS2Ff;O1O?!#7K$g00W8S2Gg00WVS2Hf;O1Q2H!tr&!zU$Q1FQ!sG$Y6S2I!sG%I!sG-FQ2GQ2?!s?%!uT'!#7>$!zt$ZYS2JQ1?!s%$Eg00[3S2KQ24p,3RNGg00\AS2Lp,2fxf@fBf>g00]HS2MO5Q!s>'0!#9?6!#;G1<Q1L!wx3!w|%NQ1OO3S2Of>Q2MO5O4!#:A'Q1Y!t'&!#3q'=O1S2PO1!s[&QO2S2R!~R%^bS2SfAf=O2!us%0Q1>O1S2T!#:7$g00`JS2Uf0g00aWS2VQ2TQ2QQ!s/%!t5,q!t,+W!sB326!sB&g00b7S2XQ2TO1S2YO3O3O3S2ZO2Q1SO3S2[!u:,2f!}}$\Q1YfB!s2%]O3!#?R$i201rpB1120O2O2i211RpB0121O2f0Q23Q24Q29Q2;Q2<Q!z~3Q2Af>f=!zZ$Q!zUO@f?Q2Cf>O1Q2D!s,%E!s,%Ff>!zA,!yU$H!s?%!z76Q2I!sB%!z27>!z27!tvSAf@Q2Cf?!tv%!s,$E!s,%Ff?!tv4?!tv>?!tv;?!tv5Q!{{-Q!{v-!{Y+DfFfBQ!{l22O!s:&!{%/!z\$Q2SfEfA!zW&2TQ!y4+!y'%Ff1O2!y$'!x{,!xv/!vRNCfBQ2CfA!vR%!s,$E!s,%FfA!vR4B!vR>B!vR;B!vR6!s{/C!s{>C!s{;C!s{3!wMDHfJfF!wM6F!wM=IfE!wM<J!wMD!uW+E!uW>F!uW;F!uW4!s]/G!s];G!s]1!v4DLfNfJ!v46J!v4=MfI!v4<N!v4KIfI!u9;J!u91g00bW!#5/CLfKf=!#@Q&cbS2^!sY/f!#>$'fKO8!sK%e3S2_Q24!sB%fK!ub$g00fCS2`fKO1!s5%g`S2a!sM'p!sM,hoS2b!tY+fL!#D$&j<S2c!sz%g00kFS!#Lb$EQ2cfLg00lTS2ep,1pO1Q2AO3!#K,$mgS2f!vh$B!sw&0O1g00n@S2gQ1AO1S2hO3O1S2iQ!sP'!w4$1Q!s?%!#8p&21x!w>$2O!s$0!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!xi%2`fL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!{,DQfSfO!{,6O!{,=RfN!{,<S!#6bD!vj1O!vj+N!vj/P!vj$O!vj+O!vj/P!sV$O!vj5P!vY+P!vj3P!vjAR!vjG!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!xVDUfWfS!xV6S!xV=VfR!xV<W!xVE!vH$S!vH$R!vH+S!vH/T!vH$S!vH5T!v7+T!vH3T!vHAV!vHE!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!wwDYf[fW!ww6W!ww=ZfV!ww<[!wwE`fV!v3/X!v3$W!v35X!uz+X!v33X!v3AZ!v3C!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!wVD]f_f[!wV6[!wV=^fZ!wV<_!wVE!v#$[!v#$Z!v#5\!un+\!v#3\!v#A^!v#A!t62]!s}+]!t63]!t6A_!t6>!w5Dafcf_!w56_!w5=bf^!w5<c!w5E!uj-_!uY+`!uj3`!ujAb!uj?!sh%a!sy3a!syAc!sy<!vcDefgfc!vc6c!vc=ffb!vc<g!vcEcfc!uU3d!uUAf!uU=!sf%e!sfAg!sf:!v;Difkfg!v;6g!v;=jff!v;<k!v;Gg!uBAj!uB:fV!#QQOjfiQ2CfhO1Q2D!s,%E!s,%Ffh!#QQ%g00nbS2jQ24fjg00okS2k!ti&1HQ13O1g0119S2lg011XS2m!s8$27S2nQ2GQ2Cfi!#el$13OS2o!s:/O7!w;$!t''14gS2p!t''_Q2l!s%$m!#]1$qQ!sw&D!sc%Q!sr&D!sr963S2r!sr-!se+E!se1E!se-g017?S2s!sj'8PS2t!sj%!v`&1SQ2F!sX$6!sV%9\S2u!sV$!sH$!sD'4!sD%:kS2v!sA23!sA%<NS2w!wrMkfj!sg'<g01=jS2x!sK$!vk&!u~&!uF&!sQ'5O!#@`-!{PCnfpfl!{P6l!{P=ofk!{P<p!{PE!wt$lQ!yh3!xe'!wy'Cfk!wy/!s5&!x`/mQ!yO0!yB-l!yB1l!s`6!y=:!s`0E!s`0s!s`&!y37l!y3&Q!y-%m!xk+l!y-&Q2v!s<2!#5Y$!x|Nnfm!sb'<Q!xw-l!xw%!s,$!u$$!sL'!xw1!us+n!vU<m!vU1m!vU3n!vU<!s`0E!s`0s!s`&!vU7m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0!z%$!u[$!u$&!sL'5!|LNrftfp!|L6p!|L=sfo!|L<t!|LJp!x1<o!x11o!x13q!x1<p!x11p!x13q!x19p!x11q!ws+p!x1-!s<1!x1Trfq!sb'!x10p!x1%!s,$!u$$!sL'5!{^7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!zzLvfxft!zz6t!zz=wfs!zz<x!zzJt!wM<s!wM1s!wM3u!wM9t!wM1u!w7+t!wM-!s<1!wMTvfu!sb'!wM0t!wM%!s,$E!s,%!sL%5!z>0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$E!s,%!sL%5!yZJzf|fx!yZ6x!yZ={fw!yZ<|!yZE!vi$x!vi9w!vi1y!vS+x!vi-!s<1!viTzfy!sb'!vi0x!vi%!s,$E!s,%!sL%5!xv-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$E!s,%!sL%5!xNH~p+01Af|!xQ6|!xQ<p+01@f{!xT;!sy%!xWD!vJ$|!v4+{!vJ-}!s<+|!vJW~f}!sb'!vJ0|!vJ%!s,$E!s,%!sL%5!x/+vf~!tJ+}!tJV!v9%~!se'!tM0}!tM%!s,$E!s,%!sL%5!woEp+01Cp+01E!v|$!wu5!s=,!wx;D!tj$!w{?E!w{Ev!t6$!vA'!sx%!vDY!uD$B!sk&A!vJ2!s:&Q2D!s0+E!s0+!sX+5!w{&!tGQ!sy$C!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!wuGGp+01Ip+01E!wu9E!wu@H!tz$!wu?I!wuE!v8QF!td&!s-$D!v8$1Eg01?CS2y!sG$O1Q1E!sz&!s6+Q2bg01@aS2z!t1@!t#&EO1O8!v?+F!#[q&!s3$Q!sa$!sW$O2S2{Q1U!#Xw3!v;$!#fMA!x>0F!x>+F!x>+F!x>+F!x>KKp+01!um$I!x>9I!x>@L!u-$!x>?M!x>A!s>%f0Q!wR%H!wR2I!wR'Q!wMIH!wM'J!sd%!wM-IQ!w@=K!#gfB!t`,J!t`RI!t`'!w0$J!t`/J!t`>L!#h8?!xx0J!xx+J!xx+J!xx+J!xxK!x\$Qp+01M!xx9M!xx@P!u+$!xx?Q!xxI!w1,L!w1RL!w1'N!t}$!w1/M!w1>O!#iWB!tNKM!tN'!vM$N!tN/N!tN>P!#j+=!xW0N!xW+N!xW+N!xW+N!xWK!wu$Up+01Q!xW9Q!xW@T!u&$!xW?U!~QK!vwKO!vw'!z]$P!vw/Q!vw>S!#kNAp+01R!sf>T!#kN;!w]0R!w]+R!w]+R!w]+R!w]KWp+0!v^&!w]9U!w]@X!u$$!w]?Y!w]K!v7$T!v7>W!v7IU!v7+U!v7+U!v7+UO1O5g01B:!#=eB!$YF'ra!#=r-,2HHO<!v+$!$R;$U!sD$O2Q1y!sN&~O2S2|O2S2}!sN-!z2$O2S2~!s5$!#yc$!$T]5!s+%s!$JY330O2S31!t,%32O2S33!t,'|Q1z!#gK'!tY$Q1\!#g\+2>Q1_!$=W,2S34O2!sp$O2S35!tt/!#^l'!sm,!#^}&!s[06!s[1r!s[3r!tJ1I!tJ-7!sm-8!sm1e!sm3!#rD,!s[,9!s[1!#R=%O2S3:!s^'!s:&!w#4cO1S3;O1S3<O1S3=O1S3>O1S3?O2S3@!v|&AO2S3B!t4/g01C\S3C!y8$!to-!s8+Q1\g01DhS3Dg01EHS3EQ2Gg01EhS3FQ2F!uw'!tv$GO1S3Hg01GIS3I!sD/S3JO2S3KO2S3L!uh+M!tW/HlS3N!tW-|!tW$!s8'!#[j$g01J7S3O!t%1PO2S3QO2S3R!t%+SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3Z!#4j%}Q3Z!#3[F\p+01^p+01Z!#3[8Z!#3[?]p+01Y!#3[>^!#H}D!tz$1EQ33Q3Y!u'G`p+01b!t+$!u'9^!u'@a!u0$!u'?b!u'D!tz%1EQ35Q3X!u'Gdp+01f!t+$!u'9b!u'@e!u0$!u'?f!u'E!tz$1EQ36Q3W!u'Ghp+01j!t+$!u'9f!u'@i!u0$!u'?j!u'E!tz$1EQ38Q3V!u'Glp+01n!t+$!u'9j!u'@m!u0$!u'?n!u'E!tz$1EQ39Q3U!u'F20p+022!t+$!u'9n!u'?21!u0$!u'>22!u'E!tz$1EQ3BQ3T!u'G4p+026!t+$!u'8!s=&!u';5!u0$!u'?6!u'E!tz$1EQ3MQ3S!u'G8p+02:!t+$!u'96!u'@9!u0$!u'?:!u'EMQ3Sg01KV!#@idyQ1zQ1V!#;,%VQ1UO2O2g01M1!t'i!sN'O2S3[Q1y!s6'Q1H!$c}$3\O2S3]!tC$NP!tC]A!tC'g01OmS3^Q2{!#C3-!$n?'<Q1rO1S3_O1S3`O2S3aO2S3b!tP$QG!tPU\Q1v!s+$!#?i$8O1S3cO1S3d!$m4<2Q1lO1S3eO1S3fO1S3!$th/S3h!#=K$iQ1v!uT&S3j!#\I$RjS3k!#[<'3iO2!s'$S3l!{0$kp,1Sg01TBS3mO2S3n!s=%!#DU+34O2S3o!s='!#C}-S3p!s='!#C_&37O2S3q!s='!#C/-S3r!s='!#Bf%g01ULS3sO2S3tQ3k!#An,!#@y$uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|!sz$lQ3{!}GG@p+02Bp+02>!}G9>!}G@Ap+02=!}G?B!}GE!tz$1EQ3nQ3z!u'GDp+02F!t+$!u'9B!u'@E!u0$!u'?!$eQD!tz%1EQ3oQ3y!u'GHp+02J!t+$!u'9F!u'@I!u0$!u'?!$c/D!tz%1EQ3pQ3x!u'GLp+02N!t+$!u'9J!u'@M!u0$!u'?!$a~D!tz%1EQ3qQ3w!u'GPp+02R!t+$!u'9N!u'@Q!u0$!u'?R!u'E!tz$1EQ3rQ3v!u'GTp+02V!t+$!u'9R!u'@U!u0$!u'?V!u'E!tz$1EQ3tQ3u!u'GXp+02Z!t+$!u'9V!u'@!tf$U!u'?Z!u'EtQ3u!v_$Q!%2&<!#8W$+02X!$g;%1VZS3}!tR$O!$f~$1X8S3~Q!#B5$!$TZ$3m!u/%!s=,!#8S/!sB4p!sB>!#8],!sB4!#8b,!sB4!#TO&3s!sB%2GQ2GQ1y!#8h+f1O2S40!#So$!$yL%41Q3LO2S4!#RU$zf2O2S43g01YLS44!t,&^f4f3O4!v{%S45!w++000i234len'!w:$3i242P!s2%4!vL%Z_S46!tu+1wQ1!w+&O2S4!uZ%g01\6S48!w+,!u4-N!u409Q1yQ41Q3RO2S4:Q!tZ1!tR%!tL/]YS4;!wX53Q1EQ!s?+!$L$0!s?,!#<B/3!#[\%3QO2S4<!sK&Z!#U~,3Q!z>'O2!s$;!|:G]p+02_p+02[!|:9[!|:@^!tf$!|:?!$ZAD!{X%[!wR%!y|+\!{S9\!{S>\!{S>\!{S>\!{S>\!{S;40Q42Q43Q!zw+a!zw1=!yC>Q!zd+\Q1wQ!zY&Q!zT%\!zT/49Q4:Q!ssB;!v853!s?0!z39\!z33!z$+]!z$S!vQ/]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1>!x$H]!x$5]!x$6>!x$E]!x$;]!x$;]!x$<^!x$P!#3$Fap+02cp+02_!#3$8_!#3$?b!td$!#3$>!$b4D!xB+_!yq9`!yq>`!yq>`!yq>`!yq>`!yqMe!yq1?!yqH`!yq5`!yq6?!yqE`!yq;`!yq;`!yq<a!yqQ!vO/a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1@!wgHa!wg5a!wg6@!wgEa!wg;a!wg;a!wg<b!wgN!~XGep+02gp+02c!~X9c!~X@f!tb$!~X?g!~XMc!yX>d!yX>d!yX>d!yX>d!yXMi!yX1A!yXHd!yX5d!yX6A!yXEd!yX;d!yX;d!yX<e!yXO!vM/e!wI>e!wI>e!wI>e!wIMj!wI1B!wIHe!wI5e!wI6B!wIEe!wI;e!wI;e!wI<f!wIL!}yGip+02kp+02g!}y9g!}y@j!t`$!}y?k!}yMg!y:>h!y:>h!y:>h!y:Mm!y:1C!y:Hh!y:5h!y:6C!y:Eh!y:;h!y:;h!y:<i!y:M!vK/i!w'>i!w'>i!w'Mn!w'1D!w'Hi!w'5i!w'6D!w'Ei!w';i!w';i!w'<j!w'J!}=Gmp+02op+02k!}=9k!}=@n!t^$!}=?o!}=Mk!xt>l!xt>l!xtL31!xt1E!xtHl!xt5l!xt6E!xtEl!xt;l!xt;l!xt<m!xtK!vI/m!ve>m!veM2!ve1F!veHm!ve5m!ve6F!veEm!ve;m!ve;m!ve<n!veH!|YF31p+033p+02o!|Y9o!|Y?32!t\$!|Y>33!|YMo!xV=30!xVM5!xV1G!xVG30!xV430!xV6G!xVD30!xV:30!xV:30!xV;31!xVI!vG/1!vGM6!vG1H!vGH1!vG51!vG6H!vGE1!vG;1!vG;1!vG<2!vGF!{uG5p+037p+033!{u8!s=&!{u;6!tZ$!{u?7!{uL33!x8M9!x81I!x8H4!x854!x86I!x8E4!x8;4!x8;4!x8<5!x8Fg01_!~L+g01`Ug01a0!s8'!{x$g01bI!s83c^!s\-diQ2Vg01fFS4Jg01gPg01hZQ19g01i@O2O1Q2XQ4JO1O3!vD$g01jT!sw%1g01l!t'&1!td%fIO3!uZ$g01mSS4K!t:-n[S4L!%8r&!s%/qO1S4MO1S4NO1S4OO1S4PO1S4QO1S4Rg0202S4SO5Q!sv,Q4SQ!sA$1IS4T!$h=&!sF+6Q4LQ4RQ!s\16!s\%Q4TO!$R'F3:p+03<p+038!{p98!{p@!x:$7!{p?<!{pD!u2+8!uH89!uH-!v6%!&'E5!uA$!{I&!s_';Q1\Q1wQ1H!$3P$4UO2S4VQ4R!$6H'5!sW<2Q3cO1S4WO1O2S4XQ4R!$Q7,3g!s=%Y!sh@!s%&e!$4;'2S4Z!so11!$Qz'<!&$u$4[O1S4\!sW,]!t1G2Q1dO1S4^O1S4_O1S4`!sf'a!t?14`O1S4bO2S4c!uuA>!sh'd!sh-3?O2S4e!tbG<Q3;O1S4f!uu/g!uu82Q1!|/$!&,&$4iO1S4jO2S4k!t7>t!sx%l!sx;2Q2!|p$mO1S4nO1S4o!tT'p!s}:3dO2S4q!sx44i!tg%rO2S4s!usI2P!un+1S4tO2S4u!xj:4m!vA/v!t-=3f!sI%w!uj>6O1S4xO1S4yO1S4z!s}'{!s}=!sP%|O2S4}!yD2oO1S4~O2S50!um>6O1S51O2S52!th:!&+3+S53O2S54!u\>=!u$$55!u\;J!vM-56!uN>x!sI%7!so$HQ1<!s%R!&4q?!s$%S58!tO:!u^%9!xb;h!sj+2S5:!u;;nO2S5;!u6-!u{'4WO1S5<!tQ%=!s,%>!sl;zO2S5?!sl'cO1S5@!#3]I<Q25O1S5AO1S5BO1S5CO1S5D!u0'E!uV%Q1]Q5:Q1aO2S5FQ1iO2S5G!t2:!~:$5H!v8:5B!v8/I!xM>zO1S5JO2S5K!#;o$2\S5LQ5Ig023:S5M!&3S$2S5N!ud>7O1S5OO2S5P!z/;!w>+K!xm22S5Q!to>nO1S5RO2S5SQ4RQ5LQ5QQ!te-T!v?;!}$$U!~D=1<!#5V$!tX0V!st;rO2S5WQ4Rp,1S!sK;bO2S5!#;,-!vx%!#;$:3?O2S5!#:l>u!tl1[!z/F4[!sX/\!t'-4tO2S5]!#>V-!sg-!zM$2S5^!vP>!t]2_!%KE0!s$K!#B1F?p+03Ap+03=!#B18=!#B1?@p+03<!#B1>A!#B1L=Q!#A#>>Q!#@g$!#@V3>Q!#@7$!#?d3>Q!#?7$!#>{3>Q!#>f$!#>Z3>Q!#>3$!#=b3>Q!#=R$!#<|3>Q!#<q$!#<X3>Q!#<1$!#;i3>Q!#;Y$!#;'3>Q!#:p$!#:\3>Q!#:I$!#9~3>Q!#9n$!#9N3>Q!#9>$!#8>3>Q!#83$!#7k3>Q!#7`$!#7>3>Q!#73$!#7'3>Q!#6N$!#683>Q!#6,$!#5e3>Q5K!s?$N!s?5P!s?$Q!s?5!#4;$T!s?5U!s?$V!s?5!#3C9>Q!#38$!#3+3>Q!~y%!~T4>Q!~5%!~%1>Q!}q%!}L\!t1/?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;;?!{;<?!{;;?!{;;?!{;8?!{;`!#9_FCp+03Ep+03!%B083!%B0?3Dp+03!%B0>3E!#9_LA!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+;B!}+<B!}+;B!}+;B!}+8B!}+a!t//C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx;C!zx<C!zx;C!zx;C!zx8C!zx^!#8|FGp+03Ip+03!%O783!%O7?3Hp+03!%O7>3I!#8|LE!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i;F!|i<F!|i;F!|i;F!|i8F!|i_!t,/G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z];G!z]<G!z];G!z];G!z]8G!z]\!#8FFKp+03Mp+03!%[?83!%[??3Lp+03!%[?>3M!#8FLI!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N;J!|N<J!|N;J!|N;J!|N8J!|N]!t'/K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB;K!zB<K!zB;K!zB;K!zB8K!zBZ!#7hFOp+03Qp+03!%f/83!%f/?3Pp+03!%f/>3Q!#7hLM!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3;N!|3<N!|3;N!|3;N!|38N!|3[!t%/O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#;O!z#<O!z#;O!z#;O!z#8O!z#X!#72FSp+03Up+03!%pb83!%pb?3Tp+03!%pb>3U!#72LQ!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p;R!{p<R!{p;R!{p;R!{p8R!{pY!t#/S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd;S!yd<S!yd;S!yd;S!yd8S!ydV!#6TFWp+03!#5U$!#6T8!%{Y?3Xp+03!%{Y>3Y!#6TLU!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U;V!{U<V!{U;V!{U;V!{U8V!{UW!s}/W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI;W!yI<W!yI;W!yI;W!yI8W!yIT!#5vF[p+03]p+03Y!#5v8Y!#5v?\p+03X!#5v>]!#5vLY!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:;Z!{:<Z!{:;Z!{:;Z!{:8Z!{:U!s{/[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-;[!y-<[!y-;[!y-;[!y-8[!y-R!#5@F_p+03ap+03]!#5@8]!#5@?`p+03\!#5@>a!#5@L]!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw;^!zw<^!zw;^!zw;^!zw8^!zwS!sy/_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk;_!xk<_!xk;_!xk;_!xk8_!xkP!#4bFcp+03ep+03a!#4b8a!#4b?dp+03`!#4b>e!#4bLa!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\;b!z\<b!z\;b!z\;b!z\8b!z\Q!sw/c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP;c!xP<c!xP;c!xP;c!xP8c!xPN!#4+Fgp+03ip+03e!#4+8e!#4+?hp+03d!#4+>i!#4+Le!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA;f!zA<f!zA;f!zA;f!zA8f!zAO!su/g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5;g!x5<g!x5;g!x5;g!x58g!x5L!#3NFkp+03mp+03i!#3N8i!#3N?lp+03h!#3N>m!#3NLi!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~;j!y~<j!y~;j!y~;j!y~8j!y~M!ss/k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr;k!wr<k!wr;k!wr;k!wr8k!wrJ!~pGop+041p+03m!~p9m!~p?40p+03l!~p>41!~pMm!yc;n!yc;n!yc;n!yc;n!yc;n!yc;n!yc;n!yc;n!yc;n!yc;n!yc;n!yc<n!yc;n!yc;n!yc8n!ycK!sq/o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW;o!wW<o!wW;o!wW;o!wW8o!wWH!~:F43p+045!};$!~:8!s=&!~:;4!~?$!~:?5!~:L41!yH:42!yH:42!yH:42!yH:42!yH:42!yH:42!yH:42!yH:42!yH:42!yH:42!yH;42!yH:42!yH:42!yH742!yHI!so/3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<;3!w<<3!w<;3!w<;3!w<83!w<F!}\G7p+049p+045!}\95!}\@8p+044!}\?9!}\M5!y,;6!y,;6!y,;6!y,;6!y,;6!y,;6!y,;6!y,;6!y,;6!y,<6!y,;6!y,;6!y,86!y,G!sm/7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy;7!vy<7!vy;7!vy;7!vy87!vyD!|~G;p+04=p+049!|~99!|~@<p+048!|~?=!|~M9!xj;:!xj;:!xj;:!xj;:!xj;:!xj;:!xj;:!xj;:!xj<:!xj;:!xj;:!xj8:!xjE!sk/;!v^;;!v^;;!v^;;!v^;;!v^;;!v^;;!v^;;!v^<;!v^;;!v^;;!v^8;!v^B!|HG?p+04Ap+04!%Vs84!%Vs?4@p+04!%Vs>4!%VsL4=!xO;!%R>:4!%R>:4!%R>:4!%R>:4!%R>:4!%R>:4!%R>;4!%R>:4!%R>:4!%R>74!%R>B!si0!%MF:4!%MF:4!%MF:4!%MF:4!%MF:4!%MF:4!%MF;4!%MF:4!%MF:4!%MF74!%MF@!{jGCp+04Ep+04!%L~84!%L~?4Dp+04!%L~>4!%L~L4A!x4;!%HN:4!%HN:4!%HN:4!%HN:4!%HN:4!%HN;4!%HN:4!%HN:4!%HN74!%HN@!sg0!%CV:4!%CV:4!%CV:4!%CV:4!%CV:4!%CV;4!%CV:4!%CV:4!%CV74!%CV>!{4GGp+04Ip+04!%C684!%C6?4Hp+04!%C6>4!%C6L4E!wq;!%>^:4!%>^:4!%>^:4!%>^:4!%>^;4!%>^:4!%>^:4!%>^74!%>^>!se0!%9f:4!%9f:4!%9f:4!%9f:4!%9f;4!%9f:4!%9f:4!%9f74!%9f<!zVGKp+04Mp+04!%9F84!%9F?4Lp+04!%9F>4!%9FL4I!wV;!%4n:4!%4n:4!%4n:4!%4n;4!%4n:4!%4n:4!%4n74!%4n<!sc0!%/v:4!%/v:4!%/v:4!%/v;4!%/v:4!%/v:4!%/v74!%/v:!yxG!y\$Qp+04!%/V84!%/V?4Pp+04!%/V>4!%/VL4M!w;;!%&~:4!%&~:4!%&~;4!%&~:4!%&~:4!%&~74!%&~:!sa0!$~-:4!$~-:4!$~-;4!$~-:4!$~-:4!$~-74!$~-8!yBG!x`$Up+04!$}f84!$}f?4Tp+04!$}f>4!$}fL4Q!vx;!$y6:4!$y6;4!$y6:4!$y6:4!$y674!$y68!s_0!$t>:4!$t>;4!$t>:4!$t>:4!$t>74!$t>6!xdGWp+04!we%!xd9!$sv?4Xp+04!$sv>4!$svL4U!v];!$oF;4!$oF:4!$oF:4!$oF74!$oF6!s]0!$jN;4!$jN:4!$jN:4!$jN74!$jN4!x-G[p+04]!w/$!x-9!$j-?4\p+04!$j->4!$j-L4Y!vB<!$eV:4!$eV:4!$eV74!$eV4!s[0!$`]:4!$`]:4!$`]74!$`]2!wOG_p+04a!vP$!wO9!$`=?4`p+04!$`=>4!$`=L4]!u~;!$[d:4!$[d74!$[d2!sY0!$Vk:4!$Vk74!$Vk0!vpGcp+04e!uq$!vp9!$VK?4d!vu$!vp?!$VKL4a!uc;!$Qr74!$Qr0!sW0!$Ly74!$Ly-!v:Ggp+04i!u;$!v:9!$LY?4h!v?$!v:?!$LYL4e!uH8!$H$-g023!&V$%1pg0252p!'boR!'ak'HO<O!,9d%g026MS5!+v\$!&Ho$aQ1zO3g026m!sp&3HWF!wI%1yQ1HQ5<O!,=e-2Q1y!s5,!&@:2!&IF&b!s,%cO1O2O2g028B!t,:!+ho$?!t,-|!s5,!'f/%!&N_$d!sq&9W!sq0S5e!st'zQ3JO2S5fQ1|Q3J!sd'OO2S5gO2O2S5hg02:k!vl^Q2m!+jn&g02<IS5ig02=4S5j!sA-!u>%1z!uX'O2S5kg02=LS5lg02>1S5mQ2GQ5jQ3DQ1|g02>PS5nQ2mQ1zg02?2S5oQ2G!&Lq%p!+l3'!vR'!sD&!t-,qO<g02?LS5rQ3GO1S5s!v4'HO2S5tg02@1S5u!xm-vQ!+,w%z!s7&w!s4&5aO2S5x!{5+000S5yg02@bS5zQ1_Q1`O2S5{!u^'_O2S5|!sr'`!uw,!so$}!si'~!s/&60!sQ'_O2S61g02AJS62g02AfS63!t0%f1O3pB0000i252Ha!|\$5S64Q61Q62!si'aO2S6!'Sr+!sI$6Q!tu&}O2S67Q!tj,}!tj,~O!+3Y%S68!s/'9!t&&!tR&}!tR,!tL':!tL1!sk+!tI';!tI&!z7$6<!tI,5O!tI+5gO2S6!'Nd%S6!'Ik%S6?!tL05O!tL5@!tL05g!tL3A!tL&3`O2S6B!tL,3!w[,3a!uo,!'-I%S6D!tI03`!tI5E!tI0!sk,!tI'Fg02BJS6G!yx%!w]$HQ2~Q65!vK'b!sZ-!tD$I!vK'1O2S6J!vK-!|S,5d!t},K!s/'L!vH11!t}5M!vH1d!t}3N!tI&2!tI$O!tI,2!tI,22!tI,P!s/'Q!tI02!tI6R!tI0!sk,!tI'SQ6G!&Vt'6T!tq':O2!vJ,5F!vJ3Uf2Q5og02C;S6Vg02CaS6WQ!|T&O2Q5|eS6XO1S6YQ6Pf5Q!s3%ZQ6Kf9!s3&[Q6Cf<!s3&\Q6>f?!s3&]Q68fB!s3&^Q5~Q2Xg02DBS6_O1g02DnS6`Q!s3&ENS6aQ2G!s3%lS6b!s3'FJS6cg02FnS6d!s;'GYS6eg02H8S6fQ6fg02HXS6gg02I8S6h!#:=$IcS6i!#5L'6jg02JFS6kQ!s<&!#5D'6lO4g02JmS6mO7g02KMQ!t;&Q6!|j$ng02Kof0!vR$Q1;Q1QO2S6oQ1!,^/$2Laf0f2O2Q1QO3dg02MM!tH%f1O3O4S6pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5kf0i297__arith!s<$9i2:8__sat270!s8$:i2;!s8&68!s8$;i2<!s8'6!s8$<i2=!s8'4!s8$=i2>!s8'1!s8$>i2?!s8&59!s8$?i2@!s8'7!s8$@i2A!s8'!t:%A!sP'B!st'!td%B!sz'C!s>'2!s8$Ci2D!s8'3!s8$D!t^'E!s>'5!s8$E!u0'F!s>'!tR%F!uZ'G!s>'!t|%G!s+$:i2H!v>'!uN%Hi2I4cstr!s4$IO4Q5iQ5j!,$T+lQ4RO1S6q!}\&!#;W%1ZO2S6rQ5lQ!#<J0Q5n!#<+4qQ6qQ1Z!#<5&ZO2O<Q5sQ5tQ5vQ5yQ5{Q60Q64Q66Q67Q69Q6:Q6;Q6<Q6?Q6@Q6AQ6BQ6DQ6EQ6FQ6HQ6IQ6JQ6LQ6MQ6NQ6OQ6QQ6RQ6SQ6TQ6UQ!}M$Q!}F$Q!}?$Q!}8$Q!}1$Q!}&'!|p$Q!|x&Q!|s&Q!|n&Q6c!{O,eQ!|Z$Q6gQ!|P$Q6lQ!|;,ZO2O4Q6mO7Q6nQ6!zs%!yv%!w`%8Q6rf!xm%!wY%:!wq%!x7%!xU%!s+$>!s+$?!s+$@!s+$A!s8-B!sJ-C!s+$D!sb-E!st-F!t--!xm&!s+$H!s+$IO4O@g02Mlg02O9S6sg02OUS6t!&~-$O2S6uQ2mg02P5Q3i!#C@$2sp!#CE0O6S6vg02QNS6w!&~h%1zQ1zO4S6xO4Q6sQ6u!y$+6vQ6xO4O2g02Qnp+04l!#DA'+04kp+04L!#Hw-l!&bE'RO2S6yQ4RQ1{!sR$!+JM$2SKp+04m!sm/lp+04M!sm/m!&aW'|O2S6zQ4NQ20!sR$O1O5Q3jQ!+%;P53p+055p+05!$NW85!$NW?54p+05!$NW>5!$NWD!+%;S57p+059!t+$!u'9!$E~?58!u0$!u'?!$E~D!+%;S5;p+05=!t+$!u'9!$>'?5<!u0$!u'?!$>'D!+%;S5?p+05A!t+$!u'9!$6f?5@!u0$!u'?!$6fD!+%;S5Cp+05E!t+$!u'9!$0#?5D!u0$!u'?!$0#D!+%;S5Gp+05I!t+$!u'9!$%v?5H!u0$!u'?!$%vD!+%;S5Kp+05M!t+$!u'9!#|K?5L!u0$!u'?!#|KD!+%;&3e!+ZD05!+ge'5!+ge'5!+ge'5!+ge$!td%2G!,@4'!uK$O1O2!'7Y'!sF0D!sF,!,nk8!,/c%!sM-I!sM2g02TeS6{Q!+S@$!sO&1Q3P!so/1\Q3DQ3EQ2GQ!+U2$!sO'O2O1S6|Q!+U&$!s<'S6}O2!'}k%!#W~&!s9$1yQ3HQ6|O!#v^-!xHFPp+05Rp+05!+2g85!+2g?5Q!x'$!xH?!+2gD!w`5M!w`BN!w`IN!w`9Q!w[/N!w[KN!w[,~!w[,!s<$S70!w[4!s9$!w[&~!w[0!uH8O!uHIO!uHFO!uHKO!uH+71!uH,!s<$S72!uH52!uH+71!y{QTp+05V!x|$!y{9!+7_?5Up+05!+7_>5V!y{Q!w9$Q!w9IR!w9FR!w9KR!w9,3!w9,!s<$S74!w954!w9,3!yY>!tw$S!twFS!twKS!tw,5!tw,!s<$S76!tw56!tw,!#{xN5Xp+05Z!x1$!y09!+;d?5!xk$!+;d>5Z!y0Q!vh$U!vhFV!vhKV!vh,7!vh,!s<$S78!vh58!vh,7!x_2!tN/W!tNKW!tN,9!tN,!s<$S7:!tN5:!tN,9!x6M\p+05^!w7$!x69!+e~?5]!x;$!x6?^!x6G!v?/Y!v?KZ!v?,;!v?,!s<$S7<!v?5<!v?,;!}F3!t/8[!t/,=!t/,!s<$S7>!t/5>!t/,=!wFK`p+05b!vG$!wF9!+hA?5a!wK$!wF?b!|VJ!ux8]!ux'!uu,!s9&!ur2!sE+^!sE&!u~%!sx5!sF&!s&$2!sf6_!sfB_!sf,!v}Gdp+05f!u~$!v}9!+j;?5e!w&$!v}?!+j;D!uW2a!uWBb!uW-5eQ5hQ5r!sJ3d!sJ%S7?O1!t-'DQ7?!s[%!#^,~!#^,Hp-0p-0Q2G!s%1VQ6_g02V9S7@g02VeS7A!#gH$WNS7BQ2GQ4OO2S7CQ!s?$Q!s:&NO2S7D!s:02qO2S7E!s4'mO2S7F!-E%$g02X7S7GO2!#_\&O3Q!#iX+XcS7H!so$!s+4!#_{%f5g02YAS7IQ2Gf5O2S7JO4S7Kf5!sI'O4f5!sg1!sR$3O2S7L!sM/S7M!s5/O4f1!t;3!sn64O2S7Nf2!t=0!sk-O4Q!#k_+Y_S7O!#at6g02ZCS7P!sB;gS7Q!sB7f7O6S7R!#br?g02[KS7SQ2GQ1JO2S7TQ6kg02[nS7U!uV$!#c5$_O2S7VQ11Q17O1O3S7W!#cE%O7Q2gQ6fO1Q!u69!#dC@!tJ&lO2S7Xg02\QS7Y!s<&4xO2S7Z!#dV&!t5_6jQ!s}+1!xN$[!s}&S7\!t$_g02]8S7]!uB$ZQ7[!zx$][S7^Q!s<&XQ7TO3!u<J!xV9!uSN!|`$_!uS+`Q!y4:8O6S7a!t_/!tH97\!x/B[Q6kQ!x}+S7bO7S7cO8!s$'!#iV:i2J4__x1pB012Ji2K4__x!#6p$Ki2L4__x3!s4$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__p!sl%Oi2P4__p!sl%P!#4n81Ef5Q1|f3!#}~$7dO2Q1yf3f5!#7u$!+W1%7e!#<@'f7f3O2Q1\f5f6O2!#;w,!#3]$ff:O2S7gQ1EQ7fQ1|f5!t&$!#xq0!s+812J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pf0Q32Q5f!#9_46<!#9;&hO1S7iQ3JQ3Hp,1S!#:J'!sI%S7jfHfIfJfNp+04OO!#ld$!#mr~!#mrEi2Q5cstr!#oO$Q!s+$I!#?65d!u9%kO2Q1|Q7k!v~&g02^BQ3i!$2L-!#n23p,2HLO8!#~s&!'o<%!sc$_d!scL!xz$5!+Ic,1nO2S7l!$6b&a!tv$h!#mn,5gp+05H!#mn,5h!'Om'zO2S7mQ4R!t_,5g02b`!sP&!+0u+!tZ&1S!v%&hO1p+04`O7!s~,iQ!,5@-5OO2S7nQ4N!v_,!'Zv$5g02d3S7o!}p$m!{E$FQ1@Q6`!-Hg$7pO1S7qg02dOS7r!t,&kQ1[f0O1Q4RO4g02eUS7sQ7pg02f7S7t!u=0!|K$uO3i2R1z!}?$Rf1p,1Sg02g4S7vp,1S!,bQ$FQ7qQ!t4+j!-jO'!t6$Q7uO3Q1D!#CY'p+05o!-_Y&!-^|%7wO!-q5%p+05nQ!-rJ1!sY0R!sY&x!sY2S!-SyF!sp$p+061p+05!%Lg85!%Lg:1;Q2Gp+060!s1%g02gUS7y!we,lO1O1!y+&z!sK+h2S7{g02hOS7|Q7y!#ty$5l!sQ&O1Q!s=%20!s=1O2!$6a$n010!s#$20000!s76;!xv$zQ!$:k+!sH1i2S3finn0112S!s;'!#Gl;6!%NwA!zh&!wb,60Q!x/1o!x/661!sK160!sK$!wwF!wr$63!t#%!ww8o!wwC2!vB'!wr-n!wr-}!sF'{Q!wh/n!wh9n!wh[}!wh<!waK!+//AS7~!#PQ$!w9%3!w9$g02hmS80Q1:Q7wQ1:!wJ,4!wJL5f2!sx%!wG7!s=&S81!wJ>6!wJ562O1O1S82!wM%83!wM862!wM8!s=-!wMJS84!t/&83!wP<S85!wSK!+&e5S86!wV087!sD%i2T2k!#@l$T!wE,3!wE%8!y7$1Q!tk$!wQFQ7w!wR-!w;<f1Q84Q!uE886O2S88!~2-B012Sg02iKS8!#]w+60!wg%:!wg&;g02imS8<Q!#<7$!s?%3Q7y!s1&2O2S8=!xR01!|v,8>Q1;Q!sd,!xf$3S8?!umG8!um&!,758!s=&S8@!v+;2!ys95!tk+A!yv25!yvS!y@=!,8:5S8B!#WA/1!v3&!vV+3!vV'3S8CQ!#>&$!sC+4!w^%D!#>9%!#<n,66Q1[Q7nO1S8EQ4NO4Q7sQ7pQ7tQ4Nf0!wi%FO!#Hc$Rf;Q1zf0O6S8!sp45Q!sh6!xT+HO3S8IQ89!vg2!xN,!s>03Q8AO2!w>,6!w>+J!y'0!sD%7!s['!y/F=!y/&;!y/9!s=%O4S8K!y/8!y#%f!#3d2:!tn+LO1S8M!xr9!xa=?!xa7N!xa8!ui%8!x\+O!x\&!s>%9O1!xT6;Q1[Q6yO1S8P!#BF%!wj+R!xT%!xQ+}!xQ&!sj3:Q!sb6!xN&O3Q89!v%2!wk,!s>03Q8L!xH%!s=%;!vX+Q!xH0!sD%<!xHNB!xH&@!~:&R!xK4@!xK+S!xK:!xH%!x%PD!x%%S8T!x+1U!x+8!uM%=!x++V!x+&!s>%>!x+8@!x+$zO1S8W!|p%!}H,p+01B!wx:?Q!sV+HO3g02jPS8Xg02k1S8Yg02l?S8Z!t3'g02mKS8[!vi$g02nUS8\!ti$VQ2!$Og$!s0$Q1w!s9'!,C:%!s=%!#KP'2XQ2GO1!#``$O3S8]g02o2S8^O3S8_g030?S8`g031HS8aO4S8bO3S8cg032RS8dg033`S8eg034nS8f!+9{6!s%U6qO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8!s]$rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8!|l$!wk${O1S8|O1S8}O1S8~!$YP$90Q1i!tZ$mO1g036<S9!xt$1O4S92Q2VQ8Yg037JS93Q1Sg038XS94Q!sL&Q!sT-5!sT%Q8dQ8~Q1zQ4RQ!vF/!tG$96O1S97O1S98O1S99O4S9:!s`&!t1'9JS9;Q99!t+/<!sJ/Q94g03:<S9=Q1`Q99O2S9>!sU/?!t[-eg03;JS9@!sy&!$%s%!uw%A!uw-!sg/B!t>'!uM-99Q5OQ4N!sN/C!tf-QQ9;!v87D!t[/Q9@Q8~!tV$R!tV-E!tV:F!tV68~Q5RQ4R!sN/G!sN7!t;-4|!t;-H!t;:I!t;94|!uk2J!sN-XQ8YO1O3S9KO3S9LO3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9Zg03<XS9[!~g'!#\6$0p,1Sp+03Q!#o'46?!#\n%9\O1S9]!#o-+9\!s>%^!#o1&u!#Y219_Q3:Q!$bt'7lO2S9`!#^_-S9a!#oh~!#ohGQ2G!$Nu3!#lM$!uT$b!$Nz'!#fOP7\!#eo:3O6S9cO7S9d!#er+\!#dv<pB012J!#d-$S9e!u%&!#c$'0O2S9f!t{%g!s:&!s3$h!#bc3OS9if0Q32!x^&4kO!$Ul$!#a[~!#a[GU!$VD&!$W^$U!s+$!#ad%S9jQ9]Q!y~+9_Q!yM~!yMH!$U>aj!$U>+3!x,$k!$UAB!$fx%0O2!$UI~!$UIQ!wl&S9l!s/$IS9m!wo7!$l8$HQ4_O1S9!~w$o!$f,+9nO!$l@'^Q1_!s7$S9p!#jz0S9q!$f5/9n!$f539r!$f5/!sh0!sF$s!yJ}!#nG$!#nJ,!#3V2!#z\52!#yA/2O2S9t!#yA-S9uO4S9vf1!s:/w!#4=Ag03>4S9x!#4YO!#4V84O6S9y!#r{A!#uX$[Q9kO3S9zQ7Y!#yH&iO2S9{!#y;+!tKQ5O6S9|!tKA!t=%!#ze$!#zZ$3_!#;y$}!tE+!#w7y!$iG'2!s%O!+I>Q!$,:%!s$^S9~O2S:0Q7Yg03>XS:1!vK$S!zc$PO2!x/&!uF&vO2S:!s:13dO2!s1'hO2O3O3S:3!#{4'S:4!x0;6O6S:5O7S:6!wI+!x=R4!x=%:7!x='8!#;lGK!#;r$!s+$Pi2V4__p!#MY$VS:8!}b31DQ1Ef!#3=$\f0!#78$:9!{#$O2Q1Ef3Q1yQ:9Q3aO!$9E+yQ9~Q1pf!,eP$O2S::f5O2S:;!sp&2!sp$Q!#4x2!#xb3!#xP%!s+$VS:<f0Q3bQ1yQ3^p,1SO2S:=Q2~!#ti&Sp!%bP&KO!uq%!#8Y$!#85}i2W!#=5&!#>m$Wi2X!s8'!$oG$X!s+$!#=G&:>!#=G~!#=GX!#7;4!#Ca-!~bV7[!zm$!$,=':?!$%~F9z!#5h+!{0@Q!#Cj&f0f!zP$@Q1|f0Q:9!#Vj$112Jf0!#vM$!s^$!#>P~!#>PR:!t'%IS:BO:Q2JQ7pQ7p!#Y~%!#W]-AQ1[Q1\g03?;S:CQ!#W9$CQ8_Q8`Q8aO4S:DQ90O2!}F%!-t}'!#]1&!v:%EO!%5;'3@ES:Ff0O1Q:CQ:D!#Mv'2O3S:GO2i2Y2bs!w'$YO2eQ!#Xd+Q8bQ92O4eQ8XQ8YQ8cQ95Q9YQ5p!#Zp%:C!sJ$!sx'S:HQ:HO3eS:I!sn35O4eS:J!sq-:Q9XQ80!#YW'G!v7?BQ1!/5S$4RO4Q!uW,Q!uR&!#||'3S:K!#\j%Y!s-&Rg03ABS:L!#OL/!#}Y,!s/+fE!t_%!s@-G!#]S&!sI'0!#\m&S:M!~5~!~5w!}vD^!}v,!}DAS:N!v9+!}G$3!}8%S:Of!+~:+O1S:P!s]$!}C~!}CU!$0D&!$-[/^Q1_Q2>Q1nQ3D!$}&$:RO2S:SO2S:TO2S:Ug03BVS:V!s],:TQ!#}x$3:Q1|!s>/O2S:WO2S:X!sE6!t</1nO2S:YO2S:ZO2S:[O2S:\g03C9S:]Q3:Q:W!s+$[g03CbS:^Q3:Q3:Q5op-0Q3:O2O3Q5l!#=U&|!wY$!wm$!%>~$G!~f%DHQ1|f1f0O2O1i2Z1y!sJ$Z!sP%S:_!{u5!%#6%!$-h+Q:TQ:Zg03DfS:`!t@&!s%/1^!tL/!s19!sJ$Q2G!t+%g03ELS:a!tv+EoS:bQ1^!ty&4O2i2[1m!sc$[i2\1n!s1$\S:cQ1_Q1_!%%+&_O2S:dQ:SQ:YQ!tl82>!tlE!sJ$!tl+Q!tg'Q:bQ2>!tb,!t]%!tX'e!x7%!tX'!x@$fQ:RQ1ng03FSS:g!%'M%!s%%3DQ3D!tO:5m!sm&3Df0O!#yh&2S:hQ4RQ1nQ:fO<OBOBS:iO<O6S:!#Ue~!#Ue-!#Qp$!zi%k!#Qh+:Y!#Qh'!{$%l!#QZ%:m!s/'n!#Qc/:Y!#Qc3:o!#Qc/:Z!#Qc1:p!#5[+:mQ6ZQ6Pf8!%7D$:qQ6KQ6\Q6CQ6]Q6>Q6^Q68fE!sE&r!#@~E!#]aR!#OkH!#JF%?O2S:sO3S:t!#IH21f!#:Q$u!#Al'v!$E8k!t5+9O3S:w!#BF'S:x!#JUBS:y!{/$EQ9f!#J#+!u>$!%Cj$S:{!#In$9hQ1|f!#5$&4UO2S:|!#Iv$}!#IW-S:~!#8g,p+04!xQ$!#8i'U!#7U,!#8o-!#89$!#8o~!#8o2W!s+$!#I7/O4O3O6O8Q7mQ!$<}+S;0!#CQE!#BT%8~O2S;1Q!$0l%!#@T9!#C$%9O2S;2O3!#@V+!#Bu3:!#Bu0<Q9W!#K&~!#K&v!$QLX6k!#K&,;3!|:'g03G8S;4!#K~X^Q6j!|-'6S;5!|-D;6!|-$|!#h?%!#A?%!xM$3g03G\S;7!#RD4S;8!{k-fb!{h0!#AS~!#ASK!s+$IS;9!-\,%!#IZ+9O2Q:HO3O1!zJ4<!zJ1?Q9VfH!sd1>!sd&!sb4?!sb1BQ9UQ!#qE+!#?p+3?Q7np+03=!{M~!{MY9eQ!#m]$A!#56/W!#mb~!#mbL!s+$!xL2:!#mV~!#mV~!#mV>:s!#mKI?!#mK~!#mK[;!sG%IS;<!wd69oQ9qQ9rQ!#k|~!#k|B!#k3CQ!#k-P!#jkB!#Ae$!#jRE!#j7B!so&!#i|N!#e{J!t%%!#eh_!s+$VS;=!#e`=:z!#eV3z!#eV+!#e:-?!#e:T;>!#e:,!#OT,S;?Q3:!%fr$!#50,!&zn$!#eD~!#eD/!s+$!#Bs5!#e%~!#e%~!#e%T!#Jm05OO2S;@O3S;A!#A>'B!soA;AQ6kQ:t!#eBT!#Iq$!tB%CO2S;DQ1|Q;CQ:z!#eN+Q!#[+~!#[+Y;!sY%IS;F!#eIG!#HJ&A!#e16:EO3Q:G!#H^=B!#dU3TQ!#ct/CQ9SQ!#ba+Q!$bM$1zQ1zf:!#bT%1zQ!#bN'1z!#bH,;G!#=H~!#=H~!#=H;!#HB-!#=H<!v%&Q1zO3!#=K~!#=KZ!%ZJ%S;IQ5`!$':+!#a~+NO1S;JO2S;KO2S;LO2S;MQ:VQ1zQ;L!#as%!#XC$1zO2S;N!#@5%!sQ%!}-$PQ1EQ!s?+!t0/2@O2S;QO2S;RO2S;SO2S;TQ:]Q;NQ;O!s+$SQ:^!s/$N!#ah%;NO2O3S;U!#ak=:_!t`%Q5pQ;LQ;RQ!#`}^!#`8':dQ;KQ;Q!#`,_!#_T':fQ;JQ2@Q!#_DM:hQ4NQ2@!#ca&@O2!#_4%;VO<O6S;!#SNr!#^t$!wk%X!#^t+;QO2Q;S!#^`%;Y!s/'Z!#^i/;Q!#^i3;[!#^i/;R!#^i1;\!~<N:qQ;Y!#^z4Q!#^s%!~BB!$|j\!~Y+S;]!#UIGW!#:YC!|3&6=!#IU1!#\H~!#\H]S;^!s/$!#\K%S;_O8S;`!#:HF;2Q5O!#\5$N!#:;GC!#:;0DQ9RQ!#wH4D!sL1FQ9QQ!$FX3Q6y!$FW$9jQ9mQ!$$h~!$$h~!$$hV!#Be1RO2S;aO3S;b!{2+c!#BeAb!$%%Z!#Be%!tB$dO2S;eQ1|Q;d!$%5~!$%5l;!%y'$IS;g!#BjOE!#BjXF!#Bj3P!#Bj0GQ9O!#Bj-!%nu%zQ1zf5!#Bj+;GQ!#=n':TO2!#=M%!#xB'!#=%':TO2S;h!#j0$;NQ:lO2!#<s&h!s7%Q!#<]K:TQ:ZQ!#r:$!|k~!|k/:kQ:nQ:oQ!#pu6Q!#pn9!#8r`!#8EH!#nt,!#8EA!wO&|O2S;i!#8P~!#8Pl!s+$!#mr'S;j!#8JG1!~d$!#mY/!{s@G!{s4N!{s1IQ9M!#866z!#86~!#86~!#86p4!yi$kO3S;l!#86'm!#86Al!#86`!tB%nO2S;oQ1|Q;n!#86~!#86k!s+$IS;p!#83OH!#83XI!{>4L!{>1JQ9K!#83/z!#Sw+0Q;_O8!|~J4|!#BJNJ!tf3!$bX%Q:Jg03H9S;q!sB%O2O6!s$Cg03HZS;r!t0/!$cY%2Q9ZO3O4S;seQ;sg03IgS;t!t&$!t`'AQ:DO3!$d[2!$dE/!s/%!$e#3!$e~4!$f`+!$gM&!$gz+!sJ+!$h\'!$iN&!$j-+:!sS42!v9'!$oT&!$oZ%;u!s,%v!s,%w!s?,x!s,%yf0O4Q!v4+AQ:DQ;yO4S;zeQ;zg03K;S;{Q!$ss$!$sp%!0pi&Z!%:3$;!|q$}Q!1#U$E!sR9m!sR&~O2S<0!1#E,S<1!s[<n!s[%<2O2S<3Q1oO3S<4!sU<_!sU&5O2S<6Q1xO3S<7Q6!se$8O2S<9O2p+06<Q;{Q<1Q<9p+06;!s4$4Q<8p+06:!s4$7Q6!sP$9Q1O!%RM$O4S<:!tI,;}Q1[Q!$DE'D!$DE-<;Q9@Q90Q91!1%A$<<O2S<!0u:'!sj'!u~$Q:CQ<;Q8~!sD43!sD,<<!sD46!sb-fQ96O1S<>!sL&6!%l]'S<?eQ<?eg03KVS<@Q<;!t}%2VQ6t!$84$LdS<AO2S<BQ!&4F$<AQ1ZQ<=O4Q2VQ!s=0mQ8~!s=6nQ<<!s=6_Q<>O4Q2XQ<B!$w0,<CO3S<DeQ<DQ;{Q1EQ2~Q1|p!,mz6!s%~!s%K5c!$WrC<EO1S<F!sNC!s$AS<GO1S<HO2S<IO2S<J!x]$!#]j'wO2S<KQ1|Q1wQ!sM%LO2S<!/S\$EQ3[!vc$!/?h+25O1S<NO2S<OO2S<P!sO'!$A80!sq%QO2S<R!|;&SO2S<TO2S<UQ;{Q2~Q<I!$q65!,yM$2S<VO1S<WQ!$q6'<V!s>%X!$#B~!$#BZ!$my'n!$#=~!$#=^Q<WQ!vZ~!vZT!$t99!$=L[9!#U3A!$_U$!$<x'O7S<Y!#y:H!$<^$!#EE$!{>%!%_i&S<[!$tvI<\!$tv'f1!$_F%!/\U%<]!$<Q$!t%%^!#xa3OS<_f0Q2~!yy~!yyiO4S<`Q;{Q<MQ<T!s/$KQ<L!z8~!z8~!z8M!$#g@3!$^u/Q9c!$$k,!#e`E!$i8%[Q:2O3S<a!$$W'!z5Ib!$|,/3if0O2f!%q^%1zQ1pf1!$i~$<c!#hv/!z9+df0Q2|!-B[&52!#55~!#55~!#55~!#55~!#55J!#R{$!#55,!y{I<aQ6kQ!#5#'!ymKe!#4|0f0!#4{%Q1|Q<cQ<H!yc9f!%y-$3i!yf$O2S<g!yp~!ypjO4S<hQ;{Q<PQ<SQ;{Q3[Q<O!z/~!z/X!#?r+]!&r2'+04S!}g~!}g~!}g~!}g~!}gU!$VA%\!&]T'!}oK!#?{/N!se,!}wJi!}w4!tR$2!#?q%N!}v9jf0Q3[!yu~!yumO4S<k!}l$RQ62!}l$:Q<Q!}l~!}lb!$J|0Z!}m~!}m~!}m~!}m~!}m2:vO7S<l!}>+!#I[Lm!|d/:{O2S<nQ!#II8of0Q3:!xb~!xbnO4S<p!#]K,!#VA-g03N2S<q!#]J%E!#]J/rQ8}O2S<s!#>X%sQ<H!%,$'!#W&&<qQ<rQ96O2S<t!sO&t!sO>7O2S<u!sO&u!#5S$!sO88O2S<v!sO&v!sx'!#]^-weQ<weg03O<S<xQ<r!#]Y%5mQ2GO2S<yQ6w!$4&%8}Q<HO4S<zQ2VQ!s@/96!s@&{!s@47Q<NO4S<|!s@48!sZ&}Q2XQ<yO1S<~!#]c'=0O2S=1eQ=1Q1OQ62eQ62eS=2g03PKS=3!w4&F!w4-Q<~O2S=4eQ=4Q;{g03QZS=5!#e[%E!sX&G!wf/=6Q6wg03RhS=7Q1;g03T4S=8Q!%T>$1!-W1$!-`<$=9O3S=:Q1SO4S=;O4S=<Q1EQ!t0-!su$Q!sp$Q=8!%T+%1HQ5CO1S==O3S=>!sf&?O4S=@!sfA!%Rr$!tF%A!s^&BO4S=C!s^B9Q5OQ1HQ3eO1S=DO3S=E!sf&FO4S=G!sfBE!tF,H!s^&IO4S=J!s^BH!s^,K!s^&LO4S=M!#^?$=NO2S=OO2S=PO2S=QO2Q;{!#NG&jO2S=R!$ON$Q1bQ=9O2!#{v$=S!#^d5!-Z7&=TO1S=U!#^d+=T!s>%V!#7I0!#7C,!#7U$!#7I/!#71$!#7O:!$9dN6Cf;!$qN$=W!#7P'fC!s9&X!&A;6!#7`1!&?l:7Lf3!&>7,!s2;!&?-23!s6&9t!sM/S=YO4O4S=Z!#8uC!s=:`!&<,f!$s0-!1j1&O3S=!#V+'!%RN-S=\O8!&;5~Q2GQ16O2S=]!#WT'|!%D?[7`Q:5!#X:P!%GD+{O3S=^!#_L&=_O8O8S=`!$YsML!#=&$!s+$PS=a!z539hQ65Q7e!$Bv%=b!s/%!#9;'f3O2S=cf4O2S=d!~X$cf6!#Y/+\f3!$ZQ%!$Z$-S=e!$Z19!&:%$!$Z7%S=f!&9x$!#C|-,1SQ1bf@p!'S@%50O!'-D$9!#=-,;!#=^,!$/F~!$/F8!$#%&=gg03U@S=hp!':['=i!$mj+1!'GP$S=jO1S=k!s<%!sQ%\Q2>!sF$bO2Q!'H+&!sf$l!%rD+S=mg03UaS=n!sG-oQ5}!#={+=l!#=p$=l!sE$!wN'S=pg03VHS=q!sa-rQ1|!td&2S=s!sl$!s7$!sl%y!sl$z!sl/tg03VoS=u!sl-vQ=j!uX'b!uX$!sT'wg03WUS=x!sT-y!sT,=lp,1S!sU,zQ1b!s>%!s+$!/H6,1nO2S={!vi-n!vi&|O1S=}Q!%9d0!vn'nQ1]!sk3~O2Q7!vs/>0Q=n!sL2>1!$6Y%!s4%!$~2$`Q1|Q7l!s:$!v0+>3Q=q!sd34!sd$!tq$2S>5!vv'n!tG$Q1y!sl$!vv/>6Q=!%c~2>7Q=|!vH'~!vv/>8Q=x!sT39!sT,7!/Am+!sZ,:Q=~!sC'GQ!za'!sa$;Q!v`'!zK/nQ!2&f$!sK&<O2Q5a!vV/=Q!zF'!sG$>Q!vF%5xQ1|Q5a!vF2?Q!z9'!sT$@Q!v6/5a!v6%!'PZ$!s\-AQ=!'K2,>B!u[,><!v10CQ!y|'!sO$D!sO,5a!y|0>EQ><!s>%Q2Gf5Q5oQ6VQ!'A:%!u%$Q>2eS>FO1S>!%+<'|f0!sD&S>Hf=Q!sE%!&Dr+f8O2S>JQ1|f8!sO+KfE!t,1!}H$Q5}eS>LO1S>!0M|+f@O2S>NQ1|f@!sN&S>O!#@q5!/%S$2S>PO1S>Q!#@q+>P!s>%R!#@q%!#Q0R!$T`$4UO2S>S!$T`+4UO2Q;i!v\'!%zQ%S>U!$T`/4U!$T`3>V!%4K0|O2S>W!se%pB1!sI$X!#A}:!#AE3VQ6_Q7@!&[10MO2S>Y!s:%g03X;S>Z!s1&d!xQ$!-ss'>[Q7EO3S>\!&[_0!'Sq&S>]g03YES>^!sg%YnQ2!%:2%>_Q7FO3S>`O3S>aO3O3Q!&[w0S>b!#C/1!#BF&!#BV:!%`S3L!#C70O4O4S>c!#q1v!#@f/<Q5A!uv%d!#?=&>eQ9|O7S>f!#@qC!s=9!%,eV=!%,e3>g!#a$I_Q!&XR&g03ZWS>!sw+[O3S>iQ>dO3S>!t%+8S>k!#CCY:5!tZB!#C0$_Q9kO3!#n7/S>l!#cIK!$Bh0=9O2!ss&!$J5&S>mO8S>n!$vuO!#D$0>o!|p31EQ7ef3O2S>pQ=jQ!%1@&S>q!#6G$f3!#@5'f2O2S>rf4O2S>s!#6Y&Q1Ef6!#Ni$f3!%]M$!#oe&!s:&!#N|+>t!t+'u!~p+!#DND>vf0!$4/$fR!#?5$>wfRp,1SfSfAfXp+05@O8S>x!u{$9i2]7__sat1!%\N$]i2^!s7&!'K6$^i2_!s7&!v\%_i2`!s7&!vg%`i2a!s7&!#EM$ai2b!s7&!#EX$bi2c!s7%2!$N=$ci2d!s7&!$F'$di2e!s7&!%4i$ei2f!s7&!#]r$fi2g!s7&!tx%gi2h!s7&!tx%hi2i!s7&!tx%ii2j!s7&!tx%j!s+$!#Eb%i2k2H!t]%ki2l2H!sl%li2m3H1!s?%mi2n2r!tq%ni2o2q!s2%oi2p3H1!th%pi2q3H1!u-%qi2r3H1!sM%r!sk's2H!v$%si2t2!&YZ%ti2u2q!s2%ui2v2H!v]%vi2w2H!u$%wi2x2H!uE%x!tn'y2H!uy%y!s+$0i2z1q!s1$zi2{2H!te%{i2|2H!td%|i2}2H!tc%}!s+$ki2~1!#Hp$~!#_~%!#Ke%Q:CQ=6Q90O2S>y!%#D'yQ1\Q>y!z_,O2eg03[:S>zQ=6Q=:O2eQ1;p-0g03\ES>{!#X0&;O3S>|g03\bS>}!#XT,g03]lS>~!sO/?0O4Q!sy%?0O2!&8?,101eQ=<eQ;{Q=@Q=Q!%[&0!%E&,!s9$==!|X'?!%LZ&R!$8M%?1Q=UQ!#X82!$7v~!$7vT50!#l7~!#l7_!vZq>SQ>UQ>VQ!#@y<!#[x8>T!$\j:!#lI[!$7?K!#9w1=!#9w3!#lgH!tw&<!&1c$\f1!zt,!#8<3O!$71-53!y40!$]_~!$]_e!%LM1?2!#3v58~O2S?3!#LK%!#3v%?3!v/,O2e!~v&=>!#3q'Q!#3l+?O3S?4Q!#3g/Q!#3b+!sE$5!#3b+5!#3b5@!#3b$CQ=P!#e7,\Q1]Q7n!#<<$?6!%|_$?7O2S?8!tv'6!#=O,?9!|07!#dv@!#3dXG!te,!0vc$zQ7nO2S?;!'iV+?6!#\W1?<!|]%f3!#e2$?=Q6Pf6!s3&>Q6Kf:!s3&?Q6Cf=!s3&@Q6>f@!s3&AQ68fD!s3&B!#esE!#d^[!#a4K=]Q;@O3S?C!#d22!#d,/!#aB]?D!#D@3!#`a&!$vw%2Q!#aE'!#`^I?E!#`^8?6f8p!+5Z%51!#`^/U!}7-!}I%!}[%!}s%!~,%!~E~!~E-!#`d&?FQ=h!zJ,GQ!#`H&!s:$!#`G&?6O2Q5`!sN,H!#Xy,?IQ=n!sA,J!#`@/?H!#`@$?H!#`@0?KQ=q!s[,LQ!#`/-!s[%y!s[$!#Y#-?MQ=u!s[,N!#_S+?6!#X~-?OQ=x!sN,P!sN-HQ7n!sN,QQ?6!s=&2GQ={Q>0Q>1Q>3Q>4Q>6Q>7Q>8Q>9Q!#\O1>;Q>=Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ!#Yx0Q>GQ>HQ>IQ>KQ>MQ>OQ>QQ!#Wl[!#<_E!{N3!#Tk3!s+/=Y!#pbS!s<4!#U25!#36B!#T'[!#S=J?CQ7^Q!#Rt-?R!#Rt~Q=]Q:s!#Rt2?S!#4x,>m!''P@!#4oBT!xG4pQ!#Qs&!#Q6$5OO2Q!#Qg;?!#Qg+!#QU&!#QRM?U!$-9$>wf!%{i+!#QM'4l!#5</]!s+$!%/1$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!%#6$g!s+$!'xh$i!s+$!#O`/!s+$k!s+$!&AG$m!s+$n!s+$o!s+$!vz%!#Mk$r!sJ-s!s+$!'z$$u!s+$v!s+$w!s+$x!sz-!#NZ%!s+$z!s+${!s+$|!s+$!#NC%!s+$!#N>9AO2S?V!#N>0?V!#N>/!#AF&A!#AF6BO3S?W!#AF;!sE$X!#AF+X!#AF5C!#AF$GQ=OQ;{Q?!%Ot%!#jv+=D!#A''Y!#Mi~!#MiV!#I{[!&OT,!#?cE!%MB'!$7QI?Z!tg&!&Oj&!#In$!#>}$!#Ik4S?[!$=:4\!#P%~!#P%~!#P%~!#P%~6gQ!$=,,!#P%OD!#P%YS?!$`G&<n!#P++D!#P+;S?]!$=o4_!#P4~!#P4rS?^!#5^69O2S?_!#H-&!#5^%_!v%,!#5^,E!#5^6FO3S?`!#5^;!sE$a!#5^+a!#5^5G!#5^$JQ=N!#O~26y!#DN%b!#O~%cO2S?d!tv'!$6M-?e!|,06G!sc,!#]N$zQ6y!+9Q-?!+<u2?g!#P\~!#6WE!$6F&Q2!$6@=!#r7+9v!#CMD!#O]b7_Q;aO3S?h!#O]?!$3IS9y!sq/_!%eVPS?i!vD,!#84-R!#P30>p!#PQ-!$244!#B/3OS?j!#a\'Q?bfG!#P-$!#i2$!$1f4!#8^~!#8^>!#P-1kQ=h!{T,l!#P-+6y!#P-,!$1O$!sN,m!#P--nQ=n!sA,!$1H0?m!#P-%m!#P-1pQ=q!s[,q!#P-0m!#P-%m!#P-1rQ=u!s[,s!#O^,!$11/?tQ=x!sN,u!sN-mQ6y!sN,vQ?b!s=&!#P-~!#P-~!#P-M!#}$D!#Nw~!#Nw$h!#Nw3w!#MY+!#xb]!#MTDR!#MT0!#waNQ!#w9&!s+$!#Lm~!#Lm~!#LmkEO2S?x!#Lm1x!#Lm7H!#>56IO3S?y!#>5;!sE$z!#>5+z!#>55J!#>5$M!$`U%!#>5/!+Wv%?{!#>5%|O2S?}!tv'{!#>5-~!#g5~!#g50!te&!#?4&z!#?4/{!#9R0!#>/%?=Q6PQ?>Q6KQ??Q6CQ?@Q6>Q?AQ68Q!#fZ~!#fZM7_Q;kO3S@0!#fZy!#fW;!%C+$S@1!#fZT!#fW9{!#fW~!#fWq@2Q=h!{S+@3!#=O,z!#=O,{!#=O%!sN'4!#=O,@5Q=n!sA,6!#=O/@4!#=O$@4!#=O0@7Q=q!s[,8!#=O/!s[%y!s[$!#=O-@9Q=u!s[,:!#=#,{!#=O-@;Q=x!sN,<!sN,@4Q6!sN-=Q?{!s=&!#=O~!#=O~!#=O~!#=Ot@0!#=O1!#=L~!#=L+4|!#=L~!#=L~!#=L~!#=LWHO2S@>!#=L0@>!#=L7K!#=L6LO3S@?!#=L;!sE$@!#=L'@@!#=L5Me!$mG,O4O4g03^IS@A!sy/!$k4$!s|$O2S@BQ=;Q2VQ@BQ=?!s/'B!s/'F!s/'I!s/'LQ2XQ@BO1S@CO!%Pq-@DO4S@EeQ@EQ8XQ6tQ6tQ<AQ2GO2S@FQ5mO2S@GQ@GQ6tQ!s7$p-0f0!sM+p-0f1g03_XS@H!'G5%6wQ1:Q5m!%X,+!$jq$M!$jq-@If1O2!&_'$f!&]4$301si311kn200112Z000121130131i321a!s?%32!s?&2Z12\pB0132S@JQ6w!tp%Q6w!tk%!$ke$O4!%YF+S@K!v2$G!sS68~Q1zO4Q4RO4S@L!sN<9A!s{4M!sS=9Q5OO4Q4NO4S@N!sN=E!s{4O!tx?5R!tx+P!s{=H!s{4Q!s{?4|!tx+R!yH$GO1S@SO3S@TO3S@UO3S@VO3S@WO3S@XO3S@YO3S@Zg03`cS@[!xp&1jQ1\Q1pQ1]Q1pQ31!+k&,@\!#:g%]!$]q$!s@-^Q1!+eg+3D!u-+1S@_g03b4S@`!&$>%@_O2S@a!$Rl5E!$Rl%@bO1S@c!~Q&3DQ@b!s>%d!$;M~!$;MQ!%mKB!#EH@lQ7YQ6!%ed&!#9d:!ux$!+iD&!w3'!&2b~!&2bY@!#9T$IS@fQ=iQ=mQ=oQ=pQ=rQ=tQ=vQ=wQ=yQ!$aJ4!yh+g!#Cv+@\!#Cv+@]!#Cv$!sN+h!#Cv-iQ=n!sA,j!#Cv0h!#Cv%h!#Cv1kQ=q!s[,l!#Cv0h!#Cv%h!#Cv1mQ=u!s[,n!#CN,]!#Cv/oQ=x!sN,p!sN-hQ@\!sN,qQ@]!s=&!#Cv~!#Cv-fMQ>LO1S@r!vC+f!$-k$f!$-j&S@s!}L6e!}L'tO!+9$,@tO!+9$,!}:S!$[nI!s%%!$[t1!+7t&!$[r&Q7E!s8'Z!s+$[Q>]O3S@uQ>`!#;u&Q!+7{8!$,:5!#gz&5!$+i4NO4S@vO4!+6\/1!sd;K!+6y0S@w!#hqE!#gK9!+6P@!+4i&fO2S@xQ6kQ!$v\'S@y!$u4E!#Gr`!%N=%]!tX,26O2S@z!$Y0$6lO3S@{!$Zw'Q!$Zr+!$L|$2!#9<'|O3S@}Q@x!'8['O8S@~!#jyY!#UJF!tP$3<O2SA!#UG&SA1Q7aO7SA2!#KK~2GQ@z!v3-iQA0O3SA!up-A4!tO,!uYV=^Q7YQ!$yY'!$26G^!wu$!$@9,!tn'!xS%@|Q7[!xB&!wj,7SA5!+6xB!#MO9M!s+$N!#M[>!#Xu%!+6@%!#Tm&!#Mo,pQ1\f4!$]:%!#;l&!#9:'f3O2SA6!+6C$!#N5%1EQ7ff8!sl-f6!sW,4O2SA7f7!sW11y!t5%1iO2SA8QA8!#K='A8!tF1A8!#Az$f5f4!tb/!s$%!#OX1!#OdB!+7@81|fX!#9\$A9!#7s%QO2SA:fQ!3Bm$fRfYf@fWf?f^O!#=V$!$]x%!s+$!#P%Mi33!$]1%8pB2133i34!s7&!sx$34i35!s7%30!s7$!#s%$QSA!tF%!#P_5i363H!$`E$36i372r2!s2$7i382q!s2%8i393H!$`7$39i3:3H!$`U$3:i3;3H!$`s$3;!sk'<3H!$aP$3!#@I$!#Qf~!#Qf@:Q!#MgCH!#Mg-A<!':,8O2SA=eQ!s&'8XQ@GQ@JQ@LQ@Y!$\A0!t?7!+6<'O!$\B%SA>Q!#I_&!s_$!'`4$Q4RQ:Rg03cWSA?!''{&RO2SA@Q@cQ!#HE~!#HE~!#HE;!'K`$nO2SAA!#HPNn!#HK~!#HK[A!sw%ISAC!wt~!wtZ!&4OV!'FtC!$4f&AAO3SADQ7Y!&3oS:@!#7w%!$~G$!&Dr~!&DrlA!sY%IO:!$]=1AF!#3x>A<!$]I$A!,A<$!~s+SAHeQ!s&'!#3c+MQ@X!#3,'!#t3%!%,u+aO2SAI!#;L%J!#V&0@!#Uh,AK!sR&LQAI!#V&/AMQ?7!#V&'@_g03e9SANQ@aQ@f!%2H0!sh$O!#P&+!%222a!t'%!'?l/!sZ$P!#P6,AQ!%220!sG$R!#P</AP!#P<$AP!#P<0AS!%2/0!sa$T!#PB/!sa%y!sa$!#PB-AU!%1|0!sa$V!#Ox+AI!#PH-AW!%1|0!sT$X!sT-P!%1|4AYQAI!sC'GQ?GQ?IQ?JQ?KQ?LQ?MQ?NQ?OQ?PQ!$UO2hQ!we+Z!v{,AK!vu-L!vu%!sN+[!vo/\Q=n!sA,]!vi1[!vi&[!vi2^Q=q!s[,_!vc1[!vc&[!vc2`Q=u!s[,a!v/-L!v]0bQ=x!sN,c!sN-[QAK!sN,dQAL!s=&!#pw~!#pw/@rQ@sfU!#T,$A!,\K+f!z3%f!z2'SAf!#T,5!1/7$2SAgO1SAh!#T0+A!167$Ai!#T3~!#T3'!#T?2g03f\SAj!#T%2!%0Y$6qO2SAkO3!#TQ&!+em'DQ@u!#TA&!#U%&>`!%1>/8gO2SAl!#UF3!#U4'YO3SAm!#UT+>^!s@$_!#UN$An!#jD+Q7GO2O2!%389RO2SAo!s:1QO2SAp!s:1PO2SAq!u`4DO3SArQ>`O3SAs!#Vf7O3SAt!%NuD!s+%IQ2Gf9O2SAuf9!#V7,Av!s5/f9!#Vi19Q7JO4O4!'ll+!s+%N!s\C!t>$7O2SAwO4SAxO4!#Wu;!sd;6O2SAy!s_$3!sYJ8O2SAzO4O4SA{!$^|F!s=:!%3_VAA!%3_2A|!#TYH7X!#Wf2AA!#Wf&!va$}O3QA0!#W^-A!#W^Z!'is9;O6SB0!#[OF1eO2SB1!#[O0B2O7SB3!#[R~!#[R2X!$a[$6lO3SB4!#[G<!%U,%2SB5O3SB6QB1O3SB!',#+SB!%U'~!#^{$^O2SB9!vL+:!saAB9!v|2;O7SB<!v|~!vv0;@O3SB=!vq,@}QB9O3SB>!vS-?!vS}@x!up+@!zo;<O6SBAO7SBB!v6~!v6$!}T/iQ@xO3SBC!v$-D!tOC!#3=@0!#3=/SBE!#_~e!w~&|!%Zg$BF!#`4MBF!#`4@B5!#`48BG!+p0+!#`<^i3=4__x6pB013=i3>4__x7!s4$>i3?4__x!sh$3?i3@4__x9!s4$@!#`t-SBH!#?PD=|!%?`+BI!#`8%4!#E|&nf9O2f5!#Eo,BJQ1Ef:!%N6%!#B3$BK!#aa26!$m4%!#aa45O2SBLf:O2SBM!#a32zf9O2SBNQ1|f9!#E?$BOO2SBP!$1[/8!,qL%!sz'6O2SBQf;O2SBR!sz5!t:$Sf?!#bj-:!sd,7O2SBTf<!#bj-!sJ$;Q1z!+rs+\f8!#NQ$BUQ1\f!'y`$SB!2dp&\QBV!uf1!sN$Q1pf:f8!#c%FSBW!s;5!s+2!#cDA3=!s+$>!s+$?!s+$@!#c\-SBX!#c_$`!v{&Y!vA&RO2SBZfLfRfYf`fK!$qG-ZfafQfAfXf@f_f?ffp+01FO!#St$!#Tj$!$4\933!s+$!#ah$5i3A!#cI%1!s7$Ai3B!s7&!#bl$Bi3C!s7&!s_%Ci3D!s7&!sj%Di3E!s7&!#c_$!#T\$!$5k?36i3F3H!#b6$3Fi3G2r!t,%Gi3H2q!s2%Hi3I3H!%DL$3Ii3J3H!%Dj$3Ji3K3H!%E0$3K!sk'L3H!%Ee$3L!s+$!#dd$!#dw%!s+$:!s+$!#di%!s+$!#db~!#dbcA<!'9K8O2SB[eQ!s&'!#Wj+NQ@W!#Wj+!#S]'3?!'9&%;Jg03gHSB\!#cu%;JO2SB]!#cu~!#cu~!#cuD2@O2SB^!#cuM2@!#cu~!#cu[B!$@<$ISB`!#cu~!#cu~!#cu0!'EOB!#=p$;AQB^!$qU%!'EZQ;D!#8S%;C!xC$!'EN~!'ENgB!$E[$IO:SBb!~vC9O!'2%/O2SBceQ!s&'!~q,OQ@V!#c],jQ@^Q?c!#bf,Q@`!#ba&!$41K?lQ?nQ?oQ?pQ?qQ?rQ?sQ?tQ?uQ!$d{1@gQ@iQ@jQ@kQ@lQ@mQ@nQ@oQ@pQ!$2+~!$2+:!#]'$QAeQAfQAhQ!#\4~!#\48!#Xf9!#V,&2!#V=3!#WG7!s+%Av!#XT%!#Vt34Q!#WE'!#Vl$SBd!#VoY!#V%KSQ2GQ5AO2SBe!#V4<<Q16O1!$|a$!$/[$7O2SBf!#VA-Bg!#K~B!#U#~!#U#3Be!$1H,BhQ7^Q!#TS/i!t|D!#S#~!#S#+Be!$vg$Bj!tq$!#Rq-!%fkC!#Qb~!#V8$!y&$!#QT/l!#QT_Bf!#QT1m!su+!#OW&SBn!#OZb!#OR$!#OJ$!#OB$!#O:4!~SEBJQ!#NN7!$11/SBoQ!#N=+SBpQ!#My4RO2Q!#Me,!#Kd~!#Kd$f0QBYQBZfE!#KM%D!%h8%ZfafJ!#KH12FOCSB!#Ga$!#KKM!s+$A!s+$B!s+$C!s+$D!s+$!#JlG!s+$F!s+$G!s+$H!s+$!sV$3J!s+$K!sJ-!#J=~!#J=~!#J=5E!#J=9reQ!s&'!#>J+PQ@U!$/02!'@P%:RQA?QA@Q!$&+~!$&+~!$&+2!'GwB!#E5%bQAA!#E5$!$&%R;e!#E5&d!$&&~!$&&qB!zf%IO:SBt!ys<AG!'>i-O2SBueQ!s&'!yf,QQ@T!#E23|!#E2a@3Q@5Q@6Q@7Q@8Q@9Q@:Q@;Q@<Q!$l^1!#E2~!#E2~!#E2~!#E2&!#CuD!#BCf!#A1~!#A1SkO3SBv!#A11!#>R+!#>I~!#>IS!#=s64|!#=s~!#=s6Q!#=B~!#=B~!#=B~!#=B|H!#=B9weQ!s&'!#6Z+RQ@S!#=B4z!#`T$QA?QB]Q!#[Q~!#[Q~!#[Q3m!#=BGl!#[Q'!#=BSo!#=B&!'o_$!'M&~!'M&qO:SBx!#=?>!'K&,O2SByeQ!s&';q!yc%!'JM4g03hjSBz!s{&A<!$p2%@KQ@ZO3SB{O3SB|eQB|Q5oQ6`!$p#$B}QB{O2SB~Q1FQB}g03j6SC0Q24g03kCSC!{@%!s%j98O1SC2O1SC3O1!s$OSC4Q1QQ2VQ1;Q!,;H$!s/B!sSJXQ1;!'C`,C5!$62+SC6!sO$@Q<AO1Q7sQ<A!+b~,C7!sD69O2SC8!s?/!sM1!s4_X!s4'O1SC9!tp%:!t},O3SC;g03l]SC<Q1NQ<CQ=0!$<4%8]O2SC=Q@DO5SC>O7SC?Q!y'$C@dQC@g03moSCAp,2fxQ24QC1QC4QC6QC;!so&@Dp+06JQ8]Q8^!$Ta$Q1N!,Cr%HQ2Mg03o@SCBQ91Q2NO1SCCQ2VQ<AQ8f!#Dn$!s4,!$ul'CD!s<&<>!sE,4MO1SCE!s7-!su$F!s7-OO1SCG!s7-PO1SCH!s7-QO1SCI!t+'<!s/'=!s/&91Q1`O1SCJ!s7-z!ts+!s418fQ8j!s40k!s40l!s40!ua08n!s4,~!s=-p!sK0q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40y!s40!u_1{!s40|O1Q2X!z6%3!s$GSCKO3SCL!sF=MQ2Xg040OSCNO1QC2!t=$yQ!&p<'!&p''!&or'<}!s/&!&o{'2mQ1HQ12Q<G!y_%O!'N~%!sJ/!#K~%!sB8q!s=84M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=86!to98g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9!us:r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!&x3+!s$[SCP!s1,QQ2VQ=7Q=:!s/'>!s/'A!s/'E!s/'H!s/'KQ2XQ=7!~\1SCRQ2X!%76%=7O2O1SCS!sP'Q!%7Q$@GQ<AO2SCTQ6w!s4%Q@!,I7,Q2VQ!sB0Q!sB>P!sB>O!sB>N!sB>M!sB>LQ99!s=6K!sY/XQCT!v6'SCUO3SCVO3SCW!s7%XO3O9SCYQ;y!#Bu%5oQ6tg041[SCZQ6`!'cx$2SC[Q6wQ!s9,Q!s[$O4SC\O2Q1FQC[g042jSC]!#=2+1Q!#=5%C>Q!'dk&8QC\O3dQ6og0441SC^Q10f0O1Q10f!2pz%1FQ10f2O1f1f0!+}r+44OSC_f3f2O2Q!s/$!+}m$C!,J3%!#R7%C_!3[I$!s/%0O2!,r{%0f3O1!sA$!#ie&CaQC`!sB&4O1!t$$!sB&g0459f2!tO%f0n20!%>P&12!s-%0i3M2b2pB013Mi3N2b1!s2$!$uw$\SCbQ!uR4CapB113M!s+$!$s-$\SCcf0Q19Q7wQ1[Q1NO1SCd!+pj&N!v|%!uM$!sK%!uO$Q19QCdO2O3dO!&N4$~SCef6f5f4f3f2Q80QB}QB{!s+$!#HB&!$o6$K!$o6-Cff0O3i3O1l!u4$Of1QC?f0O6ON!,_0-g045]SCgQCfg046hSChQCYO1SCi!wi%EQ!,n?&Q!5[Q$482SCjg049@Q<Cg04:NO2SCkQC!%CM%SO3SClQ!,^b1Mf!z,$mO3SCn!#Vs,0!tS%;WSCo!%BR%IQCfQCYO4!,`u:K!#D%%!-cD$SCp!,`u,!'fX$!uD$<aSCq!uD&rO2O1g04=iSCsQCf!se$g04?6SCt!sJ&uO!2u~&!$<q&!,`H$!,bX/Cg!w5&L!w50vQ!vO0!uv5N!uv%wO3SCx!uv2Q!uq+JQCv!uq@L!uq&!3n[$SCy!uq5vQ!ud%QCsQCv!s|&!uR9!,e&FM!t@&K!t@&z!,e&3K!,e&&C{!~D'!,e&'`O1SC|O3SC}!,dj8O!v6%~!}W'!v3%SD!-Gn3!wD1N!wD/D1!wDCP!#3Y%D2!wA<LQD1!wA@!#K7&L!v#%D3!wA4D1!wA-D1!sS%!wA4!u>0O!u>04QCif1!u>51Y!#5k$SD5!uG&Q!s5%6O3SD7!uJ<MQD4!uJ@O!uJ&!/cI$SD8!uJ+1!uJ'4!uJ/!s|&!uJ2!y]GQ!t8&!5QD$SD9!y]4!5Q^&SD:!u;$!yG:!5QN5SD;!yD2!v~+Q!v~0<QCif3!v~86!vo%=!t4&T!yG'>!v{<P!t1&R!t10?!w6@R!u|&P!u|&@!u|+4!w6'?!w6/?!sS%!w63!u557!u5%A!u5&U!s5%BO3SDC!u8<Q!u8&S!u80D!u8@S!u8&!/cO$SDE!u8+5!u8'D!u8/D!sS%!u80!yFGU!t6&!5R4$SDF!yF4!s@'GO4SDH!yI?W!v+%I!yL3J!yL,SDK!yO$!vu29!s`%LQDIO3SDM!vi<T!vi&V!vi0N!vi@V!uY&T!u?&O!uY+8!vi'N!vi/N!sS%!vi1!tS/U!tS&W!tS0P!tS@W!tS&!/c%$SDQ!tS+9!tS'P!tS/P!sS%!tS-!x<GY!t4&!5Re5!s=,O4SDR!x6?!5RX5SDS!~Y3!v+'W!v+&Y!'Dl-!v%?Z!ts&X!v%&T!tv+<Q!+$?-Z!v}0U!v</U!sf%!v<0!t;9[!t;&!/b9$SDV!t;+=Q1[!#]\$DW!sH,O4SDX!+BK&SDY!s~0!sd3!ty+[!ty0ZQCC!ty+Z!t&&XQCNO1!t~D\!t~&!-gN1>Q!ts%!-gN&SD[!we%ef0O1QDXQCbQ!#G0&2OQDW!+WY&!#G$22O!#G$'DW!#G$0D\!}H'G!sP$N!65g+2!66~%DWO3SD]Q!-9l$DW!yN$!u@9^!u@&\!w@&^!uC+@f0!s?,O4i3P1bpB013Pf1Q2Of0O6SD_!s~;]!s~&!3{J1?!{J&!3{J&SD`g04@?SDa!|ED_!sy&!/d<8!s=&O4SDb!|E?!/c{5SDc!|E,f@Q;{!yf1!v2-!t:&!v3'SDdQ!#Ck'1Yf@Q2QO2SDeQC|O3SDf!tR1]!tR&`!tR7g!}g$;{QDfQDgg04@YSDh!x/$e!{,0^!{,-g04A7SDiQCM!tI$!{7%|f<Q2QO1SDjQ5oQ1:QC|O2SDkO6QDf!y,&C|Q!-?s%:f0!t~$!xL%QDkQ1YfA!uA&l!xW%mi3Q1!#z=$QQDfe!uO%f:f1g04BASDnf1Q2ZQ2ZQ6of0O5O2i3R2Hr!s{$!6#{$0SDo!%g~$i3S3Hms!su$S!{>%i3T4__rc!s:$T!s\$Si3U4Hinv!s4$U!,BG$n211100001012!#Qd%!t+$~i3V3Hf!t?%V!sSEW2H!te$3W!sRC!y/&!sL&0!sL-122000i3X1e!u-$Xi3Y5Hacc!uQ%Yi3Z4Hac!uK%Zi3[4Hsok!s4$[i3\3Hfb!s3$\i3]3Hv!s3%]i3^5Hpin!sk%^i3_4Hsc!$_:$_i3`4Hsc!$`/$`i3a3C4!#}U$a!#9r/!-1I<Q1QO!-1J<!-0v0ei3b2Hw!vF$b!,S[$fQ8VO1g04CRSDp!-0w,!%+Y4!38u&DqO1SDr!%+Y+Dq!s>%s!#|O~!#|O+p!&AmK!s6%9u!%X`-O!$~PC;5!$0ZC!$qMU:0Q!'~J+!$Nb$IO2Q!,h$,!&A`0!tIQ!,D_R1!3@;$!,iK'DtO7SDu!tL,!$#h93Q7bO7SDv!$2@QO!w{,!$mw$0!$mw$!$q6'DwQ1EQ::!-b5$EQ7eQ1|f2Q!4xB+1|!'O:%Q7dO!%Q]8!&Ci1f0Q3b!,%S%!{>$QO1fCp!0BQ%6GO!u&%!$$Z$!$$6~!$$6-2!'J7+5`g04DlSDxQ5O!}1,!%xp%!v?$O1!+Kp&!+L2,[p+06BQ!-9vY!s5%!t;$?O!-:-3O3Q8^O3!#B7+yO3SDzQ!-7%&!+J<,!+JN'!+J`'!+Jr'!-4b3!+KP+!+Kb'!-3V3!+L@5!-2e?8fQC2O1SD{O4SD|!sQ'!-5U$4QD{!-3/,D}!#fL'3SD~O3SE0O3SE1O3SE2O3SE3O3SE4O3SE5O3SE6O3SE7O3SE8O3SE9O3SE:O3SE;O3SE<O3SE=O3SE>Q!-2y=!+Z8$!,8:|!&ZuF5uQ!yv/!'b:$E?!&<A$E!%K-$zQE?O2Q>!+BI&5`!sZ0!+BT$EA!sZ&B!}41SEC!$4g%:8Q!,r'&!,qw4Fp+04N!,3Y~!,3Y:i3c!,qq&!$<F$ci3d!s8'!$:r$di3e!s8'!$;J$!%\d$!&7e&EDQ!,lFIQ!,lA-!}Wd@!}WEEE!,mC9!,Q27EE!,m4/EFO!+Xv8Dy!,m-/DzQ95QE=!,m-/Dy!$1-,EGQEGO3eSEH!sn35O4eSEI!sq-:QE<Q!,SbKEE!%P/$EJQ!,SbCEE!$2L$EK!,Sb;Dy!,Sb/DzQ9<QE;Q!,M$1Dy!$lk$EG!,M$3Dy!,M$/DzQ9?QE:!,M$-Dy!,M$$!v2$!sb3?!sb1BQE9!,M$B;:Q!,Dd~!#3PGE@Q!~I+;=Q!,?:&!,?%842!~N~!~NAp!~B$!s+$dp!~&4Q!,8|MEE!,8|>!|K@B!|K48Q!{j0CQE7Q!,#4HEK!,#44!tK@C!tK1DQE6Q!}N5D!sL1FQE5!,#4CEDQ!+xpMEE!+xp>!u9@F!v^44!v^1GQE3Q!+qHHEJ!+qH4!tK@G!tK42!tK1IQE1!+qHCEDQ!+k/MEE!+k/>!t}@I!t}40!t}0D|QD~!+k/4!#D2,!s0'p+01C!,{g&!sE,!,{h'!#:3&!,@G+!+s{~!+s{W:NQ!,z@$!tz$XO1!$K8~!$K8^Q5`!w&-;LO2Q:V!s80!,>z/!s?+O2SELQ1|!sc2SEM!#M>$!sC4RO2SENO2Q:]QELQEM!s+$NQ:^!s/$L!,>s%ELO!,y]@:_!yI7!#cz&!tm,!,?5%!,<\$!y6r;XQ;ZQ;[Q!,;Jn!&zdV!#S2-c!#RgB!vm$!'kb+22O2SEOO!,pm/5gO2SEP!#H&,12J!{-+[!}R$6QO!,p`~!,p`x!#7GH!+wi3!#C`5D{O2!#C]>D|!#5_/!#OZ+f1!#Ca2D{!#Ca;D}O4eQ!+xR$Dz!+xRF!+u?+!sg$!#Q>%2QE>O3O4SEQeQEQQ!+xH3EE!+xH'D}!s/'|Q!+vB%ER!+vB2EEQERO4SESeQESQ!+s=@!#KAcA!#KAETQ!+t+=ET!+t+>ET!+t+>ETQ!+s|6EUeQEUeQ<@QET!u_%<CO3SEVeQEVQ;{Q!+oC$!+nz$!+nW$<R!t-$!#6E0B!#6E$W!#6$+B!&EZ$<EO1SEXO2SEYO2SEZ!+7_$E[O2SE\O2SE]O2Q!+ci'E]Q!+Uo'E\Q!+K5'E[Q<pQ;{Q!sg$!s/$WQEY!+KA~!+KA_!u}+[O1Q!5WM$!#3}0!+KQ~!+KQ~!+KQ~!+KQ~!+KQ+Dt!+UfVEX!+UfQ!u0&1Ef1Q!#:9$|f1!sm$!#e43Of0!|[0[O1!yG~!yGqO4!&]j/!~y0!+L0-!#6=cB!#6=E^!+M2$E_!w5$QE_!+La9E^!+M2$E!0KX%E`!sO>7O2SEa!sO&a!+M29E^!+M2$Eb!sO&b!sx=C2O2SEc!sO&c!yq%!+M[-O2SEdeQEdeQ<xQE^Q!$S?$!$[~OC2QEXO4SEe!$Sf/SEfO2SEgeQEgQ=2Q!+Le-!widC!wiD!+Mg$EheQEhQ;{Q!+Mb6!tUdD!y@FiQ=;O4SEjQ!+KF0EiQ=?O4SEk!s?6BO4SEl!s?6FO4SEm!s?6IO4SEn!s?6LO4SEo!#;R%pO2SEqO2SErO2SEs!+L3$=RQ=SQ=g!&XpP!#h5-K!#oa'SEt!#C7,|Q1zO3SEuO1SEv!s<&!s_/L!#=d$wQ!%bv$:|Q1]QEw!&jF%Q5`!s3,!$Rf'ExQ=n!s>'SEyQ;!#N&,!#iv1M!t-%!+26%E{!{q&{!sz&!sx'|Q=qQ!sL+}Q1|!u2&2SE~!t'$!s7$!t'2N!t'$F0!s]%F!+w?%F!-8V%!t''F2Q=uQ!sL+3QEu!v#&1]!su0O!su%4!#sI+!sh'5Q=xQ!s?&SF6!sh,!t_2!+6Y$F7!sh%F7!sh,8Q1]Q!s?&SF9!sb6Q!x1,F:Q!%20~!%20$!+9j1!x_&;ieO1SF;Q1EQ!+9]&!sA%SF<!%2]%!$$m4!/mQ&F=O1SF>!$$m+F!43l$F?!%3-Y!&yDK!&[gG!&'p5CO3SF@!&,G,`O3SFAO!+7c5FB!$%c1@w!'aR3!%R:&@v!/jz2SFC!#@WY>eQ7RO7SF!%uAC!&W=~!#A]$_Q7^Q!&W/-FE!tAC!&'TV>d!&'T2FF!t6wB5!t64G!$+tZ!%{p89O6SFHQ>lO7SFI!$/Cv!%}L$B5!$/0&!tW::O6SFJO7SFK!tT+>mO8SFL!%PX%FMO!&ZFjB012Vi3f4__p4pB013f!}]?!+Uu$5O2SFNQ!&Yx$7O2SFO!%v7+5Q1\QA6!s>%PO!%v006!$/71FQ!s\,!s?1RQ1Ef<!%08$f7!-q4$FS!-N3$FTO!'}j+!t7%Uf!0&\%!sT$!';U+FV!sw'!%:_5SFX!s;5!$003!&Za;!s+$VpB113f!#Pm,75!#Pm%SFY!+:z%Z!%vL$FZQ1|fS!th&[fZ!6|B$!s],f[fBfAf`fff!/g&$p+06kO@SF\!xH$!#K0$!'+GW!%<$@!%;nG!%;>~!%;>j!',=3Ei!+8j$F]Q!',=/F]!',=3Ei!+8e-Q>|!',/-EiQ!+8:&!s1%!'+y3EjeQ;{QEkQEsQ!+,K4Ei!#}w$F^Q!+,K/F^!+,K3Ei!+,K/!+,=0EiQ!+,/&!s1%!tW5k!tW%lQErQ;{Q?8Q?9Q?F!&J|MEtQExQEyQE|QE}QF2QF3QF5QF6QF8Q!#AL$!#A2~!#A2'QF;Q!#@]'F>Q!#@-~!#@->!#?93!s+0M!&s25!#?X;!s<15Q7N!&sk1F_!$B_F!#?K~!#?KI!'zQ$!#?K/!+mEC!#>]D!#=o[FHQ?SO7SFa!sg+!#;y&!#;vp!#;nDFNQ!#;Z,Q1\f5!&3Y$!#;X,FQQ!#;+3?O2SFb!#;+%cO2QF!%N6D!#:R^FYQ3:QFZQ!#:+$!#Tj,!#:1:4!#:1%!vX$!#:-~!#:-~!#:-~!#:-EAO2SFd!#:-1d!#:-7!'|Z,!'|L0EiQ!'|>&!s1%!#8U4l!#8U$mQEqQ!'oS4Ei!$8S$Fe!'oS0Fe!'oS3Ei!'oS/!'oE0EiQ!'o7&!s1%!tW5m!tW%nQEpQ;{Q?dQ?eQ?k!%}PM!#:-~!#:-~!#:-~!#:-&!#QeD!#8y~!#8yJh!#8y1!#7I+M!#7C~!#7CKR!#7C1!#J8kQ!#I2~!#I2~!#I2~!#I2LEO2SFf!#6&1f!#6&7!'eo,!'ea0EiQ!'eS&!s1%!#4Q4n!#4Q$o!#zg%?}Q?~Q@2!%loM!#4Q~!#4Q~!#4Q~!#4Q~!#4Qs!'[U$!#4Q~!#4Q`4|!#4Q~!#4Q~!#4Q~!#4Q~!#4QIHO2SFg!#4Q1g!#4Q7!'\t,!'\f0EiQ!'\X&!s1%!#4Q4o!'\X2Q!'\S,EiQ@DO4SFheQFhQ!%l%%!'[=?Q!'[8F!#xGcJ!#xGCf!'\71!'\,6!'\$=Fi!%gP$!%~:2!'W2,!%~:Y!%}hL!#x10S!#r~'Q!#wp'E?!#w^0?!#q}&5`!s3,!~9+=n!s;'!#wX>U!#qh$j!#b-%!0Kj%Fk!st&!sr'qQ!sI&Q!#wG-EB!zj%EB!#w&/Q=uQ!$cJ%!#v|;!51z$Fl!sL%!#v|+Q=xQ!s<'!#vv:X!sb%m!sL%Fm!#gF+]Q!s<'!s\5Y!vp,!#<-~!#<-5!&%wd!#uob!s%%!#uu1p!#u~27CQ!&z]9SFn!#]Q=!#\u&!&xH24Q7JO4SFo!&z2,!sB'7!s64AwO4SFpO!&ys<!sZ6!&IJ$7!#^7-qO!'R|ZA1QFHO7SFr!#\'ZJQB;O7SFs!#?M~2GQ!'Rd$!&FO-Ft!u&ZB@QB0O7SFu!u&~!u&$z!&Fn2Fv!tAC!#x49BEO6SFw!sdZ!#{:@!$~o$4O2SFx!#x}3y!w'Z!#wyEF!&vG'FzQBA!$?q,!'Rr+O!&1eo!#D~R!s%%!#v1'4O2!#v5${Q1Ef9Q1|f7!&pz&F|!#EN+BoQ1\QA7f9O2SF}!#7S+EQ>Jf<O2SF~!#xH+8!&Ih,!s9&9!#w}1G!s?'8!s?1Q1EQBNfA!#w~'BUQBU!#B+'BU!&o`99!&o`6SG1!#G@7!#do_!&4,-!#xOB>!$J>&1|fb!#xI$G!uA%zf[O2SG3Q1|fT!#=N$G4f[fb!7u4&!sf'f\fcfCfBfafAfhfofpp+074!&o{TpB!&5:>i3!,3l%!#H-%gi3!,3l%!#H]%!t+%!&5\~!&5\~!&5\~!#GJ%H!#GJeE!$@kDG5!'Uu;G6eQ!s&'!#In$Fi!'Uu%!'J2@G5!#z0$G7Q!'J20G8eQ!s&'!sx,!'J20AJQ!'I;2Q!'I6'AOQAQQARQASQATQAUQAVQAWQAXQ!'F/[AZQA\QA]QA^QA_QA`QAaQAbQAcQ!'CX2!#H]0Z!$<]+G9Q!$AR7[O1O2SG:!#Hr/G:!#Hr,!s3+!$>#'G;Q=n!s>'SG<!#Hx>!0:0$G=!sR&>!#Hx$G>!#Hx/SG?Q=qQ!sL+@Q!$AG=]!sx%!%,D%G!#IC%G!#IC0SGCQ=uQ!sL+D!#II;^!su%E!#II2SGFQ=xQ!s?&SGG!#IO;_!sh%H!sh%GH!sh,I!vk$!s?%SGJ!sb6`!wh-KQ!#IX~!#IX:f]!'Hh$GL!#;k+XO2QA9O2SGM!$A?475!$A?%GNO1SGO!xf&3DQG!$F&$GP!#JN~!#JNC!#JZ3!'Ht:8jO2!'Hq'!'G/'ApQ>\!#Jm&!'Hq:kO2!#KV2!t'+AqO3SGQ!s='YQAnO3SGR!#54'!'Hc>8hO2SGS!t''!'I|&Ak!t44pO3!'x/<O3SGTQ!'HGN:O2SGUf;!$'L,!s2-SGVf;!#L61;QAyO4SGWO4SGX!'HM2J!sq2!sb4zO4SGY!#MN=4!sZ5wO4SGZ!'H<,!u>5;O2!u/1[!s51\!tZ7uO4SG]O!,$\G!#ez:!'Gpd4\!zN$!'Gm0G^!#M8\!$A\9=O6O7SG_!t#Z!s|:>O6SG`!usAA}!'De/O7SGa!#N~~2GQ!'HG-B6QA}O3SGb!v~-c!#M3|B1!$F-&B2O7SGd!ub~!ub$!'G811O3SGe!ub-f!yb[:!xd;?!yb%g!uP~!|D4i!'Ib$Gh!uP-i!#S\v@!#SQ3Gj!#Tl}=O2SGk!tA4!&v]CBE!{%}G!0Lv'!xo:@O6!#UK,BGO8SGm!#UP2!#UVn!&`=&i3i5__x10!s5$ii3j!s5$!&37$j!#V$\!s%/!'HC'5Q!'HC';O2f6O2SG!,>W+GoQ1EQFUf<O2SGpQ1Ef>Q1|f;!#VW&Gq!&y'28!'HS5BQf!xq$r!#Vk-!#Bo$!t#$sQ1|f<!sz+t!#u{/:!'HF'BTf>O2SGu!sm5=O2fCO2SGv!#Wa+<!uQ'af8O2f?O2SGw!#Wr1>!#Wr2x!sc,!#Wr0!s<$?!$eg$Gy!tH,>O2fI!#X1'1\f<!'Hr$GzQ1\f=!s3&{!#XE'G{!v:1!sN$Q1pf>f<!#XE6|!#X3C!u-$}!sMG!#X`P!&eg-3i!s+$j!#XxFF!$RI&G~Q1|fj!#X{$H!$v9%f\O2SH1Q1|fU!#J=$H2fOf\fcfjfUfN!$?U2FO1f]fdfkfTfDfCfbfBfifAfpfwfxp!7Yb%7<OK!}%$!#Vs$!&g1K3g!s+$hi3k!#Xp%!#Wb$ki3l!s7&!sx%li3m!s7%4!%h@$mi3n!s7&!%h_$ni3o!s7&!'I9$!#X&$!#Y\Gi3p3H!,g%$3pi3q2r!u8%qi3r2q!s2%ri3s3H2!tn%si3t3H!#3m$3ti3u3H!#4$$3u!sk'v3H!,h4$3v!s+$!#Zc~!#Zc~!#ZcUG5!'Jt;H3eQ!s&'!#XT+NQ@WQ!'?x@G5!'?x6H4eQ!s&'!su,!'?x~!'?xoG9QG;QG<QG?QG@QGCQGDQGFQGGQGIQ!#U,$!#Tk~!#Tk=QGLQGMQGOQ!#S{~!#S{P!#Q/?GVf;QG\!#vY5;Q!#Ot7GW!#Oo35!#Oo$H5!'q,5;Q!#O-&SH6!#O1~!':i'!#O173eO2O3Q!'@]0H!%q3C!#NRD!#MF~!#MF$hQ7^Q!#M8-H!'n;C!#LG~!#LG$j!tc$!#L9+!t`D!#KW~!xj,!#KI,!t`D!#JXC!#I_E!'@i+!#H2-SH9!#H5|!#H+$!#G{nGoQGpQ!#G97!+KI0!#G/+SH:Q!#Fn4RO2Q!#Fd,!#Cc~!#CcIG~QH0QH1QH2fH!#C3'G!#u6,!#C-+M!#C-72!#C-&SH!%9f$!#C1Y!s+$!&+i$l!s+$!#B$$n!s+$!#BRM!s+$!yc$3q!s+$r!s+$!&,B$t!s+$u!sJ-!#A{~!#A{~!#A{_!'BZ9H<eQ!s&'!#A++PQ@UQ!'<a=G7!'<a1H=eQ!s&'!sm,!'<a~!'<ao!#As~!#As~!#As~!#AsH!#@ND!#?7~!#?7+!#>>~!#>>Jv!#>>:!#;A~!#;A}!#:n64|!#:n~!#:nTQ!#9x~!#9x~!#9x~!#9x~!#9x\!'?89H>eQ!s&'!#91+RQ@SQ!'9B=G7!'9B1H?eQ!s&'!'9B$Fi!%c=4!&oy+G5!'3&$H@eQH@Q!'8t&QC0!&tu/2!'7<pQQ!'7<,SHA!s,%B!$2t+SHCQ!'6$<!'6|u!'8'$D{O2Q!'6w%HD!s,%E!tb,FQ!'6u'Ef!$&H%!$5g^F!$5g6O2Q@DO5O7!w_&GdQHGQ!'7^3HCQHF!tX&!'7^&!tZ_G!tZ7SHH!'8X9QCBQ!'8K9!'8>4!'86'!'8-'!'7~'!'7v'!'7nA_O1SH!sI'D{Q!'4'=HJQ!&ZK%QC3Q2!%V~KEeQ!'&j+O3QCRQ!'%g0!'%\1D{O4Q!'#%%HKQER!|a&5oQ!&~l3!sF$O4SHLO!&~l%Q!&~g1!x>%!yv5HH!y#&SHMQ!'#'+HL!'#'$Q!&{<M!$=WcH!$=WDHN!%~M&!&|9$0!u[6HMO7!&|P4QCgQHNQChQHKO1SHO!&|F7QCjQCkQH!$}a%SO3SHPQ!&{p3!&cd+IQHNQHK!&`?1!&{Q5HNQCq!tJ&QO2!&a4$HN!sj%Ct!s@&R!&{BR!w;dI!w;FSQ!vM0HPQ!&|&?HS!v06!&{h4HSQ!v$-S!sb&R!&{hD!&z~5!}v$TO3SHUQ!&zRE!vTdK!vTFV!vT4!&{=?HV!vT5!&z{5HV!vT/V!sb&R!&z{A!ugdL!ugFWQHO!&{},HPQ!&{Z?HW!ug6!&{@4HW!ug/W!sb&R!&{@<!&zV$HUQ!&z,?!v0dN!v0DQHO!&{+,HPQ!&zdH!thdO!wrFX!wB6!&{L4HX!wB/X!tw%!wB3!uU,!&{%G!uUdP!uUFY!uU6!&{i4HY!uU/!''W$!uU1!yo1H!yo'J!yo2!uv&!&z6G!uvdS!uvFZ!uv6!&zv4HZ!uv/Z!tw%!uv1!&zv9!u;dT!u;F[!u;6!&{^4H[!u;/!to$U!u;/!x11R!x1'!&zN,SH\!&zQ;!u_dV!#3,E!u\4!&{9=!t_dW!w@F]!vq/]p+06X!vq0!&{>M!t~dX!t~F^!&|@,H^p!&|@8!&{Y3D\QD]QD_QD`Q!&xT-!&wm$HUQ!&wD4!&vt-DeQ!#?Y$_Q!&vA+!s3$Q!&v<:!v'd[!ydEDiQHJ!&w9+HTQ!&w2'HTO2SH`O6QH_!&w2%HTQ!&w2,HT!#H'%PQH`Q!&w$%HapB213QQH_eQ!&vF&!s9$!&v?%!s2$!&v7%!s+$U!&u-F!&v$D!sL$!&uzc!tl$!&So$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`i3w4Hsxw!s4$w!&u6KS!&u6L!uT$bf0O1n10213P12001021113X1112!tj%!+Jr$0Q!'1TE>!#SG%<!'$58<!{o'!u49{!&wG'7|Q8!%v\$!2%uO@!'#B4!ug0i3x3C!$7s%xi3y2Hp!uz$y!&x+'O!&mY4:!|K&<!|K`!2/x,!#3PAbO3SHc!&mY~!&mY&!1z1-D{O4SHdQD~O3SHeO3SHfO3SHgO3SHhO3SHiO3SHjO3SHkO3SHlO3SHmO3SHnO3SHo!&U7+:!v;$!&lH+K!%yu59!$_\%HpO1SHq!$_\+H!0vh$Hr!&>6~!&>6Y!0-3+eO!&7X~!&7X]SHsQHqQHrQ!1pC'Ht!s8&!&d8v!v{A!&oI?=p+04E!0{|~!0{|FSHu!v=&!1\B&!&\r@;Q!$s>1=!~uf:!~uFv!&nwNHv!&nw/HwO!&Om6:QH!1]#0HcQ95QHn!&nw/H!1]#-HxQHxO3eSHy!sn35O4eSHz!sq-:QHm!1]#K<!1]#4!1\g4!&_}+!#3k$!1\b7?!1\b2:M!xQ'!&G/&:UQ!1Vt4:XQ:\Q:j!|=6!|1w!0\S^:yQ!1Iv3TO!1Iv~!1Iv~!1Iv%!},JHv!${4$H{Q!&u7CHv!%cb$H|!&XX9!zy%:!{i1<QHl!xs~!xs/!#9{L;6Q!1Fl0\O!1Fl~!1Fl]!&\+/H!1Fi%Hx!&\+1!w@%<!w@1?QHkfB!sd1>!sd&!sb4?!sb1BQHj!#?k,!~<,!&xg'7!xC~!xCY!/zk9!&V@~!&V@`!v_%!1B:&!#??~!#???!&|?C3i!#?D~!#?DK!vN'!sq%!#?ALHv!&|9>!#=e?B!#=e3iQ!#=+/CQHh!#<6,!167/4!0rK/!u3&!uZ%IQ!10v1;PQ;TQ;W!sM'!0}U/!&i@@!u`'H|!&}A4!uS@C!uS1DQHgQ!#?p4D!sL1FQHf!#Kd4!&}A%KQHsQHtQ!#D5'!0wB&!wrPE!wrYF!wr4e!wr0Hd!&z%/:Q!3g6,69O1!s0,f}!x$'!2Yp1!#E:-!&y~,!#5_~!#5_V!&y~&!tz%R!&y~~!&y~d!w&,!0{L'!s8-!19z0!s?'O2SH}Q1|!sc2SH~!#iY$!sC4ZO2SI0!&y~$H}QH~QH}QI0Q:^!s5$}!&y~%H}!&y~D!yF6!'~|&!tm,!0|V0!#G%~!#G%h2!&g_m!'O6H!/-[+I1!$xt,!1llD!w0$!/gS,~O2SI2O2Q!1lA0!{e+U!&g=$LO!&z]~!&z]~!&z]7!#8C'{!'2~4!#I-5!&z]=:QHbQHd!#6;/!&z],0!#EW2D{!#EW;!&z]-H!0t1?!&yR+!s_$!&zU'HoO3O4SI3eQI3!&zU2;QHv!&zU4HdQ!0q|$SI4!&zU0;QHvQI4O4SI5eQI5Q!0ql1>Q;|O2SI6!0q^7>Q;!yq$7!0qP-I8!sM5<2O2SI9!0qB$I:!sG65O2SI;!0q4$I<!&cQ$I=O2SI>!0q4$6Q;{QI8QI>p+06!tw$I:QI=p+064!s4$<!0q4%3!0:g2!t8$I6!#nX/>!#Y<e;!#Y<DI?!&|r5!vN$Q:CQI?!&|r5I9!sD,!&|r4I;!sD-!&|r5I@eQI@eQ<@QI?!vz&CO3SIAeQIAQ!&|rF!uS%<O1O2SIB!#8t+<!0ld&ICO2SID!wk&EO2SIFO2SIG!&h9$!0lf'7hO1SIH!s}&7iO2SII!#e=~!#e=ch!#Lv~!#Lv_IHQ!vZ~!vZU<\Q!0i'1!vZ~!vZaO!~}$<MQIGQ!0i$'!vn~!vnYbQ!0e`14l!zK~!zK~!zK~!zK<eQ<ff0Q!0bK+!v[~!v[b!zL&PQIFQ!0bH'!vo~!voX!0bH8M!zO~!zO~!zO~!zO<iQ!0_15M!zR~!zRgRQIEQ!0_-'!zR~!zRa!#cA0T!zS~!zS~!zS~!zS<mQ!0]'6T!zT~!zTfID!&FX%IBQIC!zT~!zTa!#GL'UO!9h5$!#Sa2!zd~!zd~!zd~!zd9!$rg&!'BAm!#Y3/!0fiJ!tV&1Ef1QI2O2!0fc7!'A`'!xZ+!xf~!xfq!'A`G?!#S'e<!#S'EJ!'A`$IKO2Q1|QIK!'@=9IJ!'A`$IL!sO&L!sO>7O2SIM!sO&M!'A`9IJ!'A`$IN!sO&N!sx=C2O2SI!4i'%IO!0h=4O2SIPeQIPeQ<xQI!+{&$!'A`T<HO4SIQ!'A`0IRO2SISeQIS!'A`/@!wif=!$GHD<~O2SITeQITQ!'A`-?!tU&A!tUf>!y@FU!'A`$IVQ!'@T-?QIUQ!0hh44|O3SIW!0f$$IXO4SIY!s^5=BO4SIZ!s?6FO4SI[!s?6IO4SI\!#XN%]O2SI^O2SI_!'Aa-DrQ!+;82!#6P,!#6b$!#6V/!#6>$!#6\:!#6VK:qQ6CQ!0er,!/VK$Q=aQ!0]&BVp+04j!0]&~!0]&^!'EPN!,K/~!,K/'!$DS4!4;@%SI`O1SIa!$DS+I`!s>%b!y#&!#<KR!%5?N!|n$!s%+!%{+1!-FH&ArQ!'?$8Ic!%PM19t!&~N3!%Ox&@vf4!%x'+O4O4SId!'?$\:5O7SIe!%4{B!0LaD!%n'W|!%lh2I!%qeZ7RQ!0M9/!sdQ!%m+E@|!%m+'a!/zS1SIgO8O8SIh!%77[!%6e0!yl8=d!%i7+4Q1\Q>rf5O2SIiO!%i003!%i01IjQ1Ef!074%f5!':{$Ik!/{2&7g!s@+!&\r'!s`'l!%6u-SIm!s5/!#Br,!%7+4!%6Z/!#Hx-g!#Hx%SInQ2~Q!0N>&!sD,!/{y$f^p+05:p+06^O<SI!%41$!#5u$!/?n~!/?n~!/?ngIU!'9W$Ip!&ax0Ip!&ax3IU!'9W;?QIU!'9W'!s1%!&ax3IVeQ;{QIYQI_!0Jk96!'TG%Iq!$HI'!#nI$Iq!#<y6!#n6~!#n6Uj!#P,~!#P,_!vZq!0Jb~!0Jbz;lQ!0JOa@1!#4x,!#PN1!#pN+m!xr0!$&\~!$&\e!$Lw1!~x58~O2SIr!'Cx0Ir!%H5$!~x1IWO!/Kh4IXO3!#3'1!/Ke'IXO3SIs!#39'Is!#395Y!#39$ZQI^Q!'D9'!#HcS!~hX?:Q!0I3&!/a,FQ?DQ!0E5BWp+04k!/]\~!/]\d!-l2N!#Ho~!#Ho'IaQ!#H@~!#H@8!#Gg3!s+6L!#G^-!s20!/<J6!#HE2!s<4N!sk1!&A=F!#H5D!0AzD!#GG^!0Ad/!#F2$!#F/~!#F/,Q1\f4!2]f$ItQ!#F0,!#Er3!0A{,!#ET0!#EQ[In!0B53!#ED74f!#ED%!ut$!#EA~!#EA~!#EAqAO2SIu!#EA1u!#EA7!'Dj9!#EA$X!#EA+!'Dj5IZ!#9-$[QI]Q!0B&$?Y!#Dp~!#DpW?ZQ!0?V6V!#Du~!#Du~!#Du~!#DuHQ?\Q!0=06Y!#Bt~!#Bts!|E69O2SIv!'LX0Iv!'LX3IU!'LX;!|E%a!|E,!'LX5I[!|E%\!'?,&dQ?e!xd0?fQ!0;]~!0;]LQ?iQ!07C54k!07C~!07Cd!&5rM!#B<~!#B<~!#B<P!#bID!#@sE!&}e+!#^p~!#^p/!#?g%RO2!#?d/!#]gYQ!#\~~!#\~~!#\~xEO2SIw!#>c1w!#>c7!'MK9!#5D$z!#5D+!'MK5I\!'?x0!'?v+!sd$!/tk%!/u@&IXQ!/u@=!/u/-SIxO4SIyeQIyQ!'@XhG!#w?e!+9yD!'@XaIzQ!/u6'!/to'!/tK'!/t+'!/s`'@PQ@SO3SI{O3SI|O3SI}O3SI~O3SJ0!'AFF!+\e$!/l$'J1!'AUx!-@?~!-@?1!#t<4!4~0%SJ2O!/i1,J!4M;$!#7^X!#t&P!s%%!+4N9!/;[-!sA&m!/i%_6Q!'=J%!#SH4!sO3!s63!-_L'!#SJ,!$epZaQ!/hCF!/fUD!'=fD!/dO-!sj:!'sWC!+08,!'7X0!&'Rb!#;[F!s%%!0nx$|f5!&^Y%!&??/Ik!-YP,J3!'U\-!#8L&f6O2f9!/#h-7Q!'7b$8!'Jw,FQQ!&`s$=O!&]],!1+S%J4QJ4!#8~'J4!&]S0J4Q!&]S$7!1`m$!/#TB!#U{Q!&+T,!#tZ<n!$>T&A9Q!/cm+!sC,!/cw-fep+06eO!#Ei$!#>W$!'X%i!#>K@!'Wu~!'Wuq!'56EB!#<$e!,;HEJ!'56<J6eQ!s&'!#>L$IzQ@LQI~!#u[,!/c\>!-[S%!#;3$!/^h'J7!s8'!#KW$!/YH3!v:?J!'69%J8!'691J9eQ!s&'!t{,MQI}!'69FJ1!'69~!'69F!-VZ~!-VZ7!#=G4g!#=G&:O1SJ;!#=J,:!s>%<!#=M~!#=M1!#=Y=!'-U3!'0L'GQ!#=Y4!'1;9GS!'13+!'U',!'13Di!'13+!#?2&F@Q!'0o5!'/t,J=!'/tIGUf:!#>D+SJ>!s5/!&]a3:!#>x&!'/d3!s\/:!s\5zO4SJ?O!'/d<!sZ6wO!/Pw6!sO6uO4O4SJ@!#@TF!/Ne[BA!'%L$JA!sgC!/L+D!-\LD!/ICD!&GQD!/G,D!'S0D!&}B[FzQG`!&|X2JB!#BP-O!&G&~!#BnM!s%/!&|06:!&|0$!#B8&SJCQ1Ef;QBOO2SJD!#CE/Fb!#CE-EQ1\QBLf;O2SJF!#CO-BSQ1|f:!&{c&JG!#X|/9!#qe$JH!sf$Qf<O2SJI!#D74;O2f@!#D7-;!sW$Tf=O!/Do2:!&{@7=!&{@$JJQ1EQGsfE!#DZ-:!#DZ%KQ1\f;!s3&L!#Dd+L!#Dd1K!#Dd%<f:!#DdRSJM!#E#h!&JU:!#E?;76!$:s&JN!-y%%!/EP4!sQ,!/EZ6fmp+01@p+06mO!#ca$!#EZ$!-bx~!-bx~!-bx~!-bxkJ!&x]<JOeQ!s&'!#Bx+NQI|!/DS@QB\QB]!#DZ%!/?_&!s5'!/:C'!tcC!&yF4JPeQ!s&'!t^,OQI{!&yFF!#ZIO!/:@~!/:@~!/:@0J;Q!#D%~!#D%>!#Ao:N!&xO3:Q!#@_7!s+%J>!#Ab%f:Q!&xG%!#@-H!-u5D!#?gE!-u5e!/69D!#?gEl!#?ge!&sJ+!#>|~!#>|hJCQ!#>N2S!#;k,!#>A,!#>/4RO2Q!#=z,!#;W~!#;W7!#;E'!/5H/!#;@3J!#;@32!#;@~!#;@~!#;@~!#;@~J!&qz<JQeQ!s&'!#9`+P!-w:7!/5V0!#Xr'!/08+!tR<J8!&rR1JReQ!s&'!&_X$I!,Co1!&T9+J5!#o:&KQJ0O3SJSO3SJTeQJTQ5oQB}QJSO2Q!&_jd!&_:$!s$%SJUQ!&_3>!&]y$SJV!&V}+IR!&]u_!#^N$!,h?7O2QIxO5O7Q!ur%WdQJW!&]u4JUQJV!tX&Ixp!37v&!tZ\!,EX7SJX!&]u5B!&]u~!&]u5!&]m-!t?+8iO1QCKO3SJY!v[-!s$0SJZQ!&^$WIQ!&^$0!-ak1IWQ!-ak>!-ab2!&^d>P!&^d%WO3O9SJ[QI!&5m&!&^d6!sF$O4SJ!-^R'!&^d2!y,%!ze5JX!yn&SJ]Q!&^d+J\!&^d<JS!&^d5E!#g,e!,=DEJ^!&^d>!u[%J]!&^d:J^QChQJ[O1SJ_!&^d>J!6]0$1!|w$!-`7$!&8],!5&@$JaO!&8`/Q!&Jo-CQJ^QJ[!-@<<E!|B&CQ2MO5SJb!&X]3J^QCq!t{&cO!&D1%J^!s[%Ct!s@&d!&_=OF!wlf!,=GDSJeQ!v~0!va5H!&<@4!v^0DQJe!v^@F!v^&D!&>P2!v[&eQ!vS-e!sy&d!&_hD!t=:G!t=&!6GA8!s=&SJfO4SJgQ!&H2$!&?17!6G'5SJhO!&`e?H!w|f!+#%EJi!w|CJ!{_%j!x#>FQJi!x#@H!vh&!;S8$SJk!x&5i!x&/i!s|&d!&a>>I!v@fF!v@FlQJ_!&a>,!v@+!-^4'K!v@%m!v@>GQJl!v@@I!v@&G!v@&n!v@+!&ao&Jl!v@/l!s|&d!&ao<!&l0;!z}%!-hu%JoO4SJp!z}0!&m70SJqO!&bW9K!wIf!&p5DQJ_!&bW,!wF,=QCw!w:>J!ts&L!tsf!&mmEJr!xO5!&m=,!&bb&Jr!x5/r!tw%!x53!u`3AQ!-hY2!u`0K!u`&M!u`f!+SaDSJs!u`6!-kG+!&bm&Js!u`/s!tw%!u`0!zm<!&jV,!zm'!-g2%JtO4SJu!#6l8D6!#6c2vO!&c`3!vt,L!sW4!vt0N!vt&P!vtfM!vtFw!#3#?P!#3#%!6R`$SJx!v@+!&d,&Jw!w6/!sS&!w61!uU/O!uU&Q!uUf!&mSDSJy!uU5!-k5,!%jw&Jy!u;/y!tw%!u;-!yI=E!yI4!7K\-!yC6B!xj1!#5:2!&lZp!vF%!&lZD!xr@T!xr&!6QW$SJ!}&,!&e-0T!tyfQ!xAF{!wr/!s\$R!wr1!wf/!-jI+=!-`+%!==q&SJ|!48\+!sY;!uV/U!uVfR!uVF}!&e^,J}!u%&!-bx>!&nS,!-ba&!-je$!:rn&!&f'$J|!&f'%!-aNEX!xb&!6Q1$SJ~!t0+!-aN%!6QJ&pB!-aI/!tf1!&m~+!-a/&!7N{'!&gQ$H\!-_V4!t:/!s\&!6R_-H_Q!-_;7!6RC5SK0!&gx,K0!&gx8X!xEfU!|pEDiQJZ!&gx2!&gm&!&gD/!-_A'Q!-_<$!=aa02WQ!=a$$!-_R-!wL$!-_L&K!$s8%!sy$!&h+~!&h+~!&h+E!&gv0!5mv>!&gy$!5m]?!5m40!&g~$y!&g~n9!|`&7!{2$!#9+37!{I-!u<;8JO!5p50!5q}&O!&h5S;!&h5Cz3Z!0DY%zi3{2Hz!v1${!&h5'CO1SK2QDpQ8D!$;@54!$;@%K3!$Qa-K3!$Qa,!$q,~!4cA'!}i$!%2k5!4c>C!-`c[9yQ7b!%CsE\!t-Z:4!30q0!-_A&!#srM!/j36DwQ1Ef3QEPO2Q7!0lD&!5HO$4!5HO%!$MD$!-_@&!1ax$f4!6BFD!#rg0!0$P+!4b?$1!6?J+6GO1O1SK4O2!&L~$K4fCfRfUp+04>!%/S/!%^T~!%^T-2SK5!-_h-!+OT%8!$p|&Q!-_\$SK6Q!&q+16!#9W%8!#9W_!v9+!>2J$K7!#>~BK8O3SK9!&q4b!5mK-D{O4SK!5oR/Q9;Q9=Q4Ug04F:Q5O!&;4$2SK;!-_+,K<Q!-_++K=O3SK>O3SK?O3SK@O3SKAO3SKBO3SKCO3SKD!&LT+6!vI$!&q:+G!#3l5!+Qp&KEO1SKF!#3o,E!s>%G!%Ck~!%CkcaO!$}t~!$}t]SKHQKFQKG!&q:+KI!s8&!vo/!&Xyj!-bR'!{T+D!{T%JO2SKK!%I?$KL!xN&KK!-bZ7!sb+F!sb%MO2SKN!sb&O!#4O0SKP!%#ZM!&rc?<p+04D!-W^~!-W^Y!wu%!5P6'KQ!&Uf@7Q!$X}19!#4fh6!wT%R!#4fCS!&r}NKS!&r}/KTO!&H566QK8!&r}/K9Q95QKC!&r}/K8!&r},KUQKU!&f%/!sk%5O4eSKV!sn-:QKB!&rzK8!&rzP!#5S$!&rz7;!&rz5!xY&!xh'!&rz@!}}5!#5nv!&rzrPO!5=r~!5=r~!5=r&KW!}5JKSQ8~!#?@$2!&Pr?KS!%2+$KX!&Pu9!zy%:!{f1<QKA!xs~!xs/!#;cL!&rz3XO!5:h~!5:h^KY!&TL/K8!$G9$KU!&TL1!wC%<!wC1?QK@f>!sd1>!sd&!sb4?!sb1BQK?!#AV,!~?,!&r}'3!xF~!xFY!&6b9!&:W~!&:W_SKZ!vb&!56<'K[!#A0}KLQ!#?qO!&s=Dh!#?v~!#?vd!5&c'K\!#?vKKS!&sR>!#>:?B!#>:3>Q!#=\-K:QK=!#<f,!$S2%K7QK7f<!#<Y%K7Q2!&nI&KR!&nB,!||~!||X!&nB&!#B['!7B:$K]!&nJ~!&nJbK7!-iC'!s1$!&n</K7O2SK^Q1|!sN'SK_!#W+$!s<,RO2SK`!&n#$K^QK_!s+$`Q:^!s/$^!&n#%K^!&n#D!xg$!&mq%K7!-hj2!x^q!-hjup!%irZ!&;3<7bO7SKa!#]fNc!#\|I!&;Z/1|f0!#\9%SKbQ9hQ!/=+,!#\Q7!%jT-!#\61Q!{^%cO2SKdQKcf\f_!/Ra%!#Do~!#Dor!#5uEKX!'#g4!#DV5!&nJ=6QK8QK!#DS0!#ZW+!&nJ1K8QK;!#@|;K<!&nJ+K9!&nJ6!&m?+!sW$!&nB'KDO3O4SKeeSKfQKe!&nE27QKS!&nE'K!#]V&K:Q!4aQ%Kg!&nE07QKSQKgO4SKheSKiQKhQ!&nH1:!&nH$Kj!&nH7:!&nH$Kk!&nH-Kl!sM5<!zo$m!&nH$Kn!sG65O2SKo!&nH$Kp!&83$KqO2SKr!&nH$2Q;{QKlQKrp+061!s4$nQKqp+060!s4$p!&nH$5o!4`V-Ks!t;,Kj!#u'/:!#Tjh7O1!#zODKt!&nP5!vV$!yG$t!&nP5Km!sD,!&nP4Ko!sD-!&nP5KueQKueQ<@QKt!w&&CO3SKveSKwQKvQ!&nSF!u[+8!#32$xO2SKyQ1|QKxQ1HQ<FO1SKzO2SK{O2SK|!x#&}O2SK~O2SL0!&n\1!#b{1!>b&$2SL1O1SL2!#b{+L!s>&3!#b{~!#b{cd!#Hq~!#Hq^QL2Q!vZ~!vZU!&nx4!vZ~!vZaO4SL!&n{&L0Q!&n{'!vq~!vqY!&n{4h!zN~!zN~!zN~!zN<!&n{4!&vI~!&vIaSL5!zF$PQK~Q!&n~'!vr~!vrX!&n~8I!zR~!zR~!zR~!zR<!&n~7I!zU~!zUd6!zU$RQK}Q!&o%'!zU~!zUa!#_E0P!zV~!zV~!zV~!zV<!&o%8P!zW~!zWd7Q;{QK|!%vW%KyQK{fF!vx~!vxX!#W0[!#Vi,!'EhE!/-<$Kz!/-<XKbQ1|f1!sf$!#VU7!#V;%!x|~!x|b!&k:E;!#Or_Kx!#OfBL8!&k3$L9O2Q1|QL9!&ih9L8!&k3$L:!sO&:!sO>7O2SL;!sO&;!&k39L8!&k3$L<!sO&<!sx=C2O2SL=!sO&=!yJ%!&k31L>eQL>eQ<xQL8Q2!&k3WKzO4SL?!&k30L@O2SLAeSLBQLA!&k6/<!#TYh9!#TYE!&k;$LCeSLDQLCQ!&k>-;!t]&=!t]i:!#V8FLE!&kC$LFQ!&j1-;QLE!&kC51nO3SLG!&kC$LHO4SLI!s^5=BO4SLJ!s?6FO4SLK!#Tt$LLO2SLM!&j}-!#To4:!#To&NO1SL!,c^,L!,c^$LP!#6m0!#6g,!#6y$!#6m/!#6U$!#6s:!#f}N!&kTZRp+04f!4IX~!4IX_LQ!/2%V!z0+!0uh$LR!,j]&LS!,oG2!sQ+B!sQ%TO2SLUQ!,oO-L!,H'$!,oO$!s3+!$LW&SLVQ=n!s>'SLW!,oO8!t6+C!yW'X!sW&!6K]%LY!t#&!s}'ZQ=qQ!sL+[!,oT2!$:`&L\O2Q1yQL\Q!,oB/L]Q=u!sL,^!,oB5!tb+E!ur%_O2SL`!$EX+!sp'aQ=xQ!s?&SLb!sp,KOQKN!sN,cQ1]Q!$;d&LdQ!$FZ-K4!wJ+eQ!+~G~!+~G5!}|5!8$&%SLfO1SLg!}|-!<@A$Lh!}|&!#A_R!&pQ\GQ!%{J:F@Q!4A;8Li!%HE1!/0V,!%ae65!3jx$!-or-Lj!7u81!sR'2!-pF3O!-pC~!-pC,!//oD!//%[BmO6SL!%HsC!,f4Ff!'c{&L!%H~D!/-l+>m!%HXj!%H:I!-RG0f4!-p/2QQFUQ1Ef=QFTO2Q!/'U&!s+J!%GsA!%GU32~!-or,!#4+'k!#4+$mp,1S!-ou-fyp+05>!%z@v!-SC~!-SC~!-SCPL!0&t$SLn!&:I0Ln!&:I3LE!&pI;;QLE!&pI'!s1%!&:I3LFeQ;{QLIQLMQ!4<6?!1R\$|O2SLoO!&pR0LoQLOQ!#Aw2!#oh~!#ohUf!#Y<~!#Y<`!vZp!&pR~!&pRz!2]=$!4;{c!za+!#UT7!#r/+i!xy0!$+k~!$+ke!$JV1Lp!#3358~O2SLq!&p\0Lq!v/,!#33+LG!&p\5LHO3SLr!#3A1!&p_'!sE%s!#3O'L!&p_5LI!#3O$JQLLQ!&p_'!{A6!#Mn@!~uX!&p_u!y>$g!3O=~!3O=eLt!&/RMLSQLVQLWQLZQL[QL]QL^QLaQLbQLcQ!#Ik$!#IX~!#IX8LgQ!#I%~!#I%;!#HP3!s+59t!8?>2!/:#:Ljf5Q!/9S~!/9S0!/8Zf!#GrD!#GEEa!#GE~!#GENQIt!#GF=c!#GF~!#GF$!/8:/L!=2c+!#G<34j!#G<~!#G<~!#G<~!#G<LAO2SL!&rD1Lu!#G<7!&rD9!#G<$X!#G<+!&rD5L!3gY$LK!&h}&;Q?Y!#Fb~!#FbW!&rD9R!#Fg~!#Fg~!#Fg~!#FgH!&rD:U!#D_~!#D_rSLv!|H79O2SLw!&rG0Lw!&rG3LE!&rG;!|H%a!|H,!&rG5LK!&d%-!&d#+!sb$!&d#1LHQ!&d#4!&cv+SLxO4SLyeSLzQL!&cwjC!#oxh@!#oxE!&c|aL{!&c|A@SO3SL|O3SL}O3SL~!&c`F!#e%4;!#e%%M0O1SM!%6^,M0!s>%2!&d7+M3!-~f~!#iO,IO1O1SM!#hJ&!#lk;J!sN%5O2SM6!#lk/M6!{=&Q5`!s3,!#>b'=n!s;'!#leA!8~z%SM!/th%M8!#le$M8!sy&!sw'qQ!sI&!-]58!sw+L!u%%9O2SM!-^c%M;!}I%M;Q!/#Z2!sI&!#ls>M!sw%<O2SM!-^b$Q!/#b0!s<'!-]94K]O2SM!-_U$QM>!s[+1]Q!s<'!sU/!tA+!8{0%!sH+!,lL~!,lL8!{-5c!wo'?O1SM@!{--!0K}$MA!#m1~!#m1:!#F+$!/#PF!-~H23!2zY8!sU-NO4f7Q!/#E'!-~dF!&g]D!-}~D!-},D!-|fD!-{mD!-{Q~5BO2SMB!'_y1!t>C!#mtEMB!'^y&!sr'!-{/~!-{/,!z>B{Q!-z\-J3Q!-zR,!-zH-7!-zH-G!s%$BSQ!-y,~!-y,4f0QG2QG3Q!-xO&!#3}'74O1!#ZF$!-xT71CO!#B=$!#C,$!&6Ti!,oX-!#MrGF!s+$G!s+$H!s+$!&6`~!&6`~!&6`I!#B7$>!#B7h;!#B7ESMC!&j3;MDeQ!s&'!#D`$L{Q@LQL}!&j3PM1QM2!&j3'!s5'!#Ho$!3DR4ME!v??MC!%193O2SMFeQ!s&'!tx,MQL|!&j0FM3!-yC~!-yCN!x%+P!#>S-!#C71KcO2SMG!#C$0G!#C$-G!#C$6G!#C$F!97j%SM!-vI%MI!#C$%I!#C$4H!#C$F!96j%SMJ!sw&K!#B}%K!#B}4J!#B}CT!st'L!#Bz7L!#Bz:!sg+U!sg'M!#C-%M!#C-/M!#C-=V!#C-~!#C-G!-0T$!#C44k!uK'N!%Zq-M!9DP$!#C-~!#C->!s%/!-Ko9!-tz4N!-tz1!-te?;Q!-tP5G[f;!2ex$!-Kg+!#COB!-rXD!-2<f!-ofD!-2<D!-mnD!-H^D!-l0D!-GhD!#j3D!&l,D>!'Cy+!32N4!#Cgp!-3nI!{7M!32B,!-hl+!-H;2JE!-H#,!-44/JH!-4,/!-gJ,;Q!-g9,GxQJJ!&jW+Gy!~;%f?O2Q!-e^H!s+J!&T~_!-5-6f0!-Hm+!-dz-!#ET'<!#@%$!#lI&!-e#?Fp+01KOJ!xh$!#C\$!-5z~!-5z~!-5z~!-5z~!-5zKMC!&j:;MOeQ!s&'!#C&+N!&Ux-!#FH+!&j:4!#Dd$!&j:'!s5&!2}W+MP!tfC!&j=4MQeQ!s&'!&V<$L{!%0&+!&Ke+MC!#a`&KQL~O3SMRO3SMSeSMTQMS!&V;%MRO2SMUQ!&V>@C5O3SMVQ!&Uj?!-4l$MW!&N'+L@!&Uj_7j!#I~4O2SMXQL!&Uf$!uH%YdQMY!&Uf4MVQMW!tT&Lxp+06@!#Kbb=!#Kb8SMZ!&Uk5>!&Uk~!&Uk5!2EJ3JYO3SM[!vZ-!s$-SM\Q!&U`WL?!&U`/SM]Q!&Uc1LGQ!&Uc5!&UZ0SM^!&U[>!%m;$QCUO3SM_O9SM`QKg!{?&!&U^6!sF$O4SMaO!&U^9!x}%!zY5MZO2SMb!yi$SMcQ!&Ua+Ma!&Ua<MR!&Ua5A!#R`h>!#R`Gd!&Uf+SMe!&Ui4!uf%Mc!&Ui:MdQChQM`O1SMf!&Ui>MfO!&Ui'MgQ!%~91C!%~9$SM!8V{-!&?&0?QMdQM`!&7y<A!|@&?!&$[2!%7^$MdQCq!tx&i!&49&Md!sX%Ct!s@&j!&UfOB!wqi?!wqHkQ!w$0MgQ!8me0!vL0@QMk!vL5!8oV/!v5&kQ!v,-k!sb&j!&U@[C!wL&!9w`8!s=&SMl!$&v$!1o8:!9wG5SMmO!&U=?!1+^`L!%lzCMn!wG4!u+2!?%q%SMo!w^<BQMn!{+@D!&g3,!{+7n!wu/n!sy&j!&U3>!&b9`LT!v6DpQMf!&U+,!v6+D5QJaO3SMq!v,<CQMp!v,5!&`\,!&Ta&Mp!un/p!sb&j!&Ta<!&\5$C}Q!&[d3!v7+!'bS`KJ!v7DrQMf!&Su,!v7,=QJjO3SMs!v7<F!tr&!&]R`L_!trDt!wE6!&\B+!&Sq&Mt!wE/t!tp%!wE3!u\3AQJmO3SMu!u\<!#;9&!&\n`KM!u\Dv!u\6!&[^+!&Sm&Mv!u\/v!tp%!u\0!yy1p!yy'!&Zt2!u}0LQC!u}$w!u}<!&YUhM4!u}Dx!u}5!&YN,!&R\&Mx!u}/x!tp%!u}11!&Y%sM5!u4Dy!u46!&Nv+!&RU&My!u4/y!tp%!u4-!x11u!x1'!&X,2!uU+M!uU&!-Fj`M9!uUDz!zb6!&WA+!&QM0!&Y?`M<!t[D{!vc/!&W?$!vc1!&M%-!&Vz+!&QF&!2CK%M|O4SM}!&QI8!s\/!uR/!&Y<`K]!uRD~!&QB,M~!t}&!&QB/SN0!uZ3!-FA+!&QE&!2C%%N1!&QH0M}!&QHA!&Vj,!&Q-%!&W'%N2!&Q1A!&Z6+?!&Z6/SN3!&Q4'DK!&Q45!t@-!s_&!tA'!%1W%!21L:!:&^5SN5O!21L+N5!&Q78!&Y-`Kc!x3CN6QDiQM\!22@-QDjQ!22-&D!#]Q$!21N$!&PK~!&PK~!&PKRi3|3Hsx!s3$|i3}3Hn!&LP$}!&O[Jp+064f0O6!tu&!s51!uL+0!uL9!{f$1!%^p%p!9T5$!9Xc/o!9Xc&!sK/1!sK160!sK$Q!9PG3xO!9K_$:Q7xQ1!9PB0SO3Q!9LH&!tZ$!9LB0SO!9LB'SQ!9LBK!s-$!~o%!9LB$!9Kf4Q8;Q8=Q!9Je'!9JWK!s-$!9JW%!9J@?!9O{9O1O3Q!9I#38CQ8GQ8I!&I+=!2Ct+N7O3SN8!-:0o!&G>'N9O3SN:O3SN;O3SN<O3SN=O3SN>O3SN?O3SN@!&G>>KHQ!&B|~!$NiA!&AS?9p+04A!,tr~!,trG!&A2V!xl-A!&@$NNA!&@$/NBO!%qk8N7!&@$/N8Q95QN?!&@$/N7!&@$,NCQNCO3eSND!sn35O4eSNE!sq-:QN>Q!&9hKNA!&9hIN!3/C%NF!%t;;N7!&9h/N8Q9<QN=Q!&651N7!#k1$NC!%t73N7!&65/N8Q9?QN<!&65-N7!&65$!v/$!sb3?!sb1BQN;!&65CZQ!&2E~!|QB!&23De!|V~!|VO!&1jLNA!&1j>!{|@B!{|4:Q!{C0CQN9!&1j4!,~>$0!,~>/!&3z%!uN%!,~><!sM&!,~>M!u`'NF!%}U4!uS@C!uS1!#8W'Q!~45D!%|{+N8!%|{BN7!#9R&2QN@O3O4SNGeQNG!%|x4NAO3Q;v!%|_2NAQ;vO4SNHeQNHQ!%z<@!#5t,I!%y5>NI!%y5>NI!%y5>NI!%y57NJeQNJeQ<@QNIp!%y5+NKeQNKQ!%y2$<UQ!%p7'<TQ!%hr'<SQ!%aO'62QL7!7$29!%T,/!uc-L!%S2$N!,>E%NM!%Qg9NL!%S2$N!,>E%NN!sO>7O2SN!,>E%NO!%S29NL!%S2$N!4Z:%NP!,>n4SNQeQNQeQ<xQNLQ=0O2SNReQNR!%Qi2!2`T+<~O2SNSeQNS!%P_:!uv-T!%OX$NUQ!%N_0NTQLHO4SNV!s?5=BO4SNW!s?6FO4SNX!%O9$NYO2SNZ!%O9-!%JpP!,7I~!,7I=!$@Z&N[O1SN\!$;`+N!0<9$N]!$;c|Q>oQ!6UN&!6UD46!6&u~!6&u~!6&utNT!%<M$N^!$t70N^!$t73NT!%<M=NT!%<M'!s1%!$jm3NUeQ;{QNVQNZQ!%1q4N!1u;$SN_!%1q0N_!%1q3NT!%1q/!%1c0NTQ!%1U&!s1%!tW5!,/I$NWQNY!%1U,t!+w;~!+w;WN\Q!|2~SQ?TQ!64-Ab!|7~!|7~!|7{AO2SN`!|72`!|78!$}H;NT!$}H'!s1%!z^5W!z^%XQ62Q!$uW4NT!#K0%a!$uW0Na!$uW3NT!$uW=NT!$uW'!s1%!tW5X!$uW:NTQLxO4SNbeQNb!$t}c:D!$sfaNc!$8i$!$s<F!$rVz!+Wg~!+WgC!:[M%SNd!$Q9-NdO1O2Q!50,<pB!+KQ~!+KQ~!+KQ:>!#Bs/e!$_B;NfeQ!s&'!z}%Nc!$_B%!$^?@Ne!$^?6NgeQ!s&'!su,!$^?~!$^?p!+'o~!+'o7M@Q!$ts[!#:n:BHQBX!416'!4U]Hf{!0d]r!s\$!$j{~!$j{~!$j{~QNe!$Kc;NheQ!s&'!|N,NQ@SQ!$Jw@Ne!$Jw6NieQ!s&'!$Jw$Nc!$Jw6Ne!$HG$NjeQNjQ!$J[CHBO3SNkQ!$J[>!3hB$SNlQC<Q1R!3gD%C=!$Bu$NmO7SNn!tE&odQNo!$If4NkQNl!s_&!$If&!3g}/R!#lk%>!/VK~!/VK9zO1Q!$HY;Np!#{L&QC2QCQQ!$GC0CVO9SNqQ;v!wG&!$G#6!sF$O4SNrO!$G#9!v>%Nm!#mB'8QNr!$F`&!32$+7x!y>$RO1SNs!-R4&RO!3R21x!320'NsO!320/Nt!$GSK!#9j,u!'u4/Nn!$F28NuQChQNqO1SNv!$F2>NvO!$F2'NwQ!$Es?NuQNq!$Es?!s-$!$Es$SNx!$=p3NuQCq!td&y!$$m&Nup!$Ev&!s@%z!$EvJbQ!uR0Nw!$D\@8b!u5@B!u5&!:5N%N{!u548bQ!u,,8b!sS%!t}:!$DvI!vW&2MO5QMlO4SN|Q1!#ve1z!#t\$}Q!$DL<<;!v%4!$C#?<;!v%@D!tg&!$C#$SN~!v%4<;!v%-!8=j$B!v%5!tl'rQNv!$At,NwQ!$Af?<r!tl@E!tl&!'{^%O0!tl+!$B$&<r!tl/r!sS%!tl2!wgGG!t8&!'wy%JfO4!ArP%N!$BS8=6QNv!$AE,NwQ!$A7?A<!u`@H!tN&!'u_%O2!u`+!$@C&A<!u`-A<!sS%!u`3!tZ,!$@5G!#3s+O3!tm@I!tm&!'t4%O4!tm+!$?T&O3!tm-O3!sS%!tm0!wMGK!t6&!;B^%JoO4!;~V%N!$@#8NwQ!$?q?Cv!uN@L!t>&!3\N%O6!uN+!$>}&Cv!uN-!3\N&!uN1!$>}0@I!t@@M!t@&!3\N%O7!t@+!$>1&@I!t@-@I!sS%!t@-!vfGO!t4&!<<q%JtO4S!B$4$N!$>\@D4!u4@P!s~&!'n'%O!$;<+!$=h3!yr-:!y1/:!sf%!uG0!t;9Q!t;&!$<m%O;QM|O4SO<!3J6'O=!sb0O;!t]+!$<s&D<!3I{-<p!$;e5!tO=!#AS&!$;b$QN1O4SO>!$;e-O<!'f/LT!st&!$:K%O?Q!$;i5SO@!sf;S!sf&!<;q%N3O4SOAQ!3G~EU!s`&!B%}%DGO4SOB!x|&!/ZC-!$<[4O?QN4O4SOCQ!#:K'!$;c$!#:K%ODQ!$<1+!s3$!$<1;!#ow+DiQNp!$;3+!st&!/N?+!t,'2SOEO6QOD!v~&!sO'!/NI,!tX+!vg%QOE!/NN%pB213QQOD!$;x~!$;x~!$;xT!s+$!'a<-K2QK5QK6Q!&x?$!&wJ$!&qv$!&GL$!&E{$!%Ua$!$oh$!#L$:!$gQ+R!$gQ%!$n11OFdQOF!$n1H!$m2/!#KI~!#KIB!+Rv%!#KN=OG!#KN+3QM]!#KN1M_O9SOH!$kO@!sF$O4SOIO!$kOC!v|+!$kD%OJ!#Kb,OI!#Kb%!#Jo8!$ii<OJ!$ii@OHO1SOK!#J]>OK!#J]+OLQ!$iRBOH!#6V1!#JC5!$i;$!tJ%M!#7K&!$i;,!s@%N!#JCIMkQ!u80OL!$gyC!ts5!#J%4MkQ!tk-!$gy%!tc:!ta0!#IV5!z,'SOOO3SOP!#I^=Mn!uD4!$e_B!uD5!#ID4Mn!uD/!$eH%!uD4!tR'pQOK!#ID,OLQ!$d+B!tR4!#I&5Mp!tR/!$d+%!tR2!vh0!#HW$OP!#HW7MrQOK!#HW,OL!#HW@Mt!ts6!#H=4Mt!ts/!$aZ%!ts3!t@,!#H=>Mv!t@6!#Gh4Mv!t@/!$`>%!t@0!v315!v3'!#G=5OL!#G=@Mx!ta6!#F{4Mx!ta/x!sb%!ta1!#F{0My!s~6!#Fa4My!s~/!$]l%!s~-!u_18!u_'!#F6=Mz!tG6!#Et4M{!tG/!$[P%!tG/!#E$4N0O4Q!#C|9O@Q!#B`1!#B5$OP!#B55!#Ay1!~a%Q!#At-Q!#At5!$Uq$OG!#Ad+OO!#A_+OOO2SORO6QOQ!#AZ%OO!#AU-OO!#AP+R!#AP1Q!#AP~!#AP~!#APY|p!$V<~!$V<5!u\-2!s/$!s'$!#N~E5np+060p+05!B-}5!s=,!$Sp4!;NH$op+05!B/-;!t&$!+#DC~2C!w3%!y#%z!s2%i403ZS8pB2140i413ZS1!s3$1i423Hav!s3$2i434Wao!sg$43i443HolpB0144i453Hao!s3$5!xV+!vd:i464Eout!sT$6!sTE73_H!u;$47!yY7!sS183_H1!sS$8!sSE93_H!s3$49!sSE:2_H!sR$:!sR?2!sR$;3AM7!sS$;i4<3AM!yw$4<!ucE=3AM5!sS$=!sSE>3AM4!sS$>!sSE?3AM3!sS$?!ucE@3AM!w:%@!sSEA3AM!w:%A!sSEB3AM!w:%B!#3=>!#4c'!+6a$xi4C3A0!zU%Ci4D3Wao!s3$Di4E4Wlbs!s4$Ei4F3Ww!s3%Fi4G3U!{?&Gi4H4L10!vN%Hi4I4L13!w^%I!#4oBi4J4L11!v0%J!sTEK4L12!u\%K!sTEL4L17!tX%L!v_EM3L8!t%%M!t%EN3L4!sS%N!sSEO3L3!uY%O!sSEP3L9!u&%P!sSEQ3L88!sS$Q!sSER4L20!sT%R!sTES2L!uW%S!vYET2L!s~%T!s~EU4L2!s4%4!3trD4V3L2!yp%!3trD4W3L5!vY%!#<$Ci4X3L1!sS%X!sSEY3L4!uX%Y!sSEZ3L7!x]%Z!sSE[4L16!t%%[!sTE\4L!%Tu%4\!sTE]4L18!v\%]!sTE^4L2!ze&^!sTE_4L2!w`&_!sTE`4L2!|>&`!sTEa4L2!w5&a!sTEb4L2!xe&b!sTEc3L6!u,%c!{>?!#9e$d2G!v/%di4e2G!#72$e!s^+!#8a521!va&7i4f3SST!s3$f!t9?!tf%g3SPB!sS$g!sSC!sL$8!sLH9!sLH:!tmEh3SSS!sS$h!sSEi3RTC!sS$i!w&C!#CfE2[p!A+6&!<pQ82!<pQ?2\p+02!<pQ>2!<pQAe!x?'j2A!y~%j!xq?!uz%k2A!#?U$k!sRC!x=20!x=~!x=+l2A!{3%l!sREm2A!}p%m!|l?!x;K>!,3H&2!02p82<!x;@?p+02;!x;?!02PASOSeQOSei4n3HHIpB214ni4o3Hfl!s3$oi4p3HKF!s3$pi4q3HIN!uv$qi4r4HOU!~2%r!xrEs5Hstrm!sU$s!w/Et3H!~a&t!sSEu3HHD!sS$u!sSEv3HPV!sS$v!sSEw2HW!sR$w!sREx2H!~t%x!sREy3Hsp!sS$y!~tCi4z2H!#3H$zi4{4HGR!vd%{i4|2MF!s2$|!tAE}3_H!}h%}!sSE~3_H!}i%~!sSD503_H4pB0150!sSC!y>D513_H3!ss$1!sSC!tn$7!syE22Zs!sx$2!sxH!#9D~!#9D/!#KE$0151i532MP!s2$3!w6E42M!z#$54!tRH7!sLH!#<2~!#<24553Hsc!u;$!#Ty'!#6H:i564El!:gZ$56i573Eh!s3%!xjF83Ew!sS%!#9L=i593HS!z4%9i5:3HRZ!s3$:!t/E;2HB!sR$;!u>+0!u>;<3Hwr!sS$<i5=4Hpdb!s4$=i5>2P2!s2$>i5?2P8!s2$?i5@3P1!s3%@i5A2P9!s2$Ai5B4HSPL!s4$Bi5C3HA!~h$5Ci5D3HDI!s3$Di5E2Hk!s2$Ei5F1X!s1$!sP$2[i5G2m1!s8$Gi5H4reg!vI%H!sF$!yz$2To").
Qed.

End Walk.
End FXG.
