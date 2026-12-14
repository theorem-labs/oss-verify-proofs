(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the distance test (f + 0x3b0), made by                       from the ASan text D6A/DFsA6a_5.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes (both-patched.dis l.108004-      , l.108408-      ): the cut points (to the dispatch f + 0x3e4; the call's return address is f + 0xa10); the registers (the both IREGSL; across the call s4 / s11 take t3 / t2: the both FRETL); &w_size comes from the cell SP + 40 and S from SP + 152. No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_5 () := KReplay.lz_vm "#%I[C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!t#w6IREGSL!{425Logic2eq00C8!{+[PropExec4getrK!|`D!}u>1Z!}n/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!wH83and00!s^<2le!vS@1!s`>tC!#4Mw;ds_strstar!t0z9ds_w_size!xB_7BitsLib2BR!|en6Segs6a8s6a_segs!#6}xF!y}>mul!w=y>ds_lit_buf!wB$!uPxRZ!yJ~indow!t-y7ds_prev!t+}head!t+}strm!t+y<ds_hash!}g$!#9\9x00I!~%[4LibA5ExecF7mstepsF!#:Rgmkst!~wu7s6a_romC>!t$l!#=`&53FXG4Walk8dist_pcL!#Ey;4bool00!tT~!tT'goLK!tTA1!#@dwCREGS!tIC2!#97^9!#>S$Tac6reg_in!t;=list!#@O3!sF31!#:lf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#3rk9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#FO7notK!#S@B2!vDf5cell!xyi8p!#>z%!u/<3na!~??!sE$1!{Zl6ZIface7arr_len!s~xge!#3Kh6p!#AN$!srjhea!{_aZ!#53&z!#53q6p!#A{$!tkg9zsl_inpu!#?hn<DeflBlkApi6a:zsl_outA!#WTo!#I?+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#Nu<sub!tDx<region_facts!z[h6zp_out!uA<6of_natC!#83;length!#K4x:cs_out_!#NI{<cs_avail!#BEc!vn'5zp_in!t|y8cs!#3Ns!yr,5dsh_K!t%x9dsh_flush!#e~x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#E'd!|-'8z!#Ey&!#P6mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#L975proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#skA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T|e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#HB;4lxor!#xX?3!xRn7TrApi6a6ubt_S8!#E2xUBT_!#u=<6modulo!#@9_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_ao!w?x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;e2Peano2lt!siB5mkrelI!#^t?!$%234Znat5Nat2Z6inj_lt!$+G72eq!$%44!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!{+;>pow_po!tX'!#ut7!$-`$!$+1<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$:c=!#o:$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#fH_:FillWinMem5apar!#\_,5Lists7ListDef3nth!xK=prod00!#7Dd!#aw%_free:zr_!#TW%K!tGA!#{Bn4DS6a=ds6a!$6>+!t+r;!t+$!$6:%!#Dbm!#}L'HREGSL!#4P;8eqb_spec!x><7reflect!#5==3eqb!#b{;4and!sD>negb!t#=leb!#qBr6wrap3!#s`,!{B16Forall02I!#H1^!$$W$8sidecon!{u_!st/c_deno!#dR_!$&A+3mkE!w]<3app!t5i6NoVa!#y+`!ss,2F0!usjF0'K!xOo1K!$S^?5Instr;branch_!sX&!#7Q^!$F}+4expr02!stp!$/__!$Hi-ed!|vC1!|$f9scs!|%o=!tj%_of_rev!#G373a!x1t3!stp:!v%i7pins_okI!tjo!#FB@2!#E|E8!sJF5!#CxH3!#DjD!t`G!smF!sIF7!sIE4!}Rkvv!y9i8vb_go!#82k8f!suqrg!su%!#=fe6!#EY$!#=d]!$GA,6acc_in!u\_7!te%F7accs_ok!srg8run_accs!#Edv5dfsCA!xGi;entry!$eI$!uog<symexF!#NP$!#>Ze9sym!$g7%1!z:gs!uf$!$NU]!ti8!#Eof3run!$ii=N00!#lV@;bv_unsigned!sPA5bv_eq!#sA78eq_ind_r!uGf7reg!|^c!w}+_reg!#4zi7chang!$E>`!st-sr_pi!$Hj`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#E2d!vF+_log!#e49x01!{@86!{@%!#cQ75False00!s_89!sC$_!#[\a!yG,:!$S[$_sub!#\t'!#T`%:!s,%_dec;Z_lt_le_d!#VS36Specif7sum!$X<%!#dg;add_0_r!t634Zdiv?!#g7$same_full!sK8AZplus!sO$idemp_r!t;<9!st$mallK!#_o?!#e~/2!#E4C5Psatz06!sOK2!tLN1!#Gh?3!#u+=an!#ra<4ones!vE=land_!sI@8le!#\<A8BoolSpec!#I{7!#Hm51!#TUo5!#TUS2!sXT6!#O-o;!stp<!stp4!#v,n!#}'$Sym6sh0_rd!#N2E6!$i38or!$h=f3rdn!$XeC1!%/u:?!s<26BvBase=bytes_le_to_Z!#7=h=symex_read_le!#xoA9and_morph!sOB6eq_if!$[x88!#zC$fl!sjCmkapp2!sLB3in!#{`68ZifyInst7Inj_Z_Z!#{AD!#c;a!{F-6szwrap!#Lrv:mod64_negS!#UCD6!#j9<o!uca6SymAux>!u_%32!#;G$!#E0i!#Sz%!#7ae!#Sy&!%%m<7div_mo!#:t<=mod_pos_boun!sMBneg!sM25!zK%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#=nM3!#>kJ4!yR>3Pol!#{6E!sp&5!sOK7!#78E!#]VE5!#N_fflat_ok!#n~<sn!#KUgsok!t5@fs!#J5\!#[R,<rng_acc_litZ!$xQ~k4FRsd!t0~lk3FRf!v2g3rng!tw~!tw$s!#ySr9!#6K%!#Rk`!#:#,<!#7F$!#7D%!#XG:tra!#Tvg6sr_get".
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

Definition dist_goL (X : deflate_state) (hh : Z) : bool :=
  negb (hh =? 0) && (wrap32 (ds_strstart X - hh) <=? ds_w_size X - 262).

Definition dist_pcL (X : deflate_state) (hh : Z) : word :=
  if dist_goL X hh then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x3e4)) : word).

(* the both IREGSL, hash_head (a1, var 38) and strstart's shadow byte address (a3) as pins: S = var 32, SP = var 33 *)
Definition DPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3);
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

(* vars: 36 strstart, 37 w_size *)
(*       , the both image (EVENTS-<11-15 pc>        /        ): strstart's shadow byte, &w_size (the cell SP + 40), w_size's
   shadow byte, strstart, w_size, and on the way to the call S (the cell SP + 152); the other way reads the first five *)
Definition DRDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 80)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat)].

(* to the dispatch: no store, IREGSL kept *)
Local Ltac skip_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [intros Hgo; cbn in Hgo; discriminate Hgo|];
    split; [intros _; unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

(* to the call: a0 = S, ra = f + 0xa10, the callee-saved registers (the both FRETL), a1 = hash_head *)
Local Ltac call_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [intros _; split; [unfold DFsA6a_1.CREGSL, DFsA6a_1.FRETL; repeat split; reg1 HR Hfr | reg1 HR Hfr]|];
    split; [intros Hgo; cbn in Hgo; discriminate Hgo | fr_weak Hfr]
  end.

Lemma dist_blkL : forall regs m1 m X hh,
  DI m1 m X -> AF m -> SPLL m -> IREGSL regs -> getr regs 11 = zw hh ->
  getr regs 13 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= hh < 65536 -> 0 <= ds_strstart X < 2 ^ 31 -> 262 <= ds_w_size X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x3b0)) : word) m s6a_rom)
           (mkst R (dist_pcL X hh) m s6a_rom)
    /\ (dist_goL X hh = true -> CREGSL R /\ getr R 11 = zw hh)
    /\ (dist_goL X hh = false -> IREGSL R)
    /\ (forall r : reg, reg_in r [1; 10; 12; 14; 20; 27]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_5 ()) [] "#;^Fp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007JS1Eg008lS1Ff3f2f1O<g00:KS1G!s]:Q1EQ1Ff3O8g00;fS1H!sO%5flush!sI$f4O4g00=?S1I!sC%2spf7O3g00>ZS1J!uU%?4S1Kf8g00@;S1LQ!v_$@^S1MQ11Q!vr%NO1S1Og00A<S1Pg00AXS1QQ15Q1OO2dO3O2g00B;S1Rf4O1O3Q!t+$Q1Kf9Q!sz$Q!su&2!s+$!wJ&SO1S1TO1S1UQ1PQ!sx&U!sx&Q1Rg00CES1Vg00CbS1WQ1Vp,1S!ss$2!ss'!s|%!tv$XO1S1YO1!s$%S1ZO2S1[g00D?S1\!s]'!tL&]!tb'!s6&^O2S1_O2S1`!t/-!s%J1!s%O!t?&aO1S1bO1S1cO1S1d!u-'!s$/S1e!s=7!sE,f!s,%gO2S1hO1S1i!xO$D\S1jg00E7S1kg00ESS1lf6O2S1mg00F1S1nf6!u^F!{z$o!t3%p!tE,q!s,%rO1S1sO1S1tO2O2Q1jQ1kQ1lg00FMS1uf8O1O2Q1nQ!s2%Q1\Q!w?&!uj$vO2S1w!sa/M!vm-:!t<'xO1S1yg00GoS1zf9!s{+!s2$Q!sh%f8Q!}$H!|I&<f;f:O<Q!vE$IOS1{g00JVS1|!v4:1!s/-!s%52Q!{5%}O1S1~!wl220O!x%521!wE=1Q20O1S22!s\53!tm<!sT74g00L1!v$=O6S25!vM1g00MIS26g00MfS27!sV$O!t{%7O1S28O2S29f<f;O;!v]%OKS2:!wAM=f<g00PcS2;f;O1g00RCS2<!s2&SaS2=!s2&U?S2>f;O1O?!y7$JQ1CQ1zf;O1Q1z!th&O3!sB+g00V]S2?!sG$2?!sG-!s`$27!s?%!uJ'O3O2O2O2g00X@S2@Q1>!s%$jg00XZS2AQ1|p,3RNGg00YhS2Bp,2fxf@Q1LQ1<!#466!s/2!s5+!s8/!vd$CO1S2DO1S2EO1S2F!wv%G!x#'H!x:3O1S2IQ1PO3S2Jf>g00ZoS2KO5Q!td'0g00\IS2Lf=f<O2f>Q2KO5O4!v<%g00]oS2Mg00^OS2N!sK%S2Og00`5S2P!ve$g00`US2Q!#9#+1O3S2R!#7w+1!#7w&O!t[&SO2S2TQ1Rf=!vp%!#;]$!wZ&2MQ!t1$b0S2UO3Q!#:&-!t%$V!sU'6Q15O1S2W!s]%g00bPS2X!uM$c]S2YQ2W!#9C,3O1!tO&ZQ!sB3X!sB+[!sB4}!sB+\!sB42Q1aO1S2]!sJ+^!sJ7XO1S2_O1S2`!sM&a!sM41Q1TO1S2bO1S2c!sM&dg00d=S2eQ2WO1S2fO3!s$,S2gO2Q2UO3S2h!w6,2f1O2S2iQ1KfB!s2%jO3!vS%i201rpB1120!{/%i211RpB0121O2f0Q1{Q1|Q21Q23Q24Q!~I3Q29f>f=!}}$Q!}xO@f?Q2;f>O1Q2<!s,%=!s,%>f>!}d4>!}d:Q2?!s[%!}_7>!}_7!tvSAf@Q2;f?!tv%!s,$=!s,%>f?!tv4?!tv>?!tv;?!tv5Q!#3P,Q!#3K,!}`+DQ2JfBQ!}t1Q2LfAf@O2!s@&!}o'!|Q$N!sA%S2kQ!}`&Q!}K+!}3%A!}3:k!yi$Q!|v+2WQ!yu+!yl%Ff1O2!yi'!yd/!y_-!w;OCfBQ2;fA!w;%!s,$=!s,%>!tt$!w;1B!w;>B!w;;B!w;6!s{/C!s{>C!s{;C!s{3!x6DHQ2JfF!x66EfDO2!s@&!x62!sA$S2l!x6;E!x6:l!x6DJ!x6F!v@+E!v@>F!v@;F!v@4!s]/G!s];G!s]1!vuDLQ2JfJ!vu6IfHO2!s@&!vu2!sA$S2m!vu;I!vu:m!vuDN!vuL2?fI!uz;J!uz1g00d]!#7BCLfKf=!#Ez&ehS2n!sY/fL!sR'fKO8!sK%g9S2oQ1|!sB%fK!vD$g00hIS2pfKO1!s5%ifS2q!sM'p!sM,k5S2r!tY+fLO!#>R%lBS2s!sz%g00mLS2t!w+&sfLg00nZS2up,1pO1Q29O3!#Pi$omS2v!uy$A!sw&0O1g010FS2wQ1@O1S2xO3O1S2yQ!sP'!w6$1Q!s?%!#;,&21x!w@$!w>$!s$,!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!yK%2pfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!{nDQQ2JfO!{n6NfMO2!s@&!{n2!sA$S2z!{n;N!{n:z!{nDS!#8uF!wS1O!wS+N!wS/P!wS$O!wS+O!wS/P!sV$O!wS5!uF's!sf%!wS/P!wSAR!wSG!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!y?DUQ2JfS!y?6RfQO2!s@&!y?2!sA$S2{!y?;R!y?:{!y?DW!y?G!w1$S!w1$R!w1+S!w1/T!w1$S!w15T!vx+T!w13T!w1AV!w1E!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!x`DYQ2JfW!x`6VfUO2!s@&!x`2!sA$S2|!x`;V!x`:|!x`D[!x`GpfV!vt/X!vt$W!vt5X!vc+X!vt3X!vtAZ!vtC!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!x?D]Q2Jf[!x?6ZfYO2!s@&!x?2!sA$S2}!x?;Z!x?:}!x?D_!x?G!vh$[!vh$Z!vh5\!vW+\!vh3\!vhA^!vhA!t62]!s}+]!t63]!t6A_!t6>!wvDaQ2Jf_!wv6^f]O2!s@&!wv2!sA$S2~!wv;^!wv:~!wvDc!wvG!vS-_!vB+`!vS3`!vSAb!vS?!sh%a!sy3a!syAc!sy<!wLDeQ2Jfc!wL6bfaO2!s@&!wL2!sA$S30!wL;b!wL930!wLDg!wLGsfc!v>3d!v>Af!v>=!sf%e!sfAg!sf:!v|DiQ2Jfg!v|6ffeO2!s@&!v|2!sA$S31!v|;f!v|:1!v|Dk!v|Ig!v'Aj!v':fV!#X2OjfiQ2;fhO1Q2<!s,%=!s,%>fh!#X2%g010hS32Q1|fjg0121S33!ti&!#cH%g013?S34g013^S35!s8$4=S36Q1CQ2;fiO1O2g015US37!s:/O7Q1jQ!t',6mS38!t'']Q34!s%$5O1O1S39Q!sw&<!sc%Q!sr&<!sr989S3:!sr-!se+=!se1=!se-g019ES3;!sj':VS3<!sj%!v`&1SQ2>!sX$6!sV%;bS3=!sV$!sH$!sD'4!sD%=1S3>!sA23!sA%>TS3?!wrMkfj!sg'<g01@0S3@!sK$!vk&!u~&!uF&!sQ'5O!#>v'!#47EnQ2Jfl!|96kfjO2!s@&!|92!sA$S3A!|9;k!|9:A!|9Dp!|9F!x]%lQ!zQ3!yN'!xb';!tV$!xb+!s5&!yI/mQ!z80!z'-l!z'1l!s`6!y~:!s`0=!s`0;!s`&!yt7l!yt&Q!yo%m!yT+l!yo&Q3>!s<2!w@$!yeOnfm!sb'<Q!y`-l!y`%!s,$!u$$!sL'!y`1!us+n!vU<m!vU1m!vU3n!vU<!s`0=!s`0;!s`&!vU7m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}5NrQ2Jfp!}56ofnO2!s@&!}52!sA$S3B!}5;o!}5:B!}5Dt!}5Lp!xr<o!xr1o!xr3q!xr<p!xr1p!xr3q!xr9p!xr1q!x\+p!xr-!s<1!xrTrfq!sb'!xr0p!xr%!s,$!u$$!sL'5!|G7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!{cLvQ2Jft!{c6sfrO2!s@&!{c2!sA$S3C!{c;s!{c:C!{cDx!{cLt!x6<s!x61s!x63u!x69t!x61u!wx+t!x6-!s<1!x6Tvfu!sb'!x60t!x6%!s,$=!s,%!sL%5!{#0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$=!s,%!sL%5!zCJzQ2Jfx!zC6wfvO2!s@&!zC2!sA$S3D!zC;w!zC:D!zCD|!zCG!wR$x!wR9w!wR1y!w<+x!wR-!s<1!wRTzfy!sb'!wR0x!wR%!s,$=!s,%!sL%5!y_-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$=!s,%!sL%5!y7H~Q2Jf|!y76{fzO2!s@&!y72!sA$S3E!y7;{!y7:E!y7Cp+01A!y:G!w,$|!vo+{!w,-}!s<+|!w,W~f}!sb'!w,0|!w,%!s,$=!s,%!sL%5!xj+>f~!tJ+}!tJVp+01@f~!se'!tM0}!tM%!s,$=!s,%!sL%5!xREp+01CQ2J!v|$!xX5!tE&O2!sF,!x^1!sG+S3F!xa:!sI$!xd:F!xdGE!xdG>!tp$!w&'!tB+!w,VCp+01B!sk&A!w32!s:&Q2<!s0+=!s0+!sX+5!xd&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!x^GG!x^&E!x^9!tU%!xa%E!xa:!sJ'S3G!xd>D!xd:G!xdGI!xdG!w#QF!uI&>!tk'!$',$1AIS3H!sG$O1Q1j!sz&!s6+Q2rg01BgS3I!t1@!t#&EO1O8!w-$!si%!v;%s!s3$g01D@S3J!s\'O2S3KQ1EO!#^32p+01H!#js@!y21F!y2+F!y2+F!y2+F!y2KK!y2&I!y29!vD$G!y2%I!y2:!sJ'S3L!y2>H!y2:L!y2GM!y2C!s@%f0Q!xF%H!xF2I!xF'Q!xAIH!xA'!v:%!xA/IQ!x/=K!#o|B!t`,J!t`RI!t`'!v-$J!t`/J!t`>L!#ly>!yg1J!yg+J!yg+J!yg+J!ygKO!yg&M!yg9!s'$K!yg%M!yg:!sJ'S3M!yg>L!yg:M!ygGQ!ygK!wx,L!wxRL!wx'!uJ$M!wx/M!wx>O!#qsB!tNKM!tN'O!tS$!tN/N!tN>P!#o0<!yF1N!yF+N!yF+N!yF+N!yFKS!yF&Q!yF9P!u8$!yF%Q!yF:!sJ'S3N!yF>P!yF:N!yFGU!#4/K!wfLO!wf'Q!tl%!wf-Q!wf>S!#spAp+01R!sf>T!#sp:!xL1R!xL+R!xL+R!xL+R!xLKW!xL&U!xL9T!uH$!xL%U!xL:!sJ'S3O!xL>T!xL:O!xLGY!xLM!v~$T!v~>W!v~IU!v~+U!v~+U!v~+UO1O5g01D]!#@~B!$l{'ra!#A3-,2HHO<!u~$!$eJ$E!sD$O2Q1k!sN&!$e|'dO1S3PO2S3QO2S3RO2S3S!sa-lp,!wF%T!s5$!$ke2!$^7'!s+/NO1S3UO1S3V!$]y33WO2S3XQ!t=%YO2S3Z!t='nQ1!#oU+!t|$Q1V!#of+26!u'$!$LB'2S3[O2!sp$O2S3\!u+/!#f5'!sm,!#fF&!s[0]!s[1:!s[3:!tJ0!$Io+2S3^!sm-_!sm0!#z~&!sm+!#{7-!s[,`!tJ1<!tJ3!s7&!w402]O1S3aO1S3b!vn%c!sx-d!sx/g01F?S3e!yG$!s~/!s8'Q1Vg01GKS3fg01GkS3gQ1Cg01HKQ2>!u`'!ub$hO1S3ig01Il!sA/S3jO2S3kO2S3l!tT+m!tQ/KOS3n!tQ-n!tQ$!s8'!#b0$g01LZ!tA3oO2S3p!s{+qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3x!#NF%SQ3x!#4MF\!#4M%Z!#4M8Yp+01X!#4M$Z!#4M9!sJ'S3y!#4M=Y!#4M9y!#4MF^!#M0F!ui$1jQ3ZQ3w!urG`!ur&^!ur9]!v>$!ur%^!ur:!sJ'S3z!ur>]!ur:z!urGb!urG!ui$1jQ3\Q3v!urGd!ur&b!ur9a!v>$!ur%b!ur:!sJ'S3{!ur>a!ur:{!urGf!urG!ui$1jQ3]Q3u!urGh!ur&f!ur9e!v>$!ur%f!ur:!sJ'S3|!ur>e!ur:|!urGj!urG!ui$1jQ3_Q3t!urGl!ur&j!ur9i!v>$!ur%j!ur:!sJ'S3}!ur>i!ur:}!urGn!urG!ui$1jQ3`Q3s!urF20!ur&n!ur9m!v>$!ur%n!ur:!sJ'S3~!ur>m!ur:~!urF22!urG!ui$1jQ3dQ3r!urG4!ur%22!ur821!v>$!ur$!sI&!ur4!sJ+S40!ur=21!ur940!urG6!urG!ui$1jQ3mQ3q!urG8!ur&6!ur95!v>$!ur%6!ur:!sJ'S41!ur>5!ur:1!urG:!urGmQ3qg01N9!#G<dkQ1lQ1F!#AI%FQ1EO2O2g01OT!t'i!sN'O2S4!#HD$!s6%Q1M!%48$43O2S44!tC$Q3!tC]A!tC'g01RPS45Q3K!#I^71Q3UO1S46O1S47O2S48O2S49!tP$Sj!tPUV!#I|22_O1S4:O1S4;O1S4<O1O1S4=!sQ'oO1S4>!#JZ3!s%12CO1S4?!sa%@O1S4A!#J]/4BO2O2S4CQ4=!uv&S4D!#fW$UMS4EQ!#eE&4CO2S4F!s-&GQ1jQ4Ep,1Sg01VeS4HO2S4I!s=%!#K&+3[O2S4J!s='!#JR-S4K!s='!#J4&3^O2S4L!s=&!#I\/S4M!sT'!#I>%g01WoS4NO2S4O!s?$!#HW'3kO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4W!sz$GQ4V!~[G@!~[&>!~[9=p+02<!~[%>!~[:!sJ'S4X!~[>!%+F94X!~[GB!~[F!ui%1jQ4IQ4U!urGD!ur&B!ur9A!v>$!ur%B!ur:!sJ'S4Y!ur>!$},94Y!urG!$}0F!ui%1jQ4JQ4T!urGH!ur&F!ur9E!v>$!ur%F!ur:!sJ'S4Z!ur>!$zi94Z!urG!$zlF!ui%1jQ4KQ4S!urGL!ur&J!ur9I!v>$!ur%J!ur:!sJ'S4[!ur>!$yf94[!urG!$yiF!ui%1jQ4LQ4R!urGP!ur&N!ur9M!v>$!ur%N!ur:!sJ'S4\!ur>M!ur:\!urGR!urG!ui$1jQ4MQ4Q!urGT!ur&R!ur9Q!v>$!ur%R!ur:!sJ'S4]!ur>Q!ur:]!urGV!urG!ui$1jQ4OQ4P!urGX!ur&V!ur9U!v>$!ur%V!ur:!sJ'S4^!ur>U!ur:^!urGZ!urGOQ4P!tY$Q!%R8<!#>;$+02X!%%K%1Y=S4_p+02YO!%%6$1Z[S4`Q1|!s;$p,1SQ4H!ul%!s=,!#>4/!sB48!sB>!#>>,!sB3!#>C-!s^4!#``&4N!wH&C!s%$k!#>I+f1O2S4a!#`9$!%=q%4bQ3lO2S4c!#dQ$f2O2S4dg01[oS4e!t,&^f4f3O4!v}%S4f!w-+000i234len'!w<$3i242P!s2%4!vL%]BS4g!tu,!#Ax&=O2S4hQ3J!w9%O2S4iO!sY&^YS4j!w9,!uA-n!uA0kQ1kQ4bQ3pO2S4lQ!tg1!t_%!tY/`<S4m!we5!zO$!s?'!$a61!s?,!#B0/3!#gw&oO2S4n!sK&Z!#b[-o!zM'!zG%!s$7!}6G]!}6&[!}69Z!vE%2!sI,!}65!sJ'S4o!}6>!$rN94o!}6G!$rQF!|T%[!xA%!zx+\!|O9\!|O>\!|O>\!|O>\!|O>\!|O;4aQ4cQ4dQ!{s+a!{s1p!z2>Q!{`+\Q4hQ!{H&Q!{C%\!{C/4kQ4lQ!ssBm!v85!za-\!zz;\!zz3!zo+]!zoS!vQ/]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1q!x$H]!x$5]!x$6q!x$E]!x$;]!x$;]!x$<^!x$P!#3oFa!#3o%_!#3o8^!uo%2!sI,!#3o4!sJ'S4r!#3o=!$zG94r!#3oF!$zJF!y1+_!z`9`!z`>`!z`>`!z`>`!z`>`!z`Me!z`1s!z`H`!z`5`!z`6s!z`E`!z`;`!z`;`!z`<a!z`Q!vO/a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1t!wgHa!wg5a!wg6t!wgEa!wg;a!wg;a!wg<b!wgN!#3GFe!#3G%c!#3G8b!um%2!sI,!#3G4!sJ'S4u!#3G=!%&B94u!#3GFg!#3GNc!zG>d!zG>d!zG>d!zG>d!zGMi!zG1v!zGHd!zG5d!zG6v!zGEd!zG;d!zG;d!zG<e!zGO!vM/e!wI>e!wI>e!wI>e!wIMj!wI1w!wIHe!wI5e!wI6w!wIEe!wI;e!wI;e!wI<f!wIL!~hGi!~h&g!~h9f!uk%2!sI,!~h5!sJ'S4x!~h>!%2-94x!~hGk!~hOg!z%>h!z%>h!z%>h!z%Mm!z%1y!z%Hh!z%5h!z%6y!z%Eh!z%;h!z%;h!z%<i!z%M!vK/i!w'>i!w'>i!w'Mn!w'1z!w'Hi!w'5i!w'6z!w'Ei!w';i!w';i!w'<j!w'J!~+Gm!~+&k!~+9!ui&2!sI,!~+5!sJ'S4!$4A=2j!~+:!$4AF2o!~+Ok!yc>l!yc>l!ycL31!yc1|!ycHl!yc5l!yc6|!ycEl!yc;l!yc;l!yc<m!ycK!vI/m!ve>m!veM2!ve1}!veHm!ve5m!ve6}!veEm!ve;m!ve;m!ve<n!veH!}HF31!}H&o!}H9n!ug%2!sI,!}H5!sJ'S4!$6/=2n!}H:!$6/F33!}HOo!yE=30!yEM5!yE050!yEG30!yE430!yE5!ssBm!tx&!yE830!yE:30!yE;31!yEI!vG/1!vGM6!vG11!vGH1!vG51!vG61!vGE1!vG;1!vG;1!vG<2!vGF!|dG5!|d%33!|d832!ue%2!sI,!|d4!sJ+S52!|d=32!|d952!|dG7!|dN33!y#M9!y#13!y#H4!y#54!y#63!y#E4!y#;4!y#;4!y#<5!y#Fg01aW!#3;&g01c8g01cS!s8'!|g$g01dl!s83fA!s\-gLQ2Yg01hiS54g01j3g01k=Q1<g01kcO2O1Q2eQ54!x`$4!sh%m7!sw%1g01nW!s2&!td%fIO3!uZ$g0206S55!t:,21>S56!%Sa&!s%/9O1S57O1S58O1S5!s5$:O1S5;O1S5<g022US5=O5Q!sv,Q5=Q!sA$3lS5>!$~d&!sF+6Q56Q5<Q!s\16!s\%Q5>O!$e9F3:!|_&8!|_9!u}$6!|_%8!|_:!sJ'S5?!|_>7!|_:?!|_G<!|_F!uy+8!v789!v7-!v}%!&R05!v0$!uX%!s_+;Q1VQ4hQ1MQ4!wt$@O2S5AQ5<!$C''5!sW;!$?}+D!$?h'5BO2S5C!sf$1S!sbC!$d0$S5DO1O2S5EQ5<!$ds7}O1S5FO1S5GO1S5HO1S5IO2S5J!t0:4>O2S5K!sv;2!$e\$5L!tM%M!s,%NO2S5O!u&=3b!tu%P!s}45!&EE$2S5Q!se=4@!sI%R!se-!vM%!vF>!ul%TO2S5U!s^$M!&GA0!s%G!&Ra?!s$%S5V!xVF!&Ur+O2S5W!v|81Q!vt%!sL'X!v/>AO1S5YO2S5Z!v2/!s8$[!t^>9O1S5\O2S5]!v2'aO1S5^!sZ>8O1S5_O2S5`!sZ$!sR>4<O1S5aO2S5b!tf%Q1WQ5XQ1!sf$cQ1gO2S5d!vPG1!tH&e!v2/f!s|-[!s|&g!s|&!|~;3cO2S5i!w::12!&GV$5j!t6/k!tpGbO1S5lO1S5m!xx%nO2S5o!#7C$5?S5pQ5kg025]S5q!&Ys$2S5r!zq>!}Z$sO2S5t!}7:!&Nf&!sr%u!tu>;O1S5vO2S5wQ5<Q5pQ5uQ!tV-x!uYG~!t</y!va;!vd$5DO1S5z!sW+!sY${!t3F!w@%S5|!s['}!#4'<!t-3~!vk>|!sI$60!#4y=1!u+$!sy061!sy:5IO2S62!|}/nO2S63!tQ>MO1S64O2S65!s^-!zO$66!#9|-!|R/:O1S67O2S68!t;/@O2S69!%aJ0!s$A!#=~F?!#=~%=!#=~8<!tk$!#=~$=!#=~9!sJ'S6:!#=~=<!#=~86:!#=~FA!#=~N=Q!#<t>>Q!#<R:>Q!#<5$!#;a3>Q!#;V$!#;$3>Q!#:p$!#:Z3>Q!#:J$5!t26U!s?$V!s?5W!s?$X!s?5Z!s?$[!s?5]!s?$^!s?5!#7O8>Q!#7<$!#6~3>Q!#6W$5!vK6i!s?$k!s?5o!s?$r!s?5t!s?$u!s?5!#46$x!s?5y!s?${!s?5!~h$!~C4>Q!~3%!}a4>Q!}V%!}J4>Q!}7%!}'1>Q!|p%!|dR!t#/?!yd<?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd8?!ydV!#7HF!%Rv%3!%Rv83@!tJ$!#7H$!%Ry9!sJ+S6;!#7H=!%R|96;!#7HFE!#7HNA!|D<B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D;B!|D8B!|DW!s}/C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH8C!yHT!#6dF!%\|%3!%\|83D!tH$!#6d$!%\|9!sJ+S6<!#6d=!%\|96<!#6dFI!#6dNE!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$;F!|$8F!|$U!s{/G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,8G!y,R!#6,F!%ew%3!%ew83H!tF$!#6,$!%ew9!sJ+S6=!#6,=!%ew96=!#6,FM!#6,NI!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e;J!{e8J!{eS!sy/K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj8K!xjP!#5OF!%m_%3!%m_83!s'$!%m_$3!%m_9!sJ+S6>!#5O=!%m_96>!#5OFQ!#5ONM!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J;N!{J8N!{JQ!sw/O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO8O!xON!#4qF!%u2%3!%u283P!tB$!#4q$!%u29!sJ+S6!$1Q>!%u296!$1QGU!#4qNQ!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/;R!{/8R!{/O!su/S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x48S!x4L!#4;F!%|y%3!%|y83T!t@$!#4;$!%|y9!sJ+S6@!#4;=!%|y96@!#4;FY!#4;NU!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl;V!zl8V!zlM!ss/W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq8W!wqJ!#3]F[!#3]%Y!#3]8X!t>$!#3]$Y!#3]9!sJ'S6A!#3]=X!#3]9A!#3]F]!#3]NY!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ;Z!zQ8Z!zQK!sq/[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV8[!wVH!#3#F_!#3#%]!#3#8\!t<$!#3#$]!#3#9!sJ'S6B!#3#=\!#3#9B!#3#Fa!#3#N]!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z6;^!z68^!z6I!so/_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;8_!w;F!~IGc!~I&a!~I9`!t:$!~I%a!~I:!sJ'S6C!~I>`!~I:C!~IGe!~IOa!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys;b!ys8b!ysG!sm/c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx8c!vxD!}kGg!}k&e!}k9d!t8$!}k%e!}k:!sJ'S6D!}k>d!}k:D!}kGi!}kOe!yX;f!yX;f!yX;f!yX;f!yX;f!yX;f!yX;f!yX;f!yX;f!yX;f!yX;f!yX8f!yXE!sk/g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v]8g!v]B!}5Gk!}5&i!}59h!t6$!}5%i!}5:!sJ'S6E!}5>h!}5:!'&#F3m!}5Oi!y=;j!y=;j!y=;j!y=;j!y=;j!y=;j!y=;j!y=;j!y=;j!y=;j!y=8j!y=C!si/k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB8k!vB@!|WGo!|W&m!|W9l!t4$!|W%m!|W:!sJ'S6!',r=3l!|W:!',rF41!|WOm!xz;n!xz;n!xz;n!xz;n!xz;n!xz;n!xz;n!xz;n!xz;n!xz8n!xzA!sg/o!v#;o!v#;o!v#;o!v#;o!v#;o!v#;o!v#;o!v#;o!v#8o!v#>!{yF43!{y%41!{y840!t2$!{y$!sI&!{y4!sJ+S6!'1/=40!{y:!'1/F45!{yN41!x_:42!x_:42!x_:42!x_:42!x_:42!x_:42!x_:42!x_:42!x_742!x_?!se/3!ud;3!ud;3!ud;3!ud;3!ud;3!ud;3!ud;3!ud83!ud<!{CG7!{C&5!{C94!t0$!{C%5!{C:!sJ'S6H!{C>4!{C:H!{CG9!{CO5!xD;6!xD;6!xD;6!xD;6!xD;6!xD;6!xD;6!xD86!xD=!sc/7!uI;7!uI;7!uI;7!uI;7!uI;7!uI;7!uI87!uI:!zeG;!ze&9!ze98!t-$!ze%9!ze:!sJ'S6I!ze>8!ze:I!zeG=!zeO9!x%;:!x%;:!x%;:!x%;:!x%;:!x%;:!x%8:!x%;!sa/;!u-;;!u-;;!u-;;!u-;;!u-;;!u-8;!u-8!z/G!%2F%4!%2F84<!t+$!z/%!%2F9!sJ+S6J!z/>!%2F:J!z/G!%2FN4=!wf;!%,h:4!%,h:4!%,h:4!%,h:4!%,h74!%,h8!s_0!%$o:4!%$o:4!%$o:4!%$o:4!%$o74!%$o6!yQG!%$O%4!%$O84@!t&$!yQ%!%$O9!sJ+S6K!yQ>!%$O:K!yQG!%$ON4A!wK;!${v:4!${v:4!${v:4!${v74!${v6!s]0!$v~:4!$v~:4!$v~:4!$v~74!$v~4!xsG!$v^%4!$v^84D!t$$!xs%!$v^9!sJ+S6!'NP=4!$v^:!'NPF4!$v^N4E!w0;!$r-:4!$r-:4!$r-74!$r-4!s[0!$m6:4!$m6:4!$m674!$m62!x=G!$ln%4!$ln84H!s~$!x=%!$ln9!sJ+S6!'L~=4!$ln:!'L~F4!$lnN4I!vm;!$h>:4!$h>74!$h>2!sY0!$cF:4!$cF74!$cF0!w_G!$b~%4!$b~84!s'$!$b~$4!$b~9!sJ+S6!'K?=4!$b~:!'K?F4!$b~N4M!vR;!$^N74!$^N0!sW0!$YV74!$YV-!w%G!$Y6%4!$Y684P!sz$!w%%!$Y69!sJ+S6!'It=4!$Y6:!'ItF4!$Y6N4Q!v78!$T^-g026;p!&d#%g027Up!&}0R!&{b'HO<O!+h/%g0290S6!+^V$5_O2S6QQ1lO3g029P!sp&3HWF!x8%1!,06$pO!+lq-2S6R!s@$!s8'!sJ$rO1S6SO2O2g02:e!sq;3O!+iT-2Q1n!s5,!'$4%5\O2S6T!sq&<:!sq8lQ3j!se%3j!'$l,:O1S6UO2S6V!sf&=N!vW^Q35!+;+&g02>lS6Wg02?WS6X!sA-!tV%1l!uW'O2S6Yg02?oS6Zg02@TS6[Q1CQ6XQ3fQ1ng02A3S6\Q35Q1lg02AUS6]Q1CQ1lO2S6^!+<I'!vQ'!sD&!t-,_O<g02AoQ3hO1S6`!v3'iO2S6ag02BTS6bQ1!%_[%6c!'-k&[O2!s1'!s?$d!s4'`!{`'!s+%S6eg02CE!y@-fQ!'N{%l!s7$!s1&6QO2S6g!sb1hg02D6S6i!w_$^O2S6!'NV&1]O2S6k!tE'^!v\,!t3$l!si'm!s/'n!sQ'!s_$og02D^S6pg02E:S6q!t0%f1O3pB0000i252Ha!}+$5S6rQ6oQ6pQ6d!}P-5S6sQ!tj%3PO2S6tQ!t_+3P!t_+3Q!v1'S6u!s/'v!sw'!tG$3P!tG,!tA'w!sH&!sv&Q!vv-!sF$x!tI&!zf%y!tI,!s7%z!tL&6V!tL,{!s/'|!tL06U!tL5}!tL0!sk,!tL'~!tL&47O2S70!tL,47!uo+48!tI+7!&#G%S72!tI047!tI473!tI0!sk,!tI&74!tI&!~?$75!tI,5\!tI+6T!tI,6!s/'7!tI05\!tI58!ul1T!tI39!tI&1vO2S7:!tI,1v!z>,w!tI,;!s/'<!tI01v!tI5=!tI0!sk,!tI'>Q6b!%is'7?!ui'[O2Q!}3+5g!}327@!s\$!%kO%7A!sN'X!s\0c!s\3Bf3Q6]g02E^S7Cg02FDS7DQ!|K&O2Q6keS7EO1S7FQ7;f6Q!s3%GQ76f9!s3&HQ71f<!s3&IQ6{f?!s3&JQ6ufB!s3&KQ6mQ2eg02FeS7LO1g02GQS7MQ!s3&H1S7NQ1C!s3%OS7O!s3+mS7Pg02IQS7Q!s;'J<S7Rg02J[S7SQ7Sg02K;S7Tg02K[S7U!#:\$LFS7V!#6$'7Wg02LiS7XQ!s<&!#5x'7YO4g02MPS7ZO7g02N0Q!t;&Q7TO2S7[g02NRf0f2Q6]Q2MQ2PO2S7\!#>5$g02ODf0f2O!&,5$dg02P0!tH%f1O3O4S7]i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q6Yf0i297__arith!s<$9i2:8__sat222!s8$:i2;!s8'0!s8$;i2<!s8&18!s8$<i2=!s8'6!s8$=i2>!s8'4!s8$>i2?!s8'!t$%?i2@!s8&09!s8$@i2A!sJ'!t:%Ai2B!s8'1!s8$B!sb'C!s>'3!s8$C!t4'D!s>'5!s8$D!t^'E!s>'7!s8$E!u0'F!s>'!tR%F!uZ'G!ul'!tF%G!s+$:i2H!s>'!tF%Hi2I!s8'!u`%Ii2J4cstr!s4$JO4Q6WQ6X!+QX+4Q5<O1S7!#9d&!,=m&M!'>g$7!|t$`Q6ZQ!#=@0Q6\!#<z4_Q7^Q7_!#='%7_O2O<Q6`Q6aQ6cQ6eQ6fQ6hQ6jQ6nQ6rQ6sQ6tQ6vQ6wQ6xQ6yQ6|Q6}Q6~Q70Q72Q73Q74Q75Q77Q78Q79Q7:Q7<Q7=Q7>Q7?Q7@Q7AQ7BQ!}m$Q!}f$Q!}_$Q!}X$Q!}Q$Q!}J'!}8$Q!}@&Q!};&Q!}6&Q7P!{o,RQ!|z$Q7TQ!|p$Q7YQ!|[+!uP$4Q7ZO7Q7[Q7]!v|$!z+%!x@%8Q7`f!yM%!x9%:!x9%!xW%!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s>-C!sP-D!sb-E!st-F!t--!y5&!s+$H!s+$I!s+$JO4O@g02POg02Q\S7ag02R8S7b!&5@$O2S7cQ35g02RXQ4C!#DB$2sp!#DG0O6S7dg02T1S7e!&5z%1lQ1lO4S7fO4Q7aQ7c!y4+7dQ7fO4O2Q4DQ!'B>P4!&~v%4!&~v84Zp+04!&~v$4!&~v9!sJ+S7g!#LP=!&~v97g!#LPF!&~vG!'B>R4!&ty%4!&ty84^!v>$!ur%!&ty9!sJ+S7h!ur>!&ty97h!urG!&tyG!'B>R4!&kL%4!&kL84b!v>$!ur%!&kL9!sJ+S7i!ur>!&kL97i!urG!&kLG!'B>R4!&bV%4!&bV84f!v>$!ur%!&bV9!sJ+S7j!ur>!&bV97j!urG!&bVG!'B>R4!&ZD%4!&ZD84j!v>$!ur%!&ZD9!sJ+S7k!ur>!&ZD97k!urG!&ZDG!'B>R5!&Rn%4!&Rn84n!v>$!ur%!&Rn9!sJ+S7l!ur>!&Rn97l!urF5!&RnG!'B>R5!&K|%5!&K|852!v>$!ur$5!&K|9!sJ+S7m!ur=5!&K|97m!urG!&K|GOQ4Pg02TQ!uN$!#YM'+054p+04U!#]n,55Q1[Q58Q1u!sF$!+#|$2Uop+056!sa/5p+04V!sa/6Q69!sa$z!sF$O1O5!uw$!,Z|-p+05!&K4$g02WKS7n!sA0:!vC%!u[%!uX%:!,Y5%5^!,X}$7oO2Q1RQ!,lf+4>O2S7p!#N=%qO1S7r!sn=1MQ3aO1S7s!sv&t!sv35aO2S7u!sv&vO1S7w!tf>T!sn&x!sn3!&7,-!&;p+S7yO2S7z!t,&{O1S7|!t}AUO1S7}!t5&~!t5+63!sj%80O1S81!tq>_!sb%82!sb,6!sb&3O1S84O3!tK;1YO1S85!sg&6!uZ364O2S87!ss&8O1S89O!,Z5%O!#p>H5<!|x&:!|x99p+058!|x%:!|x:!sJ'S8!&5==59!|x98!&5=F5>!|xF!{42<!wY5=!vx&7!wY';!vp&[O1S8!sW>1MQ4?O1S8=!s_&>!s_%87O1S8?!s_@2DO1S8@!s_&A!t@&gO1S8B!s_72a!sI%66O1S8C!t&@5LO1S8D!t&&E!s_%7pO1S8F!s_@1~O1S8G!s_&H!s_&uO1S8I!t@AjO1S8J!s_&K!s_&zO1S8L!uD8d!uD&!{Q$M!{Q2!t#+]!sw&N!sT%4hO1S8O!{2/O!#t_%!se/>Q7oO2Q!#3w6>Q7tO2Q!#3B6>Q7xO2Q!~V7>Q!~@$!~,7>Q!}w$!}d4>Q!}N$!}/U!'gQ%5!'gQ85=p!{&$2!sI,!}/5!sJ'S8P!}/>!'gQ98P!}/G!'gQC!s@%!,Yf%!v3'?Q!|i$!|a7@Q!|K$!|C7@Q!|,$!{}7@!{}%!{u7@Q!{_$!{W7@Q!{A$!{97@Q!z{$!zs7@!zs%!zk4@Q!z]$!zUEA!uY=A!uY=A!uY=A!uY=A!uY=A!uY=A!uY:A!uY9!se3B!}-=B!}-=B!}-=B!}-=B!}-:B!}-[!'ne%5!'ne85Ap+05!'ne$5!'ne9!sJ+S8Q!}->!'ne98Q!}-GF!}-XC!z8=D!z8=D!z8=D!z8=D!z8=D!z8=D!z8:D!z8IE!u<=E!u<=E!u<=E!u<=E!u<=E!u<:E!u<7!sc3F!|L=F!|L=F!|L=F!|L=F!|L:F!|L[!'u?%5!'u?85Ep+05!'u?$5!'u?9!sJ+S8R!|L>!'u?98R!|LGJ!|LXG!ys=H!ys=H!ys=H!ys=H!ys=H!ys:H!ysGI!tw=I!tw=I!tw=I!tw=I!tw:I!tw5!sa3J!{j=J!{j=J!{j=J!{j=J!{j:J!{j[!'{7%5!'{785I!ws$!{j%!'{79!sJ+S8S!{j>!'{798S!{jGN!{jXK!yV=L!yV=L!yV=L!yV=L!yV:L!yVEM!tZ=M!tZ=M!tZ=M!tZ:M!tZ3!s_3N!{0=N!{0=N!{0=N!{0=N!{0:N!{0[!+$M%5!+$M85M!wT$!{0%!+$M9!sJ+S8T!{0>!+$M98T!{0GR!{0XO!y9=P!y9=P!y9=P!y9:P!y9CQ!t==Q!t==Q!t=:Q!t=1!s]3R!zN=R!zN=R!zN=R!zN=R!zN:R!zN[!+,%%5!+,%85Q!w5$!zN%!+,%9!sJ+S8U!zN>!+,%98U!zNGV!zNXS!xt=T!xt=T!xt:T!xtAU!sx=U!sx:U!sx/!s[3V!yl=V!yl=V!yl=V!yl=V!yl:V!yl[!+0{%5!+0{85U!vn$!yl%!+0{9!sJ+S8V!yl>!+0{98V!ylGZ!ylXW!xW=X!xW:X!xW?Y!s[:Y!s[,!sY3Z!y2=Z!y2=Z!y2=Z!y2=Z!y2:Z!y2[!+gx%5!+gx85Y!vO$!y2%!+gx9!sJ+S8W!y2>!+gx98W!y2G^!y2X[!x::\!x:=]!x:=]!x:=]!x:=]!x:=]!x::]!x:8!sc2^!tw=^!tw=^!tw=^!tw=^!tw:^!tw5!z1G!+l7%5!+l785]!wi$!z1%!+l79!sJ+S8!+OJ=5!+l798!+OJF5!+l7F!v'/`!wW=a!wW=a!wW=a!wW=a!wW:a!wW6!sa2b!tZ=b!tZ=b!tZ=b!tZ:b!tZ3!y1G!+oN%5!+oN85a!w/$!y1%!+oN9!sJ+S8!+Ra=5!+oN98!+RaF5f!y1Rd!w:=e!w:=e!w:=e!w::e!w:4!s_2f!t==f!t==f!t=:f!t=1!xOG!+r'%5!+r'85e!vM$!xO%!+r'9!sJ+S8!+U>=5!+r'98!+U>F5j!xORh!vu=i!vu=i!vu:i!vu2!s]2j!sx=j!sx:j!sx/!wmG!+s~%5!+s~85i!uk$!wm%!+s~9!sJ+S8!+W9=5!+s~98!+W9F5n!wmRl!vX=m!vX:m!vX0!s[2n!s[:n!s[,!w3F6!+u?%5!+u?85m!u1$!w3%!+u?9!sJ+S8!+XR=5!+u?98!+XRF62!w3Q60!v;961!v;,g02Xf!uM%1lO2g02YHS8]!sU$C!s>+3g02YkS8^!sP,O2Q!s5%o!s5$!u;$!s],60!s]$!wAG!%CZ%6!%C7$S8_!wD/MQ1=g02ZHS8`g02ZfS8af2O1g02[DS8bg02[aS8cQ3J!$9g$64O1p+063O2S8dO1!s?$z!s?&Q1yO2O2S8eO2S8fQ1!-p|4!'Dk,!s%82E!'E$/!s$4S8g!$+u%h!t,42!t611Q!-qD78i!sg&jn010!s#$20000!vB,!z:/8f!z'=6!%FD%S8k!z-4f!z-G!%FG5S8l!z121!xc,1!xc$S8mg02]8S8ng02]YS8og02^gS8p!$=~$64g02`3S8qp+066g02a=S8rQ1CQ2YQ1Cp,1S!s0%Q4h!s9'!+u`%!s=%1l!s/;!|5$Q2eQ1C!us$!s$-g02aZS8s!s0$bgS8tg02d0S8uO4S8vO3S8wg02e:S8xQ2Pg02fHS8yg02g:S8z!'`o6!s%g7^O1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9D!z2$9EO1S9FO1S9GO1S9Hg02hHS9IQ1lO1O4S9JQ2eQ8oO1!-bt&g02iVS9KQ8vQ9HO2Q!s1&!sY&2O3eQ!x_,!sA$JO4eg02j`S9LQ8oQ8wO2O6g02kAS9M!sQ/2YQ8oQ!tC,O3S9NO4S9OeQ9Og02lNS9P!sj$!t1'5Q!ye%7Q!y`n3!y`9Q8sO3Q8tQ!yQ$9QO3Q9Nf0O4Q!u=+5Q9QQ!u&%ReQ9Rg02mbS9S!#7-/8Q8;O2S9T!$3l668Q8>O2S9UQ8?O3S9V!sG6AO2S9WQ8BO3S9X!sG52aO2S9YQ8CO3S9Z!sh6EO2S9[Q8FO3S9\!sG6HO2S9]Q8IO3S9^!sG6KO2S9_Q8LO3S9`!tR6dO2S9aQ8MO3S9b!sh6NO2S9cQ8OO3S9d!sG57oO2S9eQ7rO3S9f!sG6tO2S9gQ7wO3S9h!sG6xO2S9iQ7|O3S9j!sG6~O2S9kQ8!z&$l!ts62O2S9mQ84O3S9n!sG66O2S9oQ89O3S9p!u~6SO2S9q!#7B-S9r!sN5!$?5%U!#8U$9sO2S9tQ1iO3S9uQ6pO2S9vO2S9wO2S9!uO$yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2fhQ9SQ9VQ:5fd!s1$XQ:4f`!s1$ZQ:3f\!s1$\Q:2fX!s1$^Q:1fT!s1$`Q:0fP!s1$bQ9~fL!s1$dQ9}fK!s1$fQ9|fG!s1$hQ9{fC!s1$jQ9zf?!s1$lQ9yf;!s1$nQ9xf7!s1$pQ9wf6!s1$rQ9v!#?M$9SQ!uv$!#?j%PO4!s$C!vz,9TQ1RQ9K!#3'%8!#3'n4!#3'F:6g02n=S:7Q8zQ9BO1S:8Q9IQ1ZO!wa$9O2O!#G;/9U!u%&:6Q:7Q!sT%!yM$2S::!sT4W!sT,9I!$Hj$:;!sL4Y!sz63c!sz%<!sT4[!sT64>!sT%=!sT4]!sT65a!sT%>!sT4_!sT67y!sT%?!sT4a!t&7n!sT%@!sT4c!sT,8zQ9CO1S:A!sL4e!sL+g02oKS:BQ:=!%-=$:C!sT4g!tP-BQ:>!sO&D!sO4i!sO1?!sO&E!sO4k!sO1@!sO&F!sO4m!sO1<!sO&G!sO4o!sO1:!sO&H!sO4q!yC-!sD5t!w31BQ:9!sp&IQ:;O2S:J!sZ&6pO2!s$CS:KeQ:Keg030YS:LQ:6!#5f%YQ7bQ1Cg031gS:MO2S:NQ!$q4$:MQ7_Q:9O4Q2YQ!s=/8=Q::!s=6@Q:;!s=52`Q:<!sT6DQ:=!s=6GQ:>!s=6JQ:?!t&6cQ:@!s=51]Q:A!s=55^Q:C!s=57sQ:D!sT6TQ:E!sT6}Q:F!sT6_Q:G!u-65Q:H!to6OQ9!s=7UQ:JO4Q2eQ:!-wt$!s$BS:OO3S:PeQ:PQ9SQ1jQ3TQ1np!'kR6!s%~!s%IsO1!s$?S:Q!sGA!s$ES:RO1S:SO2S:TO2S:U!|b$!%?h&4hO2S:VQ1nQ4hQ!sM%WO2S:!#C=$jQ42!v[$!,C9,SO1S:YO2S:ZO2S:[!sv/p+065O2S:\Q1n!s3$Q1tO2S:]O2S:^!#>f$:_O2S:`O2Q9SQ3TQ:T!%$H&bQ!$b~&:!+~u$lQ7u!%35-7v!#WL&!s+%S:b!%$~&!%$x-!%%2$!%$~E6bQ!$`t&:!%?E&87!t@/88!t@3dQ6b!$bG':e!%7V&6!s\03!s\3f!s\$!$ca%:g!s\'3!s\00!s\3h!%&pG6bQ!$eO&:i!vH'z!vV0{!t$3j!s\$!$h+%:!%9A&7p!s\0q!s\3lf5!%69$:mQ7;f8!s3&nQ76f>!s3&oQ71fA!s3&pQ6{fD!s3&qQ6ufH!s3&rQ6mp-0Q1C!%+\2g0335S:sQ1Cf1O2S:t!%+f&g033SS:u!%+k6g0347S:v!%,/8!%,F?Wg034[S:wg035BS:xQ1CQ13O2S:y!%,S%S:zg035eS:{!sp7f3O6S:|O7S:}Q2wQ7SO1Q:zO8!%-3:i2K4__x1pB012Ki2L4__p!s4%LS:~!v7&!|e'f0O2S;0!v+$;1!s:&!s3$!wf,12K!s+$LS;3f0Q3Yp,1Sp+04gO!%3y$9i2M!%3y&!%7#$Mi2N!s8'!%5M$N!%-H,!%-Z$!%/b-!%/\~B212Ni2O!t^'!vL%Oi2P!s8'!vX%P!s+$Mi2Q!s>'!%1l$Qi2R!s8&3!%2+$R!s+$J!#3b%:aQ!#32a:cQ:dQ:eQ:fQ:gQ!}RJ:iQ:jQ:kQ:lQ!|C$Q!|<$Q!|5$Q!|-$Q!|#$Q!{x>Q!{i,Q!{d9Q!{_::|!{b@g036IS;4Q1CQ:y!%62%3WO2S;5O3S;6Q!{{$6lS;7!|9$!%@0$]O2S;8Q10Q1dO1O3S;9!|6';:O7S;;!{k+!}0@:y!%7P+:SO2S;<!sn&!|H=!|@%!|8&;=!|8+f!{~%Vf0!u7&>!,vV$;?O2S;@Q1nf1!t3$!|@7Af0Q3T!|@4!z&%!zZ%!zl-!|$~!|$;!s+$O!s+$!{h&!s+$Q!s+$!{P&O4Q9SQ:XQ:`!s/$VQ:W!{d~!{d~!{dk!z;@!{\%!z;%4=O2S;B!s:1>O2!s1'BO2O3O3S;CQ:wQ!#8d'Q:|O7S;D!{TI7W!|\%7OS;E!{e&;BO3S;F!{\RG!#8n/4Cf0O!,AU$;H!#=Q%3Jf1!uL&I!{Y9Jf0Q3R!$w{&4k!{Z~!{Z~!#8+~!#8+~!#8+~!#8+'Q:yQ:wQ!#7C'O7S;K!zjI;FQ7XQ!#75SL!#750f0!-$B&;MQ1nQ;I!#7$;Nf0!{2%!zP$O2S;O!zZ~!zZ~!zZ,!#76%[Q:_Q9SQ42Q:Z!zn~!znvQ:~Q;3f0Q44!%h2'+04L!#32~!#32~!#32~!#32~!#32~!#320!#;6%3!%S<'O7!#CQUY!se,!#3?IP!#3?34!$4R%nf1!sw$!#3;6Qf0Q42!zY~!zY~!zY0!#31%^Q6p!s/$\Q:]!#31~!#31}!#[>$S!#[>$;R!s3$p+06!#3;~!#3;~!#3;~!#3;~!#3;~!#3;-!%i-+!x_$S!#Oo'T!#3A,;T!~gKU!~g0nf0Q!0/T&nf1!s2$!~g7V!#>|$!#b_$SO2S;W!z7~!z7~!z7,O4!#yD,!#e:-g0382S;X!#y+%9!#y+n5!#y+F;YQ9BO2S;Z!w]$Q;ZQ:SO!$E#&!#h$&;XQ;YQ9CO2S;[!sO&[!sO>DO2S;!%vC%;\!#9:$!sO8GO2S;]!sO&]!y5'!#rS+S;^eQ;^eg039<S;_Q;YQ!#r4$6[Q1!t^$`Q7e!%jD%9BQ:SO4S;aQ2YQ!s@0C!s@&b!s@4DQ:YO4S;c!s@4GQ1tO4S;dQ2eQ;`O1S;eO3S;!0$K%S;gO2S;heQ;hQ1PQ6peQ6peS;ig03:KS;j!xD&:!xDo6!xDFQ;eO2S;keQ;kQ1Pg03;ZS;!+t=%69!te&;!teo7!teG2eQ7bg03<iS;mQ2MO2S;nO1S;oO4S;peQ;pQ9LQ7bQ7bQ:M!xO&qQ6[O2S;rQ;rQ7bQ!s7$p-0f0!sM+p-0f1g03>5S;s!$CG%7eQ1=!x9$RQ1VQ!$&x'A!umo=!um,S;t!up<f1O2f0O2O1f2O4O2i2S1yi2T1si2U1kn200112S00012112T12Ui2V1ai2W1n!sD&V!sD'S12WpB012VO2g03?@S;u!uj&!uX%<!uXo8!xGJ;rO1S;vO3S;weQ;wQ6]Q7M!s=&xQ;vO2Q1JQ;xg03@LS;yQ1|g03AYS;zQ8{Q2PQ2YQ2M!s/$eQ!,|y$S;{!tM$?Q:!+rH$;|g03C3S;}Q2IQ:OQ;gQ3g!ucl9!uc9O2Q;oO5O7Q!uW%~dQ;~g03DES<0p,2fxQ1|Q!u>%;{Q;|!th&;op+06>!tji:!z%-<!to0S<2Q8s!wS%Q2I!$Kt%<Q2Kg03EVS<3Q9IQ8iO1S<!#}'$MQ8z!%s,$!s4,!/S;'<5!s<&:A!sE,57O1S<6!s7-8O1S<7!s7-9O1S<8!s7-:O1S<9!ss'C!s/'G!s/'9!sR,8{!tZ+9H!s=-}!s=+:J!s=,90!u0/9!u'$:!s7-2O1S<;!s7-3O1S<<!sp'!sQ':!sI':!sA+!tJ':=!s/'F!s/'E!s/'>!s/'?!s/'@!s/'D!tB-?!tr0@!s40A!,'b$!{;$!x3+=!z32!xP0>!sC=O3O3Q2eg03FeS<?!&#E$9GO1S<!tg$;`Q!#;W'!#;F'!#;5';dQ!#;>13!0=E&:R!x~%!$,B%!sJ0!%y\%!sB89!s=857!s=98!s=9!sk::!s=9;!s=9<!s=87^!s=88{!s=9|!s=9}!s=9~!s=890!s=9!v`992!s=93!s=94!s=95!s=96!s=9!wd99!wd99!wd99!wd99!wd99!wd99=!s=9>!s=9?!s=9@!s=9A!s=%;e!|]A!s$GS<B!s/%Q2eQ;m!~0%7bQ;mQ;mO2O1S<C!sA3rQ:MO2S<DO1S<EO9S<FQ9N!#=S%6]!#AT$H1S<GQ7M!$Pf$2S<HQ7eQ!s9,Q!s[$O4S<I!#<B$<Hg03I@S<J!#9}+2P!#:$%!#;p4<2!#:n%S<KQ!$Qu&8Q<IO3dQ7\g03JGS<LQ16f0O1Q16f!,BG&JQ16f2O1f1f0O!$`?$Cg03JeS<Mf3f2O2Q!s/$1O2O3S<N!#OD$!sN%Q<M!-1m$!s/%0O2!sh&6f3O1!sA$!$Ze%S<OQ<N!sB&4O1!t$$!sB&g03KOf2!tO%f0n20!$\p&12!s-%0i2X2b!$[C$Xi2Y2b!$&h$Y!s+$WS<PQ!uR4<OpB112X!s+$Y!s+$WS<Qf0Q1<Q2JQ1RQ2IO1S<R!&5z%2!w@&!uM$!sK%!uO$Q1<Q<RO2O3dO4i2Z1!#P8$ZS<Sf6f5f4f3f2g03L3S<TQ;xQ;v!s+$!#CF0?!#CFn;!#>u-U!{#/!#Oo0<Vf0O3i2[1l!vH$[f1Q;y!yg6<KO7f0O6ON!$dj-g03LQS<WQ<Vg03M\S<XQ<FO1S<Y!yB%jQ!0QV&Q!0QQ$3NfS<Zg03P4Q:Og03QBO2S<[Q<!#P<$2UO3S<\!$Cy%!$a$'!&qY%S<]!#V:,0!tP%RKS<^!#LT%=Q<VQ<FO4!$fT:!&t@%6!&su$S<!$fT-!$E4$!uA$SUS<`!uA&aO2O1g03T]S<bQ<V!se$g03UjS<c!sJ&dO!%{q&!#Qx$!vk$1!$p_1<W!xY&@!xYo<!xY/e!xY>fQ!w\0!w'5!%h^5!u,$!v{'>Q<f!v{@!%k=%6!%k=3!vx&fQ!vk%Q<bQ<f!sy&!vY9!$khFA!t=&?!t=38j!s=,!$ow/!%@E$S<gQ!$hf7>O!$ok72!%@H$S<h!$hf'S<i!$hi8C!$oqF!x|1B!x|o>!x|/j!x|>k!x|CD!x|B@Q<k!x|@B!we&@!x|:k!x|/k!sy&!x|3!vH0C!vHo?!vH/l!vH>mQ<Yf1!vH51K!#;;$S<n!vQ&E!vQBAQ<m!vQ@!&{;%6!&{;11!vQ'm!vQ/m!sy&!vQ1!|GGE!t5&C!|G9C!|G-!|9;B!|93!{w;G!{wF!xO+E!xOoA!xO/o!xO<Q<Yf3!xL86!xL%p!u@&H!xLBD!u;&F!u;oB!u;/q!zd>r!yo@F!x`&D!x`14!yo'r!yo/r!sP%!yo3!v?57!v?%s!v?&I!s5%t!vB>E!vB&G!vBoC!vB/u!vB>v!vB@!'#S%6!'#0$S<w!vE+5!vE'v!vE/v!sS%!vE0!}4G!#ZI&G!t6&x!}74G!}7FF!}7%S<y!}:EK!w_%z!w_1S<{!}@1S<|f0!xR39!sb%}Q!se3!xF0H!xF&J!xFoF!xF/~!xF==0!xF@J!w6&H!w6%=1!w6+8!xF&=0!xF-=0!sS%!xF1!uc/I!uc&K!ucoG!uc-=2!uc>3!uc@!'&A%6!'%v$S=4!uc+9!uc'3!uc/3!sS%!uc-!{%GM!t4&K!t4&!#9:4K!{%FJ!{%&=6!{%EO!#6{4S=7!z~2=8f0!wm,!#li&M!wmoI!wm/9!wm<!wj@N!v\&L!v\&:!v\+<!wj&!u/%N!u/oJ!u//;!yv><!y5/<!tv%!y50!uK9!'+q%6!'+N$S==!uK+=Q1R!#hV$=>!sH,O4S=?f!&n>$2!s{0!sa3!v-+O!v-oK!v-/@!v->AQ<4!v-+A!u7&eQ<?O1!v3D!%lr%6!%lr1>Q!v$%!%lf&!{<%ef0O1Q=?Q<PQ!#W,&8jQ=>!#V}%8i!#V}18j!#V}'=>!#V}%!#Vx%=B!#7h&L!sP$i!18?&<!sm$dO3Q=>O3S=CQ<TQ1=Q=>!|}$!u=9R!u=&P!xJ&D!u@+@f0!s?,O4i2\1b!xA$\f1Q8jf0O6!s{;Q!s{&!0em$S=E!s{+?!#3J%!0f/&g03W3S=F!#4EC!'02%6!'/g$S=G!#4E3Q!#4EEP!#FYJ!'/SAf@Q9S!{@1!vW-!t_&P!t_5!1+{,AO3S=H!#<{+A!%'3$=I!ty&O!ty/S=J!sl$h!1+c/!si$K!sH'L!u@1j!u@&T!#6\6MO2S=NO2f0Q9SQ=JQ=NQ<gg03WMS=O!#Rw&MQ2Mp-0f0g03WiS=PQ6pn0112\!%=w&i2]1e!v1$]Q1PQ2Pf0O6S=QQ=Pg03XFS=R!un3BO3S=!%3Z+fB!un&!wi2f0O!&rp$Zi2^3Hgo!t4$^!t}$LQ=MQ<h!$r_%!v`-8;O2S=UQ8<O3S=V!sD3>O2S=W!%4I$=X!sD3AO2S=Y!%4F$=Z!sD22aO2S=[!%4C$=\!sb3EO2S=]!%4@$=^!sD3HO2S=_!%4=$=`!sD3KO2S=a!%4:$=b!tF3dO2S=c!%47$=d!s_0NO2S=e!%41$=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=mO2S=n!t/27oO2S=o!%4V$=p!sD3tO2S=q!%4S$=r!sD3xO2S=s!%4P$=t!sD3~O2S=u!%4M$=v!um32O2S=w!%4J$=x!sA06O2S=y!%4D$=zO2S={O2S=|O2S=}O2S=~O2S>!zy%VQ=m!#5>%!{V%S!&G&$1=!sy%f0!x|$!#4g$S>1p+01DQ=Uf9Q8;!&|E&XQ8;Q2f!~@%O6!t#$XQ=l!t#3>!t#2?!t#,2p+01@Q=Wf9Q8>!t#->!t#3ZQ=k!t#3A!t#2B!t#,3f{Q=Yf9Q8A!s|-A!s|3\Q=j!s|2!&R0$!s|-C!s|,4fwQ=[f9Q2a!s|,2a!s|3^Q=i!tz3E!s|2F!s|,5fsQ=]f9Q8E!tz-E!s|3`Q=h!s|3H!s|2I!s|,6foQ=_f9Q8H!s|-H!s|3bQ=g!s|3K!s|2L!s|,7fkQ=af9Q8K!s|-K!s|3dQ=f!vv3d!s|2M!s|,8fgQ=cf9Q2d!vv-d!s|/!tq2N!ss2O!ss,9ffQ=ef9Q8N!tq-N!ss-!%9439SQ=pQ=~!t42!&av$!t4,7r!t4,:fbQ=of9Q7o!t4,7o!v#3rQ=}!s|3t!s|2w!s|,;f^Q=qf9Q7t!s|-t!s|3tQ=|!s|3x!s|2|!s|,<fZQ=sf9Q7x!s|-x!s|3vQ={!s|3~!w-21!s|,=fVQ=uf9Q7~!s|-~!s|3xQ=z!x+32!s|24!s|,>fRQ=wf9Q82!x+-2!xy>6!ss29!ss,?fQQ=yf9Q86!ss-6!xy:Q=Kei2_2_H!sf$_!#>X$f:f1g03XeS>@f1Q2fQ2gQ7\f0O5O2i2`2Hr!sU$`!s+$0!ss'i2a3HmspB212a!#=%&b4__rc!s4$!#DC$ai2c4Hinv!s4$cf1f0O2n211100001012!s/$0!#J4$Zi2d3Hf!t>%d!sSEe2H!1Bj$e!sRC!s+$1!sL'0!sL-122!sL$212]i2f5Hacc!uL%fi2g4Hac!uF%gi2h4Hsok!s4$hi2i3Hfb!s3$ii2j3Hv!s3%ji2k5Hpin!sk%ki2l4Hsc!'28$li2m4Hsc!t>%m!#T#;!%\%4Q8`Q8aQ2PO1Q8eO2S>AQ8hQ!%YQH>!+h$%!%Y44>!+gf2!%Xc2ei2n2H!vd%nf0O1Q2vQ8mO1g03Z6!%]C+3!%]C$2O2S>B!%_g%3Z]S>CQ1nQ!s9&!$IJ%>BO2O2Q!sA%8d!sA/8d!#_8H9!#In%7!#M}0!vK+bQ!%_0-6!tk%5O2S>DO1S>E!%_3+6!%_3+>F!vq;7!vq5!+5z=66O!#s\7>!+5zF6;!#sVFn!uS,5!uS%4O2S>G!vj%<TQ1CQ6PQ>DQ6VO2S>HQ1C!t7$Cf0Q1V!sd,7!sd%6O2S>I!sS&JO3i2o1z!t?$oQ=O!st&1V!sw,K!s-&L!t#+!t>$!si'Mf0!#4T%oS>N!si4PQ6V!sP&OO2!s0$Q>N!u-&1l!sz,>M!s\'If0!sP&!t#'!sU&>D!sU2f0!sM1!#SR$>HO2!tM&!z\&[=Q>DO1O6Q>Og03[^Q6V!s5%Lg03\CQ6!uf'3O6Q>Kg03\jS>PQ!us$!$[j~!$[jw!s%%!vJ$!s%$2YQ7Lg03]MS>Qg03^9S>R!$1_$^bS>SQ1CQ39O2S>TQ!s?$Q!s:&!'US&S>U!s9'!|h$VO3S>WO3S>Xg03_KS>YO2Q!$],%O3S>Z!%7S,`7S>[!s{$!s+$!'=B%f2!s6&!%7o$3O2S>\f3!sE'O4O4f!'=o'O4S>]!$]zB!$uG@!$}$&!%7d%!1i1%2S>^O3S>_Q7XQ7W!$]s&>`!%7L+!%#xl7WQ:w!tO'XO2S>a!t?+bQ!%9095O6S>cO7S>d!tbZ:z!t&;6O6S>eO7S>f!t&[!t#97O6S>g!v+A>^Q7XQ!$b/'O7S>h!tT,!v}\!%'i$>_Q!%4@$!%45%:!zU%iO3S>j!'Cw'!tm@jQ7XQ>i!tm+O8!s$%!$cn@i2p4__x!#7h$pi2q4__x!#4M$q!s+$Li2r4__p!sH%ri2s4__p!sH%s!}r61nQ3Jf!%=r$>k!'Oz$>!%`y$kQ1lf3O2f4O2S>!0#1+f2O2S>nf6O2S>oQ1jf8Q1nf4!$_2%S>p!sQ+!#8o$f4f!~5$q!#7O%rO2Q1nQ>r!#6\$!%Ck/!s+2!$e{&p!s+$q!s+$L!s+$!1_2$sf0Q;WQ1n!#9{%TO!1my$!%?g+6S!sA,fNp+04gp+06Kp+06LO!$e4$!$fZ~!$fZv3O6g03`UQ>Dg03a3Q6UO1O2g03aQQ>DQ6U!$r\~!$r\u!'N/`W!$yq+6UO2S>sO!'N2A6z!'N2/!xh~!xhu!#@/&EQ>KO3S>teQ>t!#@P&!1Wi$!#FtD!'2<%6:!#Ft:f!%~d,9!#FW%S>uO2S>v!#FZ:!'2f4>v!#FZ=!'2W9>v!#FZF!'2WC!#Da&wg03b4S>xQ>J!uI,7!uI+y!|F$bVS>zQ1kQ>JQ>y!#4N%yQ>JO2Q8b!s<'O3Q8b!#Fs/8!#Fs$7O2S>{!#ET$!t2+8!t2+|!&+:$!t0%!se/9!se%8O2S>}!#5t%~Q>u!tO&uQ>~!#L4=<!#OB3f2!wb;!+:A3f!-f2=6!+:18f!-f18!$G>0!wL1S?0!%G@&!ul,:!ul%9O2S?1!ul%?!vV-:!vV'?3O2!#GC~!#GC}!#<U3!#GO+Q>Q!#G+/5!u~$4!s:18O2S?5Q>XO3O3Q!#F}0!#5|'!#Fu-!#Fe$4O2S?6!#Fz15O2S?7f5!#Fz1>\O4S?8!#Fu`4Q!#F{'>^Q:yO3Q>iO3Q:w!#G9&!#Ee$!2/p%2S?9!$~-&!xP$:O3S?;!#7U&!#DSX!#D8B!tQ&7O2S?<!#8y,S!%3l,S?=!tL[!#H%;8O6S?>O7S??!t&C!u6@?9g03c:S?@Q?!%AH&S?A!#Ja|>^!t4+B!uS;9O6S?C!wz\!s|::O6S?DQ!%+'/!sQ:;O6!#GY&!#G]D!#GU$!#GM$i2t4__x4!s4$ti2u4__x5!s4$u!#Gi$!#Ga$!#GY$i2v4__p!sT%vi2w4__p!sT%w!~LB!#5L&!#ab$!#8k&f2!{a&EO2Q1jf6Q1kf4!zL%!%$?$mf8O!$'3%f5f6!%t5%kQ1l!~%%Ff;!sa%=Q1nf!%iY$O2f?!#Gm=!#GyBt!s+$u!#H,4!s+$v!s+$wf0!#?@F!'e`%6!'e`38h!s=,!$Rw/!'@2$S?G!#:&8!1Xh:!'@5$S?H!$Rw+?I!#>k8!'eNC!%1t+XO2S?J!#Jo+Y!#Jo%S?KQ3YQ6Rp,1S!+1/-z!sL+!sV'!sm$fNp+026p+04!s~$Cp+06Pp+06QO!#Dy$!#EQ~!#EQui2x2W!#`W$x!$cP$nQ?3Q?2O2Q8n!&9,/<!$62%>!$62Z!vh$;!$tn$1C!w&&;O1Q!$y|0!$6'0?LO3S?MQ8xQ2UQ8yQ9H!&<$'4S?NQ2YQ8og03caS?OQ:IQ1g!$s\'!sO-P!sO%!sn%g03do!sD'!sL/Q!sL&?OQ:AQ67Q5<!&&d,!-q4$?RO4S?S!sP-BQ?R!%~u$?T!tM:U!sU-8Q1ZQ58Q8zQ9EO1S?VO4S?W!sH'!tR/8Q5@!sQ'FO1S?XO4S?Y!uB2eaS?Zg03fSS?[Q5vg03gaS?\Q6UQ:7Q?X!u4$qQ1xO1S?]O1O2O2S?!u#$_Q!sY$Q!sT$g03hoQ?V!&%a$2S?`O2S?aO4S?bQ!&?G+?cO3S?dO3S?eO3S?fO3S?gO3S?hO3S?iO3S?jf8!0__&CQ9KQ?L!&A2'?L!v8+2S?kO3O1!&A7,<Q?LQ?NO4eS?l!zB&?MQ?PQ?ig03j=S?m!sQ'!z<$3WQ1[p+03M!%F[~!%F[}!%pd+lO!%?<~!%?<{S?n!#W@~!#W@~!#W@Y7XQ;5!#W5B!+;3%WO2!#W=~!#W=|S?o!xE7!+8>$MQ5mO1S?pO2!+8C+!s4$!+8C%\Q1]!s7$S?!%~01!+8H/?p!+8H2!+8E/!sb0!sC$!yl~!yl>!#D=2!yW3!#njD2O2S?rf2!#Nn-S?s!#nm-!#NsAg03kY!#H]e4O6S?t!#OiA6!#Mi+1gO2S?u!%ZZ+!#MJ:c!szG!#k$-4!#{O$!#jK'7!#Llw!+:_'!&5\O1!s%RqO1!s$aS?vO2!#Si+>aQ;C!v;+Q>e!%^sJ!w,5!&dy%!%^{&!#MmM!#MK/!{j2g03l=Q1jf2Q1kQ;>!y>$!#L1$3!s8&48!#H_$!#LY%?v!#M@$4CO2O2f5!#Hp%Vf2Q3WO2Q!#3/2!#LE3!#m:249Q1kQ45p,1SO2Q3T!+3u&Sp!+e>&LO!uR%!+=+%!s+$!#6V~!#6V?i2y!&+}&!$1f$yi2z!s8'!$K>$z!s+$JS?w!#<A~!#<Au1!%[h@!}oV!%so%!&+v01ZO2S?xO3S?!&5]'?z!#YaAyQ7XQ;6!#4p+!{f@!t5$j!%gW$1Vf0!tB&{O2S?|Q1nQ?{Q;>!#u9%12Kf0!z>$!x@%!#n9~!#n9v:Q2@Q7M!2CR$?}Q?}!#T;%1?Q?}O1S?~g03lWS@0!#HD%=!%R#2?!#Ow_<!#Ow1<O1Q!%2~>@1Q:IO2!#3t$!1p:'O4g03m]S@2Q?}f0O2S@3!%8h,n?S@4f0O1Q9KQ@!#NX+2O3S@5O2i2{2bs!xm${O2!#KT3PO4eS@6!#KT,QQ?hQ6^!#LN%?kQ?k!&fE/!s^%Q!s^$7!s^-SQ?gg03o<S@8!sQ+!+b|&Q69p+01Z!$6^&9!v4$!$5R$9!$5G+!~w~!~w~!~w:!#hWE!~Z+5@O2S@9O3S@:Q?@Q@:!#HQA!~--!vd$!~+$!sl%;Q@;O3!}w~!}w~!}w/Q6P!y?$\Q1]Q26Q5_Q3f!+NS$@<O2S@=O2S@>O2Q>!sO$@>Q6W!#bY'Q69O2S@?Q1n!sC%O2S@@!#=G$!s<+!t&/5_O2S@AO2S@BO2S@CO2g040PS@DQ@?Q@@!s+$Cg0419S@E!s4$?Q6]p-0Q@?O2O3Q6Z!wQ$CQ1nQ1C!$kv'!s4$!}d$41_Q1n!#e6$O!%Ak$S!sK%S@F!|5%!$<b%69O2Q@>Q@Bg042=S@G!t%'!s%/\!t50!s19\!sS&!s~$g042cS@H!t_+3FS@IQ1\!tb&4O2i2|1m!sc$|!s+$WS@JQ1]Q1]!ti&1]O2S@KQ@=Q@AQ!tg826!tgE!sJ$!tg+Q!tb'Q@IQ26!t],!tX1L!wp%!sZ&!wy%MQ@<Q5_g043jS@N!%KN%!s%%3fQ3f!tO:6[!sm&3ff0O!#|p&2S@OQ5<Q5_Q@MO<OBOBS@PO<O6!#4K~!#4K9!#QH$!zS%Q!#QC+@A!#QC'@B!#E/&S@R!s/'S!#Q>/@A!+b`3@T!#QA/!sk,!#QA$S@U!#5n>@RQ:nQ7;f;!&Pj$@VQ76Q:pQ71Q:qQ6{fG!s?&WQ6ufK!s3&X!#B&E!$<wR;:O7S@Y!$;-e!#6p'S@Z!sVA@:Q7X!#KL,<O3S@[!$:v,!#BbG;0Q;?O2S@\!#4a+1Vf1!#7k%!|r$^Q1nQ@]!+u;&vO2S@_!$97/!#81'p+04oO2S@`!t:$9!#6G,P!#6q,!#7'$!#7O$!#8?~!#8?Vy!s+$!#JD%O4O3O6O8Q2@Q!#CB-?~Q!#C56@1Q:!|4$aQ67O2O1Q5<O4Q!#A`+Q!#A[/?RO2!#qZ$!#AM9SO4eS@b!#@m,UQ?fQ!#ev469!#ev$?nQ?oQ!#LI~!#LI~!#LIs!|\-c!|\H!#L0V@;O2S@d!|3$;!#K~~!#K~~!#K~9!{ZI?T!#JM5!{\%@5!{E>U!{E$e!{E-WQ?eQ!#I/,!+N=,6;!#x{';O1fv!$Vj&!sB,!#E['!#Le&!#IH~!#IH~!#IH^:yQ?@!&Qb,!{,@S@f!vU+f0!vM%1!s>$gf0!#}0+!#I/~!#I/~P!y4/!#I618O1S@hO2S@iO2S@j!#I6$!sV,@j!#I=/!s?+O2S@k!$$v+!sQ%O2S@l!#IK%!sC2!tF/28O2S@mO2S@nO2S@oO2Q@DQ@kQ@l!s+$oQ@E!s/$k!#IH&k!#IHA@F!|+7!#GI&!u',Q@jQ@nQ!#I6^!#HN'@KQ@iQ@m!#HC_!#Gj'@MQ@hQ28Q!#GZM@OQ58Q28!u^&28O2!#GJ&p!#GJ~:h!#G2&!x3$q!#G2,m!#G2+n!#G2+r!s/'s!#G20m!#G24t!#G20n!#G22u!#3p_@VQ@r!#GC-Q@WQ6uQ!#G5w!#4OB!#F6/0Q1cO1O3S@v!#=C'w!#ng-!t5_!$[/,S@x!#G:L!&?i$wO2S@y!~6%;!&?r%!$Y1$S@z!#F{0!|z&\!$45$SO!#h:$!#F~~!#F~~!#F~^8O2S@{Q1Z!#F~$8!#F~>V!#F~AWO4eS@|!#aM0dQ!#a#/YQ?c!#>q-!+eM,!#5k$!s0'fu!#>q&!sB,!#>q'!#dH&!#>q~!#>q~Q@fQ!#=K$!$;_&!#=K~!#=K~P!wf-!#=,'!s8-!#=,0!s?'O2S@}Q1n!sc2S@~!#=,%!sC3nO2SA0!#<o%}Q@~Q@}QA0Q@E!s5$}!#<o&}!#<oE!z&5!#<o&!tm,!#<o&!#:>~Q:hQ@qQ@sQ@tQ!#9#~!#9#o!#s`@:!&q1/SA1Q@wO7SA2!#8o'!#7~K1kQ1yf0O2SA3Q@yO2SA4Q!#7o4!wz$!#7o%RO2SA!'%[$!#7r~!#7r~!#7rW@{Q5@!#7gEX!#7gAYO4eSA!#r6-!$@5'!#73&V!|D-?]O2SA7!|w&6Pf0Q@_O2SA8Q6Pg044OSA9Q6U!$]j+<!wn%;O2SA:O2Q!#]/&012oSA;!t3&!sU+;!sU%:O2SA<!t5+!tS,<!tS+=!tH&>QA8!sw,?!sw&!tr'f0Q6PQA:!sS&@!sP,A!uV,A<!sE$!t=&A=!%L1$!sM%B!#F%~i!#`>'AC!,K:,!,Io+@_!#F%'AD!s/'E!,K:0!,Io4AF!#F%0_!#F%1AG!#4$bAD!#4$>!s%%!$8/8?r!$_I&AH!%#@h?:O3SAIQ7X!$_]2?9O3SAJQ>i!$2d+!$2_H!#vt0!z/%KO3SAL!t5,AJQ@[!$2s,!$Y`L!vB,!$y\%!$XH$AM!$Xf'2O2SAN!#FJ%!xz$Vf!{_'O!sL&2f3O2SAPQ!#fj4!$2O,q!%[S$[!#F~+!#6?+fQ!%]2%!#69~!#69~!#69'!~C$!}|%SAQg045]QA<!}q7!}_/!}}5!#DP~!#DP6fE!#o[$ARQ6mQ:rQ6u!$^u5!%1M+Q!%0]D!%/jD!%-PD!%,nD!%+b`g047<SAS!|z$9!$=J$>_!$=?'`!%'|J!|c/!s+$!$<\>!vh$lQ>mQ>oQ!%&j&g047_SATQ3QO1Q>q!||%>qQ!'ym$!$<:1!$<F<!%&`8?JQ?K!%&Q,X!#`A+fS!$^A'!$^<%:SAU!uS$!#J0-!{j%!#hW~!#hWd2O6!}6$7!}6&VQ>!s4&!#<&}ACQAEQAFQ!#:k~Q!#GmW!#Fy,!#y^\AL!#gG'!sS?!#:/$!#yMQA4!#N_+AO!{Y%AO!#9>5Q!#H%~!#H%~!#H%33SAWO6Q!#Es$A<O2SAXg048<SAY!#8x9!$|<~!$|<i!#8q~!#8q~!#8qE!$:O&qQ:QO1SAZO2SA[!#8w0!sf@!%DJ%!$Qq&!sl%\O2SA]!|;-!#9\~!#9\+QAZ!#9R-A\!#9RbQ!#8y5!#zR~!#zRj2!}:,7O2SA^QAYQA7!$%D~!$%D~!$%D8!#8dw!{b%!#8dO!{O0!#8dMAZ!#8d-!zk2!#Yz-!$wz%O!#jk/!zK~!zKv1n!$p^%?_O2SA_!s4'aO2SA`O2SAa!#Y&3bO4SAbeQ!+2w$?MO2SAcO6!s$3!+0n+!s]$!$tA%NQ?jO3O4SAdeQAdQ!+2x1=Q@1O3SAe!sV'b!s/'Y!$u43!$uF'!$uq'S!sJ4P!tF,!$t+'!s$1SAfO3SAg!+2q0=Q@1QAgO4SAheQA!%}I$J!%ik+@!%}I$Ai!+2l7!,?Z$SAj!%}I$Ak!sG6AO2SAl!%}L$Am!sG52!wI$n!%}O$Ao!sh6EO2SAp!%}R$Aq!sG6HO2SAr!%}U$As!sG6KO2SAt!%}X$Au!tR6dO2SAv!%}[$Aw!sh6NO2SAx!%}a$Ay!sG57oO2SAz!%}<$A{!sG6tO2SA|!%}?$A}!sG6xO2SA~!%}B$B0!sG6~O2SB1!%}E$B2!ts62O2SB3!%}H$B4!sG66O2SB5!%}N$B6!u~6SO2SB7!%@S-SB8!sN59sO2SB9!+2^$B:!'rv$B;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2fpQ9SQAkQBIfl!s1$mQBH!+2t$AoQBG!+2t$AqQBF!+2t$AsQBE!+2t$AuQBD!+2t$AwQBC!+2t$AyQBBfS!s1${QBAfO!s1$}QB@!+2t$B0QB?!+2t$B2QB>!+2t$B4QB=!+2t$B6QB<f>!s1$8QB;p+067!s4$:!+2^$66!+2^QAi!&;h/@!$[c_=!$[c1=O1Q!&b0>BJQ!+2=4Aj!t`&BJQ!+2,4Al!sD-!+1}3An!sD-!+1m3Ap!sD-!+1]3Ar!sD-!+1M3At!sD-!+1=3Av!sD-!+1,3Ax!sD-!+0}3Az!sD-!+0m3A|!sD-!+0b3A~!sD-!+0W3B1!sD-!+0L3B3!sD-!+0A3B5!sD-!+/p3!}U$!sD&!+064B9!sb-!+/xOBKeQBKeQ:LQBJ!zN%:OO3SBLeSBMQBLQ9SQ!+#e$!+#D$!'~y0!zE&!+7/$BNQ!$6:'>O1QA\O2SBOO2SBP!s[1z!s[-Q!#xh+!s[,RO2SB!2e\0!{D$2SBT!'Ks%=!'F:$BUO2SBV!#4;%WO2SBXO2SBYO2SBZ!+$=4!%-{~!%-{~04oO!'NJ~!'NJ~!'NJ~!'NJqQ;=Q!'s_1!w>~!w>~!'s_+BZQ!'s_~!'s_|Q;GQ!'oX153!{k~!{k~!{k~!{kxLQ;Nf0Q!'l=+!w?~!w?~!'l=,BYQ!'l=~!'l=~!'l=7T!{o~!{o~!{o~!{oxPQ!'h~5T!{r~!{r~!{r%BPQBX!s/$NQBO!{r~!{r~!#E>+\!%Vg%!$I72!'i,~!'i,~!'i,~!'i,~!'i,h!$PH/!$P-E!#d2+!'hwHB[!'hw-!$P&$nf!#K;$!#ke3LSB\f0!#LV/\!#Ky$]!z+~!z+~!z+2!~m&SQBW!s/$QQBR!z@~!z@~!z@kA1Q:|!$Wb-z!ynI!yk+QA3f1O2Q!+Hp6!#4d%z!#4d0!$F+0!#=i~!#=i~!#=i~!#=irB[Q!~6+y!wG,!wS~!wS~!wS4!~3&V!+#z%BTQBU!#=z~!#=z~np!$@%$tO2SB^!s3$p+06!#Fx~!#Fx~!#Fx~!#FxuUQ!'}70!04S$!wI~!wI~!wI&!'}4/O!'}81Q!'}3'A!#kY_>!#kY1>O1Q!'s8=SB_!'}/$B`!#}'$B`!'|^9B_!'}/$Ba!sO&a!sO>DO2SBb!sO&b!'}/9B_Q9EO2SBc!sO&c!#~N%!sO7FO2SBd!sO&d!sO>GO2SBe!sO&e!'~%4!#hF$feQBfeQ;_QB_Q!'`L$!'i3=!'`g+EQA\O4SBg!s@4F!s@&hQ;!4~t,SBiO2SBjeSBkQBjQ;iQ!'}F'B!xW`?!xW2?O1Q!'N>=!'}B$BleSBmQBlQ9Sg049NSBn!#}'%A!'Lab!td$@!td2@O1Q!'LZ>BoQ7eQ;mQ2Mg04:\SBp!%x3%1!1hV$!5;E$BqO3SBrQ2UO4SBsO4SBtQ1jQ!u4-!sp-QBp!%x-&sO3SBu!s^&vO4SBw!s^A!%x1$!t>%x!s^&yO4SBz!t>B!%wr$NO3SB{!s^&|O4SB}!#m2%~O2SC0!#m$$!#IK%hO!3O:&1`QBq!$\o%!#7P%!#7J$!#7V%!#G'~!#G'g!$YI;!%jL&1Q?sO4SC1!#GCC!$YeU!&TT-!&8G%NO2SC2Q?xO3SC!$YW3!t3^!$yq-!5Cq&O3SC4!t24zO8SC5O8!tDC!$HV\C!-sn'?t!#QqJ!vJ0yQ?uO3SC!%9p'8SC!$[tNL!$?A,!{:%Vf1!$wd$2Q6dQ>n!$aN%C8!s/%Q1jQ>nf3O!/5d'Vf!%7d%!$b&&C9!$?Q9L!#t>'Q1`fLp+051O!$Iz-!#>H~!#>Hog04;hSC:!/8v'C;!&&++1_Q1lO3SC<O1SC=!s<'[Q1VQ26!sE$`O2Q6P!sd,>!&5?+SC?g04<ISC@!sF,AQ6!&Z|+QC>!#;d$C>!sE$!w?,Bg04=0SCC!s`,DQ1n!t`&2SCE!sk$!s7$!sk%k!sk$!$W4,SCFg04=WSCG!sk,HQC<!u='`!uS$!sS'Ig04>=SCJ!sS,K!sS,C>Q1[!sS,L!sd$!s=%CQC:!xx$5!s[$M!v],5!v]'NO!,Mg&!yH$V!%5]%1W!s^-OO2Q6Q!v\/PQC@!sG-!#~]$!/<g$SCRQ1jQ6gQ1nQ6Q!s:$!un,SQCC!s_-TQ1n!tZ&!#@5$!s4$6Q!vT%!/D+$!sd-UQCG!sd-VQCN!u{'O!vP0WQCJ!sO-X!sO,6Qp,1S!sP,Y!sa$C!t:$Cf5Q6]Q7CQ!/4E$!u1%QCReO1SCZQ!%-6,!sA%SC[f=!sY0!yA%Q6leSC\O1SC]!yh+!&@I$nf8!sK&SC^!#:c&!#:W-!#:QE!$Y/E!&BX<!&nR'4>cSC_!&Mr0;O2SC`!s:1:O2SCa!s:%g04?OSC!,6E$4@8!sG$!1xT'CcQ?4O3SCd!sb'7O2SC!$4Y%!&OC'g04@YSCf!s1%ABSCgQ!%ZA&ChQ>VO3SCi!tS&!t:$QCc!sx'<O2SCjO3!sE3?5O3SCk!s='eQ!t-$QChQ>UO3SC!{S$m!tX'!'u'%!&PE?!&$P2!s<16!&$`%6O2SCnO4f6!&PR2!s[-!sa3?7!sW1f6!sO'\!s1+?6!sy1O4O4!#>TXg04AkSCo!#<-U!$To$!w_$pQ?@!&q^+O6SCq!#<9HC2Q?@!#<9$g04BOSCr!s=$p!#?k%5jO2O3!s3&3UO2SCs!$qJ-!#>V{!#A:%~O2SCt!t>&SCuQ?>!&&bE!s=9!w'WC4!vx4v!vxJ3!vx+Q!vs&4Q:yO3SCwQCtO3SCx!vfL!u1W>^!u14y!#Dl_Cs!sw0!xjZ?C!t4A!vP&2Q;5!&Z-%!,%['Cz!tD]BQ?D!$z=YBq!{j%w!$g-+SC{!&Ts-!$]xSt!s+$ui2}4__x6!s4$}!#Ee%B!$^:?!s%+CNQ=P!#;o&|!#</$f3!#>c'f6!&uW$!#<;&Q1jQ?Ff7O2QC<!s`-}!#@d&Vf5Q1ZO2!#C&'f3O2f7!sh/!t1$4Q1lO3!sh+!s<&7!s<%1jf<!#Ov$f7!,+~$C~!+tz%!#<Y+7O2SD0f!#B\%!sQ$!#PH'!#G^'!s+G!&UhB}!#HB$!s+$!$s;+!#dD$_!#dD$D1!,E~$fI!#CB$D2fCfIfB!$sX&_fJfHf@fOf]p+02>p+053p+06X!&Rl&i2~7__sat!/G'%~i30!s7&1pB2130i31!s7&2!s7$1i32!s7&3!s7$2i33!s7&4!s7$3i34!s7&5!s7$4i35!s7&!yu$35i36!s7&!z$$36i37!s7&8!s7$7i38!s7&9!s7$8i39!s7%!/J9$39i3:!s7&!tx%:i3;!s7&!tx%;i3<!s7&!tx%!#Jc$Ji3=2H!sZ%=i3>2H!tc%>i3?2r!t'%?i3@2q!s2%@i3A2H!tT%Ai3B2H!tq%Bi3C2H!u6%C!sh'D2H!uj%!#L1$0i3E1q!s7$Ei3F2H!v@%Fi3G2H!tc%Gi3H2H!u$%H!tc%!sa$!52O%!#Nc&Q9KQBoQ:IO2SD3!&7r'kQ1VQD3!zA,O2eg04C2SD4QBoQBrO2e!'ZN$g04D=SD5!#Y%&sO3g04DZSD6!#YJ,g04EdSD7!sL-SD8O4Q!sv%D8O2!&oM,101eQBteSD9Q9SQBwQC0!#YV+68O2SD:Q1kQ5t!#YQ-!#yV~!#yV~!#yVJ!,2;O!%3^&F!&j@&7O2O3SD;!$$jO!tz&!,2&'1VQ;I!sr%!#z'8!$AK,5!#l=~!#l=|SD!$w@~!%#%~!%#%'!yx]K!#>KN!yr+5s!#>K3!yuQM!#3y%;I!sr$!%><2!yu,!$D%,8O3SD!xv%9!x--P!xX-!xj%!y6%!y~~!y~X!%Gl1!#7;6AO2SD>!||&SD?!#7>&>!vC,O2e!#6A%Bu!#79'Q!#74+vO3Q!#7//Q!#7&+vO3SD@!#7&+@!#7&5weQ9SQBzQB~!#iW,VQ1WQ69!#>\%A!&P9$DB!#90+A!#im3!|Ze6b!tA'Q@?!,Uo+DA!#AW0!#7jq7JQ71Q7KQ6{QARQ6ufIQ7EO1!#jA?!#j+~!#j+$C2Q@9O3SDC!#K?2!#hh/!#fsZ@^Q!#fX'!#f6FDAfBp+052!#f6/Q!{m-!|#%!|9%!}A~!}A^JQC:!{;,DQ!#ey'69!#ey+DA!#ey$!sN+E!#bC,DFQC@!sA,G!#et/DE!#et$DE!#et0DHQCC!s[,IQ!#ed-!s[%k!s[$!#b6-DJQCG!s[,!#e2,DA!#b5-DLQCJ!sN,M!sN-EQ69!sN,N!s_$!s=$1CQCMQCPQCQQCSQCTQCUQCVQCWQCXQ!#b]0QCZQC[QC]Q!#aQ~!#aQ8!'0N1!'0C'!#_9'>TQCi!#^~,!#^|;!%OE$!#^<;4Q?6O4f4!#^<,4!#^<+4!#^10!$=zYCu!&[10!#ZcQ!#YuIDCQ?@Q!#YYNy!#VYY>gQ!#W?a!#]i-!#VW-!#VSW!#V?E>mQ!#UN-4Q5@!#UN-!&]P%!#UN13!#UN2jf8!#Tn%5!&]s$!#U>+?Ff:!#U4'5!#U4M!#U$<!#Tt2!#Tg$D2fI!#TY-!#TW&!#TR&!#6;$!#7I$~pB21!,c'$!&]2$!&\~$3!#PS$!#Pe$!#Q0$!#R+$!#QN$!#Q`$!#Qr$:!s+$;!s+$!#Rh%p!#P}'3>!s+$?!s+$@!s+$A!s+$B!s+$C!sJ-!#R8%!s2$E!s+$F!s+$G!s+$!#QyD?TO2SDO!#Qy1O!#Qy/!#Aa&x!#Aa6y!#Aa=yO3SDP!#Aa+P!#Aa5z!#Aa$}!$@r%@?Q1kQ5O!#QW~!#QW~!#QWV!,n/,@Z!#IxP1Q@^!{X4L!$sp-51!$B@~!$B@~!$B@{!#P[~!#P[e;!#h$W5N!#P[a@!#6b%1!sq$!#PZ<!$vJ'54!yp0!#PV~!#PV~!#PV;8O2SDQ!%q2$!#5p'Q!v<,!#5p,{!#5p6|!#5p=|O3SDR!#5p+R!#5p5}e!$F_%SDSO4O4Q!,=b'!ss$2YQ;nQBs!s/'v!s/'y!s/'|Q;oO3O3SDT!s,%UO4SDVeQDVQ8nQ!,<ICQ!,<DCI!$@l_F!$@l1!s6+p!+Zd$!,9xCf!,<O1!,<@6!,<6<SDWQ7e!ut%Q7e!uo%!$Ae$O4!&Fz+SDX!vo$r!sS7AQ67O4Q5<O4SDY!sN<?T!s{4Z!s{=8Q1ZO4Q58O4SD[!sN?5@!sN+\!,:D$D]O3SD^O3SD_O3SD`g04FASDa!x8&1V!$1i&!#LJ$b!#W+%cQ!'V\%WQ3JQ3XQ!09z+Dd!sR&eQDbO2!s@/fQ1h!'<o'3f!,9E,Dgg04GRSDh!&&]%D!t5$i!$S?~!$S?u!#7e2!'4iPYQ:wQ7Y!#Vj&!#739Q1!0Pc+!vz+f!'4s~!'4s|Dj!$9@&!yI%k!#Uf'!$9,,1_!y_%!0To%!sP%l!#Uh-m!$9,&!sB%n!#Ui0l!#Ui%l!#Ui1o!$9&&!s\%p!#Uj0!+-U%Dl!#Uj1q!$8z&!s\%r!#UC,b!#Uk/s!$8z&!sO%t!sO-l!$8z/Du!sa$C!t:$CQC;QC?QCAQCBQCDQCFQCHQCIQCKQ!$<s3Q!|{+v!#Y@+Dd!vW-e!#Y@$!sN+w!vV/xQC@!sA,y!vU1w!vU&w!vU2zQCC!s[,{!vT1w!vT&w!vT2|QCG!s[,}!v&-e!vS0~QCJ!sN+E0!sN-wQDd!sN+E1!s_$!s=$!#Y@ZfEQC\O1SE!#~^,@!uj$f@!ui&SE3fM!sL&!#>2+fH!sL%H!sL+5!#Z4Y!$<SU!#Z:4!$<Z18|O2SE6!#ZE&j!$:o2CaO3SE7Q>T!$<,1Q!$;b:8}O2SE8!$;b'!t'+!sE&{O2SE9!t64eO3QC!$V{,!$;d'!u+1!sW+E6!$<l+!$>i&Ca!t[-T!sp,!u%4E8!sX,!s/&dQ!$=-&!$=05SE:!$=59!#]+2!s61:!$=5%8O2O4O4!$=['!sF,!sV9:!sV%!$=XA:QCnO4!sk45!sk&9!tC&3!sc:!sL%7O2!sj$!#^o/SE;!#jKY!$<}J!$;<%TO2SE<!$963!$=''lO2O3QCt!$<x,SE!'g/Z!'Az9<O6!tzH1Q2]O1O2SE>Q7XQ!$VC'O7SE?!#a[~!&3P'!vB%E<!$9$$7YO!$<h6?9O3QE>!vP0@!vPZ!$@MK3aO2SEA!#?r'!s^?EA!v]4B!v]~!v]$!vW'?x!vR8>^O3QEAO3SEC!#e^K!vRc2bO2SED!vR'!z\:=O6!#hQ~U!v7'!v2+wQED!$FwM!$C7V?<!$C71!t3C!st@Ct!$C4f!w}F!'r:'!wr;>!wr1!t7VC6!#yE+>^!$a#$EE!|eH!{J&E!~v%!#z3+6!$+G&E!wA$9!'xR$7YO3!'Nm-!#l9'SEF!$Csb!s+$}i3I4__x7pB013Ii3J4__x!s`$3Ji3K4__x9!s4$Ki3L5__x10!s5$!#m,$!$DLK!s%/!$DL'5Q!$DL':O2f6!#FD,EGQ1jf;Q1nf9!#Bp'H!#m}+3JQC~!#M@+!#n'+5O2f;!so/I!#Ci+:!#Ci$:!sw+J!#nv/9!$EF16O2f<O2SEK!#ny+!sq';O2f@O2!sf+f;!s^,7O2f=!#oV3:!$E~7=!$E~&!s~&<O2f!'u#$!#_p%:!#TJ$ELQ1Vf;!s3&M!#\z'EM!u{1!sN$Q3Jf<!ud%!sB'!s$%!#`Z'!s+8SEN!sGA!#p_?!$Fa,3I!s+$J!s+$!sV$3!#p}$!$Fy8nQ1t!w`%W!w`$!v%&IO!$Fz$PfW!$F~+nfJfQfX!$G&%?fVf>f]flp!4kn%6gOGSE!#QW$!#pr$!#px5i3M!$Ds%!#q[$Mi3N!s7&!#qf$Ni3O!s7&!#qq$Oi3P!s7&!#q|$Pi3Q!s7&!#r/$Qi3R!s7&!t@%Ri3S!s7%!#s%%Si3T!s7&!#s4$T!tt$!#rP/i3U3H!$Hu%Ui3V3H!$H,%Vi3W2r!#sf$Wi3X2q!s2%Xi3Y3H!$Gw%Yi3Z3H!$H=%Zi3[3H!$H[%[!sk'\3H!$I8%\i3]2r!t9%]i3^2q!s2%^i3_3H!$In%_i3`3H!$J4%`i3a3H!$JR%a!tr'b3H!$K/$3b!s+$!#t^r:!#b_DD!#b__A!#b_1A!#b_-@!#b_ESEP!'M68O2SEQeQ!s&&SER!#eG%DWQDYQD_g04I4SESg04JU!uZ&!5Rf%SETQ!#`='4FQ!1A1'@<f0!'@$&<O2SEU!#_3~!#_3~!#_3\Cp!#_3M5_!#_-~!#_-~SE!+]$~!+]$uQ1!'7\s!-Xo+CO3SEWQ:wQ!$M]'!#BGFD;QCp!#BG-EW!sr&X!#B4'!&5AD!#<|$3Jf0!55R$EY!#<T%0!-YS$EZQ67O2SE[!#=/+[!12x%VQEY!s\&!&5p&!'8X%2sp!'8Y~!'8Y~i3c4FRfvpB213c!#7I>EP!$Gs$E]!'A8-O2SE^eQ!s&&SE_!#5q,ZQD^!#5S+DcQDfQDB!#mx'DgQDhQDiQDjQDkQDmQDnQDoQDpQDqQDrQDsQDtQ!#eV1DDQDFQDGQDHQDIQDJQDKQDLQDMQ!$<o1DvQDxQDyQDzQD{QD|QD}QD~QE0Q!#c#fQE2QE3QE4Q!#b?~!#b?D!#_T'!#`s'!#a/$7^O2!#bE2E7!$=d'!$=f&!#_P/!#\uD!#[SD!#Z:D!#XmD!#WG~!#WG0@9!#WG$!#W-6!#NXj!#NP$!#NH$!#N@$!#N7bEGQEHQEIQ!#Lg35@O2Q!#LV,!#J$~!#J$4Q!#I$B!s+$M!s+$N!s+$!sV$3P!s+$Q!s+$R!s+$S!s+$!#H$5!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sJ-\!s+$!x,$3^!s+$_!s+$`!s+$a!sz-!#Fz~!#Fz9EP!'H58O2SE`eQ!s&&SEa!#6Y,[QD]!#6Y'p,!+71&Q58Q@hg04K]SEb!#E5&hO2SEc!#}B~!#}B~!#}B]VQ1!'?%$SEd!#E@M28!#E@~!#E@~SEe!#E@~!#E@~!#E@N!'zSB!#8+$?yQEd!#D`%!'UTQ?|!#D'%?{!x|$!'UR~!'UR~!'UR6!#CiA!|<$f!'={-O2SEgeQ!s&&SEh!#46,\Q;v!#463!'=>$@hQEbQEcQ!zR~!zR~!zRS!'\uB!zR%@:!zR\@!$f'$VQ@;!zR~!zR~!zRVEf!'4[-O2SEieQ!s&&SEjQ9L!zG%O2SEk!&Yw,!-6K'EP!$;w%DXQD`O3SElO3SEmeQEmQ6]Q;xQElO!-QL%!-5B+34Q<@O1SEn!-QJ,U!s/@!-Qe&!s$%SEoQ2Y!-Qk&Q@2Q:M!+N8,Ep!sD5?R!$&\$!s<'!sJ8V!sJ1!s<&X!s<7:!y:$|!#^+-SEq!->J+Bi!-S<Zup!,~q$Q!#_T-BO1Q!,}-0O2SErQDUO5O7Q!w>%sdQEsQ!-S60EnQEoQEq!tb&DUp!,s3$!tdXC!td2CO1Q!,|W0SEt!-S/5DQ2KQ<3Q!-Rz9!-Rm4!-Re'!-R]'!-RU'!-RMF?`!s/&!-RH'?^!sJ'!-RC&?VQ!-OYEQ<?O1Q!-OLF!%e-'BhQ!-F6&O!v0$u!s?$mQBr!s/'!s8+x!s/'{Q!-FF%!sY%v!tM$!-F\-YQ<DQ7e!-F_$QD\Q?X!-HK$!s=0[Q?V!s=6Z!+ZO+!sB4YQ?R!s=6X!sY-<E!uE/wO9SExQAg!~c&6]Q!-Gf3!sF$O4SEy!~\%<HQ!-Ga'!~T%!zS%!|=5EtO2SEz!{?$SE!v5$!-Gd%Ey!-Gd$Q!-Cp-Q!-Ck$El!-Ck5G!#if_D!{R2DO1Q!-%g>E|!'Ra'[SE}!-Cb-!uh/E{!-Cb6Q<WQE|Q<XQExO1SE~!-CX7Q<ZQ<[QE~!$75$UO3SF!0's&2iQ<tO3SF!6=S-!-+~2E|QEx!,q81!-'A,!-8|&E|Q<`!tX%F2O!,r,%E!sj&<c!s@&3!-BeOH!wS`E!wS2E!#n;-D!#n;FF4Q!vt0!vW/!&e=$!0pz%SF5!v`<FQF4!v`5!+mc,!0s\%6!0s9$SF6!vz4F4Q!vr,F4!s|&!vj9Q<|f!-@P3J!vg`G!vg2GO1Q!-+]>F7!vUCL!vU'8!vU<HQF7!vU5!-,2,!v;+7!v;/7!sb&3!-@5>K!v,`H!v,2HO1Q!-,#>F9QE~!-@-,!v,+!-?}'!2-O%SF:!v,<IQF9!v,6!-,T+!&cR&F9!v,/9!sb&!v,1Q!-'N$W!-'Fb!v,$J!v,2JO1Q!-'?=SF;QE~!-=g,!v,,!-=^&P!v,'<!v,<L!-'Hb!u1$K!u12KO1Q!-'A>F=!wI6!-,3+!-=C&F=!wI/=!t~%!wI3!us3!-=:&!2/j%SF>!us<M!-'5b!us$L!us2LO1Q!-'->F?!us6!-+x+!&j-&F?!us/?!t~%!us0!+|O;!-$0,0!-$01Q!-#5=!7g$%SF@!#e7%!-#8=Sf1O2SFA!#ec&!v|%SFB!#:,0!-<T$!wc,}QFAO3SFC!wZ<P!wZ&R!wZ`O!wZ2O!#:Q-N!#:QGD!wl6!-%L+!-<?&FD!wl/D!u8%!wl1!uT/Q!uT&S!uT`P!uT2P!uT/O!uTHE!uT6!-,[+!&pf&FE!uT/E!u8%!uT-!,'iFU!#=+%!7h:$SFF!zZ4S!zZF!7hC%SFG!zZE!7h55SFH!zW4!w[+S!w[&U!w[`R!w[2R!w[/Q!w[HI!#@m?V!vg&T!vg&J!vg+!-<;0V!u=`S!u=2S!u=/R!u=HK!yK/!wX$T!yK1!uV9!3c1%6!3bf$SFL!uV+=!-9<%!3c$&SFM!+&s+!ss-!sY0!v1/W!v1`T!v12T!v1/S!v1HN!-<I,FN!uB&!-<I&SFO!v9B!0t&%6!0s_$SFP!u^+!-<O&!0sy&!{[%!-<O$FMQ=BQ!-;?HZ!t0&X!t0&Q!t0+!-;?%X!t/+012\SFR!-;=CY!sy&!7n1$SFS!sy+!-;=&!7nK'!-;8E!3\`%6!3\=$SFT!#3M3Y!#3ME!3\=%SFU!#3MD!3\+5SFV!#3M-!-;>4!vV/!te&X!te4!-;-'!-:|'W!xu%WO2SFX!t?%SFY!sR$!-:f9\!tk7ZO2SF[!-:f&FYQF[Q<gQ=QQ=PQ!-9r$!-9b'=!v12!-9X+!uR$!-9Q&FZ!-9Q%=nQ!-3j:[!';=$F\Q!-3W$L!-3W8Y!u@$!8An&!8A['2^Q!8@=&SF]!v}%!-3{:[!'<1$F^Q!-3h$H!-3h7!sl2!-3h3[!'<V$F_Q>3!-5W%!-3X5!sl2!-3X3[!-3X$>4!-5A%!-3E5!si2!-3E3[!'=E$F`Q>5f{!-327!si2!-323[!'=g$FaQ>6fw!-2w7!si2!-2w3[!'>1$FbQ>7fs!-2d7!si2!-2d3!0xr%>8fo!-2N7!sf-!tH2NO2SFcQ>9fn!-2;7!s`,O!'8i2!-2;7[!-2;$>:fj!-1}7!u@2!-1}3[!-1}$>;ff!-1g7!sf2!-1g3[!'@%$FdQ><fb!-1T7!si2!-1T3[!'@K$FeQ>=f^!-1A7!si2!-1A3[!'@m$FfQ>>fZ!-1-7!wY=6O2SFgQ>?fY!-0s7!wY9Q=K!-Fy$!-0m,Q>@f1QF]!-0h-!sJ$!-0b1pB!-0[+!s+$!-0S%!s+$c!-/JGd!sLH!-0>i!s+$!2>C$g!s+$!2=p$i!s+$j!s+$!-0=$lSF!sA%!+fR$xf0O1n2002!-JS$0102!t1$!s'$i3d2b!$0B$d!s[$\Q8cQ>IO1SFif0O6i3e2Ew!sG$ei3f2DnpB01!+do$!${A%>GO2g04M>Q>D!%DB~!%DBw!$8,2!'`MO!$dbE!'^b'SFj!$<2B!,z?[>e!+1a$Fk!sgZ?BQ>gO7SFl!$f<BFj!ulA!'`{$!,xDS!s+$!'`hN!z9&kO2SFmQ>m!,Vg%nf2!8do%SF!-M~$kQ1lf4O2f8O2SFo!s:+Q>qO2SFpQ!'a@$!,wNh!2]J$l!#I:+!,wN~!,wN~!,wNJ!-^q&>EQ>DO3Q<!,q[$IQ>wQ>x!s/$yO2!,m-%!s4'!,n8%I!,n8%I!,n8,>{Q!,mb0>}!,mC/}O2Q!,k7&?1Q?3!,TJ'?MQ!,R`&!'Yc,!'Yu'SQ!'ZA2!,Ps4!,PZ-PQ?ZQ?_Q?aO4SFq!sI'OQ:AQ5BQ5<Q:8O4SFr!#t^'3SFsO3SFtO3SFuO3SFvO3SFwO3SFxO3SFyO3SFzO3SF{Q!,O51FzQ!,&q1Fy!+HJ0SQFxQ!+hn1FwQ!+`a1FvQ!+I:1Fu!+I:2FtQ!+8u-FqQFs!w~&!+7O%kQA8Q6P!'gF&=!+8;1!sS'7!sS'@!+7_,!sp2f0QA>!s_<:!+7F+!$4A~!$4Ax!s%%!$4G2!+5ba>_Q:wQ!,mF'SF|!$MVH!s^%!$<V%9QAK!+4}bkQ>kQ?EO2SF}!wr$NQ1Vf3Q?]!#5~/!#5l1!'h_2!+&E-N!+4Q/!#59~!#59oQAVQ!'zP$QQ>!+4J%!%XL~!%XL~!%XL1!s%2!$We1!&N8%g!sD$]O2SF~QCa!%9''?5!sN'e!sW0F~Q>UO3!s4-V!#]8,!,x6E!,x+,?7!&NN9!%7'&!%7A&Cn!&M|2!}<C!|g-!sH;j!%&$y7X!&cR,!$@2EC2!%0w%;8Q?<!ve$!&Fk-!%'xD!,wDD!,vj-!#C~^!+-},SG0!$ZLl!&eR/!s%-!#4J$1lQANO2SG!/Rp$n!&Di%!$B}$f7Q26Q1]f!3'?$!%ny+D0f9O2SG!,t7&6f7O3SG!$~q+Q3Jf5f6O2SG4!#?h$G4!+0i2!#D\N!&EG5f0Q3!6\&+p,!,q/5!'/J%!+C},fQfVp+04kp+04op+06F!%oe/!%`y~!%`y~1!-7d%A^g04NXSG5!+$,$!$Xw~!$Xw~!$XwW!~}$!-=5D!&f#$6U!$Xg~!$Xg~SG!+`$7!2{u$JQ6U!%]^,G7O2SG8!+S]+G!2y<+!+xB$!sH%9!}N'SG!$0Y%SG;!+Sh/G!2yG4G<!+Sh/!sk,!}W$5SG=!z'~!z'e@XQG:Q1!+/,~!+/,:SQ1CQ@vO2SG>Q!+@vSv!#Uw,!$SuD!+/8+TQ1wO1SG?!+/@-!#UH$!#6{-!+@~6!|'~!|'p!%oc1SG@O6QAXQ!#5f%<Q!|J8G8QG;QG<Q!zp~!zpl!$pc8!&4k;eQ>W!#Dm>!-=:D!#Cuf!-;GD!#BGf!|K@!|x%!+AnO!|x-SGA!#Bqg!#`&&!x38F}QG1Q1jf7Q1kf5!-7]&G2Q!#B9'G?Q!#B0,!}s2!#B0Z!#_r%!#B0$!-439!#B&;29!#B&?!#3@~!#3@}O6Q1kQA`QA_!+mG4FqO4!#\',!#]_+!+}x-!5YI'!#cI%2!#zs$!%l6%!+}i%p,1S!+}c~!+}c~!+}c&p!,^3~!,^3~J!%q^&!,]n%!s2&!+}Q%!10$+@>O2SGB!#Li$!s=-BO2SGC!+}3$3TQGB!s+$CQ@EQ3TQ3T!+}3%3TO!+}3B!y='Q6]!y'&O!,]#%Q!,X]~!,X]?@QQ@SQ@TQ!,WFHQ!,W?3!+\2d!,VjD!,5vH!+[`Q!,U|$!,5a&!+[W5!,UN~!,UN~!,UN^@aQ5B!%;1'!+|Z5@{!+|R>FrO4eQ!+J@6!+JB<F{O3O4SGDeQGD!+JB%!+J2'Fr!s/'qQAfO3O3SGE!+I55GEO4SGFeQGFQ!+7P$!'M7$!'Kd&Q!'IWIaO3SGG!'H?$GHO4SGIQC0O2Q!&mi$!s4$Q9SQ!&m^%b!&C,$!&fy~!&fy~!&fy~!&fyAaO!&fyla!&=E;Q!&fh~!&fh~!&fh8!&fJ/a!&<u3GG!&<u5GH!&<u<GHO3SGJ!&<u'GJ!&<u4GIeQ!&<nFGHQ!&<U%GKO4SGLeQGL!%&V,!&9;&!&8t'!&8P'!&81'D\!s/&!&9_75B!&9_&GM!&8:$GNO3SGOO3SGPO3SGQO3SGRQ!%WS1GQQ!%Hr1GPQ!%9Q1GOQ!%+S1GNQEj!s8,!tA$QESQ!%X'45C!%X''EUQ!%RW~!%RW~!%RWmE!&y>65BO2O3SGS!#lEMGS!%R_'!%RQU!%RG$EZ!6EJ$GT!#ie&QGT!%R=$!%R2~!%R2~!%R25pB!%R&?E]!#=l-O2SGUeQ!s&'!%,]-!%,_:GRO3SGVO3SGWeQGWQ!%,_$GV!%,_4!%,WC;{!$J5%GX!$zM2ErQGKO5O7Q!t:%YdQGY!%&[4!s_%!sY%GKp+06FQ!%%Z?9IQ8gO1SGZQ!%%b69I!-C7,!-B>$!-Bt1!1xj-FO!-B5>G[!s}+!%&Xj:!sS'!%&X@!sw&!0U=&!0U`'!0UX>!0Th&!0UXYCQ!0Tm>!s$ASG\Q!%+:,!%'X4GGQ!%':CGMQ:8O4QEwO3O9SG]QGE!z}&!%%y6!sF$O4SG^!%%y:!zR6z!zR$SG_!$46'8QG^!%%n<GVQ!%$96!t$%G_!%$9@G]O1SG`!%$9>G`O!%$9'GaQ!%$'BG]!%$'J!tJ%b!%$'5!s@%c!%$'IF4Q!u80GaQ!$~>B!ts4!$}|8!tk,!$}|&!tc:!/$}<!0-'/hp!0-'1?GQ!0,f-?IQ!0,:2!$~{-F7!u_5!$}HA!u_4!$}H8!u_-!$}H%!u_4!tR'9QG`!$|+,GaQ!${mB!tR5!${m7!tR-!${m%!tR2!$tW<!-qi4K!w'1!0%h-?IQ!0%?2!$|l$F;QG`!${P,GaQ!${9?F=!uQ6!$yu7!uQ-!$yu%!uQ3!t@,!$y^>F?!t@6!$xB7!t@-!$xB%!t@0!$xBI!vi$O!vi1!$w}-?IQ!$wQ8GaQ!$wC?FD!u?6!$um7!u?-!$um%!u?1!s~/QQFE!s~6!$t?7!s~-!$t?%!s~-!v=<!$s}0!v=$S!v=2G!v=1!$s7?FI!#485!$qG4FK!t}/Kp+06T!t}1!sf/!$n|1!#?o$dp!$o_-Ge!$o_JFNQG!%Q^$!$mt8!$mZ/!t4%!$mZ6Ge!0''/hQGd!#bs$Q8gO!0''1h!0'''GdO!0''-!$hA%!0'$%g!0'$,g!0'$$Gd!$Kv%=QGdQ!$mr$h!$mr3!$mX0!x2$!$mXC!$m>0!sZ$Y!xf2U!xf1!$lPO!sw$X!sw2!$l0&Gf!s8$HQ!0#|'GgQFZO2SGh!$kk&GfQGhQ?GQ9SQ=HQFWQ!,#:,fAQ2[O2SGiQ1R!#ju$O3SG!+,R$!sJ-!sy$k!v~&G[!2,M$GlO3SGmQ1jQ=!tW$=x!s+$V!s+$X!s+$!/}n,=[!+|\$Gn!s@$z!s+$^!s+$v!s+$t!s+$`!s+$b!s['c!+}Z$GoO2SGpO2SGqO2SGrO2SGsO2SGtO2SGuO2SGvO2SGwO2SGxO2SGyO2SGzO2SG{O2g04OlSG|!xo$!+x70[!$wa_X!$wa1X!$wa-W!$waFG}g04PJSG~QG\!wU$!|c$!wV'f=Q2[!,ip%=!wl,2SH0O6QG!$mI'!s?&!s2$J!/o7$!xA,!z&$\QH0Q!0+0$[O2!$`~$g1!%k$$g!yA$mQG{Q!vC&!2#a&G}Q!th&Z!th+QG[O1SH!tj$Z!tj+H1!,1R$J!sf&H1!}&+H!tf0Gl!t`+!~Y-H1QGl!~Y&G[!~Y2H1!~Y,l!~Y2!uH$Z!uH%!uC,=fQG!$i&&!$ln>2gO!$i`0Gy!s\'!$iS=!s\2VQGx!s\'!$tSA!s_1XQGw!s_'!$sz@!s_2ZQGv!s_'!$sm@!s_1GnQGu!xR&=[!xR4a!xR&7wf=Q2a!xJ+7wO2SH2O6QGn!tE&7wQ>;QH2!wG&a!wG4zQGt!tq'!$l\=!uO2^QGs!s\'!$te=!s\2vQGr!s\'!$o==!s\2tQGq!s\'!$p^=!s\2`QGp!s\'!$ul=!s\2bQGo!s\'!$u_=!s\-!wk&c!wk4d!wk'rf=Q2d!wk,rO2SH3O6!t9,7rQ>:QH3!wk&d!wk/O4!s$=Q=He!#3`&!$w#&SO!/{u/!$}s,!~'%p+06RQ=If9Q2S!uK,2S!uK-!%'e%_!zI$gQFZQ?HQ!0:`%P!s+$!0:`$Q6pQ=P!0:[0!s`$!0:V$Uf0O6!%#Z&!0<P,BO3!%#M3!$s312g!$s3~!$s3~!$s3d!s+$!$s0,Q!/:S%1!$e/1?j!$c:2?iQ!-g,4!-f_3Q!-M&4!-Du5!-,NE!,u1?A7Q!,t0'A<Q!,sC-!,r}'A<Q!,rb~!$bE~!$bEs!,ps$AJ!#ie&!#u{G!,KR%J!$b7`nQAMQAN!$CB'APO!$b,=p!$a{0!$b<+!$b,~!$b,~!$a}~!$a}~!$a}9!$|,_!${Xf!${9D!$zr,!$]%+!$z+q!$yy$FnQ!$yW$!$yL'!$[tC!$yLFB^QB]!$y=,!$@M-V!$@F'!sA$TO:SH!,xX~!,xX~!,xX1!$[R$!$kC&!$Lm~!$Lm~!$Lm=!|G~!|GtA!|G~!|G-!$J;$!,wc-w!|OcQ!{v6!$IF~!$IF~6QA^Q!$Ue$aeQAb!$:'8Q!,]#%!%7mMp!%7g-!%7_$p!%7Y%h2D!x?$3h!sh'112T!se%12[!s'$!s_$!4?4<!0AX<U!0AX&H5!0AXLH5!0AX:H5!0AXB!s/$n!u@$1!v%$12!v%&12]1112W!u{%!s+$!/`\G!5F8%6!5F8860p+05!5F8$6!5F89!sJ+SH6!/sx=!5F89H6!/x[F!5F8Cei3i3Q21!xY$ii3j2Q!&sr$j!0IQC3k3Q23!sS$k!sSEl3Q24!sS$l!sSEm3Q!#3a$3m!sSEn2Q!&v'$n!sREo2Q!uq$3oi3p3Q2!s_%p!#Mn'0!s_;q3Q26!sS$q!t4Er3Q25!sS$r!sSEs3Q2!tb%s!sSEt3Q2!s3$3t!#Or6!sS1u3Q1!&xy$u!t$Ev3Q1!w9%v!t$Ew2Q!t#%w!sRC!sF?2!sr$x3C8!#47$xi3y4C17!&o7$yi3z3AM!wh%zi3{3AM!wH%{!wuE|3AM!wH%|!sSE}3AM!zY%}!sSE~3AM!{[%~!vFD403AM!xJ$40!sSE13AM!}>$41!sSE23AM!s3$42!xJ?!w%$433A01pB2143i443Wao!s3$4i454Wlbs!s4$5i463Ww!s3%6i473US8!s3$7i483L4!t=%8i493L8!yA$49!ynD4:3L9!w}$4:!sSE;4L10!wQ$4;!sTE<4L20!tW%<!sTE=4L2!s4%4=!sTE>3L6!tW%>!sSE?3L4!tV%?!sSE@4L1!}z%4@!sTEA4L11!yY%A!sTEB4L13!w4%B!sTEC4L16!tX%C!sTED2L!uZ%D!z\EE3L1!tU%E!sSEF4L14!w2%F!tUEG4L16!tW%G!sTEH3L!#9l$4H!sSEI3L7!w1%I!sSEJ3L5!uY%J!sSEK4L!#GR%4K!sTEL4L18!u+%L!sTEM4L15!u,%M!w3EN3L8!xa%N!sS?!#3>$O2G!t#%Oi4P2G!#4K$P!s^+0!s^8Vi4Q3_H!s_%Qi4R3SST!s3$R!tmES3SPB!sS$S!sSET3_H!tb%T!sSEU3_!0^a$4U!sSC!s+$_!syEV3SSS!sy$V!sSEW3RTC!sS$W!w?C!#EUE2!%my%2!6K[82Xp+02!6K[$2!6K[9!sJ+SH7!#EU<2!6K[9H7!#EUE2!6K[Ce!y<'X2A!|\%X!yu?!vi%Y2A5!sR$Y!sRC!y32!sL?!y+lZ2A!zS%Z!sRE[2A!zR%[!sR'1!y&^>!y&&<!y&9;p+02:!y&%<!y&:!sJ'SH8!y&>;!y&:8!y&G@!#KYD4\3HHIpB214\i4]3Hfl!s3$]i4^3HKF!s3$^i4_3HIN!v^$_i4`4HOU!#3o$`!yZEa5Hstrm!sU$a!woEb3H!#4F%b!sSEc3HHD!sS$c!sSEd3HPV!sS$d!sSEe2HW!sR$e!sREf2H!#4K$f!sREg3Hsp!sS$g!#4KBi4h2H!#4w$hi4i4HGR!vd%ii4j2MF!s2$j!tAEk3_H!~P%k!sSEl3_H!~Q%l!sSEm3_H!#<+$m!sSC!y>En3_H3!ss$n!sSC!sL$Q!syEo2Zs!sR$o!sxH!#:zC!sL$!#4me!#{o&4ni4p2MP!s2$p!w6Eq2M!z#%q!txHQ!sLH!ul~!ul1!u:%r3Hsc!sy$!#T`?!{g%s4El!/cp$4si4t3Eh!s3%t!xjEu3Ew!sS%u!sS=i4v3HS!z4%vi4w3HR!ue%w!t/Ex2H!#4V$x!u>+0!u>;y3H!t[&yi4z3Hst!s3$zi4{3Hhh!s3${pB013`!s+$Ui4|3HRG!s?$|i4}4HSPL!s4$}i4~3HA!~\%~i503HDIpB0150i512!ss%51i521X!s1$!#8<$|i532m1!s8$3i544reg!t`$54o").
Qed.

End Walk.
End FXG.
