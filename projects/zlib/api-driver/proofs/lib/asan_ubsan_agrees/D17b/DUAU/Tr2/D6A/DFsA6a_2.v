(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* reloc14 0526384e0b6280a4b23ad523c999a98b *)
               
(* pc-inflate            (ASan deflate side, footprint form;          , the fast lz arm): deflate_fast on the dsl ASan
   image, the loop head (f + 0x150): lookahead's shadow check, the head's three shadow addresses (window, strstart,
   match_length), then the insert's entry (f + 0x1d4) or the fill_window call. DSlA6a_2.head_blkL's shape (no frame
   store here). Kit: DFsA6a_1's (                    ). *)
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
Ltac2 kr_t_DFsA6a_2 () := KReplay.lz_vm "#%JZC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y5FRMSL!t$w4SPL!t#x6HREGSL!{p25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!~O>Z01C!|Kx<ds_lookahead!tk<3mul!tl@2!tly9ds_w_sizeC9!t-Z2E17BitsLib2BR!xcn6Segs6a8s6a_segs!#3}xFd!vxy>ds_lit_buf!v}$!u3xRZ!y,~indow!t-y7ds_prev!t+}!||$!t+|strm!#4272eq!#=>-!~#60!#3m|hash!~&$!ti:x00I!~D[4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#A1C!#BF,!uH-4True01!#3yt7s6a_romC>!#:`s23FXG4Walk8head_pcL!#6x^6MemRel9!s7$_outK!#DR:4list02!#Dr;4prod00K!sFA1!#:`<sub!tKB1!#@SwHSPL2!#?RwIREGSL!#?7=t!tExF!#@q6!vj-bool00!yL_9SymEx2Tac6reg_inK!t;A2!~Gfgetr!#?Jf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#85k9TreeM!s0$tree_len!t{i9dsl_pendA!#40e6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#JX7no!#67<!#Sc&2!vDf5cell!x+i8p!#C$%!u/<3nat!#V{-!sE7!#Lcl6ZIface7arr_len!s~xge!~Vi6p!#ET$!srjhea!{_aZ!#4>&z!#4>q6p_strm!tkh9zsl_inpu!#;<n<DeflBlkApi6a:zsl_outA!#X=o!#ME+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!#Dc<pow!sC=ad!|ei6zp_out!t7<6of_natC!#8P;length!#Nwx:cs_out_!#Rl{<cs_avail!#Amc!vn'5zp_in!t|y8cs!#3ks!zT,5dsh_K!t%x9dsh_flush!t,n!#g+,6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~f&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#EHd!|-'8z!#F>&!#P,mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#LV75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk1C!#e/?7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#UAe!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#IS<div!sC<4lxor!#{U?3!xon7TrApi6a6ubt_S8!#EOxUBT_!#~=<6modulo!#@V_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#Q>x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#<&2Peano2lt!siB5mkrelI!#_V?!$,u34Znat5Nat2Z6inj_lt!#uA72eq!#q24!sb-9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'!#yK7!#w%$!$0C<:pow!tgJdiv!tg1!vh<:comparison!tI>7!sL%eI!tF5:ZM!x/,!s\$!z,$!$;h=!#to$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#uQA1!sxA=!sx0C!xo<4fin!#]c_:FillWinMem5apar!#]D,5Lists7ListDef3nth!#7Dd!#bY%_free:zr_!#Tt%!#E#@;bv_unsign!#rg`:!#z=$Expr2zw!#8em4DS6a>ds6a!$<AE8ltb_spec!|Y<8BoolSpec!#44=3lt!$%M,!wq16Forall02I!#EE^!vK%8sidecond!#~X`!st+c_deno!#af_!$#L+3mkE!#e4;3app!t5i6NoVa!#v]`!ss,2F!$&Ai3F0'K!xOo5K!|ji4expr02!stp3!stp:!stp1!wLp1K!$V$?5Instr;branch_!sX$2!sXT5!z@i=symex_read_le!#[`78eq_ind_r!#4w;9mod_small!#BP<div_mo!#6Q<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#=74!#I8-9and_morph!sOB6eq_if!$+{88!#Jd$fl!sjCmkapp2!sLB3in!#L%68ZifyInst7Inj_Z_Z!#KbDappK!#@Z?!#G1/3!#C9C5Psatz06!sOK4!#DV=3Pol!#DTE!sp&2!u>N2!s{K5!sOK7!tLN1!#JO?3!sD@2!#JOE8!sJF7!#HKH!#I=E2!sIE3!sIE5!u&F5!u&I3!sqF6!t`E4!smF!uOF7!#S$75False!#Pi3!#U,%or!$Ltf3rdn!#H?jed!$:hC1!$jC:?!s<26BvBase=bytes_le_to_Z!#[,n!#bH$Sym6sh0_rd!#H8B1!#GBe9scs!#GCn=!tj%_of_rev!#[D73and!u2a!t=,7pins_okI!#B9n0!z<kvv!u\i8vb_go!#J'k8f!sup7rg!su$!#O^e6!#TH$!#s<]!sr5!|4g7flat_ok!#O]<s!#X_`!u&'sok!t5@fst!#4]J>Riscv!sE+8store_ok!xci>!#HT$!s{'!#8^2!#h3%e!#gIEe!#CsA7!#iB%!#n,<to_na!#4ni8!{3&!|&]!$aR,6acc_in!$^w~k3FRf!tzg3!$3@^!sn-<rng_acc_litZ!up~lk4FRsd!vz~!vz$!#5z_7!ym%F7accs!}1b!sr'8run_acc!$+-o!$au'dfsCA!|Xi;entry!%%\$!uog<symexF!#i^%!#6jd9sym!%'J%1!#:Yfs!uf$!#:Yh!sr&!tfg!u]-!#dzf3run!$r0=N00!#jt@5bv_eq!#=%freg!|bc!w5+_reg!#ADjchang!#mI`!st-sr_pi!$ci`!u\&5sr_i!#@3ginv!w?i4s_pc!snf9mem!#L3d!vF+_log!#Q}[7CatExec6wbytes!#PkRZ_to_le_!sc&!|Y?4BvWf!#;F~k:DI_st_topS!v-dD!$V5$_!uW1!u4~k>AF_!wK%!u8$!$,`9x!#J?a!$:~$@!s7$_out!tA&!szf>!sz,!#eW$!u666!#i`$!t<f:in_frang!u2h;sub!su+!xS~k<cell_wo_offS!#MN;4andb!#zt=eb!#N1<orb!v/_<BuildTreeLibB!t|%rite_same_!$_N3!xE%9False!xH$!#oF:tra!#8eg6s!$m`c!#:M+:!$|/$_sub".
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

(* both (             pilot 2, re-walk 5): the both head (f + 0x144 .. +0x188) checks lookahead's shadow byte, reads
   lookahead, computes six shadow addresses (without the base) into t2 t3 s0 s5 s7 s8, STORES two more into the frame
   (SP + 176 = &window's, SP + 192 = &strstart's: every iteration; ASan's head stored nothing), then goes to the
   insert's entry f + 0x1f4 when 261 < lookahead, else to the fill_window call (s4 := t3, s11 := t2, a0 := S from
   SP + 152, ra = f + 0x19c) *)
Definition head_pcL (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 262 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1f4)) : word).

(* the head registers as pins (HREGSL): S = var 32, SP = var 33 *)
Definition HPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)].

(* the head's reads, in order: lookahead's shadow address (SP + 160) and byte, &lookahead (SP + 168), lookahead
   (var 35), &window (SP + 184); on the fill path also S (SP + 152) *)
Definition HRDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat)].

Local Ltac hd_regs HR Hfr :=
  split; [ first [ intros; exfalso; lia
                 | intros _; unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr ] |];
  split; [ first [ intros; exfalso; lia
                 | intros _; unfold DFsA6a_1.FREGSL, DFsA6a_1.FRETL; repeat split; reg1 HR Hfr ] | fr_weak Hfr ].

Lemma head_blkL : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSL m regs0 -> SPLL m -> HREGSL regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  exists R m1' M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x144)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (head_pcL X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M X /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 320, 320)] m1 m1' /\ FRMSL M regs0 /\ SPLL M /\ HSPL2 M
    /\ (262 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X -> IREGSL R) /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 262 -> FREGSL R)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 7; 8; 10; 11; 20; 21; 23; 24; 27; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_2 ()) [] "#<MKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008NS1Ef2f1f0O<g009mS1F!s]:Q1DQ1Ef2O8g00;HS1G!s=$f3f5O3g00<bS1H!sb%5flush!sE%4O4g00>;S1I!sC%2spf8!sX$?VS1Jg00@1S1Kg00@MS1Lg00@kS1Mf5O1O2Q1KQ!s2%g00BNS1Ng00BkS1O!vs/Pg00CIS1Q!t|$O1O2S1RO2O2f5Q!v1H!uR&8f7f6O<Q!td$DiS1Sg00F0S1TQ!t?&!s%21!s/-!s%5!sA+!tu&UO1S1VO1S1WO1!s$/S1X!s71!s;%Y!tD:!s{%XO1S1Z!s\5[!tz=!sT6\g00GK!v5=O6S1]!vZ1Q!wK$HcS1^!w6&!t@$!{@$_O2S1`f8f7O;!ve%JHS1a!wIM9f8g00K`S1bf7!xd$M@S1c!s2&N^S1d!s2&P<S1ef7O1O?!t8%QZS1fg00R4S1gQ1Qf7O1Q!y&,3Q1JQ1fQ1gg00RRS1h!sG%h!sG-fQ1gQ1^!s?%!uT'O3O2O2O2g00T5S1iQ!}X&iQ!}5$!s/-Jg00TOS1jQ1Tp,3RNGg00U]S1kp,2fxf?g00VdS1lQ1<!xJ=!yn+1!yw7!w,$mO1S1n!x2'oO1S1p!s4'qO1S1r!xX5sg00WGS1tO3S1uf<g00WcS1vO5Q!tn'2g00Y=S1wf;O1f0Q1vO5O4!vV$!|TN1f0f;!|T$Q!#3SB0O8S1x!vW%ZcS1yg00\0S1zg00\PS1{!wV$gO2S1|g00]0S1}!s9%g00]PS1~!st&!vj84O1S20O1S21O1S22O1S23O1S24!v0$25O2S26Q25O4g00]mS27Q1|O1O3S28f=f!yJ'!#5?%0f>!s7&!#5=50O4S29!u@%^MS2:!#5C+0O3S2;!s_$K!tx'!x:%:O1S2<!wg&2=Q1Mf;O1!z$$_gS2>!sj,3O3S2?!#8D$!t3%aBS2@!sX&Q2=!s[$a^S2A!s[2B!s['6Q15O1S2CQ!|4$c9S2Dg00cYS2Ef0Q1zQ2CQ1lQ15!ts$3O1Q!yB$2F!sB41!#5+,2GO1S2H!sR&I!sR48O1S2J!sE&K!sE320!t5+L!t57!x1$M!sJ+N!sf4!tQ$O!sE&P!si6!xo%Q!si+R!sJ7MO1S2S!sJ+T!sJ42Q1VO1S2UO1S2V!sM&W!v7:!sK$XO1S2YO1S2Z!sU&[!s|72Q!v_%\O1S2]!tP+^Q27Q2C!zJ%_O3!s$5S2`!xb$dfS2aO3S2bQ1f!#>u$eFS2cf4f1O2S2dQ2cfAf1O2O3!xy%i201rpB1120!#5/$!s$/i211MpB0121O2i223m1'!s5$!sB$31R!s3$3O2f0Q1SQ1TQ1YQ1[Q1\Q!#8v4`f:f9O!{a%!#8RM<f;Q1bf:O1Q1c!s,%d!s,%ef:!#8>%!#7R&Q!s?%!#845Q1h!sB%!#8/6:!#8/6!tvS=f<Q1b!}7$1c!s,%d!s,%e!}~$!tv1;!tv>;!tv;;!tv5Q!#9x?Q!#9s,!#7~'CQ1uf@Q!#8:0Q1wf?!#85a?!#85%x!s+$yQ28!z%$!#651B!s7%29!s+$!#5`&!#5F$?O1O2Q!#51,Q!#5+$?!#5+%Q!#4o'2CQ!{J'Q!{<%E!{</!{7;!{2'!{''!z~/!xZN?f>Q1bf=!xZ%!s,$d!s,%ef=!xZ4>!xZ>>!xZ;>!xZ7!s{-?!s{>?!s{;?!s{3!yUVGQ1ufD!yU6C!yUbC!yU5E!yU5F!yU>C!yU:C!yUFI!yUc!w_'A!w_>B!w_;B!w_5!s]-C!s];C!s]1!x<VKQ1ufH!x<6G!x<bG!x<5I!x<5J!x<>G!x<:G!x<FM!x<ihfE!wA;F!wA1g00fM!#;GCHfGf=!#Pa&gXS2e!sY/f!#Dx%1pfGO8!sK%hiS2fQ1T!sB%fG!wS$g00j9S2g!v%$!s5$kVS2h!sM'p!sM&Q1y!tT+fH!w0$g00leS2i!su%g00moS2j!wK&ifHg00o=S2kp,1pO1Q1`O3Q1=g010PS2l!ut$A!sw&0O1g010iS2mQ1@O1S2nO3O1S2oQ!sP'fJf1O1Q!s?%!#?U&41x!wW$4!wS1!tP$!v,1I!v,+H!v,$Q!v$%!s=$fH!uY%2gfH!u{$Q!uv%I!sV&!uv4I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!}0VPQ1ufM!}06L!}0bL!}05N!}05O!}0>L!}0:L!}0FR!}0b!xr2!#W3'fJ!xr/L!xr$K!xr+K!xr/L!sV$K!xr5L!xa+L!xr3L!xrAN!xrH!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!z^VTQ1ufQ!z^6P!z^bP!z^5R!z^5S!z^>P!z^:P!z^FV!z^c!xP$O!xP$N!xP+O!xP/P!xP$O!xP5P!x?+P!xP3P!xPAR!xPF!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!z#VXQ1ufU!z#6T!z#bT!z#5V!z#5W!z#>T!z#:T!z#FZ!z#cgfR!x;/T!x;$S!x;5T!x&+T!x;3T!x;AV!x;D!tK'U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!y^V\Q1ufY!y^6X!y^bX!y^5Z!y^5[!y^>X!y^:X!y^F^!y^c!x/$W!x/$V!x/5X!wv+X!x/3X!x/AZ!x/B!t61Y!s}+Y!t63Y!t6A[!t6>!y=V`Q1uf]!y=6\!y=b\!y=5^!y=5_!y=>\!y=:\!y=Fb!#L`b!wr-!{1'if\!wr3\!wrA^!wr@!sh$]!sy3]!syA_!sy<!xkVdQ1ufa!xk6`!xkb`!xk5b!xk5c!xk>`!xk:`!xkFf!#3&bif_!w]3`!w]Ab!w]>!sf$a!sfAc!sf:!xCVhQ1ufe!xC6d!xCbd!xC5f!xC5g!xC>d!xC:d!xCFj!xCec!wJAf!wJ:fV!#d<OffeQ1b!uJ$1c!s,%d!s,%e!uw$!#}$$11KS2pQ1Tffg012TS2q!ti'!#sg$g013bS2rg014AS2s!s8$4`S2tQ1gQ1bfe!#ud$168S2u!s:/O7!vx$!t'+7PS2v!t''PQ2r!s%$s!#tP$wQ!sw&c!sc%Q!sr&c!sr98\S2x!sr-!se+d!se1d!se-g019hS2y!sj';9S2z!sj%!v`&1SQ1e!sX$6!sV%<ES2{!sV$!sH$!sD'4!sD%=TS2|!sA23!sA%?7S2}!wrMgff!sg'<g01@SS2~!sK$!vk&!u~&!uF&!sQ'5!z1/!}XVmQ1ufj!}X6i!}Xbi!}X5k!}X5l!}X>i!}X:i!}XFo!}Xc!y|$hQ!{p3!zm'!z%'bfg!z%/!s5&!zh/iQ!{W0!{J-h!{J1h!s`6!{E:!s`0d!s`0y!s`&!{;7h!{;&Q!{6%i!zs+h!{6&Q2|!s<2!wd%!{+Njfi!sb'<Q!{#-h!{#%!s,$!u$$!sL'!{#2!us'j!vU<i!vU1i!vU3j!vU<!s`0d!s`0y!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'!vU-!~TVqQ1ufn!~T6m!~Tbm!~T5o!~T5p!~T>m!~T:m!~TFs!~Thl!z9<k!z91k!z93m!z9<l!z91l!z93m!z99l!z91m!y{+l!z9-!s<1!z9Tnfm!sb'!z90l!z9%!s,$!u$$!sL'5!}f7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!}&^uQ1ufr!}&6q!}&bq!}&5s!}&5t!}&>q!}&:q!}&Fw!}&hp!yU<o!yU1o!yU3q!yU9p!yU1q!y?+p!yU-!s<1!yUTrfq!sb'!yU0!u<$c!s,%d!s,%!sL%5!|F0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$d!s,%!sL%5!{b\yQ1ufv!{b6u!{bbu!{b5w!{b5x!{b>u!{b:u!{bF{!{bc!xq$t!xq9s!xq1u!x[+t!xq-!s<1!xqTvfu!sb'!xq0t!xq%!s,$d!s,%!sL%5!z~-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$d!s,%!sL%5!zVZ}Q1ufz!zV6y!zVby!zV5{!zV5|!zV>y!zV:y!zVEp+01@!zYc!xL$x!x6+w!xL-y!s<+x!xLWzfy!sb'!xL0x!xL%!s,$d!s,%!sL%5!z1+|fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$d!s,%!sL%5!ynWp+01BQ1uf~!yq6}!yqb}!yq4!x^'!yt1p+01A!yw>}!yw:}!ywID!ywc|f|!x:+{!x:W~f}Q1ef|!x:3|!x:%!s,$d!s,%!sL%5!y\&!t2M!vx%~Q1e!vM$!t50}!t5%!s,$d!s,%!sL%5!yGYFQ1up+01C!yJ5!yf$!yMa!si%!yP7D!yP8E!yP=!t\&!yS7!sA&!yVGH!yVc!x4QB!{u$Q1e!xA$!x:$1Jg01AlS3!v;&1Q1J!sz&!s6+Q1yg01CJS31!t1@!t#&AO1O!vs$C!si%!vb%i!s3$Q!$]['DO2S32Q1DO!#fv2!wV'!#wc=!z@,!tt+c!s0+d!s0+e!wl'!zLZJ!zL&G!zL9F!zLeF!zL8H!zL8I!zLAF!zL=F!zLIL!zL_!s\%f0Q!y`%D!y`2E!y`'Q!y[ID!y['Fp!}?-!y[$EQ!yN=G!#~3B!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#yi>!{-1F!{-+F!{-+F!{-+F!{-]N!{-&K!{-9J!{-eJ!{-8L!{-8M!{-AJ!{-=J!{-IP!{-g!y?,H!y?RH!y?'Jp!}l-!y?$I!y?>K!$$&A!tNLI!tN'K!vR%!tN-J!tN>L!#{x<!ze1J!ze+J!ze+J!ze+J!ze]R!ze&O!ze9N!zeeN!ze8P!ze8Q!zeAN!ze=N!zeIT!#6mg!y,LK!y,'!tr$L!y,/M!y,>O!$&#A!ug$!sf>P!$&#:!yk1N!yk+N!yk+N!yk+N!yk]V!yk&S!yk9R!ykeR!yk8T!yk8U!ykAR!yk=R!ykIX!ykh!xE%P!xE>S!xEIQ!xE+Q!xE+Q!xE+QO1O5g01Dc!w;C!$yt'ra!#FR-,2HH!wD&!vg$1D!sD$O2Q1K!s0$g01FES33Q1P!$tb,1!$t6$34O1S35O1S36O1S37O2S38O2S39O2S3:!s~-Lp,1SO2S3;Q1Kg01FbS3<p,1S!$||3!%$\'2Q2SO1S3=!%$+33>O2S3?Q!t:%@O2S3A!t:&2@Q1L!#|_'!u>$Q3<!#|p,RO2!s^$O2S3B!to/!#qf'!s[,v!s[7C!s[1x!s[3!#hP'N!vR$!$aR'2S3D!sm-E!sm1k!sm3!$1N,!s[,F!s[1z!s[3!s7&!$x},]O1S3!wr$HO1S3I!ss-J!ss/g01G?S3K!yJ$!sy-!s8+Q3<g01HKS3Lg01HkS3MQ1gg01IKQ1e!u['!u]$NO1S3Og01Jl!sA/S3PO2S3QO2S3R!tT+S!tQ/LOS3T!tQ,2@!tQ$!s8'!#l=$g01MZ!tA3UO2S3V!s{+WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^!#6~$3:Q3^!#5oX[!#5o%X!#5o8W!#5odW!#5o7Y!#5o7Z!#5o@W!#5o<W!#5oH]!#Sqa!w0&JQ3AQ3]!w9Y_!w9&\!w99[!w9e[!w98]!w98^!w9A[!w9=[!w9Ia!w9c!w0%JQ3BQ3\!w9Yc!w9&`!w99_!w9e_!w98a!w98b!w9A_!w9=_!w9Ie!w9c!w0%JQ3CQ3[!w9Yg!w9&d!w99c!w9ec!w98e!w98f!w9Ac!w9=c!w9Ii!w9c!w0%JQ3EQ3Z!w9Yk!w9&h!w99g!w9eg!w98i!w98j!w9Ag!w9=g!w9Im!w9c!w0%JQ3FQ3Y!w9Yo!w9&l!w99k!w9ek!w98m!w98n!w9Ak!w9=k!w9H21!w9c!w0%JQ3JQ3X!w9X23!w9%20!w99o!w9eo!w97!ur$!w9422!w9Ao!w9=o!w9I5!w9c!w0%JQ3SQ3W!w9Y7!w9&4!w9823!w9d23!w985!w986!w9@23!w9<23!w9I9!w9cSQ3Wg01O9p!#R/cKQ1LQ1E!#L9$1EQ1DO2O2g01PT!t'i!sN'O2S3_Q1K!s6'Q1O!%Jj$3`O2S3a!tC$R3!tC]A!tC'g01SPS3bQ32!#TQ+Q!#TL-!#S9$cO1S3dO2S3eO2S3f!tP$Tj!tPT3<Q25Q3!%V=';O1S3gO1S3h!#Tf3!s%2mO1S3iO1S3jO1S3kO1S3lO1S3m!#Tw-nO2O2S3oQ25!u_,g01VMS3p!#uB'3oO2S3q!s-&r!}I$pp,1Sg01WeS3sO2S3t!s=%!#UA0S3u!s='!#T{-S3v!s='!#T]&3DO2S3w!s='!#T,-S3x!s='!#Sg%g01XoS3yO2S3zQ3p!#S,-QO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S4!#h_%3rQ4!$+FX2?!#3]%<!#3]8!%YGX!wM$!#3]&!%YJC!sT%0O8S4!#3o$!#4%&=!#4%7>!#4%@;!#4%<;!#4%HA!#4%b!wT%JQ3tQ41!w]YC!w]&@!w]9?!w]e!%Lr%!w92A!w98B!w9A?!w9=?!w9I!%M%b!w0&JQ3uQ40!w9YG!w9&D!w99C!w9eC!w98E!w98F!w9AC!w9=C!w9I!%Jeb!w0&JQ3vQ3~!w9YK!w9&H!w99G!w9eG!w98I!w98J!w9AG!w9=G!w9I!%Ibb!w0&JQ3wQ3}!w9YO!w9&L!w99K!w9eK!w98M!w98N!w9AK!w9=K!w9IQ!w9c!w0%JQ3xQ3|!w9YS!w9&P!w99O!w9eO!w98Q!w98R!w9AO!w9=O!w9IU!w9c!w0%JQ3zQ3{!w9YW!w9&T!w99S!w9eS!w98U!w98V!w9AS!w9=S!w9IY!w9czQ3{!yI$!#C,B!vs$!%UI%1Z=S44!um$O!%U4$1[[S45Q1T!s;$p,1SQ3s!w%%!s=,!#G~/!sB4v!sB>!#H0,!sB4!#H5,!sB4!#t{&3y!x]&g!s%$K!#H;+f1O2S46!s:$<f2!s5%7Q3RO2S48!wV$Lf2O2S49g01\oS4:!t,&Zf4f3O4!wA%S4;!wJ+000i254len'!wX$5i262P!s2%!$|y%^BS4<!tu,6Q1~!w+%O2S4=!tz$g01_YS4>!w+,!u4-T!u40?Q1KQ47Q3VO2S4@Q!tZ1!tR%!tL/a<S4A!wX5!zi$!s?+!%'[0!s?,!#Km/3!v?%Q3UO2S4B!sK&V!#vn,3U!z\'!zV5!s$'!~HY\!~H&Y!~H9X!~HeX!~H8Z!~H8[!~HAX!~H=X!~HI!%BBb!}f%W!y`%!|2+X!}a9X!}a>X!}a>X!}a>X!}a>X!}a;46Q48Q49Q!},+]!},1C!{Q>Q!|r+XQ26Q!|g&Q!|b%X!|b/4?Q4@Q!ssBA!v853!s?0!|A9X!|A3!|6+Y!|6T!vQ-Y!x$9Y!x$>Y!x$>Y!x$>Y!x$>Y!x$M^!x$1D!x$HY!x$5Y!x$6D!x$EY!x$;Y!x$;Y!x$<Z!x$P!#56X`!#56%]!#568\!#56d\!#567^!#567_!#56@\!#56<\!#56H!%J;b!zP+[!|#9\!|#>\!|#>\!|#>\!|#>\!|#Ma!|#1E!|#H\!|#5\!|#6E!|#E\!|#;\!|#;\!|#<]!|#R!vO-]!wg>]!wg>]!wg>]!wg>]!wgMb!wg1F!wgH]!wg5]!wg6F!wgE]!wg;]!wg;]!wg<^!wgN!#4fXd!#4f%a!#4f8`!#4fd`!#4f7b!#4f7c!#4f@`!#4f<`!#4fHf!#4fj_!{f>`!{f>`!{f>`!{f>`!{fMe!{f1G!{fH`!{f5`!{f6G!{fE`!{f;`!{f;`!{f<a!{fP!vM-a!wI>a!wI>a!wI>a!wIMf!wI1H!wIHa!wI5a!wI6H!wIEa!wI;a!wI;a!wI<b!wIL!#4/Xh!#4/%e!#4/8d!#4/dd!#4/7f!#4/7g!#4/@d!#4/<d!#4/Hj!#4/jc!{H>d!{H>d!{H>d!{HMi!{H1I!{HHd!{H5d!{H6I!{HEd!{H;d!{H;d!{H<e!{HN!vK-e!w'>e!w'>e!w'Mj!w'1J!w'He!w'5e!w'6J!w'Ee!w';e!w';e!w'<f!w'J!#3KXl!#3K%i!#3K8h!#3Kdh!#3K7j!#3K7k!#3K@h!#3K<h!#3KHn!#3Kjg!{&>h!{&>h!{&Mm!{&1K!{&Hh!{&5h!{&6K!{&Eh!{&;h!{&;h!{&<i!{&L!vI-i!ve>i!veMn!ve1L!veHi!ve5i!ve6L!veEi!ve;i!ve;i!ve<j!veH!~gX30!~g&m!~g9l!~gel!~g8n!~g8o!~gAl!~g=l!~gH32!~gkk!zd>l!zdL31!zd1M!zdHl!zd5l!zd6M!zdEl!zd;l!zd;l!zd<m!zdJ!vG-m!vGM2!vG1N!vGHm!vG5m!vG6N!vGEm!vG;m!vG;m!vG<n!vGF!~'Y4!~'%31!~'830!~'d30!~'7!|d$!~'433!~'@30!~'<30!~'I6!~'ko!zFM5!zF1O!zFG30!zF4!uY$!zF3O!zFD30!zF:30!zF:30!zF;31!zFFg01bW!#4Z&g01d8g01dS!s8'!~-$g01el!s83gA!s\-hLQ1zg01iiS4Pg01k3g01l=Q1<g01lcO2O1Q27Q4PO1O3!vD$g01n7!sw%1g01oW!s2&!td%fIO!ys%g0216S4Q!t:,22>S4R!&#W&!s%/wO1S4SO1S4TO1S4UO1S4VO1S4WO1S4Xg023US4YO5Q!sv,Q4YQ!sA$4lS4Z!%Jw&!sF+2Q4RQ4XQ!s\12!s\%Q4ZO!%+?X39!}~&6!}~95!}~e5!}~87!}~88!}~A5!}~=5!}~I;!}~c!w@'4!wV85!wV-!xD%!&~/5!w5$!}W&!s_'7Q3<Q26Q1OQ23O1S4[O2S4\Q4X!$W>'5!sW;!$TU+!'']&4]O1S4^O2S4_!si$1S!seC!%&w$S4`O1S4aO2S4bQ4XQ!%']22!{2$cO1S4dO1S4eO2S4f!t':3hO2S4g!sn7!st&MO1S4h!tH%i!s,%jO2S4k!t}=3GO1S4lO2S4m!t$44d!sk%nO2S4o!sk>kO1S4pO2S4q!sk-!vQ%r!s^:2VO2S4sQ4X!%/c/!s%h36O1!s$5S4t!s=7!sK3u!y2F2Q!sV,vO2S4w!w]81Q!wU%!sO%xO2S4y!ve>lO1S4zO2S4{!ve/!s8$|!td>9O1S4}O2S4~Q4XQ2H!w9;JO2S50!w9-!'+h$51!t'=24O1S52O2S53!tc%g026?S54Q4y!$_E%51O2S55O2S56!$^:B!s%4!w[AS57!s,%8O2S59!}mG1!'-i$5:!sh';O1S5<O2S5=!u8%Q54Q4|Q!u$%>Q!t&%?!},;IO2S5@!xN:12Q2XO1S5A!u&+2S5B!tvF3!'4j$5CO1S5DO1S5EO2S5F!#:U$6\S5GQ5Bg027:S5H!wq%2S5I!t%=4cO1S5!xR$K!#3+:p!tu/L!tu>!vS$MO2S5NQ4XQ5GQ5LQ!tV-O!wQG!'AT'S5PO2S5Q!vd;!vg$4`O1S5R!tp+!t6$S!t6F!wC%S5T!s,%UO2S5V!#5~<!t13W!t1=5TO1S5XO2S5Y!sw=11!u2$!s|1Z!s|:4eO2S5[!st-!xg%\!xG>iO1S5]O2S5^!s^-!zX%_!#;x-!}o/2O1S5`O2S5a!#3T-[O2S5b!&7<0!s$A!#AAX>!#AA%;!#AA8:!#AAd:!#AA7<!#AA7=!#AA@:!#AA<:!#AAH@!#AAj9Q!#@7>:Q!#?j::Q!#?J$!#>~3:Q!#>s$!#>E3:Q!#>2$!#=q3:Q!#=^$!#=R3:Q!#=G$!#;j3:Q!#;H$!#:}3:Q!#:j$!#:^3:Q!#:K9:Q!#:@$!#:33:Q!#9x$!#8T3:Q!#8#$!#7i3:Q!#7^$!#763:Q5F!s?$I!s?5K!s?$L!s?5!#5^$O!s?5Q!s?$!wV5!#42$!#3e3:Q!#3R$!#3$3:Q!~u%!~i4:Q!~V%!~J1:Q!~7%!~'S!t#-;!yd<;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd;;!yd8;!ydV!#8gXB!#8g%?!#8g8>!#8gd>!#8g7!%|o73A!#8g@>!#8g<>!#8gHD!#8gj=!}c<>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c;>!}c8>!}cX!s}-?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH;?!yH8?!yHT!#8'X!&/J%3!&/J83B!#8'dB!#8'7!&/J73!&/J@3!&/J<3!&/JH3H!#8'jA!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G;B!}G8B!}GV!s{-C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,;C!y,8C!y,R!#7LX!&8J%3!&8J83F!#7LdF!#7L7!&8J73!&8J@3!&8J<3!&8JH3L!#7LjE!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+;F!}+8F!}+T!sy-G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj;G!xj8G!xjP!#6nX!&@2%3!&@283J!#6ndJ!#6n7!&@273!&@2@3!&@2<3!&@2H3P!#6njI!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i;J!|i8J!|iR!sw-K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO;K!xO8K!xON!#68X!&G]%3!&G]83N!#68dN!#687!&G]73!&G]@3!&G]<3!&G]H3T!#68jM!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N;N!|N8N!|NP!su-O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x4;O!x48O!x4L!#5ZX!&OL%3!&OL83R!#5ZdR!#5Z7!&OL73!&OL@3!&OL<3!&OLH3X!#5ZjQ!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|3;R!|38R!|3N!ss-S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq;S!wq8S!wqJ!#4|XZ!#4|%W!#4|8V!#4|dV!#4|7X!#4|7Y!#4|@V!#4|<V!#4|H\!#4|jU!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p;V!{p8V!{pL!sq-W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV;W!wV8W!wVH!#4FX^!#4F%[!#4F8Z!#4FdZ!#4F7\!#4F7]!#4F@Z!#4F<Z!#4FH`!#4FjY!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U;Z!{U8Z!{UJ!so-[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;;[!w;8[!w;F!#3hXb!#3h%_!#3h8^!#3hd^!#3h7`!#3h7a!#3h@^!#3h<^!#3hHd!#3hj]!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:;^!{:8^!{:H!sm-_!vx;_!vx;_!vx;_!vx;_!vx;_!vx;_!vx;_!vx;_!vx;_!vx;_!vx;_!vx8_!vxD!#32Xf!#32%c!#328b!#32db!#327d!#327e!#32@b!#32<b!#32Hh!#32ja!zw;b!zw;b!zw;b!zw;b!zw;b!zw;b!zw;b!zw;b!zw;b!zw;b!zw;b!zw8b!zwF!sk-c!v];c!v];c!v];c!v];c!v];c!v];c!v];c!v];c!v];c!v];c!v]8c!v]B!~TYj!~T&g!~T9f!~Tef!~T8h!~T8i!~TAf!~T=f!~TIl!~Tke!z\;f!z\;f!z\;f!z\;f!z\;f!z\;f!z\;f!z\;f!z\;f!z\;f!z\8f!z\D!si-g!vB;g!vB;g!vB;g!vB;g!vB;g!vB;g!vB;g!vB;g!vB;g!vB8g!vB@!}vYn!}v&k!}v9j!}vej!}v8l!}v8m!}vAj!}v=j!}vH40!}vki!zA;j!zA;j!zA;j!zA;j!zA;j!zA;j!zA;j!zA;j!zA;j!zA8j!zAB!sg-k!v#;k!v#;k!v#;k!v#;k!v#;k!v#;k!v#;k!v#;k!v#8k!v#>!}@X42!}@&o!}@9n!}@en!}@7!{y$!}@441!}@An!}@=n!}@I4!}@km!y~;n!y~;n!y~;n!y~;n!y~;n!y~;n!y~;n!y~;n!y~8n!y~@!se-o!ud;o!ud;o!ud;o!ud;o!ud;o!ud;o!ud;o!ud8o!ud<!|bY6!|b%43!|b842!|bd42!|b84!|b85!|b@42!|b<42!|bI8!|bj41!yc:42!yc:42!yc:42!yc:42!yc:42!yc:42!yc:42!yc742!yc>!sc-3!uI;3!uI;3!uI;3!uI;3!uI;3!uI;3!uI83!uI:!|+Y:!|+&7!|+96!|+e6!|+88!|+89!|+A6!|+=6!|+I<!|+k5!yH;6!yH;6!yH;6!yH;6!yH;6!yH;6!yH86!yH<!sa-7!u-;7!u-;7!u-;7!u-;7!u-;7!u-87!u-8!{NY!%G~%4!%G~84!%G~d4!%G~74!%G~74!%G~@4!%G~<4!%G~H4!%G~j49!y,;!%CH:4!%CH:4!%CH:4!%CH:4!%CH74!%CH8!s_0!%>O:4!%>O:4!%>O:4!%>O:4!%>O74!%>O6!zpY!%>/%4!%>/84!%>/d4!%>/74!%>/74!%>/@4!%>/<4!%>/H4!%>/j4=!xj;!%9V:4!%9V:4!%9V:4!%9V74!%9V6!s]0!%4^:4!%4^:4!%4^:4!%4^74!%4^4!z:Y!%4>%4!%4>84!%4>d4!%4>74!%4>74!%4>@4!%4><4!%4>H4!%4>j4A!xO;!%/f:4!%/f:4!%/f74!%/f4!s[0!%&n:4!%&n:4!%&n74!%&n2!y\Y!%&N%4!%&N84!%&Nd4!%&N74!%&N74!%&N@4!%&N<4!%&NH4!%&Nj4E!x4;!$}v:4!$}v74!$}v2!sY0!$x~:4!$x~74!$x~0!x~Y!$x^%4!$x^84!$x^d4!$x^74!$x^74!$x^@4!$x^<4!$x^H4!$x^j4I!wq;!$t-74!$t-0!sW0!$o674!$o6-!xHY!$nn%4!$nn84!$nnd4!$nn74!$nn74!$nn@4!$nn<4!$nnH4!$nnj4M!wV8!$j>-g027X!v@'g0292!vYC!'Y%4o!'Wr%HO<O!,fN%g02:MS5cp,1S!%{#%dQ1LO3g02:m!sp&3HWF!yW%!-'?+2Q3gO1S5eO1S5fO!,lg-2S5g!sP$!s8'!%zs85f!%rN&S5!&&T$5iO1S5jO2O2g02<B!tM;3O!,hO-2!w}$!-6A'!%|B$4}O2S5k!sq&=W!sq8LQ3P!se%3P!']A,:O1S5lO2S5m!sf&>k!w3^Q2s!,/<&g02@IS5ng02A4S5o!sA-!u=&L!uW'O2S5pg02ALS5qg02B1S5rQ1gQ5oQ3LQ2@g02BPS5sQ2sQ1Lg02C2S5!+rs$LO2S5u!,0Y'!vQ'!sD&!t-,vO<g02CLQ3NO1S5w!v3'OO2S5xg02D1!y--yQ3;!sH&2JO!'cA$LQ5dO2S5z!{i+000S5{g02DbS5|!&$m+}!uU'PO2S5~!sd'!un,55O2S6!si'6!+90%S6!t7'!s_$63g02EJS64g02EfS65!t0%f1O3pB0000i272Ha!|r$7S66Q63Q64!t<'!t1$7!}e-7S68Q!tu%37O2S69Q!tj+37!tj+38O!+;G%S6:!s/';!t&&!tR%!&8R$!tR%!tL'<!tL0!sk,!tI'=!tI&!z'$6>!tI,5l!v5,m!tI,!#4X%S6@!tI05l!tI5A!uo1m!tI3B!ul'dO2S6C!ul-d!ul,e!tI,!'/o%S6E!ul1d!tI5F!ul1e!tI3G!tI&!}Y$6H!tI,4}!ul,k!tI,!&e{%S6J!tI04}!tI5K!ul1k!tI3Lg02FJS6M!&->'6N!tK'|O2Q67!sa'>!sa-!tK$OQ6MQ4y!s\&P!s\'yO2S6Q!s_-6!s_3Rf3Q5tg02G;S6Sg02GaS6TQ!{8&O2Q5~eS6UO1S6VQ6If6Q!s3%WQ6Df9!s3&XQ6?f<!s3&YQ6:f?!s3&ZQ61Q27g02HBS6[O1g02HnS6\Q!s3&INS6]Q1g!s3%lS6^!s3'JJS6_g02JnS6`!s;'KYS6ag02L8S6bQ6bg02LXS6cg02M8S6d!#9&$McS6e!#3r'6fg02NFS6gQ!s<&!#3j'6hO4g02NmS6iO7g02OMQ!t;&Q6cO2S6jg02Oof0f2Q5tQ2Dg02PaS6kO2S6lQ1f!s9%QAf0f2O2Q6kO3dg02Qm!tM%f1O3O4S6mi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q5pf0i2;7__arith!s<$;i2<8__sat220!s8$<i2=!s8&18!s8$=i2>!s8'6!s8$>i2?!s8'4!s8$?i2@!s8'2!s8$@i2A!s8&09!s8$Ai2B!sJ'!t:%Bi2C!s8'1!s8$C!sb'D!s>'3!s8$D!t4'E!s>'5!s8$E!t^'F!s>'7!s8$F!u0'G!s>'!tR%G!uZ'H!ul'!tF%Hi2I4cstr!s4$IO4Q5nQ5o!,B{+rQ4XO1S6n!}h&!#='&O!'pl$6oO2S6pQ5qQ!#:S0Q5s!#:54vQ6nQ6o!#:>%6oO2O<Q5wQ5xQ5yQ5{Q5}Q62Q66Q68Q69Q6;Q6<Q6=Q6>Q6@Q6AQ6BQ6CQ6EQ6FQ6GQ6HQ6JQ6KQ6LQ6NQ6OQ6PQ6RQ!|o$Q!|h$Q!|a$Q!|Z$Q!|S'!|A$Q!|I&Q!|D&Q!|?&Q6_!zx,aQ!|'$Q6cQ!{y$Q6hQ!{d+!u8$4Q6iO7Q6jQ6m!vd$!yT%!w>%:Q6pf!xc%;!wI%!wg%!x,%!xK%!s+$@!s+$A!s+$B!s+$C!s>-D!sP-E!sb-F!st-G!t--H!s+$IO4O@g02RLg02SYS6qQ1|Q2sg02T5Q3o!#@m$2sp!#@r0O6S6rQ!-JU&Q1LQ1LO4S6sO4Q!si&!xG&6rQ6sO4O2p+04P!#Ha&p+04Tp+04!'Wc%!#Fd'U!&9I0oO1O1S6tO2S6u!&<|$UNS6vQ1<!#HD%WQ2FO2O2!#Ls1!sn14]!sn%wO2S6xQ4XQ!si2K!siD!&9T'3i!&9R+S6yO2S6z!sx5!-Ee$6o!-EP$6{!t-A3!|6$|O2S6}!sr;1O!tI$S6~!sz%70!u&M!&B^'7!s,&2O2S73!t9>1nO1S74!t9&5!t9D5;!t#%6O2S77!w$6P!t|M19!w$-78O2S79!sx6R!sxA5eO1S7:O2S7;!u_>4hO1S7<!u_&=!ttJ35!to,>O2S7?!to6T!vTED!si%@O2S7A!si6W!vTM2\!vT/BO2S7C!xO?WO1S7D!un&E!t6D3H!t#%FO2S7G!t#>5AO1S7!-Qq%7I!t#&!u4@2Y!u/,JO2S7K!v%6[!sp%O2!s$7!#WGX!'Z|%4!'Z|84!'Z|d4!'Z|74!'Z|74!'Z|@4!'Z|<4!'Z|H4^!#WGjWQ6u!wh3Y!#7-8XQ!#6n4Z!#6n8XQ!#6G4ZQ!#697XQ!#5~4ZQ!#5h7XQ!#5>4ZQ!#5$7XQ!#4h4Z!#4h8XQ!#4A4Z!#4A8XQ!#4-4ZQ!#3p7XQ!#3N4Z!#3N8XQ!#364Z!#368XQ!~g5ZQ!~Q8XQ!~95ZQ!}{5XQ!}Y5Z!}YD!t7-Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,9Y!y,6[!y,6Y!y,6[!y,@!#7^X!']L%4!']L84!']Ld4!']L74!']L74!']L@4!']L<4!']LH4b!#7^j[!}+6]!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+9\!}+6^!}+6\!}+6^!}+B!t5-]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX9]!xX6_!xX6]!xX6_!xX>!#6\X!'_B%4!'_B84!'_Bd4!'_B74!'_B74!'_B@4!'_B<4!'_BH4f!#6\j_!|W6a!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W9`!|W6b!|W6`!|W6b!|W@!t3-a!x'6c!x'9a!x'6c!x'9a!x'6c!x'9a!x'6c!x'9a!x'6c!x'9a!x'6c!x'9a!x'6c!x'9a!x'6c!x'9a!x'6c!x'6a!x'6c!x'<!#5ZX!'`m%4!'`m84!'`md4!'`m74!'`m74!'`m@4!'`m<4!'`mH4j!#5Zjc!|&6e!|&9d!|&6f!|&9d!|&6f!|&9d!|&6f!|&9d!|&6f!|&9d!|&6f!|&9d!|&6f!|&9d!|&6f!|&9d!|&6f!|&6d!|&6f!|&>!t1-e!wV6g!wV9e!wV6g!wV9e!wV6g!wV9e!wV6g!wV9e!wV6g!wV9e!wV6g!wV9e!wV6g!wV9e!wV6g!wV6e!wV6g!wV:!#4XX!'az%4!'az84!'azd4!'az74!'az74!'az@4!'az<4!'azH4n!#4Xjg!{U6i!{U9h!{U6j!{U9h!{U6j!{U9h!{U6j!{U9h!{U6j!{U9h!{U6j!{U9h!{U6j!{U9h!{U6j!{U6h!{U6j!{U<!t/-i!w%6k!w%9i!w%6k!w%9i!w%6k!w%9i!w%6k!w%9i!w%6k!w%9i!w%6k!w%9i!w%6k!w%6i!w%6k!w%8!#3VW5!'bi%4!'bi84!'bid4!'bi74!'bi74!'bi@4!'bi<4!'biH52!#3Vjk!{$6m!{$9l!{$6n!{$9l!{$6n!{$9l!{$6n!{$9l!{$6n!{$9l!{$6n!{$9l!{$6n!{$6l!{$6n!{$:!t,-m!vT6o!vT9m!vT6o!vT9m!vT6o!vT9m!vT6o!vT9m!vT6o!vT9m!vT6o!vT6m!vT6o!vT6!~TY!'c:%5!'c:85!'c:d5!'c:75!'c:75!'c:@5!'c:<5!'c:H56!~Tko!zS551!zS850!zS552!zS850!zS552!zS850!zS552!zS850!zS552!zS850!zS552!zS550!zS552!zS8!t'-1!v#63!v#91!v#63!v#91!v#63!v#91!v#63!v#91!v#63!v#61!v#63!v#4!}RY8!}R&5!}R94!}Re4!}R86!}R87!}RA4!}R=4!}RI:!}Rj53!y~65!y~94!y~66!y~94!y~66!y~94!y~66!y~94!y~66!y~64!y~66!y~6!t%-5!uR67!uR95!uR67!uR95!uR67!uR95!uR67!uR65!uR67!uR2!|PY<!|P&9!|P98!|Pe8!|P8:!|P8;!|PA8!|P=8!|PI>!|Pk7!yQ69!yQ98!yQ6:!yQ98!yQ6:!yQ98!yQ6:!yQ68!yQ6:!yQ4!t#-9!t}6;!t}99!t}6;!t}99!t}6;!t}69!t}6;!t}0!{NY@!{N&=!{N9<!{Ne<!{N8>!{N8?!{NA<!{N=<!{NIB!{Nk;!x|6=!x|9<!x|6>!x|9<!x|6>!x|6<!x|6>!x|2!s}-=!tP6?!tP9=!tP6?!tP6=!tP6?!tP-!zLYD!zL&A!zL9@!zLe@!zL8B!zL8C!zLA@!zL=@!zLIF!zLk?!xO6A!xO9@!xO6B!xO6@!xO6B!xO0!s{-A!s{6C!s{6A!s{6C!s{+!yJYH!yJ&E!yJ9D!yJeD!yJ8F!yJ8G!yJAD!yJ=D!yJIJ!yJkC!wz6E!wz6D!wz6F!wz+p!z<$!07y,!wY$!v7&!u0%!sX$IQ6{O2g02V8S7L!'rc6!'|B,7MO2S7NO1S7O!sq770O2Q!sl,5]O2S7PO1S7Q!sU85!sU%58O1S7R!sI72P!sI&_O1S7S!sl8=!tC03hO2S7TO1S7U!sU8E!tr12O2S7VO1S7W!sU8I!sU01OQ7!v$$XO2S7YO1S7Z!u-8[!u-&\O1S7[O3!sF2!$Xq%P!$Xi%\!sT%26O1S7]!/{u&!s$'!}6YM!}6&J!}69I!}6eI!}68K!}68L!}6AI!}6=I!}6IO!}6b!wf/K!{{$Q!{K7L!{K&Q!sA8!{7$!{/6L!{/&S!s\8!{#$U!sA8!zk$W!sA8!zW$Z!t:8!z;$!z33LQ!y}%!yu6!sg1M!uY=M!uY=M!uY=M!uY=M!uY=M!uY=M!uY:M!uY9!|NYQ!|N&N!|N9M!|NeM!|N8O!|N8!/cn&!|N:M!|N=M!|NIS!|NnO!yX=P!yX=P!yX=P!yX=P!yX=P!yX=P!yX:P!yX;!se1Q!u<=Q!u<=Q!u<=Q!u<=Q!u<=Q!u<:Q!u<7!{lYU!{l&R!{l9Q!{leQ!{l8S!{l8T!{lAQ!{l=Q!{lIW!{lnS!y;=T!y;=T!y;=T!y;=T!y;=T!y;:T!y;9!sc1U!tw=U!tw=U!tw=U!tw=U!tw:U!tw5!{2YY!{2&V!{29U!{2eU!{28W!{28X!{2AU!{2=U!{2I[!{2nW!xv=X!xv=X!xv=X!xv=X!xv:X!xv7!sa1Y!tZ=Y!tZ=Y!tZ=Y!tZ:Y!tZ3!zPY]!zP&Z!zP9Y!zPeY!zP8[!zP8\!zPAY!zP=Y!zPI_!zPn[!xY=\!xY=\!xY=\!xY:\!xY5!s_1]!t==]!t==]!t=:]!t=1!ynYa!yn&^!yn9]!yne]!yn8_!yn8`!ynA]!yn=]!ynIc!ynn_!x<=`!x<=`!x<:`!x<3!s]1a!sx=a!sx:a!sx/!y4Ye!y4&b!y49a!y4ea!y48c!y48d!y4Aa!y4=a!y4Ig!y4nc!ww=d!ww:d!ww1!s[1e!s[:e!s[,!xRYi!xR&f!xR9e!xRee!xR8g!xR8h!xRAe!xR=e!xRIk!xRng!wZ:h!wZ,g02WB!v}$!vI++05ep+05J!#ez-fQ4yQ4T!u]-5g02Xa!s7&!&`^&g02YCS7^!um,!&`x'!vE/fO1!sR%gS7_!sO2O3Q!s:+!-R0+DQ!s{/h!s{7!$T6$!yzW61!yz&!/bn32DQ1=f4Q1!0pV4!+fL'2!s%1!-o%&3j!%?a+!s$7S7`!#db%a!t,7!+\e,11Q1q!sg7b!sg&cn010!s#$20!-zv%!{v_m!{v8o!{v760!{vAm!{v=m!{vH63!{v`1!t>,!/qj&S7dg02ZDS7eg02ZeS7fg02\3S7g!{R&kg02]?S7h!y%$g02^IS7iQ1gQ1zQ1g!#j]$zQ1gQ26!s9'!-Is&!s=$!t?%jO1Q27Q1gO1!0jh&g02^fS7j!s0$`3S7kg02a<S7lO4S7mO3S7ng02bFS7og02cTS7p!+yg6!s%X6nO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:Q52!%Qb$dbS8;g02f0S8<Q8;Q7pQ!sO%=g02g>S8>Q4xO1O2S8?!%j:$8@Q8>!#pl$8AO2S8BO4S8CQ1zQ7fQ7oQ8@Q58!u^$sO1Q8>Q1LO1O4S8D!sJ%g02hLS8EQ2ag02iZ!sI'!sQ/F!su-:Q4vQ4XQ8?O4S8G!s@-=Q4xQ4TQ!w_+!uU%HO1S8IO1S8JO4S8K!sr1a!sr$;Q8=Q8>Q4e!uS%LO4S8M!sP&!tj'jLS8N!te$!+og$2Q!0w]'8OO1S8PQ!t1%Q!t11^!t1$=O4S8RQ27Q7fO1O3S8SO3S8TO3S8UO3S8VO3S8WO3S8XO3S8Yg02k>S8Z!{a'!&p6'Q59p+026g02lRS8[Q1gQ59!{D$f!s2%f0O3i2J1z!||$J!%]3%59O2Q5cQ59!%s6&NQ2JQ3L!%^N$8\O2S8]O2S8^O2g02m0S8_Q59Q8^g02mSS8`Q4y!%pN$!/%i%gQ2JQ1LO3S8aO1S8!#3&$gQ4yQ3<!t-&!+rL$2JO2S8c!tP%!s6+d!#3G+g02n4S8e!t1,!-~q$!sN$f!#4l%1LQ8!%lR%8d!sB$O2!se,[S8g!se/!tj%2S8h!#55%2J!se%1KQ8d!sB$!se-oBS8i!se+8a!uA&8c!uW$!sM,hS8j!sM6dQ4y!sM'!s[$!s:$1gQ8`p!%t6'8kQ!vB'!#y?$!vC,!sK-lO2Q5!v9-S8mQ8e!sG-nQ!v0%5zQ2@Q5!v$1S8oQ8g!sT-pQ!uw/5!uw&5!uw1S8qQ8i!s\-r!uR-l!uy-S8sQ8j!sO-t!sO,5dp,1S!sP,u!sa$g!t:$gf5Q5tQ6SQ!%mW$!u%%Q8feS8vO1S8w!xR+f0O2S8xQ2@f0!sN&S8yf=Q8v!,5W%!sL$8O2S8zQ2@f8!st'5n!y?,3<f:!+wF$8{O2S8|!yL${Q8^O2S8}!#GN$!s<+!{x/!uN%~O2S90O2S91O2g030NS92Q8|Q8}Q8|Q91g0317S93!s:$|Q5tp-0Q8|O2O3Q5q!}F$g!{+$gf!%rC$4!s4%Q1gg031]S94Q2@f1f0O2O1i2K1y!sM$K!sS%S95!t}${!}u&8{O2Q8^Q90g032;S96!t1&!s%/33!t=/!s19!sJ$!w]$!/'>$32aS97!tg+3DS98Q33!tg&4O2i2L1m!sc$Li2M1n!s1$MS99!vQ$P!%}2&PO2S9:Q8]Q8~Q!tl81N!tlE!sJ$!tl+Q!tg'Q98Q1N!tb,!t]%!tX';!w}%!sZ&!x-$9<Q8\Q2Jg033hS9=!%l;%!vE&LQ3L!tO:5r!sm&3Lf0O!#@I&4S9>Q4XQ2JQ9<O<S9?OBOBS9@O<O6!%l_%!%lMR!%yA$!z#%A!%yA+8~!#5T'90!}V+9!#Bj%S9C!%yA/8~f!%yA29D!%yA/!sk,pB1!sF$Ep-0!s%/!wq7zQ6[g034MS9Fg0359S9G!y7%5bS9H!s1%6K!wp$!+}q'9Ig036lS9JQ1gQ7rO2S9KO3S9LQ!sd$Q!s?%6nO2S9M!s:04XO2S9NQ!t%$Q9I!s='VO2S9OO3S9P!#C0&37US9QQ!t^'8AS9R!s1&jS9SQ!xq+T!sk&2sO2S9UO3S9V!tC07!s?$W!tW1WO2S9X!s:02wO2S9YQ!t6$Q!s~,!&-}&S9ZO3S9[O3S9\!tu+9SS9]O2O2S9^!vo%Q9F!s~'K!tW1qO2S9_!s:'!uz+NO3Q9O!11c%9`Q!um'Q!u?,!sR+WO3S9a!s=4XO3S9b!uY1UO2S9cQ!u#%d!t,%Q!tz%!tw4!tc+!wv+bQ9c!ta'e!ta7!x\+PQ!t+C!tu+_O3S9f!s='N!s/'X!sI-!tC&O3!tB7!vn+OQ!wI'!tB&S9!{5&Q!s/,FQ!u0BX!u9-!s/%!vX%TO2S9h!vX&i!t_,!uT3!wq8a!uU4bQ!sk<^!%w{&!sF'!sN+!&%V'3:?S9j!so$!s+4!%xP%f6g03:]S9kQ1gf5O2S9lO4f6!sF'!s2$!s^&!sI$3O2S9m!sG/O4f1!t/>2!s_&6O2S9n!t&:!t\+!t:04O2S9o!t:1O4O4!%zU&g03;;S9p!%zZ7!s=9g03;_S9q!%{58!%{L?eQ!#3?'rg03<CS9sQ6f!%{T%O6S9tQ2mQ6b!%|>Ag03<jS9u!su$0O2S9vQ9sg03=MS9w!sG%>0S9x!v#$rQ!sP%1WO2S9yO3!s6&2SO2S9zO3!tN'8!tK+!up<>SS9{!upVfg03?7S9|!tJ'!~~$}!%~F'!sc?9}Q6gQ9r!tu'7!tuB!s=<!v{IQ!v`$Q9v!wv&4xO2S9~O3S:0Q9s!sE'!vz23O2S:1O3Q9}!voP?^S:2!voU!xT'@BS:3!s7$!tU%mO2S:4!tr&!z-&5O2S:5!s:03hO2!s1'nO2O3O3S:6O3S:7Q!s-%8Q9|Q9v!wgI!vO13>O2S:9O3S::Q9|Q:7!x$L!t5AzQ!|=/!srC!vu:!z}Y!v+0S:;!sVA!un%!v+%58O2S:<!uy,!tO9g03@eS:=!sB7f8O6S:>!tBFg03AIS:?!xX,1PO2S:@Q10Q3cO1O3S:A!tZ+!vcs!u5:9O6!u2B!z+$!vCE!t/;:!t/J!upO!y>X!&=5'2!s%O1!s%Q5h!#g64!s$QS:BO2!}Q0S:C!v{;;O6S:D!vO\:;!t#;<O6S:E!t#/!}Q]w!xT$1Q:<O3S:F!uL+G!y-BFQ6gQ!|>%:@Q1!sd$H!y<,8!s$3!&9h:i2N4__x1pB012Ni2O4__x!#O>$Oi2P4__x3!s4$Pi2Q4__x4!s4$Qi2R4__x5!s4$Ri2S4__x6!s4$Si2T4__p!sz%Ti2U4__p!sz%Ui2V4__p!sz%Vi2W4__p!sz%Wi2X4__p!sz%X!#NGD8ag03AlS:!&J%&:!#x+$gf3!#\,'f6O2f4!#[w+!#Xr+5O2Q2@f5!#Xo&!sc'Q3<f5Q4xO2!sk,3O2f7!#_w-3BIS:KQ!/[x$1~f4!/1`$:L!s-$!t&$!-fa$5!#9L%MQ:L!#FA$!to$7Q1LO3Q:K!t^,7!sZ+7!sZ&NQ58!sZ%Jf;Q1KQ:NQ3eO2!t}%KQ1Jf=!tQ,7!tI$!tV&O!sa->!sa$O!sa,!tA%:BQ1~f8!sW$O2f@!s?+1Lf:O2S:PfB!s:-Q3<f9!#8c%Q!#T4$:Q!,Vh&MO2S:RO2O!&LS/!s+P12N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$Xf0Q3@Q3f!v-$bQ3qO!&Uw&!s1'3bp!/eg$:Sf?fEf!1a4,FfDf<fKp+0!/h=$hp+049p+04=p+04Ap+04]O!&B5$;i2Y!&G<$3!&HD%Yi2Z!s8'!&I^$Zi2[!s8'!&HP$[i2\!s8'!&J<$\i2]!s8'!&H\$]i2^!s8'!}Z%^i2_!s8'!}f%_i2`!s8&!&KP%`i2a!s8'!&Ht$ai2b!s8'!&K+$b!&Cg&i2c2H!s^%ci2d2H!tl%di2e2r!s>%ei2f2q!s2%fi2g2H!tZ%gi2h2H!tx%hi2i2H!u>%i!sh'j2H!ut%j!s+$0i2k1q!s1$ki2l2H!vK%li2m2H!te%mi2n2H!u'%n!tc'o1!&Ee$oO3O6O8Q1iQ6\!1G5$:TQ:T!zO$fQ1?Q:TO1S:Ug03BcS:V!#l{%l!$`}$g03CiS:WQ!#ug$oQ!#ubUk!#ub4Q7jO3Q7kQ7lO4S:XQ8!|9$YQ52O2O1Q4XO4g03E3S:ZQ:Tf0O2S:!$$X&gg03EUS:\f0O1Q:WQ:XQ8BO2O3O2i2p2bspB012pO2eQ!#w~+Q7mQ8CO4eS:]Q7eQ7fQ7nQ8DQ8Xg03FR!sN'!#jT$>Q4yp+03@!&M@~!&M@8!#7K%!&MF2!#R-$1O2S:^!&MK'!#@JnfQ9|Q:1!#<%'_!#=N:3O6S:`O7S:a!#=Q':_!#;b<!#;Z$!#:d$S:b!#9{&JQ8x!uF%c!#6,%!s3$d!#4y3TS:ef0Q3@p,1Sp+04UO!{k%!&OC~!&OC9!&S?~!&S?wfQ6gQ:9!#O-'!&S79!#g3$3>O2!&S?~!&S?@!vz'|Q!&m@$5CO1S:fO2!#i/+!s4$!tz&3Q1P!s7$S:g!#;w0!#i4/:f!#i42!#i1/!sb0127!xIq!#BU2!~34!#]Q/!#^B1!~O$2O2S:hf2!#]W+S:i!s5/O4!~lC!#O&g4O6S:j!#U^F:1Q!#US$k!#O;`5O6S:l!#I6Ak!#O>j!#Ln<6O6S:m!t#-!t`G!#Jp'0!{,$!#[Y,!#5~GO!#6+$!#Ib$!#IZ$!ya3!#F7$!#Fj&0!#Fj%n!#F/,3Q1KQ:n!#F/82!#F/&!#H2+2!sj$Q!|\3!#E'3!#Dk/f0Q3fQ:SQ3;p,!&]l$Sp+03np+046O!#@w$!#3S$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$bi2q!#Be&!#8E$qi2r!s8'!#Aa$ri2s!s8'!#Bi$si2t!s8'!#B?$ti2u!s8'!td%u!s+$!#7y~!#7y:!~h6!#=k-!#=TU:1!#Re/!#c5$o!#=b'p!sdBoQ6gQ:k!}a,!za@!z@$JQ1Kf0!z:%4xO2S:qO2S:rQ2@Q:qQ:n!#L5%12Nf0p,1SO!#Ex$!&eh~!&eh::Q1iQ!#Fu-:UQ!#Fh2!#Dw&@O2!|R%!1/S'O4Q!#ER+Q!#EM0!$8P%2O3!#}\%!#EL6DO4eS:s!#EL,FQ8WQ5u!sy'W!sM$!sr'S:tQ:tO3!sn4F!sn$u!sn-GQ8VQ!$7#,!+Y{&!#F<$2FQ!$6z$4y!wy$!$5O%f0O!#V6$J!{a~!{aY!zdC9sQ!{<+!zbF!v|%qQ:qO3!zI~!zIN!$9R%8^O2Q8_!s1%!$2r%6QQ2@!sC'S:v!#7W$!s<+90O2S:wO2Q92Q6QQ:v!s+$wQ93Q6QQ6Q!$2=%6Q!$2=A95!y7%!$,Z%4y!$1k&Q!$,A/!y'e9AQ9CQ9DQ9E!y739B!y7$I!y7$D!y7$?!y7$:fB!&|h$:x!#6#E!#=xP_!#=PR36!#jO$y!#6F'zO7S:{!#c7e!#7B,|!#7BG!#bs-!#7DG8x!#>=&8O2S:}O2S:~!#\u/1!#7^$;0O2S;1Q2@Q;0Q!#\m1!|A+p+04XO2S;!#Vr$;i2v!&zs&!s8%v!{S-!|[~!|[-vi2w!tR'!#>X$w!s+$IO4!#XC+!#8DCYQ4v!#Vr'!#87<?!#82AGO4eS;3!#7B,KQ8U!#7B/!$XR,jO1!s0,f4!#7M%!sB-!#4k&!#Y8'!#7[+S;4!#7^~!#7^u1Q9s!#VX+!z|AS;5!ut+f0!ul%1!s>$6f0!v,%6>O1!#7h~!#7h@S;7Q5c!wr-!$Kp2TO1S;8O2S;9O2S;:O2S;;Q8_!sY-;:!$D6/!s?+O2S;<Q!$Vt'!sQ%O2S;=O2S;>Q1JQ!sF3!tL/1_O2S;?O2S;@O2S;AO2S;BQ92Q;<Q;=!s+$AQ93!s/$<!#8~%;<!#8~D!zs6!$B1&!u1,Q;:Q;@Q!$C{^!$C6'9:Q;9Q;?!$C'_!$BR'9<Q;8Q1_Q!$BBM9>!}d$_!u^'_O2O<OBOBO<O6S;C!}9`!#X1$!wp%D!#X++;?!#X+';@!$B5';!/=c%S;F!#X#/;?!$B53;G!#X&/!sk,!#X&$S;H!~\E;E!#='4Q:x!#bw<!#=#D!~|C!'1Q'2!{N$I!#;a&;J!$$,Ca!#<zB!#>4C1!#xP00Q1:!#T^-7S;K!#TcIT!v?'@f0!uA&LQ1JQ:df2!#rt-2O2S;MQ2@f2Q!'L2$!#Su9Tf0!sY$Mp+06A!-^Z$2S;N!s8,fGp+06;O!#Re$!#5d$!#<w~!#<w9!s+$!#<kV!#<J$!vI$OQ4x!#<v$T!#<v>J!#<v0S;P!#<y3KO4S;Qe!#<y,MQ8T!#<y/!,t<%Q4fp+02Z!#M=&!#<a$!#M=$f!#M=~!#M=~!#U['!$9u%eO2O3S;RQ9sQ;R!#MSQ!#U5$eO2S;SQ;S!#M]~!#M]Sf!#M]+f!#M]+!#5Q$4fO2S;TQ2@!sN'S;U!};%!s<+90O2S;V!#Mh$;TQ;U!s+$VQ93!s/$T!#;h&T!#MhEfQ4f!#Mh&f!#Mh~!#MhSQ!#Ma]!#LZg!z3-!sS?;R!#LWU!#LA4!zj$W!#<7$;W!#L>5Q!#L1&!s+$!#6+~!#6+rYQ4a!#KqEL!#KqAMO4eS;X!#5v,QQ8S!#d5~!#d5X!zQ9!#>S,!#d@E!#5Z$8OO2S;Y!#kJ'!ynE;LQ1Kf1!s`$!#Rk0!#KJ+fDO2S;!#iF$!#5Z~!#5Z:1K!#ap&JO2S;[!s4'PO2S;\!xg6QO4!#;\-!$rI'!#;a/!-A|&!#UK%2^!#;c$!$'s$!#8e%p,1S!#;e~!#;eC;5Q;6!#9{~!#9{I!v4$!#9|%!s2&!#9}%3;Q2@!sE+S;]!#9s$!s=,!#9t$^!#9t$3;Q;]!s+$^Q93Q3;Q3;!#9t%3;!#9tC!wu'!#9v$!v3$!#9w~!#9w~!#9wT!#IWI!#9MV:dQ2@f1!#9:~!#9:~!#9::^!#9:>;O!#92?RO4eg03GnS;_!#3N$O2S;`O6!s$1g03HOS;a!sb/!%$9%CQ8YO3O4S;beQ;bg03I\S;c!ss$!t:'lQ:XO3S;d!s['R!s/'!%$G&!%%1+!%%d&!%&G'!%&j'!%'F&Q8C!%$c+!s$,S;e!s,%ff0O4Q!t{+lQ:XQ;fO4S;geQ;gg03K0S;h!vF$!%:d%60Q6{O2S;i!%oE660Q7!~<$jQ7QO3S;k!sG65O2S;lQ7RO3S;m!sG52PO2S;nQ7SO3S;o!sh6=O2S;pQ7UO3S;q!sG6EO2S;rQ7WO3S;s!sG6IO2S;tQ7ZO3S;u!tR6[O2S;vQ7[O3S;w!sh6\O2S;xQ7]O3S;yQ64O2S;zO2S;!v=$|O2S;}O2S;~O2S<0O2S<1O2fTQ;hQ;kQ<1fP!s1$mQ<0fL!s1$oQ;~fH!s1$qQ;}fD!s1$sQ;|f@!s1$uQ;{f<!s1$wQ;zf8!s1$yQ64f7Q1t!$ey&!s$,!u-,;iQ7LQ!$?u&60!$?uVl!$?uB<2!%0}+7MO1O2S<3O2!1U:&!tX&j!tX&!sT/!%O'$S<4!sT4l!sT-A!sD4n!sr63I!sr%5!sT4p!sT7h!sT%6!sT4r!tv72!sT%7!sT4t!sT67X!sT%8!sT4v!t&7E!sT%9!sT4x!sT-:!sD&6!2]?/!s$%S<:eQ<:eg03KKQ<2!xX%1zQ1{!$D'$LYS<;O2S<<!'d_%<;Q6oQ<3O4Q1zQ!s=0~Q<4!s=574Q8A!s=52OQ<5!sT6<Q<6!s=6DQ<7!s=6HQ<8!t&6ZQ<9!s=51PQ8:O4Q27Q<<O!$q@3O3S<=O3S<>eS<?Q<>Q;hQ!#?n/!$\\S!s%~!s%&5iO1!s$~1O1S<@O1S<AO2S<BO2S<!15r16O2S<DQ2@Q26Q!sM%EO2S<!14u&3_!v]$!0eL,UO1S<GO2S<HO2S<I!sv0!#3?$m!{?%!%E]1!%<Y$!ui%S<KO2S<LO2S<M!#6K$<NO2S<OO2S<PQ;hQ3;Q<B!#H@~!#H@9:bQ!$Gl1X!$Gl~!$Gl~!$GlV!#ir[!#F4:`Q:zO7S<Q!#R+K!#jD'!zN%R!#R+I!#hi/1Jf1Q:}O2S<S!#FZ$<A!#FX0!#hG'3;!xW~!xWKO4S<TQ;hQ<FQ<O!s/$DQ<E!xn~!xn~!xn/!x[A6!$SQ0<UQ:`O7S<V!yCI!$,9%3!yO&:5O3S<W!yFPS<X!$Sn+1KQ3of0O2S<Yf1O2S<Z!#5/&~f1!$xo$<[!y^7S<\f0Q39!$Ca$+04\!#3;~!#3;~!#3;~!#3;M!#^1E!$3u+<]O7S<^!yKI<WQ6gQ!#3]]!$CU$8O2S<_O2S<`Q2@Q<[!#3h<!ym$!y0$O2S<a!y:~!y:LO4S<bQ;hQ<IQ<NQ;hQ3_Q<H!#<^~!#<^Ba!+ET'!+mg$!tw$!|M~!|M~!|M~!|Mm!%,Z%`!+2C'!$ThK!#=9-G!se,!|WZ`O2!$up$1!st$!#=:8_!y3~!y3OO4S<c!|F$MQ64!s/$JQ<L!|F~!|FC!$%\-!$%Z$!v;~!v;AS<d!#pk~!#pk~!#pk=!{R,K!{R+S<e!#pkI!{>%K!#pk9AO1f!{Z$!{4~!{4@!#\5,!#O/-g03MgS<f!#\,%1!#\,Vm!#\,CgQ88O2S<h!#zc$<hQ<A!$_f'!#Pa&<fQ<gQ89O2S<i!sO&i!sO>HO2S<j!sO&j!#4O$!sO8IO2S<k!sO&k!xL%2!#Y^,S<leQ<leg03O1Q<!ut%{!$;^$O2S<mQ1}!$;l%88Q<AO4S<nQ1zQ!s@09!s@&o!s@4HQ<GO4S<p!s@4IQ<KO4S<qQ27Q<mO1S<r!#X4+sO2S<teQ<tQ1tQ64eQ64eg03P@!wt&2!wtWn!wtBQ<rO2S<ueS<vQ<uQ;hg03QOS<w!#gt$60!tL&3!tLWo!yBDxQ1}g03R]S<yQ2Dg03SiS<z!%k\%5PO3S<{Q2aO4S<|O4S<}Q1JQ!tl-!sh$Q!sc$Q<z!%o2%!#W:%!/[c$<~O3S=0!sk%=1O4S=2!skB!%nf$aO3S=3!s^&4O4S=5!s^B:Q4j!s^&6Q6kO4S=7O4S=8!s^En!uc%=9!s^&:O4S=;!#Y:$=<O2S==O2S=>O2S=?Q;h!$2F&_!$i5$5QQ:RO2S=@!#@v~!#@vq!#OvP!$7~$<W!$7~&^O2O3S=A!#@6V!#Og'3<Q<[!sr%!#@19!#Ob+^O3S=!#7K$!#F>~!#F>v!+`W%MO2S=!+_4,5M!$H?':R!$H?'=!+_4&=!+_405M!$H?3=!+_40!sk,!v^$7S=!yiF=D!$H?s!#PBJ!yi25PO2S=HO3Q9|!#|`+S=I!yrQ`Q!%;S$<[!sx$!}O&J!yu8!#PE,aO3S=K!s}$!#},~!#},KS=!3L9&!|8':WQ<x!%3q$=M!|C&!ub&=M!ub/NO2eg03U5S=OQ<xQ<{O2eQ2Dp-0g03V@S=P!#5T&|O3g03V]S=Q!#5u,g03WgS=R!sL-S=SO4Q!sv%=SO2!&1,,101eQ<}eQ;hQ=2Q=>!#5v+59!tq+56Q<~!tq&!|['!|U-!|g%!#5{S!{2%!{>%!#5{8f@Q6UO1!{6,!{96!%`D8:iO4f!%-o'O!%$wC!$Q5V!#_R%0!$@1&!$Q#A!srG!$PZ-!/sL&O3S=T!t23:_O8!%[&C!%M->j!ss/G!%#BQ!wS+;1Q67Q;!0;^/Q1JQ;Mf3!%CE+<f!$un%!$Qd:O!#9&+!#tH$56f7p+04ZO!$}&$;!|x-!#9'~!#9'-!&+?$55O2S=U!&+B+55!&+B$=VO1S=W!s<&!&+B'55Q56!&+7'!sd%X!&$|,=YQ!&+5$!sA%ZQ6!%L?+Q=X!#9K$=X!sE$!#9M+[Q!&+'$!s[%\Q2@!tV&2S=]Q!&%5$55!sf%1KQ=X!&%50=^Q!&++$!sf%_Q=V!uD'6!&%4-=`Q!&+,$!sN%a!sN,=X!&+0,S=b!s_$!s=$1gQ8kQ8mQ8nQ8oQ8pQ8qQ8rQ8sQ8tQ!&%\0Q8wQ8yf=!&%b/!u`%Q60eS=cO1S=dQ1JQ!&%2&!tX%eO2S=f!#4%5!#3{F=CQ=EQ=FQ!#<A0!%QK9!%qy1c!s/'h!s/'!%wi1SO2S=gO3S=hQ9Y!#Hx%!%p,5!%py&=hQ9\O3S=iO!%o},!#5+%!%of+Q!%oaB5Q9lO4f5!%nN,5!sI&:h!s1+9m!sH/O!%oU-!so-!s689o!sa3!#6E[!%iuKv!%i\6}!%mM'4hO2S=j!%i\L!%Zv^z!#6r&!%7C97O6S=k!%m%\!%q|U=TQ!%ql1=l!#ZTI!%mV3=TQ:1O3S=mQ!%q?N!toBj!%jFO!#:>:!%h>F!#oS+!#e|J!$]t1<~O2!#F-1!%_SD!#;S3P!s+$Q!s+$!41p$!%<%&!#3e7!%]v'!%]1,5O2f3!%]v64O2f6O2Q=VQ!%^_'=n!#78%3<f4!%]z-55f3!sV%!so,!t8$!#:N$Q1Jf:Q1KQ:M!29$%Q!%]u&!#Ca'!#=41!s+5!#=F0!%[$4!%=5%f0!$3'$fGQ55O2fAfGf@p,1SfHfFf>fMp+01op!+67$!vv$;i2x6__sat!w-%xi2y7!s6$!+|0%yi2z!s7&!$Ns$zi2{!s7&!#ac${i2|!s7&!#fm$|i2}!s7&!$iZ$}i2~!s7&!#?<$~i30!s7&6pB2130i31!s7&7!s7$1i32!s7&!xu$32i33!s7&!tx$33i34!s7%!%Zl$3!t:%I!s+$c!s+$d!s+$e!s+$!,$S$g!s+$!,$$$i!sJ-!%Yn%!s+$k!s+$l!s+$!zG%n!sz-o!#J~8@O2S=o!%Bg'!#J~$o!xP,O2e!#I~&0!#Jv'Q!#Jq'=1O3Q!#Jl/Q!#Jg'=1O3S=p!#Jg+p!#Jg4=2!#Jg$5Q==Q;hQ6Q!tR%p,1SQ4a!#J`1!#Y]~!#Y]i!%Ve-|!#R%O:cQ;1!|G4T!$5]/Z!#wy~!#wy}!#B/9!#WJ~!#WJ0Q!#8?W4aO2S=q!#8B3!#WGNS!#64%1!{5,!xS9!$5Y']!xS0!$UF~!$UFG!#3<6=O2S=r!$vC$!#3<'r!uX,!#3<,3!#3<64!#3<=4O3S=s!#3<+s!#3<55!#3<$8Q=<!$E:%!tp+26Q4jO2S=t!th%4b!t`&!sL&!#g[$2S=uQ!,8_%3XDS=v!#kI+LQ=tO1S=w!$W]$6kO3S=x!#44a!{hjQ!$$rn<UQ<]O7S=y!#BU+!#F|\!#gX1!wJ$zO3S={!#`j'|!#aXI=qO3S=}!}+1!%?2J<YQ<_O2S=!$qd/Q<[!tb%>0O2S>1Q!#am'!zs-!}O/f0!#ac,2S>!$_j~!$_jQ!{b$uQ=x!#~h~!#~h9!z;3!%f_O=zQ9|Q=q!#Ic&!x=:Q=u!%fW~!%fW@g03YDS>3!~n+=tQ4X!#rG~!#rG|=!#?hIS>4!#qb+>!#?k5S>5Q!#qD~!#qD}!#?a~!#?aG!#p,O={Q9rO3S>6!#?YUS>7!#o}2>!&a$$!#?]9S>8Q!#ol~!#olRQ5ng03ZYS>9!&oI'4!#c$%1!3fS&JO2S>:!,J-+>9Q3LQ1Kg03[3!s]+1!,J0+!&\U+!#6-~!#6-v6hQ9|!&J'+!#6-;>:!#6-~!#6-@S>;O4S><Q1=!#<^%=t!'ho$f0O2S>=!#ho$>=Q3<Q=tQ8\O2S>>O2!,IJ$Rf1g03[US>?!se31O2S>@O2S>A!sh$@Q>>O2S>!&3h%!s<+!s~%!y-%CO2O2S>DQ92Q>AQ>B!sM3!$zm-JO1S>EO2S>FO2Q94Q>AO1!%69@>!sq$!%69$!tj%GQ>>Q>F!%Ji9<!%JiE<!sS&!&ex43<!&ex9>HQ=tQ=t!sZ&=tO2S>IQ8\Q>EQ9?OBS>JO<O6f0O4Q>D!$>P~!$>P<!#vy;:h!#vg-S>K!$W~v={Q!&T/'1!5#}%2S>L!|Z+!sc?>LQ6gQ>6!#ER'S>M!#GJ_!$Xn+6O3S>NQ9|Q!tZP!#8m$>N!sg&O!th-P!#b[H!wY&!|s%!&>=$0!$YE$>Q!#GA%Rf1!$I}&3<Q>R!|c&S!|c%T!#Gv&~f1!&>q$>Uf!$JV%2!sW$U!%wN%O2S>V!#a:4f0!~8&FO2!&<3$DO3S>W!tz$!#4i~!#4i9i353Hx!#_k$5O2i362HxpB013!&Ek$4O8!$Bs2Q!$&]$!vM%X!$&p-!#Je,Q1JQ!#Pm&Q!#Ph0>XO1g03\<S>YQ1~Q4a!sr$!$#W$k!'D`$e!#Ry26O4!#SI47!#SI=7O3S>Z!#SI'>Z!#SI58!#SI$;!$MY%!#SI2nO2S>[O2Q=!&Ck+!$;>$2S>\!uR9[O1S>]!#S<,>^!#S<~!#S<~Q6cQ!#Ruw!vv$_O3S>`!#Ru&>aQ=I!#R=H!#R25!sw$bO2S>cQ=J!#Cl0Q!#Ql~!#QlV>\Q>^!#Bd~!#Bdv>_Q9|Q=H!#BdC\!#Bd~!#Bd@Q!#Qg,>[!#Qg~!#Qg~Q>a!#LXJd!#Qg,c!#LH6e!#Qg~!#Qg~!#Qg~!#Qgt>`!#Qg%f!#QgWg!#Qg3b!#Qg@h!#Qg~!#QgT!#Lf->[Q!#L\0>[!#L\%i!#L\,Q!#LW'>[!#Ja%j!#LM&iO2S>k!#LM%j!#K~+>[!#Bh%l!#B:$mQ92Q>jQ>k!sM3!#L=$n!#L=%j!#L=H>GQ>iQ>n!#L2_>H!tN$[!#M3&[O2S>o!#KY/p!#KY+m!#KY~!#KYO!#KDx>`!#IXS>f!#IJ,q!#5i+!#IUY>Q!#>Z%r!#IK0r!ya&s!ya%tQ!#Hx6Q!#Hc~!#Hc@p!#H\%!#HVH!uX$uO2Q=N!|E&!#Er9uO1Q!#HA$5P!s]$!#HA@9!#HA6:!#HA=:O3S>v!#HA+v!#HA5;e!$fi,S>wO4g03\\S>x!$\[/zQ1{!s}%O2S>yQ<|Q1zQ>yQ=1!s/'4!s/'7!s/':Q27Q>y!$`J+S>zO3S>{O4S>|eQ>|Q7eQ1{!t&$;Q1gO2S>}Q5rO2S>~Q>~Q1{Q!s7$p-0f0!sM+p-0f1g03]kS?0!'[V&}Q1=Q5r!%p#+!$bU$9!$bUU65!$bUAf1O2!'Bq$f!'A4$371si381kn200112K000121137138i391a!s?%39!s?&2K12M!ye$9S?1Q1}!u^%Q1}!uY%Q8:Q52O4Q4XO4S?2!vq$~!sN7@Q58O4!&Aa+S?3!sS=:Q4v!s{+4!sN==Q4xO4Q4TO4S?5!sv@a!sv+6!sN@j!sN+7!sN@n!sN+8!sN@^!sN+9!y}$~O1S?:O3S?;O3S?<O3S?=O3S?>O3S??O3S?@O3S?Ag03_6S?Bg03`W!yT&!3T[%S?Cg03a_S?D!s?'qQ3o!'S]%8\f0!'H7&\O2S?EQ>;!#9&~!#9&<!#Ax>!#8hVN!#O}552O2O3S?F!#8~G!sc%?FQ9r!$,q$!#[U,!#{iG!#Zc$0!#Zc$?G!#8}%52O2S?H!#W{'?H!#Bi$3<Q?G!sR&IO!&LW/2sp!&LX~!&LXBi3:4FRfvpB213:Q!#4OC4!#4OV0!$o~B?J!$_M$?K!&l@-O2S?LeQ!s&&S?MQ7eQ>~Q?1Q?3Q?@Q!{^,<!'Vn&55O2S?!&wi$Q3<Q1~Q54Q1~Q3?!#o7&O2S?O!sO&PQ?NO2!s@,Q5!#pE+3L!#4U'1S?Qg03c!|_'?Q!$;X~!$;X:!#opf6h!#T2B!#s/,!v5+!#TD~!#TDA!'\[%55O2Q!$ZX&!s8$!$ZY'!x0$!%kb%!xD%R!$Gv,!'\U%!sf$!$ZU-?R!#K-$?R!$ZU/!'\W&!t>%!$ZE,!sV$1KQ?R!$ZE/!'\Q&!sV%!$Yp&?N!$Z@,!'\K&!sI2Rp!'\H,!sX$g!t'$gQ=UQ=YQ=ZQ=[Q=\Q=^Q=_Q=`Q=aQ!$Zc2`Q!{1&!v:+Q?O!v9-P!$]l$!{V+S!v80!sc+!v70S!v7&S!v73!t:,!v6/S!v6&S!v63!sU,!uj+P!v51!sH6SQ?O!v3,P!s:&!$]FTQ=dQ=ffEQ=c!'_H-@!#I>$@!uQ&fM!sF2H!sF%H!sF&!$]SY!$]GD!s%/!'PN:MO3!$]g6!sF+Z!#6J'!$]P5!'RB'hQ!$]K$!'Qg<!'Rd'O!tQ4hO3!t6+!t47f!sj4N!sj4YO3Q9[!tz'!$^|5!$^~M9!$^~$9!s=24!&oc%9O2O4O4f2!sc;!sL$7O2!sj$!$^e,!'Ou?9Q9n!sW1f3!t/@8!t/5O!$_l~!tX$!#wL$VO2S?T!'JU;2]!$Y5$}!$_td:D!t_G2YO2S?UQ6gQ!$ov'!$_d[!$^vK!'Kh$!#Ci$TQ:9O3Q6!{1$!$_43!vU&1!#>W'VO3Q?U!$c3~!$c3+!tJ$5AO2S?W!#F4G?W!vg~!vg6!va+9~!v\8>LO3Q?W!vL~!vL-!$ap&Q!'CJ0!uox!|Q/=mQ9y!$eBj9}!$eB9!$%GVF!#Lu+>L!'Ea$?X!#LmNX!{}&!&rh'F!s/'!|P$?VQ:1!|J&!&LP,!'EzJ!#_A-!s+$!$eM4Si3;4__x7pB013;i3<4__x8!s4$<i3=4__x9!s4$=!sV$!$e}?!s%/!$f1'!$2;$NQ2Jf9!&z\$!$f1,f:Q=eO2Q!$ev'1~Q3<f6!&zw$!#J3+!$f''5O2f:!$ft69!#>v$9!#>v&!$fp-8!$fp16O2f;!sk1:Pf?!s\-f:!sT,7O2f<!$gF3;!$gF&!#Pw$f8!'Ci$?YQ:Q!#Q4':Q!u:1?Y!#M$$f:f8!uV/!s$%!#cI'!s+M!#cs'!s+$!'D'93;!s+$<!s+$=!#nC$!s+$Uf0Q2@fU!#D1$!vf%G!$hH%NfU!$hL'OfV!$hP$f=fTf<f[p+02>O!#J{$;pB2133!s+$4i3>!$fU%1!s7$>i3?!s7&2!s7$?i3@!s7&!sY%@i3A!s7&4!s7$Ai3B!s7&5!s7$Bi3C!s7&!$h>$Ci3D!s7&!$h>$Di3E!s7&!{f$3!#LM$!$gt/i3F3H!$j5$3Fi3G3H!$iE$3Gi3H2r!tl%Hi3I2q!s2%Ii3J3H!$i7%Ji3K3H!$iU%Ki3L3H!$is%L!sk'M3H!$jP$3Mi3N2r!uw%Ni3O2q!s2%Oi3P3H!$k-$3Pi3Q3H!$kL$3Qi3R3H!$kj$3R!tr'S2H!~#$3SpB!$j%u!#Vj??J!&|G8O2S?ZeQ!s&&S?[!#Uh,4Q??Q?BQ?CQ!#^N1!&{+$8\f0Q!#^C~!#^C~!#^CI4v!#^C$\!#8TN\!#^C^!#^9'4vO2S?]!#^9+]!#^9$!#^-~!#^-UpB!#]~??K!&r=-O2S?^eQ!s&&S?_!z,-5Q?>!z#+!#W7$>!&qj%;8g03dR!#[r%;8!#[r~!#[r~!'b=%_O2S?`!#[}N_!'C]~!'C]J!~<~!~<h!'5{B!#Bh%oQ?`!$od%!'6-Q:r!#>F&q!wY$!'5z~!'5zV!#8NA=O2!&fa-O2S?aeQ!s&&S?b!}B-6Q?=!#8I9b!#8I~!#8I~!#8IC=}!#83M=}!#83haO2S?c!#83+c!#83~!#83~a!#83/deQ!s&&S?e!yo-7Q?<!yo9!$ha$!yo~!yo~!yoC{!yoH!$dN$!ydY>!#jk%>S!yQ~!yQ{j!yQ0feQ!s&&S?g!yQ-8Q?;!yQ9!$DK$!yQ~!yQ~!yQB!$Mh'!sSBf!yQ^r!yQ&s!yQ~!yQ{n!yQ0heQ!s&&S?i!yQ-9Q?:!#:m9_!#3|~!#3|~!#3|DA!#:mNA!#:mh^O2S?j!#:m+j!#:m~!#:m~^!yo0keQ!s&';_!yl%O2S?l!&_]5f3S?m!s~&?J!$41%?2Q?AO3S?nO3S?oeQ?oQ5tQ6\!$3~%pQ?nO2Q1fQ?pg03g?S?qQ1Tg03hLS?!+fiQ!s%A8IO1S?sO1!s$QS?tQ6kQ1zQ2DQ2a!s/,27Q2D!#s|$S?uQ1zQ1?Q<;O1Q:ZQ<;Q8BO2S?v!s?6!'S5'?w!sD6?O2S?x!s?6JO2S?y!s?6LO2S?z!s?6=O2S?{!s?/?{Q27!s4'O1O3S?|!#vO+O3S?}g03ifS?~Q1sQ<=Q<sQ3M!{X$!$0vN1!$0v4O2S@0Q>{O5O7Q!x~$@1dQ@1g03k8S@2p,2fxQ1TQ?rQ?tQ?uQ?}!tO&>{p+066!tQQ2!tQ5S@3Q7j!$2J$Q1s!+uU$63Q1vg03lIS@4Q8>Q7`O1S@5Q1zQ<;Q7p!$yz%z!x&'!+ue4!s/%!6fQ4@6!s_,:!sv,4SO1S@7!s7-TO1S@8!s7-UO1S@9!s7-VO1S@!sj'8<Q<6!+m:$@;!s:-5!s:&<!s:&<3!sC'=!s/'P!sz,7sO1S@=!s7-tO1S@>!s7-uO1S@?!s7-vO1S@@!s7-wO1S@A!s7-xO1S@B!tO'4!tF'A!tu-7!tu&C!s:-4!s:&D!s`'6!sC-9!sC&E!s:-8!s:&F!sW'!vn'<!vf'!v9+!t7+7pQ85!wY+7pQ86!s407!yI%!|&$!yI+G!|-/!s$OS@HQ1zg03mXS@Ig03ndS@J!&#Z%4X!u<$3!u<$!&_C$@IQ!sE&j!sE&8L!sE'27Q@I!#3s%@KQ?s!u+$mQ!&/G'!&/6'!&-}'<q!s/&!&/-'2s!z{&<@!z]%L!&`d%!sJ/!$9i%!sB8w!s=84S!s=9T!s=9U!s=9V!s=9W!s=9X!s=86n!s=87q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9!v`97x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!y>982!s=93!s=94!s=95!s=96!s=97!s=%!&7>+!s$cS@M!t3$yQ<{!s/&=0!s/'3!s/'6!s/'9Q27Q<!$Ta%S@N!s,%OO3Q27!$UY%<yO2O1S@PQ@NQ1zQ1{Q>~Q<;O2S@QQ1}!s4%Q?9Q8=!uX%!s=06Q8L!s=65Q8J!s=64Q8?!s=63!+~9+!sB42Q8B!#3q%Q!#=M,3S@RO3O9S@SQ;f!#Cg%5tQ1{g0400S@TQ6\!&{&$2S@UQ1}Q!s9,Q!s[$O4S@V!#Cm$@Ug041?S@W!#>%+6k!#>+%!#?[4@3O2S@XQ>{O5S@YQ!&|<&8Q@VO3dQ6lg042FS@ZQ16f0O1Q16f1!$<6%fQ16f2O1f1f0!'#T'6vf3!/a#$vf!,04%S@[!#{Y-Q6v!4&7$!s/%0O2!sc&6f3O1!sA$!%tx&@\Q@[!sB&4O1!t$$!sB&g042d!710%3f0n20!$\0&12!s-%0i3T2b!$^Z$Ti3U2b1!s2$!'{}$MS@]Q!uM4@\pB113T!s+$!'zg$MS@^f0Q1<Q1uQ7LQ1sO1S@!'UU's!w>%!uM$!sK%!uO$Q1<Q@_O2O3d!'NB%oS@`f6f5f4f3f2Q8[Q?pQ?n!s+$!#IN&!$N8$7!$N8V3!$N8B@af0O3i3V1l!u}$VS@bf1Q?q!y?6@YO7f0O6ON!,:X,Jg043HS@cQ@ag044SS@dQ@SO1S@ef!,6p&CQ!$b0$2Ef0g045]S@fg046kQ<=g0489O2S@gQ@e!$>X$aO3S@!'&_+!40?%@i!'#n%!4ZZ%S@j!$$X,0!tY%9BS@k!$aB%4Q@aQ@SO4!,<9:!4^2%6!4^2$S@l!,<<'0!&yr%!uJ$:LS@m!uJ&nO2O1g04;TS@oQ@a!se$g04<aS@p!sJ&qO!0\C$O!&Gk%!yp$!,JV0JQ@c!xF&8!xFW4!xFDrQ!wF0!vm+!vd+!-I]%S@s!vd2Q!v_+5Q@r!v_@!-M0%6!-M0$S@t!v_5rQ!vR%Q@oQ@r!s|&!v@9!,AFX;!tR&8!tR&u!,AI,7a!,?F%S@vO!,?IY67!,?I6!zC$!,?I4:O!,?I>67O!,?I:67O!,?IG=!{q%w!#5G&!w|%O!'%I2@x!vs&!,HG9!zA1:!zAW6!zADy!zAC!0Ym%S@z!zA<7Q@y!zA@!0]@%6!0]@$S@{!zA5y!zA/y!s|&!zA3!v/0;!v/W7!v/D|Q@!4zY'!v//2c!#;[$Q@wO3S@}!v+<8Q@|!v+5!{Y-1!uj'|!uj/|!sb&!uj1!|}Y!4`_%6!4`_$S@~Q!|i^;!|i8!4_~76!4_~@6!4_~<6!4_~H6A!|i$A0!|iBA1!|i@!yZ+=!yZW9!yZCA2Q@ef3!yZ86!$zE$!uC$!0[0%SA3!yc<;!tw&>!twW:!twD4!}m@!0__%6!0__$SA!,R#+4!{%&A4!{%-A4!sS%!{%4!u{47!u{$A0O3SA6!ur<<!ur&?!urW;!urD7!}[6~!uX+5!uX'7!uX/7!tf%!uX0!}YY!4f[%6!4f[$SA8!}Y_!4fF76!4fF76!4fF@6!4fF<6!4fFH6!4fFESA9!}V@!yE29!|B-C!|B':!yN<?!yN&B!yNW>!yND;!|B@!0a1%6!0a1$SA<!yh+8!yh';!yh/;!sS%!yh2!uD-!&dY&C!uDW?!uDD=!uD5A8!u&+9!u&'=!u&/=!tf%!u&-!{jY!4k4%6!4k4$SA>!{j_!4jw76!4jw76!4jw@6!4jw<6!4jwH6!4jwESA?!#:B@!xo'B!xo&E!xoWA!xoD@!{5@!0b+%6!0b+$SAA!y1+<!y1&!tk%F!tkWB!tkDB!z5/B!tW%!z50!zu/>!tj+=Q7L!#nk$ACg04=jSADQAD!z&%=wg04?2SAEQ4XQ54Q4f!$q/$AFO2SAGO3Q>]Q!sD+7N!sD&HO2SAIO3SA!-In$O4SAK!%=|+!tX>!vD+G!vDWC!vDDLQ@5!vD+L!u\%@KO3SAM!vG7!xM-!-VH%6!-VH$SAN!u/+>QACQ!vT+EQ=wQ!v9+!u{$!0V-$!3aU&ef0O1QAKQ@]Q!#Yk&7aQAC!#Yc%7`!#Yc17a!#Yc'AC!#Yc/!|Z&!,i9$7`Q1tg04?oSAP!s7%O2dO3QACO3Q8[Q1=QAC!sV$!uX9!0cO%6!0cO1@f0!uT,G!uT3!uQ&i3W1bpB013WSAQf1Q7af0O6!t9;I!t9&F!vk&R!t<+?!v&$!t='F!vk5S!wn'!$,B~!$,B8<XQ!'=g155O!'&v~!'&v@ATQ<D!%P#~!%P#~!%P#U<W!'CR$AUQ!&;C\!&kd,25O2SAV!&;G<!&kd+59O!&;H~!&;HQSAW!u<&!7bv$!&k>%AX!}t&!#>PL!~U$!}G$p+06HO<SAY!sk&!4o?C6JO8SAZg04@RSA[p+06Lp+06K!#3R$=tQAGf1!z^~!z^L!z[B!z9@<W!$Dr1!$7:CKQ>QQ>R!$6o>!%Vb~!%VbF1K!63U+EO2SA\Q=tO2eSA]Q8[Q5rQ4XQ5!$Sv&=t!,^h'SA^!uD%!#B]$M!xL~!xL~!xL,>!'Py0!xLISf0!xK~!xKg>>!wl&eQ3MQ1@QAGO2SA_g04B:SA`Q4XQ!#CI$aO6SAbO8SAc!#3>I!5|H$!#=5$L!#=5&SAd!s9&K!s9'!#3$$<SAeg04CPSAf!sX&!~v&A]QAbO6SAg!7r^BQAdO8SAhQA[!t3&N!tF,i!s9&M!s9,j!t7%>[QAI!#4/~!#4/~!#4/2>`!#4/Rr!zb~!zbgA\Q>[O2eSAk!#3z5>[!#3z,l!#3z~!#3z~!#3z8f!#3zUs!#3z~!#3zhi!#3z2IO2SAmQ!#3u%HO2SAnO6SAoO8SAp!#3uQQAi!#Iz+q!s7$j!s7'!~N$O<SArQAf!sO$!~Y&AkQAoO6SAs!#3jDqO8SAtg04E<SAu!#ZAU!-c'%6!-c'$SAv!#ZA^!-bn76!-bn76!-bn@6!-bn<6!-bnH6!-bnESAw!#ZA:fHQAu!veMT!ve&!7V`$SAx!#P%'J!#{F+!vv\P!vv8R!vv8S!vvA!7Vk%!,HO,K!%/&-!w'+!7V{+A!sQ7!w80cfL!#f?,!7W9ESAy!w>3!#SD+P!#;Z+z!|K,{!wU-!wL<!5A{%6!5A{$SA|!wL+I!wL^!ti,Q!#U/4}!w<%!5B;76QQA}!wi6R!wiAO!wi4J!wi8O!wi7J!wi;K!wi-!5B\ESA~!wi'!uv,O!wa+B0!uy+B1Q;h!wX;!13C%6!#\;$SB2!wX+HQ7aQB1!wY[{QB1p+06NO<SB!w%%!#Ob@QB1O8SB4!wg0PQA{O3SB5!wj-!t#&QO3SB6!s>$!45x4QB1O4SB!6w9$!84}+QB1O3SB8!x@3NO1O2SB9!xC0!vZ$!1$H&B;!xI0!14Z&SB<!xL0!sZ$=!sZ'>!xR3J!xR-!14v5SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBG!+6^$B3QBFf!xN$B4QBEf0!s1$5QBDg04EVSBH!vg,z!#:_$Q!s:,!s?%=tQAGg04Fj!s>'!&:k~!&:kM>4Q>5!#^W0@O3SB!%8B$!#Y&~!#Y&LBJ!#E=2A^!#[A%!#E+~!#E+O>7Q>8!#\g0!vf$!&,v~!&,vR1KQ>>!vW$eSBLQA_QAaO!&'l$!}a$=tf0O2!+l4$!#V;&QA_O1SBM!#5g$g04H<SBNQ5rQA_!wS$!s`'2O2SBO!&I5$A!'S\%012Mf0Q4X!t7&!sR'!}W$@f1Q!&Ti$!&/+%!sd'>>O2SBP!#xp$!s;+!&T;$BQQ92QBOQBP!sA,!&Sw%BO!&-`Af2!1'R$!,J;%BR!&St%!&R=,BQ!#el~!#elQ1!&,wV!&Pj,!,wnm!#R%%L!$vSHLQ6gQAU!$ou+:jO7SBS!'HtX>T!,hu+<[!&P3+AVO2!'4&$SBT!#g+3!'Hc+:IfJ!#90$GO4SBU!t@$!}H~!}HMpB213!%Gd$6g04HXQ28f1O2SBVep!&-q,g04IfSBWQ28Q=tQBMO3eO9!#5N~!#5NLdQ>eQ!#8}~!#8}TX!#8}3l!#8}~!#8}WgQ>hQ!#8l~!#8lWi!#8l&YQAmQAn!#8l->[!#8l/>[Q3LQAmO1SBZ!#8l$Q!#8g%m!#8g+>!}f$SB[!}i&l!#8g3n!#8g'>[!#8g,i!#8g-!sd&>iO2SB\!#8g%!s;'!&@U$B]Q92QB[QB\!sA,!&@I%B[!#8gFBR!&@G%!&?A,B]!#8]~!#8]~!#8]'!&>;+!#6~[tQ!#6^<Q!#6N~!#6N^Q!#6B1Q!#6=$>[QBZO3eO9SB^Q;hQB6QBCQ;h!-q'$QB1!1#746Q!1#7%SB_!/^t,!sR$x!sR6K!sR%`O5SBa!sU1z!sU5!0_|$SBbO5SBc!sU1}!sU5!0Qw$SBdO5SBe!sU0!0Dt36!/DV$O2SBfO5SBg!sU17!u26P!sU%hO5SBi!sU19!sU6R!sU%jO5SBk!sU1;!t[6=!sU%lO5SBm!sU1?!t+6T!sU%nO5SBo!sU1A!sU6W!sU%pO5SBq!sU1C!t[6E!sU%rO5SBs!sU1G!sU6I!sU%tO5SBu!sR-K!tX6[!sR%vO5SBwO2SBxO2SByO2SBzO2SB{O2SB|O2SB}O2SB~O2SC0O2SC1O2SC!#H7$K5SC3QB!4mA$nQ6tQ4XQAIQB_QC3p+06O!s@$j!s@'GQB_p+01hQ!1J}+4L_SC4Q!s%'g04M=SC5Q1L!&hD$C6QC5Q3<Q4jQBMO2SC7Q2!yH%C8Q!sO%6tO2SC9O2!sQ&6!&vu%C:!$&e$C;!t}$MZSC<QC5QC7!sY$!s1$:!%?J$2!1LN&f7f6O;!to+Q!tj-!t<&4n!t7+4nQBZO2SC=!tb+>Q!tW%;O2Q!t<&=!t<0n!t<6;hQBaQC2Q!vm0w!vm'`!vm3w!vm'`p+01d!t|7!v:+wO2SC?!v:,w!v:&@!v:&A!tw,7!sT$!s1$@!v5L>Q!t+%A!ug0!sn-!ug;cQC1!ug1y!ug'b!ug3y!ug'bp+01`!ug@yO2SCB!ug,y!ug&C!ug&D!ug0y!tw&C!ugO!t+$D!ug0!sn-!ug;eQC0!ug1|!ug'd!ug3|!ug'dp+01\!ug@|O2SCE!ug,|!ug&F!ug&G!ug0|!tw&F!ugO!t+$G!ug0!sn-!ug;gQB~!ug072!ug'f!ug2!s@&GQBfp+01X!ug?7!|w$H!ug+72!ug&I!ug&J!ug/72!tw&I!ugO!t+$!sn-=!sn0!ug;iQB}!ug16!ug'h!ug36!ug'hp+01T!ug@6O2SCK!ug,6!ug&L!ug&M!ug06!tw&L!ugO!t+$M!ug0!sn-!ug;kQB|!ug18!ug'j!ug38!ug'jp+01P!ug@8O2SCN!ug,8!ug&O!ug&P!ug08!tw&O!ugO!t+$P!ug0!sn-!ug;mQB{!ug1:!ug'l!ug3:!ug'lp+01L!ug@:O2SCQ!ug,:!ug&R!ug&S!ug0:!tw&R!ugO!t+$S!ug0!sn-!ug;oQBz!ug1>!ug'n!ug3>!ug'np+01H!ug@>O2SCT!ug,>!ug&U!ug&V!ug0>!tw&U!ugO!t+$V!ug0!sn-!ug;qQBy!ug1@!ug'p!ug3@!ug'pp+01D!ug@@O2SCW!ug,@!ug&X!ug&Y!ug0@!tw&X!ugO!t+$Y!ug0!sn-!ug;sQBx!ug1B!ug'r!ug3B!ug'rp+01@!ug@BO2SCZ!ug,B!ug&!$FZ%C\!ug0!#=G%C[!ugO!t+$\!ug0!sn-!ug;uQBw!ug1F!ug't!ug3F!ug'tf{!ud@FO2SC]!ud,F!ud&^!ud&_!ud0F!tt&^!udO!t+$_!ud0!sn-!ud7!u[0J!u['v!u[3J!u['vfz!u[@JO2SC`!u[,J!u[&a!u[&b!u[0J!tk&a!u[O!t+$b!u[0!sn-!u[6O4!s$9QB6eSCc!x`$7QBB!#SG/!4n#:!sB$!4\Z+SCd!sA1!4Kp'SC!#R70!4;d+SCf!s@1!4+6'SC!#R<0!3u>+SCh!s@1!3f|'SC!#RA0!3Y@+SCj!s@1!3L:'SC!#RF0!3?j+SCl!s@0!33x+SC!#RK0!3$d+SCn!s@1!2v-'SC!#RP0!2l-+SCp!s@1!2bd'SC!#RU0!2Yx+SCr!s@1!2Qj'SC!#RZ0!2J:+SCt!s@1!2C@'SCu!s@1!2<|'SCv!s@1!27>'SCw!s@1!226'SCx!s=-!227'SCyO2SCzO2SC{O2SC|O2SC}O2SC~O2SD0O2SD1O2SD2O2SD3O2SD4O2SD5O2SD6O2SD7O2SD8O2SD9O2SD:O2SD;O2SD<O2SD=O2SD>O!#O~04!u#$AI!$bC'!~+1!sE&G!$%?'+03F!~4?4[O2SD!#P0+4!&}]%D!#P0%D!#P0/4[!sO%D!#P0N!t+$!sn/=!sn0!#7O9CdQD>!uq1^!uq'1S!um3^!um'!-9Z$B!ui@^O2SD!#P2+4^!ui&!#P2%D!#P2/4^!ty&!#P2N!t+$!sn/=!sn0!ui;eQD=!ui1!z+$AIQ4!#MI2!s@&G!,co$3>!ug@aO2SD!#P2+4a!ug&!#P2%D!#P2/4a!tw&!#P2N!t+$!sn/=!sn0!ug;fQD<!ug03h!ug'k!ug2!s@&GQ4kp+03:!ug?3hO2SD!#P2+3h!ug&!#P2%D!#P2/3h!tw&!#P2N!t+$!sn/=!sn0!ug;gQD!#=/04l!ug'o!xP3l!ug'op+036!xP@lO2SD!#P2+4l!ug&!#P2%D!#P2/4l!tw&!#P2N!t+$!sn/=!sn0!ug;hQD:!ug1p!ug'!#E62!s@&GQ4rp+032!ug@pO2SD!#P2+4p!ug&!#P2%D!#P2/4p!tw&!#P2N!t+$!sn/=!sn0!ug;iQD9!ug02V!ug'u!ug2!s@&GQ4u!5Xu$!ug>2VO2SD!#P2+2V!ug&!#P2%D!#P2/2V!tw&!#P2N!t+$!sn/=!sn0!ug;jQD8!xP1v!ug'y!xP3v!ug'yp+02j!xP@vO2SD!#P2+4v!ug&!#P2%D!#P2/4v!tw&!#P2N!t+$!sn/=!sn0!ug;kQD7!ug1z!ug'|!ug3z!ug'|p+02f!ug@zO2SD!#P2+4z!ug&!#P2%D!#P2/4z!tw&!#P2N!t+$!sn/=!sn0!ug;lQD6!ug1}!ug&2H!ug3!s@%GQ2Hp+02b!ug@}O2SD!#P2+4}!ug&!#P2%D!#P2/4}!tw&!#P2N!t+$!sn/=!sn0!ug;mQD5!}z1!#MU&51!}z3!#MU&51!,e&$!}z?JO2SD!#P5+2!#MX%D!#P5%D!#P5/2!#Lh%D!#P5N!t+$!sn/=!sn0!ug;nQD4!ug05!#f&&59!ug2!s@&G!/Zh%Z!ug?52O2SD!#PA+5!#f&%D!#PA%D!#PA/52!tw&!#PAN!t+$!sn/=!sn0!ug;oQD3!ug1<!ug'?!ug3<!ug'?p+02V!ug@<O2SDc!ug,<!ug&d!ug&e!ug0<!tw&d!ugOcO2Q!sn/=!sn0!ug;pQD!#Jg03I!ug'B!#BH2I!ug'Bp+02R!ug?3IO2SDf!ug+3I!ug&!/8l%Dh!ug/3I!tw&g!ugOfO2Q!sn/=!sn0!ug;qQD!#sg05E!ug'I!xP3E!ug'Ip+02N!xP@EO2SDi!xP,E!ug&j!ug&k!xP0!#HC%Dj!ugOiO2Q!sn/=!sn0!ug;rQD!#sg05!#4c'L!ug3!#4c'Lp+02J!ug@JO2SDl!ug,!#4c&m!ug&n!ug0!#3s&m!ugOlO2Q!sn/=!sn0!ug;sQC!#sg05M!ug'O!ug3M!ug'O!-XL$!ug?MO2SDo!ug,M!ug&p!ug&q!ug0M!tw&p!ugOoO2Q!sn/=!sn0!ug;tQC!#sg05P!ug'!#Ro2!s@&GQ5Sp+02!#Rn?5PO2SDr!ug,P!ug&s!ug&t!ug0P!tw&s!ugOrO2Q!sn/=!sn0!ug;uQC!#sg05U!ug'W!ug3U!ug'Wp+02!#Rn?5UO2SDu!ug,U!ug&v!ug&w!ug0U!tw&v!ugOuO2Q!sn/=!sn0!ug;vQC!#sg05X!ug'Z!ug3X!ug'Zp+02!#Rn?5XO2SDx!ug,X!ug&y!ug&z!ug0X!tw&y!ugOxO2Q!sn/=!sn0!ug;wQC!#sg04e!ug'\!#E12e!ug'\p+02!#Rn@eO2SD{!ug+4e!ug&|!ug&}!ug/4e!tw&|!ugO{O2Q!sn/=!sn0!ug;xQC!#sg05]!ug'!$5N2!s@&GQ5_p+02!#Rn?5]O2SD~!xP,]!ug%E!'zT%E1!xP0!#EZ%E0!ugO~O2Q!sn/=!sn0!ug7!u^0`!u^'!$1V2!s@&GQ5bp+021!u^@`O2SE2!u^,`!u^&3!u^&4!u^0!#EQ%E3!u^N!t+$!sn/=!sn0!u^6!#nC:!s$7QB7eSE5Q;hQB8QBAQ!#nW-!&WQ$AF!059&QB1!&Q:%AHO!#KX0!&4r$AIQAFg04N7SE6!%P8%O!+-l%!sp$Q>IQBJQBLO9!ud9C6!|3,j!vj&!$;j&!{@-j!uw&7!xW9!tK$QB0!'c\%!u#$Q>oQBXQBYO9O4QB8eSE!$h>$;QB@QB9g04OSSE9QB:!%Cp~!%Cp~!$\FD;I!%&0/SE:!',kB!,Hw,:`!-PnQ1KQ2=f0O2SE;!$Pv$2=O2f!$m6+!%D74:I!$nL%fO1fGflO4SE!$KF$!$L`~!$L`KO2!,6T$!yO$>QB?QB!+W'$!$ot&IQ2LO2SE=Q7!8'V$1O3SE>Q1J!sJ0FO2SE?!%P]%@6!0:@$E@O3SEA!sR27!{j$B!-%0$EC!sp3KO2SEDQ7LQ54Q5_!'+u$1SEEO3SEF!sT26{O2SEGQ7OO3SEH!t83!wp$I!-+y$EJ!sD35O2SEK!-+v$EL!tV3PO2SEM!tV&7V!tV+NO3SEO!sT3RO2SEP!sT'P!sT+!tH$R!tH3=O2SES!-,V$ET!sr3TO2SEU!ux'\!sr+VO3SEW!sT3WO2SEX!tH'Y!sT+YO3SEZ!tH3EO2SE[!--W$E\!sD3IO2SE]!--T$E^!t50[O2SE_!t5'T!t5+`O3SEaO2SEbO2SEcO2SEdO2SEeO2SEfO2SEgO2SEhO2SEiO2SEjO2SEkO2SElO2SEmO2g04P2SEnQ1=QE!%Zj0S!%ZjVO!%ZjBEog04PPSEpQ@H!{G$O2O1!{H+fEQ2L!-e?%!{^-2SEqO6QE>!%X`%!s?'Q1=!vI%f0!|3-pB013WQEqQ2cfJ!t3$f0O6i3X1!~-$3XQ;hQEAQEmQ!uq&?!uq&EoQ!th&F!th+Q@6O1SErfEQ2F!tj+ErO2O6!wo&E?QEr!%ZN'Er!tf/E@!t`+!%\&,ErQE!+D/&@6!%\&1ErO!%\&&E@!%\&0!uH%F!uH%!uC-CQEl!tM&!$R%$S!~L&s!vB0]!tZ'SEtfZQEBfAQ7\Q5tQ2DQ2EQ7\Q2`!#;L$O6!t#$FQEk!vD'D!vD4!2I'$1QEEfEQ2KO1SEu!v?'!{W$vO6QEF!v7'E!v70E!wq,v!uO&K!uO%SEw!uR-HQEj!uR2!#4+$x!uR0O!uR,yfwQEGfAQ6{!uR,6{!uR3JQEi!vS30O2SEz!t#0Q!t#,{fsQEIfAQ70!vS-0!t#3LQEh!t#35O2SE|!t#0R!t#,}foQEKfAQ75!t#-5!t#3OQEg!wT'M!wT4P!wT'NfEQ2P!zj,NO2SE~O6QEO!wQ'N!wQ0N!tX+F0QE~!wT&P!y}4RQEf!tN'P!tN4R!tN'QfEQ2RO1SF!tQ+QO2SF2O6QER!tQ'Q!tQ0!w++QF2!tN&R!x|&F3!tQ-TQEe!vz3=O2SF4!vz0U!uH,5fgQESfAQ7=!vz-=!vz3WQEd!uR'U!uR4T!uR'VfEQ2TO1SF6!uR'VO2SF7O6QEW!uR'V!uR0V!uR,7!uR&T!uR'8!uR-ZQEc!tQ'X!tQ4W!tQ'YfEQ2WO1SF9!tQ'YO2SF:O6QEZ!tQ'Y!tQ0Y!tQ,:!tQ&W!tQ';!tQ-\QEb!v}3EO2SF<!v}0W!v},=fcQE[fAQ7E!v}-E!v}3^QEa!t#3IO2SF>!t#0Z!t#,?f_QE]fAQ7I!t#-I!t#/!vJ&_!vJ4[!vJ'`fEQ2[!{q,`O2SF@O6!t\,E`!vG0`!tO,AQF@!vJ&[!{q/!#Lt@=ei3Y2_H!sl$Y!%4R$fBf1g04QZSFBf1Q2`Q2`Q6lf0O5O2i3Z2Hr!sU$ZpB0120!t';i3[4HAF!'Ba$[i3\4HDI!s4%\i3]4HAF!'A7$]i3^4HDI!s4%^!sV%!sN'_3HB!s?%_i3`3HB!sh%`i3a3Hms!s3$!/Dv$oi3b4__rc!s:$!%mA$ai3c4Hinv!s4$c!+VX$n211100001012!s/$0!$q]$oi3d3Hf!uT%d!sSEe2HR!sR$e!sRC!s+$!0@]%n20!sL-124000i3f1e!u-$fi3g5Hacc!uQ%gi3h4Hac!uK%hi3i4Hsok!s4$ii3j3Hfb!s3$ji3k3Hv!s3%ki3l5Hpin!sk%li3m4Hsc!vf%mi3n4Hsc!vg%ni3o3Hl!tp$3o!&NB$!0ZA,iO1O2SFC!-]+,!0S_&!-N|+!-O6'!-OH'!-OZ'!0Qw,6kQ8NQ!0QX&FDQ!0Q>+FEO3SFFO3SFGO3SFHO3SFIO3SFJQ!/`[1FIQ!/BG1FHQ!/Ai1FGQ!/1_1FF!/1_Z;4Q;7Q!/+N8;>Q;BQ!/#Qa;DQ;FQ;GQ!-~:c!'TP0!'hB$!'gh'!0>t$!-aX$PO2SFK!'h;%!sE%ZQ9UO3SFL!'gU%!#T/&!'gQ3:h!'f92mf3!'f#/!'e[,SFM!'e\C!'=B9l!%1rC!0&_+j!-#1,SFN!'^Q|:4!%3_&:mO7SFO!t9Z!-^QE9|!'a+%:@Q>L!'[S'SFP!'][,!/%0$!'[WS!'Zs:!/VP$f1!vp%2SFQQ!%%i$1Lf3O2SFRf5O2SFSQ1JQ;MQ1Kf2Q1NQ1Pf3!sW%T!%%k$FRQ2@f3!/%s8!$}v6!'Wp$!,@g,@Q5!#O-%!3Q{+Mp!-#T'1bp+04Xp+06;O!ui%!#Xv~!#XvL!-`x&;PeQ!/$q2FEQ!-r3-!#5X+!',k~!',kX!{49!#^t,!#_T@YQ6g!#_T+!+['FE;Q2@Q8Of1O!%{p/Q!-qu~!-quA2@Q;\Q;[!-e<4FDO4eQ!-e+2Q!-d}9FJO3O4SFUeQFUQ!-dx$!-dh'FDQ;eO3SFV!-ck5FVO4SFWeQFWQ!-Us'<CQ<PQ!-HD-!-;X-!-2D7!-/F~!-/F:!0,g6!#:26FKQ=gO3Q!#9q>!#9=D!#8DD!#7S[=kQ!#6s/<e!#6s_B!/fj61gQFQQFSQ1Jf7QFT!%9V$3!-170!#6=I!s+$V!/9P%L!#65+O2!#6UP!uE%!}/~!}/;O!-2</!-/4%Q!-,Q%!-+4&!-$<@52!-$<$FX!-%T$FYO4SFZQ!-$$-53O2Q!-#u~!-#u~!-#uE!+B7'!&4,P!-#_052!#=X/!#nq'!+bG~!+bGB!,xE3=M!tv&Q=N!,Gl+FX!,Gl5FY!+R-<FYO3SF[!+R-'F[!+R-4FZeQ>wO4Q!+Qv3>yQFYQ>zO3SF\O4SF]eQF]!'E;,!+Mz&!+MV'!+M7'!+Lp'!+LQ'!+L2'?8Q?:O3SF^O3SF_O3SF`O3SFaO3SFbO3SFcQ!+BE1FbQ!'km1FaQ!'dx1F`Q!'Zn1F_Q!'T71F^Q!'Mv2:Q?iQ!'@d2Q!'@]7FcO3SFdO3SFeeQFeQ5tQ?pQFd!'@U&!&uH2!'>x16kQ!'>x-FfQ1!'=5,!'>m/!'>]0!'>R0!'>G0?zQ!'=^-SFg!&|z/@0QF\O5O7Q!u/%hdQFhQ!'<a3FfQFg!sY&F\p+066Q!';x;Q!';s%bO1SFiQ1!'6C&!';s,!0~k%sO1!';M4!';E'!';='!';5'!';,'!'7g+!':o4J!s/'!':o&!':g'!':_'!':W'!':O'!':G'!':?=<!'>7&!':%4!'9v'!'9k=<9Q!'9$]FjQ!'8+$!'-;'FXQ@OO3Q!',L$@RO9SFkQFV!zX&5tQ!''93!sF$O4SFl!''9&Q!''41!xW%!y80X!y8$SFm!#Wd'8QFl!''%$Q!'#?5FdQ!&}u6!t$%Fm!&}u6Q@cQ@aQ@dQFkO1SFn!&}k7Q@fQ@gQFnO2O!&}W%FoQ!&}73Q!&}20Fk!&dS2!&|p6Q@m!tJ&p!&Q@&!&|f%Q@p!s@&!&|aJ@rQ!u80FoQ!&{FB!ts5!&{+7!tk-!&{+%F!&{+c!&zj0c!&zj&FrO4Q!&x0J@y!uh5!&vmA!uh5!&vS7!uh-!&vS%F!&vS9@|QFn!&uO,FoQ!&u;B!tR5!&u;7!tR-!&u;%F!&u;[@~Q!vx$!&r?DA2QFn!&q;,FoQ!&pv?A4!uF5!&oX8!uF,!&oX&F!&oX7FoQ!&oD?A7!v`6!&n@7!t@-!&n@%F!&n@YA8!v^&!&kGCFoQ!&k&?A;!vN6!&id7!u4-!&id%F!&id=A=!s~6!&h`7!s~-!&h`%F!&h`WA>!v2&!&egKA@!tr6!&dI4AB!tr/!&cE%F!&cEJbO1SFsQ!&bL+Ft!&bLJALQFi!tG$!&a88!&`v/FsQ!&`[7Ft!&`[/cQFs!$'W%7b!&`[2c!$'W'Fs!&`[=bQ1tQ!&`V%b!&`V$Fs!$,-'FsQ!&_L$c!&_L3!&_20cQ!&^o+!&[v$AWQ!&V#&!&UB&AZQAcQAeQAgQAhQApQArQAsQAtQ!&;PLAv!y1&!&8W_!&8=0c!&3o+!&5>6!&4x<!&4^0!sm/!&1B+!&0|4!&0b0cQ!&0b+!&+5EQ!%b$-!%5k-!$FF-!$Cc0!tN$JQ!$;9$!$:y$!$:a-EM!/@L$Fu!s@$T!s+$\!s+$^!sL-_!/?F$FvQECO2SFwO2SFxO2SFyO2SFzO2SF{O2SF|O2SF!1:u%!sb%!$8d$IO2SF~QE`O3SG0!sD3^O2SG1QENO3SG!sb$!$:/$!$:c$EFQERO2SG3O2SG4O2SG5O2SG6O2Q!$1#$F}!#|K&xQ!$0\;!;:Q$!;=n'!;=X'!;=E'2!;=&&!;<H'!;<,'2WQ!;:Z2SG7O!$#W-JQF|!tT'zQ!$11;!s\2LQF{!s\'|Q!$0f;!s\1FuQFz!$$k12PO2!$$h/S!$#?&fkQEMfAQ2P!sy,2P!tW3TQFy!~W'4Q!$-C;!s\2\QFx!s\'<Q!$&z;!s\2^QFw!s\'>Q!$&W;!uk2vQEC!uk3[!uk2[!uk+[QE_fAQ2[!uk-[!sy/!w;&sQ!$9Q;!sS,!$%O2Q;hQG0QG!$+@&F~!$+@/Fj!{W$!$+@,IO1QF@O6QG0!$+5+!$'w-I!$4j2G2QG5!t,&G1!t,4^!t,'NfEQ2^O1QE~O6QG2!t,'NQ!$5q-^!$5q3ZQG4!$1r8Fj!$1r-QF9Q!$1`&!$10/WQG3!$4-8Fj!$4--QF6Q!$3t&!$3D/FQER!$=A8Fj!$=A-QEuQ!$=/&!$<W'!$7{7Fj!$7{-QF1Q!$7i&!$79&!x30B:!%qn$YQ!$LB-E9QB=!$Rf~!$Rf~bQ!$Qo0!#reD!$R9S;L!$R<%1!$R/>Q!$Qr~!$Qr[!$53'QFBf1QG7!$5--p!$5$EpB!$4H+!s+$]!s+$^!s>4_!s+$`!s+$!$4K%!s2$!$4C%p!$4;Gp!$44Gp!$4-g!tl$f!s+$g!s+$h!s+$i!s+$j!s+$!$3z$l!s+$!yB$3ni3p3Hhi!tQ$pf0O1n200213W!t+%2!t5$!s'$i3q2b!t4%q!s+$!95JX5m!#`$$5!:Zo5!$4\%!&Tma5i!1iU7k!1rM7!:Z{5FC!&XV/7d!1r/A!:Zf_ei3r4C18!vw%ri3s2Q!{/%si3t3Q2!+`t$t!xf+0!y49i3u3Q26!sS$u!$;=Dv3Q25!sS$v!sSEw3Q2!tb%w!sSEx3Q2!s3$3x!zj7!sS1y3Q1!+c1$y!t$Ez3Q1!+cl$z!t$E{2Q!t#%{!sR?!$?Y$|4F21!vY%|i3}4F224!s4$}!tcE~4F23!v;%~!sTD404F24!s4$40!sTE14F24!uh$41!sTE24F25!u<$42!sTE34F26!u\$43!sTE44F27!u\$44!sTE54F28!u\%5!sTE64F28!u\%6!sTE74F29!u\%7!sTE84F30!u\%8!sTE94F31!u\%9!sT?!yL$4:3A01pB214:i4;3Wao!s3$;i4<4Wlbs!s4$<i4=3Ww!s3%=i4>3US8!s3$>i4?3L!x{&?i4@3L!u|&@!txEA3L!u{&A!sSEB4L1!u{&B!sTEC4L20!tW%C!sTED4L2!s4%4D!sTEE3L!z2&E!sSEF3L!{c&F!sSEG4L1!#3}$4G!sTEH4L1!xW&H!sTEI4L!&8%%4I!sTEJ4L16!tX%J!sTEK2L!uZ%K!sR'!#5%;4L3L!#4T$4L!sSEM4L14!w2%M!tUEN4L16!tW%N!sTEO3L!#5w$4O!sSEP3L!#3@%P!sSEQ3L!#4q%Q!sSER4L12!u'%R!sTES4L18!u+%S!sTET4L15!u,%T!w3EU3L!#5F%U!sS?!#3>$V2G!t#%Vi4W2G1!s2$W!s^+!#=v52139i4X3_H!s_%Xi4Y3SST!s3$Y!tmEZ3SPB!sS$Z!sSE[3_H!tb%[!sSE\3_H!uo%\!sSCpB013!t{F]3SSS!sy$]!sSE^3RTC!sS$^!w?C!#F'W2!6JI%2!6JI82!6JId2!6JI72!6JI72!6JI@2!6JI<2!6JIH2!6JI_ep!z[&_2A!}{%_!{<?!x0%`2A5!sR$`!sRCp!zR1!sL?!zKla2A!{r%a!sREb2A!{q%b!sR'1!zIp=!zI&:!zI99!zIX!9[r/9!zI%!9[r1;!zI8<!zIA9!zI=9!zII?!#Ml`4c3HHIpB214ci4d3Hfl!s3$di4e3HKF!s3$ei4f3HIN!w}$fi4g4HOU!#6U$g!zyEh5Hstrm!sU$h!y6Ei3H!#7+%i!sSEj3HHD!sS$j!sSEk3HPV!sS$k!sSEl2HW!sR$l!sREm2H!#71$m!sREn3Hsp!sS$nf!#71Ai4o2H!#7]$oi4p4HGR!vd%pi4q2MF!s2$q!tAEr3_H!#3o$r!sSEs3_H!#3p$s!sSEt3_H!#>j$t!sSC!y>Eu3_H3!ss$u!sSC!sL$X!syEv2Zs!sR$v!sxH!#=`C!sL$!#64e2!sr'ui4w2MP!s2$w!w6Ex2M!z#%x!txHX!sLH!ul~!ul1!u:%y3Hsc!sy$!#Wr?!{g%z4El!1L1$4zi4{3Eh!s3%{!xjE|3Ew!sS%|!sS=i4}3HS!z4%}i4~3HRZ!s3$~!t/D502HBpB015!#WI+0!u>:513Hlk!sS$1i523HRG!s3$2i534HSPL!s4$3i544HFRM!s4$4i553HA!~D$55i563HDI!s3$6i571X!s1$7!t[$Li582m1!s8$8i595regs!tv$59i5:4reg!v$$5:o").
Qed.

End Walk.
End FXG.
