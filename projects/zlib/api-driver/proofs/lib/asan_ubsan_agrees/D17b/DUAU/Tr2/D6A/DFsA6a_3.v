(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the site behind fill_window's return (f + 0x19c), made by                       from the ASan text D6A/DFsA6a_3.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes (both-patched.dis l.107871-      ): the exits f + 0x1104 (need more), f + 0x110c (the break), f + 0x3e4 (the dispatch), f + 0x1f4 (the insert); lookahead is read through the frame cells SP + 160 / SP + 168; on the way on, s11 and s4 are restored from SP + 96 / SP + 88 and t2 / t3 take the two shadow offsets they held across the call; &sym_buf goes to a4 (TREGSL). No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_3 () := KReplay.lz_vm "#%=?C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!t#w5FRETL!zm25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!}L>Z01C!{Hx<ds_lookahead!tk<3mul!tl@2!tly9ds_w_sizeC9!t-Z2E17BitsLib2BR!xbn6Segs6a8s6a_segs!~zyFd!vxy>ds_lit_buf!v}$!u3xRZ!y,~indow!t-y7ds_prev!t+}!||$!t+|strm!#4272eq!#<;-!~#60!#3m|hash!~&$!ti:x00I!~D[4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#@-C!#AC,!uH-4True01!#3yt7s6a_romC>!#:_s33FXG4Walk9fillr_pcL!#B[;4bool00!tU~lk8!tU%goK!tTA1!#=dv6IREGSL!tIB2!tIxT!tI$!#;=^9SymEx2Tac6reg_in!u>=list!#H|-!sF81!|^fgetr!#=af6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#6Lk9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#Id7notK!#QlB2!vDf5cell!xyi8p!#B4%!u/<3na!#3->!sE$!#Kol6ZIface7arr_len!s~xge!#3Kh6p!#D`$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_input!#<1m<DeflBlkApi6a:zsl_outA!#VFo!#LQ+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#VG<sub!tDx<region_facts!tM=pow!sC=ad!#XP<2lt!{Yh6zp_out!t6<6of_natC!#91;length!#Ndx:cs_out_!#RY{<cs_avail!#CCc!vn'5zp_in!t|y8cs!#4Ls!zp,5dsh_K!t%x9dsh_flush!t,n!#en,6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!#3&%s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#F%d!|-'8z!#Fw&!#Q[mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#M775proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk1C!#dt?7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#Uze!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#Io<div!sC<4lxor!#{B?3!xon7TrApi6a6ubt_S8!#EOxUBT_!#LX<6modulo!#@V_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_ao!w?x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#<&2Peano2lt!siB5mkrelI!#`7?!$,b34Znat5Nat2Z6inj_lt!#u-72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'I!#vn<!$00<:pow!tgJdiv!tg1!vh<:comparison!tI>7!sL%eI!tF5:ZM!x/,!s\$!z,$!$:R=!#qD$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#gc_:FillWinMem5apar!#\|,5Lists7ListDef3nth!xK=prod00!#7Dd!#c:%_free:zr_!#Tt%K!tGA1!ux`!#|%$Expr2zw!#8[m4DS6a>ds6a!$;|E8eqb_spec!w&<7reflect!#4%=3eqb!#b+;4andb!sa=lt!sC?e!s~>neg!sa=8lt!uNB8BoolSpec00K!z::6Forall02I!#GF^!xV%8sidecon!zm_!st/c_deno!#cg_!$'C+3mkE!w/<3app!t5i6NoVa!#y?`!ss,2F0!usjF0'K!xOo5K!~ui4expr02!stp3!stp:!stp1!wLp1K!$Vk?5Instr;branch_!sX$2!sXT5!z@i=symex_read_le!#]a78eq_ind_r!#5H;9mod_small!#DQ<div_mo!#8\<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#?X4!#K9-9and_morph!sOB6eq_if!$/]88!#Le$fl!sjCmkapp2!sLB3in!#N&68ZifyInst7Inj_Z_Z!#McDappK!#B{?!#I2/3!#E:C5Psatz06!sOK4!#FW=3Pol!#FUE!sp&2!u>N2!s{K5!sOK7!tLN1!#LP?3!sD@2!#LPE8!sJF7!#JLH!#K>E2!sIE3!sIE5!u&F5!u&I3!sqF6!t`E4!smF!uOF7!#U%75False!#Rj3!#W-%or!$Nbf3rdn!#JJjed!$=JC1!$k-:?!s<26BvBase=bytes_le_to_Z!#]-n!#dI$Sym6sh0_rd!#H8B1!#GBe9scs!#GCn=!tj%_of_rev!#]E73an!#Ota!t=,7pins_okI!#B9n0!z<kvv!u\i8vb_go!#J'k8f!sup7rg!su$!#O^e6!#VI$!#u=]!sr5!|4g7flat_ok!#O]<s!#[$`!u&'sok!t5@fs!}^j8!w{&!xr]!$`0,6acc_in!$[~~k3FRf!tzg3!$21^!sn-<rng_acc_litZ!up~lk4FRsd!vz~!vz$!~j`7!ym%F7accs_ok!srg8run_acc!$&wo!$w|'dfsCA!|Xi;entry!%#7$!uog<symexF!#hO$!#5^e9sym!%$}%1!#7Ifs!uf$!$lI]!ti8!#`vf3run!$or=N00!$-r@;bv_unsigned!sPA5bv_eq!#9Ofreg!|@c!w_+_reg!#=jjchang!$`:`!st-sr_pi!$cf`!u\&5sr_i!#<Yginv!w?i4s_pc!snf9mem!#HYd!vF+_log!{+A4BvWf!$#89x01!#[V76!#_A$!sB89False!sE<8eq_tra!xuh6s!$`xc!z],:!$p\$_su!#p1>e!#p1$!#c}S!#z7+4Bool!s'$<andb_f!vM$r".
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

Definition fillr_pcL (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1104)) : word)
  else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x110c)) : word)
  else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <=? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x3e4)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1f4)) : word).

Definition fillr_go (X : deflate_state) : bool :=
  negb ((ds_lookahead X <? 262) && (flush =? 0)) && negb (ds_lookahead X =? 0).

(* the registers fill_window keeps (the both FRETL) as pins: S = var 32, SP = var 33 *)
Definition RPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172));
   (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128));
   (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3);
   (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3)].

(*       , the both image (EVENTS-<11-15 pc>-*.tsv): lookahead's shadow address (the cell SP + 160) and byte, &lookahead
   (SP + 168), lookahead (var 35), flush (SP + 80, var 34), &sym_buf (SP + 208), and on the way on the two reloads
   &head (SP + 96) and &prev (SP + 88); the exits read only the first six. A load the run made before from the same
   address takes no entry (symex reuses it): the second shadow check and lookahead re-read *)
Definition RRDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112))].
Definition RRDS6L : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := firstn 6 RRDSL.

Local Ltac fr_end :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [ first [ intros Hgo; discriminate Hgo
                   | intros _; unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr ] |];
    split; [ first [ intros Hgo; discriminate Hgo
                   | intros _; unfold DFsA6a_1.TREGSL, DFsA6a_1.FRETL; repeat split; reg1 HR Hfr ] | fr_weak Hfr ]
  end.

Lemma fillr_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETL regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x19c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fillr_pcL X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (fillr_go X = true -> IREGSL R)
    /\ (fillr_go X = false -> TREGSL R)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [7; 10; 11; 14; 20; 27; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_3 ()) [] "#>hKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008NS1Ef2f1f0O<g009mS1F!s]:Q1DQ1Ef2O8g00;HS1G!sO%5flush!sI$f3O4g00<aS1H!sC%2spf6O3g00>;S1Ig00>VS1Jg00?2S1Kg00?PS1Lf4O1O2Q1JQ!s2%g00A3S1Mg00APS1N!v]/Og00AnS1P!ti$O1O2S1QO2O2f4Q!uvH!u?&7f6f5O<Q!td$CNS1Rg00DUS1SQ!t?&!s%21!s/-!s%5!sA+!tu&TO1S1UO1S1VO1!s$/S1W!s71!s;%X!tD:!s{%WO1S1Y!s\5Z!tz=!sT6[g00F0!v5=O6S1\!vZ1Q!wK$GHS1]!w6&!t@$!{&$^O2S1_f7f6O;!ve%HmS1`!wIM8f7g00JES1af6!xd$KeS1b!s2&MCS1c!s2&NaS1df6O1O?!t8%P?S1eg00PYS1fQ1Pf6O1Q!y&,3Q1IQ1eQ1fg00Q7S1g!sG%g!sG-eQ1fQ1]!s?%!uT'O3O2O2O2g00RZS1hQ1>!s%$Ig00S4S1iQ1Sp,3RNGg00TBS1jp,2fxf;g00UIS1kQ1<!wZ1!y5+!s+2!ye5!vs$lO1S1m!wv%n!s,%oO1S1p!s2%q!xD3O1S1rg00UlS1sO3S1tf9g00VHS1uO5Q!tn'0g00WbS1vf8O1f9Q1uO5O4!vD%g00YIS1wg00YiS1xf8!w:$[OS1y!}r$[oS1z!~/,1O3S1{!#41$!w-'wQ!s^+]JS1|!s^$]jS1}!s^2~!s^'6Q15O1S20!sf%g00_ES21!tx$`RS22Q20Q1kQ15!vn$1!|k-23O1S24Q!ug$25Q!sR32Q14O1S2!xH$!sJ$7Q!sv6!sJ$8!sJ+9!sn6!t8%:!sJ+;!sJ76O1S2<O1S2=!sM&>Q!u59TO1S2?O1S2@O1S2A!sU&B!s|7:O1S2C!tH+Dg00a2S2EQ20O1S2FO3!s$/S2GO2Q1|O3S2H!vp$=g00aRS2If2f1O2S2JQ2If=f1O2O3!wK%i201rpB1120!{\%i211RpB0121O2f0Q1RQ1SQ1XQ1ZQ1[Q!~{5_f9f8!~\$Q!~WO;f:Q1af9O1Q1b!s,%c!s,%df9!~C&!}W'P!s?%!~96Q1g!sB%!~479!~47!tvS<f;Q1af!xn$b!s,%c!s,%df:!tv4:!tv>:!tv;:!tv5Q!#3},Q!#3x,!~'+?Q1tf=Q!~?1Q1vf<O1!s>&!~:'!}P&<O1Q1yO3Q!}n8!sD$|O3Q!}T+20Q!y]'Q!yO%A!yO/!yJ/!yE/!vyN>f=Q1a!tI%b!s,%c!s,%df<!vy4=!vy>=!vy;=!vy7!s{->!s{>>!s{;>!s{3!wtDCQ1tfA!wt6@O1!s>&!wt2@!wt@@!wtFE!wtG!u~'@!u~>A!u~;A!u~5!s]-B!s];B!s]1!v[DGQ1tfE!v[6DO1!s>&!v[2D!v[@D!v[FI!v[Mg!sw%!u`7E!u`1g00bY!#6LCGfFf=!#Ek&cdS2K!sY/f!#HA%1pfFO8!sK%e5S2LQ1S!sB%fF!v+$g00fES2MfFO1!s5%gbS2N!sM'p!sM,i1S2O!tY+fG!xm$g00j>S2P!sz%g00kHS2Q!y0%2PfGg00lVS2Rp,1pO1Q1_O3!#9f$miS2S!uy$A!sw&0O1g00nBS2TQ1@O1S2UO3O1S2VQ!sP'!w6$1Q!s?%!#:7&21x!w@$!w>$!s$,!tP$!v21H!v2+G!v2$Q!v,%!s=$fG!y3%2MfG!v$$Q!u{%H!sV&!sC%!uv-H!u[+!sf$Q!ul-HQ!ug3Q!u;/J!u;4!u65!{TDLQ1tfJ!{T6IO1!s>&!{T2I!{T@I!{TFN!{TF!w92J!w9+I!w9/K!w9$J!w9+J!w9/K!sV$J!w95K!w$+K!w93K!w9AM!w9H!tl'L!tl$K!tl+K!tl/L!tl$K!tl5L!t[+L!tl3L!tlAN!tlD!x}DPQ1tfN!x}6MO1!s>&!x}2M!x}@M!x}FR!x}G!vo$N!vo$M!vo+N!vo/O!vo$N!vo5O!v^+O!vo3O!voAQ!voF!tW$O!tW/P!tW$O!tW5P!tF+P!tW3P!tWAR!tWB!xFDTQ1tfR!xF6QO1!s>&!xF2Q!xF@Q!xFFV!xFGM!sq%!vZ'!~B%R!vZ5S!vI+S!vZ3S!vZAU!vZD!tK'T!tK$S!tK5T!t:+T!tK3T!tKAV!tK@!w}DXQ1tfV!w}6UO1!s>&!w}2U!w}@U!w}FZ!w}G!vN$V!vN$U!vN5W!v=+W!vN3W!vNAY!vNB!t61X!s}+X!t63X!t6AZ!t6>!w\D\Q1tfZ!w\6YO1!s>&!w\2Y!w\@Y!w\F^!w\G!v9-Z!v$+[!v93[!v9A]!v9@!sh$\!sy3\!syA^!sy<!w2D`Q1tf^!w26]O1!s>&!w22]!w2@]!w2Fb!w2GPf^!u|3_!u|Aa!u|>!sf$`!sfAb!sf:!vbDdQ1tfb!vb6aO1!s>&!vb2a!vb@a!vbFf!vbIb!uiAe!ui:fV!#UPOefdQ1afcO1Q1b!s,%c!s,%dfc!#f`+ndS2WQ1Sfeg00omS2X!ti'NQ13O1g011;S2Yg011ZS2Z!s8$29S2[Q1fQ1afdO1O2g013QS2\!s:/O7!xQ$!t''14iS2]!t''OQ2Y!s%$Z!#bI$^Q!sw&b!sc%Q!sr&b!sr965S2_!sr-!se+c!se1c!se-g017AS2`!sj'8RS2a!sj%!v`&1SQ1d!sX$6!sV%9^S2b!sV$!sH$!sD'4!sD%:mS2c!sA23!sA%<PS2d!wrMffe!sg'<g01=lS2e!sK$!vk&!u~&!uF&!sQ'5O!#=f'!#3[EiQ1tfg!{w6fO1!s>&!{w2f!{w@f!{wFk!{wG!xC$gQ!z73!y4'!xH'aff!xH/!s5&!y//hQ!yv0!yi-g!yi1g!s`6!yd:!s`0c!s`0`!s`&!yZ7g!yZ&Q!yU%h!y:+g!yU&Q2c!s<2!#6O$!yKNifh!sb'<Q!yF-g!yF%!s,$!u$$!sL'!yF2!us'i!vU<h!vU1h!vU3i!vU<!s`0c!s`0`!s`&!vU7h!vU1i!v?+h!vU-!s<1!vUTjfi!sb'!vU0h!vU%!s,$!u$$!sL'5!|sNmQ1tfk!|s6jO1!s>&!|s2j!|s@j!|sFo!|sLk!xX<j!xX1j!xX3l!xX<k!xX1k!xX3l!xX9k!xX1l!xB+k!xX-!s<1!xXTmfl!sb'!xX0k!xX%!s,$!u$$!sL'5!|,7m!uq<l!uq1l!uq3m!uq9l!uq1m!u[+l!uq-!s<1!uqTnfm!sb'!uq0l!uq%!s,$!u$$!sL'5!{ILqQ1tfo!{I6nO1!s>&!{I2n!{I@n!{IFs!{ILo!wt<n!wt1n!wt3p!wt9o!wt1p!w^+o!wt-!s<1!wtTqf!sb+!wt0o!wt%!s,$c!s,%!sL%5!ze0!u5$q!u59p!u51q!tw+p!u5-!s<1!u5Trfq!sb'!u50!wK$b!s,%c!s,%!sL%5!z%JuQ1tfs!z%6rO1!s>&!z%2r!z%@r!z%Fw!z%G!w8$s!w89r!w81t!vz+s!w8-!s<1!w8Tuft!sb'!w80s!w8%!s,$c!s,%!sL%5!yE-!te$u!tO+t!te-!s<1!teTvfu!sb'!te0t!te%!s,$c!s,%!sL%5!xuHyQ1tfw!xu6vO1!s>&!xu2v!xu@v!xuF{!xuG!vh$w!vR+v!vh-x!s<+w!vhWyfx!sb'!vh0w!vh%!s,$c!s,%!sL%5!xM+cfy!tJ+x!tJWzfy!sb'!tJ0x!tJ%!s,$c!s,%!sL%5!x2F}Q1tf{!x26zO1!s>&!x22z!x2@z!x2Ep+01@!x5Gcf{!vP+z!vPW}f|Q1df{!vP3{!vP%!s,$c!s,%!sL%5!wr&!t2N~f}Q1df|!t23|!t2%!s,$c!s,%!sL%5!wZCp+01BQ1t!vF$!w`6~O1!sA,!wc2~!wc@~!wcID!wcG!vAMp+01A!u$&df~!vG$1Ig01?ES2f!sD$O1Q1I!sw&!s6+Q2Og01@cS2g!t-@Q1d!t+$O1O8!vZ$!si%!#^G%!s3$g01B<S2h!s\'O2S2iQ1DO!#['2p+01C!#fu@!xR,!ty+b!s0+c!s0+d!s0&!x^IF!x^&D!x^5!ta$!xa%D!xa6!sE&!xd=!sG+!xgEH!xgC!s@%f0Q!w~%C!w~2D!w~'Q!wyIC!wy'!y:$D!wy/DQ!wg=F!#k^B!t`,E!t`RD!t`'F!sd%!t`-E!t`>G!#hu>!yG1E!yG+E!yG+E!yG+E!yGKJ!yG&H!yG9G!yG%H!yG:G!yGCG!yGIL!yGK!wX,G!wXRG!wX'!z`%!wX/H!wX>J!#mOB!tNKH!tN'J!tS$!tN/I!tN>K!#j~<!x~1I!x~+I!x~+I!x~+I!x~KN!x~&L!x~9K!x~%L!x~:K!x~CK!x~IP!#3GL!wFKJ!wF'L!tV%!wF-L!wF>N!#oFAp+01M!sf>O!#oF:!x+1M!x++M!x++M!x++M!x+KR!x+&P!x+9O!x+%P!x+:O!x+CO!x+IT!x+M!v^$O!v^>R!v^IP!v^+P!v^+P!v^+PO1O5g01BY!#?SB!$_+'ra!#?`-,2HHO<!v,$IQ1JQ1D!sD$O2Q1J!s0$g01D;S2jQ1O!$Pv,1!$Qo%k!#oj$lO1S2mO2S2nO2S2oO2S2p!s{-Kp,1SO2S2qQ1Jg01DXS2r!#Q,$N!$\F3!s+-28O1S2sO1S2t!$W<32uO2S2vQ!tB%wO2S2x!tB%g01E5S2yQ1K!#kc'!uH$Q2r!#kt,QO2!sc$O2S2z!t|/!#bK'!s[,]!s[7{!s[1_!s[3!#Zn'M!v\$!$CK'2S2|!sm-}!sm1R!sm3!#vq,!s[,~!s[1a!s[3!s7&!w#,2CO1S30!vY$31!sp,32!sp/g01EQS33!yQ$!sv-!s8+Q2rg01F]S34g01G=S35Q1fg01G]Q1d!uX'1O2S36O1S37g01I>!sA/S38O2S39O2S3:!tT+;!tQ/JaS3<!tQ,2y!tQ$!s8'!#^X$g01Kl!tA3=O2S3>!s{+?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3F!#5F%pQ3F!#47FW!#47%U!#478T!#47$U!#479T!#47BT!#47HY!#KGF!uI%IQ2xQ3E!uRG[!uR&Y!uR9X!uR%Y!uR:X!uRCX!uRI]!uRG!uI%IQ2zQ3D!uRG_!uR&]!uR9\!uR%]!uR:\!uRC\!uRIa!uRG!uI%IQ2{Q3C!uRGc!uR&a!uR9`!uR%a!uR:`!uRC`!uRIe!uRG!uI%IQ2}Q3B!uRGg!uR&e!uR9d!uR%e!uR:d!uRCd!uRIi!uRG!uI%IQ2~Q3A!uRGk!uR&i!uR9h!uR%i!uR:h!uRCh!uRIm!uRG!uI%IQ32Q3@!uRGo!uR&m!uR9l!uR%m!uR:l!uRCl!uRH21!uRF!uI&IQ3;Q3?!uRF23!uR%21!uR820!uR$!sD&!uR420!uRB!sG%!uRE5!uRG;Q3?g01MK!#DNdJQ1KQ1E!#>Q$1EQ1DO2O2g01Nf!t'i!sN'O2S3GQ1J!s6'Q1N!$pZ$3HO2S3I!tC$PE!tC]A!tC'g01QbS3JQ2i!#Fp+Q!#Fk-2sO1S3KO1S3LO2S3MO2S3N!tP$S<!tPT2r!#Fo22<O1S3OO1S3PO1S3Q!#AX$R!sQ-;O1S3SO1S3T!#GU3!s%2lO1S3U!si%VO1S3!$~H/S3XO2O2S3YQ3R!u~,g01T_S3ZQ!#a4&3YO2S3[!s-&\!|%$Zp,1Sg01V7S3]O2S3^!s=%!#Gu0S3_!s='!#GW-S3`!s='!#G9&2|O2S3a!s='!#Fa-S3b!s='!#FC%g01WAS3cO2S3dQ3Z!#Ed,!#Du$eO2S3fO2S3gO2S3!yX$iO2S3jO2S3k!#Ci$3\Q3k!~=G;!~=&9!~=98!~=%9!~=:8!~=C8!~=I=!~=G!uI%IQ3^Q3j!uRG?!uR&=!uR9<!uR%=!uR:<!uRC<!uRI!$rJF!uI&IQ3_Q3i!uRGC!uR&A!uR9@!uR%A!uR:@!uRC@!uRI!$p$F!uI&IQ3`Q3h!uRGG!uR&E!uR9D!uR%E!uR:D!uRCD!uRI!$nwF!uI&IQ3aQ3g!uRGK!uR&I!uR9H!uR%I!uR:H!uRCH!uRIM!uRG!uI%IQ3bQ3f!uRGO!uR&M!uR9L!uR%M!uR:L!uRCL!uRIQ!uRG!uI%IQ3dQ3e!uRGS!uR&Q!uR9P!uR%Q!uR:P!uRCP!uRIU!uRGdQ3e!sz$Q!%>}<!#;]$+02S!$uQ%1XOS3lp+02TO!$u<$1YmS3mQ1S!s;$p,1SQ3]!uQ%!s=,!#;Y/!sB4]!sB>!#;c,!sB4!#;h,!sB4!#[2&3c!w,&f!s%$J!#;n+f1O2S3n!#Zk$!%0~%3oQ3:O2S3pQ2yQ1Kf2O2S3qg01[AS3r!t,&Yf4f3O4!v}%S3s!w-+000i234len'!w<$3i242P!s2%4!vL%\TS3t!tu,!#?E&RO2S3uQ2h!w9%O2S3vO!sY&]kS3w!w9,!uA-<!uA0x!s:$oQ3>O2S3yQ!tg1!t_%!tY/_NS3z!we53!vi$z!w&5!s?0!#?U/3!vL%Q!#\Z${!sK&U!#]5,3=!zM'!zG%!s$7!|nGX!|n&V!|n9U!|n%V!|n:U!|nCU!|nI!$gGF!|4%V!wy%!zX+W!|/9W!|/>W!|/>W!|/>W!|/>W!|/;3nQ3pQ3qQ!{S+\!{S1|!yj>Q!{@+WQ3uQ!{$&Q!z{%W!z{/3xQ3yQ!ssBz!v853!s?0!zZ9W!zZ3!zO+X!zOT!vQ-X!x$9X!x$>X!x$>X!x$>X!x$>X!x$M]!x$1}!x$HX!x$5X!x$6}!x$EX!x$;X!x$;X!x$<Y!x$P!#3OF\!#3O%Z!#3O8Y!#3O$Z!#3O9Y!#3OBY!#3OH!$o:F!xi+Z!z@9[!z@>[!z@>[!z@>[!z@>[!z@M`!z@1~!z@H[!z@5[!z@6~!z@E[!z@;[!z@;[!z@<\!z@R!vO-\!wg>\!wg>\!wg>\!wg>\!wgMa!wg040!wgH\!wg5\!wg5!ssBz!v853!s?0!wg9\!wg<]!wgN!#3#F`!#3#%^!#3#8]!#3#$^!#3#9]!#3#B]!#3#Hb!#3#N^!z#>_!z#>_!z#>_!z#>_!z#Md!z#11!z#H_!z#5_!z#61!z#E_!z#;_!z#;_!z#<`!z#P!vM-`!wI>`!wI>`!wI>`!wIMe!wI12!wIH`!wI5`!wI62!wIE`!wI;`!wI;`!wI<a!wIL!~HGd!~H&b!~H9a!~H%b!~H:a!~HCa!~HIf!~HOb!ya>c!ya>c!ya>c!yaMh!ya13!yaHc!ya5c!ya63!yaEc!ya;c!ya;c!ya<d!yaN!vK-d!w'>d!w'>d!w'Mi!w'14!w'Hd!w'5d!w'64!w'Ed!w';d!w';d!w'<e!w'J!}dGh!}d&f!}d9e!}d%f!}d:e!}dCe!}dIj!}dOf!yC>g!yC>g!yCMl!yC15!yCHg!yC5g!yC65!yCEg!yC;g!yC;g!yC<h!yCL!vI-h!ve>h!veMm!ve16!veHh!ve5h!ve66!veEh!ve;h!ve;h!ve<i!veH!}$Gl!}$&j!}$9i!}$%j!}$:i!}$Ci!}$In!}$Oj!x}>k!x}L30!x}17!x}Hk!x}5k!x}67!x}Ek!x};k!x};k!x}<l!x}J!vG-l!vGM1!vG18!vGHl!vG5l!vG68!vGEl!vG;l!vG;l!vG<m!vGF!|DF30!|D&n!|D9m!|D%n!|D:m!|DCm!|DH32!|DOn!x_M4!x_19!x_Ho!x_5o!x_69!x_Eo!x_;o!x_;o!x_;30!x_Fg01`i!~s'g01bJg01be!s8'!|G$g01d>!s83eS!s\-f^Q22g01h;S4:g01iEg01jOQ1<g01k5O2O1Q2EQ4:O1O3!vD$g01l!x6$0O1g01mi!s2&!td%fIO3!uZ$g01oHS4;!t:,20PS4<!%G=&!s%/^O1S4=O1S4>O1S4?O1S4@O1S4AO1S4Bg021gS4CO5Q!sv,Q4CQ!sA$3>S4D!$t_&!sF+1Q4<Q4BQ!s\11!s\%Q4DO!$\}F35!|?%33!|?832!|?$!sD&!|?432!|?B!sG%!|?E7!|?F!uY+3!uo84!uo-!v#%!&;}5!uh$!u=%!s_+6Q2rQ3uQ1NQ3PO1S4EO2S4FQ4B!$=]'5!sW;!$:O+m!$::'4GO2S4H!sf$1S!sbC!$[U$S4IO1S4JO2S4KQ4BQ!$\C6UO1S4LO1S4MO1S4NO1S4OO2S4P!t3:3TO2S4Q!sv;2!$]+$4R!tP%S!$Vy%4T!u&=!{l%S4U!sz44N!se'V!se>V!sI%W!se-!vM%X!s[=!ui%YO2S4ZQ4BQ!$`J-!s%h2lO1!s$5S4[!s=7!sK3\!y3G1!&4h$4]!s^,^O2S4_!wa81Q!wY%!sO%`O2S4a!vr>WO1S4bO2S4c!vu/!s8$d!tl>9O1S4eO2S4f!s^$4!sR>!y>$gO2S4h!wI-!&8q$4i!tk>QO1S4jO2S4k!tk%g024QS4lQ4a!$Eu%4iO2S4mO2S4nQ!$DEA!s%4!wkAS4o!s,%pO2S4q!wqI!uc%r!sl+2S4s!u2%Q4lQ4dQ!tz%tQ!s|%u!}3;!s`$v!xP:12Q2?O1S4w!t6/x!tpF!$hx%4y!s,%zO2S4{!#8v$4nS4|Q4xg025LS4}!wh%2S4~!|l>M!sI$50!#3+:o!to-51!to>;O1S52O2S53Q4BQ4|Q51Q!tS,54!wEGV!t</5!v[;!v^$4IO1S56!sW+!sY$7!t3F!w:%S5!&OM$59O2S5:!#5{<!t1/S5;O2S5<!t4=!s|$2S5=!sw=11!u2$!u/1>!sy:4OO2S5?!~8/zO2S5@!xA>SO1S5AO2S5B!s^-!zO$5!#;z/!}`/O!tV%D!t8/EO2S5E!%Vs0!s$A!#?YF:!#?Y%8!#?Y87!#?Y$8!#?Y97!#?YB7!#?YH<!#?YN8Q!#>O>9Q!#>,:9Q!#=e$!#=939Q!#=-$!#<[39Q!#<K$!#<539Q!#;}$!#;q39Q!#;^$!#:%39Q!#9W$!#9439Q!#8y$!#8m39Q!#8Z99Q!#8G$!#8:39Q!#8#$!#6[39Q!#64$!#5v39Q!#5k$!#5C39Q4{!s?$!#4\29Q!#4L$!#4+39Q!#3q$!#3a39Q!#3B$!~m49Q!~H%!}x49Q!}h%!}>49Q!}3%!}#49Q!|l%!|`19Q!|P%!|DS!t#-:!yd<:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd;:!yd8:!ydV!#7$F>!#7$%<!#7$8;!#7$$<!#7$9;!#7$B;!#7$H@!#7$N<!{|<=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|;=!{|8=!{|X!s}->!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH;>!yH8>!yHT!#6DF!%T#%3@!#6D8?!#6D$@!#6D9?!#6DB?!#6DHD!#6DN@!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`;A!{`8A!{`V!s{-B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,;B!y,8B!y,R!#5eF!%]-%3!%]-83!%]-$3!%]-93!%]-B3!%]-H3H!#5eND!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E;E!{E8E!{ET!sy-F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj;F!xj8F!xjP!#5/F!%dn%3!%dn83!%dn$3!%dn93!%dnB3!%dnH3L!#5/NH!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&;I!{&8I!{&R!sw-J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO;J!xO8J!xON!#4QF!%lA%3!%lA83!%lA$3!%lA93!%lAB3!%lAH3P!#4QNL!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg;M!zg8M!zgP!su-N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x4;N!x48N!x4L!#3sF!%t0%3!%t083!%t0$3!%t093!%t0B3!%t0H3T!#3sNP!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL;Q!zL8Q!zLN!ss-R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq;R!wq8R!wqJ!#3=FV!#3=%T!#3=8S!#3=$T!#3=9S!#3=BS!#3=HX!#3=NT!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z1;U!z18U!z1L!sq-V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV;V!wV8V!wVH!~_GZ!~_&X!~_9W!~_%X!~_:W!~_CW!~_I\!~_OX!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn;Y!yn8Y!ynJ!so-Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;;Z!w;8Z!w;F!~%G^!~%&\!~%9[!~%%\!~%:[!~%C[!~%I`!~%O\!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS;]!yS8]!ySH!sm-^!vx;^!vx;^!vx;^!vx;^!vx;^!vx;^!vx;^!vx;^!vx;^!vx;^!vx;^!vx8^!vxD!}KGb!}K&`!}K9_!}K%`!}K:_!}KC_!}KId!}KO`!y8;a!y8;a!y8;a!y8;a!y8;a!y8;a!y8;a!y8;a!y8;a!y8;a!y8;a!y88a!y8F!sk-b!v];b!v];b!v];b!v];b!v];b!v];b!v];b!v];b!v];b!v];b!v]8b!v]B!|mGf!|m&d!|m9c!|m%d!|m:c!|mCc!|mIh!|mOd!xu;e!xu;e!xu;e!xu;e!xu;e!xu;e!xu;e!xu;e!xu;e!xu;e!xu8e!xuD!si-f!vB;f!vB;f!vB;f!vB;f!vB;f!vB;f!vB;f!vB;f!vB;f!vB8f!vB@!|7Gj!|7&h!|79g!|7%h!|7:g!|7Cg!|7Il!|7Oh!xZ;i!xZ;i!xZ;i!xZ;i!xZ;i!xZ;i!xZ;i!xZ;i!xZ;i!xZ8i!xZB!sg-j!v#;j!v#;j!v#;j!v#;j!v#;j!v#;j!v#;j!v#;j!v#8j!v#>!{YGn!{Y&l!{Y9k!{Y%l!{Y:k!{YCk!{YH40!{YOl!x?;m!x?;m!x?;m!x?;m!x?;m!x?;m!x?;m!x?;m!x?8m!x?@!se-n!ud;n!ud;n!ud;n!ud;n!ud;n!ud;n!ud;n!ud8n!ud<!z{F42!z{%40!z{9o!z{$!sD&!z{5o!z{Co!z{I4!z{N40!w|:41!w|:41!w|:41!w|:41!w|:41!w|:41!w|:41!w|741!w|>!sc-2!uI;2!uI;2!uI;2!uI;2!uI;2!uI;2!uI82!uI:!zEG6!zE&4!zE843!zE%4!zE943!zEB!sG%!zEE8!zEO4!wa;5!wa;5!wa;5!wa;5!wa;5!wa;5!wa85!wa<!sa-6!u-;6!u-;6!u-;6!u-;6!u-;6!u-86!u-8!ygG!%+V%4!%+V84!%+V$4!%+V94!%+VB4!%+VH4!%+VN48!wF;!%#x:4!%#x:4!%#x:4!%#x:4!%#x74!%#x8!s_0!${#:4!${#:4!${#:4!${#:4!${#74!${#6!y1G!$z_%4!$z_84!$z_$4!$z_94!$z_B4!$z_H4!$z_N4<!w';!$v-:4!$v-:4!$v-:4!$v-74!$v-6!s]0!$q6:4!$q6:4!$q6:4!$q674!$q64!xSG!$pn%4!$pn84!$pn$4!$pn94!$pnB4!$pnH4!$pnN4@!vh;!$l>:4!$l>:4!$l>74!$l>4!s[0!$gF:4!$gF:4!$gF74!$gF2!wuG!$f~%4!$f~84!$f~$4!$f~94!$f~B4!$f~H4!$f~N4D!vM;!$bN:4!$bN74!$bN2!sY0!$]V:4!$]V74!$]V0!w?G!$]6%4!$]684!$]6$4!$]694!$]6B4!$]6H4!$]6N4H!v2;!$X^74!$X^0!sW0!$Sf74!$Sf-!vaG!$SF%4!$SF84!$SF$4!$SF94!$SFB4!$SFH4!$SFN4L!uo8!$Nn-g025jp!&[&%g027Dp!&q]R!&p/'HO<O!+S8%g028_S5F!%IY$gO2S5GQ1KO3g029?!sp&3HW!'2n%1J!%L-+3S!%Ls$HO!+Wm-2S5!sM%!s8'!%Tt85H!%M\+J!s,%KO1S5LO2O2g02:T!tJ;3O!+U6-2Q2y!s5,!%VC&eO2S5M!sq&;i!sq8KQ38!se%38!&ur,:O1S5NO2S5O!sf&==!w0^Q2Z!+%-&g02>[S5Pg02?FS5Q!sA-!u=&K!uW'O2S5Rg02?^S5Sg02@CS5TQ1fQ5QQ34Q2yg02@bS5UQ2ZQ1Kg02ADS5VQ1fQ1KO2S5W!+&K'!vQ'!sD&!t-,XO<g02A^Q36O1S5Y!v3'7O2S5Zg02BC!y'-[Q2q!sH&4gO!&{r$KQ5GO2S5\!{J+000S5]g02C4S5^!%Zn'5_!uU'OO2S5`!so'i!un+4mO2S5a!si'b!s/'c!&}6&!s_$dg02C\S5eg02D8S5f!t0%f1O3pB0000i252Ha!|o$5S5gQ5dQ5e!t<'!t1$h!}F-5S5iQ!tu%2!sC$jQ!tj+2m!tj+2nO!&;b%S5k!s/'l!t&&!tR%2m!tR,!tL'm!tL0!sk,!tI'n!tI&!z'%o!tI,5N!tI+5O!tI,p!s/'q!tI05N!tI5r!tI0!sk,!tI's!tI&3LO2S5t!tI,3L!tI+3M!tI,u!s/'v!tI03L!tI5w!tI0!sk,!tI'x!tI&!}Y%y!tI,4e!ul,!tI-z!s/'{!tI04e!tI5|!ul1!tI4}g02D\S5~!%`E'60!tK'dO2Q5h!s4'tO!&AC/S61Q5~Q4a!s\&!{d'4aO2S63!s_-n!s_34f3Q5Vg02EMS65g02F3S66Q!{8&O2Q5`eS67O1S68Q5zf6Q!s3%9Q5uf9!s3&:Q5pf<!s3&;Q5kf?!s3&<Q5bQ2Eg02FTS6=O1g02G@S6>Q!s3'`S6?Q1f!s3$H>S6@!s3+\S6Ag02I@S6B!s;'IkS6Cg02JJS6DQ6Dg02JjS6Eg02KJS6F!#9#$L5S6G!#3r'6Hg02LXS6IQ!s<&!#3j'6JO4g02M?S6KO7g02M_Q!t;&Q6EO2S6Lg02NAf0f2Q5VQ1wQ1yO2S6M!#<_$g02O3f0f2O2Q1yO3dg02O_!tH%f1O3O4S6Ni264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5Rf0i297__arith!s<$9i2:8__sat220!s8$:i2;!s8&18!s8$;i2<!s8'6!s8$<i2=!s8'4!s8$=i2>!s8'2!s8$>i2?!s8&09!s8$?i2@!sJ'!t:%@i2A!s8'1!s8$A!sb'B!s>'3!s8$B!t4'C!s>'5!s8$C!t^'D!s>'7!s8$D!u0'E!s>'!tR%E!uZ'F!ul'!tF%Fi2G4cstr!s4$GO4Q5PQ5Q!+<h+YQ4BO1S6O!}c&!#<~&N!'0s$6PO2S6QQ5SQ!#:N0Q5U!#:04XQ6OQ6P!#:9%6PO2O<Q5YQ5ZQ5[Q5]Q5_Q5cQ5gQ5iQ5jQ5lQ5mQ5nQ5oQ5qQ5rQ5sQ5tQ5vQ5wQ5xQ5yQ5{Q5|Q5}Q60Q61Q62Q64Q!|j$Q!|c$Q!|\$Q!|U$Q!|N'!|<$Q!|D&Q!|?&Q!|:&Q6A!zs,CQ!{~$Q6EQ!{t$Q6JQ!{_+!u8$4Q6KO7Q6LQ6N!vd$!yB%!wV%8Q6Qf!xc%!wO%:!wg%!x,%!xK%!s+$>!s+$?!s+$@!s+$A!s>-B!sP-C!sb-D!st-E!t--F!s+$GO4O@g02P>g02QKS6Rg02QgS6S!&+&$O2S6TQ2Zg02RGQ3Y!#@x$2sp!#@}0O6S6Ug02S`S6!#?:$fQ1KQ1KO4S6WO4Q6RQ6T!x\+6UQ6WO4O2!#Hh%!,9W+p+04UO3!#H,&=!#G^%V!,&m&O!,&`$6XO2g02T@S6YQ3uO1S6Z!s\=4g!s\&[O2Q6YQ4lQ5C!#7^%\O1S6]!sb=6P!sb&^!sb%!%w26!%w[+6_O2O1S6`!u9>NQ3UO1S6a!t#&b!t#05AO2S6cO1S6d!sk@1mO1S6e!sk&f!uP&pO1S6g!s_72>!us+!%l'&jO2S6h!v#&iO1S6j!tA@4]O1S6k!tA&l!sv+6c!sj&!ta$n!sjARO1S6o!sj&p!ur03TO2S6qO1S6r!sk@2sO1S6s!sk&t!xD,@!tW&!y$$v!y$>Y!sb&w!v33!xG0!%x1'S6xO2S6y!t,&zO1S6{!weAVO1S6|!t5&}!t5%6hO1S6~!v?AwO1S70!s_%71!s_&yO1S72!#N_%!xC-B!wK,q!tk%73O1S74!,04&!s$3!#S2F!&|{%4!&|{84!&|{$4!&|{94!&|{B4!&|{H4!&|{F!v+/XQ6XO2Q!~g7YQ!~Y%]!sA8!~8$`!sA8!}R$d!sA8!}$$!|x6Y!|x&j!s\8!|C$n!sA8!{r$r!sA8!{H$v!sA8!{#${!sA8!z3$!z'6YQ!ym$!ye4Y!ye%!yR?!so1Z!vu=Z!vu=Z!vu=Z!vu=Z!vu=Z!vu=Z!vu=Z!vu=Z!vu=Z!vu=Z!vu:Z!vuA!}GG!&zs%4!&zs84!&zs$4!&zs94!&zsB4!&zsH4^!}GR\!y5=]!y5=]!y5=]!y5=]!y5=]!y5=]!y5=]!y5=]!y5=]!y5=]!y5:]!y5C!sm1^!vX=^!vX=^!vX=^!vX=^!vX=^!vX=^!vX=^!vX=^!vX=^!vX:^!vX?!|eG!&xY%4!&xY84!&xY$4!&xY94!&xYB4!&xYH4b!|eR`!xp=a!xp=a!xp=a!xp=a!xp=a!xp=a!xp=a!xp=a!xp=a!xp:a!xpA!sk1b!v;=b!v;=b!v;=b!v;=b!v;=b!v;=b!v;=b!v;=b!v;:b!v;=!|'G!&v<%4!&v<84!&v<$4!&v<94!&v<B4!&v<H4f!|'Rd!xS=e!xS=e!xS=e!xS=e!xS=e!xS=e!xS=e!xS=e!xS:e!xS?!si1f!uv=f!uv=f!uv=f!uv=f!uv=f!uv=f!uv=f!uv:f!uv;!{IG!&sy%4!&sy84!&sy$4!&sy94!&syB4!&syH4j!{IRh!x6=i!x6=i!x6=i!x6=i!x6=i!x6=i!x6=i!x6:i!x6=!sg1j!uY=j!uY=j!uY=j!uY=j!uY=j!uY=j!uY:j!uY9!zgG!&q`%4!&q`84!&q`$4!&q`94!&q`B4!&q`H4n!zgRl!wq=m!wq=m!wq=m!wq=m!wq=m!wq=m!wq:m!wq;!se1n!u<=n!u<=n!u<=n!u<=n!u<=n!u<:n!u<7!z,F5!&oI%4!&oI84!&oI$4!&oI94!&oIB4!&oIH52!z,Q50!wT<51!wT<51!wT<51!wT<51!wT<51!wT951!wT9!sc12!tw=2!tw=2!tw=2!tw=2!tw:2!tw5!yKG4!yK%52!yK851!yK$!sD&!yK451!yKB!sG%!yKE6!yKR4!w7=5!w7=5!w7=5!w7=5!w7:5!w77!sa16!tZ=6!tZ=6!tZ=6!tZ:6!tZ3!xiG8!xi&6!xi95!xi%6!xi:5!xiC5!xiI:!xiR8!vr=9!vr=9!vr=9!vr:9!vr5!s_1:!t==:!t==:!t=::!t=1!x/G<!x/&:!x/99!x/%:!x/:9!x/C9!x/I>!x/R<!vU==!vU==!vU:=!vU3!s]1>!sx=>!sx:>!sx/!wMG@!wM&>!wM9=!wM%>!wM:=!wMC=!wMIB!wMR@!v8=A!v8:A!v81!s[1B!s[:B!s[,!vkGD!vk&B!vk9A!vk%B!vk:A!vkCA!vkIF!vkRD!us:E!us,g02UJ!sR$!$De'+05Cp+04i!$I_,5DQ4aQ4>Q1L!sF$!+]T$2ViS75!+>++KO2g02WKS76!t>$f!sA/3S77g02WnS78!sY0S79O2Q79Q1wQ76Q77!wWGL!wW&!,oa$S7:!wZ/wQ1=g02XKS7;g02XiS7<!u0&IO!$Ie'!&qO$:!#}+'7=O2S7>f2O2S7?Q1!-6o4!&ox,1!-6c4nO1!s$3S7@!s3/!-1L%7B!tq%Q78!td/!v%$C!tF71Q!sn1D!sn&E!ua+YFS7F!ss/OO2!u8=1!u/1p!u/5!t6%G!t6&H!sq:1!sq-!-9567I!sg&Jn010!s#$20000!s401S7K!s71!xF,!|Y/!x9$YcS7LQ7?O1Q7LQ7CO1S7MO2S7N!|o;7N!|hG!,uA5S7O!|k21Q!{$$ZA!w/&HO1Q7=!{Z$ZcS7PQ2y!s@2Q1JQ7=!s;,O2Q!zH+!sJ'S7QO3Q7>!t{$!sj-J!sj7J!sj$!|-FP!|-&!,rj$S7R!|-3Q7;f2!$@[$7SQ!zQ5M!zQ+TQ!z#'Q!yz+M!yz&S7UQ7HQ!xO3S7V!xR3W!xR5!,tV47;!xE$S!xM&TO1S7XO2S7Y!xM<Y!xMG!,ti5S7Z!xM4!wB+K!xH,[GS7[g02[hS7\g02]6S7]!#5k%Mg02^BS7^p+05Og02_LS7_Q1fQ22Q1fp,1S!s0%Q3u!s9'!#5O%!s=%!t<%L!'=$$1fO1!-<c&g02_iS7`!s0$a6S7ag02b?S7bO4S7cO3S7dg02cIS7eg02dWS7f!'<v6!s%X6OO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80Q4j!'+N$eeS81g02g3S82Q81Q7fQ!sO$83g02hAS84Q4`O1O2S85!$Tv$86Q84!$9o$87O2S88O4S89Q22Q7\Q7eQ86Q4p!u^$ZO1Q84Q1KO1O4S8:!sJ%g02iOS8;Q1|g02j]S8<!sL'!sT/=!sx-0Q4^Q4BQ85O4S8>!s@-3Q4`Q4>Q!wb+!uX%?O1S8@O1S8AO4S8B!sr1EQ4BQ7fQ!sM%CO4S8D!sH059!t<$1Q83Q84Q5;!ux%EO4S8F!sP&!u7$Q8<Q8C!u,/G!sE-yg02kOS8HQ8AQ84Q7=O1S8IO4S8JQ2EQ7\O1O3S8KO3S8LO3S8MO3S8NO3S8OO3S8PO3S8QO3S8Rg02lAS8!'E]%5!&4D+Q4qp+01Yg02mUS8TQ1fQ4q!{a$e!s2%f0O3i2H1z!}>$HS8U!$H<%4qO2S8VQ5FQ4q!$^=&MQ4gQ34!$IZ$8WO2S8XO2S8YO2S8Zg02n3S8[Q4qQ8Yg02nVS8\Q4a!$[i$8]!+wn&fQ4g!#?z$8^O1S8_!s<'aQ2r!t4&!'7Z$!s_%`O2!tV$!s6'a!#3T+S8bg02o7S8c!sF,d!$[{&!s4$eQ1!$`_&8a!$K]$8!sP%!$T;&S8fg02o^S8g!sk,hQ2y!tv&2S8iQ1I!s7&!sk$1JQ8a!sB$!sk,jg030ES8k!sk,lQ8^!uS&8`!ui$!sS'mg030kS8n!sS,o!sS-aQ4a!sS,p!sd$!s=$1fQ8\!$_^+8qQ!v]'!#5F$!v^,!sK-rO2Q5G!vT/sQ8c!sG-tQ!vE%5\Q2yQ5G!v=2uQ8g!sT-vQ!v-/5G!v-%!$g>$!s\-wQ8k!s\-x!uU-r!v&0yQ8n!sO-z!sO,5Gp,1S!sP,{!sa$f!t:$ff5Q5VQ65Q!$Y#$!u%%Q8eeS8|O1S8}!xg+f0O2S8~Q2yf0!sN&S90f=Q!sO$91!sO,8O2S92Q2yf8!sO+3Q5P!yZ,2rf:!'<{$94O2S95Q2yQ94Q!{k$96O2S97Q1IQ!s?+!|J/!uW$9!t3$9O2S9:O2S9;g031QS9<Q95Q96!s+$:g032:S9=!s4$5Q5Vp-0Q95O2O3Q5!$NO%!{M$ff!$]w$!$Sv$fQ1fg032`Q2yf1f0O2O1i2I1y!sJ$I!sP%S9>Q94Q94!~J&94O2Q8YQ99g033>S9?!t-&!s%/2j!t:/!s19!sJ$!wf$V!tV%3dS9@!td+4GS9AQ2j!tg&4O2i2J1m!sc$Ji2K1n!s1$KS9B!vQ$O!$hc&OO2S9CQ8XQ98Q!tl81M!tlE!sJ$!tl+Q!tg'Q9AQ1M!tb,!t]%!tX'D!w}%!#5l&!x-$EQ8WQ4gg034kS9F!$Wq%!s%%34Q34!tO:5T!sm&34f0O1!t9&2S9GQ4BQ4gQ9EO<OBOBS9HO<O6S9I!$X=&!$X'Q!$dr$!z#%J!$dr+98!$dr'99!}_+9K!s/'L!$dr/98!$dr39M!$dr/!sk,!$dr%9Np-0!s%/!wq622Q6=g035PS9Og036<S9P!y7%6eS9Q!s1%7N!w6$!'CW'9Rg037oS9!{b$7hO2S9TO3S9UQ!sd$Q!s?%6!yA$V!s:04BO2S9WQ!t%$Q9R!s='@O2S9XO3S9Y!-Yb%9Zg038XS9[Q!ta'9DS9\!s1&mS9]Q!xt+^!sn&2ZO2S9_O3S9`!tF07iO2S9a!s:'W!tc1AO2S9b!s:1=O2S9cQ!t?$Q!t/,!$rb&S9dO3S9eO3S9fO3S9g!#F,&3:VS9hO2O2!v}%Q9O!t$'T!tb1!u1$i!s:'!v0+WO3S9jQ9X!sx%Q!ux'Q!uJ,!sR+aO3S9k!s=4bO3S9l!uG1?O2S9mQ!u%%nO3S9o!t,%!tz$S9p!t}4!ti+!x2+lQ9m!td=!xm+YQ9n!sM'!t+&q!t+4!t{+iO3S9r!s='!wa+b!sI-mO3S9s!y0't!tK7T!s^-!s/%XQ9f!#Jd&Q!wX4!skAX!s/'!xd%^O2S9u!vZ&v!sy8!uW+!vf/Z!t37a!tx-vO3S9w!su0!$ch$O!-bX/O3!$cx&g03;BS9x!sg$!s+4!$d=%f6g03;`S9yQ1ff5O2S9zO4f6!sF'!s2$!s^&!sI$3O2S9{!sG/S9|O4f1!t2>2!sb&6O2S9}!t,:!t_+!t=04O2S9~!t=0:0O4O4O4!$fH&g03<>S:1!$fM7!s=9g03<bS:2!$g$8!$g??GQ!#3Q&:3g03=FS:4Q6H!$gG%O6S:5Q2TQ6D!$h1Ag03=mS:6!yK$6O2S:7Q:4g03>PS:8!sG%?3S:9Q1fQ:3Q!sP%1VO2S::O!s6'2sO2S:;O3!tN'8S:<!tN+!us<?VS:=!usVHg03@:S:>!tM&4LO2S:?!$j<'!sc?:?Q6IQ:!tx+7S:@!txB!s=<!w%IQ!vf$Q:7!w|'`O2S:AO3S:BQ:4!sE'!w$23O2S:CO3Q:?!vu0D!vuE@aS:E!vuU!x]'AES:!s7%!tX%lO2S:G!tu&!u9%3RO2S:H!s:1TO2!s1'XO2O3O3S:IO3S:JQ!s-%KQ:>Q:7!wmI!vR12uO2S:LO3S:M!sl$J!x--N!x-C!t8A;Q!|I/S:O!x}D!v{9!{1Y!v20S:P!t{B!ut$!y^&pO2S:Q!v#-R!tR:g03AhS:S!sB7f8O6S:T!tEFg03BLS:U!xa,1OO2S:VQ10Q3KO1O3S:W!u@+XO7O7!viq!u8:9O6S:Y!u8B!z;%!vL'S:ZO7!t5R:O6S:[!t5H!u|,\!u|H!yPW!%%D'2!s%O1!s%Q!%;D$!s$_S:]O2!}i0S:^!w%;;O6S:_!vO\:P!t#;<O6S:`!t#/!}c]!#4H$CQ:QO3S:a!uL+b!y1BaQ6IQ!|M%:VQ1<O3S:c!}t-dO8!s$3!$~#:i2L4__x1pB012Li2M4__x!#Ow$Mi2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__x5!s4$Pi2Q4__x6!s4$Qi2R4__p!sz%Ri2S4__p!sz%Si2T4__p!sz%Ti2U4__p!sz%Ui2V4__p!sz%V!#O$D8^g03BoS:e!#PG%:!#b/%f3!#\o'f6O2f4O2S:g!#Z]':h!#Y_+5O2S:iQ2yf5!#ZX&!sl'Q2rf5!#<R%j!sw,3O2S:kf7!#]]+g03CLS:lQ!,T&%hf4!,6;$:m!s-$f5!#]0$!sv$!#9v$nQ:m!t;$!t~%7!#be$:oQ:l!tj,7O2S:p!s`&7!s`&qQ4p!s`%If;Q1JQ:qQ3MO!$1{$!sd$f=!tW,7!tW&r!s-&s!sd->!sd$s!sd,!tG%:]Q2hf8!sW&tO2f@!sB+1Kf:O2S:ufB!s:-Q2rf9!#9;%v!#U0$:v!#\^%52O2S:wO2O!%9$/!s+P12L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q2wQ3NQ1JQ3JQ3[O2S:x!u1&!s4%y!sB%p!,]=$:zf?fEf>p!%+0&fFfDf<fKp+01Gp+01Kp+03\p+03`p+03dp+04@O!%-U$!%5T%!s+$!%/9XGO4i2W2H!%0O$Wi2X2H!%5V$Xi2Y2r!s>%Yi2Z2q!s2%Zi2[2H!%7f$[i2\2H!~=%\i2]2H!~O%]!sh'^2H!%7l$^!s+$0i2_1q!s1$_i2`2H!%7%$`i2a2H!%8'$ai2b2H!%69$b!tc'c1H!s1$cO3O6O8Q1hQ6>!-w&$:{Q:{!#wD&?Q:{O1S:|g03CfS:}!#m5%N!%&D$g03DlS:~Q!#v>$PQ!#v9UM!#v94Q7`O3Q7aQ7bO4S;0Q80O2S;1Q4jO2O1Q4BO4g03F6S;2Q:{f!sD$3!$/H%fg03FXS;4f0O1Q:~Q;0Q88O2O3O2i2d2bspB012dO2S;5eQ!#xX+Q7cQ89O4S;6eQ7[Q7\Q7dQ8:Q8Qg03GUS;7!sQ'!uR%uQ4ap+02c!#_G&~Q!%-|&;8!za&6h!%C;-6i!|X1S;9!%960!%9H$!#`7F~!%/L';:!t+'c!t:0m!t:3;Q5~!%3o';<!sN&5CO2S;=!s_-\!s_3>!s_$!%/2%;?!s_'@O2S;@!s_-u!s_3A!%;4;5~!%,7';B!sf'q!u6/73!st3C!s\$!%/Z%;D!s\'y!ul0z!s\3Ef5!%E_$;FQ5zf;!s3&GQ5uf>!s3&HQ5pfA!s3&IQ5kfE!s3&JQ5b!#:_%!%<q2!#Ui$1O2S;K!%<v'!#Can!#?N$C!#?@&;L!#@e:3O6S;MO7S;!#Lr+;L!#>v<!#>n$!#=x$S;O!#=7&IQ8~!uF%P!vl%!s3%Q!#7r3RS;Rf0Q2wp,!%[J$>O!#3~$9i2e!%C3&!t@%ei2f!s8'!sJ%!%G&$!%>+$!%>>$!#6O$!%?-ki2g!t@'!#5X$g!s+$fi2h!s>'!#6A$hi2i!s8'!#7I$i!s+$ei2j!s>'!vP%j!s+$G!~F&;8Q!}n\;:Q;;Q;<Q;>Q;?Q!|0>;BQ;CQ;DQ;EQ!zy$Q!zr$Q!zk$Q!zd$Q!z]$!%DJaHQ6IQ:L!#T='!%DB9!%Ve%uO2!%DJ/e!vz%!w@%!s+$!xBx!s+$!x6&!s+$!%M%$!wv&!s+$!wj&S;S!wm1^Q!%^s$4yO1S;TO2S;U!#o4+;T!%Y9+jQ1O!s7$S;V!#3L2W!#o</;T!#o<3;X!#o</!sh0!sF$Y!yH~!yH4!#HH2!#4j3!#ck/!#d\1yQ1ff2O2S;Zf2!#cq,;[!s5/O4!#5KC!#U+f4O6S;\!#[lGCQ:LO3S;]!#U:/!#U7S5O6S;^!t@A!t2&!#U7&!#U4]!#Rd<6O6S;!#Rd-!t`G!#Pf'0!{W$!#aj,!#8]GM!#8c$!#OU$!#OM$S;`!yd3!#Kp$!#M,&0!#LK$;a!#Ke,3Q1JQ;a!#Ke82Q3YO2!#Mq/2!sj$Q!}-3!#J^3!#JF/S;bf0Q3NQ:zQ2q!%Ol&Sp+03Wp+03_O!uW%!#IKd!#4:Si2k!#98&!#IO$ki2l!s8'!t^%l!s+$!#9J~!#9J^!#3:5!#@t-!#@]U:C!#Y,0AO3S;!#XG&S;d!{EBcQ6IQ;]!~3,!{3@!zg$IQ1Jf0!za%4`O2S;eO2S;fQ2yQ;eQ;a!#R7%12Lf0p,1SO!#M<$!#:x~!#:x_gO:Q1hQ!#N`-:|Q!#NS2!#Lb&6O2!}H%!-tC'O4Q!#M=+Q!#M80!$>`%2O3!$,%%dO2!#M43:O4eS;h!#M4,=Q8PQ5W!sy&:~!sM$!sr'S;iQ;iO3!sn4=!sn$j!sn->Q8OQ!$>|-!'4t%!#My$1iQ!$>w%a!xH$!$=@%f0O!#\z$HS;k!|W~!|W}!{ZC:4Q!|2+!{XF!xF%eQ;eO3!{?~!{?tl!$B9%8YO2S;mQ8[!s4%!$;;%63Q2y!sF,nO2S;o!s?099O2S;pO2S;qQ9<Q63Q;n!s+$pQ9=Q63Q63!$:^%63!$:^A9>!z6%!$6m&a!$:7&Q!$5h%;r!z&~!z&%9JQ9LQ9MQ9N!z6?9Kf8!#Q_%s!zC$H!zC$IQ5pfD!s?&tQ5kfH!s3&u!#8&E!#@MO;L!#?}R2lO1O3S;v!#8I'wO7S;x!#kZe!#9E,y!#9EF!#k>,!#ATBS;zQ!#S&&!#@j%2!zF${O2S;|!#d}/1!#9d%}O2S;~Q2yQ;}Q!#du112LS<0!}T%p+04AO2S<!}\/k!|<-!}b/!%kG-!}b~!}b:!td%!#@I%O4!#at+!#:2B;1Q4^!#`K'!#9}<5!#9xA>O4eS<2!#90,BQ8N!#90/!$hs,LO1!s0,f8!#9;%!sB-!#62&!#bi'!#9I,<3!#9I~!#9I~!#9I<:CQ:4!#\B+!{ZB<4!v@+f0!v8%!zw%5f0!vQ&fO1!#9S~!#9Se<6Q5F!$_M-!$VE1>O1S<7O2S<8O2S<9O2S<:Q8[!sY-<9!$N</!s?+O2S<;Q!$ai'!sQ%O2S<<O2S<=Q1IQ!sF3!tL/1^O2S<>O2S<?O2S<@O2S<AQ9<Q<;Q<!s+%@Q9=!s/$;!#:]%<;!#:]D!{c6!$L4&!u1,Q<9Q<?Q!$M~^!$M9'9CQ<8Q<>!$M-_!$LU'9EQ<7Q1^Q!$LEM9G!~T$^!u^'^O2!$L5%<BO<O6S<C!~+y^Q1OQ!x3%D!#\E+<>!#\E'<?!$LS'<E!s/'F!#\=/<>!#\=3<G!#\=/!sk,!#\=%<H!#3ONsQ<E!#>[-Q;tQ5kQ;u!#iT<!#>PD!#3oB!&#Y'7=O2S<I!#=2&<J!#XyB!#i=,!#?]Y!tM%!#?]-1:!#X\-7S<KO8S<!#jCI!vB'yf0!uD&MQ1IQ;Qf2!#|M-2O2S<NQ2yf2Q!&B8$!x^'O!#jb4f!&7>$!}G$iO1Q1QO2S<P!s8,fMp+05dO4S<Q!ta$!#>W~!#>W~!#>W?!#>6%3O2Q4`!#>_$>!#>_>A!#>_0S<R!#>b3BO4S<S!#wj-DQ8M!#>b/!+iQ-!s-++02E!#>a$!%$'+!#;E%!s7'!#>]-T!#>]~!#>]]<4Q<5f0!+l$'!#=5~!#=5eUQ5F!w6+8YO2S<VQ8[!s9-!#<k%3GQ2y!sP2WO2S<X!sD599O2S<!sI$ZQ9<Q3GQ<W!s+$YQ9=Q3GQ3G!#<?%3G!#<?C!y@3!#9[$!w#+!#P,1<[!#P,~!#P,PQ!#O~3!#8I-Q!#Op~!#Op2!#a6$!$IP%H!&9;'S<\!$<>D!#8=I!#O5M<]!x]$!#O5%f0!ta$S<^!#7u$;QQ2yf1!#Ns7_!|i,p+03fO!#y[$!#Nt~!#Nt~!#NtCE!#NtEC!#NtADO4eS<`!#78,FQ8L!#78-!&hS&Q5<f|!#Nf%5<!#6~'Q5<!#6y-a!#NX~!#NX~!#NX=!#j7&!|0%5;O2O3S<bQ:4Q<b!#a9Q2rf0!si$S<cQ<c!#aC~!#aCs<dQ5FQ5<!#80%eQ8[!s4%!#NB/5<O2S<fQ2y!sQ,gO2S<hQ1IQ!s?+!#8V$iO2S<jQ9<Q<fQ<g!s+$iQ9=!s/$f!#Mo&f!#MoD!z^$!#K%%5<!#8G3k!#8G~!#8G~!#8GH!#`2g!{2-!sS?<b!#7xSlQ1fQ!#_q3!{l%!&^#%<m!#7y7nQ!#_a~!#_a~!#_aI59!#7kEE!#7kAFO4eS<o!#7k,GQ8Kf4!#rZ0CO2Q;iO3S<p!sh4GO4!#Hd-!%3&'f0Q2y!sg'AO2S<q!s4'IO2!tY6JO4eg03I1S<r!st%O2S<sO6!s$3g03IRS<t!sd/!%4n%9Q8RO3O4S<ueQ<ug03J_S<v!su$!t<'NQ;0O3S<w!s['J!s/'!%5]'!%6,'!%6`&!%73'!%7n'!%89'!%8p&Q89!%5u+!s$/S<xO3S<yO3S<zf0O4Q!u1+NQ;0Q<zO4S<{eQ<{g03L3S<|!wD$!%NT&QQ6XO2S<}!&Dd65QQ6[O2S<~Q6]O3S=0!sG6^O2S=1Q6`O3S=2!sG6bO2S=3Q6dO3S=4!sG6fO2S=5Q6gO3S=6!sG52>O2S=7Q6jO3S=8!sh6lO2S=9Q6nO3S=:!sG6pO2S=;Q6rO3S=<!sG6tO2S==Q6vO3S=>!sG6wO2S=?Q6{O3S=@!sG6}O2S=AQ6~O3S=B!sG571O2S=CQ72O3S=D!u]6BO2S=EQ74O3S=FQ5eO2S=GO2S=HO2S=IO2S=JO2S=KO2S=LO2S=MO2S=NO2S=OO2S=PO2S=QO2fhQ<|Q=0Q=Qfd!s1$2Q=Pf`!s1$4Q=Of\!s1$6Q=NfX!s1$8Q=MfT!s1$:Q=LfP!s1$<Q=KfL!s1$>Q=JfH!s1$@Q=IfD!s1$BQ=Hf@!s1$DQ=Gf<!s1$FQ5ef;Q1s!$tX$!s$7!uv,<}Q6YQ!$O9'Q!$O9VN!$O9B=RQ80O2!/Ql&!tH&~!tH&=RQ!%Cs$!%@l$31O!ws$S!%Cf$=T!s_3=1!s_-!s\'6_!s\%U!sT43!sT65A!sT%V!sT45!sT-7!sD47!u%94j!su%W!u%&X!s_49!s_0=V!sO&Y!sO4;!t|63T!t,%Z!sT4=!t^:z!sW%[!t5&\!s_4?!s_96x!s_%]!s_&^!s_4A!s_,=W!sD4C!sD-]!sD4E!u{1Z!t3&_!sO&5e!$93$!s$7S=`eQ=`eg03LNS=aQ=R!}n&2Q6S!$U\$M\S=bO2S=cQ!&a;$=bQ1OQ80O4Q22Q!s=/4gQ=T!s=56PQ=U!s=6aQ=V!s=6eQ87!s=52=Q=X!sT6kQ=Y!s=6oQ=Z!s=6sQ=\!u-6YQ=^!sT6|Q=W!s=570Q=]!to6AQ=_O4Q2EQ=c!#:q2!#:}/=dO3S=eeS=fQ=eQ<|Q1IQ2qQ2yp,1S!$nET!s%~!s%&5K!$nXB!s$cS=gO1S=hO2S=!z}$j!{H$!#FC&3uO2S=kQ2yQ3uQ!sM%lO2S=m!sM&!#^701N!0l7$=nO2S=oO2S=!/B'/!#6`%!,Qq$=q!#tK+O!%c\%1!ui&S=rO2S=sO2S=t!#:\%!tY$vO2S=wQ<|Q2qQ=i!#T8~!#T8];OQ!$Vb1A!$Vb&!#H$,!#RV~!#RVQ!vf~!vf^!#r{[!#`W:MQ;wO7S=x!%-rI!#sM,!{b%y!$KW'!$]4G=z!$]4'f1Q;{O2S={!#`k$=h!#On0!#qM$S=|f0Q2q!yM~!yMoO4S=}Q<|Q=mQ=v!s/$kQ=l!yd~!yd~!ydS!yQAI!$d,/Q;MO7S=~!z6I!$dj%!#i/'HO3S>0!z9Q>1!$dG+1JQ3Yf0O!-q4$>!'0'&2hf1!%4t$>3!zK8>4f0Q2o!&yA'E!#4s~!#4s~!#4s~!#4s~!#4s9!#oPE!$@/'O7S>!%=9I>0Q6IQ!#5:R>6!#5:-!$Qj$!/Q{$>7Q2yQ>3!#5B:>8!$#l$3Y!yx$O2S>9!z&~!z&pO4S>:Q<|Q=pQ=uQ<|Q3GQ=o!#?v~!#?ve3I!#sC0!~,~!~,~!~,~!~,~!~,=!#yz/!#?wLn!#zd'!}`K;!}`/<^O2!#?q%n!}U9<f0Q3G!yH~!yHsO4S>=!}K$tQ5e!s/$qQ=s!}K~!}Kg!$64-p+05d!w'~!w'fS>>!$ft~!$ft|!}M9!$=f,!}1Mr!$+o+>?!}4CQ1fQ<M!|y&rO2S>@!||/!$KS'iO1fMO2S>!x7%!|r~!|ra!#ea,!#U2-g03NjS>B!#eQ%R!#eQVO!#eQB>CQ7}O2S>D!#vQ$>DQ=!%_g$!#Vd->BQ>CQ7~O2S>E!sO&E!sO=8?O2S>F!sO&F!#6X$!sO8@O2S>G!sO&G!xv%2!#`x,S>HeQ>Heg03P4S>IQ>CQ!#`a$5TQ1fO2S>JQ6V!$J6%7}Q=hO4S>KQ22Q!s@0~!s@&L!s@38?Q=nO4S>M!s@4@Q=rO4S>NQ2EQ>JO1S>O!#^:'>PO2S>QeQ>QQ1sQ5eeQ5eeS>Rg03QCS>S!w}&S!w}WP!w}DTQ>OO2S>UeS>VQ>UQ<|g03RRS>W!#sh%R!tO&T!tOWQ!tODXQ6Vg03S`S>YQ1wg03TlS>Z!&-/%!#a1-2!&?P'S>[O3S>\Q1|O4S>]O4S>^Q1IQ!u'-!t#$Q!sz$Q>Z!&0l%!#]`$!-:&%>_O3S>`!sk&aO4S>b!skB!&0E$JO3S>c!s^&dO4S>e!#^H$>!y_$gQ<|!z\&4FO2S>hQ!/uG%uQ>[O2Q:wO2S>i!#A}~!#A}~!#A}9!#SJQ8Q!#LG%!%[t$EO2O3S>j!#AoQk!t}&!#SA+rQ>3!su%!#Aq7l!#S?0G!#H8~!#H8~!#H8^^!%M['>m!'di,2!$VZ':w!$Pq'>n!s/'o!'di02!$VZ3>p!$VZ/!sk,!wB$5S>q!$VZP>n!$VZs>!%j2O!z\+>[O2O3!zu$c!z_Rr!z_'7!~c&>3!~c,!z_7sf0Q!#St,J!z_0!$3I~!$3Ik!#=3+!$T6$>X!%M?$>t!-@V$>u!%0n&Q>t!v',O2eg03V8S>vQ>XQ>\O2eQ1wp-0g03WCS>w!#7/&]O3S>xg03W`S>y!#7S,g03XjS>z!sO0{O4Q!sy&{O2!&Ib,101eQ>^eS>|Q<|Q>bQ>f!#7a,qO2S>}!tw&4nQ>_!#7a'~!#7a~!#7a$!{}$!|1%!#7aR1!%<F:!%yf2;[O4f!%Bv'O!%<#D!$`?U!#8<%B!#eE&!$`1A!srG!$_d-!-RZ&O3S?0!t23;LO8O8!%;GZPQ;!$PQ/b!%:JPS?!#ff'fQ;~Q5hQ<N!~O+!&P8%<Nf3O!#:Y+f!%0$%!%9cAS?2!#tq'Q4nf9p+04CO!%JJ$!#QS~!#QS^?3Q!&Fo%mO2S?4!&Fo,m!%c0$?5O1S?!&`-%Q!&Fo+mQ4n!&Fd+!sd$!%dW,S?8Q!&F_%!sA$9Q5a!#40+?7!#:s$?7!sE$!#:u'?:Q!&FO%!s[$;Q2y!tV&2S?<Q!&CG%m!sf%1JQ?7!&CG0?=Q!&FJ%!sf$>Q?5!u-'n!&CF-??Q!&FE%!sN$@!sN,?7!&FE-?A!s_$!s=$1fQ8qQ8sQ8tQ8uQ8vQ8wQ8xQ8yQ8zQ!&Cn0Q8}Q90f=!&Ct0!%g,$5aeS?BO1S?CQ1IQ!&CA'!tX$DO2S?E!#4v%!#4p/!#4jE>mQ>oQ>pQ!#=i0!%js8!&3n2m!&2%/4>O2S?F!&433cO3S?GQ9u!#JS%!&1n5Y!s/&?G!&1n$?HO!&1n6!#5[7!#5g65Q9zO4f5!&0E,5!sI&;Z!s1+9{!sH/O4!&1L,!so-!s689~!sa3!#6r[!&'cK7!&'J6?!&/A'4RO2S?I!&'J-?J!#60Y!#7bF;!#Z<&?K!%J~:7O6S?L!%L#E!s=:!&3vU?0Q!&3f1?M!v~J!&/J3?0Q:CO3S?NQ!&390?O!#;C_?I!&+70?P!#:wZ!&&+F!#tU+S?Q!#i{K!$\Z0>_!#G\3S?R!%y5D!#<:3N!s+$O!s+$P!#<L$!s+$S!#3w8!%wX'2!%v_+5O2f3!#9'+!#8o'f4O2f6O2Q?5Q!%xA'?!#:8&2rf4!%63$?T!#:+'f3O2S?Uf6!su/!t>$5!#:f%VQ1If:Q1JQ:n!#vq%Q!%wQ&!#Dt'!#=y1!s+5!#>30!%tP4!%Q&%f0!$;0$fG!#8$%WfAfGf@p,1SfHfFf>fMp+01R!#RM$!#=g$9i2m6__sat!#>m$mi2n7!s6$!+&5%ni2o!s7&!$Wi$oi2p!s7&!$hg$pi2q!s7&!#Kh$qi2r!s7&!%cN$ri2s!s7&!#@%$si2t!s7&!x_%ti2u!s7&!xj%ui2v!s7&!%QV$vi2w!s7&!tx%wi2x!s7%!+,C%x!s+$G!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!sJ-!%t[%!s+$_!s+$`!s+$a!s+$b!sz-c!#LE86O2S?X!%zE$?Y!#LE'?X!xV,O2S?Ze!#KH&!yb$[!#LF%Q!#LA+aO3S?\Q!#L</Q!#L7+!sE$]!#L7'?]!#L72S?^eQ>beQ<|Q>e!#pr%63!t^%!#DV$J!#L,&?_!#\h~!#\h~!#\h9!%mu-y!#TGI?`!t=&;PQ;~!}'4RS?a!$=}/C!#[o~!#[o~!#[o]!#Cm9!#ZX~!#ZX;!$=pK!#9z04J!#ZXZ?!tz'={!#7c%1!|R,!yF7c!$=v/F!#ZV~!#ZV~!#ZV03O2S?d!#;J%e!#57+d!v&,O2!#54'c!#ZQ'!#51,dO3S?f!#51;!sE$g!#51+g!#ZB5eeQ1sO4S?hO4O4g03YGS?i!sv/!#r&$!sy$O2S?jQ>]Q22Q?jQ>a!s/'dQ2EQ?j!#nH&S?kO4S?leQ?lQ7[Q6SQ6SQ=bQ1fO2S?mQ5TO2S?nQ?nQ6SQ!s7$p-0f0!sM+p-0f1g03ZVS?o!'$w%6VQ1=Q5T!%3M+!#pL$Z!#pLVW!#pL4S?p!#pO0?qf1O2!&iD$f!&g_%y1si2z1kn200112I00012112y12zi2{1a!s?&{!s?'I12K!{^${S?rQ6V!ud%Q6V!u_%Q80Q4jO4Q4BO4S?s!vp$n!sN76Q4pO4!%`g+S?t!sS=0Q4^!s{+u!sN=3Q4`O4Q4>O4S?v!sv@E!sv+w!sN?59!sN+x!y+$nO1S?yO3S?zO3S?{O3S?|O3S?}O3S?~g03[aS@0g03]B!xX&!0pU%S@1g03^JS@2!s?&3[Q!,c&'8Wf0!$x#%8WO2S@!%N{~!%N{^!#782!%}CPJQ:>!&Vt+!#6^:Q1!+\4+4g!%}H~!%}Hg@4!$/u~!$/u|!$LCV!$/p&:IO3S@5!#wH6jO2O3S@6!xS+!#<uD@6Q:3!#<m%!s7%5!t0&!&Ui&!%p?KQ2hf0!&D-$@8Q!&Dw$0!$LR$@9!+BA$@:!#:>'@:!yw$!s1$!&Dd%@;O!%pe/2sp!%-0~!%-0dO:i2|4FRfv!s6$|S@<Q!#9]CU!#9]VR!$''B@=!#qx$@>!&@9-O2S@?eQ!s&&S@@Q7[Q?nQ?rQ?tQ?}Q!#5h'2r!'&R'mO2S@A!#MH$@B!x7%Q4lQ2hQ2v!~|'O2S@!&=f%@DQ@AO2!s@/EQ4q!'5>'3!#9c+1S@Fg03_[S@G!#6r%@FO2S@H!#6r~!#6r~!#6rD6J!#6rM!vb+!#6w~!#6wfI!'1>'!xq$JQ!#m+&!{8%!#m,&!y/$!+pM&!sP$K!#m-,@L!'1>'!sB$M!#m//@K!#m/$@K!#m/0@N!'1F'!s\$OQ!#l}-!s\$1JQ@K!#l}0@P!'1F'!s\$Q!#lV+@A!#l~-@R!'1F'!sO$S!sO-!1,h$!sP+T!sa$f!t:$fQ?4Q?8Q?9Q?:Q?;Q?=Q?>Q??Q?@Q!#mR2\Q!|K+U!vX+Q@C!vW-D!#p^$!sN+V!vV/WQ8c!sA,X!vU1V!vU&V!vU2YQ8g!s[,Z!vT1V!vT&V!vT2[Q8k!s[,\!v&-D!vS0]Q8n!sN,^!sN-VQ@C!sN,_!s_$!s=$!#pSTQ?CQ?EfEQ?BO1S@`!#aZ+@!$Mf$!&JG$O2S@afM!sL&b!sL,H!sL%H!sL+c!#plY!#p`C!#pl>!#pO'VO3S@d!#q'2?F!sI-d!#8<'!#pl5i!sX,!#pg$!&}K6!sQ%!'#u'X!tT3?FO3S@e!t9+!t77r!sm4W!uC4uO3S@fQ9e!u$'!&}67!#rHK9!#rH$9!s=24!&>b%9O2S@gO4O4f2!sf;!sO$7O2S@h!sp$!#r5,!&}<?9Q9}!sW1f3!t2@8O2S@i!t23!#s?~!#s?$!&ut$UO2S@j!&wn;2C!#YU$!&wk/@k!#nXZ_!tbG2@O2S@lQ6IQ!$'y'S@m!#s7[!#rIK!#FW-jQ:LO3Q6JO3!#r_6!v[%1!#@A'nO3Q@l!vC0o!#vd}!#x%$wO2S@p!#H}G@p!vm0O7S@q!vm~!vm$!vg+A!vb?2!vb+rO3Q@p!vb0s!vb~:!yq+tQ!&pj0!v,x!|s/?NQ::!u_0u!#y1_:?!#y10@v!su,!#P;Va!#O7,r!&s/$@w!#O}Nw!|G&!&An'a!s/'!v&%nQ:C!|l&!%p&-@x!&sHJ!#y9EQi2}4__x7!s4$}i2~4__x!s`%~i304__x9pB013!$Ev$!#yi?1!#yu64!#yu+9!&J4$!#yu,f:Q?DO2Q!#yb+hQ2rf6!&K;$@y!#L_-z!#yr+5O2S@{f:!#zi69O2S@|Q2yf9!#A`%}!t/0rf8!#fG$@~!sw,6O2SA0f;!sw1:uf?!sb-f:!sW,7O2SA1f<!#{D3;!#{D$A!%t#&!t>%pO2SA3Q:v!#TJ':!#OM,Q2rQA3!#T}%:f8!#OO-!s$%!#k0'!s+M!#|#B!&qQ$}!s+$~pB1!xP$!#|?0yfU!va%A4!v{&GO2SA5fAfGfNfU!#|M'OfV!#|Q$f=fTf<f[p+01aO!#M$$!#zP%!s+$xi31!#zV%1pB2131i32!s7&2!s7$2i33!s7&3!s7$3i34!s7&4!s7$4i35!s7&5!s7$5i36!s7&!{e$36i37!s7&!{p$37i38!s7&8!s7$!#|E$!#{u/i393H!#~6$39i3:3H!#}F$3:i3;2r!tl%;i3<2q!s2%<i3=3H!#}8$3=i3>3H!#}V$3>i3?3H!#}t$3?!sk'@3H!#~Q$3@i3A2r!uw%Ai3B2q!s2%Bi3C3H!$#/$3Ci3D3H!$#M$3Di3E3H!$#k$3E!tr'F2H!v{$3!#Pe$!#~&r:!#Y_>@=!&KJ8O2SA6eQ!s&'!#XZ+uQ?|Q@0Q@1Q!#gJ2_!#gJ'@3Q!#bN~!#bN~!#bNU!#b@8^O2O3SA!';INA7!#b@'!#b2U!#b$$@9!tI$SA8!#4R'A!']8$Q!#ak~!#aky!s-$|SA9!{&<@>!&@B-O2SA:eQ!s&'!zu,vQ?{!zo+!#Yo$u!&?l%<7g03a=!#_K%<7O2!#_H~!#_H~!#_HE!'9@$!y7$;!#_SN^!#_N~!#_Nf!#3t~!#3t~!#3t6!&_NB!#34$;cQA;!#34$!&_YR;f!~y&;e!xI$!&_M~!&_MwO:SA<!#:vB!&4]1O2SA=eQ!s&'!~z,wQ?z!#:q9F!#:q~!#:q~!#:qg!$n?'!zMG>j!#:[hEO2SA>!#:[+>!#:[~!#:[~!#:['?!#:[?E!#:[/@eQ!s&'!z_,xQ?y!z_9!&'X$!#BR~!#BR~!#BRr59!#BR$A!#BRNA!zuh59O2SAB!zu,B!zu~!zu~!zu-C!zu?!%{3,O2SADeQ!s&'<r!zu%O2!%xn&SAE!%xu%b^SAF!sz&@=!$4B%?sQ?~O3SAGO3SAHeQAHQ5VQ6>!$47$AIQAGO2SAJQ1eQAIg03cjSAKQ1Sg03e7SAL!+5/28@O1SAM!%%W'ANQ1yQ22Q1wQ1|!s/4yQ2EQ1wO1O3SAOO3O3SAP!sC$?Q=bO1Q;2Q=bQ88O2SAQ!s?6!&pY'AR!sD65O2SAS!s?6AO2SAT!s?6CO2SAU!s?6EO2SAV!t}$!s?%O1SAW!#m]+O3SAXg03fQSAYQ1rQ=dQ>PQ35Q!$%|RS!$<[5AZO2Q?kO5SA[O7Q!wv%\dQA\g03gcSA]p,2fxQ1SQALQANQAPQAX!tR&?kp+05W!tTQT!tT7^Q7`!$'S$Q1r!+A5%UQ1ug03i4SA_Q84Q7AO1SA`Q2!vV$7f!,V3%!s4+!$&C'Aa!s<&80!sE,4=O1SAb!s7->O1SAc!s7-?O1SAd!s7-!z1$e!s7-!tP$f!s7&=T!s/'U!t>'A!s/'I!s[,7iO1SAg!s7-jO1SAh!sQ'E!s@-lO1SAi!s7-mO1SAj!s7-!|L$k!tG'V!sk'7!s8'X!s/'Y!s/'Z!s/'\!s/'^!s/'W!s/']!s/'_!t9-y!v|/7z!s40{!s40|!xA%!z{$!x?&l!{#/!s$9SAm!sA=nQ2Eg03jCSAoO1QA!%9&&!%9g'!%9V'!%9E'>NQ!%9N12!3d7&=g!y/%p!%q:$!sJ0!$0u%!sB8^!s=84=!s=9>!s=9?!s=9@!s=9A!s=9B!s=86O!s=87g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!%A^+!s$cSAq!t3$YQ>\!s/'`!s/'cQ2EQ>Y!~>,rQ2E!$QG%>YO2O1SAs!sJ'Q!$Qb$?nQ=bO2SAtQ6V!s4%Q?xQ8E!uD%!s=0wQ8C!s=6vQ8A!s=6uQ85!s=6t!+GU+!sB4sQ88O4Q2EQAt!%|X0SAuO9SAvQ<z!#@T%5VQ6Sg03kOSAwQ6>!&8~$2SAxQ6VQ!s9,Q!s[$O4SAyO2Q1eQAxg03l^SAz!#;v+1y!#;y%!#=S4A^!#<j'{Q!&:5&8QAyO3dQ6Mg03meSA|Q16f0O1Q16f1O!+?T$eQ16f2O1f1f0O!'Y4+nCSA}f3f2O2Q!s/$1!#Gb$~!#om-QA}!1\z$!s/%0O!+b@&6f3O1f!%:T%1000SB0QA~!sB&4O1!t$$!sB&g03nm!3xr%3f0n20!$Wy&12!s-%0i3G2b2pB013Gi3H2b1!s2$HpB012KSB1Q!uR4B0pB113G!s+$HpB1!sO$2f0Q1<Q1tQ6YQ1rO1SB3!&n,&r!w@%!uM$!sK%!uO$Q1<QB3O2O3dO!$kr$cSB4f6f5f4f3f2Q8TQAIQAG!s+$!#F=&!$E8$X!$E8VU!$E8BB5f0O3i3I1l!u}$ISB6f1QAK!yA7{O7f0O6ON!+[u-g03oQSB7QB5g040\SB8QAvO1SB9!xt%IQ!3pE&Q!3p@$41fSB:g0434Q=dg044BO2SB;QB9O2O!3m/%B<!sZ$!+Yh,!,^n%SB=!#t`,0!tP$45KSB!0o&%5VQB5QAvO4!+]_:!,a5%5!,`o$SB?!+]_,!&3G$!uA$6USB@!uA&AO2O1g047]SBBQB5!se$g048jSBC!sJ&DO!0lR&!#w$&!+[L$!+_B/B7!x=&Y!x=WV!x=DEQ!w=0!vd5[!vd'F!vd2Q!v_+WQBE!v_@Y!v_&W!v_&G!v_5EQ!vR%QBBQBE!s|&!v@9!+bZF!/Ao%5!/AQ$SBH!t@-7B!s@,!+p7/|Q1yO3SBI!+`s'SBJ!sF1!z$$K!+`y'SBL!+`|8!/Ai9SBMO!+p8/!xR1[!xRWX!#KO5BN!xU2O!xUC!2A/%SBP!xU<YQBO!xU@!2CI%5!2C'$SBQ!xU5O!xU/O!s|&!xU3!v20\!v2WY!{^DRQB9f1!v/6I!#9f$SBS!v8&^!s5%TO3SBU!v;<ZQBR!v;@!,c9%5!,bs$SBV!v;+!&Dl&BR!v;/R!s|&!v;1!{bG!/?P%5!/?2$SBW!{b4!/?L-!{H%!{-;!/>n5SB!22$$BY!{10!ww+^!wwW[!{'7Z!wz2[QB9f3!wz86!wk%\!u,&a!s5%]O3SB^!wz<]!u$&_!u$W\!u$7_!u$2`!y%@!2J5%5!2Io$SBa!wo+4!y%'`!y%/`!sS%!y%4!v+47!uu%b!v+&b!s5%cO3SBd!v+<^!v+&`!v+W]!}#De!v%@!,bX%5!,b:$SBf!v%+!&Ln&Be!v%/e!sS%!v%0!|&G!/>/%5!/=i$SBg!|&4`!|&Ld!vu%h!|,3i!|,%j!|,0!wh29!sb%kQBhO3SBl!w\<a!w\&c!w\W`!w\Dm!w\@!2OB%5!2N|$SBn!vL+8!w\'m!w\/m!sS%!w\2!uD-b!uD&d!uDWa!uDDo!uD@!,`O%5!,`1$SBp!uD+!&Rk&Bo!uD/o!sS%!uD-!yxG!/;:%5!/:t$SBq!yx4d!yxLh!y<%r!yx3s!yx%t!#7#0!w''d!w'&f!w'Wc!w'Du!w'@!2S9%5!2Rs$SBv!uu+<!w'&!tk%g!tkWd!tkDw!x//w!tW%!x/0!u+9!,^7%5!,]q$SBx!u++=Q6Y!#f1$By!sH,O4SBz!'>E+!s{-!sa3!ug+h!ugWe!ugD{QA`!ug+{!tp%2EQAoO1O3SB|!uoBi!uo&!3W0$SB}!u4+>Q!ug%!3WJ&!z@%ef0O1QBzQB1Q!#R/&7BQBy!#R#%7A!#R#17B!#R#+y!#R#/!{S&!,1M$7AQ1sg04:3SB~!s7%O2dO3QByO3Q8TQ1=QBy!sV$!u?9!2Wu%5!2WW$SC0!u?+@f0!s?,O4i3J1bpB013JSC1f1Q7Bf0O6!s~;!/=0%5!/<j$SC2!s~+?!~,&!/=+&g04:VSC3!#3$C!,]S%5!,]5$SC4!#3$3j!#3$K!,\q9SC5!~z'!&ee$!tY/!v:/!t?&!2[,-BIQ!4FN-AO3SC!1TA%SC7!sH$KQ!4F8-!sH$!1KC%SC9!tw1IfBf1O2SC:!u$&!2[85SC;O2SC<O2SC=f0Q<|QC7QC<QBIg04;0SC>!#N>&w!%3|$f0Q:eQ5en0113J!,1i&i3K1e!xI$KQ1sQ1y!xG$:eg04;LSC?!uN0BO3f0O!%Fa$ci3L3Hgo!sb$LSC!vQ$C9QC;QBK!&\T%!uF+A!&p2$CAQ6ZO3SCB!sD3[O2SCC!&p2$CD!sD3^O2SCE!&p/$CF!sD3bO2SCG!&p+$CH!sD3fO2SCI!&p%$CJ!sD22>O2SCK!&o~$CL!sb3lO2SCM!&o{$CN!sD3pO2SCO!&ox$CP!sD3tO2SCQ!&ou$CR!sD3wO2SCS!&or$CT!sD3}O2SCU!&oo$CV!sD27!y1$W!&ol$CX!uE0BO2SCY!&of$CZO2SC!vw$\O2SC]O2SC!vh$_O2SC`O2SCaO2SC!v^$cO2SCdO2SCeO2SCf!s}0!z%$gQ6YQ5<O1SChO3SCi!x_$BQCe!#3r%!zj%l!-;H$1=!sh%f0!xa$!#3C&jp+01DQCAf9Q6XQ5V!#]H$Q6XQ!4Kx$!4Mo'!4MT'2;Q!4Kb&SCk!#RL$O6!tK$DQCd!tK3[!tK2]!tK,lp+01@QCCf9Q6[!tK-[Q!t#2FQCc!t#3^!t#2`!t#,mf{QCEf9Q6^!s|-^!s|3HQCb!s|3b!s|2d!s|,nfwQCGf9Q6b!s|-b!s|3JQCa!s|3f!s|2g!s|,ofsQCIf9Q6f!s|-f!s|3LQC`!s|22>!s|2j!s|,pfoQCKf9Q2>!s|,2>!s|3NQC_!tz3l!s|2n!s|,qfkQCMf9Q6l!tz-l!s|3PQC^!s|3p!s|2r!s|,rfgQCOf9Q6p!s|-p!s|3RQC]!s|3t!s|2v!s|,sfcQCQf9Q6t!s|-t!s|3TQC\!s|3w!s|2{!s|,tf_QCSf9Q6w!s|-w!s|3VQC[!s|3}!s|2~!s|,uf[QCUf9Q6}!s|-}!s|3XQCZ!s|271!s|172!s|,vfWQCWf9Q71!s|,71!s|/!yg2B!ss24!ss,wfVQCYf9Q2B!yg-B!ss-O!&{]9SCxg04;kSCyQ1=Q!#4f$!#E%'l!#E%Vi!#E%BCzg04<ISC{QAnQ2;!tp$1QChf=Q2;O1SC|!u<$=QChO2SC}O6QC!'{f$=QCh!u{/Ch!u{'QC}Q2IfB!sv$f0O6SC~i3M1ApB213MO4QC8ei3N2_H!sW$N!#?+$f:f1g04=SSD0f1QCkQ2GQ6Mf0O5O2i3O2Hr!sU$!$gV$0SD!%k5'i3P3Hms!t,$P!#={&Q4__rc!s:$Q!s^$Pi3R4Hinv!s4$R!,-~$n211100001012!s/$0!#I`$ci3S3Hf!tA%S!sSET2HR!sR$T!sRC!s+$1!sL'0!sL-122!sL$213Ki3U5Hacc!uL%Ui3V4Hac!uF%Vi3W4Hsok!s4$Wi3X3Hfb!s3$Xi3Y3Hv!s3%Yi3Z5Hpin!sk%Zi3[4Hsc!$`E$[i3\4Hsc!t>%\!#RM;!,NI7Q1y!,NJ$D2Q7BQ!,MDND2O1Q7XO2SD3!,M<:D3!,M<1!,Lk2ei3]2L!#wC$]!#w4$!,Q+,KO1O2Q75!s5&L!,P%%Q!,[,&!s>13!,PS+!sP'O2Q7T!u%$!sX1N!sX'!#UrET!#Ip%!4@T$SD4!ve3f2!,Q_5Q!,Q_&D5!,Q_6!w,5!4A[47Lf2O!,`O1SD6!sG5!w$/SD7!#K;8!4Ad5SD8!wT1f1!vD0O!vD&SD9!%br~!%br~!%br9!$HV@C!$ww0D:!$xn_<!&nQ0SD;!%d>+MO8SD<!'guO!wg$f0!w_&=!|>%f1O2f!$%p&D>!xS-!'g^,!{QE!/`m%5!/`O$SD!#{z-7E!s@,!zd1Q1y!ze5@!sH6!zf1A!zf86!/`k5SDB!zf1!z^&jO1fJfN!#WB%!$L-~!$L-]i3^2Z0pB013^f0O1Q2SQD9O1g04>dSDC!uB&P!#36%Q7!+XU$!s;12yQ1O!s;,O2!#3o+!sJ'O3QD5!w5$!sg-R!sg7RO!,`Z>!$%_/!#56'!,_Q5DDp!$&='!y#3|!y#5E!sH6!y#1F!y#&!$+%0O2O2SDG!#4S0!uV'S!uV'!#4M~!#4M~!#4MY>Q:V!#3V'H!#3V'!#3QRJf0!#:C%IQ!#3<[6!/e-%6!/dh$SDJ!#3<-H!s@,!y;%!xw%!x[+!~\2!/dLC!xg&n!~Y$R!~Y~!~Yh_2T!$9;$_!~Y%!}<-S!}}%[!'PI/U!#JC%W!#JC%A^!#I]0DKO3SDLQ!,b8'!'P'+!'P='!'PO'!'Pa'!'Ps'!'Q,'!,_v-|Q!,_q%IO4SDM!s@/g04?FSDN!,`8%!,`\%DO!tB3!,ax%OQ4BQ=[O4SDP!s@05A!s@$SO4SDQ!tI74Q4iO1SDRO4SDSQ!,a<+DTO3SDUO3SDVO3SDWO3SDXO3SDYO3SDZO3SD[O3SD\O3SD]O3SD^O3SD_O3SD`!'gR+U!,aP2!#WX$fQ4qQ8UQ8VQ8ZQ!,`O&Q8]Q8bQ8dQ8fQ8hQ8jQ8lQ8mQ8oQ!,]$2!%L4Q91Q!,YL$97Q9;Q!,RE[!'`a,!,%+1!%5V;!%J62!,M+$jO2SD!,GJ'a!%Im,b!#^1%Db!,M&?!sm%kO2SDcO3SD!%LC'j!%K>,eO3SD!s'$fO!%J<+SDgQ!%M8:DaO3SDh!s='!,JI'iQ9!$TM%SDi!tg6Dc!%Kn,fO3SDj!t@0k!t@4k!t%-!s/%VQ!,Rv'Dl!t27aQ!,Q7$!s|+m!s|4a!u03@d!,Pr'SDn!s|7!uc+lQD!%Ma%!t/+o!t/,!scBWQ!,Px$!sc-!,M:&!tu+!u|/!xM8!x4,!%O]'j!,Pt'!%OD5SDq!sB'!sH&!%OSJ7!%N0$7!%MU+SDr!%O?+~!s@1s!%N~A3Q@h!st1f7!t?5!s_%z!t%1tO4SDu!%NzG!,J<BQ!,HdE!,G1B!&@xW@r!&@x2Dv!t6D!,EXC!,E'\!,CZ:Q:YQ!,BB$SDw!t'[!t$:[Q!,AU?_Q!,@e$SDx!%KeY:^Q:`O7SDy!sg[!,>$;=O6SDz!,BRyHQ:>Q@r!#De'{!tT;>O6SD|!tT/!,=t5!%IVb!s+$}!#Ee%B!+lg+!s+$U!s+$Vi3`4__p6pB013`!#;-J!%IX67!%IX$SD}O!%Hg36O2SD~Q2yf6!,o_&E0!,=%/6!%Hg$E1Q2rQ:kf8O2SE!%H/24!#\?$!&E='E3Q!,=6-6!%u>$E!,=>$f!&Vw%:qQE!$=f%!sk$9!#U,$E5!,=+%@|!sh%f9!%K@$E6!+oU,=Q1JQE6!,<z2?!tC,9!tC&!,=&%E8!sd-@!sd$8!+p;8:!sW&9O2!,<f/f<O2SE:fDO2SE!3j_+f;O2SE<f!/[J/2rf;!%K$$E=!#Q8$E=!&Aj&E!#K3+!s+_!%JjN!,=C;pB113`!+AO,60O!+AO$!,=[%:xQ:yQ!,=93!sS,!,=C&f!3w%$p+01S!,=;&3hp+03lp+04Hp+05kO!,:b$!#Ky$!#K[^G!#Lk%!&G=~!'x}CVQ!%4P'B5!%y}$E?!%y}-!'y08B5!,:|'!~I$!'y00UQDKQ89!'xF+DLQ8:QD_Q!,:k'Up!%A%'p+02!+kN~!+kN^!'\?4!&>x0!%?\~!%?\X!,-G1;UQ;WQ;XQ!,+x~!,+x4Q;`Q!+|V<_p+03g!+|V~!+|V@!s+$!&B=/Q!+u|B!|626O2SE@!#5t%AO!+v&CB5!+v&C!|C%:!|C1=QD^!+v#/DK!%+L,EBQEB!+v#/!sk%=O4eSEC!sn->QD]!#SS/!+v#/21!#SS&aQ;kQ;lQ!+p\1;oQ;qQ!+o$~!+o$R!+4XA;zQ!+jF-IO2SE!yI%!&Ih~!&Ihq!#7dLE?!+jFDB5!+jF>!yO%>!z<1BQD\!yL0!+jC,TO1!s0,f@!yW&!sB-!+jC0U!+jC-!#8;~!#8;]!+Ra%!#c$+!%;_~!%;_d!+ho+T!+gi%!+hN+T!+hN:!'~B$EEQ!'ra'!sc'SE!#D+%!sC4?O2SEGO2Q9<QEEQEF!s+$GQ9=!s/$E!+AA%EEO!+h2I!yR0!$vK&!tm,!+h2%!+eY$!yBx<DQ<FQ<GQ!+d?o!#L@/!#Z>%!#Z8'!-/?$!+PN$OO2SEHQ?FO3!sE'dQ9_O3SEI!#Z;%Q!&uw:;Z!#Y72{f3!&$}/!&$V,SEJ!#X[C!%UH9^!#WPD!%Z\&5L!'X`+7SEK!#R\|:G!%Go&;_O7SEL!t9Z!+VtH!&&l%VQ@r!%u~'SEM!#S_,<K!#SOW!#S7%SEN!#Rf3!,@S$f1!vs%2SEO!#Nc+3O2SEPf5O2SEQQ1IQ<NQ1Jf!-=u$Of3!sW%R!}|&PQ2yf3!+gx/!#N<E!#M|%SESf0Q2wQ5Ip,1S!0-1-Lp+06!-{N$!#<K%p+05lO!%oa$!#<M~!#<M~!#<M?!#<+%!wF$T!#VJ%U!+hB?B5!+hB3!#<[3B!#<[0DQD[!#<[/!+h<:M!#<Z$!$>f'<TQ<UQ!+d,6<XQ<ZQ!+b8~!+b8q<]Q!+^h2nO!+^h~!+^h~!+^h=!#C>-EO2SEV!#CACC!ydBD!yd1FQDZ!yd/!+^h,p+01!+np%Q5<Q<aQ<dQ!+Y$1<hQ<jQ!+WA~!+WAq<lQ<nQ!#IZ~!#IZ~!#IZI!+T?CB5!+T?>!y?%F!y?1GQDYf<!#Po0CO2!#Pg8G!sb0DMQDXf8Q1J!s_'IO2!s1'AO2SEW!tN5DM!sj1OQDWf!'>m,EW!tI$O1!s_4O!#Ry3VQ!#RC-DPQDU!{Z0!0Ga%Q5@!+gD+@Q!#K`'5@!+gD,EX!%c1~!%c1{!%b/E!&vl+zO2O3SEYQ:4QEY!%vlA!#@J$!vL,!,R/$zO2SEZQEZO3!#?$$!+gD~!+gDkE[Q5FQ5@!+fq$E\Q8[!s4%!#M8%;@Q2y!sF,]O2SE^!s?099O2SE_O2SE`Q9<Q;@QE]!s+$_Q9=Q;@Q;@!#Lv%;@!#LvD!zS$!#Lh%5@!+g92Ea!#6v~!#6vo!$:}W!+g9g!{#-!sS?EY!+g9RE!uL$!,H+4!{a$c!#op%c!+g96Ed!#9x~!#9x~!#9xJ4O!#9xD=[!#9x@DP!#8P0QQDT!#7]/!0T]%Q5Cfx!#7]&C!#47+5C!#7]-e!#7]~!#7]~!#7]K3!%C&$EfQ:4QEf!#7]V31O2SEgQEg!#7]~!#7]thQ5FQ5C!#7=%iQ8[!s4%!#7]&=Q2y!sF,jO2SEk!s?0!#7]$lO2SEmQ9<Q;=QEj!s+$lQ9=Q;!s%$!#7]%=!#7]EC!s%$!#7]$C!#7]3n!#7]~!#7]~!#7]~!#7]2f!#7]Hf!#7]SoQ!#7]6!{a%p!#7]%p!#7]7q!#JW~!#JW~!#JWKA!#7]ES!#7]AQ!#7]0!$Ht'!&'i~!&'i|!{I9!$`&,!{2A!#Gw$iO2SEr!$`m0Es!+3_F!$`D$0!$2d$4if!zd$t!zU/!#nG-fR!#XT/!#nI~!#nIX!#Oi'DRO2Q!#O^7SO4eQ!+|g$DL!&&j+!s$7!+z^+!sa$!+{D'D`O3O4SEueQEuQ!+|d1VQB5O3!sS&DS!s/'!$P}&!$QH'!$Qk'!$Q}'DMQ<y!$F;-SEv!+|50VQB5QEvO4SEweQEwQ!+|01Y!%2|$Ex!+|07!0An$SEy!%2|$Ez!sG6^O2SE{!%3#$E|!sG6bO2SE}!%3&$E~!sG6fO2SF!%&H$SF1!sG52>O2SF!/nG$SF!ts7lO2SF4!%33$F5!sG6pO2SF6!%36$F7!sG6tO2SF8!%39$F9!sG6wO2SF:!%3<$F;!sG6}O2SF<!%3?$F=!sG571O2SF>!%3B$F?!u]6BO2SF@!%3H$FA!+10$F!s;$CO2SFDO2SFEO2SFFO2SFGO2SFHO2SFIO2SFJO2SFKO2SFLO2fpQ<|QEzQFLfl!s1$|QFK!+|F$E~QFJ!+|F$F1QFI!+|F$F3QFH!+|F$F5QFG!+|F$F7QFF!+|F$F9QFE!+|F$F;QFD!+|F$F=QFC!+|F$F?QFB!+|F$!u3$fC!+|0IEx!%L=&E!$7,$FMO!+uN/Ey!sG,!+zl4E{!sD-!+z\3E}!sD-!+zL3F!%fN,!+zL4F2!sb-!+z13F4!sD-!+y~3F6!sD-!+yn3F8!sD-!+yS3F:!sD-!+y83F<!sD-!+y83F>!sD-!+y83F@!sD-!+y,GFNeQFNeQ=a!%i]%YQ=dO3SFOeQFOQ<|Q!+qv$!+qU$!+q27WO!{`$!/M~,WO!+En%FQO2SFR!{Q&SO2SFTO2Q!+pz~!+pzwIO!+W~~!+W~~!+W~~!+W~AQ=zQ!+n;1!vf~!vfgO4!{W$mQF!,31$!+n8~!+n8`Q>1Q!+jj2M!zc~!zc~!zc~!zcG>6Q>8!+:Y0M!zd~!zdmpQFSQ!+gL~!+gL{n!zg~!zg~!zg~!zgH;Q!+dn5n!zj~!zjlFR!'rw%FPQFQ!zj~!zjg!$Yb'1!$Yb&!$2w-5l!z{~!z{~!z{~!z{F!$dF5!$?+7EHQ9cO3Q!$>k>!$>7D!$=>D!$<M[?LQ!$;m/>?!$;m^!s+$TSFU!v>6EOQEQQ1If7QER!'IX$3Q=r!$;7T!s+$TSFV!{B&K!{6,!$a~$!$;OL!{Z%!#3q~!#3q`!+gm8Q>BQ?q!+fd$FW!#eE$FW!+f;9?q!+fd$FX!sO&X!sO=8?O2SFY!sO&Y!+fd9?q!+fd$FZ!sO&Z!+fd5F[eQF[eQ>IQ?qQ>PO2SF\eQF\Q>RQ>SQBO!+cu$F]eQF]Q<|!+`{+ZQBRQ>]O4SF!+b%0!s?%aO4SF_!s?6dO4SF`!#NY%a!#NT$>hQ!+`m~!+`m^Q>kQ!+^C2OO!+%R~!+%R~!+%R~!+%RSQ>rQ!+Z]2RO!+#,~!+#,~!+#,'B!,Xc$SFb!+e,%Q!$t+$Fb!+ZZ/Q>v!{v$!+ZU+Q>x!'~t+!|;%!+Z&%!s1%!'~f3F^!#@l$_QFa!|U$}Q!+Ya~!+Ya^Q?1Q!+T46K!+T4~!+T4d!'beN!'_dV!ws&!wm0!wgF!+P^?!$~E8!%6L2!/\T-!s/%sQ9c!#l\%Fc!%:?6!%9u&@e!/]/'!+PK\6Q!/Yj2SFd!%4T+{f6Q!/YI$!+P<3!/Z9;z!st/O4SFeO!%4&E!+N}[?KQ:TO7SFf!sgC!+L8D!%3[D!+L,\YQ!+KX/!sdQD{Q:[!sd-!+KV-!%-og!%-i0!{#>!/Cw$:if7O2SFg!'ON+!/C^$?U!s?%!&?,'QE3Q:oQ1If<Q!%,-$2nO2SFi!#Aa$:pf!',X'f7!+h{,Fj!%&II!%&ON!#G:/!#OS-7!%&7'qQ!+KP-!sE,!+KZ&fWp+01Zp+04Op+062O!#5`$!#68$m!s+$n!s+$o!s+$!1P`$!/>R$!1M9$s!s+$!1Pi$u!s+$!'|X$!'No%!s+$!+J6~!+J69BR!$xL$Fk!%0Z'!#;v$k!+J3-!#;v'`!#;v+!+Iw-ZQBRQ!+Ii&!s1%!#;v4_!#;v$`!+If+!+IR~!+IR^Q?`Q!+Gx1K!#EL~!#EL~!#EL~!#ELU?bQ!+ER1N!#EK~!#EK~!#EK03O2SFl!'@^$!|S+l!+EO3BR!+EO/!+EA-!|S%g!|S,!+E35F`e!#RO'Q!+E''!s`%kO4SFmeQFm!':9&!+D9?!+1UDb!%}qV_!%}qBFnf!+D11!+D#6!+Cz=FoQ!+C['!+C7'!+Bp'!+BQ'!+B2'?x!s/'!s\F!+C/8O!+B_&Fp!sN?5A!sN+qQ?yO3SFrO3SFsO3SFtO3SFuO3SFvO3SFwO3SFxO3SF!sN$zO3SF{O3SF|Q!+69F]!wbWZ!wbD}!#MT%~!+691G0eQ!s&&SG1!yv&FoQ?tQF!'Tf+Q@BQ!+5G0@FQ@GQ@HQ@IQ@JQ@LQ@MQ@NQ@OQ@PQ@QQ@RQ@SQ!+,U[@UQ@WQ@XQ@YQ@ZQ@[Q@\Q@]Q@^Q!+&~fQ@`Q@aQ@bQ!+&>lp!'l?@!#JL5T!%XZ,!s/%Y!+sq?k!s_4!+&='G!+$d8!t?2U!#Kn5@f!t?=!%[c'!#L=-fO3SG2!#Kp9O3SG!#KuL:Q9}O4SG4f4!s@25!+$F%:O2SG5O!+%{<:Q@iO4f:!#L`,G6!%YtA:!%Yt$!sZ07!+%w9:Q@gO4SG8!sU/!#LpF!+$N\`Q@mO7SG9!sgC!'~<D!'|nD!'{D[@tQDzO7SG!&#\C!'ynD!%\2V!'}p%7O2SG;!%\=2G!%^9C@v!unZ!$PJEG!+yV'G=Q!%WH/!'yr4O!%WFl~pB0130i3a5__x1!%}b$a!#OvP!s%/!%WG'5Q!%WG':!+tW$SG>!#Ox'1If;Q@}O2SG?!'z#/:q!'yu,G@Q2rQ@{f;O2SGA!sd-Q:uQ2yf:!'v%$GBO2SGC!'yg/9!%$Z$GDQ2rQA0f<O2SGE!si/E<f@O2SGF!'yc+;!sS$1f=O2SGGO!%XS0:!%XS1G!%x/$ff=!%X#$GI!s|$:fE!%V$'94QE=!#D0'E=!'yu094Q!%Wq$<f:O!'yu3SGJ!#R]O!#RoZ!'z+33a!#S/@F!#S/&A4Q!'z62!sI,!'z@6ffp+01ip+06AO!#R>$!#I_$!#RV,3!&=O$!'w%$!'w<$!'wg$!'xg$!{R$3!{R$!'yG6!s>$!sz$3:!s+$;!s+$<!s+$=!s+$>!s+$?!sJ-@!s+$A!s+$B!s+$C!s+$D!s+$E!sz-!#JC$!'xB~!'xB3F}!'xB;GKeQ!s&&SGL!#Bf,uQFzQ!'q==F~!'q=1GMeQ!s&&SGN!sp-vQFyQ!'f;@F}!'f;6GOeQ!s&&SGP!sx-wQFxQ!'_L=F~!'_L1GQeQ!s&'!sm,xQFwQ!'XD=F~!'XD1GReQ!s&'!sm,sQFvQ!#FB2uQ!vl3tQ!v43sQ!uL/FpQFr!'a'9?!'|W~!'|W~!'|WwOO2O3SGS!$dWG!sc%GS!'hzhOO2SGT!#74'GT!'a'~!'a'~!'a'&GU!|T@O!{e0VeQ!s&'!zu,q!'hz<B!'hz~!'hz~!'hzwA!zu%W!zuOW!'hzhAO2SGX!zu,X!zu~!zu~!zu-Y!#7\?A!zu0ZeQ!s&'!'hz$Fo!$e6<!'Ig+F}!#[,+F|O3SG[O3SG\eQG\Q5VQAIQG[O2SG]Q1eQAI!'H}+2Y!s%]ANO1!s$ISG^!'i\?!s/A!'iw&!#SA$_!s/'`!sI$!'hS%!'ir0!'ib0!'iW0!'iL0!'iA0AV!s4/!'iO$=[!#U|$!s<2SO2Q!'iU0!td%a!'S#5B!'hk&O7Q!w`%bdQGbQ!'hc0G^QG`QGa!'hc/_QB_!'gz5]Q1uQ!'gu%IO1SG!'f~,!'gu,!'gh4!'g`'!'gX'!'gP'!'gH'!'dl'!'g@=DR!s\'!'g8&!'g04!'g$'!'fx'!'fp>S!s/'!'fpX[!s/'XQ!'f3F!s$;SGdQ!'&]%QAMQAqQArQ!'[Y0!'Z--FqQ=S!'ZE4FpQ=[O4QAu!sz%eO9SGfQEv!}f&5VQ!'Y{3!sF$O4SGgO!'Y{%Q!'Yv'!|M%!y4%!yu6_!'Yv&GhQ!'Yv+Gg!'Yv$Q!'V/5G[!'V//Be!%0V&3I!'T{-!tF/Gh!'T{6QB7QBeQB8QGfO1SGi!'Tq7QB:QB;QGi!#m7$|O3SGj!$eY%2JQBcO!&I]/Q!'?}0BeQGfO4SGk!&QT0!'>b+!$i+'eQB@!tX&lO2O1SGm!'>m/C!sC&nO3SG!7ML&!#Q7$pB0!'T+=a!#hBV^!#hBBGpQ!vP0!v3/!$ol$c!&Ls4!v<0_QGp!v<$!&Zf:a!#38%_!uc$!vP4GpQ!vH%QBBQGp!sy&nO!'S~O!'A|0Jp!'A|1!xv%!&h+$3SGq!&U`+Gr!sF1!y/$s!&U^+GtQ!'B+%Gu!wh,SGv!'SA-Bm!vcCef!s\$w!vf>a!sm$!y|$x!uR1n!y|5m!vR&SGy!'A,-!yl%z!vX0!tr'oQGi!'P},!tr+!'Pt'!07/$G{!tr>b!sm$!tr$!'2/0!'@X,!'PZ'o!tr+}!'@[-!tr%~!tr-!xD=q!xD4!'@H-!x&%GtQ!'?t%H0!wh-H!~S$7QBuQGi!'Nq,!un,!'Nh&i!{GBeQBw!uk%H!'<W1!'?@+!$t#'w!uk'H3!'>?-!uk$H4!uk0!t]2!'MA&j!t]BfQB{!t]&5!t]1!'>6+!'Kx'{!t]+6!'=5-!t]%7!t]+!wH<!'9c,!wH'h!wH7!&lS7l!yg$H8O!&Y83SH9!wq/:!'Kd$!v&,kQ!s\3!uy0i!#5i%k!#5iVh!#5iBH;!#4}4!':O,!$xv&H;!vz+<QBBQH;!ti%!vz%=!vz-!u0-jQCz!t+6!&q|+!'I~&Cz!#5l,Cz!sb%!#5l,!wx<!&jE0!wx$l!wx7!&i<2!'I5-l!v~&n!v~Wk!v~B!#8z?!6pE%5!6p#$SH>!uC+!'I20o!thWl!xhD?!w;-H?!tW%!w;0!&bR8!1qS%5!1q5$SH@!u++!'I2$IO1SHA!sH,O4SHB!'I27!sa3!ug'60!ugWm!ugDCQGc!ug+C!tp%!'I2'!ulB1!ul&!7g91>Q!ua%!#@j&!}|%!'I+$HB!'I+/JQHA!%F?%7IO!'I+1J!'I+'HAO!'t,/HD!#3-%!'I/%IQ1sQ!'I&%I!'I&$HAO3SH!%h#$=QHAQ!'I,;6!6t|%6!6t^$SHF!u@+!'I,$!s?&O4pB013Jf1Q7J!'H}3!&h5,?!}+%!&h5+!'H^D6!1q_%6!1q_3!sq%2!#6qJ6!1pzA!'HX4!ue/!t<&!6w_-GqQ!'HH'HG!s8$sQ!'H8'HH!tT0!'H/&6!6wA5SHIO2SHJO2!'H+$HGQHJQGq!t^$IQ!'E]$!'EE$!'E,-CKQ6YQ5CO1SHKO3SHL!sH$P!s+$V!s+$X!sT-Y!sT$@O1SHMO3SHNQCBO2SHOO2SHPO2SHQO2SHRO2SHSO2SHTO2SHUO2SH!'DF225O2SHW!%7a$HX!sD3DO2SHY!%:^$HZ!tW$T!s+$R!s+$DQCNO2SH[O2SH\O2SH]O2SH^O2SH_Q!'AJ$HU!'7g-64!'AJ$Cm!'CZ%!'A752G!x;%SH`!'A:'HT!sl3bO2QCn!'B{%!'A#5!sl,a!'A&'HS!sl3fO2QCof{!'@l7!si,b!si%HLQHRQ!'8q%K!#4h/4!#4hU61!#4hCcQC{QGd!%?0$HdO2O1QHKf=Q2>O1SHe!'8o%HKO2SHfO6QHL!~l'KQ!'8o,HK!#Q,%JQHf!'8o%>!'8o%HgpB213M!vC$PQHQ!vC3pO2QCrfo!'A77!vC,h!'?>'HP!si3}O2QCufc!'?$7!si,i!'?''HO!si271O2QCvf_!'>m7!si,j!wq&NQCB!wq'Y!#@[&!vm+!|>$k!vm%Mf=Q2BO1SHl!vm'MO2SHmO6QHN!vm'M!vm0M!vm,m!vm&B!vm'n!vm&!uy2XO2Q!'L9$L!'L98!u9+o!'@64!uI$XQH^!uI&HW!uI4!~$$!#wt$74f=Q25O1SHq!uI&74O2SHrO6QHX!th&74QCwQHr!u6&5!u6's!x},HZQH]!tA'!vd5!~}$t!tA$6jf=Q2DO1SHu!tA&6jO2SHvO6QH!'D@&6jQCpQHv!tA&D!tA'w!z@-TQH\!vZ3wO2QCtfg!'FU7!vW,x!'HT'H[!si3tO2QCsfk!'H>7!si,y!si&DQCN!si3[O2Q!'Ov$H!'Ov7!sl,z!'F5064!'Kx$Cqfs!'Kb7!s`,{!xj1QC6!'Y_$N!wU$HQH!#::$>!#Tx&!'ZF+5eQ:!'ZF1!s`$!'ZA$|!'ZA%QC?!'\B/!'Z</!sV$LSH|!'DC+QD0f1Q2G!'D>-!sM$!'D8&H}!tz'!x2$!'D1%!s2$!'D%%!s+$R!'BxF!'CrD!sL$!'Cli!s+$U!s+$V!s+$W!s+$!$'s$Y!s+$Z!s+$[!s+$\!'15H!#KS$!'0q'!'/l-!x8%_f0O1n2002!wp%0102!tp$!s'$i3b2b!to%!'Dv$J!s[$^!s[$1!sZ$12!sZ&13K1112K!sN'212!'+k<!'Dy9|!'Dy$H~!'DyRH~!'Dy&I0!'Dy:I0!'DyB!uS$]!v0@!v&/i3c2F!{=%c!'7?&77O!&Rj$!'c?'!';{DM!#IK%K!#E`2!'6;$1!1oJ5JO!1oJ%I1!'Di5J!'5'&!'DfC!w$5K!w$9f1!1o@$I1O1O2SI2!w+<2!1o=FO!'1\B!vt$J!'I0+HO!'I08!s>&!'I0,!sP'O2Q7CQ!'I04!vY&3!zZN!'Hn$!1rx2!zN3!'H#$D7Q!1qV5!tO/K!tO&SI3Q!/]++!'1Fa;Q1y!1jT3I4!sE0!'1=2I5!#mN'3SI6O3SI7O3SI8O3SI9O3SI:O3SI;O3SI<O3SI=Q!1jG=!{\$!'/u~!'/u~!'/u\!'-@-!',fD!1QB0SI>!sc-!',?:!1P}-SI?!tF'!'+?&!''c'!sA+I>Q!'&lGDr!'%B+{!'%B-!1PXC!'&B%Ds!s,%!'%k~!'%k~!'%k%!,Mf%]O2SI@!$L_2IA!tAD!'%ve!'%;D!'$<D!'#u[!$N7EI@!$N7&IBQ!'$/]:PQ!'#?~!'#?KpB!'#7W3Q!&~~+SICQ!&~e-:jQ!&~Q36!$L|0!&~N/5!&|P$ID!&~N$6!$4k$@yQIDO2O2Q!&~A'9!$xE&8!&~A$IE!&~A2IE!&~A::t!t4&F!&~72IF!&~75E7!&~,%!&}q$E:fFO2Q!&}B~!&}B[2wQ3I!&}36!&RN&1!1;N0!&}1$!1;P:3ep+04@!&}1~!&}1y;5eQ!17`2I<Q!0id1I;Q!0i-1I:Q!0W61I9!0W6Z<3Q<6Q!0Q58<=Q<AQ!0L5y!&e]xQ1!%~xW!$`=+!0HnQD=Q!0H86Q!0Gf~!0Gf~Q<ReQ!0FH2I8Q!06H1I7Q!/}m-I4QI6!&O/$<p!&N|/MQ7cQI4!/}\/!#F:+f!+fX&<q!0ql7I5O4eQ!/}<6Q!/}79I=O3O4SIGeQIG!&#L%!/|z'I5!s/'4Q<xO3SIHO3SII!/{}5IIO4SIJeQIJQ!/hH'=jQ=wQ!/Y3-!/Jm-!/@T7!/<f~!/<f~!/<f8!|6-!/<1HD=Q!/<#0Q!/;o~!/;or!/8g%Q!/7%%!/5[&Q>^Q>gQ!-yQ1!%FP$?3!%Bf~!%Bf~!%Bf=!%BBD!1wN2!%BB?Fd!%A?';Z!%As4!#Kw06Q9|O4f6Q!%AYj!%A:f!#JwD!%A:[IBQ:Y!#Hr\[!%Ax0!%A:~!%A:A!-f$+!1^I+Q!%AC-?TQ!%A9,?V!#H9,oQ!%A,$<!#Fs$>QFiO2Q!%@}~!%@}'2qQ3I!%@n,!#Ei+!%@l0R!'C`'G!%@l~!%@l~Q?ZeQ?[eQ!-b?&!-T2$Q!-S>+!,I$%sQ?~Q!->B=!%//~!%//~!%//~!%//T!%+Q?G4f:!#5p14Q!%+2'!%'c/!%'<,G8!s\+9z!%'22!%'4f!%&m~!%&mN!%&N}:OO6SI!%p>C!%%q[?K!%%D~!%%D8!s+$!%%;f4Q!%%&,!%$x-@zQ!%$^,!%$I-@~Q!%$5,!%$'-:Q!%#y,A2!#8^+G!%mE+f=O2SILfEO2Q!$~~~!$~~U3I!$~o4!#94/!$~m9ap+04;!$~m~!$~m~!$~mw!,wS-!,Su$Q!,SQ%!,S>&!,3E22!,Rd3!,RZ%IMQAXQ!,OI+INdQINQ!,OD3!sN%!,OD0!,N[;!$e_&DO1SIOQ!$bf$!$e_f!,MyGCQ!,J^=IP!$cT?AuO9SIQQII!#=R%!$bw6!sF$O4SIR!$bw4!w5%!vt&!,=S-IR!$b[<AGQ!,8B6!sl'!$bE;5QB8QIQO1SIS!$bE>ISO!$bE'ITQ!,7e3!$N%+VQB5QIQ!$H41!,7F7QB@!tJ&U!$I%&!,7<%QBC!s@&VO!,77HBEQ!u80ITQ!,5tB!ts5G!ts5EQ!tk-!,5Z%!tc:!$,K<!,5@/!sk$!,5@'!,4':BO!uF5!,2eA!uF5!,2K7!uF-!,2K%!uF4!tR'RQIS!$_H,ITQ!,0|B!tR5!,0b7!tR-!,0b%!tR2!vj=W!vj4!,0H'!,/d4B[QIS!$^j,ITQ!,-:?B`!u86!,+q7!u8-!,+q%!u84!t@+!,+N>Be!t@6!,'07!t@-!$kA%!t@0!$gpI!vP$!$gp'!,&/4ITQ!,%p?Bm!t~6!,$R7!t~-!$fK%!t~2!$e]2!s~5!,#47!s~-!$eW%!s~-!$ePI!u|$!$eP'!+~3<Bu!td6!+|m4Bw!td/!$dP%!td0!sf/!+{O2DO1SIWp!+{O-IX!+{OJB{QI!%0u$!+z68!+yt/!t4%!+yt6IX!$Wn/EQIWQ5!$Wn$D!$Wn2E!$Wn'IWO!+yt<D!$Wk,D!$Wk$IW!+yo'IWQ!+xx$E!$Vy3!+x^0!wq$!$ey'!$Vy:!+x?0!sZ$!+x?'!+w^L!s^$!+w^'!+v60!+to4CfQCiQCxQ!+b#1CzQC{QIP!+`v-QC|Q!+`d&C~pB!+`/+p!$Cy$!+_L+!sC$!$B:~!$B:~!$B:^!$8i/!wR%!$8P/@!s+$A!$?@9!+N|'I3O1Q!+Nw'LO!+Nw5!s;+!+Cx-L!+Nw0!sJ'O3Q7UQ!+Nw1N!sg7N!+Nw?!+]//!+N[$!+\B-!$i=+!+[;5!tE'O!uC+!#rH$!#r%&QQ>TO3SIY!$;0b!$:r'!+Ds4!&r@'!+DQ/y!+DQ%DRO4SIZ!$;9-[O3SI\O3SI]O3SI^O3SI_O3SI`O3SIaO3SIbO3SIcO3SIdO3SIeO3SIf!#|V+Q!$;M2]!$;M~!$;M~!$;ME!#Uj>!%d?2!+Cd1lO2SIgO3SIh!$:x,!%d:'j!#mQ&!#mx4!sf%mO2SI!+B=-!&1G0SIj!tP3Ig!$<n3kQ9!%6y%SIk!+Ei>IiO3SI!2kV&!-k++b!+E^$Im!tK0!tH3!t?+!uY,U!+G3+I!+B[6!v4+9jQ!t+C!t\+!+DO-l!v_<IgQ!+F?0I!$>w&I!+DA,!tdBVQDf!td:!vh8!vZ+!%jf'@d!+Ei'!sk3Ij!#s2+!s$1!%ieK8!$?x$8!#cc+!+D/-8!$@hK3!%ij$8!#d^+!sb18!tF4!sO&}!sO1O!$AF~!$AFO!&6hD!$@o~!$@o+!+CgT[Q!2_'w_!+Cd@`Q!2]K_:^!$AT^IB!$AT1!tJQ!+DD;?O6SIp!&;[_!t#9@O6SIq!$CVE!#i5r!$C`Bi3d4__p7!s4$d!#:iP!+D,68!$C$$!$Ce+IQ:pQ2yf7!2Yx3!+Ck'9!sV-E!';x%f8!$D@7:s!-dJ$JQIEQ:!&W]$A!$CR%Q:u!$D-%:!$D-%r!$CR,?!s[$r!$D-2A!$D-%E!+CG%I!2Y;-B!sZ$!2Y;9;!24T&D!s?+1Kf>O2SIt!+B}&ItfH!s0&LfJ!sN-Q2rf=!+4C$Iu!#ER$Iu!'Ah2!s+k!#l$S!$E+B!s+$d!%l4,5lO!+CN,!$EDF!s^,!$EN+fT!$EK&1O!$EK0hp+03ip+04Dp+05gOL!{x$!$EU~!$EUr!'Dm=RQ!%WV$>t!+CUD>X!+CU>QQ>T!+CU$SIv!#Jx%IYQ8:QIe!+CX+Qp!+CX/g!$;{~!$;{]!'-u4BO!+CX~!+CX~!+CX~!+CXP[p+03c!+CX~!+CXs!|-$?Y!+CBD>X!+CBC!|0%:!|0$w!|0-=QId!+CE/>T!+CE,IxQIx!$GX/!sn%=!sn$y!sn->QIc!#RT/!2:F0m!#RT&!+CE~!+CE~!+CEAEO2SIz!xF$!$NL~!$NLx!#7II^!#7IE5!z?B>!yO${!yO-BQIb!yO0!$VU,P!$VU'PO1f<!$VU/!sB$!+CH0Q!2-e/I|!#8-~!#8-]!+CK0jO!2,?~!2,?fI}!+CN+P!+Bi&I~!$Zj+P!+CQ:PO1O2SJ0!'E$+!sf+J!s@$2Q1IQ!sF4?O2SJ3O2SJ4Q9<QJ0QJ1!s+$3Q9=!s/$0!'e$%J!-<M$!+CWE!ya0!#m,%!ts-!+CW/SJ5!$\{~!$\{~!$\{L!,1I+!$\{RIQ!1~5Bm!#G<%SJ6!s8,!1~5$h!,/v/!#5|~!#5|~!#5|6?e!+<^?>X!1}z4J7!#5w3BO4SJ8e!#5w,DQIa!#5w/!+<d:I!#5v$!%BY'!+<d~!+<d~!+<dHjO!+<d~!+<d~!+<d=!y_$>u!#<UCC!#<UADO4eSJ9!y\-FQI!,3r,Q!+<\2A!#<J%!+<\~!+<\~!+<\9!#Bq~!#Bq~!#BqI!+<\C>X!+<\>!yB%F!yB$:!yB,I4QI_f8!+;7+!#J4%CO2QIx!+;?1!sj$I4!sj$;!sj,DOQI^!+;{-!sj&AO2SJ<!sm:DO!sm$=!#Ke0]Q!#K/-DPQI\!{/0!+<1,!+'R'@QEXQE[Q!+6F1E^QE`Q!+4j~!+4jqEbQEd!{+~!{+~!{+M!+1hC>X!+1h>!yQ%P!yQ$>!y?-QQI[!y?0!+1k,t!y?'CQEeQEhQ!++$1EkQEmQ!+&L~!+&LqEoQEq!#5E~!#5E~!#5EKA!y?FS!y?BQ!y?$?!#5E,!$'x'!$vC~!$vC~!$vC7!#IV+!+a~B6IQE!,6r&!$vmGI!13x$4!3<c-!+#5-jO1fJO2SJ!$i%-!#c<~!#c<X2yQJ<!#:7%DRO2SJA!yF5IZ!+#;+IYO2SJBO6!s$;!$}u+!sb$!$~n+fO3O4SJCeQJC!+#<2RQ>XO3SJ!$47&IZ!$3k2!+#?7I!/pb%O3SJEO3SJF!%#G0RQ>XQJFO4SJGeQJGQ!+#71U!+#7$JH!+#77U!+#7$JI!+#7$JJ!sG6^O2SJK!+#7$JL!sG6bO2SJM!+#7$JN!sG6fO2SJO!+#7$JP!sG52>O2SJQ!%kW$JR!sh6lO2SJS!+#7$JT!sG6pO2SJU!+#7$JV!sG6tO2SJW!+#7$JX!sG6wO2SJY!+#7$JZ!sG6}O2SJ[!+#7$J\!sG571O2SJ]!+#7$J^!u]6BO2SJ_!%nT$J!'O1%JaO2SJ!va$cO2SJdO2SJ!s?$!vT$gO2SJhO2SJiO2SJjO2SJkO2!+#+$JJQJk!+#+$JLQJj!+#+$JNQJi!+#+$JPQJh!+#+$JRQJg!+#+$JTQJf!+#+$JVQJe!+#+$JXQJd!+#+$JZQJc!+#+$J\QJb!+#+$J^QJa!$E,$!u3$f?!+#7IJHQ6YQ@>O!'{B/JI!$Dr%@=!+#+5JK!sD-!+#+3JM!sD-!+#+3JO!sD,!+#+4JQ!sb-!+#+3JS!sD-!+#+3JU!sD-!+#+3JW!sD-!+#+3JY!sD-!+#+3J[!sD-!+#+3J]!sD-!+#+3J_!sD-!+#+GJleQJleQ=aQ@=!z[%=!}t$meSJnQJmQ!+#/FS!#a,$o!#`e+S!+#/&J!}F$q!{I&!s8$sO2SJtQ!+#2~!+#2w!1c9~!1c9~!1c9~!1c9C!+#25!1_u~!1_uhJu!{]$mQJsQ!+#5~!+#5x!+-r~!+-r~!+-r~!+-rD!+#55!+-s~!+-sgSJ!1v#$pQJrQ!+#8~!+#8{jO!+#8~!+#8~!+#8~!+#8Xj!zm~!zmjwQ<|QJq!%KR%JoQJp!zm~!zmg!#u#-p+05h!w'~!w'fSJx!#W{~!#W{~!#W{A!%O@IIQ!1dA9m!1dA$!sW$!|0~!|0a!'{O=!&L`$V!-&c&!/#y1Jy!'{m$Jz!$GJ$Jz!'{D9Jy!'{m$J{!sO&{!sO=8?O2SJ|!sO&|!'{m9Jy!'{m$J}!sO&}!'{m5J~eQJ~eQ>IQJy!'{m$K0eQK0!'{m%DK!'{m$K1eSK2QK1Q!'{p-VQB5!'{p$K3Q!'{W-!s?%aO4SK4!s?6dO4SK5!#KB$K6!'{p~!'{p{!']J~!']J~!']J~!']JV!'{p5!']K~!']K~!}/$E!0X0%!+jk$!'{]35!'{];!|$%!'{]&5!'{]7K3eQ<|QK4QK6Q!'{]~!'{]|G!'{]~!'{]~!'{]~!'{]c!&-8A!0Z?5!'X='lQ?!-n/%!$p66rQ!'Ve$!'{U\7!-054!'{R,7QDtO!%`]<!&,O'!s=3!$kS'7!$kSR!'{\_!%_QE!'{Yf!%ag~B!'{=0!$hGQ_!'|ab`!%bM=O!&+=~U!|;EICQ1IQD~f8!0MD-!'|t'8!$fd0:o!$fZ+E5Q1IQ@|!'|h$!-%g&6!1I%'!sB$!/{g'f9!1I3M!$dBf!$d<5!'Q8-3!$d&'!%cT;!sP,!%c^+!0LQ$Vp+040p+04Kp+05n!4>f/!'}S~!'}S{EA!#=Y+@!'}@45!'}@;VQB5!'}@+5!'}@7K4!#=Y$5!'}@~!'}@{GO!'}@~!'}@~!'}@~!'}@f!1wD~!1wD~!|@%U!|@,T!'},45!'},;!|@%g!|@,!'},5K5!'},6!s`%kO4SK7eSK8QK7Q!'}0bB[!'|+aK9!'GG$!'y\>FM!'xM1K:eQ!s&&SK;!u;&K9!'xM~!'xM~!'xM~!'xME!%h\D!#G<4!-R/+!#GE,?G!#G<;!&Nf/!#Gl&!s/%?F!'xSF!%8=+!%:G'j!+E:'!t?7d!s_4!s/'@e!0{Rk;!#Hx$!'xU:;O2O!'xR<;Q@gO4f;!%6?K;!%6?$!sW-!'xL9;QG5!sO$!#Ij';!#IjR!'xV[DzQ!0yFF!'xS~!'xSG!%2iE!%u$D!'wWD!%u-~KQ!%3~]G=Q!%3c/!%ul8O!%upyi3e5__x1!/,1$e!#KG\!s%/!'xH6;!-O4$!%3b,f<QGB!#Kt-!'x2'!0qM/IQE<Q2yf;!13Y%!sV-!'ww&=!sV2:fA!0rV-!'wq&>!sM-GHQGI!#Ls+!sO%?!&da%!%2n&?O2fG!%2k'I!%2a'2rf<!%2^$K<QI!27/+Iu!'w|0K<Q!&Rd$>!&1V$!0rsc!#Mgf!%x,33e!#N#FB!#N#&!%xK@!sT,!%xU8fjp+01ep+04?p+06=OK!{'$!#Dj$!'xK~!'xK~!'xK~!'xK%BE!'xK;K=eQ!s&&SK>!#Bd,!'xKCM!'xK1K?eQ!s&&SK@!sp-!'xKEBE!'xK6KAeQ!s&&SKB!sx-!'xKCM!'xK1KCeQ!s&'!sm,!'xKCM!'xK1KDeQ!s&'!sm,sQFvQ!#F@2uQ!vl3tQ!v43sQ!uL/!'xK$!'qC>M!'qC1KEeQ!s&'!sm,qQ?yQ!'j;>M!'j;1KFeQ!s&'!'j;$K9!'j;FBE!'eK$KGeSKHQKGQ!'i}4!'hn8yQAPO3O3SKI!'_`8?p!'_`&KJ!'fZ&KKdQKK!'fZ4!sj%!&#y-[QBN!&#y5Y!&#y,GO1SKLQ!'bsAGeO9SKMQJ!ui'!%~E6!sF$O4SKNO!'b>9!u\;BN!u\+O!%~a,KN!'b>LR!'b>+SKP!'bA4!tI%KO!%~z;RQB8QKMO1SKQ!%~z>KQ!#``$|O3SKR!$Hn%2JQBTO3SKS!#9D,!%yG5KMO!%yG;!%zs'RQB@!tX&TO2!%yO0BC!s@&UO!&#0HF}Q!uF0!u%/!$Ql$_!&|N$SKV!u2<[!sm$!u23!u/&p!'mD$!yp$[!tb$SKW!uL4F}Q!uD,F}!sS%!u<:!%{uIHp!0,?1!'[w+!0+n$KXO!%u`-!xZ,`!v2=B]O3SKY!v%<]!sd$!x54a!x55`!ug-!%|D&!ug4!t`'eQKQ!&$&,!t`+BSQBcO3SKZ!t`<^!sd$!t`4!%|d+!&$8'e!t`/!%|d%!t`2!%|fI!wA$!%|f'!'di-!&$8$FnQKQ!&$8,!uF,\QGwO3SK[!uF<aQBm!uF6!%}++!&$F'm!uF/!%}+%!uF4!tN2bQG{O3SK\!tN<bQBo!tN6!%}T+!&$T'o!tN/!%}T%!tN0!%}VI!vl$!%}V'!'cm-!&$T$!u4,kQBrO3SK]!u4<eQBw!u46!%}|+!&$b'w!u4/!%}|%!u42!s~-fQB{!s~6!%}Y+!&$b'{!s~/!'bo%!s~-!v2<!'bj0!v2$!%{o'!'b--!&$b-h!$6<%j!'Y5Vg!'KKBK^!uh5!%|Q,!&%f&H;!uh-!'a]&!uh0!sf/!%v7+!&%f$GO1SK_p!%}y,SK`!&%f7!sa3!%}3$KL!tI'!'a}&!/}3+Ka!tQ7!#7^,m!#7^%!<KH$SKb!t0+>Q!tc%!<Kb&!z/%!&&=$K`!&&=/HQK_!&&=&GO!&&=1H!&&='K_O!&&=<G!&&=,G!&&=$K_!&&='K_Q!'[#1!'ap,!/|l%!;S2&pB013JSKcf1Q7H!'Zh4!&<i+?!y|&!'dn'!&&m:!'`D,!zX'!6SP-!'ZQ@!6Rr9SKd!{9'!'ZT5!uT-!t?&!;Ua-!'ZH$!'Z<:!;U'5SKeO2SKfO2SKg!'Z?'Kf!'Z?%HVQ!'W\:0!'W\-@QCEQ!'WB<0!'WB&f{QCGQ!'V}<0!'V}'wQCIQ!'Vc?HCQ!'UT'QHeQ!'UB&!'Tj@0!'Tj'kQCOQ!'TP<0!'TP'_QCUQ!'T6<0!'T6'[QCWQ!'St@CQ!'Si'QHlQ!'SW&!'S#70!'S#-HQCAQ!'RePCQ!'RZ'QHqQ!'RH&!'R'DCQ!'Qx'QHuQ!'Qf&!'QI@0!'QI'cQCSQ!'Q/<0!'Q/'gQCQQ!'Pm<0!'Pm-DQCCQ!'PS30!'PS'oQCMQ!'P9CKeQH|Q!'N^$SKhO!&3M~!&3M~!&3MM!tJ$!/Nv4OO!/Nv+!&/vgDXO3SKiO3SKjO3SKkO3SKlO3SKmO3SKnO3SKoQ!%eP1KnQ!%\X1KmQ!%[z1KlQ!%Uc1Kk!%UcZI|QI}Q!%QN8J2QJ4Q!%O=~!%O=pQENQ!-cf@!$Wg%1Op+04!&>^$!-cf~!-cf~QJ7eQ!%Lb2KjQ!%F>1KiQ!%@41DXQ!%?Z1DWQ!%>}1DV!%>}2DUQ!%8v1DTQ!%2o-!-3>~!-3>~!-3>@!%2d@VQ6I!3\B,!#p_&!-30H2yQ1Of0O2Q!-2~0Q!%2_~!%2_e1JQJAQJ<!%8t5SO4eQ!%2IVKoO3O4SKpeQKp!%2I%!%29'DSQJEO3SKq!%1b5KqO4SKreQKrQ!$}B-JtQ!$to-!$m:-!$eW7!$ai~!$ai_FUQ!,]S25m!,]S@!#5<6!yd%!$a&~!$a&k!$^e&!$^Z%!$^H$!$3{$!#gXR!+Pn$SKsQGaQ!#g<,tdQKt!#g<5s!#g<NGfQKq!#KL%!+Iz9!z\%u!#fb;!tf%!#fF/u!#fF?!#f,7s!#f,C!+B12!#eRB!+3^3!#eR8!+2@+!#eJ&!+EC9!#eB7!tc4!#e'A!tc4!#di8!tc,!#di&!+G$S!#di/Jp!#di-!#dV=!uF4!#dHA!w'5!#dH7!w'-!#dH%!uF4!tR'e!+En3!#d:4!+N6<1QGmQ!+M^/QGv!#c&'!+D$2!#bt4!+H:<4QGyQ!+Gr/!sn-!#b<3!+G6<5QG}Q!+Fn,QH1!+@}'!#`v4!+E9<8QH3Q!+Dq,!sT$!+D0;9QH6Q!+Ch'QH:!#_<0K^!+@r?<QH<Q!+@R'!#];<!+88$!#]n+v!#]nM!+9o%!#]Y8!#]?/!t4%!#]?7vQHDQ!+86-!#[]$J!#[]A!+AM0!#[]H!sZ$!#[]'!#Z|L!s^$!#Z|'Kgf0Q!#Qi~!#Qi~!#QiZ!'uXGQ!&^gHVp!&^g2!/}Y&!&^g=!'yV`!6o|-7Kp!6jv9!0+w'7MO2SKw!'u':Kw!'y12!6j@1e!ss$QQ1|O2g04@8Q7QO1O!/bW$c!uEd!uB&p+05H!#>X%F!uE$!u\-!6w6$E!%%o$F!uc4!6vm$EO!6w6A!sG$!'wfDJ!'wfBei3f4C18!yE%fi3g3Q2!&H]$gi3h3Q2!v:%h!{NCi3i3Q25!sS$i!sSEj3Q2!#h=$j!sSEk3Q2!$$-$k!sSEl3Q2!uU$3l!sSEm3Q2!$>w$m!sSEn3Q2!$?[$n!sSEo3Q1!23~$o!sSEp3Q18!sS$p!#306!sS1q2Q!t#%q!sREr2Q!s~%r!tSEs2Q!vV%s!s~?2!sR$t3A0!$:}$ti3u3Wao!s3$ui3v4Wlb!#dn$vi3w3Ww!s3%wi3x3US!2-'$xi3y3L4!vk%yi3z3L8!tv%z!tvE{3L9!zS%{!sSE|4L10!z#%|!sTE}4L20!tW%}!sTE~4L2!s4%3~!sTD403L6!tW$40!sSE13L4!tV$41!sSE24L1!zW%42!sTE34L11!xW$43!sTE44L13!w4$44!sTE54L16!tX%5!sTE62L!uZ%6!{/D473L1!tU%7!sSE84L14!w2%8!tUE94L16!tW%9!sTE:3L!#4g$4:!sSE;3L7!w1%;!sSE<3L5!uY%<!sSE=4L!#\'%4=!sTE>4L18!u+%>!sTE?4L15!u,%?!w3E@3L8!xa%@!sS?2!sS$A2G!t#%Ai4B2G1!s2$B!s^+0!s^8{i4C3_H!s_%Ci4D3SST!s3$D!tmEE3SPB!sS$E!sSEF3_H!tb%F!sSEG3_H!uo%G!sSCpB013N!syEH3SSS!sy$H!sSEI3RTC!sS$I!w?C!#@?E2!9md%2!9md82!9md$2!9md92!9mdB2!9mdH2!9mdCe!xt'J2A!|<%J!yU?!vI%K2A5!sR$K!sRC!xk2!sL?!xdlL2A!z3%L!sREM2A!z2%!6kT%!}~9!xbK9!xb&7!xb96!xb%7!xb:6!xbC6!xbI;!#E{D4N3HHIpB214Ni4O3Hfl!s3$Oi4P3HKF!s3$Pi4Q3HIN!v>$Qi4R4HOU!#3/$R!y:ES5Hstrm!sU$S!wOET3H!#3^%T!sSEU3HHD!sS$U!sSEV3HPV!sS$V!sSEW2HW!sR$W!sREX2H!#3c$X!sREY3Hsp!sS$Y!#3cBi4Z2H!#47$Zi4[4HGR!vd%[i4\2MF!s2$\!tAE]3_H!~0%]!sSE^3_H!~1%^!sSE_3_H!#;D$_!sSC!y>E`3_H3!ss$`!sSC!sL$C!syEa2Zs!sR$a!sxH!#::C!sL$!#4Me2!sr'`i4b2MP!s2$b!w6Ec2M!z#%c!txHC!sLH!ul~!ul1!u:%d3Hs!sy%d!sS'!#6h:i4e4El!6BW$4ei4f3Eh!s3%f!xjEg3Ew!sS%g!sS=i4h3HS!z4%hi4i3HRZ!s3$i!t/Ej2H!#4V$!#So+0!u>;k3Hlk!sS$ki4l3HRG!s3$li4m4HSPL!s4$mi4n3HA!~6%ni4o3HDI!s3$oi4p1X!s1$p!tM$Ji4q2m!#:{$qi4r4reg!uc%ro").
Qed.

End Walk.
End FXG.
