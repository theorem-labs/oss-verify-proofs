(*              (                            ,                           ):              the 11-15 image's decimal literals -> the AU image by name (meanings in the           ) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (               ,                                     ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the          notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (        the Both/ layer): deflate_fast on the both image, the tail's block flush FLUSH_BLOCK_ONLY(s, 1) (Z_FINISH) behind its _tr_flush_block call (the return site f + 0x1264 -> the flush_pending call; the site behind that call, f + 0x1298), made by                           from the ASan text D6A/DFsA6a_16.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes: ONE call instruction per block flush, so ONE return site (the ASan text had two, tfbr1a_blk / tfbr1b_blk): tfbr1_blk; THE BOTH CODE CALLS flush_pending (a0 = strm) where the ASan code inlined it: tfbr1_blk is a new statement (          's        of          ) and the ASan text's tfpc1_blk / tfpd1_blk (the inline copy) have no site here and are not carried; S comes from the cell SP + 152 into s1 and stays there across the call; UBSan's checks (strm not null, 8-aligned) close from the contract's ZRH6a facts. No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_16 () := KReplay.lz_vm "#%A6C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!yk25Logic2eq00C8!yc[PropExec4getrK!{?D!|T>1Z!|M/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=po!s}>sub!we83and00!s^<2le!vp@1C!#3,w<cs_avail_out!t1y7ds_strm!uq>!tHz:ds_pending!uQ}wrap!zm_7BitsLib2BR!#36m6Segs6a8s6a_segs!#8MxF!|P>mul!w;y>ds_lit_bufsize!uPyRZ!u3y9ds_window!zP}prev!t+}headI!#4X>0!vX~_!x`$!#5`xds_hash!t1$!#<O9x00I!~I[4LibA5ExecF7mstepsF!#=Egmkst!#3?t7s6a_rom!#F=;4bool!#:n=3eqbC!sc;3or!sC=4negb!#6P^9!#>?$Tac6reg_inK!t9<list!#@;3!sF31K!u{A2!#8Mf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!}3l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#A_&_bufC!#F>7notK!#R'B2!vDf5cell!xyi8p!#<[%!u/<3na!~_?!sE$!#HIl6ZIface7arr_len!s~xge!#3Kh6p!#?/$!srjhea!{_aZ!#53&z!#53q6p!#Ke$!tkg9zsl_inpu!#=%n<DeflBlkApi6a:zsl_outA!#V]o!#Fx+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_out!#Bt;6of_nat!#BZ;6length!#T=ycs_out_!#3\b!uc'5zp_in!tzy8cs!}~t!xg,5dsh_K!t%x9dsh_flush!#c_x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!|y&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#C[d!|-'8z!#DQ&!#hVmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#Ji75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#rOA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#STe!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#G7;4lxor!#vw?3!xRn7TrApi6a6ubt_S8!#E2xUBT_!#qN<6modulo!#@9_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#O4x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;e2Peano2lt!siB5mkrelI!#]L?!#ka34Znat5Nat2Z6inj_lt!$''72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'!#q47!$+k$!#n/<:pow!tgJdiv!tg1I!sW5:ZM!w@,!t8$!y>$!$77=!#mC$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#r^A1!sxA=!sx0C!xo<4fin!#dQ_:FillWinMem5apar!#[,,5Lists7ListDef3nth!xk=prod00!#6ud!#`$%_free:zr_!#T0%K!tGA1!#7Bm!#aW/9zrh_strm!t0~!t0&!#=on4DS6a9ds6a!#htl=zsl!$7\,!t{r<!t{$!$66&!v$xwrap!#Ph76eq_ind!$&5d3rdn!#uDC1!$K?:?!s<26BvBase=Z_to_le_bytes!#:h;7add_0_r!sG<8eqb_spec!}{<7reflect00K!~b:6Forall02I!#K&^!$&H$8sidecon!#3=^!st/c_deno!#tu_!$+2+3mkE!$,_<app!t5i6NoVa!#zU`!ss,2F0!usjF0'K!xOo5!st_!$H$,4expr0:!stp2!stp1!vVp1K!$WJ?5Instr;branch_!sX$2!sXT1!uvp;!stp!#SLn9!#U/$Sym6sh0_rd!#HA?2!#G{E8!sJF5!#EwH3!#FiD!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$@{8or!#8\`!$T5-ed!#<XRbytes_le_to_Z!#>i78!#>i$_r!#6hh=symex_read_le!yBI1!#=x;9mod_small!#U`A9and_morph!sOB6eq_if!$7A88!#W4$f!t;C6mkapp2!sLB3in!#XQ68ZifyInst7Inj_Z_Z!#X2Dapp!{OF7!z>85False!#A6D1!#@@e9scs!#@An=!tj%_of_rev!#ZD73and!u2a!t=,7pins_okI!#8?n!~Zlvv!u\i8vb_go!#C%k8f!sup7rg!su$!#H\e6!#So$!#qw]!sr5!#4X<7div_mo!#h?<=mod_pos_boun!sMBneg!sM25!#3B$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3I5!#`k:2!#7^C5Psatz!#<K7!sO8!sxL4!#<W=3Pol!#^_E!sp&5!sOK7!v8N!#`PE5!#6He7flat_ok!#No<s!#^b`!{>'sok!t5@fs!#7ri8!~7&!#3-\!$[?,6acc_in!sqg<rng_acc_litZC>!sw[!#ov5!$so%63FXG4Walk4FRsd!t1~alk3FRs!u;~!u;%zd!|?N3!ug~!ug%z!t0~!t0%f!z#g3!$:w^2E17!|Y%F7accs_ok!srg8run_acc!$0Yo!va'5dfsCA!#3Dh;entry!%&b$!uog<symexF!#o=%!#6Fd9sym!%+P%1!#@Ifs!uf$!$jD]!ti8!#btf3run!$nu=N00!$4T@;bv_unsigned!sPA5bv_eq!#<;freg!|@c!w_+_reg!#Fjjchang!$cN`!st-sr_pi!$fz`!u\&5sr_i!#?Eginv!w?i4s_pc!snf9mem!#QYd!vF+_log!$+l9x01!#Yf;tra!woh6s!$c-c!yW,:!$rC$_su!$s<\!$3212_free;sx32_u64_nz!ty_!#Rl,6szwrap!#eqo<".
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.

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

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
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

(*       , the both image: UBSan's checks (strm is not null and 8-aligned) leave side goals behind a run; they close
   from the contract's ZRH6a facts 0 < strm, strm mod 8 = 0 (HL) *)
Local Ltac ub_side :=
  solve [ assumption | lia | zcond_close
        | change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8;
          first [ assumption | lia | match goal with H : _ mod 8 = 0 |- _ => rewrite H end; reflexivity ] ].

(*       , the both image: at the _tr_flush_block return (ONE return site: the both code has one call
   instruction for FLUSH_BLOCK_ONLY(s, 1) (Z_FINISH)): sp, s2 / s0 = block_start's / strstart's shadow byte, s1 =
   &strstart, s3 = the shadow base *)
Definition TFBPINS1 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172));
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)].

(** * f + 0x1264 (_tr_flush_block's return): block_start := strstart; S (the cell SP + 152) into s1,
    its shadow address into s0; strm = s->strm; to the flush_pending call (<11-15 pc>, a0 = strm, ret
    f + 0x1298) *)
Lemma tfbr1_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1264)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_block_start X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1298)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 8; 9; 10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P2 P18 P8 P9 P19 Hstr. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_strm _ _ _ _ Hsc) as C0.
  pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as C56.
  unfold cell in C172, C0, C56. rewrite Z.add_0_r in C0.
  (*       , the both image (       <11-15 pc>         , 6 first reads): the shadow bytes of strstart and
     block_start; strstart (var 35); S (the cell SP + 152); the shadow byte of S's first field; strm (var 36) *)
  run_gen_open TFBPINS1 30%nat [false; false; false]
    [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 32%nat); RVal (ELit 0); RVal (EVar 36%nat)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63)] [ds_strstart X; strm].
  (*               (proof only): the open-assert obligations, then run_cfg's post step one sentence per goal,
     only on the 4 of 5 goals it closes (elsewhere it changes nothing) *)
  6: acc_open.
  12: try symexF_acc.
  9-11: try symexF_acc.
  6-8: try symexF_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  4: dfl_post. 3: dfl_post. 2: dfl_post. 1: dfl_post.
  all: try solve [spill_rd | region_sep | bcond_close].
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KBlockStart]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; reflexivity|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
  end.
Qed.

(* at the return test: s0 = the state's shadow byte, s3 = the shadow base, sp;       , the both image: S lives in
   s1 (x9) here (the site in front of the flush_pending call loads it from the cell SP + 152) *)
Definition TRPINS1 : list (Z * expr) :=
  [(8, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880)); (19, ELit 2147450880); (2, EVar 33%nat);
   (9, EVar 32%nat)].

(** * f + 0x1298 (flush_pending's return): return strm->avail_out == 0 ? finish_started (2) : finish_done (3),
    to the epilogue f + 0x13a4 (deflate.c:1671-1677, the model's DeflateBlk.deflate_tail / fin14): with no room
    left, finish_started only if pending != 0 or wrap != 0 (<11-15 pc> beqz avail, <11-15 pc> ld pending, <11-15 pc> lw
    wrap), else finish_done; the both code loads S from the cell SP + 152 behind avail_out *)
Lemma tret1_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw (S / 2 ^ 3 + 2147450880) -> getr regs 19 = zw 2147450880 -> getr regs 2 = zw SP ->
  getr regs 9 = zw S ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending X < 2 ^ 63 -> 0 <= ds_wrap X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1298)) : word) m s6a_rom)
           (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x13a4)) : word) m s6a_rom)
    /\ getr R 10 = zw (if cs_avail_out (ds_strm X) =? 0
                       then (if negb (ds_pending X =? 0) || negb (ds_wrap X =? 0) then 2 else 3) else 3)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_16 ()) [] "#AK'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008NS1Ef2f1f0O<g009mS1F!s]:Q1DQ1Ef2O8g00;HS1G!sO%5flush!sI$f3O4g00<aS1H!u8%=;S1If6g00>BS1JQ!vB$>eS1K!uG$S1Lg00?CS1Mg00?_S1NQ15Q1LO2dO3O2g00@BS1Og00ALS1Pg00AiS1Qp,1Sg00BFS1RQ1K!v|/S!s6$1!s6+TO2S1UO2S1V!sP'!s%M1!s%O!t?&WO1S1XO1S1YO1S1ZO1!s$5S1[!s=7!sE,\!s,%]O2S1^O1S1_O3Q!vs$Q1If7Q!vi$!u`'1Q!yj%`O1S1aO1S1bQ1MQ!vj&b!vj&Q1OQ1]O1S1c!sr/8!sr'S!sZ-S!sZ,g00BcS1d!xr&!v`8!{d$e!u%%fO1S1gO1S1h!s7%iO2S1jO1S1k!tF/9!u:-!u/$l!tN-l!tN,p,1SO1O3g00C@S1mg00C[S1ng00D7S1og00DUS1pg00F8S1qf7!tE%r!yT$GVS1sQ1rQ1RQ!y1&!|~$tO2S1uO2O2Q1mQ1nQ!so$H2S1vf8O1O2Q1sQ!s2%!sa-ZO1S1wO2S1x!sa3ISS1yf9!sa+!s2$!sa-!xz$zO2S1{O2O2f9Q!}bH!}'&<f;f:O<Q!uu$K1S1|g00L8S1}!wX:1!{$@!sA+!zq&~O1S20O1S2!zG322O!z\523!|X=1Q22O1S24!s\55!tz<!sT76g00MS!v5=O6S27!vZ1g00NkS28g00OHS29!sV$O1!tE$7O1S2:O2S2;f<f;O;!vj%PmS2<!wNM=f<g00RES2=f;O1g00SeS2>!s2&UCS2?f;O1Q1qf;O1O?!y8$Hg00VaS2@g00W?S2A!sI$2A!tm&O3!sL%Q!sG$X_S2B!sG%B!sG-HQ2@Q29!s?%!uO'O3O2O2!{N$ZBS2CQ1>!s%$mg00Z\S2DQ1}p,3RNGg00[jS2Ep,2fxf@!}1$<!wU-1!s+42!yH41Q1a!wa%F!wl,G!x#3!s=%HQ1MO3S2If>g00]1S2JO5Q!tN'0!tN42!tB1!y'%!t&:K!t&&Lf>Q2JO5O4!v^&!#3^$0!#3^,eO1!sS&MO2S2N!#4}$^KS2O!w4%^kS2PQ1pQ1qf=O1O1Q1oO2Q!sE'_HS2Qg00_eS2RQ2PQ1vf=!sK&O1Q!s:&y!s:-O2!~O$Tn010!s#$20000!s74!xd-!u+2S!u#&SO2Q1kO3S2TQ16Q15O1S2U!xw$Og00`CS2Vf0g00aPS2WQ2UQ2MQ!s/%!#8j/4O1S2X!u~&!sG320!s?&g00b0S2YQ2U!ym$3O3S2Z!yp$bPS2[O3S2\!t|,2f1O2S2]Q1IfB!s2%^O3!#?z$i201rpB1120!z\%i211RpB0121O2f0Q1|Q1}Q23Q25Q26Q!}{3Q2;f>f=!}W$Q!}RO@f?Q2=f>O1Q2>!s,%?!s,$1qf>!}C,!|W$A!sF%!}96Q2B!sB%!}47>!}47!tvSAf@Q2=f?!tv%!s,$?!s,$1qf?!tv4?!tv>?!tv;?!tv5Q!~}-Q!~x-!}K+DQ2IfBQ!}_22L!s:&!|t/!|W$!|3%Q!|M+A!|M2Q2Q!|/'vfA!|C6A!|C[2T!{U$!zN'!zE%Ff1O2!zB'!z=/!z8-!wlOCfBQ2=!ts$2>!s,%?!u%%!ua%!wl1B!wl>B!wl;B!wl6!s{/C!s{>C!s{;C!s{3!xgDHQ2IfF!xg6F!xgIE!xg?E!xg6E!xgpJ!xgF!vq+E!vq>F!vq;F!vq4!s]/G!s];G!s]1!wNDLQ2IfJ!wN6J!wNII!wN?I!wN6I!wNpN!wNMB!tI$!vS8J!vS1g00c0!#8}CLfKf=!#GD&d;S2_!sY/fL!sR'fKO8!sK%eLS2`Q1}!sB%fK!v{$g00f\S2afKO1!s5%h9S2b!sM'p!sM,iHS2c!tY+fL!v5$g00jUS2d!sz%g00k_S2e!vP&dfLg00lmS2fp,1pO1Q2;O3!#S&$n@S2g!vj$A!sw&0O1g00nYS2hQ1@O1S2iO3O1S2jQ!sP'!w6$1Q!s?%!#<h&21x!w@$!w>$!s$,!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!z&%2afL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|GDQQ2IfO!|G6O!|GIN!|G?N!|G6N!|GpS!#:XF!x+1O!x++N!x+/P!x+$O!x++O!x+/P!sV$O!x+5P!ws+P!x+3P!x+AR!x+G!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!ypDUQ2IfS!yp6S!ypIR!yp?R!yp6R!yppW!ypG!wb$S!wb$R!wb+S!wb/T!wb$S!wb5T!wQ+T!wb3T!wbAV!wbE!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!y9DYQ2IfW!y96W!y9IV!y9?V!y96V!y9p[!y9Ga!tC%!wM'X!wM$W!wM5X!w<+X!wM3X!wMAZ!wMC!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!xpD]Q2If[!xp6[!xpIZ!xp?Z!xp6Z!xpp_!xpG!wA$[!wA$Z!wA5\!w0+\!wA3\!wAA^!wAA!t62]!s}+]!t63]!t6A_!t6>!xODaQ2If_!xO6_!xOI^!xO?^!xO6^!xOpc!xOG!w+-_!vs+`!w+3`!w+Ab!w+?!sh%a!sy3a!syAc!sy<!w}DeQ2Ifc!w}6c!w}Ib!w}?b!w}6b!w}pg!w}Gdfc!vo3d!voAf!vo=!sf%e!sfAg!sf:!wUDiQ2Ifg!wU6g!wUIf!wU?f!wU6f!wUpk!wUIg!v\Aj!v\:fV!#]3OjfiQ2=fhO1Q2>!s,%?!s,$1qfh!#]3%g00o;S2kQ1}fjg010DS2l!ti&1KQ13O1g011RS2mg0121S2n!s8$2PS2o!v~$=fiO1O2g013hS2p!s:/O7!vG$!t'+5@S2q!t''SQ2m!s%$n!#kw$rQ!sw&>!sc%Q!sr&>!sr96LS2s!sr-!se+?!se1?!se-g017XS2t!sj'8iS2u!sj%!v`&1SQ1q!sX$6!sV%:5S2v!sV$!sH$!sD'4!sD%;DS2w!sA23!sA%<gS2x!wrMkfj!sg'<g01>CS2y!sK$!vk&!u~&!uF&!sQ'5O!#A2'!#5AEnQ2Ifl!|j6l!|jIk!|j?k!|j6k!|jpp!|jG!y6$lQ!{&3!z#'!y;'=!uC$!y;+!s5&!yz/mQ!zi0!z\-l!z\1l!s`6!zW:!s`0?!s`0t!s`&!zM7l!zM&Q!zH%m!z,+l!zH&Q2w!s<2!vd%!z>Nnfm!sb'<Q!z9-l!z9%!s,$!u$$!sL'!z91!us+n!vU<m!vU1m!vU3n!vU<!s`0?!s`0t!s`&!vU7m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}fNrQ2Ifp!}f6p!}fIo!}f?o!}f6o!}fpt!}fLp!yK<o!yK1o!yK3q!yK<p!yK1p!yK3q!yK9p!yK1q!y5+p!yK-!s<1!yKTrfq!sb'!yK0p!yK%!s,$!u$$!sL'5!|x7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|<LvQ2Ift!|<6t!|<Is!|<?s!|<6s!|<px!|<Lt!xg<s!xg1s!xg3u!xg9t!xg1u!xQ+t!xg-!s<1!xgTvfu!sb'!xg0t!xg%!s,$?!s,$!sL&5!{X0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$?!s,$!sL&5!ztJzQ2Ifx!zt6x!ztIw!zt?w!zt6w!ztp|!ztG!x'$x!x'9w!x'1y!wm+x!x'-!s<1!x'Tzfy!sb'!x'0x!x'%!s,$?!s,$!sL&5!z8-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$?!s,$!sL&5!yhH~Q2If|!yh6|!yhI{!yh?{!yh6{!yhop+01A!ykG!w^$|!wH+{!w^-}!s<+|!w^W~f}!sb'!w^0|!w^%!s,$?!s,$!sL&5!yC+wf~!tJ+}!tJVp+01@f~!se'!tM0}!tM%!s,$?!s,$!sL&5!y'Ep+01CQ2!v|%!y15!s=,!y4C!to$!y7>!sF&!y:3!s=1!y=jE!y=Gw!uR$!w['!u5'!w^WCp+01B!sk&A!wd2!s:&Q2>!s0+?!s0'!sX,5!y=&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!y7GG!y7&E!y79E!y7LD!y7BD!y79D!y7sI!y7G!wRQF!v$%!u^,!$2m$1?\S2z!sG$O1Q1m!sz&!s6+Q2cg01A:S2{!t1@!t#&EO1O8!wY$!si%!u\%d!s3$Q!$Xr'DO2S2|Q1DO!#aw2p+01H!#t]A!yX0F!yX+F!yX+F!yX+F!yXKK!yX&I!yX9I!yXLH!yXBH!yX9H!yXsM!yXC!s@%f0Q!xl%H!xl2I!xl'Q!xgIH!xg'J!sd%!xg-IQ!xZ=K!#uvB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#vH?!z:0J!z:+J!z:+J!z:+J!z:KO!z:&M!z:9M!z:LL!z:BL!z:9L!z:sQ!z:K!xK,L!xKRL!xK'N!vA$!xK/M!xK>O!#wgB!tNKM!tN'O!tS$!tN/N!tN>P!#x<=!yq0N!yq+N!yq+N!yq+N!yqKS!yq&Q!yq9Q!yqLP!yqBP!yq9P!yqsU!#5,L!x9KO!x9'Q!u$%!x9-Q!x9>S!#y^Ap+01R!sf>T!#y^;!xw0R!xw+R!xw+R!xw+R!xwKW!xw&U!xw9U!xwLT!xwBT!xw9T!xwsY!xwM!wQ$T!wQ>W!wQIU!wQ+U!wQ+U!wQ+UO1O5g01BS!#BuB!$x^'ra!#C&-,2HHO<!wH$!$pD$D!sD$O2Q1n!sN&xO2S2}O2S2~!sN-op,1SO2S30!s5$!$E{$!$ga2!$i702XO1S31O1S32O!$gg233O2S34!t=%35O2S36!t='sQ1o!#tQ'!ti$Q1P!#tb+28Q1S!$V?,2S37O2!sp$O2S38!u+/!#jX'!sm,!#ji&!s[09!s[1s!s[3s!tJ1B!tJ-:!sm-;!sm1f!sm3!$$d,!s[,<!s[1!#[M%O2S3=!s^'!s:&!w74WO1S3>O1S3?O1S3@!vy%AO2S3B!vy&CO2S3D!t1/g01D5S3E!yE$!tl-!s8+Q1Pg01EAS3Fg01EaS3GQ2@g01FAQ1q!uq'!tp$HO1S3I!}p&!s?'S3JO2S3KO2S3L!u]+M!tO/GbS3N!tO-s!tO$!s8'!#f1$g01Hm!t?3OO2S3P!s{+QO2S3RO2S3!z[$TO2S3UO2S3VO2S3WO2S3X!#6'%~Q3X!#4tF\!#4t%Z!#4t8Z!#4tKY!#4tAY!#4t8Y!#4tr^!#ONF!v<$1mQ36Q3W!vEG`!vE&^!vE9^!vEL]!vEB]!vE9]!vEsb!vEF!v<%1mQ38Q3V!vEGd!vE&b!vE9b!vELa!vEBa!vE9a!vEsf!vEG!v<$1mQ39Q3U!vEGh!vE&f!vE9f!vELe!vEBe!vE9e!vEsj!vEG!v<$1mQ3;Q3T!vEGl!vE&j!vE9j!vELi!vEBi!vE9i!vEsn!vEG!v<$1mQ3<Q3S!vEF20!vE&n!vE9n!vELm!vEBm!vE9m!vEr22!vEG!v<$1mQ3DQ3R!vEG4!vE%22!vE8!s=&!vEF!%3v$!vE=21!vE8!s=-!vEj6!vEG!v<$1mQ3MQ3Q!vEG8!vE&6!vE96!vEL5!vEB5!vE95!vEs:!vEGMQ3Qg01JL!#K0dnQ1oQ1E!#E?%EQ1DO2O2g01Kg!t'i!sN'O2S3YQ1n!s6'Q1K!%0J$3ZO2S3[!tC$MF!tC]A!tC'g01NcS3\Q2|O!#MR,!%>g'1Q!#Lg$]O1S3^O2S3_O2S3`!tP$P=!tPUPQ1i!s+$!#Ix$;O1S3aO1S3b!%=\<!s%%`!#Ha$cO1S3dO1S3eO!#NG/fO2O2S3gQ1i!uY&S3h!#k}$Q`S3i!#jp'3gO2S3j!s-&k!|R$ip,1Sg01S8S3lO2S3m!s=%!#Nl+37O2S3n!s='!#N<-S3o!s='!#Mv&3:O2S3p!s='!#MF-S3q!s='!#L}%g01TBS3rO2S3sQ3i!#L0,!#KC$tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!sz$kQ3z!~iG@!~i&>!~i9>!~iL=!~iB=!~i9=!~isB!~iG!v<$1mQ3mQ3y!vEGD!vE&B!vE9B!vELA!vEBA!vE9A!vEs!%4FF!v<%1mQ3nQ3x!vEGH!vE&F!vE9F!vELE!vEBE!vE9E!vEs!%1|F!v<%1mQ3oQ3w!vEGL!vE&J!vE9J!vELI!vEBI!vE9I!vEs!%0sF!v<%1mQ3pQ3v!vEGP!vE&N!vE9N!vELM!vEBM!vE9M!vEsR!vEG!v<$1mQ3qQ3u!vEGT!vE&R!vE9R!vELQ!vEBQ!vE9Q!vEsV!vEG!v<$1mQ3sQ3t!vEGX!vE&V!vE9V!vELU!vEBU!vE9U!vEsZ!vEGsQ3t!tL$Q!%do<!#A`$+02X!%9~%1UPS3|p+02YO!%9i$1VnS3}Q1}!s;$p,1SQ3l!vK%!s=,!#AY/!sB4q!sB>!#Ac,!sB4!#Ah,!sB4!#gl&3r!sB%2@Q2@Q1n!#An+f1O2S3~!#g7$!%P/%40Q3LO2S41!#k`$f2O2S42g01XBS43!t,&^f4f3O4!v}%S44!w-+000i234len'!w<$3i242P!s2%4!vL%YUS45!tu+1jQ1d!w+%O2S46O!sL&ZlS47!w+,!u4-N!u4/48Q1nQ40Q3PO2S49Q!tZ1!tR%!tL/\OS4:!wX5!yc$!s?+!$me0!s?,!#EH/3!#ny%3OO2S4;!sK&Z!#iN,3O!z@'!z:%!s$7!}TG]!}T&[!}T9[!}TLZ!}TBZ!}T9Z!}Ts!%%6F!|r%[!xl%!{>+\!|m9\!|m>\!|m>\!|m>\!|m>\!|m;3~Q41Q42Q!|9+a!|91<!z]>Q!{~+\Q1jQ!{s&Q!{n%\!{n/48Q49Q!ssB:!v853!s?0!{M9\!{M3!{B+]!{BS!vQ/]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1=!x$H]!x$5]!x$6=!x$E]!x$;]!x$;]!x$<^!x$P!#4BFa!#4B%_!#4B8_!#4BK^!#4BA^!#4B8^!#4Br!%1%F!y\+_!{39`!{3>`!{3>`!{3>`!{3>`!{3Me!{31>!{3H`!{35`!{36>!{3E`!{3;`!{3;`!{3<a!{3Q!vO/a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1?!wgHa!wg5a!wg6?!wgEa!wg;a!wg;a!wg<b!wgN!#3rFe!#3r%c!#3r8c!#3rKb!#3rAb!#3r8b!#3rrg!#3rNc!zr>d!zr>d!zr>d!zr>d!zrMi!zr1@!zrHd!zr5d!zr6@!zrEd!zr;d!zr;d!zr<e!zrO!vM/e!wI>e!wI>e!wI>e!wIMj!wI1A!wIHe!wI5e!wI6A!wIEe!wI;e!wI;e!wI<f!wIL!#3;Fi!#3;%g!#3;8g!#3;Kf!#3;Af!#3;8f!#3;rk!#3;Ng!zT>h!zT>h!zT>h!zTMm!zT1B!zTHh!zT5h!zT6B!zTEh!zT;h!zT;h!zT<i!zTM!vK/i!w'>i!w'>i!w'Mn!w'1C!w'Hi!w'5i!w'6C!w'Ei!w';i!w';i!w'<j!w'J!~WGm!~W&k!~W9k!~WLj!~WBj!~W9j!~Wso!~WOk!z6>l!z6>l!z6L31!z61D!z6Hl!z65l!z66D!z6El!z6;l!z6;l!z6<m!z6K!vI/m!ve>m!veM2!ve1E!veHm!ve5m!ve6E!veEm!ve;m!ve;m!ve<n!veH!}sF31!}s&o!}s9o!}sLn!}sBn!}s9n!}sr33!}sOo!yp=30!ypM5!yp1F!ypG30!yp430!yp6F!ypD30!yp:30!yp:30!yp;31!ypI!vG/1!vGM6!vG1G!vGH1!vG51!vG6G!vGE1!vG;1!vG;1!vG<2!vGF!}7G5!}7%33!}78!s=&!}7F!$`S$!}7=32!}78!s=-!}7j7!}7N33!yRM9!yR1H!yRH4!yR54!yR6H!yRE4!yR;4!yR;4!yR<5!yRFg01]j!#3f&g01_Kg01_f!s8'!}:$g01a?!s83bT!s\-c_Q2Wg01e<S4Ig01fFg01gPQ1<g01h6!x|%YQ4IO1O3!vD$g01iJ!sw%1g01jj!s2&!td%fIO3!uZ$g01lIS4J!t:-mQS4K!%c]&!s%/rO1S4LO1S4MO1S4NO1S4OO1S4PO1S4Qg01nhS4RO5Q!sv,Q4RQ4Qg020?S4S!%3B&!sF+6Q4KQ4QQ!s\16!s\%Q4SO!$oxF3:!}2&8!}298!}2L7!}2B7!}297!}2s<!}2F!vL+8!vb89!vb-!vr%!&hR5!v[$!|c&!s_';Q1PQ1jQ1KQ1gO1S4TO2S4UQ4Q!$Iv'5!sW<!$G5'aO!$Fx&4VO2S4W!sf$1S!sbC!#5U$S4XO1O2S4YQ4Q!$om620O1S4ZO1S4[O1S4\O1S4]O2S4^!t0:3bO2S4_!sv:12!$pV$4!$I=$4!u5%2S4b!u#=3@!sI%c!sz44\!se'd!se>d!sI%e!se-!vJ%f!s[=4Z!s[%g!s[$K!&\f0!s%G!&ji?!s$%S4!xPH1Q1!$LQ-2S4i!v{81Q!vs%!sL'j!v1>eO1S4kO2S4l!v4/!s8$m!tc>9O1S4nO2S4o!v7'WO1S4p!sZ;LO2S4q!sR$T!s~>hO1S4rO2S4s!t^%Q1QQ4jQ1UO2S4tQ1!z1$u!vMJ8O1S4v!v&/w!s|-m!s|&x!s|&y!{/;AO2S4z!w2:!s+&~O1S4{O1S4|!t>/}!txG!{n$~O1S50!x}$51O2S52!#7m$1RS53Q4}g0220S54!&j5$2S55!zs>[O1S56O2S57!}6;!u0$!&d[+!u#&58!u#>;O1S59O2S5:Q4QQ53Q58Q!t`-;!ucF2!t<0<!vs;!tl$4XO1S5=!to1>!t3F4|O1S5?O1S5@!s^'A!#47<!t13B!t1=!sv$2S5C!st=11!u/$!sy1D!sy:4]O2S5E!st-!xk%F!xK>a!sy%G!s[-!za$5H!#:,-!v6/fO1S5IO2S5J!~D/TO2S5K!%qI0!s$A!#>ZF?!#>Z%=!#>Z8=!#>ZK<O!#>Z@<!#>Z8<!#>ZrA!#>ZN=Q!#=P>>Q!#=-:>Q!#<i$!#<=3>Q!#<2$!#;_3>Q!#;O$!#;93>Q!#;%$!#:u3>Q!#:e$4!te6i!s?$j!s?5l!s?$m!s?5o!s?$p!s?5!#848>Q!#7y$!#7c3>Q!#7<$!#6~3>Q!#6s$!#6C3>Q52Q4QQ!#5Y3>Q!#5F$!#4t3>Q!#4a%;!s?5<!s?$>!s?5A!s?$B!s?5!~[$!~14>Q!}~%!}r4>Q!}b%!}V1>Q!}C%!}7R!t#/?!yd<?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd;?!yd8?!ydV!#7sF!%a4%3!%a483!%a4K3!%a4A3!%a483!%a4r3E!#7sNA!|o<B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o;B!|o8B!|oW!s}/C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH;C!yH8C!yHT!#77F!%k4%3!%k483!%k4K3!%k4A3!%k483!%k4r3I!#77NE!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S;F!|S8F!|SU!s{/G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,;G!y,8G!y,R!#6XF!%t4%3!%t483!%t4K3!%t4A3!%t483!%t4r3M!#6XNI!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|8;J!|88J!|8S!sy/K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj;K!xj8K!xjP!#5zF!%{t%3!%{t83!%{tK3!%{tA3!%{t83!%{tr3Q!#5zNM!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u;N!{u8N!{uQ!sw/O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO;O!xO8O!xON!#5DF!&'G%3!&'G83!&'GK3!&'GA3!&'G83!&'Gr3U!#5DNQ!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z;R!{Z8R!{ZO!su/S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x4;S!x48S!x4L!#4fF!&36%3!&3683!&36K3!&36A3!&3683!&36r3Y!#4fNU!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?;V!{?8V!{?M!ss/W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq;W!wq8W!wqJ!#40F[!#40%Y!#408Y!#40KX!#40AX!#408X!#40r]!#40NY!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|;Z!z|8Z!z|K!sq/[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV;[!wV8[!wVH!#3RF_!#3R%]!#3R8]!#3RK\!#3RA\!#3R8\!#3Rra!#3RN]!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za;^!za8^!zaI!so/_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;;_!w;8_!w;F!~tGc!~t&a!~t9a!~tL`!~tB`!~t9`!~tse!~tOa!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF;b!zF8b!zFG!sm/c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx;c!vx8c!vxD!~>Gg!~>&e!~>9e!~>Ld!~>Bd!~>9d!~>si!~>Oe!z';f!z';f!z';f!z';f!z';f!z';f!z';f!z';f!z';f!z';f!z';f!z'8f!z'E!sk/g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v];g!v]8g!v]B!}`Gk!}`&i!}`9i!}`Lh!}`Bh!}`9h!}`sm!}`Oi!yh;j!yh;j!yh;j!yh;j!yh;j!yh;j!yh;j!yh;j!yh;j!yh;j!yh8j!yhC!si/k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB;k!vB8k!vB@!}&Go!}&&m!}&9m!}&Ll!}&Bl!}&9l!}&r41!}&Om!yM;n!yM;n!yM;n!yM;n!yM;n!yM;n!yM;n!yM;n!yM;n!yM8n!yMA!sg/o!v#;o!v#;o!v#;o!v#;o!v#;o!v#;o!v#;o!v#;o!v#8o!v#>!|LF43!|L%41!|L8!s=&!|LF40!|LA40!|L8!s=-!|Lj5!|LN41!y2:42!y2:42!y2:42!y2:42!y2:42!y2:42!y2:42!y2:42!y2742!y2?!se/3!ud;3!ud;3!ud;3!ud;3!ud;3!ud;3!ud;3!ud83!ud<!{nG7!{n&5!{n95!{nL4!{nB4!{n94!{ns9!{nO5!xo;6!xo;6!xo;6!xo;6!xo;6!xo;6!xo;6!xo86!xo=!sc/7!uI;7!uI;7!uI;7!uI;7!uI;7!uI;7!uI87!uI:!{8G;!{8&9!{899!{8L8!{8B8!{898!{8s=!{8O9!xT;:!xT;:!xT;:!xT;:!xT;:!xT;:!xT8:!xT;!sa/;!u-;;!u-;;!u-;;!u-;;!u-;;!u-8;!u-8!zZG!%:6%4!%:684!%:6K4!%:6A4!%:684!%:6r4!%:6N4=!x9;!%5X:4!%5X:4!%5X:4!%5X:4!%5X74!%5X8!s_0!%0_:4!%0_:4!%0_:4!%0_:4!%0_74!%0_6!y|G!%0?%4!%0?84!%0?K4!%0?A4!%0?84!%0?r4!%0?N4A!wv;!%'f:4!%'f:4!%'f:4!%'f74!%'f6!s]0!$~n:4!$~n:4!$~n:4!$~n74!$~n4!yFG!$~N%4!$~N84!$~NK4!$~NA4!$~N84!$~Nr4!$~NN4E!w[;!$yv:4!$yv:4!$yv74!$yv4!s[0!$t~:4!$t~:4!$t~74!$t~2!xhG!$t^%4!$t^84!$t^K4!$t^A4!$t^84!$t^r4!$t^N4I!w@;!$p-:4!$p-74!$p-2!sY0!$k6:4!$k674!$k60!x2G!$jn%4!$jn84!$jnK4!$jnA4!$jn84!$jnr4!$jnN4M!v};!$f>74!$f>0!sW0!$aF74!$aF-!wTG!$`~%4!$`~84!$`~K4!$`~A4!$`~84!$`~r4!$`~N4Q!vb8!$\N-g022Np!&r]%g023hp!'6nR!'5e'HO<O!,/@%g025CS5L!%^K$LO2S5MQ1oO3g025c!sp&3HWF!xc%1n!%^p+3!,HB$5NO!,4h-2Q1n!s5,!%_F3!%`B$NO!%_E%S5O!s,%PO1O2O2g0278!tD;3O!,18-2Q1s!s5,!':E%4nO2S5Q!sq&8M!sq8oQ3J!se%3JQ!,Sq$g029a!vo^Q2n!+V,&g02;?S5Rg02;jS5S!sA-!tC%1o!uD'O2S5Tg02<BS5Ug02<gS5VQ2@Q5SQ3FQ1sg02=FS5WQ2!'\Q$2=hS5XQ2@!zi$S5Y!+WJ'!v>'!sD&!t-,ZO<g02>BQ3HO1S5[!ux'IO2S5\g02>gS5]!xm-^Q!'d=%o!s7&_!s4&5MO2S5`!{7+000S5ag02?XS5b!|B%O2S5c!u['SO2S5d!sr'T!ut,UO2S5e!so1f!sN'!s\$gg02@@S5hg02@\S5i!t,%f1O3pB0000i252Ha!|Y$5S5jQ5gQ5h!si'!t-$k!}0-5S5lQ!tr&wO2S5mQ!tg,w!tg,xO2!td1n!t#&!tO&w!tO,!tI'o!tI1!sh/!sF$p!tF'tO2S5q!tF-t!tF,uO2S5r!tI1s!tI1t!tI5t!tI1u!tI3u!tI&3^O2S5v!tI,3^!tI+3_!ui3w!tF03^!tF5x!tF0!sh0!sF$yg02A@S5z!yl%!wT${Q30Q5k!tz'V!tD3|!tz&!}w%}!tz,4n!tz+5Q!s\3~!tz04n!tz460!tz0!sh0!sF$1!we'zO2S62!we-z!we,{!tF263!wb1z!tF54!wb1{!tF35Q5z!%tt'66!uc'mO2!vD,4!zM367!s\$!%vP%68!sN'j!s\0t!s\39Q2Yg02B1S6:O1g02B]S6;Q!s3&C=S6<Q2@!s3%[S6=!s3'D9S6>g02D]S6?!s;'EHS6@g02EgS6AQ6Ag02FGS6Bg02FgS6C!#9J$GRS6D!#4V'6Eg02H5S6FQ!s<&!#4N'6GO4g02H\S6HO7g02I<Q!t;&Q6BO2S6Ig02I^f0f2Q5XQ2Og02JPS6JO2S6KQ1!,Vt$2K0f0f2O2Q6JO3dg02K\!tM%f1O3O4S6Li264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5Tf0i297__arith!s<$9i2:8__sat209!s8$:i2;!s8&10!s8$;i2<!s8'1!s8$<i2=!s8'2!s8$=i2>!s8'3!s8$>i2?!s8'4!s8$?i2@!s8'5!s8$@i2A!s8'6!s8$Ai2B!s8'7!s8$Bi2C!s8'8!s8$Ci2D!s8'!u&%Di2E!s8&2!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J4cstr!s4$JO4Q5RQ5S!+jh+mQ4QO1S6M!|k&!#:T%1lO2S6NQ5UQ!#;G0Q5W!#;%4ZQ6MQ1l!#;2&lO2O<Q5[Q5\Q5^Q5aQ5cQ5fQ5jQ5lQ5mQ5nQ5oQ5pQ5qQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5{Q5|Q5}Q5~Q60Q61Q62Q63Q64Q65Q66Q67Q68Q!|W$!|E$Q!|M&Q!|H&Q!|C&Q6>!z|,@Q!|/$Q6BQ!{}$Q6GQ!{h,lO2O4Q6HO7Q6IQ6L!vP$!xD%!x8%8Q6Nf!we%!z%&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$JO4O@g02L;g02MHS6Og02MdS6PQ2@Q2@O2S6QQ2ng02NDQ3g!#AY$2sp!#A^0O6S6Rg02O]S6S!s`%Q1oQ1oO4S6TO4Q6OQ6Q!xD+6RQ6TO4O2g02P=!s}$!#B^+!t'4p,2HLO8!'|=&!&A<%!sc$Q_!scLH!yy$L!&A|+1LO2S6UQ1oO3Q3hQ!'SHP4!$^d%4!$^d84!$^dK4!$^dA4!$^d84!$^dr4!$^dF!'SHS4!$V5%4!$V584!$V5K4!$V5A4!$V584!$V5r4!$V5F!'SHS4!$N<%4!$N<84!$N<K4!$N<A4!$N<84!$N<r4!$N<F!'SHS4!$Fy%4!$Fy84!$FyK4!$FyA4!$Fy84!$Fyr4!$FyF!'SHS4!$@<%4!$@<84!$@<K4!$@<A4!$@<84!$@<r5!$@<F!'SHS5!$:5%5!$:585!$:5K5!$:5A5!$:585!$:5r5!$:5F!'SHS5!$4d%5!$4d85!$4dK5!$4dA5!$4d85!$4dr5!$4dF!v<$g02SA!uy$!#[a'+056p+04W!#`B,57!&>X'oO2S6VQ4Q!#@6+5g02T[!sP&8!s>+!#@1%1S!v;&7O1p+03oO7!s~,8Q!+;:/tO2S6WQ4M!vq,7O1!t1&Un!uQ$!tw/8p+04Y!tw/9!&?['IO2S6XQ4Q!wB&8!sm&WKp+05:!sm/9p+04Z!sm/:!sm+6O2S6Y!ta$!wr$9!sm&XeS6ZQ2@Q6VQ2@!wG$?Q6;!,ge$6[O1S6\g02YAS6]!s{&<Q1Of0O1Q4QO4g02ZGS6^Q6[g02ZiS6_!vs02O2S6`O3i2K1z!w}$Kf3p,1Sg02[fS6ap!-6f$6Q1HQ6\Q!t4+;!-7&'!t6$Q6`O3g02\GS6b!vu,;O1O1S6c!x?$g02\iS6dQ!#Dr$!s<%3Q2P!s1&2O2!{M0!$,E0!s^+!sF+!'pA'3!}4G!$$-%5!$$-85!$$-?f!|w:!$#Z&S6e!|z2!$#tr5!$#tD1!v>3>!v>+S6fQ!y]%!sC+?!w`%g!yl&!xI/AQ1OQ6WO1S6hQ4MO4Q!yV$Q6_Q4Mf!tE$S6iO3!yE&7Q1of0!y85@Q!se6!xV&S6jO3Q6b!vf2!xS-!s>/3Q6e!y2&!s=$!'r+&S6k!y01!sD$B!y'N!'q#%5!'q#8!s=&O4S6l!#7<9QQ2Rf!#6g2!'pU&S6mO1S6n!xq9!x`C!'pJ7S6o!xc9!uq$C!x^+p!x^'!s>$DO1!xV6F!xV$XO1S6q!}{&!wo+Q!xV%!xS+;!xS:EQ!sb6!xS&!xP&!v10!ws-!s>/3Q6m!xP&!s=$F!v`+r!xP1!sD$G!xPNM!xP&K!x9$S6s!xS4K!xS+t!xS:!xP%!x1VO!x1%S6u!x43v!x49!uU$H!x4+w!x4'!s>$I!x48K!x4$YO1S6x!|}&!}R,?!w}:JQ!sS+jO3g02]LS6yg02]mS6zg02_;S6{!t0'g02`GS6|!vn$g02aQS6}!v8$WQ2@p,1S!s0%Q1j!s9'!+0=%!s=%!#<h'2YQ2@O!-9@%O3S6~g02anS70O3S71g02c;S72g02dDS73O4S74O3S75g02eNS76g02f\S77g02gjS78!&lj6!s%U6MO1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7!t7$NO1S7OO1S7P!#rT$7QQ1]!tZ$!#uY$i8S7RQ1oO1O4S7!v{$!w[$jFS7TQ2[g02kTS7UQ!sL&Q!sT-V!sT%Q76Q7PQ1oQ4QQ!vF/!tG%WO1S7XO1S7YO1S7ZO4S7[!s`'!t1&lFS7\Q7Z!t+/]!sJ/Q7Ug02m8S7^Q1TQ7ZO2S7_!sU/`!t[-7g02nFS7a!sy't!#;b$!uw$b!uw-!sg/c!sg'!uM/ZQ1tQ4M!sN/d!sE-8Q!uU%eQ4V!ut$PO4S7f!u0,6JQ7\!vZ7g!t}/Q7aQ7PQ7RQ5I!tx-h!tx:i!tx7PQ5I!tQ$!sN,j!sN7!t;/6!t;-k!t;:l!t;:6!v52m!sN-YQ6zO1O3S7nO3S7oO3S7pO3S7qO3S7rO3S7sO3S7tO3S7uO3S7vO3S7wO3S7xO3S7yO3S7zO3S7{O3S7|O3S7}O3S7~g02oTS80!#36&!~p$33p,1Sp+02\!#h-&]!#ak181Q3=Q!#{j'6UO2S8!#q6083!#he~8Q69p-0Q2@!#hk2g0310S84Q2@f1O2S85!#hu&g031NS86!#hz6g0322S87!#i>8!#iU?Eg032VS88g033=S89Q2@Q13O2S8:!#ib%S8;g033`S8<!sp7f3O6S8=O7S8>Q2hQ6AO1Q8;O8!#jB:i2L4__x1pB012Li2M4__p!s4%MS8?!v7&!$'~&f0O2S8!v+&A!s:&!s3$!'H<+12L!s+$MS8Cf0Q35!xq&40O!#o\$!#kS~B!#pR$N!#pd&!#rV$N!s+$JS8D!zD&81Q!yk~!yk&!#oRaE!#oR+3!xq$E!#oUB!$#w%3O2!#o]~!#o]3!v|+F!v|1!#~U$KQ50O1S8GO2S8H!#~]+8G!#~]+RQ1S!s7$S8I!#|j18J!#~h/8G!#~h38K!#~h/!sh0!sF$L!#3D~!#3D%!s%%Q2@!#3M84DS8M!xD$!xq%f1Q!s612!s6&!#3s$2O2S8Nf2!sE'O4O4S8OO4S8P!yT+!#4+;4bS8Q!yp8!#4C9!#3Q94O6S8R!zd@g035FS8S!u1$:Q8EO3S8TQ88!#wK&]O2S8U!zw&O7!tPR5O6S8V!|6A!t=$g035iS8W!vq$!tH%SO2S8XQ10Q3]O1O3S8Y!tU+O7!#5r+6!vHO!}hA!$&x'2!s%O!'%IQ!$=F$!s$_S8ZO2S8[!vV%6LS8\!vg$9!zz$XO2Q!x?%!uF&iO2S8]!s:03bO2!s1'fO2O3O3S8^O3S8_!#:E'`!xC;6O6S8aO7S8b!wL+!xPEQ!xK%!x@%50!x@%c!x@'8!#;#<!#:w&O4__x!#N+$O!#:}$i2P4__p!s:%Pi2Q4__p!#MK$QS8d!~42g036oS8eQ1mf!+u2%f0!#7@%f!{O$O2Q1mf3Q1nQ8fQ3_O!$S8'1nQ8ZQ1df2Q3gO!~<$gf5O2S8!#4d$Pf2!sp$Q!#5U2!#<=,O!#<C$!s+$P!s+$QS8if0Q3`Q1nQ3\p!+|9$8jQ30!#}R&Sp+03Np+03VO!v-%!#8a~!#8a,i2R!#<q&!wT%Ri2S!s8'!tX%S!s+$JS8k!#='~!#='4!#7F3Q!#C^+!~VX8:!z^$!#C$+l!sVD6FQ8T!#5l+!zy@Q!#B^&f0!#B]$mQ1sf0Q8f!#V=$112Lf0!#e]$!s^$!#>4~!#>45nO:Q2CQ6[Q6[!#Y2%!#Vd-LQ1OQ1Pg037IS8oQ!#V@$NQ71Q72Q73O4S8pQ7QO2!|S%!,xD'!#\=&!uk%q!$MF+38SS8rf0O1Q8oQ8p!#L['2O3S8sO2i2T2bs!v\$TO2eQ!#Wk+Q74Q7SO4eQ6yQ6zQ75Q7VQ7}Q5Y!#Yt%8o!sJ$!sx'S8tQ8tO3eS8u!sn3VO4eS8v!sq-[Q7|g039PS8w!#Xc'@!v<?MQ!,=/%4QO4Q!u\,Q!uW&!#kj'3S8x!#[s%T!s-&Kg039nS8y!#N1/!#lG,!s/+f?Q!t_$!s@-@!t6&!sI+0!#[v&S8z!}G~!}GS!|XBg03;BS8{!}5,!|[AS8|!ur+!|^$3!|O%S8}f!'Y0+O1S8~!s]$!|Z~!|Z690!$5k0RQ1SQ28Q1LQ3F!$=O$91O2S92O2S93O2S94g03;iS95!s],93Q5!+nJ$=Q1s!s>/O2S96O2S97!sE6!t</1LO2S98O2S99O2S9:O2S9;g03<LS9<Q3=Q96!s+$:g03=5S9=Q3!s%$5Xp-0Q3=O2O3Q5U!#<%$!t5$@f!#I#$!$V4$!#<@%=[Q1sf1f0O2O1i2U1y!sJ$U!sP%S9>!{25!$?[%!#tk+Q93Q99g03>9S9?!t@&!s%/1R!tL/!s19!sJ$Q2@!t+%g03>_S9@!tv+?BS9AQ1R!ty&4O2i2V1m!sc$Vi2W1n!s1$WS9BQ1SQ1S!$AQ&SO2S9CQ92Q98Q!tl828!tlE!sJ$!tl+Q!tg'Q9AQ28!tb,!t]%!tX'D!x7%!tX'!x@$EQ91Q1Lg03?fS9F!$Cr%!s%%3FQ3F!tO:5V!sm&3Ff0O1!t9&2S9GQ4QQ1LQ9EO<OBOBS9HO<O6S9I!#3J~4Q65!#Pn%!zc%J!#Pf+98!#Pf'!zz%K!#P^/9L!#P^/98!#P^39M!#P^/99!#P^19N!#?6N!#J}O8;!#5FA!#N#&!#HJ%AO2S9OO3S9P!#GI21ZO1O3S9Q!#?|&9R!#Ld-!tNZ!#@H$!t5+<O3S9S!#@V'S9T!#HVBS9!~r$1mQ8@!#Gk+!u>$V!,>Y$9W!#GZ$8B!~y$!#4E%5!x9$XO2O2S9Y!#GC-S9Z!#7`,p+03^O!$MF$!#7b~!#7b2R!s+$!#FQ%O4O3O6O8Q6VQ!$%s+S9[!#A^E!#@a&PO2S9\Q!$18%!#>\9!sR&ZO2S9]O3!#>^+!#A&3[!#A&0]Q7{!#HD~!#HDR6!#StUE!zJ$!#HD'9^!{D'g03@KS9_!#I@X{Q6!#_O&O6S9`!{8Ea!{8$s!#dM%!#?B%!#wd$g03@oS9b!#O:4S9c!zu-fu!zr~!zr;JS9d!,Os%!#Fw+ZO2Q8tO3O1!yZ4]!yZ1`Q7zfa!sd1_!sd&!sb4`!sb1cQ7yQ!#mB+!#=s+3AQ6Wp+02H!z]~!z]58?Q!#h{$C!#3P/\!#i$~!#i$-!s+$!w\+e!#ht~!#htv9O!#hiIA!#hi~!#hi=9f!vq08HQ8JQ8KQ!#gB~!#gBGQ!#fOCQ!#fJQ!#f/@Q!#>h%!#eiEV!soH!#e'O!#a#I!t%&!#`lL!s+$!#`d%!s+$P!s+$QS9g!wF3!#`O,9V!#`E29V!#`E+!#`%-A!#`%T9h!#`%,!#Kt,S9iQ3=!$z\$!#3q-:!#`3~!#`39!s+$!#@H/!#_p~!#_p~!#_p0!#GL01tO2S9jO3S9k!#>k'!#`1A9kQ6FQ9P!#`1T!#FP$!tB%mO2S9nQ1sQ9mQ9V!#`=+Q!#V\~!#V\<o!#`8G!#E+&b!#_x68qO3Q8s!#E@=c!#_D3xQ!#^c/dQ7wQ!#]K+Q!$M[%oQ1of:!#]>%1oQ!#]8'1o!#]2,9p!#;b~!#;bs!#D|-!#;b<!u]&Q1oO3!#;e~!#;e<qQ5L!#|x+!#\`+MO1S9rO2S9sO2S9tO2Q95Q1oQ9t!#\R%!$|M%oO2S9u!#S~&!{d$v!#O-$!s<+!t&/2:O2S9wO2S9xO2S9yO2Q9<Q9uQ9v!s+$yQ9=!s/$u!#\A%9uO2O3S9z!#\D=9>!tZ%Q5YQ9tQ9xQ!#[V^!#Zi'9CQ9sQ9w!#Z^_!#Z,'9EQ9rQ2:Q!#YuM9GQ4MQ2:!#^:&:O2!#Ye&{O<O6!{zm!#YJ$!w_$|!#YJ,wO2Q9y!#Y?0}!#Y?0!%0h49~!#Y?0!%0h2:0!}:h!$6$XQ88!}Q,S:!#FeG!#YV/:O1O3S:2!#8qC!{k&5r!#Fz~!#Fz;!#W?5S:3O8S:4!#8ZF9]Q1t!#W%$M!#8MGd!#8M0fQ7v!#8;-!'``'!$=n&!#8@%!#p9&1H!s3&!#8B,:5!#Or~!#Or4|Q8}!#vO~!#vOA:6Q!%CT%93O2S:7Q95!s5&!#lF&0Q1s!sH-8O2S:9!s@29O2S::O2S:;Q9<Q30Q:8!s+$:Q9=Q30Q30!#kt&0!#ktA9>!wx'!#4/$!v9$!#k>%Q!#fo%:<!wk~!wk%9JQ9LQ9MQ!#eX~!#eXBTQ88Q!#e++:=!#Le,!#d,E:>Q!#d,-8f!#c{$:?O2Q!#c^1:@!zC%p+042!#cY~!#cYNS:A!#DqMeO2Q4V!#cH>9\!#c=?f!#3T0gQ7uQ!#|w4g!sL1iQ7tQ!$Jg3Q6X!$Jf$8DQ8FQ!$,L~!$,L~!$,L2!#LZ05IO2S:BO3S:C!za+D!soA:C!$,eZ!#LZ$!tB%EO2S:FQ1sQ:E!$,q~!$,qN:G!#L_Oh!#L_Xi!#L_3s!#L_0jQ7r!#L_/!$rH$oQ1of5!#L_+9pQ!#HV'93!#H8+!#8D&!#H,+3O2S:H!#H,'9K!#Gd':H!s7%Q!#GNL!#7k,!#7h~!#7h@!#CiX!#C<H!#tO'S:I!#C+C!w$&XO2S:J!#C7~!#C7NO8S:K!#C4G\!}D$!#6m/!zz@j!zz4q!zz1lQ7p!#6J6Y!#6J~!#6J~!#6JM6O2S:LO3S:M!yX+N!#6JAM!#6Ja!tB$OO2S:PQ1sQ:O!#6J~!#6JOQ!#6JOk!#6JXl!zN4o!zN1mQ7n!#6J/Y!#\'+0Q:3O8!|6K6!#LDNm!tf32!$d8$Q8vg03ALS:R!sB%O2O6!s$Eg03AmS:S!t2/!$e;%SQ7~O3O4S:TeQ:Tg03C:S:UQ6z!tb,LQ8p!0&O$6!$f=-m!s84!$fa4!$g`4!$hB'!$i/'!$i\'d!sS4!$ji'!$k['!$l;'[!sS4S!vD'!$qa&!$qg%:V!s3/W!s1,X!s,%Yf0O4Q!v<+LQ8pQ:YO4S:ZeQ:Zg03DNS:[Q!$u~$!$u{%!0,O&L!0-b$:\O2S:]Q!0@&$m!sR9b!sR&^O2S:_Q1cO3S:`!sU52SO2S:a!0/Z$:b!sv<l!sv&cO2S:d!0>^,S:eQ5hO2S:fO2S:gO2p+05HQ:[Q:`Q:gp+05G!s4$bQ:fp+05F!s4$eQ5hp+05EQ1MO4!s$%S:h!tO,:]Q1OQ!$G<'O!$G<-:iQ7aQ7!$mO$]O1S:jO2S:kO2!$yh&!sj&_!sj&:iQ:j!sD4a!sD,7e!sD4d!sD-P!sD&5h!#pQ$O2S:leQ:leg03DiS:mQ:i!vp&WQ6P!$;a$F7S:nO2S:oQ!%P|$:nQ1LQ:kO!{z$!s=0bQ:j!s=6SQ7e!s=6lQ7PO4Q2YQ:o!$x~,:pO3S:qeQ:qQ:[Q!#S</!$YsS!s%~!s%&5P!$Z-C:rO1S:s!sNC!s$AS:tO1S:uO2S:vO2S:w!xU$!#f`'!yS$xQ1sQ1jQ!sM%yO2S:z!sM&3Y!vc$!--a,~O1S:{O2S:|O2S:}!sO'!$De0!sq%~O2S;0!|3%;1O2S;2O2Q:[Q30Q:v!$+:~!$+:<!$n7'3!$+5~!$+5:!uj~!uj4!$tm8!#Y<]=Q:=O7S;3!$`0I:!$nj+!x~$;4!#BP&;5!#~;GMS;6!$sr'f1Q:?O2S;7!$>A$!sy%8!#}N3MS;9f0Q30!xW~!xWEO4S;:Q:[Q:zQ;!{Z$:xQ:y!xn~!xn~!xn%!x[A^!$^,/Q8!y@$;!y@I!#l#$!$h?%:Q8]O3S;<!$+W'!y@I=!$z4/3gf0O!,s[$;>!#5D&df1!$i0$;?!#nt/!yO+@f0Q2}!+rt&47!#3%~!#3%~!#3%~!#3%A!#NQE!#e?'O7S;A!y9I;<Q6FQ!#3H'!y'KB!#3E-!#NP$!-_t$;CQ1sQ;?Q:u!xy9Df0!y^%!x|$O2S;E!y-~!y-FO4S;!#Do$}Q;1Q:[Q3YQ:|!#<4~!#<4<[!&0E'+03X!|5~!|5~!|5~!|5h!$T}%ZO!#z+,!#<gT{!se,!|BJG!|B4!tR$2!#<e%{!|>9Hf0Q3Y!y,~!y,IO4S;IQ:[Q;0Q5h!|4$=Q:~!|4~!|4>!$JV0_!|5~!|5~!|5~!|5E9RO7S;J!{^+!#DgLK!{+/9WO2S;LQ!#D]8Mf0Q3=!wr~!wrJO4S;N!#Uk,!#Ni-g03GES;O!#Uj%P!#Uj-;PQ7OO2S;Q!$ck$;QQ:!0n$+!#OR&;OQ;PQ7!v$$R!sO&R!sO>XO2S;S!sO&S!#3O$!sO8YO2S;!&>E%;T!sx'!#V-,;UeQ;Ueg03HOS;VQ;P!#V%%5VQ2@O2S;WQ6S!$5N%7OQ:uO4S;XQ2WQ!s@0W!s@&Y!s@4XQ:{O4S;Z!s@4Y!sZ&[Q2YQ;WO1S;\!#V3';]O2S;^eQ;^Q1MQ5heQ5heS;_g03I^S;`!w4&Q!w4-Q;\O2S;aeQ;aQ:[g03JmS;b!#]m%P!sX&R!wf0cQ6Sg03L;S;dQ2Og03MGS;eQ!%N\$1!,40$!0w#$;fO3S;gQ2[O4S;hO4S;iQ1mQ!t0-!su$Q!sp$Q;e!%NJ%1KQ5?O1S;jO3S;k!sf&lO4S;m!sfBbQ1]Q!tF%n!s^&oO4S;p!s^BZQ1tQ1KQ3cO1S;qO3S;r!sf&sO4S;t!sfB!%M\$rO3S;u!s^&vO4S;w!s^Bh!t~,x!s^&yO4S;z!s^Bk!s^,{!s^&|O4S;}!#WG%~O2S<0O2S<1O2S<2O2S<3!#WV$!#J^%^O2S<4!$Oh$Q1VQ;fO2!#s]$<!$4<1!#6a-!#6s$!#6g-!#6O$!#6m:!#6gG!$V:,!#6p5!%>4$!s+-!%>P&3Q8NO4f3!%>B+f!sU7!%>o$3O2S<6!sS0!s2:O4S<7!#84C!$fNX88!%9;&!wb$8!#VB&<9!$VXB!t$G!$=S-!0z=&O3S<!#R#'!%L]-S<;O8!%={w!u]-4vO2S<!#R\&Q8V!%?>[<9Q8a!#DcJ!tQ&!%BS'UO3S<=!w3+>O8O8S<?!$YkHi2X4__x!$=B$X!#=%$!s+$PS<@!z|38B!&Fd'f!}'$!132&<!%Oe%!#9h'!zP%Cf4!#:#$<Cf6O2!}S'Pf3!$ZX%!$Eh/<D!$Z89X!#>=$!s+$PS<Ef0Q35!#C:/,1SQ1Vf;p+03ap+045O!&BZ$!#wK~!#wK4<Fg03NSS<G!t`%UO2S<H!$kj+1!&;#$S<IO1S<J!$Ad+Q1PQ28!sF$VO2!$>~&!sf%K!%lo+S<Lg03O4S<M!sG-NQ5e!#>%+<K!#=v$<K!sE$!w&'S<Og03O[S<P!sa-QQ1s!td&2S<!$Ow$!s7$!sl%n!sl$o!sl/Sg03PBS<T!sl-UQ<I!uX'V!uX$!sT'Vg03PhS<W!sT-X!sT,<Kp,1S!sU,YQ1V!s>%!s+$G!%-[,LO2S<Z!vi-L!vi&[O1S<\Q!%4|0!vn'LQ1Q!sk3]O2Q6U!vs/^Q<M!sL3_!$,a%!s4%`Q1mQ8!vv$6U!s:$!v0,aQ<P!sd3b!sd$L!vv&c!vv'L!tG$Q1n!sl$!vv0dQ<T!sl3eQ<[!vH']!vv0fQ<W!sT3g!sT,6U!$c8+!sZ+hQ<]!sC'@Q!za'!sa$iQ!v`'!zK/LQ!1;S$!sK&jO2Q5M!vV/kQ!zF'!sG$lQ!vF%5`Q1sQ5M!vF2mQ!z9'!sT$nQ!v6/5M!v6%5M!v62oQ!z%'!s\$p!v1-j!v10qQ!y|'!sO$r!sO,5M!y|1sQ<j!s>%!s+$[Q5\!#N$Tb!%$d'<t!$So+59O2Q:J!#4v'!t>$u!$So/59!$So3<v!$So0XO2S<w!sk+!sI$x!#?T:!$j?'!$nh3!s%%WQ6:g03QNS<yg03R:S<z!#xH$RcS<{Q2@Q4NO2S<|Q!s?'SLS<}!s1%T5!vB$!,K+'<~Q!sZ&MO2S=0O3S=1!s_%!s?'LO2S=2g03TVS=3!sm%U?Q2!%42%=4!sO&2nO2O3S=5O3S=6O3O3g03UhS=7O2S=8!u0%Q=8!#Aj&O3O3S=9!#AqE4Q<6O4f4!#Aq5!sI,!s_72!#B,%4O2S=:!si1S=;O4O4S=<!#Aty6FQ!#@Z'S==!%1bB!#@4K11Q4{!x'$=>!t,+?Q8aO7O8S=@!#@AC!s=9!%&~V<!%&~3=!#g{I<8Q8{!#A&$g03VTS=B!sw':O3S=CQ=>O3S=D!#_$'S=E!uPD!%^df!u<$F!#`uAS!u:'EO3S=GQ!$wi-S=H!%^WS8O6S=I!tCA!t5&!$x/&S=J!$x2G!v2g9O6S=K!v2G8_Q8^O3S=L!v22M!v2T:O6S=!$=vA!t5&!v2,O!%aC]!%]y<;O6S=P!#g'K!$@F0;fO2O3Q88!$Fx,=QO8O8O8S=R!$|<OXi2Y4__x4!s4$Y!#IU-!s+$Qi2Z4__p!sF%Zi2[4__p5!s4$[i2\4__p6!s4$\!#9^A!#EY,f4O2f5!#=Y'=SQ<IQ!%5Z&S=T!#=,$f4!#Fs'f2O2S=Uf5O2S=V!#=?&!$~%%7!#Ts$f4!%_R$=W!$~3,8Q1nQ=W!$~3,!sY$:!#UN&df4!/2v$=X!s-&Y!sd-;!sd$Y!%`885!%`8%f=!#K~%Pf5!#VD+!#=w-!uN'Z!s;2!#L26Y!#L8-!s+$Q!s+$Z!s+$[!s+$\!%#_-3jO2S=!&y&'!s4$\Q8j!$5J$fN!#Gz$=]f!'$$%2spfOfSfTp+03cp+03gp+03kO?S=^!y;$!#M$|Ji2]2r!$F[$]i2^2q!s2%^i2_3H!&k,%_i2`3H!&kL%`i2a3H!&kk%ai2b3H!&l2%bi2c2H!tz%ci2d2r!s>%di2e2q!s2%ei2f2H!#ON$fi2g2H!{m%gi2h2H!|#%hi2i2H!%xT$ii2j2H!&jF$j!s+$0i2k1q!s1$ki2l2H!tr%li2m2H!tq%mi2n2H!tp%ni2o2H!tK%oi2p1!#Oj$p!#f~%!#R;%Q8oQ;cQ7QO2S=_!z-+!zP$=_!yZ,O2eg03W7S=`Q;cQ;gO2eQ2Op-0g03XBS=a!#^P&hO3S=bg03X_S=c!#^t,g03YiS=d!sO0eO4Q!sy%=eO2!&9b,101eQ;ieQ:[Q;mQ<3!$l%1!%Hb+!s9$;j!#^q&=f!$H%%K!$7x%=f!$7x~!$7xE5!#qW~!#qW~!uj$<tQ<uQ<vQ!#IL<!#qcg!$7eK!#9w1j!#9w3!#r%H!tw&;!#7Y&1!yZ,!#5l3M!$7_/!$',~!$',:!$ZG1!%Nk1=g!~27PO2S=h!#QY%!~2'h!u],O2e!}2&;k!~,+Q!~$,lO3S=iQ!}{0Q!}v,!sE$j!}v,j!}v6m!}v%pQ<!#if-PQ1QQ6W!#8]%k!%|g$=lO2S=m!tv'k!#i|,=n!#i|N!}xX5z!t_,o!tv&6WO2S=p!'%b+=k!#a;1=q!#j]N!#iA~!#I'%<Q9jO3S=r!#h52!#h0/!#eEJ!#Bt$!#Bf-S=s!u\3!xB'f2!$}S$2Q!#e6'!#dRI=t!#dR8=kf3p+03bp+046!#dR~!#dR9!}'%JS=uQ<G!y6,vQ!#d<&!s:$!#d;&=kO2Q5L!sN,w!#\m,=xQ<M!sA,y!#d4/=!'8b%=w!#d40=zQ<P!s[,{Q!#c{-!s[%n!s[$!#\s-=|Q<T!s[,}!#cG+=k!#\r-=~Q<W!sN+>0!sN-wQ6W!sN+>1Q=k!s=&2@Q<ZQ<^Q<_Q<aQ<bQ<dQ<eQ<fQ<gQ!#`C2iQ<kQ<lQ<mQ<nQ<oQ<pQ<qQ<rQ!#]lg!#:7E!#\W@Q<y!#[S%=0!#[\&}!s+$~Q=2O3S>2!#[s/2rO2S>3Q=5!#}~$Q=7O2S>!$_4$:Q>4!#[C-!#[@1!#ZS&!#[P6<6!#[D/!s21!#Zg$!#3?B!#Xg[!#WyJ=rQ8{Q!#WX->5!#TLp!#W=I<Q9OO3S>6!#T10>!%P'=!#VzB!sr&!#Sn'>8!#Sn`=K!sd-!#Rk&!#6pS!#R^5!s+$Z!{;<=SQ!#Qf&!#Q:$1tO2Q!#QZ>AO2S>9!#QZ2>9!#Pt5=XO2f:!#Pm'4!#Pm>!#PdX!#PX$9iQ3=Q=]fN!#8[,!#P7/O!#P2$!#8E$!#P/}!s+$]!s+$!#QC$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'>4$g!s+$!'=a$i!s+$!#O/%!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#Ne9bO2S>:!#Ne0>:!#Ne/!#CY&n!#CY6oO3S>;!#CY;!sE$<!#CY'><!#CY5p!#CY$tQ<1Q:[Q=p!tU&!#r?';q!#C>&>=!$=}~!$=}l>!$$YN!%TF'!$>0I>>!tg&!&PQ&!#K3$!#Ab$!#K04S>?!$C%4a!#PP~!#PP~!#PP~!#PP4J!#PPXq!#PPYS>@!#PS&LQ!#PS'q!#PS;S>A!$CX4c!#P[~!#P[HS>B!#3r6ZO2S>C!#IK&!#3r%C!uW,!#3r,r!#3r6sO3S>D!#3r;!sE$E!#3r+E!#3r5t!#3r$wQ<0!#PM+4WO2S>FQ1nQ4s!#3o%G!#3o~!#3ok!$bVQ!ze$;<!ze&4VO2O3S>H!zbRI!zb'!$bM'PQ;?!su%!zc8J!$bK09!#4&~!#4&~!#4&~!#4&4A!#4&N!xC,r!#4&[!$PW&;C!}R&;?!su$!#4';Lf0Q!$ac,;!#4#~!#4#JM!#4#6eO2S>N!z`&!#4#&N!uS,!#4#,u!#4#6vO3S>O!#4#;!sE$P!#4#+P!#4#5w!#4#$zQ;~!#]N3X!#S8%Q!#]N$>RO2S>S!tv'Q!#]N,>T!#R9&z!s],U!st&6X!'_,->!'bK2>V!#^+}!{X6!$H|N2!$H|$2!$-1/!s2+!#]{~Q!$$$$:BO3S>W!#]{?!#NuP<9Q8!&9&-!$E/$!#NqKMS>X!vh,!#Cm,5I!#^Q01mQ<Af3O!$DM,2!$DM5!#MR3MS>Y!#mk'Q>QfB!#^S$!#s3$!#^S~!#^S:>ZQ<G!{=,[!#^S,X!#^S+>Q!#^S%!sN'\!#^S,>]Q<M!sA,^!#^S/>\!#^S$>\!#^S0>_Q<P!s[,`!#^S/!s[%n!s[$!#^S->aQ<T!s[,b!#^'+>Q!#^S->cQ<W!sN,d!sN-\Q6X!sN,eQ>Q!s=&!#^S~!#^S~!#VD:!$9k+!$8LD!#\f~!#Z:$W!#\f3f!#YR+R!#YNoB012[!s+$!$+nB!#Y`35I!#Y`0!$&>lQ!$%@~!$%@$!s+$!#X7~!#X7UhO2S>g!#X71g!#X77x!#>B6yO3S>h!#>B;!sE$i!#>B+i!#>B5z!#>B$}!$qf%!#>B/Y!#3#%j!#>B%kO2S>l!tv'j!#>B-m!#tj~!#tj'!t_%!#?A&Y!#?A/j!#9R0!#ta~!#taU8Q:LO3S>n!#tay!uY3!#=3-6O2S>o!#taT!#t^8>j!#t^~!#t^M>pQ<G!zc,q!#=1,Y!#=1,j!#=1%!sN'r!#=1-sQ<M!sA,t!#=10r!#=1%r!#=11uQ<P!s[,v!#=10r!#=1%r!#=11wQ<T!s[,x!#<a,!$RR/>yQ<W!sN,z!sN-rQ6Y!sN,{Q>j!s=&!#=1~!#=1~!#=1~!#=1ln!#=11!#=-~!#=-Z6!#=-~!#=-~!#=-~!#=-]kO2S>|!#=-1|!#=-7{!#=-6|O3S>}!#=-;!sE$~!#=-+~!#=-5}e!%#r,!s$%g03ZFS?0!s{/!$}a$!s~$O2S?1Q;hQ2WQ?1Q;l!s/'o!s/'s!s/'v!s/'y!s/'|Q2YQ?1O1S?2O!%[b0?3O4S?4eQ?4Q6yQ6PQ6PQ:nQ2@O2S?5Q5VO2S?6Q?6Q6PQ!s7$p-0f0!sM+p-0f1g03[US?7!'T8%6SQ1=Q5V!%c%+!$}Q$X!$}Q,f1O2!&m]$f!&kf%q1si2r1kn200112U00012112q12ri2s1a!s?&s!s?'U12W!|b$sS?8Q6S!tm%Q6S!th%!$~B$O4!%d?+S?9!v1$6!sS7PQ1oO4Q4QO4S?:!sN=b!s{4;!sS=ZQ1tO4Q4MO4S?<!sN=eQ4V!tK+=!sN=h!tK4>!uH?5I!s{+?!sN=k!s{4@!s{@6!uH+A!yo$6O1S?BO3S?CO3S?DO3S?EO3S?FO3S?GO3S?HO3S?IO3S?Jg03\`S?K!yB&1^Q1PQ1dQ1QQ1dQ34!+:I,?L!#;p$?M!$pu$!s@-NQ1^!'M;'3F!u3+1S?Og03^1S?P!&<l%?!|K$Q!$G$~!$G$3!#E[2!#\H%!#;7'!#E2@GQ88Q6G!#D|&!#9{9Q1!+Nc+!v8+!&Ee~!&Ee;?RQ<HQ<LQ<NQ<OQ<QQ<SQ<UQ<VQ<XQ!$s+4!xF+S!#C]+?L!#C]+?M!#C]$!sN+T!#C],?UQ<M!sA,V!#C]/?!%5C%?T!#C]0?WQ<P!s[,X!#C]/!s[%n!s[$!#C]-?YQ<T!s[,Z!#C5+?M!#C]-?[Q<W!sN,\!sN-TQ?L!sN,]Q?M!s=&!#C]~!#C]S!#CQBQ!#@/-!s%&!$940!$nK&!$9=+=2!$9F2>3O3S?^!$92'!$94%!$9$+!#f5E6!s623!$lo%5O2S?_O4S?`!#fT3!snG4!sn&6O2S?aO4S?bO4S?cf6!sq,!#g=[!$m2D!$7EB!$m/'3>!#5U$d!$n<0?e!#F;/!#GSx!%[K%S!t_,4{O2S?fQ8EO3Q6GO3S?g!$le'Q!$l`+!u4%2!#7c'hO3S?iQ?dO3!#^S+?j!u6[!$q1l3?O2S?!&\d'?lQ=K!tk%m!v{~Q2@Q?f!vW-CQ?kO3S?n!v<-o!tOD!urV8[!ur$!#g#$8Q8^!wW+S?pQ=N!'#hD!t,@<=Q88Q!%4Y'!#yMF<=!y_$!#YS,=!z1'!tt$?hQ8:!z+&!yT,7S?q!$?J&!#NtTi2t4__x!$jd$ti2u4__x!$jd$u!#O85!#5l=5!$?D&sf6!#9w/!#O:,d!$hi$33!#@_-!#;B'f3O2S?rf7!#;8+!$kq/7O2S?sf:!t#4f7!sj,4O2S?tf8!sj-1!$jI,6!$jz$?uO2f<O2S?v!t-'Pf5!#aD$?wQ?w!#M4'?w!tx1?w!#C:$f6f5!u</!s$%!#QU1!s+5!#Qg<t!s+$u!#Qs4!$k%%sf!%3[%?x!v-&LO2S?yfL!2c<$!$A]$MfTfQfRfXfYp+041O!#@~$!#AJpJi2v2r!$hB$vi2w2q!s2%wi2x3H!+U`%xi2y3H!+V#%yi2z3H!+VF%zi2{3H!+Ve%{i2|3H!+W+%|!s+$!#S:~!#S:@:Q!#O-CS!%MY-?z!'IC8O2S?{eQ!s&'6yQ?6Q?8Q?:Q?I!$i@0!t?7!+4;'O!$iA&!#JQ&!s\$!'n#$Q4QQ91g03_TS?|!';t&1O2S?}!#If~!#Ifw!&oc$!{7$~!#IqNL!#Il~!#Il=@0!w%~!w%6!&?+V!'TIC!$A>&?~O3S@1Q88!&>LS8!#6:&0!wR$!&>?~!&>?MO:!$j?1@2!~7??z!$jK$@3Q!'9y,O2S@4eQ!s&'!}z,;Q?H!}G+!#sX%!%@,+UO2S@!#9@%@6!#U60B!#Tt,@7!sR&8Q@!#9?/S@9Q=l!#U6'?Og03a6S@:Q?QQ?R!%DX0!sh$;!#PX+!%DB2U!t'%!'N#/!sZ$<!#Pd,@=!%DB0!sG$>!#Pj/@<!#Pj$@<!#Pj0@?!%D?0!sa$@!#Pp/!sa%n!sa$!#Pp-@A!%D40!sa$B!#PN+@5!#Pv-@C!%D40!sT$D!sT-<!%D44@EQ@5!sC'@Q=vQ=xQ=yQ=zQ={Q=|Q=}Q=~Q>0Q!$ck2GQ!we+F!v{,@!#?M+Q@8!vu%!sN+G!vo/HQ<M!sA,I!vi1!'rj%@G!vi2JQ<P!s[,K!vc1G!vc&G!vc2LQ<T!s[,M!v/-8!v]0NQ<W!sN,O!sN-GQ@7!sN,PQ@8!s=&!#TU~!#TU~!#TU'!#Ta={!u0$MO2S@Q!%CX0QO2S@R!s:1!~{$S!#U&2<|O3S@TQ=5O3S@U!#U,/!%E_%bYS@V!s^4!s{$79O2S@WO3!t91OO2S@X!#VX+?^!s~&!$h{+5!sX07:O2S@Y!#W231!#W2+=3!s/$!%Eb'!#@4%2O3S@Z!#j-+!u1$!#W:-O3S@[!#W?=!s+04Q2@f!tZ$\f:!#W&,!s2-S@]f:!#V{1:Q?aO4S@^O4!'xf'!sB,!s64!t4$8O2S@_!#mQ$!#X29:!#X297O2S@`O4S@aO4f3!sb0?_!u/2!tL9!w~$bO4S@c!%ov%!#XhX!%E&V?~!%E&2@d!#WgI!#W-$aO2S@e!#WN2?~!sF'!x/$fO3Q?k!#WF-@g!#WF{!%?<9<O6S@h!uJHYO2S@i!#[[0@j!u-%k!#[^~!#[^1@eQ9O!#[S&@l!#[S<1!#>$'mO3S@nQ@iO3S@o!w6-p!#[V~!#[VH4~O2S@q!vp+r!saA@q!wH2s!u@%t!wH~!wH$!wB+jO3S@u!w=,?iQ@qO3S@v!vw-w!vw~!vwD?d!v<+x!{_;=O6S@y!t{%z!vZ~!vT&!#__/dO3S@{!vL-|!tOC!#4\@k!#4\/S@}!#`V~Q!#b$%!#`V,@~!w+;>O6SA0!#`qg!z'&h!%nZ$A1!#a#MA1!#a#@@m!#a#8A2O8SA3!#a++!$yX]t!#`z$i2}4__x7!s4$}i2~4__x!s`%~i304__x9pB0130i315__x10!s5$1!#a[P!s%/<[!%M?+A4!#`X%5!#H1&Lf:O2f6!#G|,A5!#bB%<Q1sf:!#Gd0A6!#bE27!'L9$!#bE55O2SA7f;O2SA8!#bH7;O2Q1sf;!#GU$A!'j4'SA:!$3h/9!,AN%!t$'6O2SA;f<O2SA<!t$8!sA$=fA!#cJ4;!sm,7O2SA>f=!#cJ-!sJ$<Q1oO3SA?!#cZ/;!%N}&DO!,JT'!tj$]O2SA!tw$!$y&$SAA!#c^'AA!v91!sN$!st$f9!#c^LSAB!sA;!s++!#cyH}!s+$~pB113!s\$31!#d9=Z!w`&CQ?yfFfLfSfZfE!$~q1MfTf[fK!#d>&f_f`p+01Yp+048O!#VB$!#dGr322r3pB2132i332q!s2%3i343H!,:#$34i353H!,:F$35i363H!,:e$36i373H!#c2$37i383H!,;K$3!#e%$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$!#dq~!#dqc?z!'N%8O2SADeQ!s&'!#Yb+<Q?G!#Yb+!#UU'3A!'M`%9rg03cE!#d+&rO2SAE!#d+~!#d+|2:O2SAF!#d+M2:!#d+~!#d+=AG!#d+~!#d+h9!#d+G9kQAF!$q8%!'XOQ9n!#6H%9m!wP$!'XC~!'XCHO:SAH!}5CZO2!'Fd-O2SAIeQ!s&'!}0,=Q?Fg03dgg03fI!}7'!2AR%!}H+3jQ3g!'Fg$Q91f0Q?}Q!#j:~!#j:j!#O;F:!%kt$AJQ88Q!$|f'!ylG>HQ?~!#C^-AJ!#En-!'&HKQ1df0!#zO$AK!#=5%0Q1i!'?P%SAL!#=e+!+46$!s1$K!#>N%!#kO-2sp!#kP~!#kP<i394FRfvpB2139SAM!z_C!'A~1O2SANeQ!s&'!z_,>Q?E!#kM,^Q?NQ>R!#jV,Q?P!#jQ&!$<OK>[Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ>dQ!$lb1?SQ?UQ?VQ?WQ?XQ?YQ?ZQ?[Q?\Q!$:J~!$:J~!$:J7!s%-!#aC9!#^_&!#`MB5Q@_O4SAO!#`F5@]f:Q!#_z/@^f:Q!#_I&SAP!#_LY!#^^P3>O2SAQ!#^^<1Q19!#di$Q=>!#^`-AR!#R:B!#\z~!#\z3AQ!$9O,ASQ8{Q!#\N-AT!t|D!#ZV~!#ZV+AQ!$}c$AU!tq$!#ZH,AV!tqD!#Xm~!vc'{Q!#X_-AW!#X__=>!#X_0AX!su+!#T|&SAY!#U#h!#Tw$!#To$!#Tg$!#T^bA5Q!#Sl7!$73/SAZQ!#S[+SA[Q!#S935IO2Q!#R},!#PQ~!#PQ:!#PG$?!#PG%>!$5V0[fD!#PB2_!#PB%SA\!wI$!#PEqpB213!#Ow$!#P2%!s+$5!s+$!xi$3!xi$!#On~!#On~!#On6h!#On9]eQ!s&'!#>'+?Q?D!$4s2!'Pj%91Q?|!#EN~!#ENn!'WFB!#5l$:C!#Dn+!$0_Q:F!#D?%:E!$0`~!$0`TSA^!y$<@3!'O1-O2SA_eQ!s&'!xs,@Q?C!#Cx3k!#CxbqQ>sQ>tQ>uQ>vQ>wQ>xQ>yQ>zQ!$sQ1!#Cx~!#Cx~!#Cxh!#B`D!#A9f!#@#~!#@#SLO3SA`!#@#1!#=H+!#=?~!#=?e!#<i76!#<i~!#<iBQ!#<'~!#<'~!#<'~!#<'Xk!#<'9aeQ!s&'!#66+AQ?B!#<'4Y!#dn$Q?|QAEQ!#`a~!#`aj!']#B!#<'%M!#`a'!#<'SP!#<'&O!#`a$!#<'~!#<'Pb!#<'?6!#`^/ceQ!s&':R!xs%!'ZI6g03gQSAd!s}&?z!$tg%?9Q?JO3SAeO3SAfeQAfQ5XQ6;!$t\$AgQAeO2SAhQ1HQAgg03h]SAiQ1}g03ijSAj!zR$!s%j7YO1SAkO1SAlO1!s$OSAmQ6JQ2WQ2OQ2[!s/E!sSKYQ2O!'Sj,An!$;J+SAoQ2WQ1?Q:nO1Q6^Q:n!+uw,Ap!sD6ZO2SAq!s?/!sM1!s[8PO2SAr!s[K!s45Y!s4'O1SAs!u7,!u?,tg03kDSAuQ2HQ:pQ;]Q3GQ2@Q6~O2Q?3O5SAvO7SAwQ!y@%xdQAxg03lVSAyp,2fxQ1}QAjQAmQAoQAt!sl&?3p+05UQ6~Q70!$XY$Q!2M_&5SQ2Jg03mgSAzQ7RQ2KO1SA{Q2W!um$8!#Cq$!s4,!$zY'A|!s<'e!sE,4LO1SA}!s7-MO1SA~!s7-NO1SB0!s7-OO1SB!t1-4PO1SB2!s7&:k!s@'P!s/'RQ1TO1SB3!s7-o!ts,!s418Q7<!s40=!s40>!s40?!s40@!s40A!s4+:j!s=-C!sK0D!s40E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40NO1Q2Y!z2%3!s$GSB4O3SB5!sF=6Q2Yg03o6SB7O1QA!wb$;WQ!'03'!'/z'!'/i';[Q!'/r12!-OK&:t!y_$B8!'_E$!sJ0!#K%%!sB8r!s=84L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=86!tA979!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9!yl97!xQ:!yl&!'8&+!s$[SB9!s1'!t3$dQ;g!s/'k!s/'n!s/'r!s/'u!s/'x!s/'{Q2YQ;d!'p63B:Q2Y!%<`%;dO2O1SB;!sR'Q!%<{$?6Q:nO2SB<Q6S!s4%Q?A!,Yu+Q2WQ!sB0@!sB>?!sB>>!sB>=!,]u$B=!s@4<!s\>;!sB>:Q7Z!s=69!sY/YQB<!vR'SB>!s/'?!s,%@O3O9SBAQ:Y!#CS%5XQ6Pg040BSBBQ6;!'tI$2SBCQ6SQ!s9,Q!s[$O4SBDO2Q1HQBCg041QSBE!#=S+6J!#=V%Av!wk$zO1O8QBDO3dQ6Kg042XSBFQ16f0O1Q16f1O1Q1!'pE$6f2O1f1f0!,9I+436SBGf3f2O2Q!s/$!$VJ$B!1YX%!#Qg%BG!2Qt$!s/%!+BU$!sx%3O1!sA$!#h3&BIQBH!sB&4O1!t$$!sB&g043`!5;^%3f0n20!%D=&12!s-%0i3:2b2pB013:i3;2b1!s2$;pB012WSBJQ!uR4BIpB113:!s+$;pB1!sO$Kf0Q1<Q2IQ1OQ2HO1SB!,,#&2H!v|%!uM$!sK%!uO$Q1<QBLO2O3dO!$tp$pSBMf6f5f4f3f2Q8wQAgQAe!s+$!#Hx&!$sO$V!$sO-BNf0O3i3<1l!u4$<f1QAwf0O6ON!,qk-g044DSBOQBNg045OSBPQBAO1SBQ!wi%mQ!5$k&Q!5$f$46YSBRg047gQ:pg0495O2SBSQBQ!$[4$[O3SBTQ!,q?1Xf!z,$UO3SBV!#VK,0!tS%:>SBW!%H=%TQBNQBAO4!,sX:V!#DJ%T!,sX$BX!,sX,!'w8$!uD$;HSBY!uD&ZO2O1g04<PSB[QBN!se$g04=]SB\!sJ&]O!1dg&!$%c&!,r{$!,u;/B!'Jy&W!w50^Q!vO0!uv5Y!uv%_O3SB`!uv2Q!uq+UQB^!uq@!0AV%5!0A?$SBa!uq5^Q!ud%QB[QB^!s|&!uR9!,weF!2al%5!2aU$SBb!,we3!2ao&SBc!~D'!,we&!#G/$dO3SBeQ!,wM=Z!v<%f!}]'!v9%O2SBg!wP/f0!wL3Y!wL0h!wLC!4_<%SBi!wI<WQBh!wI@Y!v/&!4a~$SBj!wI5h!wI/h!s|&!wI3!u>0Z!u>0kQBQf1!u>51I!#5s$SBl!uG&\!s5%mO3SBn!uJ<XQBk!uJ@Z!uJ&X!uJ&o!uJ+1!uJ'k!uJ/k!s|&!uJ1!yeG!3Gq%5!3GZ$SBp!ye4!3Gt&SBq!u;$!yO@!3FG7SBr!yL2!w-+\!'QY-BQf3!w'86!vt%s!t3&!2]`%SBt!w$<[!t-&]!x60u!w;@!2a$%5!2`i$SBv!v%+4!w;'u!w;/u!sS%!w;3!u557!u5%w!u5&`!s5%xO3SBy!u8<\!u8&^!u80z!u8@^!u8&\!u8&{!u8+5!u8'z!u8/z!sS%!u80!yKG!3Jw%5!3J`$SB|!yK4!3Jz&SB}!yKEb!v/%~!yN4C0!yN,SC!yQ%!vz29!sb$C2QB~O3SC3!vn<_!vn&a!vn/C4!vn@!2Yf%5!2YO$SC!-4~+8!vn&C4!vn-C4!sS%!vn1!tS/!'Z8&b!tS06!tS@b!tS&`!tS&7!tS+9!tS'6!tS/6!sS%!tS-!xAG!3Ls%5!3Ls8!s=&O4SC8!x>E!3KF7SC9!~c3!v4'b!v4&d!~k0!v1>!2QR%5!2Q;$SC:!t~+<Q!+99-e!w,0;!vD/;!sf%!vD0!t;9f!t;&d!t;&<!t;+=Q1O!#^?$C=!sH,O4SC>!+QX&SC?!s~0!sd3!ty+f!ty0@QA{!ty+@!t&&YQB7O1!t~D!-ZO%5!-ZO1>Q!ts%!-ZO&SC!'Qf%ef0O1QC>QBJQ!#GJ'LQC=!#GB&K!#GB2L!#GB'C=!#GB0CB!}P'J!sP$K!5Vi&<!sm$dO3QC=O3SCCQ8wQ1=QC=!yP$!u@9!2Jl%5!2JU$SCD!uC+@f0!s?,O4i3=1bpB013=f1Q2Lf0O6SCE!s~;!3R$%5!3R$1?!{R&!3R$&SCFg04>fSCG!|MDj!sy&h!|M9h!sy+H!|MEl!|M9I!|M,f@Q:[!yn1!v:-!tB&!v;'SCJQ!#D5'1If@Q2MO2SCKQBdO3SCL!sD3SO2SCM!+DO$CN!tr1^!tr&!2M-5SCOO2SCP!~:$:[QCLQCPg04?@SCQ!xZ$K!{X0i!{X-g04?^SCRQB6!tl$!{b%df<Q2MO1SCSQ5XQ1=QBdO2SCTO6QCL!yX&Bd!u0$HQ1=f0!uI$!xw%QCTQ1IfA!ud&U!y&%Vi3>1ApB213>!ts$NQCO!sp&!uP%i!uw$!sz/1k!sz'SCWp+05`QCMf8Q2!+mX$OQ2VQ2SQ2Z!#Dv$SCXO6!vT%f:f1g04@hf1Q2ZQ2ZQ6Kf0O5O2i3?2Hr!s|$?!xB$0SCYO4SCZ!$G7$i3@3Hms!tw$!#tP$pi3A4__rc!s:$A!sa$@i3B4Hinv!s4$B!,XK$n211100001012!#SS%!t1$pi3C3Hf!tD%C!sSED2HR!sR$D!sRC!zT&!sL&0!sL-122000i3E1e!u-$Ei3F5Hacc!uQ%Fi3G4Hac!uK%Gi3H4Hsok!s4$Hi3I3Hfb!s3$Ii3J3Hv!s3%Ji3K5Hpin!sk%Ki3L4Hsc!$e:$Li3M4Hsc!$e;$Mi3N3C48!s3$!#Sp/Q!-Es<Q6JO!-Et<!-E@0ei3O2Hw!vF$!%Hf$2gQ6wO1g04B9SC[!-EA,!#}W~!#}W1p!&I,BO!&Ha-SC\!$2[B9`!$1MC!$x&a!$N@%eO2!$YB-Q8RO7SC]!tLZ!,ZcR0Q1YO1!$yX+C^O7SC_!tL,!$bk9^!t5G!,&>'SC`O7SCa!$3cQM!xD,!$s5$0Q1oO3!$vd+CbQ1mQ8gf3O2SCcQ1mQ<AQ1sf2Q1!'{N+s!'ha%Q1sf3!/>p%SCd!#7r'!s+/!&K+1f0Q3`!,C6$!{=%\O1fCp+03Sp+05RO!u7%!$&\~!$&\42!'d7+5Lg04CSSCeQ1t!}0,!&$K%!vL$O1!+^:%!+^T,!#:/$MQ!-NBY!sL%!t;$JO!-NR3O3Q70O3!#Cc+fO3SCgQ!-KM&!+\S,!+\e'!+\w'!+]1'!-I-4!+]g'!+]y'!+^3'!-Ga4!+^i4!-Fp@8QAkO1SChO4SC!su+!-I`$UQCh!-G:,Cj!#hC'3SCkO3SClO3SCmO3SCnO3SCoO3SCpO3SCqO3SCrO3SCsO3SCtO3SCuO3SCvO3SCwO3SCxO3SCyO3SCzO3SC{Q!-G+=!+kx$!#6U-!,R'j!&aNF5]Q!y~/^O1O2SC|!&C^$C}!%IE%C|O2Q<w!s4&5L!sZ0`!sZ%~!sZ%D0O2SD1!}9/SD2!$6V/8dQ!--f&!--Z4Qp+03Y!,MM~!,MM@i3P!--T&!#<_$Pi3Q!s8'!${-$Qi3!-/2&3!#=8$!&?{&D3Q!-%tI!#Dq+N!}hfK!}hED4!-&q9!,hS7D4!-&b/D5O!+kQ8Cf!-&\/CgQ7VQCz!-&\/Cf!$3c,D6QD6O3eSD7!sn3VO4eSD8!sq-[QCyQ!,k'KD4!$3x$D9Q!,k'CD!,dG$SD:!,-l;Cf!,k'/CgQ7]QCxQ!,e91Cf!$t]$D6!,e93Cf!,e9/CgQ7`QCw!,e9-Cf!,e9$!v2$!sb3`!sb1cQCv!,e9B9eQ!,^Xy!#3SFC}Q!~I29gQ!,Y-&!,Xu9=!~N~!~NGp!~B$!s+$Qp!~&-Q!,ScMD4!,Sc>!|K@c!|K4uQ!{j0dQCtQ!,CaHD:!,Ca4!tK@d!tK1fQCsQ!,8]KD4!,8]FD9!|o@f!tP1gQCrQ!~x5g!sL1iQCq!,8]CD3Q!,34MD4!,34>!vc@i!x04p!x01jQCoQ!,+]HD9!,+]4!tK@j!tK4n!tK1lQCm!,+]CD3Q!,#4MD4!,#4>!t}@l!t}4l!t}0CiQCk!,#45!#Em'!s0+f@!,6f&!#F1+!,\N'!#;Z&!,K9+!$PF~!$PF3!,K6%!tV&]O1!$NN~!$NN:Q5L!v:-!,[/'!s8-!,[60!s?'O2SD;Q1s!sc2SD<!#N8$!sC4xO2SD=O2Q9<QD;QD!s+%=Q9=!s/$;!,KZ%D;O!,KZB!xV7!-4[&!tm,!,[O&!,Xvp9|Q9}Q9~Q!,WjJ!'%wV!#T2D8;QC`O7SD>!#SYB!v4$!'f_$sf0Q1{O2SD?!wj%!-08'!#Ru$D@!#Ri-!zW+_O1p+05UO!-0'~!-0'N!#5wI!,2F2!#Cb5ChO2!#9n>C!#7[0!#Od+f1!#Cc2Ch!#Cc;CjO4eQ!,3/$Cg!,3/H!,/l+!si$!#QJ%SQC{O3O4SDAeQDAQ!,2}3D4!,2}'C!#Re&CiQ!,0o%DB!,0o2D4QDBO4SDCeQDCQ!,,x?!#KEdL!#KEEDQ!,-g=DD!,-g>DD!,-g>DD!,-g7DEeQDEeQ:mQDD!u_%:pO3SDFeQD!+kR$wQ1mQ!,%e$!,%B$;!&5]$!#5j0M!#5j$G!#5M+M!&Mf$:rO1SDHO2SDIO2SDJ!+QB$DKO2SDLO2SDMO2Q!+y@'DMQ!+lr'DLQ!+cp'DKQ;NQ:[Q!sg$!s/$GQDI!#:P~!#:P4!'qF%!uY+`O1Q1{O2!s5,p+05VO!+d4~!+d4~!+d4~!+d4@C^!+liVDH!+liQ!u0&1mf1Q!#8U$sf1!sm$!#d53Mf0!{G0`!%Xl$!xW~!xWIO4!&cz/!}A0!+dk,!#4]dM!#4]EN!+em$DO!vi$QDO!+eD9DN!+em$DP!sO&P!sO>XO2SD!+fg%DQ!+em9DN!+em$D!+fg%DR!sx=AkO2SD!+fg%DS!yM%!+f>-O2SDTeQDTeQ;VQDNQ!$T'$!$\jOAkQDHO4SDU!$TR/SDVO2SDWeQDWQ;_Q!+eH,!wieN!wiD!+fJ$DXeQDXQ:[Q!+fE5!tUeO!y@FYQ;hO4SDZQ!+cI0DYQ;lO4SD[!s?6oO4SD\!s?6sO4SD]!s?6vO4SD^!s?6yO4SD_!s?6|O4SD`!#:3%aO2SDbO2SDcO2SDdO2SDe!+dO$<4Q<5Q<F!&`1P!#g$-V!#n\'SDf!#Aw+9XQ1oO3SDgO1SDh!s<&!s_/W!#<J$iQ!%g<$9XQ1QQDi!&pt%Q5L!s3,!$SO'DjQ<M!s>'SDkQ:J!{},!#hi1!2|3$Dl!sR&m!|7&m!sz&!sx'nQ<PQ!sL+oQ1s!u2&2SDp!t'$!s7$!t'2Y!t'%q!s]&!&~9%D!&~91DsQ<TQ!sL+tQD!+WW'Q!su0!2zw$Du!#rD+!sh'vQ<WQ!s?&SDw!sh,!t_2[!sh%x!sh%Dx!sh,y!vv$!s?%SDz!sb6\!x1-{Q2!'#:~!'#:~!'#:'!%,Z<!&5;0!&4t+!&4$&@SO3SD!&c5,=5O3SD}O!'t|'D~!sl&D~Q!&2f-E0Q!&c#D2Q?bO4!&am-!+QA3!&bZ&?`!sM/SE!s'$2O4SE3!%P7Y:I!#Q7B=?Q=IO7O8SE4!$$=B!&^2~C!wT$8Q8{Q!&]|-E!'vOC!&389AXO6SE6!sdZ!%S\E17O2SE7!&4%2E!&eKD!'xPPNQ!+P+>=PQ!+O<$SE9!tGq@hQ!+NA>@yQ!+MQ$SE:!$-eZ`QA0O7SE;!$0tv!&,s$E7!$-<&E<!&%m:?O6SE=!'z=7O8O8SE>!%;Vi!'1~Ai3S4__p7pB013Si3T4__p!t+$3T!#5GM!#;e,f5O2SE?f7!#:<'E!+Nf&?sf!%~?+EA!%}H+6Q1PQ?rf8O2SEBO!%}A07!$121EC!s?&5!s?3D!'|G%!4~i%f8!+N{$EEQ!'05&mf>Q1nQEE!+N{2!+EY%Q1df8!%gN$EF!s-&G!sd-A!sd$G!+N{89!%~|&C!s?+1of9O2SEHf!4a$&Pf9!'}HG!$$g+EI!sA8!&cFU!s+$!'6;/pB113S!s+$TSEJ!#TL,6;!#TL%SEKQ3`Q=[Q!+Oi-U!%~u$EL!+Ov$9XO2SEMfU!+Ox,!sn,fVfSfZf[fafbp+03jp+03np+042p+061OGSE!#N^$!#Or|!'7k$!%@A~!%@Aj!'8=3DY!+O=$EOQ!'8=/EO!'8=3DY!+O8-Q=b!'8/-DYQ!+Ne&!s1%!'7y3DZeQ:[QD[QDeQ!+Eb4DY!$%3$EPQ!+Eb/EP!+Eb3DY!+Eb0i!tW3j!tW,!+EF5D[!tW%\QDdQ:[Q=mQ=nQ=u!&V9MDfQDjQDkQDnQDoQDsQDtQDvQDwQDyQ!#Ev$!#E\~!#E\~!#E\/Q!#EVD!&S83@XO3SEQQ!+oh$!#EH$ER!s^&ER!#EH0S!#EHG!#E52?aO4SET!#E]9!s+/=:!sI0!s21!#Eg$UO!&OCC!#Dy~!#DyI!+<J$!#Dy/!%kBC!#D]D!#Cdu!+<S?PQ!+;~$SEW!#BC\@hO7SEX!sgZE<Q@y!#AS;!#AN~!#AN&!|uHE@Q!#@T,Q1Pf6!&?m$!#@R,ECQ!#?~6AO2SEY!#?~3!+g=6EFO2SEZf@!#?<-8O2SE[fB!#?<'8!#?<P!#?3vSE\f0Q!#>m$!+><$ELQ!#>S$!&>N0!#>X<V!#>S,!#=`$!#>P~!#>P~!#>P~QDY!+?$$E]!#>P1]!#>P7!+?$,!+>r0DYQ!+>d&!s1%!#<w4\!#<w$]QDcQ!+3e4DY!$@1$E^!+3e0E^!+3e3DY!+3e/!+3W0DYQ!+3I&!s1%!tW5]!tW%^QDbQ!+$=4DY!+$=$E_!+$=0E_!+$=3DY!+$=/!+$/0DYQ!+#y&!s1%!tW5^!tW%_QDaQ:[Q>SQ>TQ>Z!&-pM!#@%~!#@%~!#@%S!#68<!#]\+!#\VD!#=p~!#=pI!'uT$!#=p,!s]+!#TW~!#TW-pB013Sp!#TGR!#:A65I!#:A1!#Po~!#Po,Q!#OK~!#OK~!#OK~!#OK-hO2SE`!#7y1`!#7y7!'vj,!'v\0DYQ!'vN&!s1%!#4o4_!#4o$`!$+8%>lQ>mQ>p!%wgM!#4o~!#4o~!#4o~!#4o~!#4oen!#4o~!#4o~!#4o66!#4o~!#4o~!#4o~!#4o~!#4oIkO2SEa!#4o1a!#4o7!'nS,!'nE0DYQ!'n7&!s1%!#4o4`!'n74Q!'n2,DYQ?3O4SEbeQEbQ!%we%!'li?!'D\DX!$'peU!$'pCf!'mf1!'m\6!'mW=Ec!%sz$!&1R2!'h4,!&1RX!&1$MGQ!$k`%Q!$&l7_O1O2SEdQ!$&l-Ed!y5&Q5L!s3,!~>+<M!s;'!#n#%D1Q1sQD0!sO&!sM'PQ!$lO%Q!$&0=!3op$Ee!#i&%f!zg%Ef!$&0/Q<TQ!sI&!$&&;b!so%g!sL%!$&&+Q<WQ!s<'!$%|:c!sb%h!sL%Eh!#oY+QQ!s<'!s\5d!$%v'Q!#<I~!#<I~!#<I%Q!#874!s%&!$%p9!#cI'@XQ!'7H1!#c1&SEi!#c/E8!$%Q$!#c628!s64!'4F&SEj!'4I93!s625Q@`O4SEkO4f8!#cK+O4!$&#{?lQ=NO7SElO8SE!#?&[!'fXDPQ!'+t%En!#@7~2@Q!'eR$!&Q6-Eo!uN|@xQ@h!t3%p!uN~!uN$f!&Qy2Eq!tAC!$+W9@}O6SEr!sdZ!$,=F4O2SEs!$,=3!&>/D!ze:pQ@yO7SEu!sgZ!$&SFs!$&S'vQ!',#/!'e'-!#gek!&>e,!#Fw=!#5KI!$%t-6O2SEw!$%^+!'&H%;Q1sf9!'&H/!#G;+AZQ1PQ?tf:O!'eF8:O2SExf>!sa4f9!&Uz,!s9&:!$&52y!s?&8!s?1!$%2/:!$%2&B!#ht$Ex!'%:,A@QA@!#D?'A@!'$~9:!'$~N!s+D!&AeS!#J$<SEz!$%P-C!$Vv&!'%8$!+W}$SE{!w3&!s3$|!#io$\!$%F4CO1fVf]!#in+fifjp+04:p+069!'%Dw!#K%3!&C+~!&C+~!&C+V!#I6$S!#I6eP!$N$DE}!'gn;E~eQ!s&'!#KZ$Ec!'gn%!']l@E}!$&U$F0Q!']l0F1eQ!s&'!sx,!']l0@6Q!'\u2Q!'\p'@;Q@=Q@>Q@?Q@@Q@AQ@BQ@CQ@DQ!'Yi[@FQ@HQ@IQ@JQ@KQ@LQ@MQ@NQ@OQ!'W:2!$N_0e!$IT+F!#J[9fO1O2SF3!#J[/F3!#J[,!s3+!$Jv'F4Q<M!s>'SF5!$NI>g!t-%6!sR&7O2Q1sQF7!#K-/SF8Q<PQ!sL+9!#K4>h!sx%:!sR&;!#5\$F;!$N>0F<Q<TQ!sL+=!#K:;i!su%>!#K:2SF?Q<WQ!s?&SF@!#K@;j!sh%A!sh%FA!sh,B!vk$!s?%SFC!sb6k!wh-DQ!#KI~!#KI~!#KIC!s%/!'\\67;O2SFE!#KW&!'ZP&@W!$043RO3!+2G4!sy$!'\;;!03J$!sx&Q!#Lu+>!+F2%!'\,<>O2!#ML2!$P0-@ZO3SFF!t[0!'[j1FG!#MW=!s+04Q2@f!u}$Hf<!$0~,!s2-SFIf<!#M81<!#M8$FJ!#N@54!sR5bO4SFKO!'[c<<QAOO4SFL!'[G1!tt/<O2SFM!$2t/!u$1!tE4\O4SFNO4O4SFO!#N|[!&{6J!'Zc>1Q4vO!&{'$!'Ze0FP!#KuY!#PbD@x!$LP$FQO8SFR!#N:{E!-\RA@f!'W,/!um%S!#Nd~2@Q!'[3-@nQ@fO3SFT!w>-U!v-|!#LRE@i!tX&Q!'^T%FV!v-~!v-$!'Y|1iO3SFW!v--X!v-|@r!$RZ:@O6SFY!tN%Z!uw~!uw$!'YO0@qO3SF[!uw-\!tOC!'gDWd!#T&2F]!t6w!#3m%~O2SF^!tA4_!tAC!'[M[!'Zm<AO6O7SF!%cJw!|S%F^!|S'!tQ:BO6SF!-K]-A2O8O8SFb!#VF4O!&n1yi3U5__x1!&A8$Ui3V!s5$2!s5$!0Fj$!#Vtc!s%/!'ZT'6Q!'ZT'<O2!+<o-SFc!#Ga%EH!#VH+SFd!#WH%@Q1sf=!'Zj0Fe!',|29!'Zj5A;f>O2SFf!#Wb7>O2Q1sf>!t$2g!#xb/;!'Z]'A>f?O2SFh!ss8!sA$ifE!#XW4=!uo'Uf8O2f@O!'ZP2?!#XL1A?!#XX,!sH$@!sH%!#Xe-?!#Xe&J!#X[$FifL!#Xe'1Pf=!'Zl$FjQ1Pf>!s3&k!#Xy'Fk!vH1!sN$!s~$!-'g$!#XyZSFl!sSJ!&s{_3U!s+$Vp!#YT@Fm!#YT-J!$[~&Fn!#YW%c!#YW$FoQ!#YM$HfUf\fcfNfG!$DF7J!#YX%dfM!#Y\,hfifpfqp+01bp+04Ap+06@O!#}h~B212Ji3W2r!#YY$Wi3X2q!s2%Xi3Y3H!%_e%Yi3Z3H!#3?$3Zi3[3H!#3R$3[i3\3H!0}g$3\i3]3H!1oZ$3]p!#Zf~!#Zf~!#ZfYE}!'\a;FpeQ!s&'!#XW+<Q?GQ!'SN@E}!'SN6FqeQ!s&'!su,=Q?FQ!'Ld@E}!'Ld6FreQ!s&'!su,!'Ld~!'LdoF2QF4QF5QF8QF9QF<QF=QF?QF@QFBQ!#V#$!#Ue~!#Ue~!#UeQ!#S#?!#RN,!s7&M!#Rz:!#R]E6!#R]%s!#R]/!#RH,FJf<Q!#Q]$O4SFt!#Q]~!'Gi'!#Q]73cO!'M]4F!#rJC!#PjD!#OU~!uK%SQ8{Q!#OG/v!tcD!#N2~!tc$U!tc$!#M|+!t`D!#Ls~!xj,!#Le,!t`D!#KtC!#J{D!'Mi,!#HH-SFw!#HK~!'7V&3Up!#H9yFcQFdQ!#G@7!+^K0!#G6+SFxQ!#Fo35IO2Q!#Fe,!#CY~!#CYRf0Q!#CD$!#C:'A!#C:'@!#ug2!#C5+F!#C58h!#C5-SF!#@E$!#uw~B213W!s+$X!s+$Y!s+$Z!s+$[!s+$\p!#Ba~!#Ba~!#Bac!'OT9FzeQ!s&'!#@s+?Q?DQ!'JN=F0!'JN1F{eQ!s&'!sm,!'JN~!'JNo!#Ab~!#Ab~!#Ab~1Q!#@'D!#>l~!#>l+!#=s~!#=sJ`!#=s:!#:v~!#:v~!#:v3!#:K76!#:K~!#:K`Q!#9H~!#9H~!#9H~!#9H~!#9H2!'Lq9F|eQ!s&'!#8Y+AQ?BQ!'Gk=F0!'Gk1F}eQ!s&'!'Gk$Ec!%o,6!&}l+E}!'A>$F~eQF~Q!'GE&QAi!'&h/2!'Eeo6JQ!'Ee,SG0!$3$+!s7%1Q!'D5<!'EJK!'E?Z!'F&$ChO2SG2Q!'E=$SG3!tr34Q!'E;'DV!'E;%!$6/^Q!$6/6!'F2%O7!wl%G5dQG5Q!'F#3G1QG4!tX&!'F#&!tZ_R!tZ7SG6!'Fy9QAzQ!'Fl9!'F_4!'FW'!'FO'!'FG'!'F?'!'F7ASO1SG7!s7&ChQ!'BL=G8Q!&h1%QAlQ!%d[LDUQ!'93+O3QB:Q!'8$0!'7u1ChO4Q!'5%%G9QDB!|n&5XQ!'4l3!sF$O4SG:O!'4l%Q!'4g1!x>%!yv5G6!'L3&G!t[$!'5'%G:!'5'$Q!'1<L!$=wdS!$=wDG<!&1#&!'29$i!u[6G;O7!'2P4QBOQG<QBPQG9O1SG=!'2F7QBRQBSQG=!$1T$[O3SG>Q!'1p3!&qJ+TQG<QG9!&m}1!'1Q5G<QBY!tJ&?O2!&nr$G<!sj%B\!s@&@!'1BQ!w;eT!w;FAQ!vM0G>Q!'2&?GA!v06!'1h4GAQ!v$-A!sb&@!'1hD!'0~5!}v$BO3SGCQ!'0JD!vTeV!vTFD!vT5!'15>GD!vT6!'0s4GD!vT/D!sb&@!'0s@!ugeW!ugFEQG=!'1u,G>Q!'1R?GE!ug6!'184GE!ug/E!sb&@!'18<!'0N$GCQ!'/u>!v0eY!v0DQG=!'0w,G>Q!'0WG!theZ!wrFF!wB6!'1?4GF!wB/F!tw%!wB3!uU,!'0tF!uUe[!uUFG!uU6!'1\4GG!uU/G!tw%!uU0!yo1}!yo&!'0>-!'0;&G>Q!'/|G!uve^!uvFH!uv5!'0d5GH!uv/H!tw%!uv11!'0d7!u;e_!u;FI!u;6!'1L4GI!u;/!'1y%!u;-!x10!'0e$GCQ!'04-SGJ!'07:!u_ea!#3,E!u\4!'0w<!t_eb!w@FK!vq/Kp+05c!vq0!'0|L!t~ec!t~FL!'1~,GLp!'1~8!'1?3CBQCCQCEQCFQ!'-:-!',S$GCQ!'+z4!'+R-CKQ!#?Y$MQ!''T+!s3$Q!''O9!v'ef!ydECRQG8!'+L+GBQ!'+E'GBO2SGNO6QGM!''S%GBQ!''I,GB!#H'%=QGNQ!'+;%GOpB213>Q!'&S&!s5$!'&L%!s2$!'&D%!s+$B!'%;F!'&5D!sL$!'&/c!tl$E!s+$F!s+$G!s+$H!s+$I!s+$!#\L$K!s+$L!s+$Mi3^4Hsxw!s4$^!'%CJ!6}e$!'%CH!uT$Of0O1n10213=12001021113E1112!#^+$!#^z$0Q!'?>EI!#SC%G!'5o8G!{k'!u49Q!''T'2RQ6r!$;7$!2JTTK!'6P6!uo0i3_3C4!w^%_i3`2H!xX%`!'+A'pO!&yo3E!|O&G!|Oa!2P_+!#3TAPO3SGQ!&yo~!&yo4!2BR,ChO4SGRQCkO3SGSO3SGTO3SGUO3SGVO3SGWO3SGXO3SGYO3SGZO3SG[O3SG\O3SG]O3SG^!&_x+E!vI$!&x^+V!&In~!&In;!/<6'3jO!&D$~!&D$9SG_!&{Jz!u|H!&z->Hp+03P!1HU~!1HUFSG`!&yPCFQ!$r61H!}IfE!}IFa!&yPNGa!&yP/GbO!&ZD6EQGP!&yP/GQQ7VQG]!&yP/GP!&yP,GcQGcO3eSGd!sn3VO4eSG!sq/[QG\Q!1}%JG!1}%4!1|i4!&i++!~1%!1|d79!1|d28zQ90Q94Q!1wU497Q9;Q!1pE~!1pE%!0wj:9UQ!1jh3XO!1jh~!1jh[!{}JGa!$x|$GfQ!&~`CGa!%eU$Gg!&b#9!yq%[!za1]QG[!#7h~!#7h39aQ!1g^0o!wh~!wh;J!&dc/GP!$JW$Gc!&dc1!vP%]!vP1`QGZf[!sd1_!sd&!sb4`!sb1cQGY!#<9,!|P,!'%H'B!#<=~!#<=<!/$$0!&^u~!&^u<!1ch~!1ch@!''|E4!#<D~!#<DK!''jC!#3B1!''j<!#:e?c!#:e3XQ!#:+/dQGW!#96,!1XO/4!0{JC!ts'Gg!'+,4!tf@d!tf1fQGV!tT/!1Hh34!#;x,:5Q:6Q!1Ea2:9Q:;Q!1D$~!1D$A:>Q!1A\,3lO!&u2~!&u2i!y{2!'/zDGf!#:1?f!xE1gQGUQ!#AJ4g!sL1iQGT!#K\4!'/z%VQ!#Ho$G`!'/zC!uC2h!|@Yi!|@4S!|@0GR!'+V/EQ!3/R-DO1!s0,f;!'+V&!2zQ1!#F`-!'+V~!'+VF!tV$W!'+V~!'+VA!v:+!1?M'!s8-!'+V0!s?'O2SGhQ1s!sc2SGi!#hg$!sC49O2SGjO2Q9<QGhQGi!s+$jQ9=!s/$h!'+V%Gh!'+VE!xV5!'+V&!tm,!1@W~!1@WM!&sTn!'ZfG!1QA+Gk!$wP,!1QAD!v^$!',$,xO2SGlO!1Q=2!zo+Y!&s2$P!#6b~!#6brGf!';g4!#Ip5!'+n=EQGPQGR!#4O/!'+n,0!#G12Ch!#G1;!'+n-GQ!'+n@!''c+!sa$!#]/%SQG^O3O4SGmeQGm!'+f2FQGa!'+f4GRQ!16b$SGn!'+f0FQGaQGnO4SGoeQGoQ!16R1IQ:\O2SGp!16D7IQ:^O2SGq!166$Gr!sG52SO2SGs!'pe$Gt!sh6cO2SGu!16$-Gv!&o%$GwO2SGx!16$$BQ:[QGrQGxp+05A!s4$tQGwp+05@!s4$v!16$%?!0_;2!t>$Gp!#ll/I!#XxeF!#XxEy!'/'5Gq!#v&&y!'/'5Gs!sD,!'/'4!vH$!sD'!'/'5GzeQGzeQ:mQGy!w$&pO3SG{eQG{Q!'/'G!uS$G!#8?$|!#7z+G!11`&G}O2SG~!wk%H0O2SH1O2SH2!11e~!11eO3mO!'-6~!'-6~!'-6IQ;6Q!1-x03mO3SH!''L~!''L<!'4^$H!1-x~!1-x<Q;=Q!1'R21!xn~!xn~!xnOBQ;D!/ER01O3S!0-Z%!xo~!xo<}QH!1$7~!1$7SR!xr~!xr~!xrOGQ!0|x5!un~!un=!xr%;0QH0Q!0|u~!0|uRY!xs~!xs~!xsOKQ!0zr6YO3SH!/FF~!/FF8!xw&G~!&@^%G|QG}!xw~!xw=!#@F'ZO1Q1xO2!s5,p+05QO!'Ep~!'Ep~!'Ep~!'Ep@!#Pm/!1&{J!tV&1mf1QGlO2!1&u7!'E7+!wj'!wv~!wvM!'E7GJ!#JieG!#JiDH6!'E7$H!%jg%H7!'Cl9H6!'E7$H!2i<%H8!sO>XO2SH9!sO&9!'E79H6!'E7$H:!sO&:!sx=AkO2SH!,~h$QH;!1+O4O2SH<eQH<eQ;VQH6Q!'E7X:uO4SH=!'E70H>O2SH?eQH?!'E7/K!wifH!wiD!'E7$H@eQH@Q!'E7-J!tU&L!tUfI!y@FA!'E7$HBQ!'Cj-JQHAQ!1+z456O3SHC!1%Z$HDO4SHE!s^5;oO4SHF!s?6sO4SHG!s?6vO4SHH!s?6yO4SHI!#PM%JO2SHKO2SHLO2SHM!'E8-!#6+/!#5~-!#68$!#6+-!#5l$!#62:!#9,E<@Q!0xdB[p+03o!0xd~!0xd:!'H7N!&U:~!&U:~!&U:'!{a$!s%/!&|-9EQQ!'BB-HN!sP&HNQ!%q>-HO!&?oE5Q=:O4f5!%E8,!'BB2!%E:&?`!sM/SHPO4O4SHQ!%DaY!&>-E?Q=FO7O8SH!%'}C!0i#D!%c`V@m!%cU2H!%D{D!&{MPI!'@3@KQ!0hIv=N!'@0?=PQ!0f[H!&|I[!%neFm!#lK&HT!&|v<SHU!%/Oa!&[wH!}fG!%aY$E?f6O!%b?&HV!%aR+5Q1PQ=!-=k$H!0FO'!sC&3!&;51HX!&}D%9!%`r%6!'>D$H!&}D-:Q1nQHY!'>D2<!%a-%?u!'>:$HZ!sZ-=!sZ$Z!'>:87!%bG&!'ut%?sf!-=x'f7!&}rJSH[!s;2!%16B!&^<G!#LI-n!#LI%SH\!'=m2!0fN/!sU,!0=G$fZp+03]p!14Y%3ep+05eOCSH!%/@$!#:{|!/N=~!/N=WHA!'<~$H^!&^h0H^!&^h3HA!'<~;JQHA!'<~'!s1%!&^h3HBeQ:[QHEQHM!0de96Y!&2/$H_!$DS'!#jo$H_!#jo~!#joEo!#S5~!#S5~!uj$!0--~!0--/!0d\I:MQ!0dIa>o!#400!#SP-!0dB+!#i}~!#i}:!0dB?!}47PO2SH`!'E[0H`!%@t$!}41HCO!/XK4HDO3!}?3d!sB-SHa!}M+Ha!}M6E!}M%FQHLQ!'Et'!#KAM!||X=oQ!0c,0Q=sQ!0_YB\p+040!/iy~!/iy@!-x:N!%NP~!%NP~!%NP6!#KG1!-sN&@T!'HA/Hb!#KG&b!#KG-!#KD1!#Jm&!'Gb9!#KH-!s2/2Q!#K/$!#40B!#JAD!0[hD!#ISu!'Ez?KQ!0ZzcN!sd\HTQ!105/!'Et0!#Gww!z+A!#GR,Q!/A4$tO2Q!#GP,!#G:6AO2SHc!#G:3c!#F^+!/B0$Ew!&+1$!s^&!'E<R!#F?[f0Q!#Ey$!0\7:!#Ex8I!#Es,!#4t$!#Ep~!#Ep~!#EpYbO2SHd!#Ep1d!#Ep7!'DF9JQHA!'DF'!s1%!#;I4F!#;I$GQHKQ!0\+$!0[k~!0[k4Q>>Q!0YX6[!#EL~!#EL~!#ELVQ>@Q!0W26]!#CK~!#CKI!zY6ZO2SHe!'JH0He!'JH3HA!'JH;!zY%E!zY,!'JH5HG!zY%HQHJQ:[Q>FQ!0VU~!0VU4Q>IQ!0T'23!zU~!zU~!zU[KQ!0Q\25!zQ~!zQ^eO2SHf!'PB0Hf!'PB3HA!'PB;!zQ%P!zQ,!'PB5HH!zQ%I!'BQ&SQ!0Pa'>UQ!0P1~!0P1-Q>XQ!0KD60!0KD~!0KD@!&5HM!#ne~!#ne~!#ne<!#m~,!#l{D!#HuE!0Gw+!#fZ~!#fZQ!#Es35I!#Es1!#czwQ!#bv~!#bv~!#bv`hO2SH!0H=1Hg!#D+7!'PQ9!#4~$i!#4~+!'PQ5HI!'B`2!'B^+!sf$!01%%h!s/&HDQ!01_F!01N0SHhO4SHieQHiQ!'CKhR!$&+e!+H=D!'CKaHjQ!01X'!019'!00m'!00N'!00/'!0/c'??Q?BO3SHkO3SHlO3SHmO3SHnO3SHoO3SHp!'DG~!'DGB!-NI~!-NIop!%|`;!$#=9!/OM-!&qf%1!/~__3!'@3&!$#B4!sO17QEkO4f7!&Eq-!$#<|KQ!/}9H!/{KfEl!t6F!'>XCE!0gmZ?p!#[&0!sdQE<Q@h!'9y=!&,4i!#=;6!{'D!&`|$8Q1sf7!'9F91dQHY!&@X,!'Ya,!#}@%[f;!s]4f8Q!'9|$9!&_b36!'904EZ!#\E$!ss$!'zy,Pf7!&_,$HqQHq!#:b+q!&_00HqQ!+<\%f7O!'9'`!&-aN!#?a5!#|K,64!$In&3`Q?xQ!/wy1!sK,!/x'-f`p+03kp+05kO!#?^$!#@Bp!'\B~!'\Bp!'7mEM!#=Xe!,IqEHr!'7m;HseQ!s&'!#?|$HjQ?:QHo!'7mAHr!#tg%t!'7m1HueQ!s&'!sx,;QHn!'7m~!'7ml!#=o~!#=o~!#=o,!#={3!'1V4FE!'1N+!'W<,!'1ND<!'1N+!$?-,!'1@5!#?D1!'3^3!'2m'D|!#?D<O3SHv!'1}IFHf;!#?I,!s2-SHwf;!#?R1;!'1s$Hx!&^<5!sR6b!#J7$!#@G94QAO!/f64a!t^2!s{4\O4SHy!#K9%!#@vA!/cq}@y!''H&H!/%1C!/a8D!-jgD!/^'fFQO8SH{!t9D!/[pC!'U]D!'#>^!+W{/!#BTQvQFY!&~64H|!#B[0O!&Hm~U!#Bw\!s%/!&}f6;!&}f1H}!#CR%=Q!/W~,H~!#CN/EY!&}B17f<O2SI0!#CX1A=Q1sf!/~R1I1!#ZY/:!&};+;f=O2SI!'Vl8!sA$3fB!#DP4<!sc$>f>!#DP,!'V]'>!&|m4=!$AL&!5|4%I3fH!#DY-;!#DY$I4Q1Pf<!s3&5!#Dc'I5!us1!sN$!s~$!/[^$!#DcTSI6!sMD!&Lae!#E>B;!$Bc&I7!//j+!/Y39!sY,!/Y=6fgp+0!3`<%p+062O!#D]$!#EYu!&M,~!&M,~!&M,VHr!&{2;I8eQ!s&'!#Ct+<QHm!&{2AHr!&{26I9eQ!s&'!su,=QHl!&{2AHr!&{26I:eQ!s&'!su,>QHk!/Hp~!/Hp~!/Hp~!/Hp]!#8UG!#CP9!#AG&!#Bd4!&ye1!s+%Hw!#BM2Hxf;Q!#A~J!/+|D!#A;D!/+|f!/DvD!#@lD!/C}D!#@lD!&u/,!#?A~!#?AzH}Q!#>b2E!#;m,!#>X,!#>=35IO2Q!#>3,!#;S~!#;SC!#;A-!/D,4!#;<3D!#;<4Y!#;<~!#;<~!#;<~!#;<b!&se9I;eQ!s&'!#9N+?Q?B!&se>Ht!&se1I<eQ!s&'!&aC$Hj!%KZ2!&Uo+Hr!#p$&9QHpO3SI=O3SI>eQI>Q5XQAgQI=O2Q!&aUd!&`}-SI?Q!&`yh!&`/-SI@!&Y3+H>!&`'`vp+!,vN9O2QHhO5O7Q!vJ%AdQIA!&`'4I?QI@!tX&Hhp!3Xl&!tZ\!,Sc7SIB!&`'5M!&`'~!&`'5!&_{-!sA+B4O3SIC!vV-!s$0SIDQ!&`1WH=!&`102!-r@0HC!s8'!-r@@!-r74!&`x>?!&`x%?O3O9SIEQGn!|O&!&`x6!sF$O4SIFO!&`x9!y3%!zk5IB!yt&SIGQ!&`x+IF!&`x<I=!&`x5P!#g&e!,M5EIH!&`x>!u[%IG!&`x:IHQBPQIEO1SII!&`x>I!1[_$2[O3SIJQ!&:o1Rf1O2SIKO!&O@<NQIHQIE!-P6<!:QC%5!:Q+$SIL!&Zq3IHQBY!t{&MO!&FE%IH!s[%B\!s@&N!&aQOQ!wlf!,M8DSIOQ!v~0!va5!<Ud5!v^0OQIO!v^@Q!v^&!<X_3!v[&OQ!vS-O!sy&N!&a|D!t=:R!t=&P!&B#8!s=%O4SIPQ!&JC$!&AF=T!-Pp7IQO!&b~?S!x%f!+%bEIR!x%CU!{d%S!x+>QQIR!x+@!6`/%5!6_p$SIT!x/5R!x//R!s|&N!&cW>T!v@fQ!v@FUQII!&cW,!v@+!-nE'V!v@%V!v@>RQIU!v@@!:Y|%5!:Ye$SIW!v@+!&d0&IU!v@/U!s|&N!&d0<!&nI;!{&%T!{&+X!{&6!&oS0O2SIYO!&du9V!wNf!&rSDQII!&du,!wK,sQB_!w?>U!ts&W!tsf!&p3EIZ!xT5!&o[,!&e$&IZ!x:/Z!tw%!x:3!u`3wQ!-xq2!u`0V!u`&X!u`f!+X3DSI[!u`6!-{e+!&e3&I[!u`/[!tw%!u`0!zr=o!zr4X!zr+\!#6v>Bm!#6m4]O!&f'3!vy+C2!sY4!vy0Y!vy&[!vyfX!vyF^!#31?!86b%5!86K$SI_!vE+!&fP&I^!w;/^!sS%!w;1!uU/Z!uU&\!uUf!&ovDSI`!yP6!-{P+!&fP&I`!u;/`!tw%!u;-!yN={!yN4\!sZ'!yK?x!yK3!#5G2!&o,q!vN$!&o,D!xz@!6PL%5!6P5$SI!#3q+!&gY0_!tyf\!xIFb!wz/b!th%!wz0!wn/!-zg+=!-p=%!-zg'Ic!4bk+!sY;!uV/`!uVf]!uVFd!&h1,Id!u%&!-s1>C!-rr4!:UO&!z'%!&hV$Ic!&hV%!-q_E!6Ri%5!6RR$SIe!t0+!-q_%!6Rk&pB!-qZ/!tf1!&pQ+!-q@&`!u6'!&i|$GJ!-o_4!t:/!s\&!6T$-GMQ1mQ!-o+:!6RP5SIfO2SIg!&jV,Ig!&jV8c!xPf`!|{ECRQID!&jV2!&jK&!&iz'!-o2$If!-o2/c!-o2$!-nt$ZQCMQCXO6QCY!$Sf&!sc$!#c;$!&jP~!&jP~!&jP?!&jB0!69%>!&jE$!68h?!6870!&jJ$`!&jJn!;0b%5!;0b85!;0bA!&jJ$kO!6;@0AO!6A,@O!&jYAF!&jYEa3Z!#iF%ai3b2Hz!v9$b!&jY'fO1QC[Q6g!%g\~!%g\:!%;D4!-oSf!-nODD!2UL+!-lW^CbQ!-l71!%be$!-kvT!6E>&RO1O1SIh!-k~$!xS$J!-k~~!-k~H!+Ox%6g!+t9&!-kr8A!#6z%C!#6z`!v&'@!v&%i!#<TCjO3SIk!&q1c!66&,ChO4SI!-kL'!65d,2[Q7\Q7^Q59g04DaQ1t!&=+$2SIm!-k?,InQ!#d]&3SIoO3SIpO3SIqO3SIrO3SIsO3SItO3SIuO3SIvO3SIw!&LY+A!vW$!&q7+R!%Hi~!%HiEfO!$zl~!$zl:!&q4z!-m4'!z''!785$2SI!-#s%Iy!$k-%Ix!-m98!s_'P!zd%zO2SI{!$k6%!~V/SI!$|:T!&rW?Gp+03O!-b7~!-b7Y!&rfBBQ!$U/1D!#3-hA!wH%}!#3-C~!&rnNI~!&rn/J0O!&HD6AQIj!&rn/IkQ7VQIv!&rn/Ij!&rn,J1QJ1!&gj/!sk%VO4eSJ2!sn-[QIu!&rkKC!&rkP!#3e$!&rk75!&rk~!&rk~!&rk&!ue$!%,N~!%,ND!&rkR!|&-I~!$[z$J3!&rkDI~!%5x$J4!&O|9!yq%[!z^1]QIt!#9D~!#9D3!&rk3kO!&rk~!&rkFIj!$B8$J1!&R`1!vP%]!vP1`QIsfW!sd1_!sd&!sb4`!sb1cQIr!#=m,!|P,!&rk'>!#=q~!#=q<!%A;0!&?n~!&?n<!&rkyIyQ!#<eU!&r}D3!#<j~!#<j^!&s7B!#3f1!&s7<!#;-?c!#;-3qQ!#:P-IlQIp!#9Z,!&s7%IiQIif8!#9M%IiQ2!&i`&I}!&iY~!&iYF!#?'&S!09m$!vm$!%BO~!%BO5LQIi!-o/'!s1$!&iP/IiO2SJ5Q1s!sN'SJ6!#kY$!s<,xO2SJ7!&i;$J5QJ6!s+$7Q9=!s/$5!&i;%J5!&i;D!wt$!&i,%IiO!-nV~!-nV~!#U=1!-n7TuO2SJ8O2Q!-m}4!yK'UO1O1SJ9p+05MO!&h=~!&h=i!~e'J4!&}%4!#?B5!&h==!~o$Il!~o1fQIo!~]/!&}@30!&}@~!&}@wh!xE~!xEt!#8+%!&}@DJ3!#D^?f!xE0!#Wq+!&m\1IjQIm!#Az;In!&m\+Ik!&m\8!&lQ+!sY$!#Y\%SQIwO3O4SJ:eQJ:!&mT2BQI~!&mT'In!#ZC2IlQ!4}N&SJ;!&m_0BQI~QJ;O4SJ<eQJ<Q!&m_1E!&m_$J=!&m_7E!&m_$J>!&m_$J?!sG52SO2SJ@!&m_$JA!sh6cO2SJB!&m_-JC!&?K$JDO2SJE!&m_$>Q:[QJ?QJEp+05=!s4$AQJDp+05!u,$!s\$p!7,1$!&m_5J!#uG0E!#SqhBO1!#uLDJF!&md5J>!t^&JF!&md5J@!sD,!&md4!vM$!sD'!&md5JGeQJGeQ:mQJF!w,&pO3SJHeQJ!5$J$!&mdC!uX'C!#7y$IO2SJJQ1sQJIQ1KQ:sO1SJKO2SJLO2SJM!wy&NO2SJOO2SJP!&mm~!&mmPiO!&\<~!&\<~!&\<K!&mm3!uj~!uj=!&mj'JPQ!&mj~!&mjM!&sZ~!&sZ~!&sZN!&mj3!uk~!uk>!&mg'JOQ!&mg~!&mgQN!xo~!xo~!xoO!&mg7N!xr~!xrB;0QJNQ!&mg~!&mgRU!xs~!xs~!xsO!&mg8U!xt~!xtBJM!%kq%JJQJL!xt~!xt=1s!#@X+V!#@X$QQ1uO2QJQp+05!~z~!~z~!~zNp!&AJZ!&1l:=QC`!%8n,!'@6E!/4W$JK!/4W]J!&j2$f1!sm$!$+n3!&nF+JQ!xI~!xIF!&n8GF!#KB_JI!#K6CR!&n1$J!/2N%JS!&lf9JR!&n1$J!2cr%JT!sO>XO2SJU!sO&U!&n19JR!&n1$JV!sO&V!sx=AkO2SJW!sO&W!y8%!&n11JXeQJXeQ;VQJRQ!&n1XJKO4SJY!&n10JZO2SJ[eQJ[!&n1/G!#O~hD!#O~E!&n6$J\eQJ\Q!&n6-F!tZ&H!tZiE!#QZG]!&n;$J!/3@0FQJ]!&n;51LO3SJ_!&n;$J`O4SJa!s^5;oO4SJb!s?6sO4SJc!s?6vO4SJd!#PZ%eO2SJfO2SJg!&mu~!&muaWp+03k!&mu~!&mufG!$0u2L!#;T$h!$9x%SJi!,gU3!sQ'M!sQ%jO2SJkQ!,g]-Jk!$1W%Q5L!s3,!$Aw&SJlQ<M!s>'SJm!,g]2!$2z&J!886%Jn!$2N/SJoQ<P!sL,p!,gK9!tv'!8D}$JqO2SJr!sZ&sO2Q1nQJsQ!,gS/JtQ<TQ!sL+u!,gS/!$3}%Q!,gA,JvQ<W!s?'SJ!/6Y7!tU'Q!tU%xO2SJy!sp%Jy!sp,z!vW$!s?%SJ{!sj0I!wU,|Q2!-I0~!-I0~!-I0O!%Wb/c!%qe1E2O!-n2~!-n2'!/34D!/2px?h!&qX2J!%UMC!/1fD!/0gD!/0H~?h!&o`&J!%W01!-mX4!%>$e!-L`MQ!/&;'!}a&6!15p$K!#u3%K1!&kT2!-jZ'p!%;Z'K0!-jN2`p+03dp+03hp+05iO!#7W$!#8Y|!-Kg~!-Kg~8oQJ]!&k}$K2!&0,0K2!&0,3J]!&k};FQJ]!&k}'!s1%!&0,3J!-gI$JaQJgQ!4Qd?1L!#6s&K!#rb&!&l-&K3!#i0~!#i0EkO!&F1~!&F1~!&F1U!#Qb[!&l-J!2el$!4QQc!yG+!#Q?4QH!&H0~!&H0H!&l$?J]!$AC$K4!&l$0K4!uM,!}7,J_O!&l$4J`!&l$-!}B%d!sB-SK5!}P+K5!}P6a!}P%bQJfQ!&l$~!&l$dXp+03l!&l$~!&l$kJiQJlQJmQJoQJpQJtQJuQJvQJwQJzQ!#E>$!#E'~!#E'~!#E'/Q!#D}5!/54F6QET!&7v3!/4C~!/4C-!/3Jf!#DIE!%Z8D!'4aZJ~!/2+~!/2+FQE\f0Q!#C&$!/-X@!#C%4L!#B|,!};%!#B|~!#B|~!#B|~QJ]!&i1$K6!#B|16!#B|7!&i19FQJ]!&i1'!s1%!#8R4b!#8R$cQJ!s/$!&i1~!&i1OW!#BO~!#BO~!#BOV!&i1$QH!&\h~!&\h>!&aL;J]!$Y}$K7!&hw0K7!&hw3J]!&hw;!zG%E!zG,!&hw5Jc!zG%d!&aL&!&hw~!&hwI!'6t~!'6t~!'6tX!&hw$Q!'tp~!'tp9!zCFeO2SK8!&hi0K8!&hi3J]!&hi;!zC%P!zC,!&hi5Jd!&Zi0!&Zg+!sd$!&Zg1J`Q!&Zg=!&Z^-SK9O4SK:eQK:Q!&Z\hN!#nRhK!#nRE!&ZaaK;!&ZaJ?BO3SK<O3SK=O3SK>O3SK?!-wf~!-wfE!#gz0T!#]?$@!$~n&!#kq1J9O2SKA!#kb/K!-PT$!#kb$!s3+!#hV&Q<M!s;'!-T;8JQO2SKB!#Xg%C!#kg$KC!sm&!sk'PQ!sI&!#kaAW!u6%DO2SKE!sz&F!|`%KFQ!-xD2!sI&!-T06!sw'X!sw%GO2SKH!sT%!-xL0!s<'!#ko=Y!sj%IO2SKJ!sT%KJ!sj+1QQ!s<'!sd8!?d0$2!sH+!,bk~!,bk~!,bk?!-wu3!-w/;8!&^D$3!&^DN!-v+D!-uAD!-tHD!-s]D!-rdD!-rHD!'<+D!-q0[HT!-p[~!-p[NQ!-kK'!#j`&9!|R%K!$5k$3`QE{Q!-k?7KK!-k880!#kN$!#=@$!#NT~B!-k8~!-k8~!-k8^I!#=EhF!$+qFKL!&ZN;KMeQ!s&'!#?n$K;Q?:QK>!&ZNAKLQ7P!#8&$2!&$P+KNeQ!s&'!su,;QK=!-k:~!-k:u!v~'[!#9B-!$&e:!5~:$KOO2SKP!#>%0P!#>%-P!#>%6P!#>%=!t0+]!tU%SKQ!#=9%!0DH%KR!#>54Q!#>5F^!sw'S!sw&!3u6%KT!#>24S!#>2C_!st'U!#>/7U!#>/C`!sg'V!#>+%V!#>+/V!#>+=a!#>+~!#>+~!#>+N!s%/!-<UB4Q!-gh7<Q!-gS'!-f6F!-drD!,zRg!-ahC!,zRD!-_LD!-8QD!-]?D!-7[D!&vLD!&[@D!-Zy[E<Q!-Z45!s$9!&Bb~!,|lDQ!-R/'!#@8&!%L+$KW!#@8'!-R&EKW!-Q{@Xp+047p+068!-Q{~!-Q{$pB!,{G~!,{G~!,{G~!#>d&!&U@9KXeQ!s&'!#>i+<QK<!&U@AKL!&U@6KYeQ!s&'!su,=Q?B!&U@AKL!&U@6KZeQ!s&'!&B%$K;!$x#-!&6t+KL!#WV&9QK?O3SK[O3SK\eQK\!&A}%K[O!&A}BAnO3SK]Q!&AQWG2!sB0rQ!2@x-SK^!&9d+JZ!&AQ`!#<c&G!#EM8O2QK9O5O7Q!u{%_dQK_!&AV4K]QK^!t]&K9p+05K!t_cH!t_9SK`!&A[5I!&A[~!&A[5!2Ai3!&AR=KaQ!&ARWJY!&AR?J_Q!&AR>!&AI2!&AG4!22g7!&AP$!21]$9SKbQJ;!{|&!&AR6!sF$O4SKcO!&AR9!y/%!zl5K`!yp&SKdQ!&AR+Kc!&AR<K[!&AR5L!#N3hI!#N3Ge!&AW>!u`%Kd!&AW:KeQBPQKbO1SKf!&AW>KfO2!&AW&KgQ!%im1N!&=tAJQKeQKb!%{M<!=o8%5!=o83!%$5$KeQBY!tu&hO!%we%Ke!sX%B\!s@&i!&AQOM!wkiJ!wkHjQ!v}0KgQ!8|A0!vL0KQKj!vL5!8~8/!v5&jQ!v,-j!sb&i!&A'[N!wL&L!%p`8L!%p`,!1jr@P!%omB!&@}4!0~\`Jh!wIDk!wI4!u'2Q!{'BMQKk!{'@O!&R{,!{'7k!wt/k!sy&i!&@p>!&M{`Jj!v3DlQKf!&@i,!v3+BlQ!&L]AKl!v&5!&LC,!&@C&Kl!uk/l!sb&i!&@C<!&Gw$BeQ!&GF3!v4+!'Og`Jq!$e,BKf!&?O,!v1,sQ!&G&A!tl%!&I-`Iz!wzDm!w?6!&Gv+!&?H&Km!w?/m!tp%!w?3!uY3wQ!&FCA!uY%!&HG`Jx!uYDn!uY6!&G7+!&?A&Kn!uY/n!tp%!uY0!yp1X!yp'!&FH2!uz/C2QBU!uz>!&D~hK@!uzDo!uz5!&Dw,!&>$&Ko!uz/o!tp%!uz11!&DRsJ9!u4Dp!u46!&DK+!&=y&Kp!u4/p!tp%!u4-!x-1\!x-'!&CQ2!uU+X!uU&!-4Y`KD!#3$C!z\4!&Bb+!&<f0!&D``KG!w/Dq!v`/qp+05Y!v`1!wH/!&BC+!&<_&!2>m'Kr!&<_8!sY/!uO/!&DZ`K!$yzCKs!&<X,Ks!tz&!&<X>!-4#,!&<X&!=xE&!~+%!&<X$Kr!&<XA!&Az,!&<>%!9kJ&p!&<>=!&EK,?!&EK2!&<>$C!2+w5!t:/!s\&!9l_-!2+\$!&<>:!9k/5SKtO2SKuO!2+D+Ku!&<>8!&D@`KO!|2CCRQKa!2,5-QCSQ!2+{&CVpB!&<7,Kt!&<7/_!&<7-V!&<7~!&<7~!&<7]i3c3Hsx!s3$ci3d3Hn!&84$d!&;GJi3e2C!tL%e!s+$N!s+$_!s+$a!s>%i3f3AM!0rT$fi3g3AM6!s3$g!uF+0!ul9i3h3AM5!sS$h!sSEi3AM!|K%i!sSEj3AM!#R-$j!vu7!sS1k3AM2!sS$k!sSEl3AM!#gh$l!sSEm3AM!#hC$m!xr?2!sS$n3ZS!/8S$ni3o3ZS!2/C$oi3p3A0!s3%pi3q3Wao!s3$qi3r4Wlb!2/y$ri3s3Ww!s3%si3t3U!su&ti3u3L4!tW%ui3v3L88!s3$v!zXCi3w3L9!x?%w!sSEx4L10!wk%x!sTEy4L20!tW%y!sTEz4L2!s4%3z!sTE{3L6!tW%{!sSE|3L4!tV%|!sSE}4L12!tV%}!sTE~4L1!/H{%~!sTD404L13!w4$40!sTE14L16!s4$41!sTE22L!uZ$42!zvD433L1!tU%3!sSE44L14!w2$44!tUE54L16!tW%5!sTE63L2!t%%6!sSE73L7!w1$47!sSE83L5!uY%8!sSE94L!#sz%49!sTE:4L18!u+%:!sTE;4L15!u,%;!w3E<3L8!xa%<!sS?2!sS$=2G!t#%=i4>2G1!s2$>!s^+0!s^8si4?3_H!s_%?i4@3SST!s3$@!tmEA3SPB!sS$A!sSEB3_H!tb%B!sSEC3_H!uo%C!sSED2_H!sR$D!sREE3SSS!sS$E!sSEF3RTC!sS$F!wEC!#^jE2!&e[%2!;u?82!;u?K2!;u?A2!;u?82!;u?r2!;u?Ce!ym'G2A!}5%G!zN?!w<%H2A5!sR$H!sRC!yd2!sL?!y]D!yWKI2A!{+%I!sREJ2A!{'%J!sR'1!yU^>!yU&<!yU9<!yUL;!yUB;!yU9;!yUs@!&W`D4K3HHIpB214Ki4L3Hfl!s3$Li4M3HKF!s3$Mi4N3HIN!w1$Ni4O4HOU!#4s$O!z,EP5Hstrm!sU$P!xBEQ3H!#5J%Q!sSER3HHD!sS$R!sSES3HPV!sS$S!sSET2HW!sR$T!sREU2H!#5I$U!sREV3Hs!{r%V!#5IBi4W2H!#5u$Wi4X4HGR!vd%Xi4Y2MF!s2$Y!tAEZ3_H!~{%Z!sSE[3_H!~|%[!sSE\3_H!#=0$\!sSC!y>E]3_H3!ss$]!sSC!sL$?!syE^2Zs!sR$^!sxH!#;~C!sL$!#5@e2!sL']i4_2MP!s2$_!w6E`2M!z#%`!tRH?!sLH!ul~!ul1!u:%a3Hsc!sS$a!sS'!#7[:i4b4El!9Aq$4bi4c3Eh!s3%c!xjEd3Ew!sS%d!sS=i4e3HS!z4%ei4f3HRZ!s3$f!t/Eg2H!#4V$!#TI'10!u>;h3Hwr!sS$hi4i4Hpdb!s4$ii4j3Hav!s3$ji4k2P9!s2$ki4l2P!#Dd$li4m3P1!s?%mi4n2P!#Gc$ni4o4HSPL!s4$oi4p3HA!~u%pi4q3HDI!s3$qi4r1X!s1$!tS$2Vi4s2m!#<U$si4t4reg!vJ%to").
Qed.

End Walk.
End FXG.
