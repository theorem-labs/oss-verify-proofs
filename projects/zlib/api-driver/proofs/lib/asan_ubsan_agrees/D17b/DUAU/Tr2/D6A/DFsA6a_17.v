(*              (                            ,                           ):              the 11-15 image's decimal literals -> the AU image by name (meanings in the           ) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (               ,                                     ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the          notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (        the Both/ layer): deflate_fast on the both image, the tail's block flush FLUSH_BLOCK_ONLY(s, 0) (no Z_FINISH) behind its _tr_flush_block call (the return site f + 0x1338 -> the flush_pending call; the site behind that call, f + 0x136c), made by                           from the ASan text D6A/DFsA6a_17.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes: ONE call instruction per block flush, so ONE return site (the ASan text had two, tfbr0a_blk / tfbr0b_blk): tfbr0_blk; THE BOTH CODE CALLS flush_pending (a0 = strm) where the ASan code inlined it: tfbr0_blk is a new statement (          's        of          ) and the ASan text's tfpc0_blk / tfpd0_blk (the inline copy) have no site here and are not carried; S comes from the cell SP + 152 into s1 and stays there across the call; UBSan's checks (strm not null, 8-aligned) close from the contract's ZRH6a facts. No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_17 () := KReplay.lz_vm "#%=rC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!yk25Logic2eq00C8!yc[PropExec4getrK!{?D!|T>1Z!|M/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=po!s}>sub!we83and00!s^<2le!vp@1C!#3,w<cs_avail_out!t1y7ds_strm!uq>t!x^_7BitsLib2BR!}#n6Segs6a8s6a_segs!#6>xF!zA>mul!wWy>ds_lit_bufsize!uPyRZ!u3y9ds_window!zl}prev!t+}headI!~I?0!vX~_!x`$!#3Qxds_hash!t1$!#:@9x00I!~I[4LibA5ExecF7mstepsF!#;6gmkst!#3?t7s6a_romC>!|ln!#>B%73FXG4Walk8tret0_pc!#E=;4bool00!#6_^9!#<?$Tac6reg_inK!t;<list!#>;3!sF31K!t{A2!#8\f6BR_ou!#9O_8DSLayout;dsl_scalars!swh:dsl_arrays!}Bl9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#D>7notK!#P'B2!vDf5cell!xyi8p!#<j%!u/<3na!~_?!sE$!#FIl6ZIface7arr_len!s~xge!#3Kh6p!#?>$!srjhea!{_aZ!#53&z!#53q6p!#Ie$!tkg9zsl_inpu!#=8n<DeflBlkApi6a:zsl_outA!#T]o!#G/+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_out!#Nc;6of_natC!#7n;length!#H?x:cs_out_!#3\b!uc'5zp_in!tzy8cs!}~t!xg,5dsh_K!t%x9dsh_flush!#a_x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!|y&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#C[d!|-'8z!#DQ&!#fVmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#Ji75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#pOA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#STe!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#G7;4lxor!#tw?3!xRn7TrApi6a6ubt_S8!#E2xUBT_!#q]<6modulo!#@9_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#O4x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;e2Peano2lt!siB5mkrelI!#]L?!#}Q34Znat5Nat2Z6inj_lt!$%'72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'!#qC7!$&k$!$#w<:pow!tgJdiv!tg1I!sW5:ZM!w@,!t8$!y>$!$57=!#mC$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#r^A1!sxA=!sx0C!xo<4fin!#dQ_:FillWinMem5apar!#[,,5Lists7ListDef3nth!xk=prod!#w#]!#6u'!#`$%_free:zr_!#T0%K!tGA1!#7Bm!#aW/9zrh_strm!t0~!t0&!#=on4DS6a9ds6a!#htl=zsl!$5\,!#6l66eq_ind!$$=d3rdn!#s=C1!$G8:?!s<26BvBase=Z_to_le_bytes!#8a;7add_0_r!sG<8eqb_spe!$#u<7reflect!#9o=3eqbK!|x:6Forall02I!#I@^!$$^$8sidecond!$%T`!st+c_deno!#s3_!$&H+3mkE!#g|;3app!t5i6NoVa!#xk`!ss,2F!$,=i3F0'K!xOo5!st_!$D>,4expr0:!stp2!stp1!vVp1K!$S`?5Instr;branch_!sX$2!sXT1!uvp;!stp3!stp<!#M=n!#T;$Sym6sh0_rd!#GM?2!#G/E8!sJF5!#E'H3!#EuD!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$@>8or!#9R`!$QA-ed!#=kRbytes_le_to_Z!#?|78!#?|$_r!#7^h=symex_read_le!yBI1!#>F;9mod_small!#TlA9and_morph!sOB6eq_if!$6M88!#V@$f!t;C6mkapp2!sLB3in!#W]68ZifyInst7Inj_Z_Z!#W>Dapp!{OF7!z>85False!zAl6szwrap!stj<!st%!xP%!|pE6!#D^<opp!#D^B1!#Che9scs!#Cin=!tj%_of_rev!#\&73and!u2a!t=,7pins_okI!#:qn!#54kvv!u\i8vb_go!#FQk8f!sup7rg!su$!#L+e6!#UU$!#s]]!sr5!#72<7div_mo!#i}<=mod_pos_boun!sMBneg!sM25!#5t$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3H5!#bQ:2!#:8C5Psatz!#>}7!sO8!sxL4!#5?=3Pol!#`EE!sp&5!sOK7!v8N!#b6E5!#6He7flat_ok!#R?<s!#`H`!{>'sok!t5@fs!#7ri8!~7&!#3-\!$]4,6acc_in!sqg<rng_acc_litZ!$\9~lk4FRsd!t1~alk3FRs!u;~!u;%zd!|?N3!ug~!ug%z!z__7!z_%F7accs_ok!srg8run_acc!$0Eo!uq'5dfsCA!}Ji;entry!%$N$!uog<symexF!#o%%!#4Ld9sym!%&<%1!#>Ofs!uf$!$j?]!ti8!#dJf3run!$np=N00!$4@@;bv_unsigned!sPA5bv_eq!#:Afreg!|@c!w_+_reg!#Dpjchang!$c:`!st-sr_pi!$ff`!u\&5sr_i!#=Kginv!w?i4s_pc!snf9mem!#O_d!vF+_log!$+X9x01!#ZF;tra!woh6s!$br$3!|V%7tactics<f_equal_hel!#msi:!$rL$_sub!sw\!$3;12_free;sx32_u64_nz!vN89False_ind".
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
   instruction for FLUSH_BLOCK_ONLY(s, 0) (no Z_FINISH)): sp, s2 / s0 = block_start's / strstart's shadow byte, s1 =
   &strstart, s3 = the shadow base *)
Definition TFBPINS0 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172));
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)].

(** * f + 0x1338 (_tr_flush_block's return): block_start := strstart; S (the cell SP + 152) into s1,
    its shadow address into s0; strm = s->strm; to the flush_pending call (<11-15 pc>, a0 = strm, ret
    f + 0x136c) *)
Lemma tfbr0_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x1338)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_block_start X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x136c)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 8; 9; 10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P2 P18 P8 P9 P19 Hstr. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_strm _ _ _ _ Hsc) as C0.
  pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as C56.
  unfold cell in C172, C0, C56. rewrite Z.add_0_r in C0.
  (*       , the both image (       <11-15 pc>         , 6 first reads): the shadow bytes of strstart and
     block_start; strstart (var 35); S (the cell SP + 152); the shadow byte of S's first field; strm (var 36) *)
  run_gen_open TFBPINS0 30%nat [false; false; false]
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
Definition TRPINS0 : list (Z * expr) :=
  [(8, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880)); (19, ELit 2147450880); (2, EVar 33%nat);
   (9, EVar 32%nat)].

Definition tret0_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x13a4)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x13a0)) : word).

(** * f + 0x136c (flush_pending's return): strm->avail_out == 0 ? return need_more (a0 = 0, the epilogue
    f + 0x13a4) : f + 0x13a0 (block_done) *)
Lemma tret0_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw (S / 2 ^ 3 + 2147450880) -> getr regs 19 = zw 2147450880 -> getr regs 2 = zw SP ->
  getr regs 9 = zw S ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x136c)) : word) m s6a_rom)
           (mkst R (tret0_pc X) m s6a_rom)
    /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_17 ()) [] "#7>9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008NS1Ef2f1f0O<g009mS1F!s]:Q1DQ1Ef2O8g00;HS1G!sO%5flush!sI$f3O4g00<aS1H!u8%=;S1If6g00>BS1JQ!vB$>eS1K!uG$S1Lg00?CS1Mg00?_S1NQ15Q1LO2dO3O2g00@BS1Og00ALS1Pg00AiS1Qp,1Sg00BFS1RQ1K!v|/S!s6$1!s6+TO2S1UO2S1V!sP'!s%M1!s%O!t?&WO1S1XO1S1YO1S1ZO1!s$5S1[!s=7!sE,\!s,%]O2S1^O1S1_O3Q!vs$Q1If7Q!vi$!u`'1Q!yj%`O1S1aO1S1bQ1MQ!vj&b!vj&Q1OQ1]O1S1c!sr/8!sr'S!sZ-S!sZ,g00BcS1d!xr&!v`8!{d$e!u%%fO1S1gO1S1h!s7%iO2S1jO1S1k!tF/9!u:-!u/$l!tN-l!tN,p,1SO1O3g00C@S1mg00C[S1ng00D7S1og00DUS1pg00F8S1qf7!tE%r!yT$GVS1sQ1rQ1RQ!y1&!|~$tO2S1uO2O2f7Q!|DH!{e&:f9f8O<Q!tW$H2S1vg00I9S1w!v::1!yb@!sA+!yS&xO1S1yO1S1z!y%3{O!y>6|!{:=1Q1{O1S1}!s\5~!tz=!sT520g00JT!v5=O6S21!vZ1g00KlS22g00LIS23!sV$O1!tE$7O1S24O2S25f:f9O;!vj%MnS26!wNM;f:g00OFS27f9O1g00PfS28!s2&RDS29f9O1Q1qf9O1O?Q1mQ1Hg00SbS2:g00T@S2;!sI$2;!tm&O3!sL%Q!sG$U`S2<!sG%<!sG-HQ2:Q23!s?%!uO'O3O2O2!z0$WCS2=Q1>!s%$mg00W]S2>Q1wp,3RNGg00XkS2?p,2fxf>!{k$<!wU11!s+-2!yH71Q1a!wa%@!wp1A!x'5BQ1MO3S2Cf<g00Z2S2DO5Q!tN'0g00[LS2Ef;O1f<Q2DO5O4!u|+Q1pQ1qf;O1O1Q1o!}u/1!}u-eO1!t4&F!#3m%oO1O3S2G!#:E$!sv&!s_%0!#3v-O3S2HO2Q1kO3S2IQ16Q15O1S2J!ws%]3S2Kg00]SS2L!t|$^`S2MQ2JQ2FQ!s/%!#5a/4O1S2N!t^&g00_@S2OQ2J!wi$3S2P!wj$_`S2QO3S2R!tf,2f1O2S2SQ1If@f1O2O3!u4%i201rpB1120!xS%i211RpB0121O2f0Q1vQ1wQ1|Q1~Q20Q!{r3Q25f<f;!{N$Q!{IO>f=Q27f<O1Q28!s,%9!s,$1qf<!{:,!zN$;!sF%!{06Q2<!sB%!{'7<!{'7!tvS?f>Q27f=!tv%!s,$9!s,$1qf=!tv4=!tv>=!tv;=!tv5Q!|t-Q!|o-!{B+BQ2Cf@Q!{V1Q2Ef?O1!s>&!{Q5?!{Q,!z|/2I!z1$!yE'!y<%D!y</!y7/!y2-!vfOAf@Q27f?!vf%!s,$9!s,$!tf&!vf1@!vf>@!vf;@!vf6!s{/A!s{>A!s{;A!s{3!waDFQ2CfD!wa6CO1!s>&!wa5C!waNH!waF!uk+C!uk>D!uk;D!uk4!s]/E!s];E!s]1!vHDJQ2CfH!vH6GO1!s>&!vH5G!vHNL!vHM<fG!uM;H!uM1g00`@!#5kCJfIf=!#B%&aKS2T!sY/fJ!sR'fIO8!sK%b\S2UQ1w!sB%fI!uq$g00clS2VfIO1!s5%eIS2W!sM'p!sM,fXS2X!tY+fJ!xZ$g00geS2Y!sz%g00hoS2Z!xu%2YfJg00j=S2[p,1pO1Q25O3!#LI$kPS2\!vj$A!sw&0O1g00kiS2]Q1@O1S2^O3O1S2_Q!sP'!w6$1Q!s?%!#9V&21x!w@$!w>$!s$,!tP$!v21K!v2+J!v2$Q!v,%!s=$fJ!xx%2VfJ!v$$Q!u{%K!sV&!sC%!uv-K!u[+!sf$Q!ul-KQ!ug3Q!u;/M!u;4!u65!{ADOQ2CfM!{A6LO1!s>&!{A5L!{ANQ!#7FF!v~1M!v~+L!v~/N!v~$M!v~+M!v~/N!sV$M!v~5N!vm+N!v~3N!v~AP!v~G!tl+O!tl$N!tl+N!tl/O!tl$N!tl5O!t[+O!tl3O!tlAQ!tlD!xjDSQ2CfQ!xj6PO1!s>&!xj5P!xjNU!xjG!v\$Q!v\$P!v\+Q!v\/R!v\$Q!v\5R!vK+R!v\3R!v\AT!v\E!tW%R!tW/!zS%R!tW5S!tF+S!tW3S!tWAU!tWB!x3DWQ2CfU!x36TO1!s>&!x35T!x3NY!x3GVfT!vG/V!vG$U!vG5V!v6+V!vG3V!vGAX!vGC!tK+W!tK$V!tK5W!t:+W!tK3W!tKAY!tK@!wjD[Q2CfY!wj6XO1!s>&!wj5X!wjN]!wjG!v;$Y!v;$X!v;5!v&,Z!v;3Z!v;A\!v;A!t62[!s}+[!t63[!t6A]!t6>!wID_Q2Cf]!wI6\O1!s>&!wI5\!wINa!wIG!u~-]!um+^!u~3^!u~A`!u~?!sh%_!sy3_!syAa!sy<!vwDcQ2Cfa!vw6`O1!s>&!vw5`!vwNe!vwGYfa!ui3b!uiAd!ui=!sf%c!sfAe!sf:!vODgQ2Cfe!vO6dO1!s>&!vO5d!vONi!vOIe!uVAh!uV:fV!#SUOhfgQ27ffO1Q28!s,%9!s,$1qff!#SU%g00lKS2`Q1wfhg00mTS2a!ti&1KQ13O1g00nbS2bg00oAS2c!s8$o`S2dQ2:Q27fgO1O2g0118S2e!s:/O7!vG$!t''12PS2f!t''SQ2b!s%$c!#`6$gQ!sw&8!sc%Q!sr&8!sr93\S2h!sr-!se+9!se19!se-g014hS2i!sj'69S2j!sj%!v`&1SQ1q!sX$6!sV%7ES2k!sV$!sH$!sD'4!sD%8TS2l!sA23!sA%:7S2m!wrMifh!sg'<g01;SS2n!sK$!vk&!u~&!uF&!sQ'5O!#<r'!#35ElQ2Cfj!{d6iO1!s>&!{d5i!{dNn!{dG!x0$jQ!y|3!xy'!x5'7!tH$!x5+!s5&!xt/kQ!yc0!yV-j!yV1j!s`6!yQ:!s`09!s`0i!s`&!yG7j!yG&Q!yB%k!y#+j!yB&Q2l!s<2!#6%$!y8Nlfk!sb'<Q!y3-j!y3%!s,$!u$$!sL'!y31!us+l!vU<k!vU1k!vU3l!vU<!s`09!s`0i!s`&!vU7k!vU1l!v?+k!vU-!s<1!vUTmfl!sb'!vU0k!vU%!s,$!u$$!sL'5!|`NpQ2Cfn!|`6mO1!s>&!|`5m!|`Nr!|`Ln!xE<m!xE1m!xE3o!xE<n!xE1n!xE3o!xE9n!xE1o!x/+n!xE-!s<1!xETpfo!sb'!xE0n!xE%!s,$!u$$!sL'5!{r7p!uq<o!uq1o!uq3p!uq9o!uq1p!u[+o!uq-!s<1!uqTqf!sb+!uq0o!uq%!s,$!u$$!sL'5!{6LtQ2Cfr!{66qO1!s>&!{65q!{6Nv!{6Lr!wa<q!wa1q!wa3s!wa9r!wa1s!wK+r!wa-!s<1!waTtfs!sb'!wa0r!wa%!s,$9!s,$!sL&5!zR0!u5$t!u59s!u51t!tw+s!u5-!s<1!u5Tuft!sb'!u50s!u5%!s,$9!s,$!sL&5!ynJxQ2Cfv!yn6uO1!s>&!yn5u!ynNz!ynG!v}$v!v}9u!v}1w!vg+v!v}-!s<1!v}Txfw!sb'!v}0v!v}%!s,$9!s,$!sL&5!y2-!te$x!tO+w!te-!s<1!teTyfx!sb'!te0w!te%!s,$9!s,$!sL&5!xbH|Q2Cfz!xb6yO1!s>&!xb5y!xbN~!xbG!vU$z!v?+y!vU-{!s<+z!vUW|f{!sb'!vU0z!vU%!s,$9!s,$!sL&5!x:+lf|!tJ+{!tJW}f|!sb'!tJ0{!tJ%!s,$9!s,$!sL&5!wwEp+01AQ2Cf~!wz6}O1!s>&!wz5}!wzMp+01C!w}Glf~!v@+}!v@V!uC$p+01@Q1qf~!vF3~!vF%!s,$9!s,$!sL&5!wh&!t8QB!vZ%1q!t@$!t;2!s:&Q28!s0+9!s0'!sX,5!weGEQ2C!va$!wh5!tU$O1!sD,!wn4!sH&!wqOG!wqG!vIQD!tp%!t],!#{D$1<lS2o!sG$O1Q1!sz'!s6+Q2Xg01>JS2p!t1@!t#&CO1O!w5$!tB%!#]-&!s3$Q!$Bh'DO2S2qQ!sF%!#Yx/p+01F!#hFA!xO0D!xO+D!xO+D!xO+D!xOKI!xO&G!xO9F!xO%G!xO=F!xOQK!xOC!s@%f0Q!wc%F!wc2G!wc'Q!w^IF!w^'H!sd%!w^-GQ!wQ=I!#i\B!t`,H!t`RG!t`'!v-$H!t`/H!t`>J!#j-?!y10H!y1+H!y1+H!y1+H!y1KM!y1&K!y19J!y1%K!y1=J!y1QO!y1K!wB,J!wBRJ!wB'L!u1$!wB/K!wB>M!#kJB!tNKK!tN'!u4$L!tN/L!tN>N!#kw=!xh0L!xh+L!xh+L!xh+L!xhKQ!xh&O!xh9N!xh%O!xh=N!xhQS!~sM!w0KM!w0'O!t^%!w0-O!w0>Q!#m>Ap+01P!sf>R!#m>;!wn0P!wn+P!wn+P!wn+P!wnKU!wn&S!wn9R!wn%S!wn=R!wnQW!wnM!vH$R!vH>U!vHIS!vH+S!vH+S!vH+SO1O5g01?c!#>QB!$^0'ra!#>^-,2HHO<!v8$mQ1nQ1D!sD$O2Q1n!sN&!$W''ZO1S2rO2S2sO2S2tO2S2u!sa-op,1SO2S2v!s5$P!#OO$K!$T]3!s+-2NO1S2wO1S2xO!$On3yO2S2zQ!t=%{O2S2|!t='sQ1o!#iG'!t|$Q1P!#iX+22Q1S!$AW,2S2}O2!sp$O2S2~!u+/!#`T'!sm,!#`e&!s[/30!s[1h!s[3h!tJ1!$?Y'2S31!sm-2!sm1[!sm3!#tT,!s[,3!s[1!#SU%O2S34!s^'!s:&!w74WO1S35O1S36O1S3!$\X$38O2S39!vy%3:O2S3;!t1/g01AES3<!yX$!tl-!s8+Q1Pg01BQS3=g01C1S3>Q2:g01CQQ1q!uq'!tp$?O1S3@!}&&!s?'S3AO2S3BO2S3C!u]+D!tO/E2S3E!tO-s!tO$!s8'!#]3$g01F=!t?3FO2S3G!s{+HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3O!#55%uQ3O!#3~FZ!#3~%X!#3~8W!#3~$X!#3~<W!#3~P\!#J4F!u3$1mQ2|Q3N!u<G^!u<&\!u<9[!u<%\!u<=[!u<Q`!u<G!u3$1mQ2~Q3M!u<Gb!u<&`!u<9_!u<%`!u<=_!u<Qd!u<G!u3$1mQ30Q3L!u<Gf!u<&d!u<9c!u<%d!u<=c!u<Qh!u<F!u3%1mQ32Q3K!u<Gj!u<&h!u<9g!u<%h!u<=g!u<Ql!u<G!u3$1mQ33Q3J!u<Gn!u<&l!u<9k!u<%l!u<=k!u<P20!u<G!u3$1mQ3;Q3I!u<F22!u<%20!u<9o!u<$!sD&!u<8o!u<Q4!u<G!u3$1mQ3DQ3H!u<G6!u<&4!u<823!u<%4!u<<23!u<Q8!u<GDQ3Hg01G\!#BSdnQ1oQ1E!#<O%EQ1DO2O2g01I7!t'i!sN'O2S3PQ1n!s6'Q1K!$hH$3QO2S3R!tC$JV!tC]A!tC'g01L3S3SQ2q!#Du71Q2wO1S3TO1S3UO2S3VO2S3W!tP$MM!tPUPQ1i!s+$!#A0$;O1S3XO1S3Y!$so<!s%%`!#?q$ZO1S3[O1S3\O!#EW-3]O2O2S3^Q1i!uY&S3_!#^|$O0S3`!#]o'3^O2S3a!s-&b!{I$`p,1Sg01PHS3cO2S3d!s=%!#E|,}O2S3e!s='!#EL-S3f!s='!#E-&31O2S3g!s='!#DV-S3h!s='!#D5%g01QRS3iO2S3jQ3`!#C@,!#BS$kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3r!sz$bQ3q!}`G>!}`&<!}`9;!}`%<!}`=;!}`Q@!}`G!u3$1mQ3dQ3p!u<GB!u<&@!u<9?!u<%@!u<=?!u<Q!$kVF!u3%1mQ3eQ3o!u<GF!u<&D!u<9C!u<%D!u<=C!u<Q!$i1F!u3%1mQ3fQ3n!u<GJ!u<&H!u<9G!u<%H!u<=G!u<Q!$g}F!u3%1mQ3gQ3m!u<GN!u<&L!u<9K!u<%L!u<=K!u<QP!u<G!u3$1mQ3hQ3l!u<GR!u<&P!u<9O!u<%P!u<=O!u<QT!u<G!u3$1mQ3jQ3k!u<GV!u<&T!u<9S!u<%T!u<=S!u<QX!u<GjQ3k!t&$Q!%9}<!#9y$+02V!$mm%1R`S3sp+02WO!$mX$1T>S3tQ1w!s;$p,1SQ3c!u;%!s=,!#9r/!sB4f!sB>!#9|,!sB4!#:%,!sB4!#W=&3i!sB%2:!vo$n!#:/+f1O2S3u!#V`$!%$a%3vQ3CO2S3w!#[1$f2O2S3xg01URS3y!t,&\f4f3O4!v}%S3z!w-+000i234len'!w<$3i242P!s2%4!vL%VeS3{!tu+1jQ1d!w+%O2S3|O!sL&X<S3}!w+,!u4-E!u40~!s:$vQ3GO2S40Q!tZ1!tR%!tL/Y_S41!wX53Q1mQ!s?+!$P~0!s?,!#=a/3!#^J%3FO2S42!sK&X!#Xw,3F!z@'!z:%!s$7!|KG[!|K&Y!|K9X!|K%Y!|K=X!|KQ!$`4F!{i%Y!wc%!z5+Z!{d9Z!{d>Z!{d>Z!{d>Z!{d>Z!{d;3uQ3wQ3xQ!{0+_!{0043!yT>Q!zu+ZQ1jQ!zj&Q!ze%Z!ze/3~Q40Q!ssA!yE%Z!zD;Z!zD;Z!zD3!z9+[!z9S!vQ/[!x$9[!x$>[!x$>[!x$>[!x$>[!x$M`!x$14!x$H[!x$5[!x$64!x$E[!x$;[!x$;[!x$<\!x$P!#39F_!#39%]!#398\!#39$]!#39<\!#39P!$g|F!xS+]!z&9^!z&>^!z&>^!z&>^!z&>^!z&Mc!z&15!z&H^!z&5^!z&65!z&E^!z&;^!z&;^!z&<_!z&Q!vO/_!wg>_!wg>_!wg>_!wg>_!wgMd!wg16!wgH_!wg5_!wg66!wgE_!wg;_!wg;_!wg<`!wgN!~iGc!~i&a!~i9`!~i%a!~i=`!~iQe!~iOa!yi>b!yi>b!yi>b!yi>b!yiMg!yi17!yiHb!yi5b!yi67!yiEb!yi;b!yi;b!yi<c!yiO!vM/c!wI>c!wI>c!wI>c!wIMh!wI18!wIHc!wI5c!wI68!wIEc!wI;c!wI;c!wI<d!wIL!~2Gg!~2&e!~29d!~2%e!~2=d!~2Qi!~2Oe!yK>f!yK>f!yK>f!yKMk!yK19!yKHf!yK5f!yK69!yKEf!yK;f!yK;f!yK<g!yKM!vK/g!w'>g!w'>g!w'Ml!w'1:!w'Hg!w'5g!w'6:!w'Eg!w';g!w';g!w'<h!w'J!}NGk!}N&i!}N9h!}N%i!}N=h!}NQm!}NOi!y,>j!y,>j!y,Mo!y,1;!y,Hj!y,5j!y,6;!y,Ej!y,;j!y,;j!y,<k!y,K!vI/k!ve>k!veL30!ve1<!veHk!ve5k!ve6<!veEk!ve;k!ve;k!ve<l!veH!|jGo!|j&m!|j9l!|j%m!|j=l!|jP31!|jOm!xg>n!xgM3!xg1=!xgHn!xg5n!xg6=!xgEn!xg;n!xg;n!xg<o!xgI!vG/o!vGM4!vG1>!vGHo!vG5o!vG6>!vGEo!vG;o!vG;o!vG;30!vGF!|-F33!|-%31!|-830!|-$!sD&!|-730!|-Q5!|-N31!xIM7!xI1?!xIG32!xI432!xI6?!xID32!xI:32!xI:32!xI<3!xIFg01[:!~]'g01\[g01]6!s8'!|1$g01^O!s83_d!s\-`oQ2Mg01bLS4@g01cVg01d`Q1<g01eFO2O1Q2OQ4@O1O3!vD$g01fZ!sw%1g01h:!s2&!td%fIO3!uZ$g01iYS4A!t:-jaS4B!%?7&!s%/gO1S4CO1S4DO1S4EO1S4FO1S4GO1S4Hg01l8S4IO5Q!sv,Q4IQ!sA$mOS4J!$mj&!sF+4Q4BQ4HQ!s\14!s\%Q4JO!$VlF38!|%&6!|%95!|%%6!|%=5!|%Q:!|%F!uC+6!uY87!uY-!ui%!&4p5!uR$!u#%!s_+9Q1PQ1jQ1KQ1!wW$KO2S4LQ4H!$9G'5!sW<!$6^'aO!$6I&4MO2S4N!sf$1S!sbC!$Uc$S4OO1O2S4PQ4H!$VN7yO1S4QO1S4RO1S4SO1S4TO2S4U!t0:3YO2S4V!sv;2!$W7$4W!tM%X!u3$2S4Y!u#=37!sI%Z!sz44S!se'[!se>[!sI%\!se-!vJ%]!s[=4Q!s[%^!s[$K!&&M3!s%D!&7/?!s$%S4_!xPG1Q!&5Z$!s$&2S4`!v{81Q!vs%!sL'a!v1>\O1S4bO2S4c!v4/!s8$d!tc>9O1S4eO2S4f!v7'WO1S4g!sZ;LO2S4h!sR$T!s~>h!u%%i!t[%Q1QQ4aQ1UO2S4jQ1]O2S4k!vJJ8O1S4l!v#/m!s|-d!s|&n!s|&o!{+;8O2S4p!w/:!s+&xO1S4qO1S4r!t>/s!txGXO1S4tO1S4u!xz%vO2S4w!#6a$nbS4xQ4sg01o@S4y!&7n$2S4z!zp>R!sI%{!}0;!u,$!&290O2S4|!t|>;O1S4}O2S4~Q4HQ4xQ4|Q!t],50!u`G!&9h+2S51!vp;!tl$4OO1S52!to053!t3F!wG%S54!s['5!#4-<!t-36!t-=!sv$2S57!st=11!u+$!sy18!sy:4TO2S59!}%/vO2S5:!xE>X!sy%;!s[-!z[$5<!#9|-!v3/f!sX%=!t5/KO2S5>!%Ll0!s$A!#=EF=!#=E%;!#=E8:!#=E$;!#=E<:O!#=EO?!#=EN;Q!#<;><Q!#;q:<Q!#;T$!#;$3<Q!#:u$!#:J3<Q!#::$!#9|3<Q!#9l$!#9`3<Q!#9P$!#8P3<Q!#8+$!#7d3<Q!#7Q$!#7E3<Q!#72$!#7&3<Q!#6w9<Q!#6g$!#6Q3<Q!#6&$!#5l3<Q!#5a$!#513<Q4w!s?$z!s?5{!s?$|!s?5~Q4HQ!#3B3<Q!~{%!~N4<Q!~+%!}_4<Q!}O%!|}4<Q!|r%!|f4<Q!|V%!|J1<Q!|:%!|-R!t#/=!yd<=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd;=!yd8=!ydV!#6jFA!#6j%?!#6j8>!#6j$?!#6j<>!#6jPC!#6jN?!{f<@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f;@!{f8@!{fW!s}/A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH;A!yH8A!yHT!#6-F!%J5%3!%J583!%J5$3!%J5<3!%J5P3G!#6-NC!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J;D!{J8D!{JU!s{/E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,;E!y,8E!y,R!#5OF!%S5%3!%S583!%S5$3!%S5<3!%S5P3K!#5ONG!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/;H!{/8H!{/S!sy/I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj;I!xj8I!xjP!#4qF!%Zu%3!%Zu83!%Zu$3!%Zu<3!%ZuP3O!#4qNK!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl;L!zl8L!zlQ!sw/M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO;M!xO8M!xON!#4;F!%bH%3!%bH83!%bH$3!%bH<3!%bHP3S!#4;NO!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ;P!zQ8P!zQO!su/Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x4;Q!x48Q!x4L!#3]F!%j7%3!%j783!%j7$3!%j7<3!%j7P3W!#3]NS!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z6;T!z68T!z6M!ss/U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq;U!wq8U!wqJ!#3#FY!#3#%W!#3#8V!#3#$W!#3#<V!#3#P[!#3#NW!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys;X!ys8X!ysK!sq/Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV;Y!wV8Y!wVH!~IG]!~I&[!~I9Z!~I%[!~I=Z!~IQ_!~IO[!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX;\!yX8\!yXI!so/]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;;]!w;8]!w;F!}kGa!}k&_!}k9^!}k%_!}k=^!}kQc!}kO_!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=;`!y=8`!y=G!sm/a!vx;a!vx;a!vx;a!vx;a!vx;a!vx;a!vx;a!vx;a!vx;a!vx;a!vx;a!vx8a!vxD!}5Ge!}5&c!}59b!}5%c!}5=b!}5Qg!}5Oc!xz;d!xz;d!xz;d!xz;d!xz;d!xz;d!xz;d!xz;d!xz;d!xz;d!xz;d!xz8d!xzE!sk/e!v];e!v];e!v];e!v];e!v];e!v];e!v];e!v];e!v];e!v];e!v]8e!v]B!|WGi!|W&g!|W9f!|W%g!|W=f!|WQk!|WOg!x_;h!x_;h!x_;h!x_;h!x_;h!x_;h!x_;h!x_;h!x_;h!x_;h!x_8h!x_C!si/i!vB;i!vB;i!vB;i!vB;i!vB;i!vB;i!vB;i!vB;i!vB;i!vB8i!vB@!{yGm!{y&k!{y9j!{y%k!{y=j!{yQo!{yOk!xD;l!xD;l!xD;l!xD;l!xD;l!xD;l!xD;l!xD;l!xD;l!xD8l!xDA!sg/m!v#;m!v#;m!v#;m!v#;m!v#;m!v#;m!v#;m!v#;m!v#8m!v#>!{CF41!{C&o!{C9n!{C%o!{C=n!{CP43!{COo!x%:40!x%:40!x%:40!x%:40!x%:40!x%:40!x%:40!x%:40!x%740!x%?!se/1!ud;1!ud;1!ud;1!ud;1!ud;1!ud;1!ud;1!ud81!ud<!zeG5!ze%43!ze842!ze$!sD&!ze742!zeQ7!zeN43!wf;4!wf;4!wf;4!wf;4!wf;4!wf;4!wf;4!wf84!wf=!sc/5!uI;5!uI;5!uI;5!uI;5!uI;5!uI;5!uI85!uI:!z/G9!z/&7!z/96!z/%7!z/=6!z/Q;!z/O7!wK;8!wK;8!wK;8!wK;8!wK;8!wK;8!wK88!wK;!sa/9!u-;9!u-;9!u-;9!u-;9!u-;9!u-89!u-8!yQG!%$V%4!%$V84!%$V$4!%$V<4!%$VP4!%$VN4;!w0;!${x:4!${x:4!${x:4!${x:4!${x74!${x8!s_0!$w#:4!$w#:4!$w#:4!$w#:4!$w#74!$w#6!xsG!$v_%4!$v_84!$v_$4!$v_<4!$v_P4!$v_N4?!vm;!$r-:4!$r-:4!$r-:4!$r-74!$r-6!s]0!$m6:4!$m6:4!$m6:4!$m674!$m64!x=G!$ln%4!$ln84!$ln$4!$ln<4!$lnP4!$lnN4C!vR;!$h>:4!$h>:4!$h>74!$h>4!s[0!$cF:4!$cF:4!$cF74!$cF2!w_G!$b~%4!$b~84!$b~$4!$b~<4!$b~P4!$b~N4G!v7;!$^N:4!$^N74!$^N2!sY0!$YV:4!$YV74!$YV0!w%G!$Y6%4!$Y684!$Y6$4!$Y6<4!$Y6P4!$Y6N4K!ut;!$T^74!$T^0!sW0!$Of74!$Of-!vKG!$OF%4!$OF84!$OF$4!$OF<4!$OFP4!$OFN4O!uY8!$Jn-g01o^p!&QK%g0218p!&euR!&dl'HO<O!+Au%g022SS5?!%F2$LO2S5@!uZ$g023!+B1$p,3HWF!wZ%1n!%FW+3XO1O1S5!+I+02Q1n!s5,!%G,3!%H%$!+V$'S5B!s,%CO1O2O2g024H!tD;3O!+Cm-2Q1s!s5,!&iL%4eO2S5!&l$%25]!sq8oQ3A!se%3AQ!+_m$g0271!vo^Q2c!'q:&g028OS5Eg029:S5F!sA-!tC%1o!uD'O2S5Gg029RS5Hg02:7S5IQ2:Q5FQ3=Q1sg02:VS5JQ2cQ1og02;8S5K!zT$oO2S5L!'rW'!v>'!sD&!t-,MO<g02;RQ3?O1S5N!ux'@O2S5Og02<7S5P!xm-QQ!'2T%o!s7&R!s4&5!sY$S!{7+000S5Tg02<hS5UQ1SQ1TO2S5V!u['SO2S5W!sr'T!ut,UO2S5X!so1Y!sN'!s\$Zg02=PS5[g02=lS5\!t,%f1O3pB0000i252Ha!|Y$5S5]Q5ZQ5[!si'!t-$^!}0-5S5_Q!tr%2rO2S5`Q!tg+2r!tg+2sO2!td1a!t#&!tO%2r!tO,!tI'b!tI0!sh0!sF$c!tF&1tO2S5d!tF,1t!v/,u!tF3e!tF01t!tF5f!ui1u!tF3g!tF&3!v'$h!tF,3U!tF+3V!tF3i!tF03U!tF5j!tF0!sh0!sF$kg02>PS5l!yi%!tL$mQ2vQ5^!tz'!tD4n!tz&!}t%o!tz,4e!tz+5D!s\3p!tz04e!tz5q!tz0!sh0!sF$rQ5l!%[2'5s!tC'dO2!t|,4n!tF3t!s\$!%\f%5u!sN'a!s\0j!s\3vQ2Og02?AS5wO1g02?mS5xQ!s3&@MS5yQ2:!s3%kS5z!s3'AIS5{g02AmS5|!s;'BXS5}g02C7S5~Q5~g02CWS60g02D7S61!#8#$DbS62!#33'63g02EES64Q!s<&!#3''65O4g02ElS66O7g02FLQ!t;&Q60O2S6!s;$nf0f2Q5KQ2Kg02G`S68O2S69Q1H!s9%H@f0f2O2Q68O3dg02Hl!tM%f1O3O4S6:i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5Gf0i297__arith!s<$9i2:8__sat209!s8$:i2;!s8&10!s8$;i2<!s8'1!s8$<i2=!s8'2!s8$=i2>!s8'3!s8$>i2?!s8'4!s8$?i2@!s8'5!s8$@i2A!s8'6!s8$Ai2B!s8'7!s8$Bi2C!s8'8!s8$Ci2D!s8'!u&%Di2E!s8&2!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H4cstr!s4$HO4Q5EQ5F!++-+bQ4HO1S6;!|G&!#8e%1lO2S6<Q5HQ!#9X0Q5J!#9:4MQ6;Q1l!#9C&lO2O<Q5NQ5OQ5QQ5TQ5VQ5YQ5]Q5_Q5`Q5aQ5bQ5cQ5dQ5eQ5fQ5gQ5hQ5iQ5jQ5kQ5mQ5nQ5oQ5pQ5qQ5rQ5sQ5tQ5uQ!|#$!{m$Q!{u&Q!{p&Q!{k&Q5{!zL+5}Q!{W$Q60Q!{M$Q65Q!{8,lO2O4Q66O7Q67Q6:!vD$!wl%!w`%8Q6<f!w5%!yQ&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$HO4O@g02IKg02JXS6=g02K4S6>Q2:Q2:O2S6?Q2cg02KTQ3!#C\%2sp!#?W0O6S6@g02LmS6A!s`%Q1oQ1oO4S6BO4Q6=Q6?!x++6@Q6BO4O2g02MM!s}$!#@W+!t'4p,2HLO8!#;?&!%}b%!sc$No!scLH!ya$?!%~J+1LO2S6C!#GL$3_Q!'$HP4!$M7%4!$M784!$M7$4!$M7<4!$M7P4!$M7F!'$HS4!$D`%4!$D`84!$D`$4!$D`<4!$D`P4!$D`F!'$HS4!$<g%4!$<g84!$<g$4!$<g<4!$<gP4!$<gF!'$HS4!$5L%4!$5L84!$5L$4!$5L<4!$5LP4!$5LF!'$HS4!$-g%4!$-g84!$-g$4!$-g<4!$-gP4!$-gF!'$HS5!$$`%4!$$`84!$$`$4!$$`<4!$$`P5!$$`F!'$HS5!#{7%5!#{785!#{7$5!#{7<5!#{7P5!#{7F!u3$g02PQ!tp$!#Qs'+054p+04W!#VT,55!%tQ'oO2S6DQ4H!#8O+5g02Qk!sP&6!s>+!#8J%1S!u:&!&00%oO7!s~,6Q!'Wc/tO2S6EQ4D!up,5O1!t1&S>Q2:Q6D!v7$HQ1?Q5x!+ns$6FO1S6Gg02SZS6H!t&&8Q1Of0O1Q4HO4g02T`S6IQ6Fg02UB!u702O2S6JO3i2I1z!vA$If1p,1Sg02V?S6Kp!,78$6Q1HQ6GQ!t1+7!,7T'!t3$Q6JO3g02V`!u6,!'Yh$6L!vX$g02WBS6M!xM&!s<%3g02WeS6N!s6&2O2Q6N!sh,!,A<$6O!sB$Q2KQ!sf+!sI+9!y5-!zLE?!zL&=!zL4KQ1=f2!,1X6!%z/&11Q2AO1S6PO!%z7-1S6Q!,/C$6R!se4!&-7'2Q!s]5!,/z%6Tn010!s#$20000!tn,!{v8<!sc%U!{yMA!{yD1!t33!#w`+S6Vg02XBS6Wg02XcS6Xg02Z1S6Y!xx&<g02[=S6Zp+05>g02\GS6[Q2:Q2MQ2:!{m$!s0$Q1j!s9'!'HY%!s=%!{k+!sL&!tS';!u`%\Q2OQ2:O1O3!s$'g02\dS6]!s0$^1S6^g02_:S6_O4S6`O3S6ag02`DS6bg02aRS6cg02b`S6d!&<h6!s%U6;O1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|!#[}$6}Q1]!tZ$!#_&$cnS6~Q1oO1O4S70Q2MQ!wo$e<S71Q2Qg02fJS72Q!sL&Q!sT-3!sT%Q6bQ6|Q1oQ4HQ!vF/!tG$74O1S75O1S76O1S77O4S78!s`&!t1'g<S79Q77!t+/:!sJ/Q72g02gnS7;Q1TQ77O2S7<!sU/=!t[-cg02i<S7>!sy't!#aK$TO2S7?!uw-!sg/@!t>'!uM-77Q1tQ4D!uM&!u8%AO1S7BO4S7C!tq,68Q79Q7;Q4}g02jJQ1tQ7BO2S7DO2S7E!t8/FQ2OQ6XO1O3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7Ng02kXS7!&Ea%5<!|%%yp,1Sp+02O!#PC&P!#J@17PQ34Q!#b8'6CO2S7Q!~-+000S7R!#Pzvp-0!}W$!#Q$0g02m4S7SQ2:f1O2S7TQ!#Yw+mRS7U!#Q76g02n6S7V!#QS7!#Qj@3g02nZS7Wg02oAS7XQ2:Q13O2S7Y!#Qw%S7Zg02odS7[!sp7f3O6S7\O7S7]Q2]Q5~O1Q7ZO8!#RW:i2J4__x1pB012Ji2K4__p!s4%KS7^!v7&!#j@&f0O2S7_!v+%`!s:&!s3$a!#6t,J!s+$KS7bf0Q2{!xe&3aO!#YE$!#Shwi2L!#Xa&!t4%L!s+$H!z%&7PQ!yPy!#WLa3!#WL+2yO2S7c!#WOB!#TH%yO2!#WW~!s+$!va&S7d!vd1!#i/$KQ4uO1S7eO2S7f!#es+7!#es+!#q3$!sH%g!#d$17h!#e~/7!#e~47i!#e~/!sh0!sF$j!~iz!s%%!wZ$!~r630HS7kQ2:!xY'f1Q!s6%!s+&SQ2:f2O2S7lf2!sK'O4!s2/S7mO4S7n!y<+!#3Q:30fS7o!yX8!#3h9!~v:4O6S7p!zL@g031JS7q!u;$YQ7cO3S7rQ7W!#_,&]O2S7s!z_&O7!tPR5O6S7t!{vA!t=$g031mS7u!|/$!tH%SO2S7vQ10Q3T!#9}$w!tU+O7!#5?+U!vHO!}PA!#j&'2!s%O1!s%Q!#{,$!s$_S7xO2S7y!vV%2PS7z!vg$!#91$`O2Q!x?%!uF&iO2S7{!s:03YO2!s1']O2O3O3S7|O3S7}!#9j'~!xC;6O6S80O7S81!wL+!xPEQ!xK%!x@%4u!x@$8!#ey&O8!#:L<!#:D&M4__x!#IM$M!#:J$i2N4__p!s:%Ni2O4__p3!s4$OS83!~42g0333S84Q1mf!+%0%f0!#7$$85!{O$O2Q1mf3Q1nQ85Q3VO!$5\'1nQ7xQ1df2Q3^O2O2S86f5O2S87!sp&2!sp$Q!#5I2!#;b,M!#;h$!s+$N!s+$OS88f0Q3WQ1nQ3Sp!+07$89Q2v!#e@&Sp+03?p+03GO!v-%!#8I}i2P!#<>&!#oY$Pi2Q!s8'!#oY$Q!s+$!#<P~!#<P%!#7'3Q!#Bh+!~;X7Y!zC$!#B2'8:!sVD64Q7r!#5Q+!z^@Q!#Ah&f0f0O2S8;Q1sf0Q85!#QC$112Jf0!#VS$!s^$!#=Y~!#=Y$8<O:Q2=Q6FQ6F!#Ss%!#X4-=Q1OQ1Pg033MS8=Q!#RC$?Q!#R>^6U!#R/4Q6]O3Q6^Q6_O4S8>Q6}O2!}#%!+yd'O4Q6IQ6F!vZ%?!$3Y+34WS8@f0O1Q8=Q8>!#Kj'2S8AO3S8BO2i2R2bs!wN$RO2eQ!#Tl+Q6`Q70O4eQ6WQ6XQ6aQ73Q7MQ5L!#Ul%8=Q6`!s{/CQ8CO3!sk43O4eS8D!sn-8Q7Lg035TS8E!vI+!w7@>Q1Of1!#\C&!u\,Q!uW&!#]O'3S8F!#Wh%R!s-&Ig0362S8G!#Mv/!#^+,!s/+f4Q!t_$!s@-:!t6&!sI+0O!#5}$IS8!~&~!~&H!};Bg037FS8I!}p,!}>AS8J!uf+!}A$3!}2%S8Kf0!w$,1S8!|5%!}=~!}='M!#um0RQ1SQ22Q1LQ3=!#}9$8NO2S8OO2S8PO2S8Qg037mS8R!s],8PQ5EQ1mQ34Q1s!s>/O2S8SO2S8T!sE6!t</1LO2S8UO2S8VO2S8WO2S8Xg038PS8YQ34Q8S!s+$Wg0399S8ZQ34Q34Q5Kp-0Q34O2O3Q5!y`%:!t5$:f!#I/$!$</$!#<T%9_Q1sf1f0O2O1i2S1y!sJ$S!sP%S8[!zr5!$#E%!#f8+Q8PQ8Vg03:=S8\!t@&!s%/1R!tL/!s19!sJ$Q2:!t+%g03:cS8]!tv+;FS8^Q1R!ty&4O2i2T1m!sc$Ti2U1n!s1$US8_Q1SQ1S!$%;&!w4$`Q8OQ8UQ!tl8!ta<!s1/2!tl/Q!tg'Q8^Q22!tb,!t]%!tX'a!x7%!tX'!x@$bQ8NQ1Lg03;jS8c!$'\%!s%%3=Q3=!tO:5I!sm&3=f0O1!t9&2S8dQ4HQ1LQ8bO<OBOBO<O6S8e!#3/xUQ1SQ!zT%!#P_,8!$9P+8!$8228g!#PT/8!$9P48h!#PT/8!$9P28i!#?SN!#K#O7Z!#5$A!#N%&!#HL%8O2S8jO3S8k!#GK21Z!#8Y$l!#@A'm!#Lf-!tNZ!#@e$!t5+<O3S8n!#@s'S8o!#HXBS8p!z:$mQ7_!#Gm'!u>%q!+JY$8r!#G\$7a!~g$!$Gv&}O2S8!+HM$8t!#GE-S8u!#7B,p+03OO!$4R$!#7D~B212P!s+$!#FS%O4O3O6O8Q6DQ!#rz,!#AxD!#@$&|O2!#rG$!#=x;!sO%77O2S8vO3!#=z+!#?V38!#@C0:Q7K!#HC~!#HCFU!#SXU3!z+$!#HC+w!z~'g03<OS8x!#I?W8IQ63!sz+yO6S8z!zuE{!zu$s!#cY%!#>a%!#rg$g03=3S8|!#3h&}!z]1~!z]-ff!zZ~!zZ/H!+[_%!#E{'77O2Q8CO3O1!yE4:!yE1=Q7JfT!sd1<!sd&!sb4=!sb1@Q7IQ!#l6+!#=:+38Q6Ep+02;!zH~!zH%7^Q7bf0Q3:!~u0M!#gt~!s+$!#gh~!#ghq8j!#g]H38!#g]~!#g]190!vY07fQ7hQ7iQ!#f6~!#f6;Q!#eCCQ!#e>Q!#d{@Q!#=Z%!#d]Et!soH!#cwN!#_sJ!t%%!#_`M!s+$!#_X%!s+$N!s+$OS91!wF3!#_C,8q!#_93q!#_9+!#^u,38!#^uT92!#^u,!#JT,S93Q34!$_7$!#3>,2k!#_#~!#_#,!s+$!#?:/!#^g~!#^g~!#E~21tO2S94O3S95!#<g&96!soA95Q64Q8k!#_$T!#E&$!tB%7O2S98Q1sQ97Q8q!#_4+Q!#Tp~!#Tp/99!#_/G!#Cd&?!#]t68?O3Q8B!#Cx=@!#]=3HQ!#\_/CQ7GQ!#[G+Q!$;X$6\Q6\f5!#[:%6\Q!#[4'6U!#[-+!zF~!zF%8JQ8Kf0!$4O+LO1O1S9:!#cu~!#cu-Q5?Q6\!#YU3DO1S9;O2S9<O2S9=O2Q8RQ6\Q9=!#YG%!$,N%\O2S9>Q1s!sC%O2S9!x7$mQ!s<+!t&/24O2S9@O2S9AO2S9BO2Q8YQ9>Q9?!s+$BQ8Z!s/$>!#Y6%9>!#Y6A8[!x;%!#TD%6\O2Q9=Q9AQ!#XP^!#Wc'8`Q9<Q9@!#WX_!#W#'8bQ9;Q24Q!#VoM8dQ4DQ24!#[4&4O2!#V_$S9CO<O6!zcmUQ1SQ!wd%D!#VS+9@!#VS'9A!#VS19E!#VS/9@!#VS39F!#VS/!sh0!sF$G!#Mop!#U7i0Q1!#kT$!#7\&HO7S9I!#>k'9I!#MPC9!#7B&7_!#o;$1uO2S9KO2S9L!#U?/u!#7E%!#MR+9M!~s/N!~s%Np+05FO2S9O!t7$!#U=~!#U=<!#7xFvQ1t!#U#$D!#U#>BO2!#T|?C!#8&0!$;c'!#7\55?f0Q8s!#VI$!#7d&!sM4f0!$EW$9P!sH%S9Q!#81~!$;6<!{/F8y!$'3C!$9n+8y!#EhIKS9R!ta&9P!zC%f2O2S9S!v@&!v_'!#E+7KS9Tf0Q1sQ9:!zu$Q9:fAp+05DO!#{B$!#:O~!#:O-!xY$!#:1$8s!#5Xq4}O2S9U!$u[,}!#e,+sO2S9V!#5[0W!$u^0}!#5[4X!#e00!sk$Y!#5^0Z!#5^p!#4Z,!#b{D!x}$LQ!#b>0Q!#3m~!#3m;3O6g03=PS9[Q1t!#?G%\g03>^S9]!s9%!#Vf~!#Vfj94!#VfH1t!#Vf~!#Vf2^!$J-&!$??$dQ1t!$y|,9_O2S9!%&x,9_!$?G1!sH%a!#>D2b!#>D0_!{g5c!#>D0a!#>D2d!#7$~!#7$~!#7$&!#PBUg03@2Q2:!#?]0YO1O3S9eO2!$0H/!#@MF9e!#XH+!#8]Kf!#8]+9S!#IP$g03@U!+y\,Y!y4%gO1f2!y#$f2Q9g!#@C/!#8v3h!#8v%N!#8v%NfC!#@M$!#8v~!#8v+!#@J26!#fT0E!#fT:FO4eg03A2S9i!#?^$O2O6!s$3g03ASS9j!sa/!$UF%0Q7NO3O4S9keQ9kg03B`S9l!sr$!t9'=Q8>O3S9m!s['F!s/'C!$Vh2!$Vz+!$Wl&!$XL+8!sS40!#AX&!$2e+!s$%S9nO3S9of0O4Q!u-+=Q8>Q9oO4S9peQ9pg03D4S9qQ!$`|$!$`y$@!-j?&L!$b:$9rO2S9sQ!-yH$m!sR9b!sR&tO2S9uQ1cO3S9v!sU52HO2S9w!-l-$9x!sv<l!sv&yO2S9z!-w|,S9{Q5[O2S9|O2S9}O2p+059Q9qQ9vQ9}p+058!s4$xQ9|p+057!s4${Q5[p!$jQ$MO4!s$%!tL,9sQ1OQ!$7C'@Q!$b[g=!#I=$~!$7RB:0Q7>Q6}Q6~!-|_$:1O2S:2O2!,g1&!tt&u!tt&:0Q:1!sD4w!sD,6dQ74O1S:3!sL4z!sL-|O2S:4!sG$5[!#bR$O2S:5eQ:5eg03DOS:6Q:0!x&&MQ6!,E?$3E]S:7O2S:8Q!%%_$:7Q1LQ:2O4Q2MQ!s=0bQ:1!s=6SQ:3!s=6lQ6|O4Q2OQ:8!vP,S:9O3S::eQ::Q9qQ1mQ2vQ1sp!'f66!s%~!s%K5CO!$J}D:;!sKE!s$?S:<O1S:=O2S:>O2S:!-l^$!,5/'jO2S:@Q1sQ1jQ!sM%AO2S:B!sM&3P!v`$!,4A,xO1S:CO2S:DO2S:E!sO'!$5C0!sq%FO2S:G!t@1!{_'>!tm%HO2S:IQ1sQ:HQ1KQ:;O1S:JO2S:KO2S:L!~$%:MO2S:NO2S:OO2Q9qQ2vQ:>!#v<~!#v</!$_,+d!#v7~!#v7~!#v72!#A9[!#YD:\!#?uArQ7WQ!$0Q'O7S:P!$QkIY!$`5+!yo%Q!#Yy&:R!#@aI:S!$dz'f1Q!$Pe$!,Q7%:T!#Yi$!t%%U!#@G5:Vf0Q2v!xq~!xq9O4Q9qQ:BQ:O!s/$@Q:A!y,~!y,x!xHA|!#FN07\!#wD,!#MgB7WQ!$Yd%YQ7{O3S:W!#w0'!y&IX!$j~/3^f0O2f!,YC&oQ1df1!$ZR$:Y!#_r0!y-'Zf0Q2t!+1['h!~z~!~z~!~z~!~zKY!~z2!xsI:WQ64Q!~l+!xeK[!~i1f0!~h&Q1sQ:Y!~f$!x[7\f0!y=%!x^$O2S:]!xh~!xh:!~q&EQ:NQ9qQ3PQ:D!$2b~!$2b0R!%^m'+03I!{T~!{T~!{T~!{TP!$EL%Q!%LK'!{\K!#;U/C!se,!{dJ^!{d4!tR$2!#;K%C!{c9_f0Q3P!xm~!xm=!{Y&GQ:M!{Y$4Q:F!$;=~!$;=>P!{Z~!{Z~!{Z~!{Z,8mO7S:`!{'+!#BzLa!zQ/8rO2S:bQ!#Bh8cf0Q34!wZ~!wZ>!zG&LQ5[!s/$IQ:K!zG~!zG11s!#MR+O!#MR$d!#_,$:dp+05G!zX~!zX~!zX~!zX,9H!#6ZWJ!#6ZSe!{//9K!#6S'J!#6S8f!#?8$1oQ:d!x7~!x7:O4!#]~,!#^$%!,x+'3FkS:g!#^&%A!#^&_:H!#]sChQ6{O2S:i!#Bc%iQ:=!$x?'!#V9&:gQ:hQ74O2S:j!sO&j!sO>5O2S:k!sO&k!#;q$!sO86O2S:l!sO&l!sx>AO2S:m!sO&m!y7%2!#^U,O2S:neQ:neg03H5S:oQ:h!#^R%5IQ2:O2S:pQ6A!$1^%6{Q:=O4S:qQ2MQ!s@/74!s@&r!s@45Q:CO4S:s!s@46!sZ&t!s@4AQ:JO4S:uQ2OQ:pO1S:v!#g/,:wO2S:xeQ:xQ1MQ5[eQ5[eS:yg03IDS:z!xv&B!#czh?!#4m${!y,D|Q:vO2S:}eQ:}Q9qg03JSS:~!#hy%A!te&C!tei@O1!+^}$!tb?;0Q6Ag03KaS;1Q2Kg03LmS;2Q!%Fh$1!+UC$!/dX$;3O3S;4Q2QO4S;5O4S;6Q1mQ!u7-!su$Q!sp$Q;2!%FV%1LO3S;7!s^&8O4S;9!s^A!%E<$!t>%:!s^&;O4S;<!s^B7!#x;%3ZO1S;=O3S;>!sf&?O4S;@!#_e$;AO2S;B!#_`$!#R{%^O2S;C!s4$PQ1VQ;3O2!$$T$;!#KX1!#8l-!#8~$!#8r-!#8Z$!#8x:!#8r;!#8u&!$P|8!%7w,!%85&3!s<'lf3!%7q+O4!%8N'!sO3!s6-SQ2:f3O2S;E!#6'$S;F!#:,C!$`3X7W!%2\&eO2S;G!#^$&;H!#yoB!t$G!#yK-!/f_&O3S;I!#Yx&!t2+ZO8S;JO8!#{5CV!u]bXO2S;K!#[H't!%8_[;HQ80!#\-Q!%;t'sO3S;L!#>,'O8S;M!$T=Hi2V4__x!$8n$V!#>H$!s+$NS;N!zg37a!&#4'f2O2S;O!$%e%;P!s/%!#9j'!z,%Qf4!#:%$;Qf6O2S;!%Ms&1Pf3!$U,%!$&U/;S!#?O3!$Te$V!#?[$!s+$NS;Tf0Q2{!#LM/,1SQ1Vf9p+03Rp+03fO!%{,$!#?p~B212Hg03N9S;Up!&,3';V!$eI+1!%\2$S;WO1S;X!s<%!sQ%PQ22!sF$VO2Q!&:M&!sf$Y!%\9+S;Zg03NZS;[!sG-\Q5X!#=w+;Y!#=l$;Y!sE$!vs'S;]g03OAS;^!sa-_Q1s!td&2S;`!sl$!s7$!sl%n!sl$o!sl/ag03OhS;b!sl-cQ;W!uX'V!$;g,S;dg03PNS;e!sT-f!sT,;Yp,1S!sU,gQ1V!s>%!s+$U!#;#+1LO2S;h!vi-!%cU$S;iO1S;j!s<&!sV,P!%$-&Q!sk3kO2Q6C!vs/lQ;[!sL3!-C?&!s4%nQ1mQ7QQ1sQ6C!s:$!v0,oQ;^!sd3p!sd$!%e8$S;q!vv'L!tG$Q1n!sl$!vv0rQ;b!sl3sQ;i!vH'k!vv0tQ;e!sT3u!sT,6C!sC+!sZ,vQ;k!sC':Q!za'!sa$wQ!v`'!zK/LQ!/~H$!sK&xO2Q5@!vV/yQ!zF'!sG$zQ!vF%5SQ1sQ5@!vF2{Q!z9'!sT$|Q!v6/5@!v6%!&B{$!s\-}Q!z%'!s\$~!v1-x!v1/<0Q!y|'LO2S<1!sO,5@!y|0<2Q;x!s>%!s+$!$8@$!#O^Q9UQ9WQ9XQ!$@#0!$cB'!$gk3!s%%MQ5wg03Q4S<3g03Q`S<4!$#J$RIS<5Q2:Q4EO2S<6Q!s?'S2S<7!s1&[!sG$!+hF'<8Q!sZ&DO2S<9O3S<:!s_%!s?'CO2S<;g03T<S<<!sm%TeQ2!%'m%<=!sO&2cO2O3S<>O3S<?O3O3g03UNS<@O2S<A!u0%Q<A!#@-&O3O3!#@2?4!s6&;Ef4!#@27!s[72!#@-%4O2S<BO4!sa/S<C!sp1!#@Dy64Q!#?&'S<D!$:`^!#>\0zO2S<E!t$+FQ80O7O8S<G!#>dC!$<o9!${-U;I!${-/O6S<H!#?MH;GQ8I!#?M$g03V:S<I!sw&7YO3S<JQ<EO3S<K!#Vg+!uMC!%VMf!u9$L!#XYAq!u7&7cO3S<M!$p^/S<N!%V@S8O6S<O!tCA!t5&!$p|&S<P!%UxG!v2g9O6S<Q!v2G7}Q7|O3S<R!v22S!v2T:O6S<T!v2BR!v22U!%Y+]!%Ub<;O6S<V!#^gK!$nS0;3O2O!}n$!%40'S<WO8!s$'!$u-KVi2W4__x4!s4$W!#Gu-!s+$Oi2X4__p!sF%Xi2Y4__p5!s4$Yi2Z4__p6!s4$Z!#9MA!#D,,f4O2f5!#<,'<XQ;WQ!%,Y'<Y!#;Y$f4!#EG'f2!sW%S<Z!#;h&!$vp%!$vL&4!%W5$<[!$vz,8Q1nQ<[!$vz,!sY$:!#SJ&df4!-?G$<\!s-&]!sd-;!sd$]!%Ws85!%Ws%f=O!%X_&5!#T@+!tp%!s+>!#JI6W!#JO-!s+$O!s+$X!s+$Y!s+$Z!$xK-3aO2S<!&LZ&!s4%_Q89!$<5$fL!#FH$<`fLp!&?#&fMfQfRp+03Tp+03Xp+03\O!#Jj$!#K<pHi2[2r!$og$[i2\2q!s2%\i2]3H!&I`%]i2^3H!&J#%^i2_3H!&JF%_i2`3H!&Je%`i2a2H!tn%ai2b2r!s>%bi2c2q!s2%ci2d2H!#MV$di2e2H!{X%ei2f2H!{j%fi2g2H!%Z+$gi2h2H!$L6$!&L?$0i2i1q!s1$ii2j2H!tr%ji2k2H!tq%ki2l2H!tp%li2m2H!tK%mi2n1H!s1$n!#fW%!#PC%Q8=Q;0Q6}O2S<a!yt+!z>$<a!yH,O2eg03V]S<bQ;0Q;4O2eQ2Kp-0g03WhS<c!#\3&5O3S<dg03XES<e!#\W,g03YOS<f!sO0gO4Q!sy%<gO2!&,#,101eQ;6eQ9qQ;9Q;BQ!%T9/!%@1,!#F,'!#\[$<hO!%S]%S<i!$=o%<h!$=o~!$=o9f!#q7~!#q7w!#H]9!#qCg!$=2K!%$k1LO2S<jO3S<k!#9D/!#q8I<l!u$&:T!#5]%1!yB,!#5E3KS<m!$=0/!$1=~!$1=-!$VH1!%E}1!}f6|O2S<n!#OL%!}f'n!uQ,O2e!|f&;7!}a+Q!}\,8O3S<oQ!}W0Q!}R,!sE$p!}R,p!}R69!}R%<Q;A!#g+,PQ1QQ6E!#8&%!%30$S<rO2S<s!tv'q!#gB,<t!#gBN!}QMl!tS,!&_b&6EO2S<!&bA,<q!#^k1<w!#g{N!#fq~!#H;%KQ94O3S<x!#ee2!#e`/!#bxJ!#B/$!#Ay-S<y!u\3!x6'f2!$v^$2Q!#bi'!#b&I<z!#b&8<qf3p+03!|h$g!#b&~!#b&,!|h%HQ;U!y#,{Q!#al&!s:$!#ak&<qO2Q5?!sN,|!#ZE,<}Q;[!sA,~!#ad/<|!#ad$<|!#ad0=0Q;^!s[+=1Q!#aS-!s[%n!s[$!#ZK-=2Q;b!s[,3!#`w+<q!#ZJ-=4Q;e!sN,5!sN-|Q6E!sN,6Q<q!s=&2:Q;hQ;lQ;mQ;oQ;pQ;rQ;sQ;tQ;uQ!#]s2wQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q!#[D~!#[D-Q!#[>3Q<3!#Z:&9!s/'7!s+$8Q<;O3S=7!#ZZ/2gO2S=8Q<>!#wd%<@O2S=9!st&=9!#Z&=!&+?2<C!#Z/'!#Z?+!#r`&!~jC!#WG[!#VYJ<xQ8IQ!#V8{!#UuIKQ8jO3S=:!#Ri0=;!#Ri<!#UZB!sr&!#RN'=<!#RN`<Q!sd-!#QK+!#6@Q!#QA5!s+$X!z~<<XQ!#PI&!#Ox$1tO2Q!#P@=38O2S==!#P@2==!#OZ5<\O2f:!#OS'4!#OSG!#OMO!#OA$93Q34Q<`fL!#8',!#Nx/@!#Ns$!#7m$!#Nsq!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!&s_$g!s+$!#Ms%!s+$i!s+$j!s+$k!s+$l!s+$m!s+$!#MQ87?O2S=>!#MQ0=>!#MQ/!#Bi&:!#Bi6;O3S=?!#Bi;!sE$@!#Bi'=@!#Bi5<!#Bi$@!$?/%<!/6N%!#oB+;=!#BN&=!$[7~!$[7a]!#}AN!%Ks'!#J$I=B!tg&!&F#&!#J'%tO2!#J$7=C!$H|4R!#O9~!#O9~!#O9x`!#aQX=!#aQ3!x1KD!#O3&b!#5=%!{@-!x17E!$IS4T!#O8~!#O8=!#3?57O2S=F!#H4&!#3?%F!uH,!#3?,>!#3?6?O3S=G!#3?;!sE$H!#3?+H!#3?5@e!$C9,g03YlS=I!su/!$?R$!sx$O2S=JQ;5Q2MQ=JQ;8!s/';!s/'?Q2OQ=J!$vA,=KO4S=LeQ=LQ6WQ6>Q6>Q:7Q2:O2S=MQ5IO2S=NQ=NQ6>Q!s7$p-0f0!sM+p-0f1g03[;S=O!&c^%6AQ1=Q5I!%TI+!$=M$I!$=MhFO1O1S=P!$=PB=Qf1O2!&%A$f!&#J%o1si2p1kn200112S00012112o12pi2q1a!s?&q!s?'S12U!{D$qS=RQ6A!uz%Q6A!uu%!$>D$O4!%Vl+S=!uM$=N!sS7|Q1oO4Q4HO4S=T!sN<7?!s{4U!sS=7Q1tO4Q4DO4S=V!xQ$NO1S=WO3S=XO3S=YO3S=Zg03\FS=[!wl&1^!#i:$Q1QQ1dQ2z!%7j,=\!#K{%]!$0x$!s@-^Q1^!&]u'3=!tr+1S=_g03]WS=`!%Ps%=_O2S=a!#`i~u!%<Wd5Q7WQ6!#:K&!%<W<!'ES+!v++!%<a~!%<a/=bQ;VQ;ZQ;\Q;]Q;_Q;aQ;cQ;dQ;fQ!$2o4!x-+c!#SP+=\!#SP+=]!#SP$!sN+d!#SP,=eQ;[!sA,f!#SP/=d!#SP$=d!#SP1gQ;^!s[,h!#SP/!s[%n!s[$!#SP/iQ;b!s[,j!#S$+=]!#SP/kQ;e!sN,l!sN-dQ=\!sN,mQ=]!s=&!#SP~!#SPS!#SD6Q!#SA/!#SG76!#SP3;!#SY2=8O3S=n!#SE'!#SG%!#S;+!$-=?2!$G_:SQ2:f5O2S=oO4f6!$,v,=p!$Gh56!$/C:!sn$6O2S=qO4S=r!sq1s!$-_]!$-2D!#QmB!$-/%1Q4q!#51$t!$/</!#TPG!#Uh`!$zl%q!t\,2NO2S=uQ7cO3Q65O3S=v!$,g'Q!$,b+!u1%2!#7<'wO3S=xQ=t!%\['!u3]!$2'l4rO2S=y!#Un'zQ<QO7O8S={!vx~Q2:Q=u!vT-JQ=yO3S=|!v9M!uoV7yQ!%$/';GQ7|!%a-+=}Q<T!&8ND!t,@;LQ7WQ!$Kx'!#[2GL!yY$!#h},L!z''!tt$=wQ7Y!y~&!yN,7S=~!$+6V!#Yk$i2r4__x!$'f$ri2s4__x!$'f$s!#Z/5!#5c=5X!#Yc%sf6!#9b/!#ZC,d!$%n$2y!#@2-!#;,'f3O2S>0f7!#:{+!$+s/7O2S>1f:!t#4f7!sj,4O2S>2f8!sj-!$'N-6!$'N&<!#[3'!ta$1]O2S>3Q>3!#JY'>3!tr1>3!#B_$f6f5!u6/!s$%!#[\=!#[bB!12F$s!#[n4!$+'%sfQ!vo$!u}&JO2S>4fJ!0nC$!#[s$KfRfOfPfVfWp+03bO!#@T$!#@xdHi2t2r!$%D$ti2u2q!s2%ui2v3H!'M=%vi2w3H!'M\%wi2x3H!'M{%xi2y3H!'NB%yi2z3H!'Na%z!s+$!#\i~!#\i@:Q!#LnCD!#LnhA!$c=F>5!$+b$>6!zI&7!%{Y-O2S>8eQ!s&'6WQ=NQ=RQ=TQ=Y!$'O0!uL7!'7%'!$'P&Q!#Jt&!s\%y!s,$4HQ8Ng03_!&M='NO2!#J'~!#J'j<j!#J'NL!#I~~!#I~0!v[~!v[&!&-PV!&edB!$+G$!&edR8;!#6J%0!$%k%!&ec~!&ec?O:!$'u0S>9!~J?>5!$++$>!'_W%>;!|;+S><eQ!s&'!}',UQ=X!|P+Q!$'$$!$W\+UO2S>!#mz$S>>!#Tb/39!#TH,>?!sR&@Q>=!#Tb/>AQ<r!#Tb'=_g03`\S>BQ=aQ=b!$\/0!sh$C!#PD+!$[q2U!t'%!&^T/!sZ$D!#PP,>E!$[q0!sG$F!#PV/>D!#PV$>D!#PV0>G!$[n0!sa$H!#P\/!sa%n!sa$!#P\->I!$[c0!sa$J!#P:+>=!#Pb->K!$[c0!sT$L!sT-D!$[c4>MQ>=!sC':Q<{Q<}Q<~Q=0Q=1Q=2Q=3Q=4Q=5Q!#}j2UQ!we+N!v{,>?!vu-@!vu%!sN+O!vo/PQ;[!sA,Q!vi1O!vi&O!vi2RQ;^!s[,S!vc1O!vc&O!vc2TQ;b!s[,U!v/-@!v]0VQ;e!sN,W!sN-OQ>?!sN,XQ>@!s=&!#TA~!#TA{!#TM=5!t|$;O2S>Y!$\>0HO2S>Z!s:1GO2S>[!$%I36O3Q<>O3S>\!#Tn/!$^B%b?S>]!s[4!tH%eO2S>^O!t^14FO2S>_!#VA+=n!s~'!sO+>!u81fO2S>`!#Vs3:!#Vs,<!s/$!$^E'!'zf&O3S>a!#?i,<@O2!#V{-!#V}9!#U}0!s66SQ2:f8O2S>bO4O4!#WN9:Q=qO4!sf<:O2S>c!#jY$!$_67=of!s\+!sn>9O2S>d!sl$3!#X6?7O2S>e!sp$!s|+!#X0]!$]OV<j!$]O2>f!#W2I!#T`$lO2S>g!#Vq2<j!sF'tO2S>hO3Q=y!#Vi~!#Vi&!$Wa9<O6S>i!#Z}I35!#;L$j!$c;0>k!#[$~!#[$5>gQ8j!#Zu&>l!#Zu<1!#=O'mO3S>nQ>j!#Zu~!#ZuS36O2S>o!vg+!&S`A>o!w?2q!w?~!w?+!w9'94O3S>r!w4,=xQ>oO3S>s!vq~!vqM=t!v6+t!{U;=O6S>u!vT~!vT'!~X0JQ=tO3S>v!vFL!#_y@y!&fz0>w!#_l~!t@$u!#_l/>x!v~;>O6S>y!#`/g!yz&w!%,7$>z!#`=M>z!#`=@>m!#`=8>{!#`=+!$;2_r!#`5$i2{4__x7!s4${i2|4__x!s`%|i2}4__x9!s4$}i2~5__x1!&0o$~!#`nP!s%/;i!$eT+>|!#_k%5!#GC&Lf:O2f6!#`T2f<Q1sf:!#Fs/!#aR27!&]:$!#aR55O2f;O2S>}!#aR7!+%o$f;!t+;Pf9!+6y%!sw'6O2S>~f<!#bK9<O2fA!#bH4;!sg,7O2S?0f=!#bH-!sJ$<Q1oO3S?1!#bX/;!#bX&D!#bX-9!#P7$?2Q1Pf!'I:%?!#bb+?!#bb1!sN$!st$f9!#bbU!#bz`{!s+$|!s+$}!s+$~!#c:=X!wQ$Q>4fDfJfQfXfC!$@01KfRfYfI!#c?&f]f^p+01Jp+03iO!#U0$!#cHf302r3pB2130i312q!s2%1i323H!'W4$32i333H!+0|$33i343H!+1C$34i353H!#b3$35i363H!+2%$3!}_%!+4a$u!s+$v!s+$w!s+$x!s+$y!s+$!#cr~!#crc>5!$Ai$?4!z<&5!#bX1?6eQ!s&'!#XS+VQ=W!#XS+!#TF'38!&^j%9;g03bk!#b%%9;!#b%~!#b%l!'[1%!um$7!#b4M24!#b4~!#b4~!#b4j!&hpB!#;`$95Q?7!$?S%!&h{Q9!w7%PQ97!w5$!&ho~!&ho<O:S?8!|]C7O2S?!#9f$S?:!&Wx%O2S?;eQ!s&'9i!|X%!&>h+g03dMS?<!t%&>!$=o$NQ=SQ=ZO3S?=O3S?>eQ?>Q5KQ5x!$8F$??Q?=O2S?@Q1HQ??g03eYS?AQ1wg03ffS?!/1[07AO1S?!&3b%S?DQ68Q2MQ2KQ2Q!s/E68Q2OQ2K!#o0-S?EQ2MQ1?Q:7O1Q6IQ:!'q0+2S?F!sD577!#Y&$!s<'!sJ8B!#WA$!s<&!$@T,?Gg03h@S?HQ2BQ:9Q:wQ3!+<T$!#qa`B!#qa8S?IO2Q=KO5O7Q!wM%JdQ?Jg03iRS?Kp,2fxQ1wQ?BQ?DQ?EQ?G!te&=Kp+05F!tgcC!tg;LQ6]!#sK$Q!0;A&5DQ2Dg03jcS?MQ6~Q6QO1S?NQ2M!w_$d!+Db%!s4+!$=h&!s9&:3!sB,4C!sP/4D!s40E!s40F!s40G!su,2!s='|!s/&7D!s8'!'xR%!s]+6g!s40h!s40i!s40j!s40k!s40l!s40m!tY,!s=/!tG1p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40y!s40zO!xY$!{[$3!s$aS?OQ2Og03l2S?PO1Q?C!t7$pQ!%bq'!%b`'!%bO'!%b>':u!s/&!%bG'2cQ1KQ12Q:!++,$?Q!&B]%!sJ/!#nw%!sB8g!s=84C!s=9D!s=9E!s=9F!s=9G!s=9H!s=86;!s=9e!s=9f!s=9!u\96h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=%!%jW-!s$cS?RQ2MQ;1Q;4!s/'7!s/':!s/'>Q2OQ;!#;#/SQ2O!$U?%;1O2O1S?T!sL'Q!$UZ$=NQ:7O2S?UQ6A!s4%Q=VQ7B!uQ%!s=0U!++]+!sB4TQ77!s=6S!sY/OQ?U!tm/VO9S?WQ9o!#@:%5KQ6>g03m>S?XQ5x!&VM$2S?YQ6AQ!s9,Q!s[$O4S?ZO2Q1HQ?Yg03nMS?[!#<,+68!#<0%!#=u4?L!#<v%S?\Q!&W\&8Q?ZO3dQ69g03oTS?]Q16f0O1Q16f1O!#T4$HQ16f2O1f1f0!'c8+402S?^f3f2O2Q!s/$!#p3$?_!#U#-Q?^!0@d$!s/%0O2!sh%16f3O1!sA$!#v=&?`Q?_!sB&4O1!t$$!sB&g040\!2W\%3f0n20!$[C&12!s-%0i372b2pB0137i382b1!s2$!#G-$US?aQ!uR4?`pB1137!s+$8pB1!sO$bf0Q1<Q2CQ1OQ2BO1S?c!&~H&B!w@%!uM$!sK%!uO$Q1<Q?cO2O3d!&_T%nS?df6f5f4f3f2Q8EQ??Q?=!s+$!#E{&!$5?$G!$5?hD!#@s:e!$5B0?ff0O3i391l!v>$9f1Q?A!yW7\O7f0O6O!0p\/g041@S?gQ?fg042KS?hQ?WO1S?i!y2%mQ2J!vA$KQ!2I6$43US?jg044cQ:9g046!{C$kQ?i!#v>$QO3S?lQ!+@>1I!+@>4!tM%7:S?m!$`d%EQ?fQ?WO4!+Cq:G!#C\%E!+Cq2!&Yy$!u;$8DS?n!u;&oO2O1g049LS?pQ?f!sb$g04:YS?q!sJ&rO!+Ko&O!+Aw/!+EQ/?!%~\&H!xMiE!$:fF?sQ!wM0!vt5J!}Z't!vw2Q!vr+FQ?s!vr@H!vr&F!u|$S?u!vu5sQ!vh%Q?pQ?s!s|&!vV9!+I#F!,/=%5!,-w$S?v!t@-6R!s@,!+GQ-=PQ!+GBK!,/,%S?w!v4/!xL1f0!xH3J!xHiG!#D:$x!xKDy!xKC!0Z`%S?z!xK<HQ?y!xK@!0\d%5!0\F$S?{!xK5y!xK/y!s|&!xK3!vH0K!vHiH!vH%|!vHD}Q?if1!vH51I!#:C$S?~!vQ&M!s5$@0!#3o3!vQ,IQ?}!vQ@K!vQ&I!vQ%@1!vQ+1!vQ'}!vQ/}!s|&!vQ1!{nG!,4&%5!,4&3!{k%!,3{<5J!vY$@2!{zM!,3~F!xO+M!xO`@2!x@BQ?if3!x=86!x-%3!u'&P!s5%4!x=>L!u%&N!zRiK!vw%5!zRC@6!yZ@!0dU%5!0d7$S@7!xK+4!yZ&@6!yZ-@6!sS%!yZ3!v?57!v0%8!v?&Q!s5%9!v?>M!v?&O!v?`9:!v0D:!v0@O!v0&!2J5$S@;!v0+5!v0':!v0/:!sS%!v00!|bG!,:A%5O!|b9!,::49N!|SMS!w5%<!|VB!wz29!s\%=Q!s_3!wn0P!wn&R!&>}`d!wnD>!wn@!0j9%5!0is$S@?!va+8!wn'>!wn/>!sS%!wn1!uN/Q!uN&S!}WiP!}W%@!u]DA!u]@S!u]&!2Kp$S@B!u]+9!u]'A!u]/A!sS%!u]-!zKG!-]O%5S!zK9!-]H<5R!u]%C!zZM!-]KF!w[+S!w[&U!#87`C!#87C!wI>!0n}%5!0n_$S@D!v>+<Q!&~z-V!yOiS!vp%E!yODF!xf/F!tp%!xf0!uE9W!uE&!2MM$S@!sC+f=Q1O!#hF$@H!sH,O4S@I!'P|+!s{-!sa3!v$+W!v$iT!v$%J!v$DKQ?N!v$+K!u1&OQ?PO1!v,DX!v,&V!v,&L!uJ+>Q!u}%!s@%!0$c&ef0O1Q@IQ?aQ!#Ta&6RQ@H!'VT&Q!#TY16R!#TY'@H!#TY/!#6x&J!sM$Q!3#{&<!sj$dO3Q@HO3Q8EQ1=Q@!|S%!u:9!1FW%5!1F9$S@M!u:+@f0!s?,O4i3:1bpB013:f1Q6Rf0O6!s{;!-]B%5!-\|$S@N!s{+?!~u&!-]>&g04;bS@O!#3mC!0o2%5!0nl$S@P!#3p3!0o-<5!,KH$@Q!$0v$@R!#3sG]!#:q$S!#3v<f@Q9q!{=1!v]-!te&!1J2<5!/zS$@T!te&U!#<=+AQ2FO2S@VQ!2zF+@W!tV%S@!$3|$!sR'!'56%@Y!'56$@Z!uE01IfB!u?%[!uN&!1Jy5S@\O2S@]O2f0Q9qQ@XQ@]Q@Ug04<<!yY$V!}[0[!#6Q`Q!}LBg04<ZQ?O!u{$!}S$1OQ!'Hx$@QO2S@^O1S@_f=Q2FO1Q5K!tq$_O2!'<o$!t~%@_!{g+!sd+!w@+Y!w@%`O2S@aO1!sK$HQ1=!#P@$!w7%!{R%g04!%,C$!sn%1OQ@aQ1o!+7K&!0;c%Q1OO2!'U`%@`Q!'UG~!'UG$Q9RQ!'S+&!uL+j!uL%b!&a<$@bf_p+05b!'S;~!'S;/@aQ!'MS$@`Q!'I{'9`Q9bQ9cQ!'HL~Q9fQ!'D;&!v,+l!v,%c!v,&cfap+05d!'DJ~!'DJ>O8!}C$!{;$f0O6i3;1!s{$3;i3<2_H!z/$<!}6$ZQ@\!z{'!}k$Z!~C$!zf0k!za'S@dp+05QQ@Yf8Q2!#9D$KQ2LQ2HQ2P!#4`$S@eO6!~x%f:f1g04>Af1Q2PQ2PQ69f0O5O2i3=2Hr!s|$=pB0!~x$f!%E4&i3>3Hms!u$$!v=%ni3?4__rc!s:$?!s^$>i3@4Hinv!s4$@!+@z$n211100001012!s/$0!#>S$ni3A3Hf!tA%A!sSEB2HR!sR$B!sRC!#7H%!sL&0!sL-122000i3C1e!u-$Ci3D5Hacc!uQ%Di3E4Hac!uK%Ei3F4Hsok!s4$Fi3G3Hfb!s3$Gi3H3Hv!s3%Hi3I5Hpin!sk%Ii3J4Hsc!$>Q$Ji3K4Hsc!$>R$Ki3L2Hz!u=$L!+P&$\Q6VO1g04?R!'Vw~!'Vw%!$H},!&Xt8mf1!%7+,@g!$]vB8z!$OP~Q!$[2+8O2!$OX-Q7pO7S@h!tLC!']<,!$u9:wQ9HO7!$MrQK!vh,9P!$LO'Q1mQ86f!3&K%;O!'R$$!'kE$Q!$kf%o!sE%sf3!'k^2!s+/!$H40Kf0Q3W!+%w$!'d?%3Ep+05DO!tu%!$:j~!$:j$2!&PG+5?Q9\!'j&+O1!'ja%9mQ!,'L&!'PA,!'PS':Q!'Pw2!,%,3!,$d-2QQ79Q!,$L/@i!#xW'3S@jO3S@kO3S@lO3S@mO3S@nO3S@oO3S@pO3S@q!+;7+=!#@:$!,$G'P!&,+~!&,+9bO!%\q~!%\q-!+x51!+7VkP!#Bj&2O2S@r!%bu$@!,^U&@rO2Q9!,e}&5?!sS&9:O2S@t!%Xf%!{O/S@u!%]|FQ83Q!+jq&!+je4Cp+03K!+2d~!+2d4i3M!+j_&!}7$3Mi3N!s8'!tX$3Ni3O!s8'8!s8$!'id$HQ!+f?B>Q!$DP':0!+e+9!'uI7:0!$B%+O3S@vO!'uQ6!'uq$!+dl,9mQ73Q@p!+dl,AQ8A!']S/!s[%3O4eS@w!s^-8Q@oQ!+dWJ?!+dW4!+d?4!+/q+!}i%!+d:75!+d:28HQ8MQ8QQ!+_C48TQ8XQ!+X6y8fQ8gQ8hQ!+Vz18pQ!+R\3PO!+R\~!+R\k!z=':4Q!+RTC:!%d9%@x!'|V9!yN%8!z'1:Q@n!#6}~!wH%{Q!+OG0gO!+OG~!+OG8v!|V$!+O?/!v0%:!v01=Q@mfU!s\'!sI%<O2!}<9=!sb1@Q@l!#;-,!{e,!+O?'<!#;2~!#;2/!%q&1N!#;7~!#;7/!+Kgy@sQ!#:AI91Q!+F=&!+F+9o!#:F~!#:F9pB213M!s+$Np!#9z-!+A2B!#9z0!+A2=!#9[?@!#9[3kQ!#95/CQ@j!#8?,!+A2&UQ6Uf6!+0,&UQ2!+0T&9~!+A2~!+A2BM!#VT$y!+A2~!+A23UQ!+@l'U!+@l3UO2S@zQ1s!sN'S@{!#K1$!s<,AO2S@|O2Q8YQ@zQ@{!s+$|Q8Z!s/$z!+@V%@zO!+@VDUQ6U!#i$&U!+@V'!+=}q9DQ9EQ9FQ!+<i=9JQ9Mf0!';,'!#<H~!#<HB!|UF@x!+9gD:0!+9g>!|_%C!|_0!#L~+f0!+b4/8>!'yx%!#9s7@iO4eQ!'yu$9m!'yu6!'wh1!'xK'@qO3O4S@}eQ@}Q!'yk1>Q:0O!#O0&@iQ9nO3S@~!'x`0>Q:0Q@~O4SA0eQA0Q!'x[1AQ9rO2SA1!'xM7AQ9tO2SA2!'x?$A!sG62HO2SA4!#j/$A5!sh6yO2SA6!'x1-A7!'4H$A8O2SA9!'x1$:Q9qQA3QA9p!'x?&A5QA8p!'x?&!s\$p!,aM$!'x15A!$5e&:hQ!'vY4A2!sD-!'vY3A4!sD-!'vQ3!u3$!sD&6|!sD&!'vN,A:eQA:eQ:6Q:h!uk%:9O3SA;eQA;Q9qQ!'qp$!'qO$!'q+$!'ph1:{O2SA<Q1sQ:{Q:JO2SA=O2SA>!vH&?O2SA@O2SAA!'pQ~!'pQDeO!'Kq~!'Kq~!'Kq1Q:SQ!'m21!uR~!uR1!'m2'AAQ!'m2~!'m2-Q:XQ!'ij2i!x;~!x;~!x;7[Q:\f0Q!'fU,i!x<~!x<7EQA@Q!'fU~!'fUEJ!x?~!x?~!x?7^Q!'c>5J!xB~!xB7GQA?Q!'c>~!'c>FQ!xC~!xC~!xC7aQ!'a;6Q!xD~!xD6A>!&I2%A<QA=!xD~!xD11sQ@@!#{g%@p+05H!xF~!xF~!xF7eQ!'^N,@@!uY~!uY:!'^N=Q:gQ:|!'];$ABO2Q1sQAB!'[p:|!'];$AC!sO&C!sO>5O2SA!%dk%AD!'];:|!'];$AE!sO&E!sx>AO2SAF!sO&F!'];7AGeQAGeQ:oQ:|Q:wO2SAHeQAHQ:yQ:zQ;0!'Yo$AIeQAIQ9q!'VA+BQ>5Q;5O4SAJQ!'VZ-!s?%8O4SAK!s?6;O4SAL!s?6?O4SAM!#Ey%NO2SA!+7G%;CQ!'VG~!'VG$Q;NQ!'LzB!&iv~!&iv3H!&=pP!#qd$?|!&V,&AP!#Pc,s!$9`$AQO1SAR!#Z,&!$5q0IO1O1SASO2SAT!%F;%8sQ1QQAT!#r\%Q5?!s3,!$9@&SAUQ;[!s>'SAVQ9V!zI,5?Q!#sp&AW!zI&W!#sS/SAXQ;^!sL,YQ1s!u$&2SAZ!sq$!s7$!#tA'@!|9$[!sV&\O2Q1nQA\Q!%if/A]Q;bQ!sL+^QAQ!un&1QQ!#t~%Q!%in,A_Q;e!s?'SA`!sV,!tF,yO2SAa!sa%Aa!sa,b!vD$!s?%SAc!s[09N!wX+!&?b~!&?bU!'HRK!&?}J!%j7+!%iF&>[O3SAe!s='9!&l;1Af!si&AfQ!'G?J2Q=s!%fu,=p!&>x-!'FT~!':m+Ag!$,mB<FQ<OO7O8SA!$-cC!&;9~!%Wf$GQ8IQ!&;'M!%hnWE!%hn2Ai!t6w=w!t64j!v^D!&p=PTQ!'FQ><VQ!'Eav>iQ!'Dc>>uQ!'Csb!%^F0!$7Ul!%ct%!&rC'Ak!%_t:?O6SAl!&qy7!%]wh!$7C%B!&r73B012Y!s+$Zi3P4__p7pB013Pi3Q4__p!t+$3Q!#5QM!#;&,f5O2f7!#9o+m!%[e%>1f9!s<,n!%[a+6Q1PQ>0f8O2SA!#9x'!sC&7!$^T$!%^t'Ap!s?&5!s?3q!&s}%=!%L]$f8!'E?$Ar!&s},>Q1nQAr!'E?2@!%M8%1df8!'E7$As!s-&t!sd-A!sd$t!'E?89!%]=&C!s?+1of9O2SAuf!2cm&Pf9!'ESM!s+;!&@`U!s+$!'Ew/pB113P!s+$Q!$JO1k!#A1$v!,%z$AwQ3WQ<^Q!'F2-!'eT%Ax!'F?$!#=g$yfS!'FA,QAvfTfQfXfYf_f`p+03\p+03!s0$dp+05cO!#Cg$!#Dip!&vZ$!%\M~!%\Mj!&jk,>7!y8'Q>6!&vq3>5!'E?-Q<d!&jJ+BQ>5Q!'Dl&!s1%!&j<3AJeQ9qQAKQAO!$4N,!'DD~!'DDDg!#TO~!#TOw!$%pF<lQ!'Ap1!#dX~!#dX-!'ApI>;!z#,:!'A]3>5!'A]0o!z#3p!z#,!'AA5AK!z#%LQANQ9qQ<sQ!'@ey<uQ!'@20Q<yQ!'<^BTp+03h!'<^~!'<^5!&;CLAPQAUQAVQAXQAYQA]QA^QA_QA`QAbQ!#M^$!#MK~!#MK~!#MEF!&8B3>_O3Q!'mU$!#M7%z!#M7&z!#M7M!s<76!&5i$!#MB/!#M[0!sV3<B!&4SH!#LP~!#LPI!';G$!#LPM!#KbD!#Jtu!';P?VQ!':{b>i!sd\AkQ>u!#Hf?!#Hd~!'exE!s%%AmQ!#Gm,Q1Pf6!%}A$!#Gk,ApQ!#G?538O2SA{!#G?3{!#FY5AsO2f@!#FR-8O2fB!#FO'8!#FO_!#FIgf0Q!#E{$!'=&$AxQ!#Ea$!#8T,!#Ef8H!#Ea,!#7t$!#Ea~!#Ea~!#Eam?5!#>`'?4!#Ea7!'=T,!'=F-BQ>5Q!'=8&!s1%!#>`4L!#>`$M!'=8+!'<w~!'<w$Q=BQ!':d6S!#EY~!#EY~!#EY?=DQ!'8>6U!#E^~!#E^=!yn,!'Hc'Q?9!'8'3>5!'8'/!'7u-!yn%H!yn,!'7g5AM!'7g-Q!'7b'!sb%KO4SA|eQA|!&&g&!'6e?!%zE>?yf!'5C1!'596!'54=A}!%z7$!&]_,^Q!'2L0=_Q=`!&\c&!#o[K=cQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ!''v2!#p,&@@!wK&Q!#ol:Q!#Ua$~O2SB0!#ol/B!,Tp$!#ol$!s3+!#9o';[!s;'!#of2!tI&CO2SB1!#V8$B2!#oq$B!y%'!sk'^Q!sI&Q!#o`8EO2SB3!sk&4!yv%B4!#o`/Q;bQ!sI&!#oZ/!sh&JO2SB5!sE%!#oe+Q;eQ!s<'!#o_4!v<+U!v<$B6O2SB7!sT%B7!#]W+QQ!s<'!sd8VO1O1!wG'!#IL~!#ILyQ!#II5!#IO7Z!#IX2>_Q!&Zd1!'0T?!#HY08!s64!&XK1=rf8!#IN7!sX'!&WD85Q>eO4!sa1!#pO[!#ozD=zQ<T!&Mk~Q<VQ!&PQ~!&PQ'!'0H$!&P5~!&P5&>tQ>i!uH~!uH+u!uH$v!#s%b>wO6!saZ!&Q5@m!#rT1!#LWY=}!#LW0!sdQ!#omE>m!%$1&!#p}/!'/_-!#Mik{!s+$|!#MuA!#4qI!#o6-6O2!#nx+!&Mi%;Q1sf9!&MiA!'0=4>2f:O!&Lf8:O2SB8f>!su4f9Q!&N:,!s9%:!#oc0!s<&8!s<3!#n],:!#n]&B!#O1$B8!&L~,?2Q?2!#B|+2!&Lj9:!&Lj~!&LjE!#Om;!#n~063!#=,$9!$=f$!&M+$Z!&M+$!w2%SO2SB:!#P4$Z!#nq-B9fTf[!#P3+fgfhp+03l!#o}$!#Fl$!#P2u3!%5%$!%5=$!&L{%!s+$4!s+$5!s+$!&Lf~!&Lf~!&Lf1!%Fy$E!%Fy%?I!%PW0B;!$}{8O2SB<eQ!s&'!#I=$A}!'0X%!'#P@B;!-K>3O2SB=eQ!s&'!su,!'#J0>>Q!&~S2Q!&~N'>CQ>EQ>FQ>GQ>HQ>IQ>JQ>KQ>LQ!&{G[>NQ>PQ>QQ>RQ>SQ>TQ>UQ>VQ>WQ!&xp2!#I;'T!#I;3@^!#Hy/@^!#Hy,!s3+!#Hy-!s;&!$9a3!$7&%B>!#Hn%>!#Hn3!sI&!#Hn8!#Fi'!5W}$2SB?!sw&!+YV%B@!#Hz4?!#Hz:!st+[!st'A!#I-7A!#I-C\!sg'B!#I'%B!#I'/B!#I'=]!#I'~!#I'~!#I'C!s%/!&}W7gO2!#I6&!&{K&>^!#kz3Z!&}>%!#IU/!sv$!&}6;iO2!&}3'!&~`'>ZQ=7!sk'!&}$:j!ta,!#K'&!$;e-!&|bd!+$u2<Q!&{$%!#mm8<!#Jb$<!s=4!&{?$;O2O!&|U<!s+&!sP$<O2!#n[-f<!s20!tC4cO!&|d<5Q>b!sh1!#LF]!&{lJ!&{a=11Q19!%6T$!&{cg!#N%D>tQ>y!#K_~QAl!v,Bh!'XA~!'XA6!&{~->nQ>h!&{`~!&{`M>!'Cz'!'#>~!'#>'!&zo2!&~_~!&~_'>p!$=I:@O6O!&z<~!&z<7>o!ukN!$DsWt!#QEQ!-cYW!#3C$7O2SBC!t>R!&|1[!&{Q<AO6!#S?~BC!|5'!tN:B!tN0!&zy6!#S_w}!s+$~i3R5__x1!&GN$Ri3S!s5$!&Gi$!-zc$!#T1c!s%/!&{2'!/c{$2Q1Lf<!$DU$!#C@'!#F:$Au!#SI,!#TZ$@Q1sf=!#TZ?9!&{E5>~f>!#TZ9!#G5$f>!&{;<;!&{;'?0f?!sm:?O2SBDfE!#UI4=!u]'Uf8!#|m$!#UW1?!#UA1?1!#Uc2!'Dt$!#UZ/?!#UZ&J!#UZ%DfL!#UZ'1Pf!'Lk%BEQ1Pf!+7/$SBF!#Un'BF!v?1!sN$!s~$f=!#Unm!#V-l!&{r,3R!s+$Sp!#VFN:!#VF$G!#VF-!03N$Q!#V<$FfSfZfafLfE!$#R1BGfTf[fbfK!#VK,ffgfnfop+01Tp+043p+062ON!}F$!#VTqi3T2r!#V<$Ti3U2q!s2%Ui3V3H!%SJ%Vi3W3H!%Si%Wi3X3H!%T0%Xi3Y3H!/?v$3Yi3Z3H!/@=$3Zp!#WU~!#WU~!#WUYB;!%C88O2SBHeQ!s&'!#V@+VQ=WQ!&tZ@B;!&q?$!%:e,O2SBIeQ!s&'!&tT$A}!%9G+!&UR+B;!&or$BJeQBJQ!&t-&!&T922!&sbK2!%y?$!&sb0BK!&Tx&!t<&LdQBLQ!&q'3!sN%!&q'-GQ?e!&p+5EQ2DQ!&p#%SO1SBMQ?O!&+R&Q?CQ?RQ?SQ!&_V,?VO9SBNQ@~!up&5KQ!&]p3!sF$O4SBOO!&]p%Q!&]k1!u@&!&]k4e!&]k&BP!%d:'8QBO!&]k$Q!&Y|D?s!%Gh&!&XZ6!tF%BP!&XZ6Q?gQ?sQ?hQBNO1SBQ!&XP7Q?jQ?kQB!,g,$2QO3SBRQ!&T/BBN!&091!&Sm9n!tJ&S!&1-&!&Su'q!s@&T!&WUI=QQ!u80BRQ!&Rn0!ts0G!sV$!ts4v!ts4=QQ!tk,=Q!sb%!tc:!&;i;!&Q=/6Tp!&QW'!&+y-?!,6{$!&-N8!&Rr0!v$1!&U1-?}!u|4!&/1'!&P5D!v/4!&Os,!w|+}!v/-!&Os&!v/4Q!&SF-L!&,9_AS!&7_BBUQBQ!&S7,!uk+!&S-'Nf!&_t6!ut,JQBU!ut5!&3y,L!#3G%J!u\$!v3+!%DA&BU!v3-BU!sy&T!&S$H!&MD,!y4'!42o4@5Q!&AQE!&PI2!y?4?gQ@6QBQ!&QF,!vL+@3Q!&MpA@:!y96!&LH+!&OR':!v+-!&LH&!v+3!tK3!&OI&R!wqBN!yk&P!&3~`y!ykDV!y#@P!y#&N!y#1!&OC&BV!y#/V!sP%!uy0!x}=?!x}4!46X4:dQ!&GPKTf1O2SBW!y1B!wT0=Q!sV3!wK0QQ@A!xy6!&Jt+!&MS'A!xy/!&Jt%!u~1!s~/R!xK&T!#38`!-FoCBX!xK@T!xK&R!xK1!&MA&BX!xK/X!sP%!uK-!xI=D!xI4!49e4@E!xIMX!&LsNTQ@F!w{6!&HL+!&KN&@K!w{/!&G/%!uV0!sf/!&Fh+!&Io$SO1SBYp!&Fp,SBZ!&Io8!sa2!#w?'X!xm`B6!xmD[QBM!x/+[!tz&!&I`>!&F5,>Q!uT%!&F5&!wC%!&IF$BZ!&IF/TQBY!%_D&SO!&IF1T!&IF'BYO!&IF<S!&IF,!6Kk$QBY!&@]'BYQ!&IF1!&G4,!&I+%!&G3&p!&I#'T!&I#3!&F',?!zX&!&F''!&H`E\!|?&Z!|?1!{K'Z!{K5`!{KM^!{KA!&HH5!uy-!tP&!&J/-@RQ!&Gf'B\!s8$!&GN0@[Q!&Ia2SB]O2SB^!&G<&B\QB^Q@Rg04@lQ@W!$OelP!#x<2e!#xw&_!#y`%nQ1oQB_!&&y7!s\+g!#xr,!#XW0!+a}I!#^X0!&8k1!&8VE!-cQC!&8xD!&7tD!$^y:Z!,gQ080!#bgS!']q?9PQ8}Q!#]m-3!#]m&4O2Q;Rf!3xh2!s+/!&7q1!s+$!'XO+8|!$zf/m!#[F$`!#[F&!#Zy%`fDfbp+03f!y9%!#ZX$!$Rv~!$Rv1!%t3$2H!}<&nQ!&F%$B]!&F%/[!&F%$!&Ek$RQ@YQ@eO6Q!&Dw+!sq$!tg%n!s2$!&Dh%p!&D`Gp!&DYGp!&DSg!tl$!vC$3!vC$3!vC$3!vC$3!vC$3!$5]$I!s+$J!s+$Ki3[3Hsx!s3$[i3\3Hn!&Ct$\f0O1n10213:12001021113C1112U!sU$!x5%0!&eNF;!#6}%9!#6}2!0Pn$8!0Pn$9!#7+3!0Js$!#7+H=!#?QBei3]2C!vF%]i3^3Z!#_}%^!s9'_3AM!%0s$_i3`3AM6!s3$`!w;+0!wa9i3a3AM5!sS$a!sSEb3AM!#;3$b!sSEc3AM!#Y4$c!xj7!sS1d3AM!#mv$d!sSEe3AM!#nZ$e!sSEf3AM!s3$3f!zg?!&N#$g3ZS!#dl$gi3h3ZS!#d3$hi3i3A0!s3%ii3j3Wao!s3$ji3k4Wlb!&KW$ki3l3Ww!s3%li3m3U!su&mi3n3L4!tW%ni3o3L8!%5^$o!&NNDp3L9!x?%p!sSEq4L10!wk%q!sTEr4L20!tW%r!sTEs4L2!s4%3s!sTEt3L6!tW%t!sSEu3L4!tV%u!sSEv4L12!tV%v!sTEw4L1!#tk%w!sTEx4L13!w4%x!sTEy4L16!tX%y!sTEz2L!uZ%z!zvE{3L1!tU%{!sSE|4L14!w2%|!tUE}4L16!tW%}!sTE~3L2!t%%~!sSD403L7!w1$40!sSE13L5!uY$41!sSE24L!#?4%42!sTE34L18!u+$43!sTE44L15!u,%4!w3D453L8!s3$45!sS?2!sS$62G!t#%6i472G1!s2$7!s^+0!s^8qi483_H!s_%8i493SST!s3$9!tmE:3SPB!sS$:!sSE;3_H!tb%;!sSE<3_H!uo%<!sSCpB013!sLDi4=3SSS!sy$=!sSE>3RTC!sS$>!w?C!#=rE2!&pN%2!2Nj82!2Nj$2!2Nj<2!2NjP2!2NjCe!x^'?2A!{~%?!y??!v3%@2A5!sR$@!sRC!xU2!sL?!xNlA2A!yu%A!sREB2A!yt%!#E$?!xLK<!xL&:!xL99!xL%:!xL=9!xLQ>!#CLD4C3HHIpB214Ci4D3Hfl!s3$Di4E3HKF!s3$Ei4F3HIN!v$$Fi4G4HOU!~[%G!x|EH5Hstrm!sU$H!w9EI3H!#32%I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2H!#37$M!sREN3Hsp!sS$N!#37Bi4O2H!#3c$Oi4P4HGR!vd%Pi4Q2MF!s2$Q!tAER3_H!}r%R!sSES3_H!}s%S!sSET3_H!#:p$T!sSC!y>EU3_H3!ss$U!sSC!sL$8!syEV2Zs!sR$V!sxH!#9fC!sL$!#47e2!sr'Ui4W2MP!s2$W!w6EX2M!z#%X!txH8!sLH!ul~!ul1!u:%Y3Hsc!sy$Y!sS'!#6R:i4Z4El!0CK$4Zi4[3Eh!s3%[!xjE\3Ew!sS%\!sS=i4]3HS!z4%]i4^3HRZ!s3$^!t/E_2H!#4V$_!u>+0!u>;`3Hav!sS$`i4a2P9!s2$ai4b2P!#B1$bi4c3P1!s?%ci4d2P!#E0$di4e4HSPL!s4$ei4f3HA!~Z%fi4g3HDI!s3$gi4h1X!s1$h!tq$Ti4i2m!#;1$ii4j4reg!v/%jo").
Qed.

End Walk.
End FXG.
