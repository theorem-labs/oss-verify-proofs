(* AU image values: FRi states the image range by the AU address names (AddrAU.img_lo / img_hi); the type of the
   Section Let HIS is computed from the AU names by vm_compute, so the text holds no address literal. DATA CHECK: no
   literal here comes from image contents; the only decimals inside either image or its shadow are the bounds 2 ^ 16
   (65536) and 2 ^ 16 + 1 (65537); the hex literals are offsets added to the walked functions (deflate_huff and its
   callees, the same code on both images); the rest are sizes, struct offsets, C constants, the shadow base and bit
   bounds. *)
(* deflate_huff on the BOTH image, after the loop's
   flush_pending call. ftail_blkH: f + 0x3c8 -> strm->avail_out == 0 ?
   return 0 (the epilogue f + 0x74c) : the loop head f + 0x10c. Kit: Both/D6A/DHuA6a_1's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_2_free.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_3_free OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_5_free OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_6_free OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_7_free.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a. Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_5b_free.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreeMem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FlushBlockModel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DeflM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.STower.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2F.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DS6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmallApiF6a. Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DHuA6a_5 () := KReplay.lz_vm "#%@UC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DHuA6a_1<DHUF_FRAME6a!t/w9!t/&!t+p:!v5&A6a4AF!u/y4SPLL!t#w6HREGSL!zl25Logic2eq00C8!zd[PropExec4getrK!|@D!}U>1Z!}N/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!wH83and00!s^<2le!vS@1C!#3iw<cs_avail_out!t1y7ds_strm!uq>t!xA_7BitsLib2BR!|dn6Segs6a8s6a_segs!#6zxF!y|>mul!wWy>ds_lit_bufsize!uPyRZ!u3y9ds_window!zl}prev!t+}headI!~I?0!vX~_!x`$!#3Qxds_hash!t1$!#9{9x00I!~I[4LibA5ExecF7mstepsF!#:qgmkst!#3?t7s6a_romC>!t$l!#>#&53FXG4Walk9ftail_pcH!#Ey;4bool00!#6_^9!#;z$Tac6reg_inK!t;<list!#=v3!sF31K!t{A2!#8\f6BR_ou!#9O_8DSLayout;dsl_scalars!swh:dsl_arrays!}Bl9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#D>7notK!#PgB2!vDf5cell!xyi8p!#<j%!u/<3na!~_?!sE$!#FIl6ZIface7arr_len!s~xge!#3Kh6p!#?>$!srjhea!{_aZ!#53&z!#53q6p!#Ie$!tkg9zsl_inpu!#=8n<DeflBlkApi6a:zsl_outA!#UCo!#G/+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#Le<sub!tDx<region_facts!z[h6zp_out!uA<6of_natC!#83;length!#H\x:cs_out_!#3yb!uc'5zp_in!tzy8cs!~Ct!xg,5dsh_K!t%x9dsh_flush!#bbx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!|y&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#Cxd!|-'8z!#Dn&!#fXmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#K-75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#pOA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#Sqe!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#G7;4lxor!#u<?3!xRn7TrApi6a6ubt_S8!#E2xUBT_!#qz<6modulo!#@9_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_ao!w?x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;e2Peano2lt!siB5mkrelI!#]i?!#}n34Znat5Nat2Z6inj_lt!$%'72eq01!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!{+;>pow_po!tX'!#r97!$'D$!$$m<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$7#=!#nO$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#sjA1!sxA=!sx0C!xo<4fin!#e]_:FillWinMem5apar!#[t,5Lists7ListDef3nth!xk=prod!#x3]!#7d'!#a4%_free:zr_!#Tw%K!tGA1I!#=Lt3UBT!$@@o!t#'9ubt_strm1!t'~m!#?Un4DS6a9ds6a!#jwl=zsl!$7_,!#7y66eq_ind!$&@d3rdn!#u@C1!$Iw:?!s<26BvBase=Z_to_le_bytes!#8|<add_0_r!sG<8eqb_spec!|k<7reflect!#:2=3eqbK!}o:6Forall02I!#J~^!$&a$8sidecond!$'W`!st+c_deno!#u6_!$+K+3mkE!#ib;3app!t5i6NoVa!#zn`!ss,2F!$/@i3F0'K!xOo5!st_!$E|,4expr0:!stp2!stp1!vVp1K!$VG?5Instr;branch_!sX$2!sXT1!uvp;!stp3!stp<!#N{n!#Uy$Sym6sh0_rd!#HD?2!#G~E8!sJF5!#EzH3!#FlD!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$BA8or!#9R`!$S#-ed!#=kRbytes_le_to_Z!#?|78!#?|$_r!#7^h=symex_read_le!yBI1!#>F;9mod_small!#VRA9and_morph!sOB6eq_if!$8P88!#W~$f!t;C6mkapp2!sLB3in!#YC68ZifyInst7Inj_Z_Z!#X|Dapp!{OF7!z>85False!zAl6szwrap!stj<!st%!xP%!|pE6!#D^<opp!#D^B1!#Che9scs!#Cin=!tj%_of_rev!#]h73and!u2a!t=,7pins_okI!#:qn!#54kvv!u\i8vb_go!#FQk8f!sup7rg!su$!#L+e6!#VL$!#uC]!sr5!#72<7div_mo!#kc<=mod_pos_boun!sMBneg!sM25!#5t$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3H5!#cH:2!#:8C5Psatz!#>}7!sO8!sxL4!#5?=3Pol!#a<E!sp&5!sOK7!v8N!#c,E5!#6He7flat_ok!#R?<s!#a?`!{>'sok!t5@fs!#7ri8!~7&!#3-\!$_7,6acc_in!sqg<rng_acc_litZ!$^<~k4FRsd!t0~lk3FRs!u9~!u9$zd!|<N3!ue~!ue$z!z[_7!z[%F7accs_ok!srg8run_acc!$2#o!${x&5dhuCA!}Fi;entry!%'1$!uog<symexF!#ot%!#4Hd9sym!%+w%1!#>Kfs!uf$!$l>]!ti8!#dFf3run!$po=N00!$5z@;bv_unsigned!sPA5bv_eq!#:=freg!|@c!w_+_reg!#Dljchang!$e9`!st-sr_pi!$he`!u\&5sr_i!#=Gginv!w?i4s_pc!snf9mem!#O[d!vF+_log!$-:9x01!#ZB;tra!woh6s!$dq$3!|V%7tactics<f_equal_hel!#moi:!$tK$_sub!sw\!$4u12_free;sx32_u64_nz!vN89False_ind".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflHuff6u_M.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.
Import DHuA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 208).
Local Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FRAME6a.
Local Abbreviation FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in exact v)
    ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in exact v) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4944) 4944.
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H :=
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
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
      | _ => acc_div HIS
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
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.sh_apartS a lo hi _ _ _ _ H1);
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
    symexF s6a_segs dhuCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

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
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.land7_kS by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.mod8_offS by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 208) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 208)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 208 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 208) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 208)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 208 <= 2 ^ 64 ->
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
                | lazymatch goal with HB0 : 0 <= sp - 208, HB1 : sp - 208 + 208 <= 2 ^ 64 |- _ =>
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FRAME6a in H.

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
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 208, sp) (the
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FRAME6a in *;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in G1, G2;
  pose proof HSPL as (L32 & L48 & L40 & L56 & L64 & L80 & L96 & L8 & L0 & L16 & L72 & L88 & L24);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in L32, L48, L40, L56, L64, L80, L96, L8, L0, L16, L72, L88, L24;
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

Local Abbreviation FRMSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.FRMSL sp).
Local Abbreviation SPLL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.HREGSL S sp).
Local Abbreviation FRETH := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.FRETH S sp).
Local Abbreviation FREGSH := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.FREGSH S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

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
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.FRMSL in F;
  destruct F as (F200 & F192 & F184 & F176 & F168 & F160 & F152 & F144 & F136 & F128 & F120 & F112 & F104);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.SPLL in K;
  destruct K as (K32 & K48 & K40 & K56 & K64 & K80 & K96 & K8 & K0 & K16 & K72 & K88 & K24).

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
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.DHUF_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 208) by lia; assert (HB1 : sp - 208 + 208 <= 2 ^ 64) by lia;
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DHuA6a_1.SPLL; repeat split; frame_cells|];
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

(* both: the loop-head registers (HREGSL) and s10 = the state's shadow byte (fbr_blkH's), as pins *)
Definition FTPINSH : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180));
   (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5904));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

Definition ftail_pcH (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x74c)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x10c)) : word).

(** * f + 0x3c8 (flush_pending's return): strm = s->strm (UBSan: not null, 8-aligned); strm->avail_out == 0 ?
    return 0 (the epilogue f + 0x74c, a0 = avail_out = 0) : the loop head.  both: the head's registers are callee-saved
    across the call (the ASan code reloaded them from the frame) *)
Lemma ftail_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x3c8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (ftail_pcH X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSL R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_5 ()) [] "#8#kp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008MS1Ef2f1f0O<g009kS1F!s]:Q1DQ1Ef2O8g00;FS1G!sO%5flush!sI$f3O4g00<_S1H!sC%2spf6O3g00>:S1I!uM%>TS1Jf7g00?[S1KQ!vW$@>S1L!vE$1!s+'!vN&MO1S1NO1S1OO1S1Pg00@\S1Qg00A8S1RQ15Q1PO2dO3O2g00A[S1Sg00BeS1Tg00CBS1Up,!s:$C_S1VQ!t7&!t-&W!s6$!t>,XO2S1YO2S1Z!sP'!s%M1!s%O!t?&[O1S1\O1S1]O1S1^O1!s$5S1_!s=7!sE,`!s,%aO2S1bO1S1c!w=$D<S1dg00DWS1eg00E3S1fg00EQS1gg00G4S1hf5!sc%i!v^$HRS1jQ1iQ1VQ!v;&!zb$kO2S1lO2O2f5Q!z$H!yI&8f7f6O<Q!tW$HnS1mg00J5S1n!v~:1!vl@2Q!y%%oO1S1p!u~3q!v;7r!x7=1Q1qO1S1s!s\5t!tm=!sT6ug00KP!v$=O6S1v!vM1g00LhS1wg00MES1x!sV$O1!tE$7O1S1yO2S1zf8f7O;!v]%NjS1{!wAM9f8g00PBS1|f7O1g00QbS1}!s2&S@S1~f7O1Q1hf7O1O?Q1dQ1Ig00T^S20g00U<S21!sI$21!tm&O3!sL%Q!sG$V\S22!sG%2!sG-IQ20Q1x!t'%!uO'O3O2O2!y{$X?S23Q1>!s%$dg00XYS24Q1np,3RNGg00YgS25p,2fxf<Q1KQ1<!wU-!x{/!s+/2!s;41!vi%26O1S2!s0$!#6G$29O1S2:!s2%;!x=3!s=%<Q1QO3S2=f:g00ZnS2>O5Q!td'0g00\HS2?f9O1f:Q2>O5O4!v:$!#5T,0O3S2@!vP+Q1gQ1hf9O1O1Q1f!vI%1=Q1Jf1!u\$5!u\'4O1S2AO1!tR&BO2Q1SQ1fO1O3S2C!#8P$Q16Q15O1S2D!w~%]oS2Eg00^OS2F!tq$_\S2GQ2DQ2BQ!s/%!t5,1!t5&H!t5&g00`<S2IQ2D!wt$3S2J!wu$`\S2KO3S2L!t~,2f1O2S2MQ1Jf>f1O2O3!tc%i201rpB1120!x^%i211RpB0121O2f0Q1mQ1nQ1rQ1tQ1uQ!{}3Q1zf:f9!{Y$Q!{TO<f;Q1|f:O1Q1}!s,%~!s,%hf:!{E,Q20Q21!s?$!{;7Q22!sB%!{67:!{67!tvS=f<Q1|f;!tv%!s,$~!s,%hf;!tv4;!tv>;!tv;;!tv5Q!}#-Q!|z-!{7+@Q2=f>Q!{K1Q2?f=O1!s>&!{F%!{65=!{6,!zY+2DQ!yE+!y<%B!yH%N!y?'!y:/!y5/!viN?f>Q1|f=!vi%!s,$~!s,%!tc%!vi1>!vi>>!vi;>!vi6!s{/?!s{>?!s{;?!s{3!wdDDQ2=fB!wd6AO1!s>&!wd;A!wdHF!}z/!wa;!uk'A!uk>B!uk;B!uk4!s]/C!s];C!s]1!vHDHQ2=fF!vH6EO1!s>&!vH;E!vHHJ!vHM2fE!uM;F!uM1g00a<!#5nCHfGf=!#B&&bGS2O!sY/f!#9o%1pfGO8!sK%cXS2PQ1n!sB%fG!uq$g00dhS2QfGO1!s5%fES2R!sM'p!sM,gTS2S!tY+fH!xZ$g00haS2T!sz%g00ikS2U!xu%2TfHg00k9S2Vp,1pO1Q1zO3!#Iq$lLS2W!vj$A!sw&0O1g00leS2XQ1@O1S2YO3O1S2ZQ!sP'!w6$1Q!s?%!#9Y&21x!w@$!w>$!s$,!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!xx&QfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!{ADMQ2=fK!{A6JO1!s>&!{A;J!{AHO!{AF!v~2K!v~+J!v~/L!v~$K!v~+K!v~/L!sV$K!v~5L!vm+L!v~3L!v~AN!v~G!tl+M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!xjDQQ2=fO!xj6NO1!s>&!xj;N!xjHS!xjG!v\$O!v\$N!v\+O!v\/P!v\$O!v\5P!vK+P!v\3P!v\AR!v\E!tW%P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!x3DUQ2=fS!x36RO1!s>&!x3;R!x3HW!x3GQfR!vG/T!vG$S!vG5T!v6+T!vG3T!vGAV!vGC!tK+U!tK$T!tK5!t:,U!tK3U!tKAW!tK@!wjDYQ2=fW!wj6VO1!s>&!wj;V!wjH[!wjG!v;$W!v;$V!v;5X!v&+X!v;3X!v;AZ!v;A!t62Y!s}+Y!t63Y!t6A[!t6>!wID]Q2=f[!wI6ZO1!s>&!wI;Z!wIH_!wIG!u~-[!um+\!u~3\!u~A^!u~?!sh%]!sy3]!syA_!sy<!vwDaQ2=f_!vw6^O1!s>&!vw;^!vwHc!vwGTf_!ui3`!uiAb!ui=!sf%a!sfAc!sf:!vODeQ2=fc!vO6bO1!s>&!vO;b!vOHg!vOIc!uVAf!uV:fV!#SUOffeQ1|fdO1Q1}!s,%~!s,%hfd!#SU%g00mGS2[Q1nffg00nPS2\!ti'LQ13O1g00o^S2]g010=S2^O1g010\S2_!v<$|feO1O2g0124S2`!s:/O7!vj$!t''13LS2a!t''WQ2]!s%$!zI$S2bQ!sw&}!sc%Q!sr&}!sr94XS2c!sr-!se+~!se1~!se-g015dS2d!sj'75S2e!sj%!v`&1SQ1h!sX$6!sV%8AS2f!sV$!sH$!sD'4!sD%9PS2g!sA23!sA%;3S2h!wrMgff!sg'<g01<OS2i!sK$!vk&!u~&!uF&!sQ'5O!#<r'!#35EjQ2=fh!{d6gO1!s>&!{d;g!{dHl!{dG!x0$hQ!y|3!xy'!x5'|!tB$!x5+!s5&!xt/iQ!yc0!yV-h!yV1h!s`6!yQ:!s`0~!s`0d!s`&!yG7h!yG&Q!yB%i!y#+h!yB&Q2g!s<2!#6%$!y8Njfi!sb'<Q!y3-h!y3%!s,$!u$$!sL'!y31!us+j!vU<i!vU1i!vU3j!vU<!s`0~!s`0d!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!|`NnQ2=fl!|`6kO1!s>&!|`;k!|`Hp!|`Ll!xE<k!xE1k!xE3m!xE<l!xE1l!xE3m!xE9l!xE1m!x/+l!xE-!s<1!xETnfm!sb'!xE0l!xE%!s,$!u$$!sL'5!{r7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!{6LrQ2=fp!{66oO1!s>&!{6;o!{6Ht!{6Lp!wa<o!wa1o!wa3q!wa9p!wa1q!wK+p!wa-!s<1!waTrfq!sb'!wa0!u<$}!s,%~!s,%!sL%5!zR0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$~!s,%!sL%5!ynJvQ2=ft!yn6sO1!s>&!yn;s!ynHx!ynG!v}$t!v}9s!v}1u!vg+t!v}-!s<1!v}Tvfu!sb'!v}0t!v}%!s,$~!s,%!sL%5!y2-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$~!s,%!sL%5!xbHzQ2=fx!xb6wO1!s>&!xb;w!xbH|!xbG!vU$x!v?+w!vU-y!s<+x!vUWzfy!sb'!vU0x!vU%!s,$~!s,%!sL%5!x:+gfz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$~!s,%!sL%5!wwF~Q2=f|!ww6{O1!s>&!ww;{!wwGp+01A!wzGgf|!v=+{!v=W~f}Q1hf|!v=3|!v=%!s,$~!s,%!sL%5!w_&!t2Mp+01@f~Q1hf}!t53}!t5%!s,$~!s,%!sL%5!wJCp+01CQ2=!vI$!wP5!tC$O1!sD,!wV:!sN&!wYIE!wYG!v7QB!tp%!tW,!#{%$1=hS2j!sG$O1Q1d!sz&!s6+Q2Sg01?FS2k!t1@!t#&AO1O8!vP$!si%!#\k%!s3$g01@_S2l!s\'O2S2mQ1D!#Yb3p+01D!#h0A!xH+!ty+}!s0+~!s0+h!s0&!xTIG!xT&E!xT9D!xT%E!xTCD!xTKI!xTC!s@%f0Q!wh%D!wh2E!wh'Q!wcID!wc'F!sd%!wc-EQ!wQ=G!#iFB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#ip?!y10F!y1+F!y1+F!y1+F!y1KK!y1&I!y19H!y1%I!y1CH!y1KM!y1K!wB,H!wBRH!wB'!zJ%!wB/I!wB>K!#k4B!tNKI!tN'K!tS$!tN/J!tN>L!#ka=!xh0J!xh+J!xh+J!xh+J!xhKO!xh&M!xh9L!xh%M!xhCL!xhKQ!~sM!w0KK!w0'!y>$L!w0/M!w0>O!#m$Ap+01N!sf>P!#m$;!wn0N!wn+N!wn+N!wn+N!wnKS!wn&Q!wn9P!wn%Q!wnCP!wnKU!wnM!vH$P!vH>S!vHIQ!vH+Q!vH+Q!vH+QO1O5g01A<!#>VB!$[W'ra!#>c-,2HHO<!v2$dQ1eQ1D!sD$O2Q1e!sN&!$Vn'^O1S2nO2S2oO2S2pO2S2q!sa-fp,1SO2S2r!s5$!$$k$!$T[2!$Oo02HO1S2sO1S2tO!$OP3uO2S2vQ!t=%wO2S2x!t='jQ1f!#i1'!t|$Q1T!#iB,wQ1W!$AA,2S2yO2!sp$O2S2z!u+/!#`>'!sm,!#`O&!s[0{!s[1c!s[3c!tJ12!tJ-|!sm-}!sm1V!sm3!#t>,!s[,~!s[1!#S?%O2S30!s^'!s:&!w74[O1S31O1S32O1S3!$]t$34O2S35!vy%36O2S37!t1/g01B^S38!yX$!tl-!s8+Q1Tg01CjS39g01DJS3:Q20g01DjQ1h!uq'!tp$;O1S3<!||&!s?'S3=O2S3>O2S3?!u]'3@!tO/FKS3A!tO-j!tO$!s8'!#\u$g01GV!t?3BO2S3C!s{+DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3K!#55%qQ3K!#3~FX!#3~%V!#3~8U!#3~$V!#3~BU!#3~JZ!#J9F!u3$1dQ2xQ3J!u<G\!u<&Z!u<9Y!u<%Z!u<CY!u<K^!u<G!u3$1dQ2zQ3I!u<G`!u<&^!u<9]!u<%^!u<C]!u<Kb!u<G!u3$1dQ2{Q3H!u<Gd!u<&b!u<9a!u<%b!u<Ca!u<Kf!u<G!u3$1dQ2}Q3G!u<Gh!u<&f!u<9e!u<%f!u<Ce!u<Kj!u<G!u3$1dQ2~Q3F!u<Gl!u<&j!u<9i!u<%j!u<Ci!u<Kn!u<G!u3$1dQ37Q3E!u<F20!u<&n!u<9m!u<%n!u<Cm!u<J22!u<F!u3%1dQ3@Q3D!u<G4!u<%22!u<821!u<$!sD&!u<=21!u<K6!u<G@Q3Dg01I5!#BSdeQ1fQ1E!#<O%EQ1DO2O2g01JP!t'i!sN'O2S3LQ1e!s6'Q1L!$h5$3MO2S3N!tC$Ko!tC]A!tC'g01MLS3OQ2m!#Du71Q2sO1S3PO1S3QO2S3RO2S3S!tP$Nf!tPU!#A#&!$mG&S3T!tb,S3U!#^2$PIS3VQ!#\x&3TO2S3W!s-&X!zR$Vp,1Sg01QaS3YO2S3Z!s=%!#E,+2yO2S3[!s='!#DU-S3\!s='!#D7&2|O2S3]!s='!#C_-S3^!s='!#C>%g01RkS3_O2S3`Q3V!#BI,!#A\$aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3h!sz$XQ3g!|iG<!|i&:!|i99!|i%:!|iC9!|iK>!|iG!u3$1dQ3ZQ3f!u<G@!u<&>!u<9=!u<%>!u<C=!u<KB!u<G!u3$1dQ3[Q3e!u<GD!u<&B!u<9A!u<%B!u<CA!u<K!$g|F!u3%1dQ3\Q3d!u<GH!u<&F!u<9E!u<%F!u<CE!u<K!$fpF!u3%1dQ3]Q3c!u<GL!u<&J!u<9I!u<%J!u<CI!u<KN!u<G!u3$1dQ3^Q3b!u<GP!u<&N!u<9M!u<%N!u<CM!u<KR!u<G!u3$1dQ3`Q3a!u<GT!u<&R!u<9Q!u<%R!u<CQ!u<KV!u<G`Q3a!s|$Q!%6U<!#9y$+02T!$l`%1T9S3ip+02UO!$lK$1UWS3jQ1n!s;$p,1SQ3Y!u;%!s=,!#9r/!sB4a!sB>!#9|,!sB4!#:%,!sB4!#VF&3_!vo&0!vi$e!#:/+f1O2S3k!#Ui$!%#W%3lQ3?O2S3m!#Z:$f2O2S3ng01VkS3o!t,&Zf4f3O4!v}%S3p!w-+000i234len'!w<$3i242P!s2%4!vL%X>S3q!tu,!#sX&EO2S3rQ2l!w9%O2S3sO!sY&YUS3t!w9,!uA-A!uA0u!s:$lQ3CO2S3vQ!tg1!t_%!tY/[8S3w!we53!vi$w!w&5!s?0!#=n/3!#]`%!#WZ$x!sK&V!#X5,3B!zM'!zG%!s$7!|XGY!|X&W!|X9V!|X%W!|XCV!|XK!$_4F!{v%W!wc%!zB+X!{q9X!{q>X!{q>X!{q>X!{q>X!{q;3kQ3mQ3nQ!{=+]!{=1y!yT>Q!{&+XQ3rQ!zj&Q!ze%X!ze/3uQ3vQ!ssBw!v853!s?0!zD9X!zD3!z9+Y!z9S!vQ/Y!x$9Y!x$>Y!x$>Y!x$>Y!x$>Y!x$M^!x$1z!x$HY!x$5Y!x$6z!x$EY!x$;Y!x$;Y!x$<Z!x$P!#39F]!#39%[!#398Z!#39$[!#39BZ!#39J!$f|F!xS+[!z&9\!z&>\!z&>\!z&>\!z&>\!z&Ma!z&1{!z&H\!z&5\!z&6{!z&E\!z&;\!z&;\!z&<]!z&Q!vO/]!wg>]!wg>]!wg>]!wg>]!wgMb!wg1|!wgH]!wg5]!wg6|!wgE]!wg;]!wg;]!wg<^!wgN!~iGa!~i&_!~i9^!~i%_!~iC^!~iKc!~iO_!yi>`!yi>`!yi>`!yi>`!yiMe!yi1}!yiH`!yi5`!yi6}!yiE`!yi;`!yi;`!yi<a!yiO!vM/a!wI>a!wI>a!wI>a!wIMf!wI1~!wIHa!wI5a!wI6~!wIEa!wI;a!wI;a!wI<b!wIL!~2Ge!~2&c!~29b!~2%c!~2Cb!~2Kg!~2Oc!yK>d!yK>d!yK>d!yKMi!yK040!yKHd!yK5d!yK5!ssBw!tx&!yK9d!yK;d!yK<e!yKM!vK/e!w'>e!w'>e!w'Mj!w'11!w'He!w'5e!w'61!w'Ee!w';e!w';e!w'<f!w'J!}NGi!}N&g!}N9f!}N%g!}NCf!}NKk!}NOg!y,>h!y,>h!y,Mm!y,12!y,Hh!y,5h!y,62!y,Eh!y,;h!y,;h!y,<i!y,K!vI/i!ve>i!veMn!ve13!veHi!ve5i!ve63!veEi!ve;i!ve;i!ve<j!veH!|jGm!|j&k!|j9j!|j%k!|jCj!|jKo!|jOk!xg>l!xgL31!xg14!xgHl!xg5l!xg64!xgEl!xg;l!xg;l!xg<m!xgI!vG/m!vGM2!vG15!vGHm!vG5m!vG65!vGEm!vG;m!vG;m!vG<n!vGF!|-F31!|-&o!|-9n!|-%o!|-Cn!|-J33!|-Oo!xIM5!xI16!xIG30!xI430!xI66!xID30!xI:30!xI:30!xI;31!xIFg01\S!~]'g01^4g01^O!s8'!|1$g01_h!s83a=!s\-bHQ2Gg01ceS47g01dog01f9Q1<g01f_O2O1Q2IQ47O1O3!vD$g01h3!sw%1g01iS!s2&!td%fIO3!uZ$g01k2S48!t:-l:S49!%>7&!s%/bO1S4:O1S4;O1S4<O1S4=O1S4>O1S4?g01mQS4@O5Q!sv,Q4@Q!sA$nhS4A!$ls&!sF+2Q49Q4?Q!s\12!s\%Q4AO!$V&F36!|%%34!|%833!|%$!sD&!|%=!$MV$!|%G8!|%F!uC+4!uY85!uY-!ui%!&1U5!uR$!u#%!s_+7Q1T!#va+!$Ow-OO!$Sd&4BO2S4CQ1kO2S4DQ4?!$8y'5!ss54C!sn-oO1S4EO1S4FO1O2S4GQ4?!$UG3!%}i$!sG%H!szC2AO1S4IO1S4J!sY%K!sz$L!&#<,!s%J!&0a?!s$%S4L!t_=!xQ$2S4M!uK711!vb-O2S4N!uP>!{h$OO2S4P!{F$20;Q4Ng020YS4Q!&30$2S4R!v;@4JO1S4S!sQ%T!tb4!s@$!sB$U!smAF!uo%VO2S4W!sm-!s8%X!sc>8O1S4YO2S4Z!wZ'[O1S4[!sZ;fO2S4\!sR$!s~?9O1S4]O2S4^!{L$[!z7D2Q26O1S4_O1S4`!uo'a!uD%Q1UQ4UQ1!tx$bQ1aO2S4c!szGHO1S4d!xB,e!sw-X!sw&f!sw&g!}W/!st-!{v%hO2S4i!uD'!#830!s$'!#4[F;!#4[%9!#4[88!#4[$9!#4[B!}8$!#4[F=!#4[N9Q!#35>:Q!~m%!~R4:Q!~2%!}24:Q!|z%!|Z4:Q!|G$Q!|04:Q!{p%!{Z4:Q!{B%!{64:Q!z{%!y{4:Q!zh::Q!zU::Q!z0%!yr4:Q!yP%!y:1:Q!y#D!sk/;!v];;!v];;!v];;!v];;!v];;!v];;!v];;!v];;!v];;!v];;!v]8;!v]B!|\G?!|\&=!|\9<!|\%=!|\C<!|\KA!|\O=!x_;>!x_;>!x_;>!x_;>!x_;>!x_;>!x_;>!x_;>!x_;>!x_;>!x_8>!x_C!si/?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB8?!vB@!{yG!%4K%3!%4K83!%4K$3!%4KB3!%4KJ3E!{yOA!xD;B!xD;B!xD;B!xD;B!xD;B!xD;B!xD;B!xD;B!xD;B!xD8B!xDA!sg/C!v#;C!v#;C!v#;C!v#;C!v#;C!v#;C!v#;C!v#;C!v#8C!v#>!{CG!%7:%3!%7:83!%7:$3!%7:B3!%7:J3I!{COE!x%;F!x%;F!x%;F!x%;F!x%;F!x%;F!x%;F!x%;F!x%8F!x%?!se/G!ud;G!ud;G!ud;G!ud;G!ud;G!ud;G!ud;G!ud8G!ud<!zeG!%8n%3!%8n83!%8n$3!%8nB3!%8nJ3M!zeOI!wf;J!wf;J!wf;J!wf;J!wf;J!wf;J!wf;J!wf8J!wf=!sc/K!uI;K!uI;K!uI;K!uI;K!uI;K!uI;K!uI8K!uI:!z/G!%:5%3!%:583!%:5$3!%:5B3!%:5J3Q!z/OM!wK;N!wK;N!wK;N!wK;N!wK;N!wK;N!wK8N!wK;!sa/O!u-;O!u-;O!u-;O!u-;O!u-;O!u-8O!u-8!yQG!%;p%3!%;p83!%;p$3!%;pB3!%;pJ3U!yQOQ!w0;R!w0;R!w0;R!w0;R!w0;R!w08R!w09!s_/S!tk;S!tk;S!tk;S!tk;S!tk8S!tk6!xsGW!xs&U!xs9T!xs%U!xsCT!xsKY!xsOU!vm;V!vm;V!vm;V!vm;V!vm8V!vm7!s]/W!tP;W!tP;W!tP;W!tP8W!tP4!x=G[!x=&Y!x=9X!x=%Y!x=CX!x=K]!x=OY!vR;Z!vR;Z!vR;Z!vR8Z!vR5!s[/[!t5;[!t5;[!t58[!t52!w_G_!w_&]!w_9\!w_%]!w_C\!w_Ka!w_O]!v7;^!v7;^!v78^!v73!sY/_!sr;_!sr8_!sr0!w%Gc!w%&a!w%9`!w%%a!w%C`!w%Ke!w%Oa!ut;b!ut8b!ut1!sW/c!sW8c!sW-!vKGg!vK&e!vK9d!vK%e!vKCd!vKKi!vKOe!uY8f!uY-g0217!$wO&g022Qp!%3&R!%2p'HO<S4jO!&fo%g023lS4k!#vG$YO2S4l!uW$g024L!ss&3HWF!w]%1e!#s~/1!%3v&4mO!&k>-2Q1e!s5,!sY1!s%'4mO!#zj'n!s,%!&%v$2g025a!tI;3O!&hl-!%M'$!'$/+VQ1WQ!#w8$p!sq&76!sq8fQ3=!se%3=Q!'+m$g028J!vw^Q2^!&>9&g029hS4qg02:SS4r!sA-!u&&f!uD'O2S4sg02:kS4tg02;PS4uQ20Q4rQ39Q1jg02;oS4vQ2^Q1fg02<QS4w!zV$fO2S4x!&?V'!v>'!sD&!t-,yO<g02<kQ3;O1S4z!ux'<O2S4{g02=PS4|!#yr+}!sG&4U!x9%1f!s?&~!s?'bO!$E_/S50g02>AS51!y`,52Q!%XW%f!s7&3!s4'lO2S5!$<y/S55g02?2S56Q1WQ1XO2S57!vI'WO2S58!tY'X!vb,!s}$9!si':!s/';!sQ'!s_$<g02?ZS5=g02@6S5>!t0%f1O3pB0000i252Ha!}R$5S5?Q5<Q5=Q4!$Xk+!s>$@Q!tj%2nO2S5AQ!t_+2n!t_+2o!v7'S5B!s/'C!sw&!tG%2n!tG,!tA'D!sH&!sv&o!v|-!sF$E!tI&1kO2S5F!tI,1k!v&,l!tI,G!s/'H!tI01k!tI5I!tI0!sk,!tI'J!tI&3QO2S5K!tI,3Q!tI+3R!tI,L!s/'M!tI03Q!tI5N!tI0!sk,!tI'OQ4|!$+W$!xU$PQ2rQ!zA+1Z!zA3QQ4|!$$}'5R!z&'XO2!s\,4f!s\3S!uV&4]O2S5T!uV,4]!uV+4p!uV,U!s/'V!uV04]!uV5W!uV0!sk,!uV'Xf1Q4wg02@ZS5Yg02A@S5Z!zv'O2Q58eS5[O1S5\Q5Uf6Q!s3%]Q5Lf9!s3&^Q5Gf<!s3&_Q5Bf?!s3&`Q5:Q2Ig02AaS5aO1g02BMS5bQ!s3'mS5cQ20!s3$CKS5d!s3+iS5eg02DMS5f!s;'E8S5gg02EWS5hQ5hg02F7S5ig02FWS5j!#9E$GBS5k!#4L'5lg02GeS5mQ!s<&!#4D'5nO4g02HLS5oO7g02HlQ!t;&Q5iO2S5pg02INf0f2Q4wQ2Eg02J@S5qO2S5rQ1I!s9&`f0f!vL$qO3dg02KL!tM%f1O3O4S5si264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4sf0i297__arith!s<$9i2:8__sat108!s8$:i2;!s8'6!s8$;i2<!s8'4!s8$<i2=!s8'2!s8$=i2>7!s8$9!sm%>i2?!s7&7!s7$?!s='@!s=&9!s7$@i2A!sq'0!s8$Ai2B!s8'1!s8$B!t1'C!s>'3!s8$C!t['D!s>'5!s8$D!u,'E!s>'!tQ%E!uW'F!s>'!tR%Fi2G!s8&1!tR%Gi2H4cstr!s4$HO4Q4qQ4r!&Ra+]Q4?O1S5t!|[&!#=Y&L!$4w$5uO2S5vQ4tQ!#;<0Q4v!#:v4yQ5tQ5u!#;#%5uO2O<Q4zQ4{Q4}Q50Q52Q55Q57Q5;Q5?Q5@Q5AQ5CQ5DQ5EQ5FQ5HQ5IQ5JQ5KQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ5VQ5WQ5XQ!}+$Q!|}$Q!|v$Q!|o$Q!|h'!|V$Q!|^&Q!|Y&Q!|T&Q5e!{5,gQ!|@$Q5iQ!|6$Q5nQ!{y+!u>$4Q5oO7Q5pQ5s!vj$!yi%!wV%8Q5vf!w7%!wO%:!x#%!xE%!s+$=!s+$>!s+$?!s2-@!s+$A!s+$B!sP-C!sb-D!st-E!t--F!s+$G!s+$HO4O@g02Kkg02M8S5wg02MTS5xQ20Q20O2S5yQ2^g02N4Q3T!#Ar$2sp!#Aw0O6S5zg02OMS5{!s`%Q1fQ1fO4S5|O4Q5wQ5y!xh+5zQ5|O4O2!#I;$!'?g,p+03n!$KF$!#HJ$!#HG$o!'>D%4Y!'?F$5}O2Q1Sp,1S!&6}&!sU75u!sU&~!sU$!$A'71!$C%$60!#F6'61O2S62O1S63!t&=1LQ4_O1S64!t2%65!t2&aO1S66!s_@27O1S67!s_&8!tk'Q1U!%sd:!$=i't!tq%9O1S6:O!$D#+6;O2S6<!#;l$6=Q1aO!u8$>!u8AIO1S6?!tW&@!tW@!vJ$!tB1AO2S6B!tB&C!tB+D!tB@60O1S6E!tB&F!tB%6BO1S6G!t{AdO1S6H!s_&I!xA<!$A$'1S6JO2S6KO1S6L!wXAsO1S6M!t&&N!v#/6K!uW&O!uW+P!z`>h!sj&Q!uO&<O1S6R!tK@1pO1S6S!s_&T!uO:!uU'69!wI,O1S6U!tb%V!t1A1Q1NO1S6WO1S6X!t9&Y!u^02!u^&Z!u^+[O3!sw9W!sg&\!sg%4CO1S6]!'E7&!s$1!#TwE4!$Z}%3!$Z}83!$Z}$3!$Z}B3!$Z}J4!$Z}F!uo-41Q!#3x@42Q5~O2Q!#37542Q!~y$!~q642Q!~[$!}[642Q!}E$!|Z642Q!|D$!|<642Q!{~$!{S642Q!{=$!zz642Q!zl$!zd642Q!zN$!yt642Q!yV$!y;342Q!y,$!x}<!sm23!vX=3!vX=3!vX=3!vX=3!vX=3!vX=3!vX=3!vX=3!vX=3!vX:3!vX?!|UG5!|U%43!|U842!|U$!sD&!|U=42!|UK7!|UR5!xZ=6!xZ=6!xZ=6!xZ=6!xZ=6!xZ=6!xZ=6!xZ=6!xZ=6!xZ:6!xZ@!sk27!v;=7!v;=7!v;=7!v;=7!v;=7!v;=7!v;=7!v;=7!v;:7!v;=!{mG9!{m&7!{m96!{m%7!{mC6!{mK;!{mR9!x==:!x==:!x==:!x==:!x==:!x==:!x==:!x==:!x=::!x=>!si2;!uv=;!uv=;!uv=;!uv=;!uv=;!uv=;!uv=;!uv:;!uv;!{3G=!{3&;!{39:!{3%;!{3C:!{3K?!{3R=!wx=>!wx=>!wx=>!wx=>!wx=>!wx=>!wx=>!wx:>!wx<!sg2?!uY=?!uY=?!uY=?!uY=?!uY=?!uY=?!uY:?!uY9!zQGA!zQ&?!zQ9>!zQ%?!zQC>!zQKC!zQRA!w[=B!w[=B!w[=B!w[=B!w[=B!w[=B!w[:B!w[:!se2C!u<=C!u<=C!u<=C!u<=C!u<=C!u<:C!u<7!yoGE!yo&C!yo9B!yo%C!yoCB!yoKG!yoRE!w>=F!w>=F!w>=F!w>=F!w>=F!w>:F!w>8!sc2G!tw=G!tw=G!tw=G!tw=G!tw:G!tw5!y5GI!y5&G!y59F!y5%G!y5CF!y5KK!y5RI!vy=J!vy=J!vy=J!vy=J!vy:J!vy6!sa2K!tZ=K!tZ=K!tZ=K!tZ:K!tZ3!xSGM!xS&K!xS9J!xS%K!xSCJ!xSKO!xSRM!v\=N!v\=N!v\=N!v\:N!v\4!s_2O!t==O!t==O!t=:O!t=1!wqGQ!wq&O!wq9N!wq%O!wqCN!wqKS!wqRQ!v?=R!v?=R!v?:R!v?2!s]2S!sx=S!sx:S!sx/!w7GU!w7&S!w79R!w7%S!w7CR!w7KW!w7RU!uz=V!uz:V!uz0!s[2W!s[:W!s[,!vUG!&+Q%4!&+Q84!&+Q$4!&+QB4!&+QJ4[!vURY!u]:Z!u]-3UQ!&FEP4^!ul&\!ul9[!ul%\!ulC[!ulK`!ulF!&FES4b!u<&`!u<9_!u<%`!u<C_!u<Kd!u<G!&FER4f!u<&d!u<9c!u<%d!u<Cc!u<Kh!u<G!&FER4j!u<&h!u<9g!u<%h!u<Cg!u<K!'YdF!&FES4n!u<&l!u<9k!u<%l!u<Ck!u<J50!u<G!&FER52!u<%50!u<9o!u<$!sD&!u<>o!u<K4!u<G!&FER5!%KB%5!%KB85!%KB$5!%KBB5!%KBJ5!%KBF!u3%4jg02O!$Ib'O2g02Q!&FT'f0O!&@0&!%Ti&!sH$Rc!sH+!+5S+4k!%U6+4YO2S6^!tz$g02T@p+059!$Jp'+058p+04]!$OY,59!#~J'fO2S6_Q4?!tD,5g02UZ!sP&:!s>+!$0i%1S!v@&!&W[$45O7!s~,:Q!&uu/kO2S6`Q4;!vv,!$#P$5g02VmQ20Q6!'QX$IQ1?Q5b!+4o$6aO1S6bg02WIS6c!t&&<Q1Sf0O1Q4?O4g02XOS6dQ6ag02Y1!u702O2S6eO3i2I1z!wM$If1p,1Sg02YnS6!&|'$1O6Q1IQ6bQ!t1+;!#|}'!t3$Q6e!vq$ZO!u6,;O1O1S6g!vX$g02[1S6h!w\&!s<%3g02[TS6i!s6&2O2Q6i!sh,<!sh%j!sB$Q2EQ!sf+!sI+!&Xp-!{XE!%3f%5!%3f4EQ1=f2!+Ob32!$0N/1!+O_,2!$0Z,!s$1S6k!$'#%l!sv@!+PH12Q29!sy;O1S6m!s{&nn010!s#$20000!uE,!}Y>@!si%o!}\G!%5jD1!t,3!#b&+S6pg02\1S6qg02\RS6rg02]`S6s!yO&@g02^lS6tp+05Bg02`6S6uQ20Q2GQ20!|D$!s0$Q4C!s9'!&gB%!s=%!|B+!s5%!tS+?!uZ%vQ2IQ20O1O3!s$'g02`SS6w!s0$a`S6xg02biS6yO4S6zO3S6{g02d3S6|g02eAS6}g02fOS6~!%\;6!s%U5tO1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7G!$Tc$7HQ1a!tZ$!$XV$g]S7IQ1fO1O4S7JQ2GQ!wo$hkS7KQ2Kg02j9S7LQ!sL&Q!sT-M!sT%Q6|Q7GQ1fQ4?Q!vF/!tG%NO1S7OO1S7PO1S7QO4S7R!s`&!t1+kQ7Q!t%/S!sG/Q7Lg02k]S7TQ1XQ7QO2S7U!sU/V!tX,!ww$lkS7W!sy'!'he$!ut%X!ut-!sg/Y!t>'!uJ/QQ1kQ4;!uJ&!u5%ZO1S7[O4S7\!tq2Q7TQ4Og02n9Q1kQ7[O2S7]O2S7^!t8/_Q2IQ6rO1O3S7`O3S7aO3S7bO3S7cO3S7dO3S7eO3S7fO3S7gg02oGS7!%e1%5@!{~%up,1Sp+02U!$H0&|!$8H'7i!$R2%62!$Sc-6!$TA27j!$Hf&1!#;`17kQ30Q!$[W'6^O2S7l!sc1m!$I?0!$IQ$!$IEK4|Q!$?X&7n!t5'B!t}0C!t}3o!s\$!$AR%7p!sN'<!s\0=!s\3q!$JY54|!$>M'7!$^B&6K!sn0O!sn3sf2!$Th$7tQ5UQ5^Q5LQ5_Q5GQ5`Q5BfC!sE&uQ5:p-0Q20!$KK2g030cS7vQ20f1O2S7w!$KU&g031AS7x!$KZ6g031eS7y!$Kv8!$L5?lg032IS7zg0330S7{Q20Q13O2S7|!$LB%S7}g033SS7~!sp7f3O6S80O7S81Q2XQ5hO1Q7}O8!$Lz:i2J4__x1pB012Ji2K4__p!s4%KS82!v7&1!$fe%f0O2S83!v+$84!s:&!s3$!%u7+12J!s+$KS86f0Q2w!{a&40O!$SF$9i2L!$RV&!$Tu$L!$M7,E!$M[,!$N,$!$N?qi2M!tL'!$U>$M!s+$Li2N!s>'!tv%Ni2O!s8'!$W#$Oi2P!s8'!$UJ$P!s+$H!~3&7iQ!}[+7kQ!}&b7nQ7oQ7pQ!{z87rQ7sQ!{C:Q!{<$!$S[al!$S[+2uO2S87!$S^B!#IQ%uO2!$Sf/!xM~!xM5!s+$!xA&!s+$N!s+$O!s+$!wu&S88!wx=6!'#?&!#Cv$\O1S89O1S8:O1S8;O2S8<!$c^+8;O!$gY'VQ1W!s7$S8!#5,28>!$cf/8;!$cf38?!$cf/!sh0!sF$@!yc~!yc$p-0!s%%!x`$!#5d647S8A!y2$!y_%f1Q!s6%!s+%!#6$$2O2S8Bf2!sK'O4!s2/S8CO4S8D!zB+!#6C;4US8E!z^8!#6Z9!#5h94O6S8F!{R@g0359S8G!u;$|Q87O3S8HQ7z!$e=&aO2S8I!{e&O7!tPR5O6S8J!||A!t=$g035\S8K!w%$!tH%WO2S8LQ10Q3PO1O3S8M!tU+O7!#81+x!vHO!~VA!$h$'2!s%O1!s%Q!$zD$!s$_S8NO2S8O!vV%6?S8P!x-$!$^G$6O2!u@&3TO2S8QO3S8R!#<3&8S!wr;6O6S8TO7S8U!v{+!x#EQ!wz%!wo%8:!wo%V!wo'8!#<m<!#<e&Q4__x!#Ng$Q!#<k$i2R4__p!s:%Ri2S4__p3!s4$SS8W!}c2g036bS8XQ1df!'M3%f!#7]&Y!$VW$2Q1df3Q1eQ8YQ3RO!#us+eQ8NQ2lf2!vJ$O2S8Zf5O2S8[!sp&2!sp$Q!#5+2!#>',Q!#>1$!s+$R!s+$SS8\f0Q3SQ1eQ3Op!'T:$8]Q2r!$cP&Sp+03Ip+03QO!v-%!#8~$!#8`~!#8`3i2T!#=i&!w`%Ti2U!s8'!td%U!s+$!#={~!#={_!#7P3Q!#F#+!~`X7|Q7zQ!#EI+8^!sVD5mQ8H!#5v+!{T@Q!#E#&f0!#D~$_Q1jf0Q8Y!#WS$112Jf0!#]:$!s^$!#?+~!#?+_`O:Q23Q6aQ6a!#Z[%!#_Q-A!$`t$g037<S8aQ!#Y1$CQ!#Y+^6o!#Xu4Q6wO3Q6xQ6yO4S8bQ7HO2!$b+%!#SD&O4Q6dQ6a!w8%c!#e<&g038FS8df0O1Q8aQ8b!#R['2S8eO3S8fO2i2V2bs!x+$VO2eQ!#[Z+Q6zQ7JO4eQ6qQ6rQ6{Q7MQ7fQ4x!#\Z%8a!sJ$!s{,gQ8gO3!sk4MO4eS8h!sn-RQ7eg039CS8i!vI+0!w7?BQ!'cM%4?O4Q!u\,Q!uW&!#dl'3S8j!#^V%V!s-&Ig039aS8k!#Tg/!#eI,!s/+f4Q!t_$!s@-!+wp'!sI'0O!#7Q$IS8l!#3>~!#3>{!~OBg03;5S8m!#3++!~RAS8n!vD+!~U$3!~F%S8of!vU,O1S8!%#+$!~Q~!~Qaq!#nV/!'Jd%wQ4YQ39!$}3$8rO2S8sO2S8tO2S8ug03;\S8v!s],8tQ4qQ1dQ30Q1j!s>/O2S8wO2S8x!sE6!t</4YO2S8yO2S8zO2S8{O2S8|g03<?S8}Q30Q8w!s+${g03<hS8~Q30Q30Q4wp-0Q30O2O3Q4tQ!$y+%j!w_$!ws$2!s4%!~|%=NQ1jf1f0O2O1i2W1y!sJ$W!sP%S90!|-5!%#7%!#ni+Q8tQ8zg03=lS91!t@&!s%/1V!tL/!s19!sJ$Q20!t+%g03>RS92!tv+?5S93Q1V!ty&4O2i2X1m!sc$Xi2Y1n!s1$YS94!vc$W!%=-&WO2S95Q8sQ8yQ!tl9w!tlFw!tl/Q!tg'Q93Q1w!tb,!t]%!tX'6!x7%!sZ&!x@$97Q8rQ4Yg03?YS98!%'N%!s%%39Q39!tO:4!%'N&39f0O1!t9&2S9!&CN$YQ97O<OBOBO<O6S9:!#4C~!#4C9!#S`$!zr$9;!#SH,y!#SH'8z!#E7&S9<!s/'=!#S@0y!#S@39>!#S@0z!#S@19?!#5f+9<f5!#a-$9@Q5UQ5_Q5LQ5`Q5GfB!s?&AQ5BfF!s3&B!#BAE!#N:O7}!#JnA!#Q<&!#L+%4O2S9CO3S9D!#K/21^O1O3S9E!#C/&9F!#Oy-!tNY!#CS%!t5+<O3S9G!#Ca'S9H!#L<BS9!#sk$dQ83!#KQ'!u>%J!'r@$9!'oG%85Q1jf!%JH'OO2S9LO2O2S9M!#K%-S9N!#8t,p+03_O!#ap$9!#7J,M!#7t,!#8-$!#8X$!#8|~!#8|>T!s+$!#J[%O4O3O6O8Q6_Q!#}3,!#DlD!#Bt&GO2!#|X$!#@l;!sO&QO2S9OO3!#@n+!#BJ3R!#C70SQ7d!#LK~!#LK|x!#X,UlQ5!#@E,S9P!|@'g03@>S9Q!#MGW8mQ5l!sz+RO6S9S!|7ET!|7$j!#jx%!#AU%!#}#$g03@bS9!%F_&9V!{w1W!{w-fR!{t0!#Al~!#AlW!+,>%!#J'+QO2Q8gO3O1!zY4S!zY1VQ7cf7!sd1U!sd&!sb4V!sb1YQ7bQ!#w/+!#@-+34Q6`p+02A!{\~!{\_82Q86f0Q36!#5K/\!#pO&!w5-!xU~!xUT!#ok~!#ok~!#okC9C!#o`H34!#o`~!#o`g9X!wm<8<Q8>Q8?Q!#n%~!#n%GQ!#m6CQ!#m1P!#lnAQ!#B:%!#lPD!#l5B!so&!#kjN!#h7J!t%&!#g|L!s+$!#gt%!s+$!,^\$SS9Y!wF3!#g_,9J!#gU29J!#gU+!#g9,34!#g9T9Z!#g9,!#P0,S9[Q30!%fA$!#5H-5!#gC~!#gCE!s+$!#CN/!#g'~!#g'~!#g'Y!#KT11kO2S9\O3S9]!#@{'!#gDA9]Q5mQ9D!#gDT!#JX$!tB%_O2S9`Q1jQ9_Q9J!#gP+Q!#[x~!#[xe9a!#gKG!#I4&X!#f868cO3Q8f!#IH=Y!#eY3aQ!#d{/\Q7`Q!#cc+Q!$K9$6vQ6vf5!#cV%6vQ!#cP'6o!#cJ+!#A\~!#A\^nQ8of!$D7,YO1O1S9b!#mM~!#mMdQ4kQ6v!#aq3;O1S9cO2S9dO2S9eO2Q8vQ6vQ9e!#ac%!$:H%vO2S9fQ1j!sC%O2S9g!#SU$!s<+!t&/1yO2S9hO2S9iO2S9jO2Q8}Q9fQ9g!s+$jQ8~!s/$f!#aR%9f!#aRA9!yA$6v!#\`%6vO2Q9eQ9iQ!#`l^!#`#'95Q9dQ9h!#_t_!#_C'97Q9cQ1yQ!#_3M99Q4;Q1y!#aZ&yO2!#^{$S9kO<O6!{w~!{w06!v,$!x&$l!#^o+9h!#^o'9i!#^o+m!s/'n!#^o/9h!#^o4o!#^o/!sk,!#^o&p!}B<9@Q9m!#^t-Q9AQ5BQ!#^f~!#^f8!#]>20Q1:!'+w%!#:5$qO7S9r!#B:'9r!#T=DsQ!#]N+jf0Q1lO2S9tO2S9u!#]F/l!#9v%!#T?,v!#48-\!#48$wp+05VO2S9x!t7$!#]D~!#]Dx!#:WE9OQ1k!#]-$;!#]->[O2!#]'?\!#:a0!$MO'!#:;54kf0Q9L!#^P$!#:C&!sM4f0!$W@$9!#nq$IS9z!#:h~!#:h\!$J\8!|IF9R!#J{C!$I<+9R!#JQIKS9{!ta&9y!{]%f2O2S9|!vv&!w='!#Im7KS9}f0Q1jQ9b!|7$Q9bfJp+05SO!$G+$!#=-~!#=-d!ym$!#<h%L!#87~!#873!#iv$~!&%&,O!#87+LO2S:!$D<&:!'VM%S:2!&%,0O!#8:3:3!#8:0!sn$4!#8=/:5!#8=>:1!#8=p!#79-!#maC!zB$uQ!#l|0Q!#6L~!#6Lw3O6g03A?S:6Q1k!#CI$:7g03BMS:8!s9%!#^|~!#^|~!#^|E\!#^|H1k!#^|~!#^|g:9!wm6!&9>%lQ1kQ!&/w+::O2S:!#{-,::!$OP1!sH%<!#CH':=!s/'!$OS0::!~45!$OS0!sk,!~1'@!yS~!ySLfG!#|3$:AQ:=!#;'~!#;'+!#X8Ug03CaQ20!#Dz0]O1O3S:BO2!$@Z/!#EjF:B!#a4+!#<`J:C!#<`+9|!#OT$g03DD!+Vg,]!yn%DO1f2!ya$f2Q:D!#E`/!#<y2:E!#<y%w!#FJ$:FQ9wfM!#Em$!#<|-P!{_-!}#~!}#R!#Ej26!#rg0^!#rg:_O4!v\$aS:!$lL${O2O6!s$3g03EBS:H!sa/!$lR%JQ7gO3O4S:IeQ:Ig03FOS:J!sr$!t9'AQ8bO3S:K!s['_!s/'\!$mt2!$n-+!$nx&!$oX+R!sS4J!#Fx&!$C$+!s$%S:LO3S:Mf0O4Q!u-+AQ8bQ:MO4S:NeQ:Ng03GcS:OQ!%:2,5DQ5}O2S:P!%{S<5DQ5~O2S:QQ6!t;$R!sG565O2S:SQ66O3S:T!sG68O2S:UQ6>O3S:V!sG6@O2S:WQ6DO3S:X!sG6FO2S:YQ6GO3S:Z!sG6IO2S:[Q6!v'$\!sG6NO2S:]Q6PO3S:^!sG6QO2S:_Q6RO3S:`!sG6TO2S:aQ6VO3S:b!sG6YO2S:cQ6[O3S:d!sG6\O2S:eQ6]O3S:f!sG5!&&p%P!$}r$:gO2S:hQ1cO3S:iQ5=O2S:jO2S:kO2S:!}r$mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2p+01CQ:OQ:RQ:tf~!s1$TQ:sfz!s1$VQ:rfv!s1$XQ:qfr!s1$ZQ:pfn!s1$\Q:ofj!s1$^Q:nff!s1$`Q:mfb!s1$bQ:lf^!s1$dQ:kfZ!s1$fQ:jfY!s1$iQ5=p!%,d$QO4!s$;!v2,!zT$Q!$LO'DQ!$~UgAO1O1S:u!$L^B:vQ7GO2S:w!{{1:Q!td&:vQ7WQ7GQ7IQ61!#7'$xO2!sT2S!sT-I!&8]$:y!sL4U!sz06}!t$-;!t$%z!&Rp$:yO2S:{!sg4W!sg=A!sg%|!sg/}!sg4Y!sg,:|!sD4[!uj7!'Wh$:~!sT4]!t[3:~!tK-;0!sW4_!tK-z!sD4a!tK7U!tK$;1!sT4c!tK4x!tK/2!sW4e!sW,6~Q7NO1S;3!sL4h!tS1H!su&4!sO&5=!#u`$!s$7S;5eQ;5eg03H>S;6Q:v!{6%2GQ5x!#?Q$ILS;7O2S;8Q!&Ai$;7Q4YQ7GO4Q2GQ!s=/5uQ:x!s=564Q:y!s=67Q:{!s=6?Q:}!s=6EQ:|!s=6HQ:~!s=6MQ;0!s=54hQ:z!sT6SQ;1!s=6XQ;2!s=51WQ;3!s=6PQ;4O4Q2IQ;8!#;Q4!#;[,;9O3S;:eQ;:Q:OQ1dQ2rQ1jp!&B->!s%~!s%C!%CB$!s$AS;;!sKE!s$?S;<O1S;=O2S;>O2S;!-V`$!#mZ&4CO2S;@Q1jQ4CQ!sM%AO2S;B!sM&3L!v`$!+vY,MO1S;!s]$DO2S;E!sO'!$Pp0!sq%FO2S;G!t@0!#7<'B!tm%HO2S;IQ1jQ;HQ1LQ;;O1S;JO2S;KO2S;L!#;I$;MO2S;NO2S;OO2Q:OQ2rQ;>!$6u~!$6ue!%$A+3!$6p~!$6p~!$6p~!$6pB!#P8[!$1&:0!$MHAHQ7zQ!$Lt'O7S;P!$0aH!#OV$!$%Q$!{a%Q!#n=&;R!#O`I;S!%/J'f1Q!$pl$!,=A%;T!#n,$!t%%U!#OF5;Vf0Q2r!z,~!z,oO4Q:OQ;BQ;O!s/$@Q;A!zA~!zA~!zAS!z>AQ!#Va080!$8C,!#_FB7zQ!$zV%!$0r&4BO2O3S;W!$87'!zFIX!%6j/3Tf0O2f!,Fi&fQ2lf1!t&$S;Y!#uR0!zJ'Zf0Q2p!&Zn&47!#5R~!#5R~!#5R~!#5R~!#5RV!$7L$!#5R,!z7I;WQ5mQ!#5D'!yyK[!#5A0f0!#5@%Q1jQ;YQ;=!yo9\f!+u<$T!yr$O2S;]!y|~!y|p!#5I%EQ;NQ:OQ3LQ;D!$PC~!$PCfN!'%N'+03X!}|~!}|~!}|~!}|~!}|a!$fo%M!&n>'!~+K!#@U/C!se,!~4J^!~44!tR$2!#@K%C!~39_f0Q3L!z%~!z%s!~%&GQ;M!~%$0Q;F!$[F~!$[Ft_!~&~!~&~!~&~!~&~!~&>9FO7S;`!}S+!#JJLa!|y/9KO2S;bQ!#J88cf0Q30!xn~!xnt!|o&LQ5=!s/$IQ;K!|o~!|og:FQ!$=;&!|i~!|i~!|i~!|i~!|i>q!#;;WJ!#;;Sd!}@0t!#;4'J!#;48e!#FA$1fQ9wO2!yK~!yKnO4!#qv/!#`^-g03JZS;f!#qh%E!#qh_;H!#qYB;gQ7FO2S;!$L$%;hQ;=O!%J]&!#bB&;fQ;gQ7NO2S;i!sO&i!sO>OO2S;j!sO&j!#A0$!sO8PO2S;!'B9%;k!sx>ZO2S;l!sO&l!ym%2!#mI/S;meQ;meg03KdS;nQ;gQ!#m4$4uQ20O2S;oQ5{!$Px%7FQ;=O4S;pQ2GQ!s@0N!s@&q!s@4OQ;CO4S;r!s@4P!sZ&s!s@4ZQ;JO4S;tQ2IQ;oO1S;u!#k%-vO2S;weQ;wQ1QQ5=eQ5=eS;xg03M3S;y!xv&F!#w`hC!#gJ$z!y,D{Q;uO2S;|eQ;|Q:Og03NBS;}!$%P%E!te&G!tei!+%v$!tbC~Q5{g03OPS<0Q2Eg03P\S<1Q!%vH$!'&r%!/Wn$<2O3S<3Q2KO4S<4O4S<5Q1dQ!u7-!su$Q!sp$Q<1!%v6&YO3S<6!s^&7O4S<8!s^BXQ1aQ!t>%9!s^&:O4S<;!s^BQ!$:3%4`O1S<<O3S<=!sf&>O4S<?!#kn$<@O2S<A!#ki$!#l`%bO2S<B!s4$TQ1ZQ<2O2!$Dn$<C!#:-ZPQ5Q!#:4;!#:-Kf8!$9N$<DQ5Lf;!s3&E!#:<4!#:?&!#:E7!%bX-!%bn&3!s<'Bf3!%bR+O4!%c/'!sO3!s6,!%cC$3O2S<F!#6o$S<G!#;OC!%-?X7z!%]=&AO2S<!%S?&S<I!$;qB!#bmF!$;M-!/a6&O3S<J!#cg&!t2+}O8S<KO8!tDC!%a}W!u]-1\O2S<L!#e7'J!%c@[<IQ8T!#euQGQ!%1Y%IO3S<!$x%'8O8S<N!$w'Hi2Z4__x!$WQ$Z!#?j$!s+$RS<O!zg385!%z6'f2O2S<P!$DF%<Q!s/%!#:V'!z,%Rf4O2S<SQ1dQ<Rf6O2S<T!}|'Tf3!$wv%!$>c-S<!#K:4!$wV$Z!#A$$!s+$RS<Vf0Q2w!#Q?/,1SQ1Zf@p+03a!&:<$!'Lj$!#A=4!#@M$!#@_$!#A=~!#A=?g03QhS<W!u/%YO2S<X!%3X+1Y!$[k$<YO1S<Z!s<%!sQ%TQ1w!sF$ZO2Q!'e'%!sf%[!&5>+S<\g03RIS<]!sG-^Q59!#?D+<[!#?9$<[!sE$!$Ig'<_g03S0S<`!sa-aQ1j!td&2S<!$9r$!s7$!sl%e!sl$f!sl/cg03SWS<d!sl-eQ<Y!uX'Z!$ZM,S<fg03T=S<g!sT-h!sT,<[p,1S!sU,iQ1Z!s>%!s+$W!%Nd,!sa$j!vi,4!vi'kO1S<l!s<&!sV+!vn%4YQ1U!sk3mO2Q6^!vs/nQ<]!sL3o!$MT%!s4%pQ1dQ7lQ1jQ6^!s:$!v0,qQ<`!sd3rQ1j!tq&2S<s!vv&4Y!tG$Q1eQ!&Ce$!sl-tQ<d!sl3uQ<k!vH'm!vv0vQ<g!sT3w!sT,6^!sC+!sZ,xQ<m!sC'0Q!za&!sa%yQ!v`'!zK-!v[$!sK-zO2Q4l!vV/{Q!zF&!sG%|Q!vF%54!uc$l!vF2}Q!z9&!sT%~Q!v6/4l!v6%!'mY$!s\,=0Q!z%&!s\$=1!v1-z!v1/=2Q!y|&!sO%3!sO,4l!y|0=4Q<z!s>%Q20f5Q4wQ5YQ!'^|$!u%%Q<peS=5O1S=6Q!$ki,!sD%S=7f=Q!sE%8!#5u+8O2S=9Q1jf8!sO+:fE!t,0!}H%Q59eS=;O1S=!-#R+f@O2S==Q1jf@!sN&S=!$-;&!#@x/!#SzE9~Q:2Q:3Q!$_U0!%0X'!%5%3!s%%GQ5ag03TcS=?g03UOS=@!$9@$V8S=A!vS$<O2S=BQ!s?+aS=C!s1%WJ!sG$!+kb'=DQ!sZ&;O2S=EO3S=F!s_%!s?':O2S=Gg03WkS=H!sm%XTQ!%V_&=I!sO&2!}f$S=JO3S=KO3O3g03Y=S=LO2S=M!u0%Q=M!#BV&O3O3!#BZ?4!#Bp9!#B7$4O2S=NO4f4!#Bv7!#C='!sE-S=O!sT1!#~;v!#@5/OO2S=P!#Bl&=QQ8TO7S=!$WgC!$XH:!%JiU<J!%Ji/O6S=S!#@|H<HQ8m!#@|$g03YiS=T!sw&7|O3S=UQ=PO3S=!%97+!$Z6C!&&]f!u9$W!$&`AG!u7'7O3S=X!%<{/S=Y!&&PS8O6S=Z!tCA!t5&!#D>&S=[!%=DG!v2g9O6S=\!v2G8RQ8QO3S=]!v22^!v2T:O6S=_!v2B]!v22`!&,<]!&&C<;O6S=a!#I=J!%9z1<2O2O3Q7zQ!%],'S=bO8!s$'!%AKKZi2[4__x4!s4$[!#IL-!s+$Si2\4__p!sF%\i2]4__p5!s4$]i2^4__p6!s4$^!#8TA<SQ<YQ!%Tz'=c!#<5$f4!#E{'f2O2f5O2S=d!#<D&!%Bs%7!#Tp$f4!&'T$=e!%B},8Q1eQ=e!%B},!sY$:!#UK%2lf4!&-}$=f!s-&g!sd-;!sd$g!&+:85!&+:%f=O!&+~&5!#VA+!tp%!s+>!#K[6[!#Ka-!s+$S!s+$\!s+$]!s+$^!%DN-3WO2S=h!#HT%!s4%iQ8]!$J?$fO!#F|$=j!/a`$p,2spfPf>fUp+03]!#LN&3eO!#K|$!#LN$!#L0jHi2_2H!$oU$_i2`2H!&CX$`i2a3H!'qG%ai2b2r!%:,$bi2c2q!s2%ci2d3H!&DV%di2e3H!&FI%ei2f3H!&E0%f!sk'g2H!u4%gi2h2r!t'%hi2i2q!s2%ii2j2H!#O-$ji2k2H!{\%ki2l2H!{n%l!tn'm2H!$gb$m!s+$0i2n1q!s1$ni2o2H!te%oi2p2H!td%pi2q2H!tc%!sP%_i2r1H!s1$r!#hj%!#Qg%Q8aQ;~Q7HO2S=k!z-+!zP$=k!yZ,O2eg03ZLS=lQ;~Q<3O2eQ2Ep-0g03[WS=m!#^F&4O3S=ng03\4S=o!#^j,g03]>S=p!sO0qO4Q!sy%=qO2!&^r,101eQ<5eQ:OQ<8Q<AQ!&#>/!%h~,!#Fs'!#^n$=r!%-u%IS=s!$L3%=r!$L3~!$L3o5!#ur~!#ur~!#uro!#I69!%%eL!#v+[!$KTJ!#;-1!#H}$tO3S=u!#;4/!#uyI=v!u$&;!#\;$Tf1!{:,!#7O3KS=w!$KR/8!yL0!%'+~!%'+j4!%pj1!#4B5GO2S=x!#Rn%!#4B&x!v5,O2e!#3B%<6!#4='Q!#48+7O3S=yQ!#43/Q!#4-+!sE$z!#4-+z!#4-58!#4-$;Q<@!#ks,!'r%$`!#:p%{!&JP$=|O2S=}!tv'{!#l1,=~!#4,~!#4,94|!tq+>!#|=&6`O2S>1!&_0+={!#c11>2!|r%f3!#lW$>3Q5Uf:!s3&4Q5Lf=!s3&5Q5Gf@!s3&6Q5BfD!s3&7!#m#E!#ku~!#Kh%LQ9\O3S>8!#ji2!#jd/!#g|J!#E\$!#EN-S>9!u\3!y7'f2!%BE$2Q!#gm'!#g'I>:!#g'8={f7p+03bp+046!#g'/N!}9-!}K%!}]%!~/%!~G~!~G@HQ<W!z@,;Q!#fm&!s:$!#fl&={O2Q4k!sN,<!#_F,>=Q<]!sA,>!#fe/><!#fe$><!#fe0>?Q<`!s[,@Q!#fT-!s[%e!s[$!#_L->AQ<d!s[,B!#ex+={!#_K->CQ<g!sN,D!sN,><Q6`!sN,EQ={!s=&20Q<jQ<nQ<oQ<qQ<rQ<tQ<uQ<vQ<wQ!#bt2yQ<{Q<|Q<}Q<~Q=0Q=1Q=2Q=3Q!#`E0Q=6Q=7Q=8Q=:Q=<Q!#^h~Q!#^b3Q=?!#]^&E!s/'C!s+$DQ=GO3S>!#]~02bO2S>GQ=J!#~D%=LO2S>H!st&>H!#]Na4Q!#]D==O!s\+!sV,!#y,&!#43B!#\=[!#[OJ>8Q8mQ!#[-{!#ZkILQ9CO3S>I!#W_0>J!#W_<!#ZPB!sr&!#WD'>K!#WD`=\!sd-!#VA+!#7aQ!#V75!s+$\!#Ue>!#UY&!#U0$1kO2Q!#UP=34O2S>L!#UP2>L!#Tj5=fO2f:!#Tc'4!#TcG!#T]O!#TQ$9[Q30Q=jf!%q~+!#T01I!#T'$!#8R$!#T'q!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!sJ-g!s+$!+I~$i!s+$j!s+$k!s+$l!sz-!#R}%!s+$n!s+$o!s+$!%n/$!#Rf%!s+$!#Ra9XO2S>M!#Ra0>M!#Ra/!#EE&9!#EE6:O3S>N!#EE;!sE$O!#EE'>O!#EE5;!#EE$?!$Hc%>1!tU&!#u@'<<!#E&&>P!$E=~!$E=~!$E=9!%DF,!#CiE!%u$'!#MvI>Q!tg&!&zg&!#My$!#C'$!#Mv5>R!$U$4a!#TI~!#TI~!#TI~!#TI~!#TI2`!#hQX<!#hQ3!yKK!$x|&;b!#7G%!}8-!yK7T!$U]4d!#TH~!#THy!#5s5QO2S>U!#LC&!#5s%U!v+,!#5s,=!#5s6>O3S>V!#5s;!sE$W!#5s+W!#5s5?e!$M8,g03][S>X!su/!$IQ$!sx$O2S>YQ<4Q2GQ>YQ<7!s/':!s/'>Q2IQ>Y!$E2+S>ZO4S>[eQ>[Q6qQ5xQ5xQ;7Q20O2S>\Q4uO2S>]Q>]Q5xQ!s7$p-0f0!sM+p-0f1g03^jS>^!'El%5{Q1=Q4u!%~v+!$GL$M!$GLhJO1O1S>_!$GOB>`f1O2!&Zv$f!&Y#%s1si2t1kn200112W00012112s12ti2u1a!s?&u!s?'W12Y!|$$uS>aQ5{!uz%Q5{!uu%!$HC$O4!&%A+S>b!w5$]!sS7GQ1fO4Q4?O4S>c!sN=X!s{4d!sS=QQ1kO4Q4;O4S>e!xQ$]O1S>fO3S>gO3S>hO3S>ig03`5S>j!wl&1b!#q8$Q1UQ2lQ2v!%[a,>k!#OT%l!$9R$!s@-mQ1b!'?W'39!tr+1S>ng03aFS>o!%z4%>nO2S>p!#hU~!#hU]!%an`nQ7zQ5n!#Y\&!%an;!+y<,!vb'!%ax~!%axe>qQ<XQ<\Q<^Q<_Q<aQ<cQ<eQ<fQ<hQ!$<]4!yB+r!#X=+>k!#X=+>l!#X=$!sN+s!#X=-tQ<]!sA,u!#X=0s!#X=%s!#X=1vQ<`!s[,w!#X=0s!#X=%s!#X=1xQ<d!s[,y!#Wm,l!#X=/zQ<g!sN,{!sN-sQ>k!sN,|Q>l!s=&!#X=~!#X=-fMQ=;O1S>}!$8P+H!vB$fH!vA&S>~!#XcY!#XW6Q2!s%5!#XZ1B!#Xc3G!#Xl2>GO3S?0!#XX'!#XZ%!#XN+!#XL7!#Wd06!s64!$6t$6O2S?1O4S?2O4f2!sL&<Ff6!$6e,?3!$S#56!#YL9!s~%5O2S?4O4!sn15!$7K]!#V:B!$7H$32O2S?6Q5mQ!$R,'!#V@E!#Z-`!%7F$!#Dq%!$Te$HO2S?7Q87O3Q5nO3S?8!$6{'Q!$6v+!$9L$!17k%2S?9O3S?:Q?6!&-e'!$T&~!$T&$6WO2S?;!#Yj&?<Q=\O7S?=!vT~Q20Q?7!v0-UQ?;O3S?>!um~0Q8OQ!%<='<HQ8Q!&2l+??Q=_!&j;D!t,@<MQ7zQ!$V?'!#_+GM!y5$!#n@,M!$8#&!tt$?9Q7|!yZ&!y&,7S?@!$4~V!#]e$i2v4__x!$4V$vi2w4__x!$4V$w!#^%5!#4{=1df6Q1jf5!#6<%!#^4+2l!$2o$2u!#A5-!#:t'f3O2S?Af7!#:j+!#79+6O2S?Bf9!sv-f7!sa,4O2S?Cf8!sa4!$4F$6!$4F&<!#^s'!tX$1aO2S?DQ?D!#KS'?D!ti1?D!#CY$f6f5!u,/!s$%!#_D=!#_JBv!s+$w!#_V4!$4{%jf!,71$!uw&NO2fN!0h=$!#_X$OfVf=fTf<f[p+03lO!#@a$!#_Yd!#_M5i2x3H!'Q3%xi2y2r!$2@$yi2z2q!s2%zi2{3H1!#sW${i2|3H!':h%|i2}3H!';/%}!sk'~3H!'R?%~!s+$!#`T~!#`T@:Q!#M}CH!#M}hE!$nKF?E!$5]$?F!z^&G!&O=-O2S?HeQ!s&'6qQ>]Q>aQ>cQ>h!$4J0!uL7!'rF'!$4K&Q!#L'&!s\%u!$4t$?Q8rg03bh!#K=%8rO2!#K:~!#K:~!#K:D=t!#K:M4Y!#K5~!#K5f!wo~!wo`!&\\V!'D4B!$5<$!'D4R8_!#8Q%!$6/$!'D3~!'D3wO:!$4d0S?I!#4r>?E!$4s$?J!$d7$?K!~c+S?LeQ!s&'!#3S+dQ>g!~x+Q!$3o$!$fR+YO2S?!#oH$S?N!#XA/35!#X#,?!$H;%?PQ?M!#XA/?QQ=|!#XA'>ng03dIS?RQ>pQ>q!$h@/!sh%S!#Rg+!$h&11Y!t'%!';h/!sZ$T!#Rs,?U!$h&/!sG%V!#Ry/?T!#Ry$?T!#Ry0?W!$h#/!sa%X!#S#/!sa%e!sa$!#S#-?Y!$gt/!sa%Z!#R]+?M!#S,-?[!$gt/!sT%\!sT-T!$gt4?]Q?M!sC'0Q>;Q>=Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ!$+z2WQ!we+^!v{,?O!vu-P!vu%!sN+_!vo/`Q<]!sA,a!vi1_!vi&_!vi2bQ<`!s[,c!vc1_!vc&_!vc2dQ<d!s[,!$oK,?P!v]0fQ<g!sN,g!sN-_Q?O!sN,hQ?!#Gn$_Q!$/{~!$/{/>}Q>~fU!#Vj$?i!#FW+P!#Vj$P!vG&S?j!#Vj~!#Vv@!#Td$tO2S?k!$gF0?O2S?l!s:1>O2S?m!$1,3BO3Q=JO3S?n!#W?/!$iJ%ekS?o!s[4!sx$70O2S?pO3!t61=O2S?q!#Xj+?0!s~'!u/+J!sX071O2S?r!#YD3F!#YD,H!s/$!$iM'!,Z6&O3S?s!#Bw,=LO2!#YL-!#YNG:!s64!#XN$7O2S?tO4!#YK,!sYC9O2S?u!#ni$f!tB7?4f:!#YD+!sn<8O2S?v!sl$3!#ZB9?!sf?:O2S?w!#pC&!$AhY!$iPV=t!$iP2?x!#VIH!#Y>%1!-ZY$?yO2S?z!#Yf2=t!sN']O2S?{O3Q?;!#Y^d!$cH9<O6S?|!u,G8!xg$}!#]I/S?~!#]L~!#]L3?zQ9C!#]A&@0!#]A<!%2M%2S@1O3S@2Q?}!#]A~!#]A111Q!-kt$S@!#ZW'@4!sfA@3!vx1@5!vx~!vx&!vr+\O3S@6!vm,?:Q@3O3S@7!vR~!vR'?6!uj+8!ze;=O6S@9!v0~!v0%!}D0UQ?6O3S@:!uzL!t&A;!'AR0@;!#aq~Q!#c@%!#aq,@<!v|;>O6S@=!#b4g!yV&9!%9[$@>!#bBM@>!#bB@@1!#bB8@?!#bB+!$A1_v!#b:$i304__x7pB0130i314__x!s`$31i324__x9!s4$2i335__x10!s5$3!#bsP!s%/<k!$pc+@@!#b&%5!#Fu%4Yf:O2f6!#b#/f;Q1jf9!#C%%!#cW27!'4C$!#cW55O2f;O2S@A!#cW4:O2S@BQ1jf:!s~41Tf9!,lE%!sq'6O2S@Cf<!#dJ6;O2f@!#dG-;!s^,7O2S@Df=!s^/!sJ$<Q1fO3S@E!#dW/;!#dW&D!#dW-9!#OQ$@FQ1Tf:!s3&G!#da'@G!us1!sN$!st$f9!#daU!#dy_3!sP$31!s+$2!s+$3!#e9=]!wB$!vf&OO2fIfOfVf]fH!$Ev3Wf^fNf>fUf=f\f<fcfqp+044O!#Tf$!#eNw!s+$xi343H!#cR$34i352r3!s2$5i362q!s2%6i373H2!s3%7i383H22!s3$8i393H21!s3$9!sk':3H1!s3%!#V{$y!s+$z!s+${!s+$|!s+$!#f,%!s+$!#e~~!#e~c?E!$G`$@H!z^&I!#dd1@JeQ!s&'!#X7+eQ>f!#X7+!#T&'34!'4Z%9cg03f!'f6&9c!#d5~!#d5~!#d5F!'<\%yO2S@K!#d@M1y!#d@~!#d@~!#d@~!#d@z!'A0B!#=\$9]Q@K!$ED%!'A;Q9`!#7~%9_!xI$!'A/~!'A/rO:S@L!#3,BQO2S@M!'Ci$@N!',Y%O2S@OeQ!s&':G!#3$$!&g%+g03h8S@P!t%&?E!$><%>bQ>iO3S@QO3S@ReQ@RQ4wQ5b!$>1$@SQ@!t?$TQ1IQ@Sg03iDS@UQ1ng03jQS@V!+Ws+2]Q7ZO1S@W!&NP%@XQ5qQ2GQ2EQ2K!s/IIQ2E!#sd-S@YQ2GQ1?Q;7O1Q6dQ;7!+%Q,@Z!sD6Q!#ZP$!s<'!sJ8[!#Xg$!s<&!$F?,@[g03kkS@\Q2<Q;9Q;vQ3!{T%!#v=`F!#v=8S@]O2Q>ZO5O7Q!wM%^dQ@^g03m=S@_p,2fxQ1nQ@VQ@XQ@YQ@[!te&>Zp+05J!tgcG!tg;`Q6w!#x#$Q!0DY&5HQ2>g03nNS@aQ7IQ6kO1S@bQ2GQ;7Q6~!,{|%!s4+!$CS&!s9&;3!sB,4:!sP/4;!s40<!s40=!s40>!s4+7G!s/&:x!s8']!s/'!+_t%!s]+72!s403!s404!s405!s406!s407!s4+:y!s/'{!s/'}!s/'|!s/'~!s/&;0!s8'z!s8'!v2+4!s/'2!t6-B!tD0C!s40D!s40EO!x+$!{-$3!s$aS@cQ2Ig03o]S@dO1Q@W!t7$oQ!%r-'!%qu'!%qd'!%qS';t!s/&!%q\'2^Q1LQ12Q;!+n]$@e!&^5%!sJ/!#pV%!sB8b!s=84:!s=9;!s=9<!s=9=!s=9>!s=9?!s=85t!s=870!s=9!u\972!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9!wM97!wM97!wM97!wM97!wM97!wM97@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!%yl-!s$cS@fQ2GQ<0Q<3!s/'6!s/'9!s/'=Q2IQ<!#7R,S@gQ2I!$ZU%<0O2O1S@h!sL'Q!$Zp$>]Q;7O2S@iQ5{!s4%Q>eQ7[!uQ%!s=0d!+kU+!sB4cQ7Q!s=6b!sY/IQ@i!tm/jO9S@kQ:M!#?e%4wQ5xg040iS@lQ5b!&~9$2S@mQ5{Q!s9,Q!s[$O4S@nO2Q1IQ@mg0428S@o!#;X+5q!#;[%!#=H4@`!#<I%S@pQ!'#H&8Q@nO3dQ5rg043?S@qQ16f0O1Q16f1O1Q1!&p#$6f2O1f1!,%w$IQ20g043]S@rf3f2O2Q!s/$!#q+$@s!#WD-Q@r!0G9$!s/%!+8E$!sx%3O1!sA$!#wt&@tQ@s!sB&4O1!t$$!sB&g044G!2Za%3f0n20!$`Y&12!s-%0i3;2b2pB013;i3<2b1!s2$<pB012YS@uQ!uR4@tpB113;!s+$<pB1!sO$vf0Q1<Q2=Q1SQ2<O1S@w!+9I&<!w@%!uM$!sK%!uO$Q1<Q@wO2O3d!'/|%rS@xf6f5f4f3f2Q8iQ@SQ@Q!s+$!#EN&!$9F$K!$9FhH!#@F:y!$9I0@zf0O3i3=1l!v>$=f1Q@U!yW7pO7f0O6ON!,%V-g044kS@{Q@zg0466S@|Q@kO1S@}!y2%dQ2D!vA$EQ!2NY$47@S@~g048NQ;9g049\O2SA0Q@}!#w7$KO3SA1!xf$!,#3,!-}s5!tM%:eSA2!$ez%IQ@zQ@kO4!,'=:!/#y%5!/#y3!&x2$!u;$;oSA3!u;%A4O2O1g04=7SA5Q@z!sb$g04>DSA6!sJ&7O!,|8&!#^D&!,$l$!,+u/@{!xM&L!xMiI!$>mFA8Q!wM0!vt5!0YR%SA9!vw2Q!vr+JQA8!vr@!0[V%5!0[8$SA:!vu4A8Q!vh%QA5QA8!s|&!vV9!,0KF!,Ur%5!,UT$SA;!t@-6l!s@,!,-F4>_Q!,-7E!,Ub%SA<!v4/!xL1f0!xH3N!xHiKO1O1SA=!xKD>!xKCP!u='?!xK<LQA>!xK@N!w1&L!w1&@!xK5>!xK/>!s|&!xK3!vH0O!vHiL!vH%A!vHDBQ@}!,<w$!vH11J!#:C$SAC!vQ&Q!s5%D!#3o3!vQ,MQAB!vQ@!/,\%5!/,>$SAE!vQ+1!vQ'B!vQ/B!s|&!vQ1!{nG!,Yo%5!,Yo3!{k%!,YhB5N!v_%F!{zG!,YkF!xO+Q!xO`AF!x@BQ@}f3!x=86!x-%G!u'&T!s5%H!x=>P!u%&R!zRiO!vq%I!zRDJ!yZ@R!xH&P!yZ&K!xK+4!yZ'J!yZ/!~N%!yZ4!v?57!v0%L!v?&U!s5%M!v?>Q!v?&S!v?iP!v?%N!v?DO!v?@!/0~%5!/0`$SAP!v?+5!v?'O!v?/O!sS%!v?0!|qG!,_Q%5S!|q9!,_JB5R!ue%Q!|qGW!wS%R!|tB!x@29!s\%SQ!s_3!x40T!x4&V!x4iS!uM%T!x4DU!x4@V!v|&T!x4&V!w#+8!x4'U!x4/U!sS%!x41!u]/U!u]&W!u]iT!u]%W!u]DX!u]@!/2v%5!/2X$SAY!u]+9!u]'X!u]/X!sS%!u]-!ziG!,ce%5W!zi9!,c^B5V!uc%Z!ziG!,caF!w[+W!w[&Y!#8d`Z!#8dC!wI>Z!v;&X!wI&[!v>+<!wI&!tr%Z!yOiW!vj%\!yOD]!xf/]!tp%!xf0!uE9!/4I%5!/4'$SA^!uE+=Q1S!#hF$A_!sH,O4SA`!+$$+!s{-!sa3!v$+[!v$iX!v$%a!v$DbQ@b!v$+b!u1&IQ@dO1!v,D!1H8%5!1Gr$SAc!uJ+>Q!u}%!1H4&!zp%ef0O1QA`Q@uQ!#U6&6lQA_!+,X&k!#U-16l!#U-'A_!#U-/!#7/&K!sM$kQ1QQ1R!s2%O2dO3QA_O3Q8iQ1=QA_!|S$!u:9!,kn%5!,kP$SAd!u:+@f0!s?,O4i3>1bpB013>f1Q6lf0O6!s{;!0hq%5!0hS$SAe!s{+?!~u&!0hm&g04?MSAf!#3mC!/6{%5!/6]$SAg!#3p3!/6w:9w!$3_$Ah!#3dAa!#:q$i!#3g<f@Q:O!{-1!vN-!tV&!,o:-!3$'-@O3SAj!#5X5[!zj%k!tu&l!#<S+AQ2BO2SAmQ1!3#t'An!tl%SAo!u=1N!u=&!,op5SApO2SAqO2f0Q:OQAjQAqQ!'_B,f@!'_?$Ar!'_?,SA!&A}$!sJ-~O2SAt!'_?$Au!sD265O2SAv!'_<$Aw!sD38O2SAx!'_9$Ay!sD3@O2SAz!'_6$A{!sD3FO2SA|!'_3$A}!sD3IO2SA~!'_0$B0!sD3NO2SB1!'_,$B2!sD3QO2SB3!'_&$B4!sD3TO2SB5!'_#$B6!sD3YO2SB7!'^|$B8!sA0\O2SB9!'^v$B:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBD!}q&!x@%^!-`N%=!t1%f0!wk-!}H%SBEp+01]QArf8Q5}Q4w!#^9$Q5}Q2J!{&%SBFO6!xm$uQBC!t03~!t0163!t&,Gp+01YQAtf8Q5~!t&-~!t&-H!t&&wQBB!t&2!-ms$!t&-6!t&,Ip+01UQAvf8Q65!t&,65!t&-J!t&&yQBA!t&38!t&2>!t&,Kp+01QQAxf8Q68!t&-8!t&-L!t&&{QB@!t&3@!t&2D!t&,Mp+01MQAzf8Q6@!t&-@!t&-N!t&&}QB?!t&3F!t&2G!t&,Op+01IQA|f8Q6F!t&-F!t&-P!t&%B0QB>!t&3I!t&2L!t&,Qp+01EQA~f8Q6I!t&-I!t&-R!t&&2QB=!t&3N!t&2P!t&,Sp+01AQB1f8Q6N!t&-N!t&-T!t&&4QB<!t&3Q!t&2R!t&,Uf|QB3f8Q6Q!t#-Q!t#-V!t#&6QB;!t#3T!t#2V!t#,WfxQB5f8Q6T!t#-T!t#-X!t#&8QB:!t#3Y!t#2[!t#,YftQB7f8Q6Y!t#-Y!t#-ZO6!sv3\!sv2]!sv,[fsQB9f8Q6\!sv-\!sv-\O6O4!s$7QAje!zG$oQApQAlg04?gQ1=Q!#9P$!#B['_!#B[_9w!#BLAg04@EQ@cQ2B!u%$1Q1SQ!++z$9wO2SB]O1SB^f=Q2B!,%v$1=QB^O2!'v0$!t~%B^!#@g'!sd+!#<9']O1O1SB_O2SB`O1!vi/!#<0'!vn%g04AOQ20!sn&1SQB`Q1f!#Bh%1!+$R%Q1SO2!%$R$QB_Q!+<$~!+<$^Q9{Q!+9e&!v&'67!v&%a!+9t$Baf!s<$1!+9t~!+9teB`Q!+2i$B_Q!+,}7:;Q:>Q:?Q!++K~!++KLQ:AQ:=Q:CQ!+$3&!wG+!3F-$B!+>=%Bbfkp+064!+$?~!+$?zO8Q1JfB!}o$f0O6i3?1!tS$3?i3@2_H!|c$@!#Eg$f:f1g04Alf1Q2JQ2JQ5rf0O5O2i3A2Hr!sR$ApB0120SBc!#4S&i3B3Hms!s|$!uQ%ri3C4__rc!s:$C!s^$Bi3D4Hinv!s4$D!,2r$n211100001012!s/$0!#Q'$ri3E3Hf!tA%E!sSEF2HR!sR$F!sRC!s+$1!sL'0!sL-122000i3G1e!u-$Gi3H5Hacc!uQ%Hi3I4Hac!uK%Ii3J4Hsok!s4$Ji3K3Hfb!s3$Ki3L3Hv!s3%Li3M5Hpin!sk%Mi3N4Hsc!$SJ$Ni3O4Hsc!$T?$Oi3P2Hz!u=$P!,C6$WQ6pO1g04C=!+<Q~!+<QA!$^G,!&zb8Cf1!%M^,Bd!$r4B9S!$dr~Q2!$qi'8O2!$dz-Q8FO7SBe!tLC!+Cj,!$MQ:PQ9q!&w'$!$c<MK!vh,9y!$aq'Q1dQ8Zf!-E_%<P!+5p$!+TR$Q1!2&;%!sE%jf3!+Tk2!s+/!$]n0Kf0Q3!#Qz$QAWfEp+03Op+05NO!tu%!%{Zp!$MrN2!&ql,kQ:7!+Rk+O1!+SJ%:KQ!,}v&!+3b,!+3t'SQ!+4@2!,{Z3!,{9-5qQ7LQ!,zy/Bf!$44'3SBgO3SBhO3SBiO3SBjO3SBkO3SBlO3SBmO3SBn!,&k+A!#BB$!,zt'V!&Mc~!&Mco1O!%x@~!%x@d!,nX=!+}vw1!#E`%AQO2SBo!&#p$B!,}C&BoO2Q:!%|N&4k!sS'WO2SBq!%s,%!};/SBr!%yKG8WQ!,aU&!,aI4Mp+03U!+y+~!+y+Li3Q!,aC&8pB213Qi3R!s8'!$fu$Ri3S!s8&!$h%%S!sb$HQ!,[gBBQ!$YD':v!,ZT9!+_v7!+4S%f!%07%BsO!+_~6AQ8b!,Z</:KQ7MQBm!,Z<,eQ8e!+B`/!s[%MO4eSBt!s^-RQBlQ!,Z#JC!,Z#4!,Yg4!+t}+!#3U$!,Yb7!+u2&!s@+8lQ8qQ8uQ!,SW48xQ8|Q!,LJ~!,LJ;9;Q9=Q9>Q!,K30Q!,K+3!+Yw/9IQ!,FX3`O!,FX~!,FX~!,FXK!{]':wQ!,FPC:v!$bD$Bu!+hK9!zn%R!{K1SQBk!#RP~!#RP^TQ!,CC0SO!,CC~!,CCm9OQ8e!,C;1!wD%S!wD1VQBjf8!x9'!+mT$UO2!#3p8V!sb1YQBi!#?N,!~A,!,C;'B!#?R~!#?Re!&8q1]!#?W~!#?We!,>O~!,>O5BpQ!#>aI9YQ!,8}&!,8l99!#>f~!#>fQpB213Q!s+$Rp!#>B-!,2^B!#>B1!,2^<!#={?Y!#={3hQ!#=U/\QBg!#<_,!,2^&oQ6of6!#<R%6oQ2!$V5&:u!,2^~!,2^xZ!#]N$v!,2^~!,2^ioQ!,2@'o!,2@3oO2SBwQ1j!sN'SBx!#Ri$!s<,iO2SBy!,2&$BwQBx!s+$yQ8~!s/$w!,2&%BwO!,2&DoQ6!&4C&6o!,2&+!,/Q~!,/Q29lQ9nQ9oQ!,-:[9sQ9vf0QB_p+05W!#A|~!#A|~!#31FBu!,'8D:v!,'8>!#3;$\!#3;/!#Uf+f0!,ZP/8b!+f%%!#>;7BfO4eQ!+e~$:K!+e~6!+cq1!+dT'BnO3O4SBzeQBzQ!+et1BQ:vO3!sS&BfQ:LO3SB{!+di0BQ:vQB{O4SB|eQB|Q!+dd1E!$+K$B}!+dd=E!$+K$B~!$+K$C0!sG565O2SC1!$+N$C2!sG68O2SC3!$+Q$C4!sG6@O2SC5!$+T$C6!sG6FO2SC7!$+W$C8!sG6IO2SC9!$+Z$C:!sG6NO2SC;!$+]$C<!sG6QO2SC=!$+`$C>!sG6TO2SC?!$+c$C@!sG6YO2SCA!$+f$CB!sG6\O2SCC!$+l$CD!sG5:gO2SCE!+dV$CF!'cC$CGO2SCHO2SC!u[$JO2SCKO2SCLO2SCMO2SC!uS$OO2SCPO2SCQ!+dV$DQ:OQC0QCQp+01@!s4$2QCPf{!s1$4QCOfw!s1$6QCNfs!s1$8QCMfo!s1$:QCLfk!s1$<QCKfg!s1$>QCJfc!s1$@QCIf_!s1$BQCHf[!s1$DQCG!+dd$!u9$p+05=!+dYI!zI$Q8aQ;gQ7GO!+]S1B~!sD,!+c%4C1!sD-!+by3C3!sD-!+bV3C5!sD-!+b33C7!sD-!+b33C9!sD-!+a{3C;!sD,!+ah4C=!sb-!+ah3C?!sb-!+aX3CA!sD-2!sD4C!sD-!+a=3CE!sD-!+a2GCReQCReQ;6Q;g!zl%;9O3SCSeQCSQ:OQ!+Y{$!+YZ$!+Y7$!+Xs1;zO2SCTQ1jQ;zQ;!{-$UO2SCV!{O&WO2SCXO2SCY!+X\~!+X\z4O!+&C~!+&C~!+&C~!+&CAQ;SQ!+U=1!vf~!vfg!+U='CYQ!+U=~!+U=dQ;XQ!+Qm28!zc~!zc~!zc~!zcH[Q;\f0Q!+NX,8!zd~!zdmEQCXQ!+NX~!+NX{Y!zg~!zg~!zg~!zgH^Q!+KA5Y!zj~!zjmGQCWQ!+KA~!+KA|`!zk~!zk~!zk~!zkHaQ!+I>6`!zl~!zllCV!'#Y%CTQCU!zl~!zlg1jQB_!$?U%!#[F%!zn~!zn~!zn~!znGdQ!+Fh,B_!vm~!vmp!+Fh=Q;fQ;{!+EU$CZO2Q1jQCZ!+D2:{!+EU$C!+'w%C[!sO>OO2SC\!sO&\!+EU:{!+EU$C!0\m%C]!sx>ZO2SC^!sO&^!+EU7C_eQC_eQ;nQ;{Q;vO2SC`eQC`Q;xQ;yQ;~!+B1$CaeQCaQ:O!+>[+FQ?EQ<4O4SCbQ!+>t-!s?%7O4SCc!s?6:O4SCd!s?6>O4SCe!#R9%fO2SCg!#R4$<BQ!+>a~!+>aFQ<DQ5LQ!+>S3Q<OQ!+5'B!'L~5!{X/!zh%!zz%!#3G~!#3G@!&t3O!$6t%A!'88&Ch!#}l,L!$kE$CiO1SCj!s<&!$V]1MO1O1SCkO2SCl!%zq%9LQ1UQCl!$7l%Q4k!s3,O!%J2&CmQ<]!s>'SCnQ:!%{t+!$8^,!}T$!$93%Cp!{h&p!$8n/SCqQ<`Q!sL+rQ1j!u3&2SC!+-v&9L!s|-IO2SCt!sV&uO2Q1eQCuQ!&Ei/CvQ<dQ!sL+wQCi!uy&1U!sn'!~q$x!$BB+!sa'yQ<gQ!s?&SCz!sa,!tQ+!v_+Q!v_%{O2SC|!sp%C|!sp,}!vi$!s?%SC~!sj&!$<=&D!&%c$!&F\~!+/}3!xC&:0eO1SD1Q1dQ!+/p&!sA%SD2!&G1$!~G&!~50!#:RE!+/vK!&vjJ!&FS+!&Eb&?mO3SD!&EZ'E!'P;1D4!si&D4Q!'P;J2Q?5!&CF,?3!&v#'?2!&uc-O!&u`]QQ=ZO7SD5!$M}B!&qz~!&4J$HQ8mQ!&qlM!&DFWP!&DF2D6!t6w?9!t64!+'tq=_Q!+-&>=aQ!+,:v?|Q!++<>@9Q!+'Lb!&;&0!$Vol!&@V%9!&<X&D!&@V;?O6SD9!'T\7!&:[h!$V]%B!'Tr3B012]!s+$^i3T4__p!&;#$Ti3U4__p!&;#$U!#4eM!#;E&f4!&:<$SD:Q1dQ?Bf8O2SD;!&8K+6Q1TQ?A!s>%<!#8|&!sC&7!%8F$!&;F'D=!s?&5!s?3>!'VN%!,mD$Tf8!++x$D?!'VN,>Q1eQD?!++x2@!&#f%2lf8!++p$D@!s-&A!sd-A!sd$A!++x89!&:#&C!s?+1ff9O2SDBf!3Cp&Tf9!+,4M!s+;!&wIU!s+$!+,X/pB113T!s+$U!$iO13O1O1SDC!,jk$DDQ3SQ=hQ!+,k-W!&]J$DE!&[Q$!#=V$FfW!4gt$!$9z$DCfXf?f>f]fcfdp+03fp+03jp+03np+05mO!#D3$!$:2p!&:4;!s+$!&9,~!&9,j!'Jf,?!&@C+?F!'YH3?E!++~-Q=n!'JE+FQ?EQ!++S&!s1%!'J73CbeQ:OQCcQCg!$Qj,!++'~!++'z6!#XW~!#XW~!#XWo!'V`cQ=vQ!+%W19!vx0!$8q~!$8qk!+%W:?K!|[,J!+%D3?E!+%D0y!|[3z!|[,!+%$5Cc!|[%dQCfQ:OQ=}Q!+$L~!+$L;>0Q!+#q&Q>3Q5UQ>4Q5LQ>5Q5GQ>6Q5BQ>7Q5:Q>9Q!'{zBc!,ER$!'{z~!'{zj!&sOLChQCmQCnQCqQCrQCvQCwQCyQCzQC}Q!#QM$!#QB~!#QB'QD1Q!#Pm~!#Pm-Q!#PgD!&p$3?qO3Q!+XC$!#PY%G!#PY&G!#PYM!s<76Q!'G>2!#P}==N!#PxH!#PY~!#PYI!'z3$!#PYM!#OkD!#N}u!'z<?aQ!'ygb?|!sd\D8Q@!#Lo@!#Lm~!+QZE!s%%D:Q!#L0,Q1Tf6!&^=$!#L-,D=Q!#KZ534O2SDH!#KZ3H!#Jt5D@!&^f%1dQ=9fB!#Jc'8!#Jc_!#J]gf0Q!#J7$!'{g$DEQ!#Iu$!#9>,!#Iz8R!#Iu,!#8L$!#Iu~!#Iu~!#Iu~!#Iu%@I!#@@'@H!#Iu7!'|?,!'|1-FQ?EQ!'{{&!s1%!#@@4d!#@@$e!'{{+!'{b~!'{b^Q>QQ!'yO6b!#Im~!#Im~!#Im~!#ImU>SQ!'w%6e!#Ir~!#Iry!|J,N!|J,M!'vn3?E!'vn/!'v`-!|J%W!|J,!'vR5Ce!'vR-Q!'vM'!sb%ZO4SDIeQDI!&f7&!'uP?!&[E>A>f!'t-1!'s|6!'sw=DJ!&[7$!'@k,bQ!'q70>nQ>o!'?o&!#voK>rQ>tQ>uQ>vQ>wQ>xQ>yQ>zQ>{Q!'iM2WQ!%/+%Q!#vx:U!#\a$KO2SDL!#vx/DL!#q[&4k!s3,!#<T'<]!s;'!#vr9ZO2SDM!#]8%!y%$jQDN!sm&!sk'`Q!sI&Q!#va8\O2SDO!sk&P!yn%DP!#va/Q<dQ!sI&!#v[6aO2SDQ!sE%!#v[+Q<gQ!s<'!#vU49bO2SDR!sE%D!%|6'!v4$!s<&!sU/Bv!{I&Q!#L%~!#L%5?iQ!'=[[!#L/HQ2!s%;!#us9!#L;'?qQ!'=,1!'mFM8!s64!':l1=Nf8!#L17!snD!':9>5!':9$8!#vfg?<!'fQ1!sdP=aQ!'31~!'31%!'m,$!'2md@8!#KBH!t|b7!t|$:!#x}b@;O!#xPw@1!#xP1!vlZ??Q!'5kG!#ui[@1!%MG&!#vy/!'lD-!#O\j3!'0S$1!#OhA!#3|I!#r='5O2f8!#O,$:!,6>$!'0@:!'lq4?Cf:O!'/C/DBf=!'/<-9Q!'0V-!s9$:!#uL0!s<&8!s<3!#tF,:!#tF&B!#PW$@B!'/Q,@FQ@F!#A]+F!'/=9:!'/=~!'/=D!#QB<!#tg1!&h?$DS!$Fa$!'/W$_!'/W-XO2SDTQ1jf!#<c$fXf_!5[~$!#Qe%SfYf`f@f?f^f>feflfmp+047p+066!'/_k!#QfK34!s+$5!s+$!{_$3!{_$3!%GK$9!sJ-!st%!'/<~!'/<~!'/<'!%n#$I!%n#%@]!&0]0DU!%I58O2SDVeQ!s&'!#HC$DJ!'m:%!'ab@DU!/a+3O2SDWeQ!s&'!su,!'a\0?NQ!'`e2Q!'``'?SQ?UQ?VQ?WQ?XQ?YQ?ZQ?[Q?\Q!']Y[?^Q?`Q?aQ?bQ?cQ?dQ?eQ?fQ?gQ!'[&2!$@\'k!#DC&!#HI'B]!#H//B]!#H/,!s3+!#H/-!s;&!#H/2B`!#G7%!2,q%DX!#G|3!sI&!#G|8!#Is'^O!'L=$DY!sw&Z!#H0%Z!#H04Y!#H0:!st+_!st'[!#H<7[!#H<:!sg+!3,8&D\!#HH%\!#HH/\!#HH4!sa+a!sa%!#HT~!#HT@f]Q=;!&iF$!#5>$X!#:0&!#Hm~!#Hm<!s%/!'_b672O2!#Hx&!']V&?p!#nG3l!'_I%!#I?/!sv$!'_A;4O2!'_>'!'`k'?lQ>F!sk'!'_3:5!ta,!#Jm&!$AT-!'^md!+j32<!#J,&2!s[6!'\}$<O2f<!#J-+!s22!su4!']O%!'_#81!sdCu!#Kb@t!s\8!tv%;O2!#Xc'!'^rX!'^+J!']q>2Q?y!%ZR$!']sg@8!$=r^D9!u?B{!+<V~!+<V4!']o-@2Q?{!']Q~!']Q'?}!#Ib&!'`c~!'`c%!'\[1!'`+f@4!$BS:@O6!#Q%~!#Q%$!'\$0@3!uGN!$I{W6!#PQQ!/wuW!}c%7O2SD]!t>R!']u[!']=<A!x6H!{g\D!+jV&!tN;B!tN0!'\e6!#Rkv3!'#2$3i3V5__x1!s;%Vi3W!s5$!sD%!09=$!#S=c!s%/!'\v'6Q!'\v'<O2!+@Z2=9!,M0$df?Q1jf<!#Sf99!']$5@Cf>O!'\'5!2Qx$f=!'\s6;!'\s'@Df?!sd7>!'[q%!#TS'=Q!'\i'8!#}E$!#Ta1?!#TK1@E!#Tm2@!sH%!#Td-?!#Td&JO!$J+,?O2fL!s7,Tf!248$SD^Q1Tf>!s3&_!#U#'D_!v11!sN$!t,$!u|%!#U#i!#U?k!']V-3V!s+$Wp!#UWND!#UW$`!#UW-g!#UW-!s0$jf!#j\$fLfYf`fgfRfK!$$F2`fZfafhfQfAf@f_f?fff>fmftfuf|p+04?p+06>O!#t?$!#Ui~!#Ui3i3X3H2!#Uj$Xi3Y2r!#UX$Yi3Z2q!s2%Zi3[3H2!#U}$[i3\3H!#3+$3\i3]3H!#3?$3]!sk'^3H2!s`%^p!#Vp~!#Vp~!#VpYDU!%aE8O2SDaeQ!s&'!#U[+eQ>fQ!'S{@DU!'P`$!%V>,O2SDbeQ!s&'!'Su$DJ!%Tx+!'5H+DU!'O;$DceQDcQ!'SO&!'4/22!'S'K5qQ!'S'4Dd!'4n&!t<&edQDeQ!'PL3!sN%!'PL-KQ@y!'OM5IQ2>Q!'OH%mO1SDfQ@c!&cs&Q@WQ@fQ@gQ!'?L,@jO9SDgQB{!up&4wQ!'=f3!sF$O4SDhO!'=f%Q!'=a1!u@&!'=a4y!'=a&Di!&0S'8QDh!'=a$Q!'9rDA8!%eu&!'8P6!tF%Di!'8P6Q@{QA8Q@|QDgO1SDj!'8F7Q@~QA0QDj!#PT$KO3SDkQ!'3}BDg!&gZ1!'3c93!tJ&lO2!'3k16!s@&m!'7KI>`Q!u80DkQ!'2d0!ts0K!sV$!ts4;!ts4>`Q!tk,>`!sb%!tc:!&s2;!'13/6!tO$L!&f%9A=Q!&rd6!'2h0!v$1!'5#-AB!u|4!%Re$2MQ!'0'D!v/5E!w|5B!v/-!'/i&!v/4Q!'3<-P!&SZ_Ck!&o$BDnQDj!'3,,!uk+!'2|'!4l25!ut0NQDn!ut5!&kB,!4n3%5!4n31!%Y~&Dn!v3-D!sy'm!'2vH!',:,!y4'P!y4;IQ!&xr?!'0?2!y?4@{QAJQDj!'1<,!vL,GQ!',fAAO!y96!'+/+!'/H'O!y9/!'+/%!v+3!tK3!'/?&V!wqBR!yk&T!yka{!ykDo!y#@!4qv%5!4qv1!%_C&Do!y#/o!sP%!uy0!x}=V!x}4T!x};TQ!&~qEXf1O2SDp!y1B!wT0SQ!sV3!wK0UQAX!xy6!'&=+!'+t'X!xy/!'&=%!u~1!s~/V!xK&X!xK`DK!xKDq!xK@!5FD%5!5FD1!%d+&Dq!xK/q!sP%!uK-!xI=[!xI4X!xI;\!xIG\!'+<NXQA]!w{6!'#m+!'&o&Ab!w{/!&~P%!uV0!sf/!&~1+!'%8$mO1SDrp!&~9,SDs!'%88!sa2!#vZ'\!&e[`b!xmDtQDf!x/+!',U%!'%%?!&}V,>Q!uT%!&}V&!wC%!'$g$Ds!'$g/nQDr!%|=&mO!'$g1n!'$g'DrO!'$g<m!'$g,m!'$g$Dr!&f~'DrQ!'$g1!&~U,!'$M%!&~T&pB!'$H&n!'$H3!&}[,?!zX&!&}['!'$%E!5K1%5!5K13!sq%!5K&:B!'O;G!5JvA!'#x5!uy-!tP&!'%P-!'#h$AhQ!'#-'Du!'#-2!'%92SDvO2SDw!&~},Dw!s/$sQ!&zI1_!&zI$!&z,$^QArQ!&yk<_!&yk$!&yU$ZQAtQ!&y;<_!&y;$!&x}$VQAvQ!&xc<_!&xc$!&xM$RQAxQ!&x3<_!&x3$!&wu$NQAzQ!&w[<_!&w[$!&wE$JQA|Q!&w'<_!&w'$!&vm$FQA~Q!&vS<_!&vS$!&v=$BQB1Q!&u{<_!&u{$BUf}QB3Q!&uK<_!&uK$BWfyQB5Q!&ts<_!&ts$BYfuQB7Q!&tC3_!&tC$B[ftQB9Q!&skDDuQDvQAhg04DWQAn!$S'~!$S'$1!#}}2m!#~`&!%@<&eQ1fQDx!&T47!s\+o!#~[,!#_T0!$T6F!#e53!&cj1!&cUE!,d@C!&cwD!&bsD!#j@97}!-\>08T!#iDS!+F:?9yQ9!/i~$!#dq&3!#dq&4O2Q<Tf8!w8/!s+2!&bp1!s+$!+A0+9U!#bC/!7@o$Dy!#bC&!#ah%yfHffp+040!x[%!#aJ$!#aPp!$W}W!&@~$2H!#7z%rQ!&oz+!sE$!tS%r!s2$!&ok%!s+$D!&nbF!&o\D!sL$!&oVc!tl$!uo$3H!s+$I!s+$J!s+$K!s+$!v%$3!v5$3!v/$3Oi3_3Hs!#df$_i3`3Hn!&nw$`f0O1n10213>12001021113G1112Y!sU$!ws%0!'K%F!4+W%5!4+W85!4+W$5!4+W:!1pM$!#=>B!4+KCei3a2C!vF%ai3b3Z3!+FM$b!s9'c3UZ!#fD$ci3d3UZ!&r<$di3e2U!xs$3ei3f3AM!%<j$fi3g3AM6!s3$g!wa+0!x/9i3h3AM5!sS$h!sSEi3AM!#Ak$i!sSEj3AM!#_l$j!y87!sS1k3AM!#te$k!sSEl3AM!#uI$l!sSEm3AM!#v9$m!sS?!&yP$n2Q!tT%ni3o3Q2!vr%o!{n+!uc<p3Q2!ve%p!&yGDq3Q2!ve%q!sSEr3Q2!ve%r!sSEs3Q2!u7%s!sSEt3Q2!ve%t!sSEu3Q2!ve%u!sSEv3Q1!+Wv$v!sSEw3Q1!%DX$w!sSEx2Q!t#%x!xhEy2Q!s~%y!xgEz3A!38h$3zi3{3Wao!s3${i3|4Wlb!&|O$|i3}3Ww!s3%}i3~3US!}R%~i403L!xC%40i413L8!tJ$41!yRD423L7!w{$42!uwD433L1!~;$43!uxD442L!s2$44!sRE52L!u$%5!sRE63L9!tS%6!u$E73L8!tT%7!sSE83L6!vd%8!sSE93L5!tU%9!sSE:3L4!tU%:!sSE;3L4!v+%;!sSE<3L!$&o$4<!z#D4=2G!sR%=i4>2G!}6$4>!s^+0!s^8ui4?3_H!s_%?i4@3SST!s3$@!wsEA3SPB!sS$A!sSEB3_H!tb%B!sSEC3_H!vq%C!sSCpB013!t{FD3SSS!sy$D!sSEE3RTC!sS$E!w?C!#>PE2!'ca%2!3oY82!3oY$2!3oYB2!3oYJ2!3oYCe!x^'F2A!{N%F!y??!v3%G2A5!sR$G!sRC!xU2!sL?!xNlH2A!yu%H!sREI2A!yt%I!xLg:!xL&8!xL97!xL%8!xLC7!xLK<!#D&D4J3HHIpB214Ji4K3Hfl!s3$Ki4L3HKF!s3$Li4M3HIN!v$$Mi4N4HOU!~[%N!x|EO5Hstrm!sU$O!w9EP3H!#32%P!sSEQ3HHD!sS$Q!sSER3HPV!sS$R!sSES2HW!sR$S!sRET2H!#37$T!sREU3Hsp!sS$U!yiCi4V2H!#3c$Vi4W4HGR!vd%Wi4X2MF!s2$X!tAEY3_H!}r%Y!sSEZ3_H!}s%Z!sSE[3_H!#;q$[!sSC!y>E\3_H3!ss$\!sSC!sL$?!syE]2Zs!sR$]!sxH!#9fC!sL$!#47e2!sr'\i4^2MP!s2$^!w6E_2M!z#%_!txH?!sLH!ul~!ul1!u:%`3Hsc!sy$`!sS'1!{g<a4El!1b8$4ai4b3Eh!s3%b!xjEc3Ew!sS%c!sS=i4d3HS!z4%di4e3HRZ!s3$e!t/Ef2H!#4V$f!u>+0!u>;g3Hav!sS$gi4h3P2!}F%hi4i3HRG!s3$ii4j4HSPL!s4$ji4k3HA!~C%ki4l3HDI!s3$li4m1X!s1$!1Wf&4n2m!#:r$ni4o4reg!up%oo").
Qed.

End Walk.
End FXG.
