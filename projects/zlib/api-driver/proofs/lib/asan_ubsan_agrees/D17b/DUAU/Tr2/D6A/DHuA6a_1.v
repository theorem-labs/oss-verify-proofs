(*               (            helper;             brief,            MINE): D17b/DUAU/Tr2/D6A/DHuA6a_1.v, the AU port
   of the 11-15 Both text D17b/Both/D6A/DHuA6a_1.v (             , unreplayed, five-pattern guard OK, md5
   d702f4f49a684b27c3efadc461da3760) by the Both route: port_r4 +             (           = r16 byte-identical),
   retarget_r5 +             (0 rows), then decscan r17 / relabel_au r17        (bundle                          ,
   TOOLS         ), every line decided.     by counted          x1 R2 x1 R3 x1 R4 x1 R5 x1 R6 x1 (               ,
   rules with meanings; cited 9706f888 in the line below, the file is now 32f3aa7f: its first comment line was
   corrected after the run, rules unchanged). Values kept: 2^16 (bounds, symex CFG sizes) and 2^31. REVIEW-GOT
   a___asan_memcpy_2 = the slot holding the shadow-base variable on both images; REVIEW-CODEBOUND names = the walked
   function's own branch points. Comment addresses: the both-patched.dis listing (= the Both table + 0xde8 for these
   functions) written as function + offset from each comment's own base (                 ), other cells by name
   (                ). Relabel data check: the zlib tables and descriptors the walk reads are BYTES-EQUAL /
   POINTERS-SAME on both images (                               ); every walked function is dis-EQUAL (         's
   defl/discmpF_ files). Proof-using pins (           ): 9, each the compiler's suggestion on the PRE-speed text
   (round dfs1). Speed edits, proof only:            's keep_arith (    ; the 11-15 tactic kept as each first [..]'s
   fallback); the symexF open-assert block (word for word from the placed AU InitBlk6a,           /            ) on 1
   run sentence(s), each assert in its own sentence(s) (                      ,             ); pro_fin's steps as
   separate sentences, the frame cells one goal per sentence where a part is slow (1 use(s);                      ;
   the Ltac pro_fin itself kept). Closed types kernel-compared against the pre-speed text (src/Kc_DF_DHuA6a_1.v;
                      carry rule). *)
(* RETARGET     (                               ,                         ): R1 x1 R2 x1 R3 x1 R4 x1 R5 x1 R6 x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*                           (Both/ layer, deflate half;                                         section 3):
   deflate_huff on the patched checksum_fuzzer_dsl BOTH image (ASan + UBSan; AddrAU.f_deflate_huff, 2336
   bytes; listing                                                    l.105317-      ), the kit and the prologue.
   Made by                                           from the ASan text D6A/DHuA6a_1.v (                    's
              over        's DSlA6a_1), editing only what the both listing changes:
   - the frame is 208 bytes (ASan 288): the 13 saved registers at SP + 104 .. SP + 200 (ra at SP + 200, s0 at
     SP + 192, .., s11 at SP + 104) and 13 spill slots SP + 0 .. SP + 96 below them (SPLL), all stored by the
     prologue and none stored again (so the ASan tail's second spill predicate is gone: the both tail spills
     nothing);
   - the stack window K = 208 + TFB_FRAME6a (both TreesApiF6a: 128 + 4608): 4944;
   - the shadow base is s2 (ASan s6); the loop head is f + 0x10c (ASan f + 0x12c); its registers are HREGSL below;
   - the both code CALLS flush_pending (three sites) where the ASan code inlined it (_tr_flush_bits and
     __asan_memcpy): the ASan inline copy's store tower is gone; the stops are the both code's block heads;
   - UBSan's checks (30 sites) go to the one trap at f + 0x788 and none is taken; the prologue's is S & 7 (+0x44);
   - the image: the .got slot AddrAU.a___asan_memcpy_2 holds the shadow variable's address (AddrAU.d___asan_shadow_memory_dynamic_address);
     DKF's image ranges in the AU kit's names (AddrAU.img_lo .. AddrAU.img_hi and its shadow, DeflKitF6a.dkf_imgsh). *)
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
Ltac2 kr_t_DHuA6a_1 () := KReplay.lz_vm "#%?hC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC<!spZ4D17b4DUAU3Tr23D6A9DeflKit6a7DI_initC=!t'l8DHuA6a_13FXG<DHUF_FRAME6a!t3{9!t3&6a!vBx2DI!s~n:!s~&A6a6dka_af!t'y4AF6a!|m83and00!zW_7BitsLib2BR!u3n6Segs6a8s6a_segs!x;yFdC56Stdlib6ZArith6BinInt1Z3mulC:!#3}ZZlibSpec6zmodel<DeflateState>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#9:>0!w^~_!yf$!t-x<ds_hash!t1$!#=?9x!#=Y39Datatypes6option00I!#3qZ4LibA5ExecF7mstepsF!#>Wgmkst!#4gt7s6a_rom!#6X^6MemRel9!s7$_outK!v|;4list02!wD<4prod00K!sFA1!#5c<sub!tKB1C>!vbl!#=g/4Walk5FRMSL!t1~lk4SPL!t0~alk6HREGSL!wl=bool!#<{`9!#DT$Tac6reg_inK!t;A2!#>8f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#5pk9TreeM!s0$tree_len!t{i9dsl_pendA!#3>e6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#En7no!#5E<!#9C&2!vDf5cell!x+i8p!#AQ%!u/<3nat!#PT3!sE21!zel6ZIface7arr_len!s~xge!~Vi6p!#C}$!srjhea!{_aZ!#4>&z!#4>q6p_strm!tkh9zsl_inpu!#@On<DeflBlkApi6a:zsl_outA!#SUy6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!#Cq;2le!#D5<p!#52-!#LK5!#Dp=ad!#Sr<2lt!{vh6zp_out!t6<6of_natC!#9N;length!#MXx:cs_out_!#R;{<cs_avail!#Bkc!vn'5zp_in!t|y8cs!#4is!{R,5dsh_K!t%x9dsh_flush!#a?}hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!#3d%s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#FFd!|-'8z!#G<&!vqm8RtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!#LK75proj1!wIr9shbase_ok!wOq6uar_on!}1]Lib4Step8rw!{7%!|<w8A_UARGOTI!tv_5!ss$4cell00K!spk!#xiA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#8G$!t,o!|5%E1<!|6&!#UNc!#V?%!xR$!~&r7A_SHGOT!s}wVAR!#8KrSHBI!#gD@!#koe3rdn!#[XC1!$/F:?!s<26BvBase=!}2$le_byte!#4Gn7TrApi6a6ubt_S8!#FcxUBT_!#Ml<6modulo!w@e9u64_range!#4w@;bv_unsigned!ugx8apart_ijC4!uj&9micromega;ZifyClasses;rew_iff_rev!#<o2Peano2lt!siB5mkrelI!#`8?0!wA34Znat5Nat2Z6inj_lt!$2O72eq!#S04!sb-9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!x{;>pow_po!t#'!#wh7!$47$0!sj<:pow!sf9!v7,:comparison!sp>7!sL%eI!uV5:ZM!wV,!s\$!yT$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#5b<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#tKA1!sxA=!sx0C!xo<4fin!#g3_:FillWinMem5apar!#\/,5Lists7ListDef3nth!#QY_@!#bB,_free:zr_!#S_%!#6Px!#s&$_i!#^R;3fst!uJq3ZRF!t==s!y,/!v}16Forall02I!#C<^!#{h$8sideco!$:[b!st+c_deno!#_]_!#}R+3mkE!v@=app!t5i6NoVa!#G&`!ss,2F!$$Gi3F0'K!xOo1K!$Lb?5Instr;branch_!sX$2!tN_!$H7,4expr0;!stp!tjq1!w0p3!stf6!#5E$!thr5C!vTi2ed!#Zp78eq_ind_r!$:y8or!#@NA2!#@0E8!sJF5!#>+H3!#>vD4!sIE!u'G3!sJF6!t9E3!#Dy<add_0_r!#4'h=symex_read_le!vkI!#uK<9mod_small!#K4A9and_morph!sOB6eq_if!$/Y88!#L`$f!t;C6mkapp2!sLB3in!#M}68ZifyInst7Inj_Z_Z!#M^Dapp!xOE7!#TgRbytes_le_to_Z!#>pB1!#=ze9scs!#={n=!tj%_of_rev!#P773and01C3!#S{$7tactics<f_equal_help!#8\o3!uPi7pins_okI!tjo0!#7hjvv!u\i8vb_go!#Avk8f!sup7rg!su$I!#=$l!#GOf7flat_ok!sqf6sok_ok!#3>J>Riscv!sE+8store!tXb!w5,>!#9-$!s{'!#>D2!#\c%e!#[yEe!#6OA7!#]r%!#?5?!#;u<6to_na!#4qi8!y{&!zr]!$TC,6acc_in!sqg<rng_acc_litZ!$NQ~k3FRf!t/~!t/$i!ws_7!ws%F7accs!{Ub!sr'8run_accs!$kJz5dhuCA!zbi;entry_state!usg<!~H$F!#]W%!#4ud9sym!tl%!#La`!#;w3:!#8Ifs!v\$!#{R]!sr5!u\q8!$?6?3I!wgp!#;Hf3run!$f_=N00!#ps@5bv_eq!#<yfregs!#<yj_reg!#@Hjchang!$Vv`!st-sr_pi!$YU`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#LJd!vF+_log!#ym[7CatExec6w!#}&$!#@X:4lxor!$JN<div!#S+76!#ZH$!#=K~k:DI_st_topS!u}dD!$Jr$_!$$70!u4~k>AF_!wB%!u8$!#za9x!#S[a!$/c$@!s7$_out!tA&!szf>!sz,refl!#_x75Fals!#7wb!t=%:in_frang!u3h;sub!su+!xT~k<cell_wo_offS!t8~lk=!t8-0S!vB_<BuildTreeLibB!s}%rite_same_!$TG=4andb!#32<leb!#p}<orb!v=~lkC!u>3eqS!%4K{mod8!x`%!#i<:tra!#;tg6s!$f[c!#=\+:!$t;$_sub".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the stack window below the entry sp: the 208-byte frame (both listing l.105318, add sp,sp,-208) and, below it,
   the deepest callee's window, written from the laid names (          's ruling                                  ):
   the callees are _tr_flush_block (Both/D6A/TreesApiF6a.TFB_FRAME6a = 128 + BT_FRAME6a = 4736), fill_window
   (Both/D6A/CalleeFw6a.FW_STK = 4608) and flush_pending (its frame 112 + __asan_memcpy's 4096 = 4208, FlushPendF6a's
   HK96), so the deepest is _tr_flush_block: 208 + 4736 = 4944, computed from the names at each build *)
Definition DHUF_FR6a : Z := 208.
Definition DHUF_FRAME6a : Z :=
  Eval vm_compute in (DHUF_FR6a + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a).

(* stops (both): the loop head, the fill's return, the tally's entry, its splits (before and after the tree count:
   a store at a symbolic offset from S and a later fixed-offset access of S never share a run,        's lesson (1)),
   the loop's flush and its two call returns (_tr_flush_block, flush_pending); the tail's entry, the FINISH flush's
   entry and its two call returns, the other flush's entry and its two call returns; block_done and the epilogue;
   and the callees *)
Definition dhuCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x10c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x124));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x134)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x2ac));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x2b8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x304));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x398)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x3c8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x4e8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x510));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x60c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x63c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x574)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x6e4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x714)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x748));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x74c));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Lemma land7_4S : forall S k, S mod 8 = 0 -> k mod 8 = 4 -> 0 <= S -> 0 <= k -> Z.land (S + k) 7 = 4.
Proof using .
  intros S k H8 Hk HS Hk0. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  rewrite Z.add_mod, H8, Hk by lia. reflexivity.
Qed.

(* a shadow byte of a LowMem / HighMem address is apart from any LowMem / HighMem range: symex's separation goals
   between a shadow read and an earlier store *)
Lemma sh_apartS : forall x lo hi L N L2 N2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng L N -> L <= x < L + N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng L2 N2 -> L2 <= lo -> hi <= L2 + N2 ->
  x / 2 ^ 3 + 2147450881 <= lo \/ hi <= x / 2 ^ 3 + 2147450880.
Proof using . intros x lo hi L N L2 N2 H1 Hx H2 Hlo Hhi. unfold amem_rng, SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. Qed.

(* a negative 64-bit register value read unsigned *)
Lemma mod64_negS : forall d, - 2 ^ 63 <= d < 0 -> d mod 2 ^ 64 = d + 2 ^ 64.
Proof using .
  intros d Hd. rewrite <- (Z.mod_small (d + 2 ^ 64) (2 ^ 64)) by lia.
  rewrite <- Zplus_mod_idemp_r, Z_mod_same_full, Z.add_0_r. reflexivity.
Qed.

(* an amem range's bounds without the disjunction (sh_rd needs P + len <= 2 ^ 60) *)
Lemma amem_bndS : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof using . intros a n H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.

Lemma mod8_offS : forall S k, S mod 8 = 0 -> (S + k) mod 2 ^ 3 = k mod 8.
Proof using . intros S k H. change (2 ^ 3) with 8. rewrite Z.add_mod, H by lia. rewrite Z.add_0_l, Z.mod_mod by lia. reflexivity. Qed.


(* the low three bits of S + k for an 8-aligned S *)
Lemma land7_kS : forall S k, S mod 8 = 0 -> 0 <= S -> 0 <= k -> Z.land (S + k) 7 = k mod 8.
Proof using .
  intros S k H8 HS Hk. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  rewrite Z.add_mod, H8 by lia. rewrite Z.add_0_l, Z.mod_mod by lia. reflexivity.
Qed.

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
Local Abbreviation K := DHUF_FRAME6a.
Local Abbreviation FR := DHUF_FR6a.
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
                eapply (sh_apartS a lo hi _ _ _ _ H1);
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
(*                    (proof only): the symexF open-assert block below is copied WORD FOR WORD from the placed AU
   D17b/DUAU/Tr2/D6A/InitBlk6a.v (         , =            's ASan InitBlk6a ed.2 block); run_open / scm are this
   text's own run with symexF_open and the match run puts after symexF. *)
(*             (     /     , proof only;                   /       ): the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as       's                  (placed) does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=   (*                     obF_acc up to its per-goal `try symexF_acc` *)
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac scm :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs dhuCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.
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
        | rewrite land7_4S by lia; reflexivity
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, DHUF_FRAME6a in H.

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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DHUF_FR6a; lia)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, DHUF_FRAME6a in *;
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

(** * The frame: the saved registers and the spill slots *)
Definition FRMSL (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 200) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 192) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 184) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 176) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 168) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 160) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 152) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 144) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 136) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 128) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 120) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 112) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 104) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 27)).

(* both: the 13 spill slots in the prologue's store order (deflate_huff+0x40 .. deflate_huff+0x108): flush (SP + 32), &block_start (48),
   the 32-bit mask (40), &dyn_ltree (56) and its complement (64; `not` = Z.lxor x (-1)), &match_length (80), &window
   (96), the three shadow-check bounds of lookahead / strstart / sym_next (8, 16, 24: k mod 8 + 3 = 7) and
   match_length's (0: 3), the shadow bytes of match_length (72) and window (88). The slots 0 .. 24 are read only in
   the shadow checks' slow blocks, which a walk never enters *)
Definition SPLL (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 32) 8 flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 48) 8 (S + 152)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 40) 8 4294967295 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 56) 8 (S + 212)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 64) 8 (Z.lxor (S + 212) (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 80) 8 (S + 160)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 96) 8 (S + 96) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 8) 8 7 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 0) 8 3
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 16) 8 7
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 72) 8 ((S + 160) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 88) 8 ((S + 96) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 24) 8 7.

(* both: the registers at the loop head (f + 0x10c), all callee-saved: s0 = S, s1 = &strstart, s2 = the shadow base,
   s3 / s4 = the shadow bytes of &sym_buf / &sym_next, s5 = &sym_next, s6 = &lookahead, s7 = lookahead's shadow byte,
   s8 = &sym_buf, s9 = &sym_end, s11 = strstart's shadow byte (s10 is set by the flush only, and not read at the
   head) *)
Definition HREGSL (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5888) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5900) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5888) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5904)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.

(* both: back from fill_window: the head's registers are all callee-saved, so FRETH is HREGSL's set *)
Definition FRETH (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5888) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5900) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5888) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5904)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.
(* both: at the fill_window call (deflate_huff+0x120, ra = f + 0x124) *)
Definition FREGSH (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x124)) : word) /\ FRETH R.

(* what _tr_tally_dist reads outside the kit: the two code tables' shadow (TreesApiF6a.trees_tab_shz's) and the two
   .got slots holding their addresses (the slots of &_length_code and &_dist_code;                /        fit
   question to          ) *)
(*                     , zlib 1.4: the tables are reached pc-relatively (auipc), so 1.3.1's two .got slots
   are gone from TABFL *)
Definition TABFL (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__length_code 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 512.

(* a range all of whose points miss the image lies wholly on one side of it *)
Lemma img_apartL : forall a n, (forall x, a <= x < a + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False) -> 0 < n ->
  a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= a.
Proof using.
  intros a n H Hn. destruct (Z_le_gt_dec (a + n) IMG6A_LO) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec IMG6A_HI a) as [G|G]; [right; exact G|]. exfalso.
  apply (H (Z.max a IMG6A_LO)); unfold IMG6A_LO, IMG6A_HI in *; lia.
Qed.

(* the two code tables' bytes, from the tables' clear-ROM fact (rod6a's first half) and TreesRodA6a's image check *)
Lemma lc_cellsL : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.rom_clear m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.tr_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.tr_hi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__length_code 1 1 256 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.length_code_a).
Proof using.
  intros m H. pose proof TreesRodA6a.trodA_ok6a as HOK. pose proof HOK as C0. apply proj1 in C0.
  pose proof HOK as B. do 16 (apply proj2 in B). destruct B as (B0 & _).
  cbn [tr_length_code tr_lo tr_hi R6a] in C0, B0, H.
  intros i Hi. replace (AddrAU.d__length_code + 1 * i) with (AddrAU.d__length_code + i) by lia.
  apply (tab_cell1 s6a_segs m _ _ 256%nat); [exact C0 | intros x Hx; apply H; lia | lia | lia | lia].
Qed.
Lemma dc_cellsL : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.rom_clear m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.tr_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.tr_hi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 1 1 512 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a).
Proof using.
  intros m H. pose proof TreesRodA6a.trodA_ok6a as HOK. pose proof HOK as C1. apply proj2 in C1. apply proj1 in C1.
  pose proof HOK as B. do 16 (apply proj2 in B). destruct B as (_ & B1 & _).
  cbn [tr_dist_code tr_lo tr_hi R6a] in C1, B1, H.
  intros i Hi. replace (AddrAU.d__dist_code + 1 * i) with (AddrAU.d__dist_code + i) by lia.
  apply (tab_cell1 s6a_segs m _ _ 512%nat); [exact C1 | intros x Hx; apply H; lia | lia | lia | lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

(* a run's end: DI and AF across its frame stores, the frame facts, the registers *)
Local Ltac pro_fin HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 208) by lia; assert (HB1 : sp - 208 + 208 <= 2 ^ 64) by lia;
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M; exists R, M; split; [exact Hms|];
    split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
    split; [unfold FRMSL; repeat split; frame_cells|];
    split; [unfold SPLL; repeat split; frame_cells|];
    split; [unfold HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

(** * The prologue: entry -> +0x10c (the loop head).  both: one branch (S & 7 at +0x44, to the trap at +0x788, not
    taken), two image reads (the shadow-base .got slot, then the shadow base) *)
Lemma pro_blkL : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff + 0x10c)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI M M ds /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 208, 208)] mem M /\ FRMSL M regs /\ SPLL M /\ HREGSL R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [2; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18; 19; 20; 21; 22; 23; 24; 25;
                                  27]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_1 ()) [] "#EAKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3O2g006mS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gp,5flush!sl12!sl-!ue,J!si-J!si/2sp!sf13!sf-3O1!s^-!s7%!sc$S1KO2p,2raO3g0087p,3ROMp,3memp,1Sp,1pp,2zpp,2ds!tx'!sX$!tB$g009TS1Lg00;9S1Mp,2HHO<g00<[S1N!suC2spQ1LQ1!sI+!s+%2dsO<S1Og00>3!taS!sw'2HA!tW$?PS1P!tKFO8S1Qf1Q!tE$@kS1Rg00AFg00BMS1S!wO'!s%21!s/-!s%5!sA+!x,&TO1S1UO1S1VO1!s$/S1W!s71!s;%X!tD:!s{%WO1S1Y!s\5Z!tz=!sT6[g00Ch!v?=O6S1\!wE1g00E@S1]g00E]S1^!wx%1!tE$7O1O2S1_!x:/;S1`Q!vn$GB!y%Xg00HZS1a!t7&g00J:S1b!s5,KXS1c!s5,M6S1d!s5&O?S1eQ1RQ1?g00NTS1fg00O2S1g!u-+!s0'O3S1h!sR%Q!sM$PRS1i!sM+i!sM-j!sJ%Q!ut-^!sE-kO2S1lO2S1mO2S1ng00R5S1oQ1>!s%$o!#4;$ROS1pQ!#5;%8!wW%qO1S1rpB1000S1sQ1s!vZ%S1S1tQ1Sp,3RNGg00T?S1up,2fxf:!~L$<!xg-1!s+-2!zN-1!sG41!w{$S1vO1S1wO1S1x!tW%y!s,%z!yJ3!yP'{Q1EO3S1|!wk+UFS1}O5Q!te'1!te42!tn71Q!t3=~!t3%20f0Q1}O5S21O4!wi$!#3dLf0f0!wb%<S22!sc$!~pAf0O8S23!w>%V`S24g00WmS25g00XMS26!xi$fO2S27g00XmS28!s9%g00YMS29!st&B!ul4TO1S2:O1S2;!uX$2<O1S2=O1S2>O2S2?Q2>O4g00YjS2@Q27!yg$2A!u^%f0O3S2B!th%ZJS2Cf0f:O2!s7%[mS2Df0O1!s5%]OS2Ef1O1!yx$5O1S2F!{m%_3S2Gg00_SS2Hf0Q25Q2F!#9$&J!w9&I!s=1B!z`$S2!sE'K!sE4vO1S2L!sE&M!sE1D!s=&N!s=1I!s=&O!ss4UO1!sB$!s?32:!s?:!{5,!#6l$2PO1S2Q!sT;1Q!sG%R!sG;9O1S2S!t9<!uc$!x;$U!u:&V!sM4wO1S2W!sE&X!sl7CO1S2YO1S2Z!sM&[!tx6!sM%\O1S2]!sM&^!st7HO1S2_O1S2`!sM&a!st7!sM$bO1S2c!sM&d!st7UO1S2eO1S2f!sM&g!sM4VO1S2h!sE&i!w'7!{Q$jO1S2k!sM&lQ2@Q2FO1O3!s$GS2mO2g00``S2nO3S2o!#@t,f1O2S2pQ1@f<f1O2O3!#67$i201rpB1120O2!s$/i211MpB0121O2i221R!s3$2O2f0Q1`Q1n!~~$eQ1mQ!#7U/!#7/%Q!#7&,!#5>'>Q!#5[&Q1}O5Q!#4R&!#3s$23!s+$B!s+$Cf0f>!}f$Q!}a+Q!}\&2FQ!uS+!uJ%@!uJ/!uE7!u@'!u;/!u2%RQ1hQ1l!u;MB!u;QB!u;LD!u;W!u2%RQ1jQ1k!u;MF!u;QF!u;LH!u;WjQ1kg00a@Q1SQ1XQ1ZQ1[Q!#B,2Q!#Ad/f=O<!#7e$bK!s]/!#;-3dsO8S2q!sR%c\!v&%!sI+2dsO4S2r!sE%dlS2s!#@7'Rg00fI!sW/p!sW+t!u|$4!ts-3memO3S2u!s_%gXS2v!t8,g00hbO3S2w!s_$v!#>J'j0S2xp,1pO1Q1_O3S2y!#A&$kCS2z!vz$r!#:r'1g00k\S2{Q1qO1S2|O3O1Q!sM2!w_$!s@$!~B'31x!wQ$3S2}O2S2~O2S30O2S31O2S32O2S33O2S34!xV&qQ34!ycMK!ycQK!ycLM!ycV!u2&RQ2rQ33!u;MO!u;QO!u;LQ!u;W!u2%RQ!zL,32!uBMS!uBQS!uBLU!uBW!u90RQ2tQ31!uBMW!uBQW!uBLY!uBW!u2%RQ2uQ30!u;M[!u;Q[!u;L]!u;W!u2%RQ2wQ2~!u;M_!u;Q_!u;La!u;W!u2%RQ2yQ2}!u;Mc!u;Qc!u;Le!u;WyQ2}fVQ1e!#9&$l>S35!#9f'g00mGS36!#8k&!#]#$g00nUS37g00o4S38!s8$oSS39Q1fQ!#UR'O2g010kS3:!s=2O7S3;Q1RQ!t8012CS3<!t8'JQ37!s%$!#Sq$3=Q!t+&!#VI&O2Q!t#&b!t#0>!t#53OS3?!t#-!sr+c!sr4c!sr0@!v2$14[!st/5lS3A!st%!#QH%1SQ!#Wj+6S3!#OZ$178!#=N,2zp!sK-4S3C!sK%8G!sH93S3D!sH%9j!#Z#W!sr-<S3Eg01;F!s7$!wP,!vY,!uo,!s]-5S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3L!{ZMh!{ZQh!{ZLj!{ZV3;Q3L!y=$>Q3K!u;Ml!u;Ql!u;Ln!u;W!u2%RQ3@Q3J!u;Mp!u;Qp!u;Lr!u;W!u2%RQ3BQ3I!u;Mt!u;Qt!u;Lv!u;W!u2%RQ3CQ3H!u;Mx!u;Qx!u;Lz!u;W!u2%RQ3DQ3G!u;M|!u;Q|!u;L~!u;W!u2%RQ3EQ3F!u;Lp+01A!u>P!sX$!uAKp+01C!uDWE!#8O$<_S3!#o`&1Q1R!#8]-!tH&4g01>=!#8j?!#8#,8!#8v-O3S3N!sk$!#Ow%Q!#d@'LO2S3OQ1LO3S3PQ2}O2S3QO2S3RO2S3S!w&SE!w&TE!w&OG!w&S!sP%f0Q!v}-3S!w$53R!u`SI!u`TI!u`OK!u`[!uO51RQ3NQ3Q!uXSM!uXTM!uXOO!x:]!uD$1RQ!zp$!uMSQ!uMTQ!uMOS!uM]!uD&g01?Vp!#|W[HO<!ut$Rg01A8S3TQ1L!$#y$2Q3T!#~g%1ATS3UQ1J!#hT&1Q2R!#HU$VO1S3WO2S3XO2S3YO2S3Z!sx%Q3Tg01B1S3[p,1SO2S3\!s:&OS3]!#GM$B!#sa;2bO1S3^!#s]33_O2Q!t<%`O2S3a!u6+BlS3bQ3[Q!#Kf&!u:$Q3]!s7+Q1]!u<$!#y''2S3c!su&O2S3d!u0+!sm$<!sm3!#KT&!s[0e!s[1?!s[3?!tJ1i!tJ-f!sm-g!sm0!#_f&!sm+!#_w-!s[,h!tJ1A!tJ3A!#Ng,!w''2Q!vf%i!s,%j!su-k!su/g01CHS3l!y_$!s{/!s8'Q3]g01DTS3mg01E4S3nQ1fg01ET!#9S,!u_$oO1S3pg01G5!sA3qO2S3r!tQ+s!tN/HXS3t!tN-b!tN$!s8'!#Nt$g01Ic!s{3uO2S3v!s{+wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~!}m%3ZQ3~!#3$OV!#3$SV!#3$NX!#>gV!u;%RQ3aQ3}!uDPZ!uDTZ!uDO\!uDW!u;%RQ3dQ3|!uDP^!uDT^!uDO`!uDW!u;%RQ3eQ3{!uDPb!uDTb!uDOd!uDW!u;%RQ3gQ3z!uDPf!uDTf!uDOh!uDW!u;%RQ3hQ3y!uDPj!uDTj!uDOl!uDW!u;%RQ3kQ3x!uDPn!uDTn!uDN20!uDW!u;%RQ3sQ3w!uDO22!uDS22!uDO4!uDWsQ3wg01KB!#CAc!#>9$1M!#=6$1MQ1LO2O2g01L]!t'i!$E|'2S40Q3T!s6'Q1B!$Fb$41O2S4!tC%N<p!$C<^!tC%g01OYQ3O!#E[+Q!#EV-2bO1O1S43O2S44O2S45!tJ$Q3!tJcg01RVS46Q!#RE$2S47Q1RQ46!#{v$1SnS48O2S49!s=%!#E0+3cO2S4:!s='!#DX-S4;!s='!#D:&3fO2S4<!s=&!#Cb/S4=!sT'!#CD%g01U8S4>O2S4?!s?$!#B`+qO2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4!$%_%47Q4!#LjO2:!|FT:!|FO<!|FV!u;&RQ49Q4E!uDP>!uDT>!uDO!$1eV!u;&RQ4:Q4D!uDPB!uDTB!uDO!$1nV!u;&RQ4;Q4C!uDPF!uDTF!uDO!$1wV!u;&RQ4<Q4B!uDPJ!uDTJ!uDOL!uDW!u;%RQ4=Q4A!uDPN!uDTN!uDOP!uDW!u;%RQ4?Q4@!uDPR!uDTR!uDOT!uDW?Q4!sc$MQ1Q!#9z$VFS4!#xV%!tB$g01WdS4H!uI%!#:z%Q48O4S4I!v#$!sA,!#:1/4S4J!sF4<!sF0K!sF4!#:C,4S4L!sF3!#:L-4S4M!sf4!#Vs&4>O4S4N!wT$fQ1fQ3T!#:Y+f!#VO'f2f1O2S4OQ3r!#U;%[f!#?3$Y!#{x+f4f3O4!vw%S4P!w$+000i244len'!w6$4i252P!s2%5!vY%ZK!u3-!#iB&MO2S4QQ29!#>A$O2!xv$g01[b!w?-!u/-t!u/24OQ3vO2Q!tZ1!tR%!tL/]ES4R!wa6!z%$!s@+!$;v/!s@0!#>'/3!v=%Q3uO2!sI-!#X`+u!z;'!z51S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4Y!|SPW!|STW!|SO!$4tV!|=-4Y!v^$IQ4X!uLP[!uLT[!uLO!$5,V!u;&RQ4JQ4W!uDP_!uDT_!uDO!$56V!u;&RQ4KQ4V!uDPc!uDTc!uDO!$5?V!u;&RQ4LQ4U!uDPg!uDTg!uDOi!uDW!u;%RQ4MQ4T!uDPk!uDTk!uDOm!uDW!u;%RQ4NQ4S!uDPo!uDTo!uDN31!uDWNQ4Sg01^`g01_;!#:k'O2S4Z!#9[$`T!s<-!s9%ai!s9+g01c4Q25g01dQS4[g01e[g01feQ1<g01gKO2O1Q2@Q4[O1O3!#;Q&h!$QS%O1g01j?!s3'!tw%fIO3Q4Zg01k^!#=<+0O3!sb%m?S4\!tP/nG!$<p&!s%/=O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bg01o^S4cO5S4dQ!sw-Q4cQ4bg0215O5S4e!#RB%dQ4e!x]O35!x]S35!x]O7!x]WdQ4ef1!sq$pg022HS4f!$R{$4gO1S4hg022hS4!xO,Q1GQ3]Q3[!#vO9!s242=!#vV2!s$,S4jO2S4kO1Q4bO4g023nS4lQ4gg024PS4mQ4b!t71!$uL4!$lR12Q2j!t65n!s95o!v5$3!uu%4hQ!u[84oO2S4p!to&Q!tj$Q!te6!s%G1!s%?3!$wR1!tt'q!s=7!sI1r!u?%g025M!#\x&g026gp!#_z^!$}}%fg028BS4sp,1SQ2JO2S4tQ3[!t>$8bS4u!z>&9Q1KO2S4v!zi%!#vV%29nS4wQ1<Q4vO2S4x!#HE$4x!#_L,;O1S4yO2S4zO2O2Q!sy+!$sv$5Q2!%#w,2!%#w&S4{!t8-Q!t3&{O2S4|!t3&|Q!sx3;!sx'L!sx-L!sx+}!sx6}O2S4~!sx&~!sx4<!sx'U!sx-U!sx'50!sx550O2S5!#y[%51!sx4=!sx'W!sx-W!sx+2!sx62O2S53!sx&3!sx4>!sx'Z!sx-Z!sx+4!sx64O2S55!sx&5!sx4?!sx']!sx-]!sx+6!sx66O2S57!sx&7!sx4@!sx'`!sx-`!sx+8!sx68O2S59!sx&9!sx4A!sx'c!sx-c!sx+:!sx6:O2S5;!sx&;!sx4B!sx'f!sx-f!sx+<!sx6<O2S5=!sx&=!sx4C!sx'h!sx-h!sx+>!sx6>O2S5?!sx&?!sx4D!$o~+2;O1S5@!t$,5@!t$+A!t$6AO2S5B!t$&B!t$4E!tz'k!tz-k!sx+C!sx6CO2S5D!sx&D!sx&g02:X!#4I]Q38!$Sd&g02<6S5Eg02<aS5F!sA-!#U5&!$UO&O2S5Gg02=9S5Hg02=^S5IQ1fQ5FQ3mQ3bg02>=S5J!sj$[g02>_S5KQ1fQ3[O2S5L!t$'!sx'Q!sD%!t--MO<g02?9Q3oO1S5N!v'&3pO2S5Og02?^!#6D+5PQ3\!sH&!s7%Q!v['tO2!#U?-S5Rg02@OS5SQ1JQ3WO2S5T!uU'!sa$U!t9'W!un+3X!sl'S5V!s/'W!sN&!s\%Xg02A7S5Yg02ASS5Z!t,%f1O3pB0000i262HapB0126S5[Q5XQ5Y!t9'X!tt-!sF$\Q!to%4!x~$]Q!td+43!td+44!td,^!s/'_!t#&!tO%43!tO,!tI'`!tI0!sk,!tI'a!tI'yO2S5b!tI-y!tI,z!tI,c!s/'d!tI1y!tI5e!tI1z!tI3ff1Q5Kg02B7g02B]!v}'O2Q5UeS5gO1S5hQ5cf4Q!s3%iQ5^f7!s3&jQ5VQ2@g02C>S5kO1Q4fQ5k!{B$CjS5lQ1f!s3$DHS5m!s3+fS5ng02EJS5o!s;'F5S5pg02FTS5qQ5qg02G4S5rg02GTS5s!#=c$H?S5t!{=,ug02HbS5vQ!s<%!{5-wO4g02IIS5xO7g02IiQ!t;&Q5rO2S5yg02JKf0f2Q5KQ2Gg02K=S5zO2S5{Q1?!s9&]f0f!v,$zO3dg02L!}-$3[f1O3O4S5|i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q5Gf0i2:7__arith!s<$:i2;7__sat33!s7$;i2<!s7&1!s7$<i2=!s7%29!s7$=i2>!s7&8!s7$>!s='?!s_&0!s7$?!se'@!s=&2!s7$@!t5'A!s=&4!s7$Ai2B4cstr!s4$BO4Q5EQ5F!#3D'37Q4bO1S5}!zX%!#3T&2LO2S5~Q5HQ!#4G0Q5J!#4%4MQ5}Q2L!#42%2LO2O<Q5NQ5OQ5PQ5RQ5TQ5WQ5[Q5\Q5]Q5_Q5`Q5aQ5bQ5dQ5eQ5fQ!zU$Q!zN$Q!zG'Q!zB/Q!z=&Q!z8&Q5n!xq,pQ!y|$Q5rQ!yr$Q5wQ!y]+!t`$4Q5xO7Q5yQ5|!xJ%!x>%!x5'~f!w#%:!vh%!w,%!wJ%!wV/!wK/!w@/!w5%!w,'O@g02Lhg02N5S60Q27Q38g02NQQ1L!#9Y$2sp!#9^0O6S61Q!%5k&Q3[Q3[O4S62O4Q!si&!w?&61Q62O4O2g02Oj!#:\a!y#&8Q4b!#4L'2JO2S63!xm:8Q3[Q5LQ4bQ2J!xc'!sX$4!xf~!xfKu!xf-!tc$5!xiC63!xip>!$~Q,2QHS6!%;@%Q!xv-Qe!xv?!xL$S67O3g02S7S6!y&'67O3!s;%TS69g02T5S6:g02UCS6!#Xo+g02VOS6<p+03Hg02WYS6=!v/$5Q1f!#>4$5!s6$?!s9'!$-X%2@!vv$!%3L%6>g02X6S6?O3S6@g02YCS6Ag02ZLS6BO4S6CO3S6Dg02[VQ2ng02\dg02]VS6E!$Lc&!%9Q$6Fg02^dS6!#X]7!s%U5}O1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O2S6`g02`2S6aQ3[O1O4S6bQ25Q!wR$a@g02bNS6cQ!sF&Q4j!#TO91Q!#Uc56dO3S6eQ6cQ!vL%!tG%fO1S6g!}U$>O3S6hO2S6i!tE+cZS6j!t@/4bQ6aQ4oO1S6kO4S6l!sR%Q!sM/o!sM'rO1S6mO4S6nQ2@Q6:O1O3S6oO3S6pO3S6qf?!#T2'dhS6rQ6CQ6`O2Q!s1&!v&&2S6sO3eQ!zN-!sE$bO4eQ69!tO$DQ6iQ6pg02f2S6!}b%!t%&fPS6uQ3!$MH$[Q6dO2S6vf0O!$O7'?Q2>O2S6wQ4kO2S6xO2i2C1zpB012C!#4-dp-0p-0!tb$!#470g02fjS6yQ1ff!u^$zQ!#A;+gHS6{!#4F6g02glS6|!#4b8!#4y?!#A:'2!s%O1!s%R!sk8;O1S6}!zU1~!zh3!s$SS70O2g02hPS71g02i7S72!xe%iZS73!ue$3O2S74!us:1Q!%My$!sx,5O2S76O3S77!#86%g02j=S78!vx7f3O6S79O7Q2{Q5q!x$$jaS7:!wdTg02kES7;!#9j&!t}$6dO2O3S7<Q71Q!uQ$Q!uA+!zs$7=O3S7>!#:0&!ts:4O6S7?O7O8!#:R:i2D4__x1!{Z$Di2E4__p!s4%Ei2F4__p!#e1$F!{4,!#Rn$70Q29f0Q!vW%@O2f1O2Q!}%%6vQ29f1!ty&AO2f3!#K#/D!s+$E!s+$Ff0Q6xQ45!#:`$+01OO4!#<4j!~F&3[O2S7Bg02khQ2?O1S7CO6Q!~~+6s!w8$!s1$!#42$gO2S7D!s_$!#37'7D!uG$!sW&4jO2O2O2!#4O4i!#4O0lQ6og02lIS7E!#kE,kQ4bQ4oQ4ofAQ!#4i$4o!v}$?!s2%f0O3!#49j!#AAa!tl&O2S7Fg02m]S7GQ7F!#AFB!u@'Q4oO!#AQmQ4sQ4o!#eA&]Q2JQ3m!#KE$7HO2S7IO2S7JO2g02nDS7KQ4oQ7JQ5E!#Zi,!uC$LQ3!wJ$7JO2S7!$j-%!s<+!t//2!sH$NO2S7OO2S7P!t+%gS7QQ7LQ7M!s+$Pg02oPS7!sk$7LQ5Kp-0Q7LO2O3Q5HQ!#H_%bQ1ff!#T9$3!s4%!~f$306S7SQ3bf1f0O2O1i2G1y!sM$G!sS%S7T!vm%!#GS%4oO2Q7JQ7Og030TS7U!t1&!s%/3U!t=/!s193!s_'!s~$g031:S7V!tg+1]S7WQ3U!tg&4O2i2H1m!sc$Hi2I1n!s1$I!vN$!#I@&1JO2Q7IQ7NQ!tf81]!tfE!sJ$!tf+Q!ta'Q7WQ1]!t\,!tW%!tR&!wt$Q64Q7HQ2Jg032A!#KC%!v-&mQ3m!t>:5I!t8&3mf0O!#s]&3!#Kh%64O<S7XOBOBS7YO<O6!}PUSQ1JQ!y_%Z!#Zo+7N!#MI'7O!#Zo'7[!s/'\!#Zo/7N!#Zo37]!#Zo/!sk,!#Zo%7^Q5hQ7[!~s$c!~s$^f:!#ZL$7_!#3$F!#?_WuQ71!#3/-!sS?7FQ5vg032fS7`Q!#@E+!}0$aQ1<O3S7b!sq&!#3|>!}y-!#er$!#4%&i2J!#W{%5!s7$J!#4:cJi2K!sy&6!s7$K!s+$BO4O3O6O8Q1oQ4gQ4!$mr$!#w796rQ!#My$IQ6@Q6AQ6BO4S7c!#G0,7d!#9f$!#wW-f0O2S7e!#u$+33IS7ff0O1Q6rQ7cQ6kO2O3O2i2L2bs!y@$L!#:O6l!#:O0!#I-'Q!#:O/pQ4bQ4rQ4rf@!#:O&r!wh$!#85$r!#:O~!#:OWrO2S7gQ7GQ7g!#:JIrQ4r!#:JsrQ7JO2Q7K!s1%!#:#0!ts$h!zn$!sN%S7i!#:#%!s<+OO2S7jO2Q7QQ7hQ7i!s+$jQ7!sK$7h!#9_&h!#9_A7T!uX%!#95&r!#95&Q!#4}Y7ZQ7\Q7]Q!#3f6Q!#3_~Q71!xD/!#3_?gQ5vQ!#3AJ!w;'!#3A0!s+$!#36e!s+$!#3'V7dQ4o!~`,!~V,Q!~Q1m!~Q%!~K=nO4eg034FS7k!~P%O2O6!s$%g034gS7l!sX0!#UB%bQ6qO3S7mO4eQ!sI0!#[e$Q!#[`PQ4f!s-$e!#[i%7nQ6?O3S7o!#5X&Q7mO4g0364!tN$!u=-7c!%m,$6:Q6n!s/'!#W;'i!u$,!#V~'!t3'pf0O4!u407cQ7p!uI9IQ!t[/p!t[$7HS7q!$3k%!#y7$JQ2NO2S7rQ!&,g-R!sJ3!}y$s!&,I1S7t!sQ6IO2S7uQ1GQ6wO1S7vO3S7wQ5YO2S7xO2!tj&qQ7tQ7x!wC%7qQ!sI$Q6t!sr$!&,m&!s3$?Q1=f0Q7vO3i2M1b!y3$Mg037cQ1f!sV%!sY'Q6w!#CF&=!#?$$Q1GO2!#7xe!#XV4Q!#XG+!}xB4Q7GQ!#S&$7>Q!#R[$y!#7yA!u\$DQ!#:?&f0Q3]!#Qi$!#QM$z!s-$O3!#QH$f0!vP&!sc$!#f?f8Q7up+03GO6Q1EO4O4!$:x$!x\%!yF$!#>9+J!#>9/{Q6_O2!y`1!yS$!~D${!#`\&fO1S7|O1S7}!sT4u!sT+g038@S7~Q6gQ6aQ2>O1O2S80!sY&5Y!#Q~$S81eQ81eg039NS82Q7{!zN&5Q26!#?G$:\S83O2S84!#mu%83Q1DQ6_O4Q25Q!s=0IQ7}!s=6JQ80O4Q2@Q84!#gF'85O3eQ82!v'+!}/,!s6%85O3Q7qQ1RQ3\Q3bp,!&24;!s%~!s%K!#]w&S86O1!s$~1S87O1S88O2S89!#>s$!#??'2?O2S8:Q3bQ2?Q!sJ%;O2S8!%8~%Q40!vg$!$sQ,TO1S8=O2S8>O2S8?!#3y$8@O2Q7qQ3\Q89!#dDg!~iB!#d,8!#>f^4!#31%S8AQ!#`C-Q8A!#^Y<!#3F$!s+$ES8B!#^;/3[f0O2S8C!$_+'[f1!#]y6S8Df0Q3`p,1S!$}=$3!#3gj!wQ~!wQZ79!#7mA!#7g$!#cO&3_O2O3!wg$`!s?$aQ10!$Cy$3S8E!#C5+!wt'!#8rB!#wV'!{T%!#Q,&!xQI!xN+f1!#`~$f0Q!%@9'O2Q3bf1!t#$!xS5f0Q3\!xPvO4Q7qQ8<Q8@!s/$:Q8;!}7~!}7w76!}72G!}7$S8H!xDI!}w&!#i_&S8I!}gKJ!#h|05!}g%Kf1O2S8L!#Xv&AO2S8M!}n7Nf0Q3Y!#hc&22!}o~!}o~!}oj4Q71Q!}I+S8OO7S8P!}OJ>Q5vQ!}D`f0!%JO$8QO2S8RQ3bQ7A!}C>TQ7!#me$O2S8S!x2w!}Q&?Q5YQ7qQ40Q8>!#GJe8BQ8Df0Q42!$0='+01S!z:~!z:~!z:o!#Zp%1!$6>'!#8eW=!se,!zDY!tO$!#8Z&=!z=:40!x'zO4!#Jg0!#?q%g03;jS8T!#Gd%K!#Ji-8UQ6^O2S8V!#h/$8V!|E$!#DZ18TQ8UQ6fO2S8!$GR%8W!sO=7|O2S8X!sO&X!vv%2!#Jh,YeQ8Yeg03=4S8ZQ8U!#Jc%5IQ1!t3$[Q28!#k[%6^Q88O4S8\Q25Q!s@0f!s@&]!s@37|Q8=O4S8^Q2@Q8[O1S8_!#Jj&`O2eQ8Z!v++!#Ts,8`O2Q1EQ5YeQ5!to$>CS8a!sQ&L!vW-Q8_!sm$!sB,!sm/_O2Q7qg03?RS8b!#V62M!wG0cQ28g03@`S8dQ2GQ6hQ2nO4S8eO4S8fQ1RQ!si/!sV$Q!sQ&e!sQ&gO4S8h!sQ@cQ6g!#M$0!$^y'S8i!$1`$8jQ5zO4S8kO4S8l!svQ2eO1S8mO1S8n!s|%oQ8iO3S8p!s|&qO4S8r!s|N!%[c$S8sO1S8tQ8oO3S8u!st&vO4S8w!trR_!sw%!&Rc$8yQ8tO3S8z!sy&{O4S8|!syR\!ve,}Q8yO3S8~!sv%90O4S91!svRYO1S92O1S9!$:-$94Q8}O3S95!s|&6O4S97!s|Ox!to&98Q94O3S99!sq&:O4S9;!toRT!sr%<!s,%=Q98O3S9>!sy&?O4S9@!zIR1!&Xo%!tv'AQ9=O3S9B!s{&CO4S9D!s{H6}O1S9EQ9AO3S9F!sg&GO4S9H!u_RR!t_,IQ9EO3S9J!sv&KO4S9L!svE3jQ9IO3S9M!s_&NO4S9O!tWH2<O1S9PQ3jO3S9Q!sg&RO4S9S!u@I:O1S9TQ1BQ!yg%UO3S9V!so&WO4S9X!soH!~4$9YQ1BQ3iO1S9ZO3S9[!so&\O4S9]!soE9UQ9YO3S9^!s_&_O4S9`!s_FZQ4yO3S9a!s_&bO4S9c!s_E4y!ur$!vf$dO3S9e!sg&fO4S9g!urH93O1S9h!u}$xO1S9iO3S9!#6#%9kO4S9!#6#H8nO1S9mQ9PO3S9n!sg&oO4S9p!sgE2JQ2SO3S9q!s_&rO4S9s!z@F[Q2JO3S9t!s_&uO4S9v!t@FSQ2fO3S9w!s_&xO4S9y!wuFdQ9hO3S9!#6U%9{O4S9!#6UE9iQ9mO3S9}!s_&~O4S:0!tyFfQ9TO3S:1!s_%:2O4S:!#cA$S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2Q!$Df,!uB$CQ3TQ6wQ4zO2S:N!#qC%C!#Tq%:N!#JFfJQ!#QW24O3S:O!#EAjS:P!#JI~!#JIA!#PiKyQ71!#x$+S:Q!#UtI:R!tj&8R!$=3&A!#m,$:S!w~&T!#Uk5:Uf0Q!#P_,!w:$V!w:kO4Q7BQ7CO6Q!#H?'!$+M$8c!$?8$:W!$?q$:XO2S:!$1c$]Q:W!$?>$!u-%ZO2eg03AlS:[!s_$hO2eQ2Gp-0Q6!|f'8eO3g03C7S:\!}0066!sH-S:]O4Q!sm%:]O2n010!s#$20101eQ8fe!{;$hQ:MQ7q!$$`&kO2S:^!{k$v!tc&_!$Z+~!$Z+I71Q!$GL14jO2O3S:`!$+KB:^!$+@m!v$~!v$G!$J2%b!ujD_!$\{n!{87!$4L':a!$G4%!{7'a!$Gu$!$&a$e!z@&6e!{/7gO3Q!{&<gO3S:b!{&,b!{&6h!{&%lQ:L!#sh&!tv'2?Q8iO2S:cO2Q:!%Rt%3TQ!#Mf$2S:dQ!$l=%3DAS:e!tT,1GQ:cO1S:f!$'5$5zO3S:g!#|6~!#|6%!#YsP8GQ8OO7S:h!#6o'!#pu]!#}6&!#Yd%!vY$iO3S:j!#7G'kQ:Q!#YtD!#<8&KQ8QO2S:l!w]07A!t&&mO2S:nQ:T!#Z#0!#}a%!#7G$2S:o!{,kQ7qQ:dQ:g!}z~!}zH:i!w6$=!}zDd!}zmg03EAS:p!{K,:cQ4b!#>d~!#>dB!#mZ+:k!#>7Jq!#>7&LQ:n!#=y6rQ!#A|l!#Ay~!#Ayj!}k$:jQ65O3S:s!#8k/!vsKt!#B+2:mQ2J!#7h%!w'7uQ!#AmlQ5Eg03FVS:vQ3!$tG%!$sI$TQ1!$y=&JO2S:w!$sN+:vQ3mQ3Tg03G0!s]+1!$y?+!$Np+!#@I~!#@IGwQ71Q!$sDD:w!~KmS:xO4S:yQ1=!#6y%:c!%4,$f0O2S:z!#fz$:z!x[$cQ7HO2S:{O2O2f7f1g03GRS:|!sb31O2S:}O2S:~!se$}Q:{O2S;0!#<I$!s<+!s{%!w{$;1O2O2S;2Q7QQ:~Q;0!sM3!$Ey,2JO1S;3O2S;4O2Q7SQ:~O1!$FO@:}Q:}!$:Q%!tj$;5Q:{Q;4!$Vt83!$VtE3!$Vt<3!$Vt9S;6Q:cQ:c!tX'cO2S;7Q7HQ;3Q7XOBS;8O<O6f0O4Q;!#?-i!$mq63H9Q1fQ!$mt$2O2f!zm+O4S;9!#~cv:jQ71Q!$k=%!'Fo%2S;:!{X+!sc?;:Q5vQ:s!#rv'S;;!#@[_77Q71Q!tLP!#A0%7Q76O3S;<!tZ-=!#6BBi2N4__x!x|%N!w\&1!#QM'z!#@z$;>!$30$bf1Q3]Q;>!|+&?!|+%@!sX&29f1!$jp$;Af!#tX%2!sW$A!s=$!sT%B!#793Nf0!}Y&>O2p,2spf<O3S;C!#3Wji2O3Hx!#4N$OO2i2P2Hx!ui$P!|C%O8!#u,2!#R9%!uu%DO2Q:!&?P%!#HE&Q!#H@1;D!z~%WS;EQ29Q2>!sc$O1!#HO%!#Jk%!#JK08jO4!#Jt4k!#Jt>kO3S;F!#Jt';F!#Jt5l!#Jt$rQ:K!#Jt6oO2S;G!#:B$:c!%DC&!#J|%o!uj&H!u]:GO1S;I!#Jw,;J!#Jw~!#Jw@!#JXw!v=$KO3S;L!#JX&;M!#3JG!$TS+!#K&F!#Jw5!tI$NO2S;O!wc$m!wc&!|A/Q!#Jqp;HQ;J!#?L~!#?LF;KQ71Q:i!#?LB;H!#XYm!#Jl-;G!#Jl~!#JlO;M!#FwI;P!#Jl+;O!#Fg5;Q!#Jl~!#Jl~!#Jl^;L!#Jl$;R!#JlV;S!#Jl2;N!#Jl?;T!#Jln!#Fs-;GQ!#Fi0;G!#Fi$;U!#Fi&Q!#Fd';G!#Dn%V!#Eu%;UO2S;!%|$%!s<+!sl%!#=T$!&WD$;YQ7QQ;VQ;W!sM3!#FJ$Z!#FJ$;VO!#FJG;5Q;UQ;Z!#F?_;6!tN$G!#Ef%;GO2S;[!#Ef/\!#Ef+Y!#EfzQ!#EHx;L!#CjS;R!#C\,]!#32+=!{=H!#C_7oO2S;^!#C_0^!y1&_!y1%`Q!#C46Q!#Bwl!s+$O!#KS%!#BjC!u$$a!#@F$;D!#@F,!#@;;aO1Q!#Bm$8i!sf$!#BmAp!#Bm6q!#Bm>qO3S;!#fc+;!#fc6r!#Bm$wQ:J!#Bm6tO2S;c!uM&G!#Bm1t!um&!#EL:cO1S;e!#Bm-f!#Bm~!#Bm~!#Bm9!v=$gO3S;h!#Bm'i!|oG!#Bmd!tI$jO2S;k!wc$N!#Bm~!#Bm%dQ;f!#Bm~!#BmGgQ71Q;K!#BmCd!#Bmz!#f[~!#f[P;i!#>xJl!#Bm,k!#>h6m!#Bm~!#Bm~!#Bm_h!#Bm%n!#BmWo!#Bm3j!#Bm@p!#Bm{c!#Bm2!#bX%;q!#Bm5c!#Bm%r!#Bm&qO2S;s!#:N%r!#BF,!#bI&t!#<b$uQ7QQ;rQ;s!sM3!#Bm$v!#Bm%rO!#BmKqQ;v!#BmccQ;!#aU&;cO2S;w!#Bm/x!#Bm+u!#Bm~!#Bmvh!#BmTn!#Bm,y!#BmgtO2S;z!#Bm0z!y1&{!y1%|!#Bm~!#BmT!u$$}!#@F%a!#Bm-!#@;:}!#Bm+o!sf$!#BmAu!#Bm6v!#Bm>vO3S;~!#Bm+~!#Bm5w!#Bm$|Q:I!#Bm6yO2S<!%Xw%;!#^\2y!um%<1!uX9<0O1S<2!#Bm,<3!#Bm~!#Bm~!#Bm9!v=$4O3S<!#rr&S<6!|oG!#Bmd!tI$7O2S<8!wc$j!#Bm~!#Bm$<1Q<3!#Bm~!#BmF<4Q71Q;!%=\C<1!#Bmy<0!#Bm~!#BmO<6!#>xI<9!#Bm+<8!#>h5<:!#Bm~!#Bm~!#Bm^<5!#Bm$<;!#BmV<<!#Bm2<7!#Bm?<=!#Bmz<0!#Bm1<0!#Bm$<>!#Bm4<0!#Bm$<?!#B0%<>O2S<@!#8#$!s<+!sl%2JO2S<AO2O2S<BQ7QQ<?Q<@!sM3;3O2S<C!#Bm$<?O!#BmJ<>Q<C!#Bmb<0Q<0!#Bm%<0O2S<D!#Bm-<E!#Bm'<B!#Bm~!#Bmu<5!#BmS<;!#Bm+<F!#BmgyO2S<G!#Bm/<!#dg%<H!y1%I!#Bm~!#BmT!u$$J!#@F%}!#@F,!#@;;J!#Bm+t!sf$!#BmAz!#Bm6{!#Bm>{O3S<K!#Bm'<K!#Bm5|eQ7qQ91Q:H!#Bm6!}m$L!uM%<0!#Bm1}!um&M!uX:LO1S<N!#Bm-O!#Bm~!#Bm~!#Bm9!v=$PO3S<Q!#Bm'R!|oG!#Bmd!tI$SO2S<T!wc$7!#Bm~!#Bm%MQ<O!#Bm~!#BmGPQ71Q<4!#BmCM!#BmzL!#Bm~!#BmPR!#>xJU!#Bm,!$]46<V!#Bm~!#Bm~!#Bm_Q!#Bm%W!#BmWX!#Bm3S!#Bm@Y!#Bm{L!#Bm2L!#Bm%Z!#Bm5L!#Bm%[!#Bm&ZO2S<\!#:N%[!#BF,L!#<b%]!#<b$^Q7QQ<[Q<\!sM3!#Bm$_!#Bm%[O!#BmKZQ<_!#BmcLQ<!&BW&<LO2S<`!#Bm/a!#Bm+^!#Bm~!#BmvQ!#BmTW!#Bm,b!#Bmg!yD$c!#Bm0!#dg%<d!y1%e!#Bm~!#BmT!u$$f!#@F%J!#Bm-!#@;:f!#Bm+y!sf$!#BmA~!#Bm590!#Bm=90O3S<g!#Bm+g!#Bm491!#Bm$7Q:G!#Bm594O2S<h!uM&L!#Bm0!%+;$2S<i!uX:hO1S<j!#Bm-k!#Bm~!#Bm~!#Bm8!v=%lO3S<m!#Bm'n!|oG!#Bmc!tI%oO2S<p!wc$S!#Bm~!#Bm%iQ<k!#Bm~!#BmGlQ71Q<P!#BmCi!#Bmzh!#Bm~!#BmPn!#>xJ!$b$,<p!#>h6!$b$~!$b$~!$b$_<m!#Bm%!$b$W<!$b$3<o!#Bm@u!#Bm{h!#Bm2h!#Bm%v!#Bm5h!#Bm%w!#Bm&vO2S<!+0p%!s<+!sl%!#<b$y!#<b$zQ7QQ<wQ<x!sM3!#Bm${!#Bm%wO!#BmKvQ<{!#BmchQ<h!#Bm&hO2S<|!#Bm/}!#Bm+z!#Bm~!#Bmvm!#BmT!$\L,<~!#Bmf94O2S=0!#Bm/=!#dg%=!$cy$=2!#Bm~!#BmS!u$%3!#@F%f!#Bm-!#@;9=3!#Bm+}!sf$!#Bm@95!#Bm66!#Bm>6O3S=4!#Bm'=4!#Bm57!#Bm$;Q:F!#Bm68O2S=5!uM&h!#Bm18!um&6!uX:5O1S=7!#Bm,=8!#Bm~!#Bm~!#Bm9!v=$9O3S=!|?'S=;!|oG!#Bmd!tI$<O2S==!wc$o!#Bm~!#Bm$=6Q=8!#Bm~!#BmF=9Q71Q<l!#BmB=6!#Bmy=5!#Bm~!#BmO=;!#>xI=>!#Bm+==!#>h5=?!#Bm~!#Bm~!#Bm^=:!#Bm$=@!#BmV=A!#Bm2=<!#Bm?=B!#Bmz=5!#Bm1=5!#Bm$=C!#Bm4=5!#Bm$=D!#B0%=CO2S=!+D'%!s<+!sl%!#<b$F!#<b$GQ7QQ=DQ=E!sM3;3O2S=H!#Bm$=DO!#BmJ=CQ=H!#Bmb=5Q=5!#Bm%=5O2S=I!#Bm-=J!#Bm'=G!#Bm~!#Bmu=:!#BmS=@!#Bm+=K!#Bmg8O2S=L!#Bm0!#dg%=M!y1%N!#Bm~!#BmT!u$$!'{g$Q=3!#@F,!#@;;O!#Bm'94!sf$!#BmA9!#Bm6:!#Bm>:O3S=P!#Bm+P!#Bm5;!#Bm$@Q:E!#Bm6=O2S=Q!uM&5!#Bm1=!um&R!uX:QO1S=S!#Bm-T!#Bm~!#Bm~!#Bm9!v=$UO3S=V!#Bm'W!|oG!#Bmd!tI$XO2S=Y!wc$<!#Bm~!#Bm%RQ=T!#Bm~!#BmGUQ71Q=9!#BmCR!#BmzQ!#Bm~!#BmPW!#>xJZ!#Bm,Y!#>h6[!#Bm~!#Bm~!#Bm_V!#Bm%\!#BmW]!#Bm3X!#Bm@^!#Bm{Q!#Bm2Q!#Bm%_!#Bm5Q!#Bm%`!#Bm&_O2S=a!#:N%`!#BF,Q!#<b%b!#<b$cQ7QQ=`Q=a!sM3!#Bm$d!#Bm%`O!#BmK_Q=d!#BmcQQ=Q!#Bm&QO2S=e!#Bm/f!#Bm+c!#Bm~!#BmvV!#BmT\!#Bm,g!#Bmg=O2S=h!#Bm0!#dg%=i!y1%j!#Bm~!#BmT!u$$k!#@F%O!#Bm-!#@;:k!#Bm+8!sf$!#BmA>!#Bm6?!#Bm>?O3S=l!#Bm+l!#Bm5@!#Bm$DQ:D!#Bm6AO2S=m!uM&Q!#Bm1!#>S&n!uX:mO1S=o!#Bm-p!#Bm~!#Bm~!#Bm9!v=$qO3S=r!#Bm's!|oG!#Bmd!tI$tO2S=u!wc$X!#Bm~!#Bm%nQ=p!#Bm~!#BmGqQ71Q=U!#BmCn!#Bmzm!#Bm~!#BmPs!#>xJv!#Bm,u!#>h6w!#Bm~!#Bm~!#Bm_r!#Bm%x!#BmWy!#Bm3t!#Bm@z!#Bm{m!#Bm2m!#Bm%{!#Bm5m!#Bm%|!#Bm&{O2S=}!#:N%|!#BF,!%_m$S=~O2O2S>0Q7QQ=|Q=}!sM3;3O2S>1!#Bm%|O!#BmK{Q>1!#Bmc!}K$!#Bm%mO2S>2!#Bm->3!#Bm'>0!#Bm~!#Bmvr!#BmTx!#Bm+>4!#BmgAO2S>5!#Bm/>!#dg%>6!y1%7!#Bm~!#BmT!u$$8!#@F%k!#Bm-!#@;9>8!#Bm+=!sf$!#BmAB!#Bm6C!#Bm>CO3S>9!#Bm'>9!#Bm5D!#Bm$HQ:C!#Bm6EO2S>:!uM&m!#Bm1E!um&;!uX::O1S><!#Bm,>=!#Bm~!#Bm~!#Bm9!v=$>O3S>?!#Bm&>@!|oG!#Bmd!tI$!wE$B!wc$t!#Bm~!#Bm$>;Q>=!#Bm~!#BmF>>Q71Q=q!#BmB>;!#Bmy>:!#Bm~!#BmO>@!#>xI>C!#Bm+>!#654ES>D!#Bm~!#Bm~!#Bm^>?!#Bm$>E!#BmV>F!#Bm2>A!#Bm?>G!#Bmz>:!#Bm1>:!#Bm$>H!#Bm4>:!#Bm$>I!#B0%>!sP$!+`a%!s<+!sl%!#<b$K!#<b$LQ7QQ>IQ>J!sM3!#Bm$M!#Bm$>IO!#BmJ>HQ>M!#Bmb>:Q>:!#Bm%>:O2S>N!#Bm/O!#Bm+L!#Bm~!#Bmu>?!#BmS>!&y?+S>P!#BmgEO2S>Q!#Bm0!#dg%>R!y1%S!#Bm~!#BmT!u$$T!#@F$>8!#@F,!#@;;T!#Bm+!#<L$!#BmAF!#Bm6G!#Bm>GO3S>U!#Bm+U!#Bm5H!#Bm$LQ:B!#Bm6IO2S>V!uM&:!#Bm1I!um&W!uX:VO1S>X!#Bm-Y!#Bm~!#Bm~!#Bm9!v=$ZO3S>[!#Bm'\!|oG!#Bmd!tI$]O2S>^!wc$A!#Bm~!#Bm%WQ>Y!#Bm~!#BmGZQ71Q>>!#BmCW!#BmzV!#Bm~!#BmP\!#>xJ_!#Bm,^!#>h6`!#Bm~!#Bm~!#Bm_[!#Bm%a!#BmWb!#Bm3]!#Bm@c!#Bm{V!#Bm2V!#Bm%d!#Bm5V!#Bm%e!#Bm&dO2S>!,>:%!s<+!sl%!#<b$g!#<b$hQ7QQ>eQ>f!sM3!#Bm$i!#Bm%eO!#BmKdQ>i!#BmcVQ>V!#Bm&VO2S>j!#Bm/k!#Bm+h!#Bm~!#Bmv[!#BmTa!#Bm,l!#BmgIO2S>m!#Bm0!#dg%>n!y1%o!#Bm~!#BmT!u$$!,YX$Q>T!#Bm-!#@;:p!#Bm+E!sf$!#BmAJ!#Bm6K!#Bm>KO3S>q!#Bm+q!#Bm5L!#Bm$OQ:A!#Bm53jO2S>r!uM&V!#Bm0!&v$$2S>s!uX:rO1S>t!#Bm-u!#Bm~!#Bm~!#Bm8!v=%vO3S>w!#Bm'x!|oG!#Bmc!tI%yO2S>z!wc$]!#Bm~!#Bm%sQ>u!#Bm~!#BmGvQ71Q>Z!#BmCs!#Bmzr!#Bm~!#BmPx!#>xJ{!#Bm,z!#>h6|!#Bm~!#Bm~!#Bm_w!#Bm%}!#BmW~!#Bm3y!#Bm??0!#Bm{r!#Bm2r!#Bm$?1!#Bm5r!#Bm$?!sV%}Q?1O2S?3!#8#$!s<+!sl%2JO2S?4O2O2S?5Q7QQ?2Q?3!sM3;3O2S?6!#Bm$?2O!#BmJ?1Q?6!#BmcrQ>!'to&>rO2S?!&Sl/?!&Sl+?5!#Bm~!#Bmvw!#BmT}!#Bm+?9!#Bmf3jO2S?:!#Bm/?!#dg%?;!y1%<!#Bm~!#BmS!u$%=!#@F%p!#Bm-!#@;9?=!#Bm+I!sf$!#BmAM!#Bm6N!#Bm>NO3S?>!#Bm'?>!#Bm5O!#Bm$SQ:@!#^\6PO2S??!uM&r!#^\1P!um&@!uX:?O1S?A!#Bm,?B!#^\~!#^\~!#^\9!v=$CO3S?D!#Bm&?E!|oG!#^\d!tI$FO2S?G!wc$y!#Bm~!#Bm$?@Q?!'#b~!'#bG?CQ71Q>v!#BmB?@!#Bmy??!#Bm~!#BmO?E!#>xI?H!#Bm+?G!#>h6I!#Bm~!#Bm~!#Bm^?D!#Bm$?J!#BmV?K!#Bm2?F!#Bm@L!#Bmz??!#Bm1??!#Bm%M!#Bm4??!#Bm%N!#Bm&MO2S?!-`H%!s<+!sl%!#<b$P!#<b$QQ7QQ?NQ?O!sM3!#Bm$R!#Bm%NO!#BmKMQ?R!#Bmb??Q??!#Bm%??O2S?S!#Bm/T!#Bm+Q!#Bm~!#Bmu?D!#BmS?J!#Bm,U!#^\gPO2S?V!#Bm0!#dg%?W!y1%X!#^\~!#^\T!u$$Y!#@F$?=!#@F,!#@;;Y!#Bm'3j!sf$!#BmAQ!#Bm6R!#Bm>RO3S?Z!#Bm+Z!#Bm5S!#Bm$XQ:?!#Bm6TO2S?[!uM%!s9&UO2S?\!#Bx1T!s>&]!uc:[O1S?^!#Bx-_!#Bx~!#Bx~!#Bx9!vH$`O3S?!#gS&S?b!#8bF!si,!v`$cO3S?d!#C9h!tb$eO2S?f!|k'A!t5&g!#CD~!#CD%]Q?!'G&~!'G&G?`Q71Q?c!#CDC]!#CDz[!#CD~!#CDPb!#?OJh!#CD,f!#??6i!#CD~!#CD~!#CD_a!#CD%j!#CDWk!#CD3e!#CD@l!#CD{[!#CD2[!#CD%m!#CD5[!#CD%n!#CD&mO2S?!,\/%!s<+!sl%!#=9$p!#=9$qQ7QQ?nQ?o!sM3!#CD$r!#CD%nO!#CDKmQ?r!#CDc[Q?[!#CD&[O2S?s!#CD/t!#CD+q!#CD~!#CDva!#CDTj!#CD,u!#CDgTO2S?v!#CD0v!y1&w!y1%x!#CD~!#CDT!u$$y!#@u':W!#;l%z!#CO-!#@j:y!#_>+U!sq$!#COAV!#CO6W!#CO>WO3S?{!#CO+{!#CO5X!#CO$]Q:>!#CO6YO2S?|!#CO/ZO2S?}!#CO1Y!s>&~!uc:|O1S@0!#CO,@1!#CO~!#CO~!#CO9YO2S@2O3S@3!#CO&@4!#COPZO2S@5O3S@6!#COh!tb$7O2S@8!#CO,!t5$9!#CO~!#CO%~Q@1!#CO~!#COF@2Q71Q@!'J0C?~!#COz|!#CO~!#COO@4!#?ZI@:!#CO+@!&R+6@;!#CO~!#CO~!#CO^@3!#CO$@<!#COV@=!#CO2@!&R+@@>!#CO{|!#CO2|!#CO$@?!#CO5|!#CO$@@!#Bj%@?O2S@!-wh%!s<+!sl%2JO2S@BO2O2S@CQ7QQ@@Q@A!sM3;3O2S@D!#CO$@@O!#COJ@?Q@D!#COc|Q?|!#CO&|O2S@E!#CO-@F!#CO'@C!#CO~!#COu@3!#COS@!'N@,@G!#COgYO2S@H!#CO/@H!y1&I!y1%J!#CO~!#COT!u$$K!#CO/ZO2S@!&3y-!#@j:@K!#CO+Z!sq$!#COA[!#CO6\!#CO>\O3S@M!#CO'@M!#CO5]!#CO$`Q:=!#CO/?\!#b<%|!#C91U!um&N!#C99\O1S@O!#C9-P!#C9~!#C9~!#C9%?d!#Bx'Q!|VG!#B_]?gO2S@!s4$@!&Q`~!&Q`%@NQ@P!#^r~!#^rGcQ71Q@!,_\C@N!#BIz\!#BI~!#BIP!+0+J@S!#BI,R!#>D6T!#^r~!#^r~!#^r_d!#BI%U!#BIWV!#^r3g!#BI@W!#BI{\!#BI2\!#BI%X!#BI5\!#BI%Y!#BI&XO2S@!'`Z%!s<+!sl%!#<>$[!#<>$\Q7QQ@YQ@Z!sM3!#BI$]!#BI%YO!#BIKXQ@]!#BIc\Q?\!#BI&\O2S@^!#BI/_!#BI+\!#^r~!#^rvd!#BITU!#BI,`!#BIgUO2S@a!#BI0a!y1&!%\F$@c!#BI~!#BIM?!{m$TQ@K!#?o,!#?d;z!#B3+Y!u]$!#B3A^!#B36_!#B3>_O3S@d!#B3+d!#B35`!#B3$cQ:<!#B30}!#^Q-4yO2S@e!#B>1Z!s>&f!uX:}O1S@g!#B>-h!#B>~!#B>~!#B>%@6!#B>'i!#^8O!vG%jO3S@k!#BWa@9O2S@l!|1'A!t&&!'hi~!'hi%@fQ@h!#^,~!#^,G5!wO$j!#BbCf!#Bbz}!#Bb~!#BbP!'LzJ@n!#Bb,l!#>]6o!#^,~!#^,~!#^,_6!#Bb%p!#BbWq!#^,39!#Bb@r!#Bb{}!#Bb2}!#Bb%s!#Bb5}!#Bb%t!#Bb&sO2S@u!#:N%t!#B;,}!#<W%v!#<W$wQ7QQ@tQ@u!sM3!#Bb$x!#Bb%tO!#BbKsQ@x!#Bbc}Q?!+1'&?!uP$y!#Bb/z!#Bb+w!#^,~!#^,v6!#BbTp!#Bb,{!#BbgZO2S@|!#Bb0!#d8&}!y1%~!#Bb~!#BbM@L!#]z-4yO2SA!'-d-!#@;:@L!#Bm'4y!uh$!#BmAa!#Bm6b!#Bm>bO3SA1!#Bm'A1!#Bm5c!#Bm$gQ:;!#Bm/@e!#z@/dO2SA2!#Bm04y!s>&3!uX:eO1SA4!#Bm,A5!#Bm~!#Bm~!#Bm&k!#Bm&A6!#BmO!vG%7O3SA8!#BmbmO2SA9!#Bm+!t&%:!#Bm~!#Bm$A3QA5!#Bm~!#BmGjQ71QA7!#BmBA3!#Bmy@e!#Bm~!#BmOA!'LzJA;!#Bm+A9!#>h5A<!#Bm~!#Bm~!#Bm_k!#Bm$A=!#BmVA>!#Bm3!+PF@A?!#Bmz@e!#Bm1@e!#Bm$A@!#Bm4@e!#Bm$AA!#B0%A@O2SA!/<O%!s<+!sl%2JO2SACO2O2SADQ7QQAAQAB!sM3;3O2SAE!#Bm$AAO!#BmJA@QAE!#Bmb@eQ@e!#Bm%@eO2SAF!#Bm-AG!#Bm'AD!#Bm~!#Bmvk!#BmSA=!#Bm+AH!#Bmf!#@c$I!#Bm/AI!y1&J!y1%K!#Bm~!#BmMA0!#yi/dO2SA!#yi-!#@;:A0!#^\+d!uh$!#BmAe!#Bm6f!#Bm>fO3SA!#yi+A!#yi6g!#Bm$lQ::!$>:6hO2SAN!#Bx/iO2SAO!#^g1h!s>&P!uc:NO1SAQ!#Bx-R!$>:~!$>:~!$>:9!vH$SO3SAT!#C9'U!#C9P!v`$VO3SAWQ!$>:g!tb$XO2SAY!#CD,!t5$Z!#CD~!#CD%PQAR!#CD~!#CDFASQ71QAV!#CDCP!#CDyAN!#CD~!#CDPU!#?OJ[!#CD,!&R+6A\!#CD~!#CD~!#CD^AT!#CD%]!#CDW^!#CD2A!&R+@A_!#CDzAN!#CD1AN!#CD%`!#CD4AN!#CD%a!#CD&`O2SA!/p9%!s<+!sl%!#=9$c!#=9$dQ7QQAaQAb!sM3!#CD$e!#CD%aO!#CDK`QAe!#CDbANQAN!#CD%ANO2SAf!#CD/g!#CD+d!#CD~!#CDuAT!#CDT]!#CD,h!#_3ghO2SAi!#CD0i!y1&j!y1%k!$>:~!$>:T!u$$l!#CO/iO2SA!&3y-!#@j;l!#CO+i!sq$!#COA!+dp69!+dp>9kO3SAn!#CO+n!#CO5!+dp$9pQ:9!#CO6mO2SAo!$>E%?!#CD1m!$y{$Ap!uX:oO1SAq!#CD-r!#CD~!#CD~!#CD9!v=$sO3SAt!#CD'u!soA!%$}$!#C'd!tI$vO2SAw!wc$F!#Bx~!#Bx%pQAr!#Bx~!#BxGsQ71Q?C!#BxCp!#Bxzo!#Bx~!#BxPu!#?'Jx!#Bx,w!#>s6y!#Bx~!#Bx~!#Bx_t!#Bx%z!#BxW{!#Bx3v!#Bx@|!#Bx{o!#Bx2o!#Bx%}!#Bx5o!#Bx%!,'g&A}O2SB!,+L%A!,'},A!'O|$SB!'GQ$B2Q7QQA~QB0!sM3;3O2SB3!#Bx%!,+<I;5QA}QB3!#BxcoQA!-^j&AoO2SB4!#Bx-B5!#Bx'B2!#Bx~!#Bxvt!#BxTz!#Bx+B6!#BxgmO2SB7!#Bx/B!$b_$SB8!y1%9!#Bx~!#BxT!u$$!&Oh%?Y!#Bm-!#@;9B:!#Bm+P!sf$!#BmAn!#Bm6o!#Bm>oO3SB;!#Bm'B;!#Bm5p!#Bm$sQ:8!#Bm5!w8%<!#_>-2SO2SB=!#Bx0!,c,$2SB>!uc:<O1SB?!#Bx,B@!#Bx~!#Bx~!#Bx265O3SBA!#Bm&BB!#_3O!vU%CO3SB!#C-h!wy%EO2SBF!|`'A!t5&G!#C9~!#C9$B>QB@!#C9~!#C9F65Q71QB!#C9CB>!#C9yB<!#C9~!#C9OBB!#?DIB!%W6,BF!#?45B!%W6~!%W6~!%W6_BA!~@&!%W6WB!%W63BE!#C9?B!%W6{B<!#C91B<!#C9$B!%W65B<!#C9$B!%VQ&BMO2SB!%W6%B!%Vg,B!'PH$SB!%W6$BQQ7QQBNQBO!sM3!#C9$!%W6%B!%W6LBMQB!%W6cB<QB<!#C9%B<O2SB!%W6/B!%W6+B!%W6~!%W6vBA!#C9SB!%W6,B!%W6g!xr%!%W60B!%W6%B!%W6$B!%W6~!%W6T!ti%Y!#_3-!#;l$Z!#@j,!#@_;!%WA+2!+8g$!#CDAq!#CD6r!#CD>rO3SB[!#CD+[!#CD5s!#CD$vQ:7!,ye2!,yh'B!'IG$SB!+8S%5Q!uI8f!#}~+2J!/3g$1SB]!uK-!vn$!&oe&8:Q!swB!/5#$B!%Wx-B!%Wx~!%Wxc8I!|vG!#8P'SB`!#C&N8M!wS$E!wS&a!#Bd~Q5QQB!,vZ~!,vZM!,]7D5Q!#Bdy2?Q4bQ!-$@~!-$@NB`!#>rJ!&N`,Ba!#>b6!&NP{2!%nr22!%nr%B!&NP52!%nr%B!&Mk&BdO2SB!&NP%!s<,<!#8L$gQ7QQBeQBf!sB,!t0%!#>W$h!#>W%!&NELBdQBh!#>Wb2?Q2!%ng&2?O!',x/Bi!#>T+g!#>T~!#>Tu7>!#>T/SBj!#>WGA!#>W,k!#>W`7!+|b,BV!xs%l!#>A~!#>AA!-/k,1RQ!-/M$B!#ZI-!#:g::XO1Q!#;Q/!#=v4t!#=v6u!#=v>uO3SBm!#=v+m!#=v5v!#=v$yQ:6!#Z</B=!#Z1/fO2SBn!#Z11S!s>&o!#@P9=O1SBp!#=4-q!#Z1~!#Z1~!#Z1%B!&1g'Br!#Y{P!vG$sO3SBt!#Y{aBGO2SB!/O#&7A!t&&v!#Yp~!#Yp%oQBq!#>2~!#>2FBC!wO$s!#YpCo!#Ypz=!#Yp~!#YpPr!#>/Jw!#Yp,!'I<6Bx!#Yp~!#Yp~!#Yp_!&2$%By!#YpWz!#Yp3G!#Yp@{!#Yp{=!#Yp2=!#B4%|!#Yp5=!#B4%}!#Av&|O2SB!13M%!s<+!sl%2JO2SC0O2O2SC1Q7QQB}QB~!sM3;3O2SC2!#B?%}O!#B?K|QC2!#Ypc=QB=!#Yp&=O2SC3!#BB-C4!#BB'C1!#Yp~!#Ypv!&2$TBy!#B?+C5!#YpgSO2SC6!#Yp/C6!y1&7!y1%8!#Yp~!#YpMBZ!#Ye/fO2SC9!#Ye-!#@;:Z!#WC+!#pB$!#YeAw!#Bm6x!#Bm>xO3SC:!#Bm'C:!#Bm5y!#Bm$|Q:5!#Bm/A2!uM%AN!$9g1d!$<a$C!'/t9A2O1SC!'I1-C!'I1~!'I1~!'I1&A8!#Bb&C>!sVA!$CJ$!#BI]A:O2SC?!w?$!'dT~!'dT%C;QC!'He~!'HeGA7!w'$S!#B>BC!'HezA2!#B>~!#B>OC>!#>IIC@!#B>+C?!#>95CA!$9C~!$9C~!$9C_8!#B>$CB!#B>VCC!#B>2A:!#B>?CD!$9C{2!$9C22!#B>$CE!#B>4A2!#B>$CF!#AY%CEO2SCG!#7[$!s<+!sl%!#<3$!,9L$CIQ7QQCFQCG!sM3!#B>$J!#B>$CFO!#B>JCEQCJ!$9Cc2QA2!$9C&!tw$K!#B>/L!#B>+I!#B>~!#B>u!%'Y$!#B>OCB!#B>,M!$9CgdO2SCN!#B>0!$[H%CO!y1%P!$q[~!$q[N!%5J%Al!#?o,!#?d;!%5?+9h!u]$!#B3A!,?L69!,?L>9{O3SCQ!#B3+Q!#B35!,?L$:0Q:4!#B30!+FC%Ao!#B31i!$;t$C!+&_9AOO1SC!+Ct-C!+Ct~!+Ct~!+Ct&A!,'}&SC!$pyAA!#]VbAZO2SCV!w?$!#]K~!#]K%CRQC!+CP~!+CPGAV!w'$!#]KCC!+CPzAO!#B3~!#B3P!$pJJCW!#B3,V!#>-6X!#B3~!#B3~!#B3_W!#B3%Y!#B3WZ!#B33Z!#B3@[!#B3{O!#B32O!#B3%\!#B35O!#B3%]!#B3&\O2SC!1c{%!s<+!sl%!#<$$!-47$C`Q7QQC]QC^!sM3!#B3$a!#B3%]O!#B3K\QCa!#B3cOQAO!#B3&OO2SCb!#B3/c!#B3+`!#B3~!#B3vW!#B3TY!#B3,d!#B3giO2SCe!#B30!%:s%Cf!y1%g!#B3~!#B3N!+@v%B!'a@-!#?d;m!#B3+m!u]$!#B3A}!#B36~!#B3>~O3SCh!#B3+h!#B34:0!#B3$3!/U^%!#_g+n!uB%?[!#x|1!&e5%C!+}J9BnO1SC!,>_-C!,>_~!,>_~!,>_&B!$oh'Cl!sVA?a!#xcbvO2SCm!w?$e!#B3~!#B3%iQC!,>;~!,>;GB!$o]$!//&CC!,>;zBn!#B3~!#B3Pl!#>>J!%kd,Cm!#>-6!%kd~!%kd~!%kd_B!$o]%C!%kdWC!%kd3B!$o]@C!%kd{Bn!#xX2n!#B3%!%kd5Bn!#B3%!%k#&CsO2SC!%kd%C!%k=,Bn!#<$%!%kd$CwQ7QQCtQCu!sM3!#B3$!%kd%C!%kdLCsQC!%kdcBnQBn!#xX&nO2SC!%kd/C!%kd+C!%kd~!%kdvB!$o]TC!%kd,C!%kdg!#vN$!%kd0C!%kd%C!%kd$C!%kd~!%kdNC9!#?o%y!#B3-!#?d9C9!#B3+T!u]$!#B3@:1!#B35:2!#B3=:2O3SD0!#B3'D0!#B353e!/i^'!s$Ug03I7SD1!tN0!/hM$!tQ$O2SD2Q8eQ25QD2Q8g!s/'k!s/'q!s/'v!s/'{!s/&90!s/'6!s/':!s/'?!s/'C!s/'G!s/'K!s/'N!s/'R!s/'W!s/'\!s/'_!s/'b!s/'f!s/'!tp'9o!s/'r!s/'u!s/'x!s/'!u&+~!s/&:2Q2@QD2!3'BJ!s$5SD3O4eQ!vz/!/ih&!/j<,D3O4Q69Q26!w:$3Q1fO2SD4Q5IO2SD5QD!wS$!s7$p-0f0!sM+p-0f1g03JFSD6!1OQ%28Q1=Q5IQ!0RJ1S!/k',f1O2!0^0$f!0\K%Q1si2R1kn200112G00012112Q12Ri2S1a!s?&S!s?'G12I!|R$SSD7Q28!tm%Q28!th%Q6gQ8iO!%r%$SD8!vq$5!sN:o!sN+9!sN@t!sN+:!sN@y!sN+;!sN@}!sN+<!sN?94!sN+=!sN@8!sN+>!sN@=!sN+?!sN@A!sN+@!sN@E!sN+A!sN@I!sN+B!sN?3j!sN+C!sv@P!sN+D!sN@T!sN+E!sN@Y!sN+F!sN=!0{m'!sS+G!s{@U!sN+H!sN@Z!sN+I!sN?4!ys,J!sv@h!sN+K!sN@m!sN+L!sN?2J!sN+M!x'@[!sN+N!sv@S!sN+O!w3E!}X,P!uC@d!sN+Q!sN@!~x,R!ts@f!sN+SQ2@QD5O1SDTO3SDUO3SDVO3SDWO3SDXO3SDYO3SDZO3SD[O3SD\O3SD]O3SD^O3SD_O3SD`O3SDaO3SDbO3SDcO3SDdO3SDeO3SDfO3SDgO3SDhO3SDiO3SDjO3SDkO3SDlO3SDmO3SDnO3SDog03KQSDp!#6w&!1vg%75O2SDqQ75!/Ig%7Hg03LbSD!'e\&7HO2SDsQ:x!#WN~!#WN$!$YWV7Q71Q!/Q:'!sSA!/G#$!/7h,!#W#D!#BI$7@Q;>!#BI$;?Q3]Q7@!vY&t!#W+%!0P3w:Q!#;pCN!0#u-Du!/b$$Dv!/5r%!zN$O2SDweQ!s&'69QD5QD7QD9QDnQ!y%+!xt%!/'o$7HQDrQ!xd~!xdh!/3F'!#JGAR!xd^^!xd&_Q!xY~!xY@Dv!-w@%!x;+xeQ!s&'!x;,:QDm!x;4c!x;~!x;sh!x;In!x;^!&Uf%;{!x;~!x;Et!x;0yeQ!s&'!x;,;QDl!x;3!-Vc$!x;~!x;n!-^:'!sSA!-Sk$!x;Y<!/B?%<H!x;~!x;Ey!x;0zeQ!s&'!x;,<QDk!x;4L!x;~!x;sQ!x;IW!x;^!/'e%<d!x;~!x;E}!x;0{eQ!s&'!x;,=QDj!x;4h!x;~!x;sm!x;I!#A`]=!&,z%=1!x;~!x;D!,u$$!x;+|eQ!s&'!x;,>QDi!x;3!,j}$!x;~!x;n=!#dXH!,h,$!x;Z!$@Z%=M!x;~!x;E8!x;0}eQ!s&'!x;,?QDh!x;4Q!x;~!x;sV!x;I\!x;^!-@#%=i!x;~!x;E=!x;0~eQ!s&'!x;,@QDg!x;4m!x;~!x;sr!x;Ix!x;]>!-%M%>6!x;~!x;EA!x;/E0eQ!s&'!x;,AQDf!x;3!,#?$!x;~!x;n!,-n'!sSA!+|G$!x;Z!,js%>R!x;~!x;EE!x;01eQ!s&'!x;,BQDe!x;4V!x;~!x;s[!x;Ia!x;^!$:I%>n!x;~!x;EI!x;02eQ!s&'!x;,CQDd!x;4r!x;~!x;sw!x;I}!x;]?!%l}&;!x;~!x;D3j!x;03eQ!s&'!x;,DQDc!x;3!+;Y$!x;~!x;n!+C0'!sSA!+8a$!x;Z!,#5%?W!}P~!}PEP!x;04eQ!s&'!x;,EQDb!x;4[!x;~!x;sa!x;Ij!x;^v!x;&w!x;~!x;ET!x;05eQ!s&'!x;,FQDa!x;4|!x;~!x;r!'m7'!sSA!'bD$!x;Y@H!x;%@I!x;~!x;EY!x;06eQ!s&'!x;,GQD`!x;,1BQ86O1SE7Q29Q!1>sJ!1u%'!1u5&2eO1!s$GSE8QE7O2SE9!1lS%7Hg03NCSE:!y]l!yZ3!$K82!y_W!%Hq$!u1%;Q71Q!0S^,!z?@;Q1fQ:`Q65!17t%!s7$E;!1tg%!s~&8O2QE;O3O3SE!z>E!z5&E7Q4!,rs%3]Q4k!$Ee$3]QE7QE9O2SE=O2!1TT1!z;{6rQDu!0RT,E>!1_z-O2SE?eQ!s&'!zK,HQD_!#3`3\!#8u~!#8uqd!#3`HU!#3`]!/o8%@b!#3`~!#3`CU!x;0@eQ!s&'!x;,IQD^!x;4}!#8u~!#8uq6!x;Ip!x;^!+'`%@}!x;~!x;EZ!x;0AeQ!s&'!x;,JQD]!x;3!'%R$!x;~!x;ok!x;H!&~Z$!x;YAI!x;%AJ!x;~!x;D4!#wi/EBeQ!s&'!x;,KQD\!x;3!&jI$!x;~!x;n!&rD'!x;B]!x;^i!x;&j!}P~!}PEh!x;0CeQ!s&'!x;,LQD[!x;4o!x;~!x;st!x;Iz!x;]B7!x;%B8!x;~!x;Em!x;0DeQ!s&'!x;,MQDZ!x;3!&<f$!x;~!x;n!%qa'!sSAB!#XC]B!#XC%B!#XC~!#XCC!&0+$!x;+EeQ!s&'!x;,NQDY!&/$/!sv7f0!sm+!uc$C!xm32!#^2~!#^2q!2A[+!xmAA!xm]7!$:T%BV!xm~!xm%!%wB&!#cO>[!xu0FeQ!s&'!xu,OQDX!~24=!~2~!~2s!#cOH!%j0$!xCYC6!xC%C7!~2~!~2ES!x;0GeQ!s&'!x;,PQDW!x;,E7QE9!21d%7HQ!#W[~!#W[e!#WP$!#Vp$5uQ7FO3SEH!xKH!#WM%H!#W^'!#W=Pp!#W=+p!#W=$!#W2~!#W21E>!2+<-O2SEIeQ!s&'!xH,QQDV!#A~32!#A~~!#A~q8!x8H!%YO$!}]Z!'?3%CO!#A~~!#A~Cd!x;0JeQ!s&'!x;,RQDU!x;4O!x;~!x;sW!x;IY!x;^!'`B%Cf!x;~!x;E!$Z7/EKeQ!s&'!x;,SQDT!#</3n!#</~!#</q!#LPHC!#\7]C!#\7%C!#\7~!#\7C!$|3$!x;+LeQ!s&'7k!x;%!2;E+!s$Sg03OdSEM!xt'!$xS$5QD8QDoO3SENO3eQ!sF+!$aE&!$wR,ENO3Q5KQ4f!$h[$EOQENO2Q1?QEOg03Q0SEPQ1Sg03R=SEQQ37!s%~!s%~!s%m7|O1SER!#r#D!s$~!s$PSESQ5zQ25Q2GQ2nQ2@Q2GO1O3SETQ25Q1pQ83O1Q4lQ83Q6kO2!s<6mO2Q2@!s<'!%#%$SEUg03S[SEVQ1{Q85Q8`Q3nQ1fQ6>O2QD3O5O7SEW!y}$d!yk%Q!yf$QEQQ!te%ETQEUQ!sh57n!sh&SEXO7!sh$g03Tmp,2fx!sh,!se%!s_%D3p+03PQ7nQ6?!{I%Q1{!3OF-g03V>Q6aQ1~O1SEYQ25!uT$G!11u$!s4,!4gM'EZ!s<'g!sE,4]!sS/4^!s40_!s40`!s40a!s4,_!s/&7~Q6_!ta$!#yO'1!1g[-E!#s3%\!sV-EQ6F!s_9!#yj$8sO1SE]!xq/^!sl%_O2Q6aQ6FO1SE`O2SEa!t_'k!t/H!1j@$!sz%b!sz%cO2Q!sr%d!si+g03WMSEe!sk,94!sT%fQ6FO2!yg$SEg!tB3Ef!ss+h!sB,!sn0m!sn%i!sn/j!sn4\!sn+k!wF,6O!wF,m!t,9!#}u1!vc1l!tI%m!tI,!sk0E_!s?4E!xU'Ec!sQ1c!sQ5m!y$=!wD'8sO!~70nO1!sf+6GQ6XO1SEo!t81\!t846GQ6Z!zV/6[!s40\!s40!{R$@!~U%3!s$aSEpQ25g03X[SEqg03YgSEr!${`$Q4bQEa!2C7$EqQ!s=%9i!s=$j!s=3d!s=$g!s=22S!s=$k!s=23[!s=$h!sT3J!s=$d!t&3m!s=$i!s=3h!s=$f!s=24yQ4bg03[!~#;;!ws,!4Nq$EtQ6ag03\ASEu!3,&%O2!t<3Z!t<$t!s=3UQ!3$s$1BQ11!s%Q!3WYDO1SEvO1!tB3YQ4b!}5-8!t}7T!sJ$}!s=3P!t}$GQ6Y!s}43j!uX$o!sY3I!sY'W!tX5E!sB'V!sB5A!sB'U!sB5=!sB'T!sB58!sB'S!sB54!sB'R!sB48}!sB'Q!sB5y!sB'P!sB5t!sB&5}!sB5!3-A$GQ4b!sB5!{o%ZO4Q2@QEq!}BYSEwQERQ25Q8[Q!2%f'!2%U'8^!s/&!2%^'38!{4&87!y6%x!tf%!sJ0!1Fz%!sB8=!s=84]!s=9^!s=9_!s=9`!s=9a!s=9b!s=85}!s=86H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9!zB&!21n&!s$c!t-$dQ6h!s/'e!s/&8j!s/'p!s/'u!s/'z!s/'~!s/&95!s/'9!s/'>!s/'B!s/'F!s/'J!s/'M!s/'Q!s/'V!s/'[!s/'^!s/'a!s/'!tp'9!tp'9n!s/'q!s/'t!s/'w!s/'!u&'9}!s/&:!#>^$d!#4BZyO!v]&!%Mx$8dO2SEzQ28!s4%Q6eQ6hO!#5O$zO1O3QEy!sU&D5Q83O2SE{Q28!s4%QDPQ6m!x^%!s=0GQ6k!sl&{!ty&9SE|Q7!#Y;&5KQ26g03\_SE}Q4f!2f9$2SE~Q28Q!s9,Q!s[$O4SF0!#S0%~g03]n!#LE6XQ!2g%&8QF0O3dQ5{g03_5SF1Q16!3sH$6f1!3`4$1?Q16f2O1f1!3vF$!2rr$wf3f2O2!s/%1O2O3SF2!%Ur$!sI,!34m$!s/$0O2!sc&6f3O1!sA$!3t0%SF3QF2!sB&4O1!t$$!sB&g03_Sf2!tJ%f0n20!%S^&12!s-%0i2T2b!#w:$Ti2U2b!36h$U!s+$ISF4Q!uM4F!2cf$T!s+$U!s+$ISF5f0Q1<Q1|Q1GQ1{O1SF6!%>L%1{!vt%!uM$!sK%!uO$Q1<QF6O2O3dO4i2V1HpB212Vf6f5f4f3f2Q6tQEOQEN!s+$!#XD0Q!%OU-0O3i2W1l!u,$Wf1QEWf0O6ON!3y0,Rg03`7SF7!sg+!#Y,+SF8g03aBQE|O1SF9!3{;%Q2F!%Xe%2Hf0g03bLg03cZQ85g03dhO2QF9O2O2Q2nO3SF:Q!2k?&!4:`%F;!2kK%!4r45!t`%f1SF<!%SD+F8QE|O4!3zz:!4t&2!sA&f0Q!2er$!u=$g;!u=&=O2O1g03hCSF>QF!4}j%g03iP!sH&?O3!so$O4O!3zZ+2O!5HS-RQ!vP+R!%>v-F@Q!vF0!us+!uj+T!uj8Q!ue0@!ue@R!ueC@Q!u[%QF>QF@!s{'!uL9!4#'OT!tH1SFA!4#-ET!%_2$2!4#-GV!y7%BO!4#1P!wY2T!wY0C!wY=!t73!wP4C!wP5FA!w85C!w8/C!w8;!tr0U!tr0DQF9f1!tr5!v7+W!yMFD!yM@U!yM:1!u;'D!u;/D!u;9!yEPX!yE3E!yEFX!yEOZ!yE%F!yER!wK+W!2KQ-F9f3!wH51@f!&bj$!t43!wE3!sx%X!xE0G!yU6E!w@+4!w@'G!w@/G!w@;!tf4!'[W$!v$%[!y6E!to%Y!to0H!yI@Y!yI:5!u/'H!u//H!u/7!yGP\!yG3I!yGF\!yGO^f!43nT!w<29!w<-]!w<K\!w<0J!y,6I!v|+8!v|'J!v|/J!v|9!t;7]!t;0K!xQ@]!xQ:9!tS'K!tS/K!tS5!xOP`!xO3L!xOF`!xOOb!xOV!v`5_!~v/!wr5L!vE+<Q!3#D-`!w?0M!vX/M!vX7!vC9a!vC3N!t=+!3+p$~O1SFOg03jYSFPQ!s%m!tD&:f!48s%!#Eo%@!td&!5ta'!65C$O3SFQ!vu&3Q;I!s[82K!sH,e!sH9M!sH+<2!sH9V!sH,N!sH9X!sH,j!sH9[!sH+=7!sH9^!sH,S!sH9a!sH,o!sH9d!sH+><!sH9g!sH,X!sH9i!sH,t!wO>5@!wJ&R!sV+?A!sx9l!sH,^!sH%!4tY,FSO3Q@0!s`&!58~%98O2SFTO2SFUO3Q@O!sE&EvO2SFVO3Q@g!sX1EsO2SFWO2SFXO3QA4!sE%g03kaQFWQ!#g+&2SFYO2SFZO3QAQ!tD24O2SF[O2SF\O3QAq!sE2mO2SF]O2SF^O3QB?!sE+Q4s!tV+bO2SF_!3Ul%6FO2SF`O2SFa!s3&!sF$cO3Q1GQ7BO1SFd!sn0F[Q!sW%e!sW&fO2SFgO3QBp!t?8!t~$h!s[&!#qf$SFjO2SFkO3QC!xv'3]g03l?SFl!t1'!3E'$F!uL$nO3QCS!t-,FlQF]!sL/oO2SFpO3QCj!tT8^O2SFq!tT&r!tT&!wZ$t!#3x'SFu!&/4+!#5#-!#3h1!#5#'a!#5#/vQEY!#5#'!5K{&Ew!#5#C!50^1SFw!t=+>QFO!#4WU!s%>!#4r>bQ!#4_Bb!#4_Cb!#4_Cb!#4_Cb!#4_Cb!#4_Cb!#4_Cb!#4_Cb!#4_Cb!#4_Cb!#4_CbQ!#4QBb!#4Q1!#4A&!#4&&!#3w&!#3`&!#3C&!#3+&!~m'FcO3SFxQFdQ!}g'!}:'!|o'!|Q'!{|-!#>j$ef0O1QFug03l\SFyQ1fQ7BQ1f!{<;c!#Ap9?!{9~!{95c!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9Dc!{9n!$[1&!{:P012Cf0Q2?!'OK%!#8=-!#6~AxQB^!t;OQF4Q!#cq&20QF!&\W&1~!#ci120!#ci+OO!#ci$!#cd$!#Mu&!6FI$~!4Hr&<!sj$dO3QFOO3!3MK%FO!sQ$!}L9e!}L:Af0!|yG!s%M!}K?e!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}KDe!}Ko!|2Q!}G$Mf1Q20f0!}F2!z}-d!z}:@!|g$P!s%n!z~?d!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~Dd!z~~!z~B!$S&e!2p[5L!3;xm8:!trf:RQ!2n;2M!trn:Np!#L~$O!s-&Qg03m8SFz!}E%!s+'2dsQ:c!xp6i!}P&SF{O2SF|f1!$Wc~!$Vl$!$WL?>Q!&8C0!$VuB3TQ7zQ;>!$Ve{Q3TQ4QQ:cO2eSF}Q6tQ5IQ4bQ5I!$gn%:c!3~u'SF~!tM%!#aE$ISG0!vn~!vnF!2[_%4!vnO;?f0!vm~TQ:{!vC&eSG1Q3nQ1qQF|O2g03n`SG2Q4bQF{O2!3p3$!6ajL!#9|/F|O3SG3QG3!4LC$<g0406SG4!sI'!{u7j!{u'G5O2SG6f1Q!xa/G0Q!u#+G6O2Q!tz%G5!$\:$!6c%B!tn0G6O3O8QFz!#<&Ak!#<&,SG7QG7!~,%;G!sS8!#<5$SG8O2SG9!~,~!~,N!&=d,!~,J^!~,~!~,$;G!z<$:!~,6;G!~,,G;!~,2<!vn~!vnF!2Bx%!~,Q_!~,~!t/$U!~,,=!|+'9!|+,8!~$XQG7Q;IQG9O3SG>QG>!}}&QG4!|@Bl!|@0?!|89l!|8+@O2SGAf1Q!x|/G<Q!uB,A!uB,@!~HLQG?!u6$A!~E,!u-Bm!#GLCm!#GL,SGBQGB!~j&c!sS9!0dp$GCO2SGD!~j~!~jOh!~jSz!~j~!~j%c!zy$E!~j7!#=q,GF!~j2G!~j~!~jGn!~jV{!~j~!~j$q!~j,H!|N'D!|N,C!~jZBQ;eQGDO3SGIQGI!~j0!|eBn!|eDn!|e0J!|]9n!|]+KO2SGLf1Q!yI/GGQ!ug,L!ug,K!#37MJ!u[$L!#37/!uSBo!uSDo!#S`Co!#S`,SGMQGM!#3\$<0!sS9!+31$GNO2SGO!#3\~!#3\L<5!#3\Q<G!#3\~Q4QQ<0!{k$P!#3\5<0!#3\,Q!#3\1R!vn~!vnF!1{d%!#3\O<H!#3\~3TQ<>!#3\+S!|s'O!|s,N!#3\YMQ<2QGOO3SGTQGT!#3\2!}2A40!}2C40!}2C40!}20U!}&840!}&+VO2SGWf1Q!yn/GRQ!v4,W!v4,V!#4%MU!v$$W!#4%2!uxB1!uxD1!uxD1!#`fB41!#`f,SGXQGX!#4N%L!sS9!2`+$GYO2SGZ!#4N~!#4NMQ!#4NRc!#4N~Q4QQ<L!|]$[!#4N6L!#4N,\!#4N1]!#4N~!#4NEW!#4NUd!#4N~3TQ<Z!#4N+^!}@'Z!}@,Y!#4NYXQ<NQGZO3SG_QG_!#4N5!}WB2!}WD2!}WD2!}WD2!}W0`!}O92!}O+aO2SGbf1Q!z;/G]Q!vY,b!vY,a!#4sM`!vM$b!#4s5!vEB3!vED3!vED3!vED3!#n^B43!#n^,SGcQG!6kS$Q<h!sS9!-H?$GdO2SGe!#5@~!#5@Mm!#5@Q=0!#5@~Q4QQ<h!}O$f!#5@6h!#5@,g!#5@1h!#5@~!#5@E!#f9U=1!#5@~3TQ<v!#5@+i!}e'e!}e,d!#5@YcQ<jQGeO3SGjQGj!#5@8!}|B4!}|D4!}|D4!}|D4!}|D4!}|0k!}t94!}t+lO2SGmf1Q!z`/GhQ!v~,m!v~,l!#5eMk!vr$m!#5e8!vjB5!vjD5!vjD5!vjD5!vjD5!#}HB45!#}H,SGnQGn!#62$=5!sS9^!w<%oO2SGp!#62~!#62L!&fk,!#62IL!#62~Q4QQ=5!~A$q!#625=5!#62,r!#621s!vn~!vnF!1S5%!#62PM!#62~3TQ=C!#62+t!~2'p!~2,o!#62YnQ=7QGpO3SGuQGu!#62;!~IB6!~ID6!~ID6!~ID6!~ID6!~ID6!~I0v!~A96!~A+wO2SGxf1Q!{,/GsQ!wK,x!wK,w!#6WMv!w?$x!#6W;!w7B7!w7D7!w7D7!w7D7!w7D7!w7D7!$4|B47!$4|,SGyQGy!#6|%Q!sS9a!wa%zO2SG{!#6|~!#6|MV!#6|Rh!#6|~Q4QQ=QO2eSG|!#6|6Q!#6|,}!#6|1~!#6|~!#6|E\!#6|Ui!#6|~3TQ=_!#6|'H0!~W'{!~W,z!#6|YyQ=SQG{O3SH1QH1!#6|>!~nB8!~nD8!~nD8!~nD8!~nD8!~nD8!~nD8!~n/H2!~f98!~f'H3O2SH4f1Q!{R/G~Q!wp+H4!wp+H3!#7ILH2Q=SQH4!#7I>!w\B9!w\D9!w\D9!w\D9!w\D9!w\D9!w\D9!$EJB49!$EJ,SH5QH5!#7n%m!sS9!2Dh$H6O2SH7!#7n~!#7nMr!#7nQ>5!#7n~Q4QQ=mO2eSH8!#7n6m!#7n+H9!#7n0H:!#7n~!#7nEx!#7nT>6!#7n~3TQ=!$>3+H;!~|'7!~|,6!#7nXH5Q=oQH7O3SH<QH<!#7nA!#3;A:!#3;C:!#3;C:!#3;C:!#3;C:!#3;C:!#3;C:!#3;C:!#3;/=!#338:!#33'>O2SH?f1Q!{w/H:Q!x=,?!x=,>!#8;M=!x1$?!#8;A!x%B;!x%D;!x%D;!x%D;!x%D;!x%D;!x%D;!x%D;!$VbB4;!$Vb,SH@QH@!#8`$>:!sS9!0ec$HAO2SHB!#8`~!#8`L!'1T,!#8`IQ!#8`~Q4QQ>:O2eSHC!#8`5>:!#8`,D!#8`1E!vn~!vnF!128%!#8`PR!#8`~3TQ>H!#8`+F!#3I&B!#3I+A!#8`Y@Q><QHBO3SHGQHG!#8`D!#3`A<!#3`C<!#3`C<!#3`C<!#3`C<!#3`C<!#3`C<!#3`C<!#3`C<!#3`/H!#3X8<!#3X'IO2SHJf1Q!|D/HEQ!xb,J!xb,I!#9,MH!xV$J!#9,D!xNB=!xND=!xND=!xND=!xND=!xND=!xND=!xND=!xND=!$hlB4=!$hl,SHKQHK!#9R%V!sS9!1mQ$HLO2SHM!#9R~!#9RM[!#9RRm!#9R~Q4QQ>VO2eSHN!#9R6V!#9R,O!#9R1P!#9R~!#9REa!#9RUn!#9R~3TQ>d!#9R+Q!#3n&M!#3n+L!#9RYKQ>XQHMO3SHRQHR!#9RG!#4,A>!#4,C>!#4,C>!#4,C>!#4,C>!#4,C>!#4,C>!#4,C>!#4,C>!#4,C>!#4,/S!#3}8>!#3}'TO2SHUf1Q!|i/HPQ!y/,U!y/,T!#9wMS!x{$U!#9wG!xsB?!xsD?!xsD?!xsD?!xsD?!xsD?!xsD?!xsD?!xsD?!xsD?!${hB4?!${h,SHVQHV!#:D%r!wG9!1I9$HWO2SHX!#:D~!#:DMw!#:DQ?:!#:D~Q4QQ>rO2eSHY!#:D6r!#:D,Z!#:D1[!#:D~!#:DE}!#:DT?;!#:D~3TQ?1!#:D+\!#4;&X!#4;+W!#:DYVQ>tQHXO3SH]QH]!#:DJ!#4RA@!#4RC@!#4RC@!#4RC@!#4RC@!#4RC@!#4RC@!#4RC@!#4RC@!#4RC@!#4RC@!#4R/^!#4J8@!#4J'_O2SH`f1Q!}6/H[Q!yT,`!yT,_!#:iM^!yH$`!#:iJ!y@BA!y@DA!y@DA!y@DA!y@DA!y@DA!y@DA!y@DA!y@DA!y@DA!y@DA!%7VB4A!%7V,SHaQH!87E$Q??!su9lO!yj$bO2SHc!#;6~!#;6L!'[o,!#;6IV!#;6~Q4QQ??O2eSHd!#;65??!#;6,e!#;61f!vn~!vnF!0pm%!#;6PW!#;6~3TQ?M!#;6+g!#4`&c!#4`+b!#;6YaQ?AQHcO3SHhQHh!#;6M!#4wAB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4wCB!#4w/i!#4o8B!#4o'jO2SHkf1Q!}[/HfQ!yy,k!yy,j!#;[Mi!ym$k!#;[M!yeBC!yeDC!yeDC!yeDC!yeDC!yeDC!yeDC!yeDC!yeDC!yeDC!yeDC!yeDC!%L6B4C!%L6,SHlQHl!#<$%[QFS!#;`~!#;`Ma!#;`Rv!#;`~Q4QQ?[O2eSHm!#;`6[!#;`,n!#;`/!#;]~!#;]Ej!#;]Uw!#;]~3TQ?m!#;]&!#4_%FSO2SHo!#4b$!%{a,HpO6SHq!#;hUl!%TM&SHrQHr!#;hP!#5+AD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+CD!#5+/!#4|+HmQHq!#;IIs!yN'!#;IN!yFBE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!yFDE!%`\5SHtQHt!#;T%|QFU!#;T~!#;TL!'zU,!#;TH@H!#;T~Q4QQ?|O2eSHu!#;T6|!#;T,v!#;T~!#;TQ!0a3%!#;TO@I!#;T~3TQ@?!#;T2UO2SHw!#I8%FTO2SHxO6SHy!#;OUt!%hn&SHzQHz!#;OS!#52AF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#52CF!#527{!#5&'HuQHy!#;ZI{!yY'!#;ZQ!yQBG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!yQDG!%u;=SH|QH|!#;e%\QFV!#P;~!#P;Md!#;eRa!#;e~Q4QQ?\O2eSH!%of6?\!#;e,~!#;e~!#;eRU!#;eUb!#;e~3TQ@X!#;e2VO2SI0!#;e%EvO2SI1O6SI2!#;eU|!%}M&SI3QI3!#;eV!#5=AH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=CH!#5=>I4!#55'H}QI2!#;pHI4!yd'!#;pT!y\BI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!y\DI!&20ESI5QI!$mv%?}QF!$6&~!$6&M!+:B,!#;{I|!#;{~Q4QQ?}O2eSI6!#;{6}!#;{+I7!#;{~!#;{Rp!#;{U}!#;{~3TQ@s!#;{2XO2SI8!#Pb&WO2SI9O6SI:!#;{TI5!&:B&SI;QI;!#;{Y!#5HAJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HCJ!#5HG<!#5@'I6QI:!#<-I<!yo'!#<-W!ygBK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!ygDK!&G;MSI=QI=!#<9$@eQF!%h}~!%h}M!+J@,!#<9HAI!#<9~Q4QQ@eO2eSI>!#<95@e!#<9,?!#<9~!#<9Q!0M4%!#<9OAJ!#<9~3TQA@!#<92ZO2SI@!#<9&YO2SIAO6SIB!#<9U=!&OM&SICQIC!#<9\!#5SAL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SCL!#5SOD!#5K'I>QIB!#<DID!yz'!#<DZ!yrBM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!yrDM!&\\USIEQIE!#<O$ANQF\!#<O~!#<OL!+ZT,!#<OIi!#<O~Q4QQANO2eSIF!#<O5AN!#<O,G!#<O~!#<OR]!#<OUj!#<O~3TQA`!#<O2\O2SIH!#<O&[O2SIIO6SIJ!#<OUE!&dn&SIKQIK!#<O_!#5^AN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^CN!#5^WL!#5V'IFQIJ!#<ZIL!z,'!#<Z]!y}BO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!y}DO!&r;]SIMQI!&I}%AoQF^!#<e~!#<eMt!#<eQB7!#<e~Q4QQAoO2eSI!%1k6Ao!#<e,O!#<e~!#<eRz!#<eTB8!#<e~3TQA}!#<e2^O2SIP!#<e&]O2SIQO6SIR!#<eUM!&zM&SISQIS!#<eb!#5iAP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5iCP!#5i_T!#5a'INQIR!#<pIT!z8'!#<p`!z0BQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0DQ!z0^!#4a+UQIU!#<{$B<QF!$x:~!$x:M!+{f,!#<{I!$x:~TQ4QQB<O2eSIV!#<{5B<!#<{,W!#<{~!#<{QB!$x7UB!$x7~!t/$M!#<{2cO2SIX!#<{&bO2SIYO6SIZ!#<{UU!'Rz'I[QI[!#<{e!#5tAR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tCR!#5tg\!#5l'IVQIZ!#=-I\!zC'!#=-c!z;BS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;DS!z;f!#4w+]QI!%BF$Q2?QFg!#=9~!#=9L7>!#=9Q7!'&K~TQ4QQ2?O2eSI^!#=952!%6M,I_!#=9~!#=9RA!#=9UV!#=9~3TQBd!#=92gO2SI`!#=9&fO2SIaO6SIb!#=9U]!'NM&SIcQIc!#=9h!#6#AT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#CT!#6#od!#5w'I^QIb!#=DId!zN'!#=Df!zFBU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFDU!zFn!#55+eQIe!#Sb%=QFk!#Sb~!#SbM!%LvRC6!#Sb~Q4QQB=O2eSI!&pT6B=!#=O,g!#=O~!#=ORy!#=OTC7!#=O~3TQB|!#=O2kO2SIh!#=O&jO2SIiO6SIj!#=OUe!'dn&SIkQIk!#=Ok!#62AV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62CV!#62wl!#6&'IfQIj!#=ZIl!zY'!#=Zi!zQBW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQDW!zQv!#5K+mQI!'nn%A2QFn!$$F~!$$FM8!#=eRN!$$F~Q4QQA2O2eSIn!$$F62!#=e,o!#=e~!#=eQ!0//%!#=ePO!#=e~3TQCE!#=e2nO2SIp!#=e&mO2SIqO6SIr!#=eUm!'{M&SIsQIs!#=en!#6=AX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=CX!#6=~It!#65'InQIr!#=pIt!zd'!#=pl!z\BY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\DY!z\~!#5a+uQI!'-m$QAOQF!'7+~!'7+M!,c-,!#={Ie!#={~Q4QQAOO2eSIv!#={6O!#={,w!#={~!#={RY!#={Uf!#={~3TQC\!#={2pO2SIx!#={&oO2SIyO6SIz!#={Uu!+:B&SI{QI{!#={q!#6HAZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6HCZ!#6H~!#6H'|!#6@'IvQIz!#>-I|!zo'!#>-o!zgB[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zgD[!zg~!zg'!#5w+}QI}!#ku%nQFt!#ku~!#kuM!$VVRC!%>y~!#ku$nO2eSI~!#ku6n!#>9+J0!#>9~!#>9R!%>yUC!%>y~!t/$s!#>92tO2SJ1!#>9&sO2SJ2O6SJ3!#>9U}!+QM&SJ4QJ4!#>9t!#6SA\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6SC\!#6S~!#6S2J5!#6K'I~QJ3!#>DHJ5!zz'O8g041bSJ6!,5PK4!:VeS4!:VeN4!:VeQfyQJ6!u&D^!+cS9zQ!<31'!u;C!;2E6z!u;21@f|!,<B+4!;2KIQ!~wU!s%>!#3:>]!#3:%SJ7O2SJ8O3SJ9!#3C8]!#3C%SJ:O2SJ;O3SJ<!#3L8]!#3L%SJ=O2SJ>O3SJ?!#3U8]!#3U%SJ@O2SJAO3SJB!#3^8]!#3^%SJCO2SJDO3SJE!#3g8]!#3g%SJFO2SJGO3SJH!#3p8]!#3p%SJIO2SJJO3SJK!#3y8]!#3y%SJLO2SJMO3SJN!#4&8]!#4&%SJOO2SJPO3SJQ!#438]!#43%SJRO2SJSO3SJT!#4<8]!#4<%SJUO2SJVO3SJW!#4E8]!#4E%SJXO2SJYO3SJZ!#4N8]!#4N%SJ[O2SJ\O3SJ]!#4W&SJ^!#4Z&SJ_!#4]&SJ`!#4`&SJa!$z7'Jb!$dP'Jc!$NS'Jd!$8@'Je!#yo'Jf!#c0'Jg!#L3'Jh!#4x+i!#<>+jQ7q!~$;!,Cl:yQ20QJj!~%-!#=gNJjQJ!'t%&SJ!;FR$!#6FAJjO8SJl!~h$4Q!<<`&QJjO3SJm!#3@$QJj!u&$O2SJn!#3D$QJjO1SJo!#3H%y!#3H4{!#3H,_!#3H4SJpO2SJqO2SJrO2SJsO2SJtO2SJuO2fhQ7qQJkQJuf1!s1$lQJtf0!s1$mQJsg042<SJv!u$-i!#9:$Q!s;0h!#Pm$!s;1g!#h2$!s;1f!$#9$!s;1e!$>&$!s;1d!$T]$!s;1c!$jz$!s;1b!%%%$!s;1a!%>r$!s;1`!%TM$!s;1_!%ij$!s;1^!%~q$!s;1]!&;b$!s;1ZQ??QJ!tL2WQ>rQJY!s;1TQ>VQJ!t72QQ>:QJ!sz2NQ=mQJP!s;1KQ=QQJM!s;1HQ=5QJJ!s;1EQ<hQJG!s;1BQ<LQJD!s;1?Q<0QJA!s;1<Q;cQJ>!s;19Q;GQJ;!s;/!sA&:cQJ8g043P!s@+!0VQg:qQ:r!+q-/3DO3SJw!#ImjSJx!#MM2F!:V&$!#M<k:tQ:u!+qN/!u:%y!u:kQ3TQ:{!u'$eSJz!#L&%J8O2SJ{!#L&%J7O2O!:6[$R!sV$cf0O2Q3b!9Q&$:cQ3m!s_&!#8P4^!#JX+2O1!s-%QFy!vN$!sY:_!#>w'|!sT$5I!tG,!s=$}Q3bf2QF~O!#@e&If0Q4b!t~'|!t~%!sZ'!0G-'!8D0$!0Mp%!sl':{O2SJ!1G>%!s;'!8C]%K0Q7QQJ}QJ~!sA,!8CA%J!1F~Bf2!:GI$!8@6$SK1!8C>%!8A_,K!+q,e!0R3%!#SV5!0LQD!8?q,!:'a9!-NA9!1a<H!9Wj'O7Q7?O7SK2!0LCH!s+$!94M'fQ;@Q6u!x?&7!8>x,:SO2!:&\$SK!#:V-!0L=%!s+$Ef0g044bf!%ZQ$f<O4SK!:&`k!s+$!0Z$$Pg045?Q2Af1O2SK5e!u<$!0Li%g046MSK6Q2A!|?&J{O1O3eO!9Q&eQ;PQ;QQ!#50mK7!#502G;!#50p;SQ;TQ!#4wp;U!#4w%K8!#4w&;O2SK9!~w':!#4w0;G!#4w/;G!#4w@!#X/'!#4wL!#LE%K:!#4w0;G!~q%;!{,%G;!#4w8K:!#4w,;!7Kr,!82>$!#4w%!sl';UO2SK<!#4w$!s;+!#LE$K=Q7QQK;QK<!sA,!81n%K;!#4wFK1!81l%!80f,K=!#4m~!#4mE!8/N+!#3`[`Q!#3@<Q!#3-xQ!~z2Q!~u%!z=%K9O1SK>!~xllQ;m!~xp?!~x4F!~xroQ;p!~xsq!~x'@!~x'>O2SKA!~x'=!~x2!#@q0;!#@qA!#c_'!~xN!#Wl$KB!~x2!#@q$KC!~x&F!~x:B!~x/!#@q,!7zI$!~x'!sl&;qO2SKD!~x&!s;'t!tO%E!~x$CQKD!sA,!7yy%KC!~xKqQ;vQ!7xq,KE!~x~!~xGy!~xe|!~x~!~xR!z=$KAO1SKF!~xk<9Q<:!~xpG!~x4Q!~xq<<Q<=!~xr<>!~x'!+um&JAO2SKI!~x'@!~x1<0!~x0<0!~xBV!~xU!#c;$KJ!~x1<0!~x%K!~x&Q!~x:J!~x-<!7+0,!7jT$!~x'!sl&<>O2SKL!~x&!s;'!7j8$KM!~x$KQKL!sA,!7j+%KK!~xJ!7j&$!7h|,KM!~x~!~xF!7gd,!~x[<I!~x~!~xQ!z=%KIO1SKN!~xlUQ<V!~xpO!~x4\!~xrXQ<Y!~xsZ!~x'P!~x'DO2SKQ!~x'C!~x2L!~x1L!~xBX!~xU!#IC%R!~x2L!~x%S!~x&\!~x:R!~x/!6t;,!7Z_$!~x'!sl&<ZO2SK!-?'%!s;+!7ZC$KU!~x$SQKT!sA,!7Z7%KS!~xKZQ<_Q!7Y/,KU!~x~!~xGb!~xee!~x~!~xR!z=$KQO1SKV!~xlqQ<r!~xpW!~x4g!~xrtQ<u!~xsv!~x'X!~x'GO2SKY!~x'F!~x2h!~x1h!~xB[!~xU!#z1$KZ!~x2h!~x%[!~x&g!~x:Z!~x/!6dF,!7Jj$!~x'!sl&<vO2SK!->=%!s;+!7JN$K]!~x$[QK\!sA,!7JB%K[!~xKvQ<{Q!7I:,K]!~x~!~xG~!~xd=2!~x~!~xR!z=$KYO1SK^!~xk=>Q=?!~xp_!~x4r!~xq=AQ=B!~xr=C!~x'`!~x'JO2SKa!~x'I!~x1=5!~x0=5!~xB^!~xU!$,X$Kb!~x1=5!~x%c!~x&r!~x:b!~x-=!6TQ,!7:u$!~x'!sl&=CO2SKd!~x&!s;'!7:Y$Ke!~x$cQKd!sA,!7:M%Kc!~xJ!7:K$!79E,Ke!~x~!~xF!78,,!~x\N!~x~!~xQ!z=%KaO1SKf!~xlZQ=[!~xpg!~x4}!~xr]Q=^!~xs_!~x'h!~x'MO2SKi!~x'L!~x2Q!~x1Q!~xBa!~xU!$9#$Kj!~x2Q!~x%k!~x&}!~x:j!~x/!6D\,!7'$$!~x'!sl&=_O2SK!<s#%!s;+!4MD$Km!~x$kQKl!sA,!7&X%Kk!~xK_Q=dQ!7%P,Km!~x~!~xGg!~xej!~x~!~xR!z=$KiO1SKn!~xlvQ=w!~xpo!~x3H9!~xryQ=z!~xs!$0M&Kp!~x'PO2SKq!~x'O!~x2m!~x1m!~xBd!~xU!$DN$Kr!~x2m!~x%s!}Z%H9!~x:r!~x/!64g,=!$0M-!sl'={O2SK!<zO%!s;+!6ro$Ku!~x$sQKt!sA+!6rc&Ks!~xK{Q>1Q!6q[,Ku!~x~!~xF!6pC,!~x[>7!~x~!~xR!z=$KqO1SKv!~xk>CQ>D!~xpw!~x4D!~xq>FQ>G!~xr>H!~x'x!~x'SO2SKy!~x'R!~x1>:!~x0>:!~xBg!~xU!$Ou$Kz!~x1>:!~x%{!~x&D!~x:z!~x->!5|r,!6c>$!~x'!sl&>HO2SK!=%w%!s;+!$/w%}!~x${QK|!sA,!6bn%K{!~xJ!6bl$!6af,K}!~x~!~xGP!~xeS!~x~!~xQ!z=%KyO1SK~!~xl_Q>`!~xoL0!~x4O!~xrbQ>c!~xsd!~x&L!-0v&JVO2SL!'y6&JU!~x2V!~x1V!~xBi!~xU!$[D$L3!~x2V!~x$L4!~x&O!~x9!s]$!~x+!3<m,!6SI$!~x&!sl'>dO2SL!<-g%!s;+!#4I$L6Q7QQL4QL5!sA,!6Ry%L4!~xKdQ>iQ!6Qq,L6!~x~!~xGl!~xeo!~x~!~xR!z=$L2O1SL7!~xl{Q>|!~xp!,%F3HZ!~xr~Q?0!~xr?1!~x'9!~x'YO2SL:!~x'X!~x2r!~x1r!~xA!$sW'!$T;M!$fk$L;!~x2r!~x%<!~x&Z!~x:;!~x/r!~x,!6CT$!~x'!sl&?1O2SL=!~x&!s;'!6C8$L>!~x$<QL=!sA,!6C+%L<!~xJ!6C&$!6A|,L>!~x~!~xF!6@d,!~x[?<!~x~!~xR!z=$L:O1SL?!~xk?HQ?I!~xp@!~x4e!~xq?KQ?L!~xsM!~x'A!~x'\O2SLB!~x'[!~x1??!~x0??!#>rAl!~xT!$r:%LC!~x1??!~x%D!~x&e!~x:C!~x-??!~x-M!~x/!sl&?MO2SL!8&A%!s;+!3[3$LF!~x$DQLE!sA,!3[#%LD!~xKMQ?RQ!62/,LF!~x~!~xGU!~xeX!~x~!~xQ!z=%LBO1SLG!~xlhQ?i!~xpH!~x4n!~xrkQ?l!~xsm!~x'IQHoQHp!~e0[!~e1[Q3mQHoO1SLJ!~F0Ho!}y-[!}y%!$C}%Hn!}y3!t2%!sR'!}q,m!}q/!sd&?mO2SL!$E;%!s;+!5yp$LM!}q$KQLL!sA,!5yd%L!$E;J!5yb$!5x\,L!$E;~!$E;E!5wD,!}q\x!}q~!}qR[QLJ!}ik@:Q@;!}ip!&u&3Hv!}iq@=Q@>!}ir@?!}i'OQHwQHx!}i0|!}i1|!}i$wO1SLP!}i1w!}i-|!}i%Q!}i&v!}i4x!}i,!2=s,!5hN$!}i'!sd&@?O2SL!<yQ%!s;+!5h2$LS!}i$QQL!sA-!5g~%LQ!}iJ!5g|$!5fv,LS!}i~!}iF!5e^,!}i[@J!}i~!}iR|QLP!}ilSQ@T!}ipT!}i4!%%nq@VQ@W!}isX!}i'UQI0QI1!}i0\!}i1\Q3mQI0O1SLV!}i0I0!}i-\!}i%W!}i&!%$^3!t2%!sR'!}i,X!}i/!sd&@XO2SL!/`U%!s;+!$DF$LY!}i$WQLX!sA,!5WF%LW!}iKXQ@]Q!5V>,LY!}i~!}iG`!}iec!}i~!}iR\QL!$Ngk@nQ@o!}ipZ!}i3I7!}irqQ@r!}iss!}i'[QI8QI9!}i0}!}i1}!}i$8O1SL\!}i18!}i-}!}i%]!|S%I7!}i49!}i,}!}i-s!}i/!sd&@sO2SL!%Nj%!s;+!2Ys$L_!}i$]QL^!sA,!2Yg%L]!}iKsQ@xQ!5EE,L_!}i~!}iG{!}ie~!}i~!}iR}QL\!}ikA;QA<!}ip`!}i4?!}iqA>QA?!}irA@!}i'aQI@QIA!}i/@e!}i0@e!}i$@O1SLb!}i1@!}i,@e!}i%!$K;%I?!}i4A!}i+@!2yA,!55q$!}i'!sd&A@O2SL!$LQ%!s;+!55U$Le!}i$cQLd!sA,!55I%L!$LQJ!55G$!54A,L!$LQ~!$LQE!53%,!}i[AK!}i~!}iQ@eQLb!}il[QA\!}ip!&]M3IG!}ir^QA_!}is`!}i'gQIHQII!}i/AN!}i0AN!}i$HO1SLh!}i1H!}i,AN!}i%i!}i&G!}i4I!}i+A!3G9,!4|>$!}i'!sd&A`O2SL!=h]%!s;+!4{z$Lk!}i$iQLj!sA,!4{n%Li!}iK`QAeQ!4zf,Lk!}i~!}iGh!}iek!}i~!}iQANQLh!}ilxQAy!}ipl!}i4!$3FqA{QA|!}is}!}i'mQIPQIQ!}i0o!}i1o!}i$PO1SLn!}i1P!}i-o!}i%o!}i&!$2G3!t2%!sR'!}i,}!}i/!sd&A}O2SL!>Gq%!s;'!4jk%Lq!}i$oQLp!sA,!4j_%Lo!}iK}QB3Q!4iW,Lq!}i~!}iF!4h?,!}i[B9!}i~!}iRoQL!$U}kBHQB!#~=pr!}i4W!}iqBKQB!#~=rB!#~='sQIXQIY!}i/B<!}i0B<!}i$XO1SLt!}i1X!}i,B<!}i%u!}i&W!}i4Y!}i+B<!}i,B!#}6/!sd&BMO2SLv!}i&!s;'!#}6%w!}i$uQLv!sA,!#}6&u!}iJ!4Y5$!4X/,Lw!}i~!}iG!#}6dB!#}6~!#}6PB<QLt!}ik8JQ8N!}in!}f4_!}frbQB!$HqrB!$Hq%QI`QIa!}c/2!$0g02?!}c$`O1SLx!}c1`!}c,2!$/{%y!}c&_!}c4a!}c+2!$/s,B!$Gg/!sd&BdO2SLz!}c&!s;'!4LO$L{!}c$yQLz!sA,!4LC%Ly!}cKdQBhQ!4K>,L{!}c~!}cGk!}cel!}c~!}cQ2?QLx!#<NkwQBx!#<No!-Zo3I!%7;qBzQB{!}fs|!#<N&}QIhQIi!#<N/=!#<N0=!}i$hO1SL~!}i1h!#<N,=!}i$M0!}i&!%6<3!t2%!sR'!}i,|!}i-!sd'B|O2SM1!}i%!s;'!4;y%M2Q7QQM0QM1!sA,2!}i%M0!}iK|QC2Q!4:e,M2!}i~!}iF!49M,!}i[C8!#<N~!#<NP=QL!$^DkC@QCA!}ioM3!}i4o!}iqCCQCD!}irC!4hT$eSM4QIpQIq!#Q|/2!#Q|02!}i$pO1SM5!}i1p!#Q|,2!}i%6!}i&o!}i4q!#Q|+2!}i,!4'h$!}i'!sd&CEO2SM7!}i&!s;'!4'L$M8!}i$6QM7!sA,!4'@%M6!}iJ!4'>$!4&8,M8!}i~!}iGM!}ieP!#Q|~!#Q|P2QM5!}ilWQCX!}ip9!}i4w!}irZQC[!}is\!}i':QIxQIy!}i0O!}i1O!}i$xO1SM;!}i1x!}i-O!}i%!$Zp%Iw!}i4y!}i,O!}i-\!}i/!sd&C\O2SM!$\-%!s;+!3s&$M>!}i$<QM=!sA,!3rv%M!$\-J!3rt$!3qn,M!$\-~!$\-E!3pV,!}i\g!}i~!}iROQM;!}ilnQC!$/koM!%{B3J0!}irqQC!$/krC!$/k&M@QJ1QJ!$[k/Bn!#G?0nQ3mQJ1O1SMA!}i0J1!#G?,n!}i%B!|S%J0!}i3J!$Zw+Bn!}i-!$/k-!sd'CsO2SMC!}i&!s;'!$/k$MD!}i$BQMC!sA,!$/k%MB!}iKsQCxQ!3aL,MD!}i~!}iG!$/kdC!$/k~!$/kPBnQMA!}i%7qQJnQJrQ7q!>%B$QJj!3G|%J7O5Q1R!s=,!3BE$J:O5SME!s@1!sW%=O5SMF!s@0!38O$J@O5SMG!s@1L!s@$CO5SMH!s@1h!s@$FO5SMI!s@0!3%^$JIO5SMJ!s@1Q!s@$LO5SMK!s@1m!s@$OO5SML!s@0!2rm$JRO5SMM!s@1V!s@$UO5SMN!s@1r!s@$XO5SMO!s=,!2cy$J[O5SMPO2SMQO2SMRO2SMSO2SMTO2SMUO2SMVO2SMWO2SMXO2SMYO2SMZO2g047\SM[QJi!4w>$!1Ho%FtQJ7QM[QJhQ2?Q9i!s>'p!s>'g!s>$d!s>'n!s>'!<zG$S!s>'kQJ7g049FSM\!&SE%!s@&g!sX'd!sX$J!s>'c!s>'c!t0$m!s>'^!s>'b!s>$h!s>'\!s>'aQ2?Q4y!s>'Z!s>'`!sV$Z!s>'X!s>'_!s>$U!s>'V!s>'^!s>$Y!s>'U!s>'!7is%!s>'S!s>'Z!s>$P!s>&J!t^+WQ2?Q3j!s>'Y!s>'T!sV$I!s>'!tF+Q!s>$E!s>'!t-+N!s>$A!s>'P!s>'K!s>$=!s>'M!s>'H!s>$8!s>'J!s>'E!s>$4!s>'G!s>'BQ2?Q8}!s>'D!s>'?!s>$!vn'JA!s>'<!s>$t!s>'>!s>'9!s>$o!s>';!xh%;1SM]!0wd+!;fY$4bQJ7Q;7QJxQJzO9Q!=l>+4<MSM^Q!s%'g04<kSM_Q3[!;?d$M`QM_Q3]Q8oQK>O2SMa!<yu$2Q!sL&iO2SMb!s6&]Q8i!3TF$Mc!<$:$Md!{]$=HSMeQM_QMa!sY$!s1$c!3J]$2O!=md%fgffO;!tl+Q!tg-!t<'tO2SMf!t:'tQKFO2SMg!tb&SMhQ!tZ%dO2Q!t?&g!t?0t!t?RyO2SMi!t?'yQKNO2SMj!t?+k!t?5j!t?0y!t?R}O2SMl!t?'}QKVO2SMm!t?+n!t?5m!t?0}!t?Q94O2SMo!t?&94QK^O2SMp!t?+q!t?5p!t?/94!t?R8O2SMr!t?'8QKfO2SMs!t?+t!t?5s!t?08!t?R=O2SMu!t?'=QKnO2SMv!t?+w!t?5v!t?0=!t?RAO2SMx!t?'AQKvO2SMy!t?+z!t?5y!t?0A!t?REO2SM{!t?'EQK~O2SM|!t?+}!t?5|!t?0E!t?RIO2SM~!t?'IQL7O2SN0!t?'N1!t?4N0!t?0I!t?Q3jO2SN!#3k&3jQL?O2SN3!t?+4!t?53!t?/3j!uXRPO2SN5!uX'PQLGO2SN6!t?+7!t?56!uX0P!t?RTO2SN8!t?'TQLJO2SN9!t?+:!t?59!t?0T!t?RYO2SN;!t?'YQL!ui$<!t?+=!t?5<!t?0Y!t?RUO2SN>!t?'UQLVO2SN?!t?+@!t?5?!t?0U!t?RZO2SNA!t?'ZQL\O2SNB!t?+C!t?5B!t?0Z!t?Q4yO2SND!t?&4yQLbO2SNE!t?+F!t?5E!t?/4!#8|Q9hO2SNG!uX'hQL!s7$H!t?+I!t?5H!uX0h!t?RmO2SNJ!t?'mQLnO2SNK!t?+L!t?5K!t?0m!t?Q2!{l$M!t?&2JQLtO2SNN!t?+O!t?5N!t?/2J!t?I_QLx!s{$SNP!sy4Lx!#3R/[!sy4:!u:@SO2SNQ!u:'SQL~O2SNR!u:+S!u:5R!u:0S!wlRdO2SNT!wl'dQM5O2SNU!t?+V!t?5U!wl0d!t?RiO2SNW!t?'iQM;O2SNX!t?+Y!t?5X!t?0i!y,RfO!#8[&2fQMAO2SNZ!t<+[!t<5Z!vn0f!t<67qQMEQMZQM!#N^-oQ!#N^%:!s>$!#N^'!s>%p!s>'!#N^'!s>%n!s>'!#N^'!s>%k!s>$!#NY'!s;%g!sS'!#NY'!s>%c!s>'!#NY'!s>%^!s>'!#NY'!s>%\!s>'!#NY'!s>%Z!s>'!#NY'!s>%X!s>'!#NY'!s>%V!s>'!#NY'!s>%U!s>'!#NY'!s>%S!s>'!#NY'!s>$J!t^+!#NY'!s>%Y!s>'!#NY'!s>%!tF+!#NY'!s>%!t-+!#NY'!s>%P!s>'!#NY'!s>%M!s>'!#NY'!s>%J!s>'!#NY'!s>%G!s>'!#NY'!s>%D!s>'!#NY'!s>%A!s>'!#NY'!s>%>!s>$]Q1S!&{\%!#YA&Q;[QK7QK8!#N9,!{7-hQM`!{4+8!64V%N\!#4;%]!{&+MgQ8o!sO%N\!#L8Kk!t+%!sn/j!sn0!#9iIn!sn5m!sn0!#K>Iq!sn5p!sn/!#JmJt!sn5s!sn0!#JDIw!sn5v!sn0!#IsIz!sn5y!sn0!#IJI}!sn5|!sn0!#HyHN1!sn4N0!sn0!#HPHN4!sn53!sn/!#H#IN7!sn56!t^0!#GVHN:!sn59!sn0!#G,HN=!sn5<!sn0!#F\HN@!sn5?!sn0!#F3HNC!sn5B!sn0!#EbHNF!sn5E!sn/!#E9INI!sn5H!t^0!#DhHNL!sn5K!sn0!#D?HNO!sn5N!sn/!#CnINP!sn4Lx!{60!#CcHNS!t^5R!t^0!#C:HNV!sn5U!v>0!#BiHNY!sn5X!sn0!#B@HN[!sn5Z!uN0!#Ar:FQMYQM!#Ar-tQ!#Ar%=!s>$!#Ar'!s>%p!s>'!#Ar'!s>%n!s>'!#Ar'!s>%k!s>$!#Ar'!s;%g!sS'!#Ar'!s>%c!s>'!#Ar'!s>%^!s>'!#Ar'!s>%\!s>'!#Ar'!s>%Z!s>'!#Ar'!s>%X!s>'!#Ar'!s>%V!s>'!#Ar'!s>%U!s>'!#Ar'!s>%S!s>'!#Ar'!s>$J!t^+!#Ar'!s>%Y!s>'!#Ar'!s>%!tF+!#Ar'!s>%!t-+!#Ar'!s>%P!s>'!#Ar'!s>%M!s>'!#Ar'!s>%J!s>'!#Ar'!s>%G!s>'!#Ar'!s>%D!s>'!#Ar'!s>%A!s>$!#AZ$<!;mq%4bQJ=Q;wQK?QK@!#AZ8kQM!#Ih+8t!#AZ%^!#AZ%_!zj+MjQ8t!zj&^!#@jNfO2Q!sn/m!sn0!#@jL!sn3p!sn/!#@jM!sn3s!sn0!#@jL!sn3v!sn0!#@jL!sn3y!sn0!#@jL!sn3|!sn0!#@jL!sn2N0!sn0!#@jL!sn33!sn/!#@jM!sn36!t^0!#@jL!sn39!sn0!#@jL!sn3<!sn0!#@jL!sn3?!sn0!#@jL!sn3B!sn0!#@jL!sn3E!sn/!#@jM!sn3H!t^0!#@jL!sn3K!sn0!#@jL!sn3N!sn/!#@jM!sn2Lx!{60!#@jL!t^3R!t^0!#@jL!sn3U!v>0!#@jL!sn3X!sn0!#@jL!sn3Z!uN0!#@j:GQMXQM!#@j-yQ!#@j%@!s>$!#@j'!s>%p!s>'!#@j'!s>%n!s>'!#@j'!s>%k!s>$!#@j'!s;%g!sS'!#@j'!s>%c!s>'!#@j'!s>%^!s>'!#@j'!s>%\!s>'!#@j'!s>%Z!s>'!#@j'!s>%X!s>'!#@j'!s>%V!s>'!#@j'!s>%U!s>'!#@j'!s>%S!s>'!#@j'!s>$J!t^+!#@j'!s>%Y!s>'!#@j'!s>%!tF+!#@j'!s>%!t-+!#@j'!s>%P!s>'!#@j'!s>%M!s>'!#@j'!s>%J!s>'!#@j'!s>%G!s>'!#@j'!s>%D!s>$!#@R$?!;kV%4bQJ@Q<DQKGQKH!#@R8nQM!#ba%!$#1$!#@R$`!#@R%a!zR+MmQ8y!zR&`!#?bNiO2Q!sn/p!sn/!#?bM!sn3s!sn0!#?bL!sn3v!sn0!#?bL!sn3y!sn0!#?bL!sn3|!sn0!#?bL!sn2N0!sn0!#?bL!sn33!sn/!#?bM!sn36!t^0!#?bL!sn39!sn0!#?bL!sn3<!sn0!#?bL!sn3?!sn0!#?bL!sn3B!sn0!#?bL!sn3E!sn/!#?bM!sn3H!t^0!#?bL!sn3K!sn0!#?bL!sn3N!sn/!#?bM!sn2Lx!{60!#?bL!t^3R!t^0!#?bL!sn3U!v>0!#?bL!sn3X!sn0!#?bL!sn3Z!uN0!#?b:HQMWQM!#?b-}Q!#?b%C!s>$!#?b'!s>%p!s>'!#?b'!s>%n!s>'!#?b'!s>%k!s>$!#?b'!s;%g!sS'!#?b'!s>%c!s>'!#?b'!s>%^!s>'!#?b'!s>%\!s>'!#?b'!s>%Z!s>'!#?b'!s>%X!s>'!#?b'!s>%V!s>'!#?b'!s>%U!s>'!#?b'!s>%S!s>'!#?b'!s>$J!t^+!#?b'!s>%Y!s>'!#?b'!s>%!tF+!#?b'!s>%!t-+!#?b'!s>%P!s>'!#?b'!s>%M!s>'!#?b'!s>%J!s>'!#?b'!s>%G!s>$!#?J$B!;h3%4bQJCQ<`QKOQKP!#?J8qQMl!yi%!$><$!#?J$b!#?J%c!z:+MpQ8}!z:&b!#>ZNlO2Q!sn/s!sn0!#>ZL!sn3v!sn0!#>ZL!sn3y!sn0!#>ZL!sn3|!sn0!#>ZL!sn2N0!sn0!#>ZL!sn33!sn/!#>ZM!sn36!t^0!#>ZL!sn39!sn0!#>ZL!sn3<!sn0!#>ZL!sn3?!sn0!#>ZL!sn3B!sn0!#>ZL!sn3E!sn/!#>ZM!sn3H!t^0!#>ZL!sn3K!sn0!#>ZL!sn3N!sn/!#>ZM!sn2Lx!{60!#>ZL!t^3R!t^0!#>ZL!sn3U!v>0!#>ZL!sn3X!sn0!#>ZL!sn3Z!uN0!#>Z:IQMVQM!#>Z,!2~{$FtQJF!s>$!#>Z&!s>&p!s>'!#>Z&!s>&n!s>'!#>Z&!s>&k!s>$!#>Z&!s;&g!sS'!#>Z&!s>&c!s>'!#>Z&!s>&^!s>'!#>Z&!s>&\!s>'!#>Z&!s>&Z!s>'!#>Z&!s>&X!s>'!#>Z&!s>&V!s>'!#>Z&!s>&U!s>'!#>Z&!s>&S!s>'!#>Z&!s>%J!t^+!#>Z&!s>&Y!s>'!#>Z&!s>&!tF+!#>Z&!s>&!t-+!#>Z&!s>&P!s>'!#>Z&!s>&M!s>'!#>Z&!s>&J!s>$!#>B$E!;c`%4bQJFQ<|QKWQKX!#>B8tQM!#wU%!$T?$!#>B$d!#>B%e!yz+MsQ94!yz&d!#=RNoO2Q!sn/v!sn0!#=RL!sn3y!sn0!#=RL!sn3|!sn0!#=RL!sn2N0!sn0!#=RL!sn33!sn/!#=RM!sn36!t^0!#=RL!sn39!sn0!#=RL!sn3<!sn0!#=RL!sn3?!sn0!#=RL!sn3B!sn0!#=RL!sn3E!sn/!#=RM!sn3H!t^0!#=RL!sn3K!sn0!#=RL!sn3N!sn/!#=RM!sn2Lx!{60!#=RL!t^3R!t^0!#=RL!sn3U!v>0!#=RL!sn3X!sn0!#=RL!sn3Z!uN0!#=R:JQMUQM!#=R-8Q!#=R%I!s>$!#=R'!s>%p!s>'!#=R'!s>%n!s>'!#=R'!s>%k!s>$!#=R'!s;%g!sS'!#=R'!s>%c!s>'!#=R'!s>%^!s>'!#=R'!s>%\!s>'!#=R'!s>%Z!s>'!#=R'!s>%X!s>'!#=R'!s>%V!s>'!#=R'!s>%U!s>'!#=R'!s>%S!s>'!#=R'!s>$J!t^+!#=R'!s>%Y!s>'!#=R'!s>%!tF+!#=R'!s>%!t-+!#=R'!s>%P!s>'!#=R'!s>%M!s>$!#=:$H!;^,%4bQJIQ=IQK_QK`!#=:8wQMr!y9%!$i:$!#=:$!??K%Ng!yb+M!4xp$!yb$f!#<JNrO2Q!sn/y!sn0!#<JL!sn3|!sn0!#<JL!sn2N0!sn0!#<JL!sn33!sn/!#<JM!sn36!t^0!#<JL!sn39!sn0!#<JL!sn3<!sn0!#<JL!sn3?!sn0!#<JL!sn3B!sn0!#<JL!sn3E!sn/!#<JM!sn3H!t^0!#<JL!sn3K!sn0!#<JL!sn3N!sn/!#<JM!sn2Lx!{60!#<JL!t^3R!t^0!#<JL!sn3U!v>0!#<JL!sn3X!sn0!#<JL!sn3Z!uN0!#<J:KQMTQM!#<J-=Q!#<J%L!s>$!#<J'!s>%p!s>'!#<J'!s>%n!s>'!#<J'!s>%k!s>$!#<J'!s;%g!sS'!#<J'!s>%c!s>'!#<J'!s>%^!s>'!#<J'!s>%\!s>'!#<J'!s>%Z!s>'!#<J'!s>%X!s>'!#<J'!s>%V!s>'!#<J'!s>%U!s>'!#<J'!s>%S!s>'!#<J'!s>$J!t^+!#<J'!s>%Y!s>'!#<J'!s>%!tF+!#<J'!s>%!t-+!#<J'!s>%P!s>$!#<2$K!;WJ%4bQJLQ=eQKgQKh!#<28zQMu!xy%!$},$!#<2$h!#<2%i!yJ+MyQ9=!yJ&h!#;BNuO2Q!sn/|!sn0!#;BL!sn2N0!sn0!#;BL!sn33!sn/!#;BM!sn36!t^0!#;BL!sn39!sn0!#;BL!sn3<!sn0!#;BL!sn3?!sn0!#;BL!sn3B!sn0!#;BL!sn3E!sn/!#;BM!sn3H!t^0!#;BL!sn3K!sn0!#;BL!sn3N!sn/!#;BM!sn2Lx!{60!#;BL!t^3R!t^0!#;BL!sn3U!v>0!#;BL!sn3X!sn0!#;BL!sn3Z!uN0!#;B:LQMSQM!#;B-AQ!#;B%O!s>$!#;B'!s>%p!s>'!#;B'!s>%n!s>'!#;B'!s>%k!s>$!#;B'!s;%g!sS'!#;B'!s>%c!s>'!#;B'!s>%^!s>'!#;B'!s>%\!s>'!#;B'!s>%Z!s>'!#;B'!s>%X!s>'!#;B'!s>%V!s>'!#;B'!s>%U!s>'!#;B'!s>%S!s>'!#;B'!s>$J!t^+!#;B'!s>%Y!s>'!#;B'!s>%!tF+!#;B'!s>%!t-%!#;&$N!;O_%4bQJOQ>2QKoQKp!#;&8}QMx!xa%!%7p$!#;&$!%>=$SNk!y2+M|Q9A!y2&j!#::NxO2Q!sn-N0!sn0!#::L!sn33!sn/!#::M!sn36!t^0!#::L!sn39!sn0!#::L!sn3<!sn0!#::L!sn3?!sn0!#::L!sn3B!sn0!#::L!sn3E!sn/!#::M!sn3H!t^0!#::L!sn3K!sn0!#::L!sn3N!sn/!#::M!sn2Lx!{60!#::L!t^3R!t^0!#::L!sn3U!v>0!#::L!sn3X!sn0!#::L!sn3Z!uN0!#:::MQMR!#::0EQ!#::%R!#::0!s>%p!s>'!#::'!s>%n!s>'!#::'!s>%k!s>$!#::'!s;%g!sS'!#::'!s>%c!s>'!#::'!s>%^!s>'!#::'!s>%\!s>'!#::'!s>%Z!s>'!#::'!s>%X!s>'!#::'!s>%V!s>'!#::'!s>%U!s>'!#::'!s>%S!s>'!#::'!s>$J!t^+!#::'!s>%Y!s>'!#::'!s>%!tF%!#9z$Q!;Fl%4bQJRQ>NQKwQKx!#9z7N1QM{!xI%!%IS$!#9z$l!#9z%mO!#92-E!xr&l!#92N{O2Q!sn/3!sn/!#92M!sn36!t^0!#92L!sn39!sn0!#92L!sn3<!sn0!#92L!sn3?!sn0!#92L!sn3B!sn0!#92L!sn3E!sn/!#92M!sn3H!t^0!#92L!sn3K!sn0!#92L!sn3N!sn/!#92M!sn2Lx!{60!#92L!t^3R!t^0!#92L!sn3U!v>0!#92L!sn3X!sn0!#92L!sn3Z!uN0!#92:NQMQ!#920IQ!#92%U!#920!s>%p!s>'!#92'!s>%n!s>'!#92'!s>%k!s>$!#92'!s;%g!sS'!#92'!s>%c!s>'!#92'!s>%^!s>'!#92'!s>%\!s>'!#92'!s>%Z!s>'!#92'!s>%X!s>'!#92'!s>%V!s>'!#92'!s>%U!s>'!#92'!s>%S!s>'!#92'!s>$J!t^+!#92'!s>%Y!s>$!#8r$T!;<q%4bQJUQ>jQL0QL1!#8r84QM~!x1%!%Z-$!#8r$n!#8r%oO!#8&-I!xZ&n!#8&N~O2Q!sn/6!sn/!#8&M!sn39!sn0!#8&L!sn3<!sn0!#8&L!sn3?!sn0!#8&L!sn3B!sn0!#8&L!sn3E!sn/!#8&M!sn3H!t^0!#8&L!sn3K!sn0!#8&L!sn3N!sn/!#8&M!sn2Lx!{60!#8&L!t^3R!t^0!#8&L!sn3U!v>0!#8&L!sn3X!sn0!#8&L!sn3Z!uN0!#8&:OQMP!#8&/!4GN$FtQJX!#8&/!s>&p!s>'!#8&&!s>&n!s>'!#8&&!s>&k!s>$!#8&&!s;&g!sS'!#8&&!s>&c!s>'!#8&&!s>&^!s>'!#8&&!s>&\!s>'!#8&&!s>&Z!s>'!#8&&!s>&X!s>'!#8&&!s>&V!s>'!#8&&!s>&U!s>'!#8&&!s>&S!s>'!#8&&!s>%J!t^%!#7j$W!;1n%4bQJXQ?7QL8QL9!#7j87QN2O!#7j&3j!#7j%!%q?$SNq!xB,6Q3j!xB&p!#6zM!t+$!sn/9!sn0!#6zK!sn4<!sn0!#6zK!sn4?!sn0!#6zK!sn4B!sn0!#6zK!sn4E!sn/!#6zL!sn4H!t^0!#6zK!sn4K!sn0!#6zK!sn4N!sn/!#6zL!sn3Lx!sn/!#6zL!t^4R!t^0!#6zK!sn4U!v>0!#6zK!sn4X!sn0!#6zK!sn4Z!uN0!#6z6!#6q-!4W]$FtQJ[!#6q/!s>&p!s>'!#Gu'P!#6q&[!#6q/!s>&k!s>$!#Gu'P!#6q&[!#6q/!s>&c!s>'!#Gu'P!#6q&[!#6q/!s>&\!s>'!#Gu'P!#6q&[!#6q/!s>&X!s>'!#Gu'P!#6q&[!#6q/!s>&U!s>'!#Gu'P!#6q&[!#6Y&Z!:}Z%4bQJ[Q?SQL@QLA!#6Y8:QN5O!#6Y&9P!#6Y%r!#6Y%s!wy,9Q9P!wy&r!#5iN5O2Q!sn/<!sn0!#5iL!sn3?!sn0!#5iL!sn3B!sn0!#5iL!sn3E!sn/!#5iM!sn3H!t^0!#5iL!sn3K!sn0!#5iL!sn3N!sn/!#5iM!sn2Lx!sn/!#5iM!t^3R!t^0!#5iL!sn3U!v>0!#5iL!sn3X!sn0!#5iL!sn3Z!uN0!#5i5!6{e:QJneQ7qQJoQJq!&E^/?[!1,{-!&Ec0!5ty$FTO5SNt!s@1\Q!0]D$5SNu!s@1!$yx$WO5SNv!s@0!5^c$FYO5SNw!s@0!5Yh$F[O5SNx!s@1!%p2$]O5SNy!s@0!5Or$1B!C'Z$NzO5SN{!sH07BQ4bQ6FO5SN|!sb1=Q4bQ!sZ%}!t>12!t>$mO5SN~!s@1O!s@$oO5SO0!sq-n!sq+O1O!z%%SO3O2SO4O2SO5O2SO6O2SO7O2SO8O2SO9O2SO:O2SO;O2!#:c0T!t3$t!@0-'!#:h/!sC%p!sC0!#:m'!sC%n!sC0!#:r'!sC%k!sC,!#:w'!s@%g!s]0!#:|'!sC%c!sC0!#;%'!sC%^!sC0!#;-'!sC%\!sC0!#;3'!sC%Z!sC0!#;8'!sC%X!sC0!#;='!sC%V!sC0!#;B'!sC%U!sC,!#;/$]!:uE%!{L,Q?sQLHQLI!#;48=QN!$BB%!&2h$7HO2SO!&1O$SO=O!#:D-T!sO%O<!#:DN8O2Q!sn/?!sn0!#:DL!sn3B!sn0!#:DL!sn3E!sn/!#:DM!sn3H!t^0!#:DL!sn3K!sn0!#:DL!sn3N!sn/!#:DM!sn2Lx!sn/!#:DM!t^3R!t^0!#:DL!sn3U!v>0!#:DL!sn3X!sn0!#:DL!sn3Z!uN0!#Y'9NtQ!#I82Y!#5S$QFT!#5N0!s>%p!s>'!#5I'!s>%n!s>'!#5D'!s>%k!s>$!#5?'!s;%g!sS'!#5:'!s>%c!s>'!#55'!s>%^!s>'!#50'!s>%\!s>'!#5''!s>%Z!s>'!#4~'!s>%X!s>'!#4y'!s>%V!s>$!#4W$^!:fM%4bQFTQ@EQLNQLO!#4R8@QN;O!#4R'Y!#4R%>!#4R%?O!#3b-Y!wR&>!#3bN;O2Q!sn/B!sn0!#3bL!sn3E!sn/!#3bM!sn3H!t^0!#3bL!sn3K!sn0!#3bL!sn3N!sn/!#3bM!sn2Lx!sn/!#3bM!t^3R!t^0!#3bL!sn3U!v>0!#3bL!sn3X!sn0!#3bL!sn3Z!uN0!#3b:uQO:!#3b0U!#3b%Ev!#3b0!s>%p!s>'!#3b'!s>%n!s>'!#3b'!s>%k!s>$!#3b'!s;%g!sS'!#3b'!s>%c!s>'!#3b'!s>%^!s>'!#3b'!s>%\!s>'!#3b'!s>%Z!s>'!#3b'!s>%X!s>$!#3J$_!:WN%4bQEvQ@^QLTQLU!#3J8CQN>O!#3J'U!#3J%@!#3J%AO!~Z/U!w:&@!~ZO>O2Q!sn/E!sn/!~ZN!sn3H!t^0!~ZM!sn3K!sn0!~ZM!sn3N!sn/!~ZN!sn2Lx!sn/!~ZN!t^3R!t^0!~ZM!sn3U!v>0!~ZM!sn3X!sn0!~ZM!sn3Z!uN0!~Z;vQO9!~Z1Z!~Z&FW!~Z1!s>%p!s>'!~Z+!s>%n!s>'!~Z+!s>%k!s>$!~Z+!s;%g!sS'!~Z+!s>%c!s>'!~Z+!s>%^!s>'!~Z+!s>%\!s>'!~Z+!s>%Z!s>$!~B%`!:G-%4bQFWQ@yQLZQL[!~B9FQN!$?~%!&T1$!~B%!&T1$SOCO!}R/Z!vz&B!}ROAO2Q!sn/H!sn/!}RN!sn3K!sn0!}RM!sn3N!sn/!}RN!sn2Lx!sn/!}RN!t^3R!t^0!}RM!sn3U!v>0!}RM!sn3X!sn0!}RM!sn3Z!uN0!}R;wQO8!}R04y!}R'Y!}R0!s>&p!s>'!}R'!s>&n!s>'!}R'!s>&k!s>$!}R'!s;&g!sS'!}R'!s>&c!s>'!}R'!s>&^!s>'!}R'!s>&\!s>$!}:%a!:5S%4bQFYQAFQL`QLa!}:9IQNDO!}:'4!%nw%O!A=+$SOE!vb,H!}/$!vb$D!|JODO2Q!sn/K!sn0!|JM!sn3N!sn/!|JN!sn2Lx!sn/!|JN!t^3R!t^0!|JM!sn3U!v>0!|JM!sn3X!sn0!|JM!sn3Z!uN0!|J;xQO7!#:v0h!|J'!#uH1h!|J'!#uH1h!|J'!#uH1h!|J'!#uH-h!|J'!#uH1h!|J'!#uH1h!|J'!#sh'b!9zA%4bQF[QAfQLfQLg!|29LQNGO!|2'9!>0A%OF!|2&G!{B/9h!vJ&F!{BOGO2Q!sn/N!sn/!{BN!sn2Lx!sn/!{BN!t^3R!t^0!{BM!sn3U!v>0!{BM!sn3X!sn0!{BM!sn3Z!uN0!{B;yQO6!{B1m!{B']!{B1m!{B']!{B1m!{B']!{B1m!{B']!{B-m!{B']!{B1m!{B']!{&'c!9fK%4bQF]QB4QLlQLm!{&9OQNJ!{&,!=<x%O!&l{$SOI!z:0m!v2&H!z:OJO2Q!sn-Lx!sn/!z:N!sn2NR!t^0!z:M!sn3U!sn/!z:N!sn3X!sn0!z:M!sn3Z!uN0!z:;{QO5!z:0!5aY$FtQNz!z:0!s>&p!s>'!z:'!s>&n!s>'!z:'!s>&k!s>$!z:'!s;&gQNzg04=eSOJQ!-dB$!#u#$NzQFbQBSQ!A@9%sQE!%a_$Q1!A@A&3]f0!4ug$OKQNzO!A@L%SO!>XW&NzO2SOMQFag04?VSONp!4yA$p+01UO3O6QLrQLs!y79PQNM!{,+2J!{,&O!{,&P!z=/2!{V&OO!z=OMO2Q!sn-NR!sn/!z=N!sn3U!sn/!z=N!sn3X!sn0!z=M!sn3Z!uN0!z=;|QO4!z=0!5i/$FtQ6F!z=0!s>&p!s>'!$D&'!s>%n!s>'!$D&'!s>%kQ6FQOJQJeQ7BQ2?Q4bQ6FQF!2E7~!2E7E7>!A5r/5uO3SO!3{,L!{p%7zQ!8&9$!z<$3!'I%$!/2et!}A+94!}A2OKQ6F!}7'!}4&6FO2QFeQ!}+&94!}+,!'M5j!w;>!'M29!8:L,!w]@!8Ar$!wO+!'M\G!'MV&!@z}'!9:x$3[O2SORO2!'Mf3E!+%9n!vr~!vrC!8;'OOQ!6tX+b!v}XR!v}$]QO!#6/%!'Xp$!vz5!'X4o3]Q7BQ7H!t>&e!$U$;!'86$!xb$S!#95'3!;{\%OT!#95%U!#8E-3[!#5u%T!#8EM!t+$!sn/U!sn/!#8EL!sn4X!sn0!#8EK!sn4Z!uN0!#8E:}QO3!#?\0S!#?\9S!#?\9S!#?\+OJQ!-|p$!$4G&QFjQC3!#?&,!'1@$QOLQOMQFi!#4K&E[!#>Q,|QL}!xM9VQNQ!xB+2S!xB&V!xB&W!#<q/!xk&OV!#<qNQO2Q!sn/X!sn0!#<qL!sn3Z!sn/!wR<~!uS$!#KD-d!wR&Fm!#KD0!s>%p!s>$!#J?$g!8wG%4bQFmQCKQM3QM4!#J?8YQNT!ve+9d!ve&!'0t$SOY!uu/9d!u,&X!uuOTO2Q!sn/Z!sn/!uu;O0QO1!uu1i!uu'o!u]'h!8^q%4bQFoQCbQM9QM:!u]9[QNW!u],!'P_%O!'2=&!tj-i!tj&Z!tj9OJQ!/,m$!$;j&QFsQCy!{<-^!{<0r!{<+^!{<,M?QM@O:!$@f<oeQ7q!/0T&JpQ7!AS-+fyQ2KO2SO[!AS',SO\Q1R!sJ0MO2SO]Q1GQFhO1SO^O3SO_!sL3VO2SO`Q1G!B,C$OaO3SOb!sL3XO2SOc!6D7%Fl!5@^'lO2SOd!5A8+O1SOeO3SOf!sh3[O2SOg!sh,!5A<%!s\+hO3SOi!s\3^O2SOj!u:$qO1SOkO3SOl!sL3aO2SOm!sL$_O1SOnO3SOo!sL3dO2SOp!tP-_!tP1qO3SOr!s\3gO2SOsQ1GQOdO1SOtO3SOu!sL3iO2SOv!t&%!v8%n!s{%wO3SOx!sU3!vU$y!tY-h!tY1zO3SO{!sY0IO2SO|QB!x4$}O2SO~O2SP0O2SP1O2SP2O2SP3O2SP4O2SP5O2SP6O2SP7O2g04A8SP8Q1=Q!yM$!5Dk'4!5W,/P9g04AVSP:QEp!-tp&1!y}+fuQ2KO!BQL$=!z;,2SP;O6QO\Q!AX~+1S!AX}0!zh,pB012MQP;Q1@fz!t3$f0O6i2X1!#=w$X!~]$_QP7Q!u$&]!u$&P9Q!th&!-j`$1QO^fuQ2M!tb+O^O2SP<O6QO_!t\&O^!tV/O^!tP,<!tP&M!tP%!tK-bQP6!tK'`!tK4V!tK'afuQ2V!tK,aO2SP=O6QOb!tK'a!tK0a!tK,=!tK&V!tK4fQP5!tK'c!tK4X!tK'efuQ2X!tK,eO2SP>O6QOf!tK'e!tK0e!tK,>!tK&X!tK4iQP4!tK'g!tK4[!tK'hfuQ2[!tK,hO2SP?O6QOi!tK'h!tK0h!tK,?!tK&[!tK4lQP3!tK'j!tK4^!tK'kfuQ2^!tK,kO2SP@O6QOl!tK'k!tK0k!tK,@!tK&^!tK4oQP2!tK'm!tK4a!tK'nfuQ2a!tK,nO2SPAO6QOo!tK'n!tK0n!tK,A!tK&a!tK4rQP1!tK'p!tK4d!tK'qfuQ2d!tK,qO2SPBO6QOr!tK'q!tK0q!tK,B!tK&d!tK4uQP0!tK's!tK4g!tK'tfuQ2g!tK,tO2SPCO6QOu!tK't!tK0t!tK,C!tK&g!tK4xQO~!tK'v!tK4i!tK'wfuQ2i!tK,wO2SPDO6QOx!tK'w!tK0w!tK,D!tK&i!tK4{QO}!tK'y!tK4l!tK'zfuQ2l!tK,zO2SPEO6QO{!tK'z!tK0z!tK,E!tK&l!tK0!tB&|!tB4!%<N$1QB^fuQ2I!tB+B^O2SPFO6QO}!tB&B!#5//B!#5/,F!tB&I!tB/!#?P9!#?I$e!/Hx$fsf1g04B`f1Q2mQ2mQ5{f0O5O2i2Y2Hr!t/$Y!s+$0!sr5i2Z4HAF!6la$Zi2[4HDI!s4%[i2\4HAF!#XL$\i2]4HDI!s4%]!sV%!sN%!sF%!s>~!s>~!s>~!s>+i2^3HB!vW%^i2_3HB!w$%_i2`3Hms!s3$`!s+$!8gt$`i2a4__rc!s4$!Be@$`i2b4Hinv!s4$!B59%n211100001012!s/$0!+&@$Vi2c3Hf!xl%c!sSEd2H!D\:$d!sRC!s+$2!sL'0!sL-123000i2e1e!u-$ei2f5Hacc!uW%fi2g4Hac!uK%gi2h4Hsok!s4$hi2i3Hfb!s3$ii2j3Hv!s3%ji2k5Hpin!sk%ki2l4Hsc!vl%li2m4Hsc!vm%mi2n2M!s2%ni2o3A0!sM%oi2p3U!#Xe%pi2q3U2!|p%qi2r3U2!B/4$ri2s3U2!+&y$si2t3U2!5:@$ti2u3U2!B`o$ui2v3U2!t%%vi2w3U2!tC%wi2x3U1!Ba}$xi2y3U1!#Y|$yi2z2U!s?%zi2{2U!s>%{i2|2U!sq%|i2}3US!s?%}i2~3G2'!s3$~i303G1!s3$30i312G2pB0131i322G1!s2$!wY,0!x#5212Si332SB!sj$3i343_H3!s_$4i353SST!s3$5!xG7!yA0363_H!tM%6!sSE73_H!tn%7!sSE83_H!s3$38!sSE92_H!sR$9!sRE:3SSS!sS$:!sSE;3RTC!sS$;!sS?!}c%!v^%<2A6!s2$<!wK?!|L'!vV-!sL?7!sLH!vHD!vBK=2A!wo%=!sRE>2A!wn%>!v@Ci3?3HHI!z4$?i3@3Hfl!s3$@i3A3HKF!s3$Ai3B3HIN!sz$Bi3C4HOU!zO%C!u|Ci3D5Hstrm!sU$D!u3EE3HPB!sS$E!sSEF3HHD!sS$F!sSEG3HP!w6%G!sSEH2HW!sR$H!sREI2H!z}%I!sREJ3Hsp!sS$J!wcEK3_H7!sS$Ki3L4HGR!ve%Li3M2MF!s2$M!tBEN3_H!{g%N!sSEO3_H5!sS$O!sSEP3_H4!sS$P!sSC!y?C!sl$4!sLH!}WDi3Q2Zs!sR$Q!sxH!#5TC!sL$!~'f!#4E-R2MP!s2$R!w/ES2M!yy%S!tRH6!sLH!ul~!ul1!u:%T3Hsc!sS$T!sS'1!{a<U4El!BCZ$3Ui3V3Eh!s3%!y^Di3W3Ew!sS%W!sSEX3HRZ!sS$X!sSEY2H!#4I$Y!u7+0!u7;Z3HA!#6=$Zi3[3HD!#6d$[i3\2P!#7q$\i3]2P!#=C$]i3^3P1!s?%^i3_3P1!tF$3_i3`4reg!uI%`o").
Qed.

End Walk.
End FXG.
