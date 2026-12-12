(*               (            helper;             brief,            MINE): D17b/DUAU/Tr2/D6A/DRlA6a_1.v, the AU port
   of the 11-15 Both text D17b/Both/D6A/DRlA6a_1.v (             , unreplayed, five-pattern guard OK, md5
   d4448c0faf898074280735138330258a) by the Both route: port_r4 +             (           = r16 byte-identical),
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
   the Ltac pro_fin itself kept). Closed types kernel-compared against the pre-speed text (src/Kc_DF_DRlA6a_1.v;
                      carry rule). *)
(* RETARGET     (                               ,                         ): R1 x1 R2 x1 R3 x1 R4 x1 R5 x1 R6 x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*                           (Both/ layer, deflate half;                                         section 3):
   deflate_rle on the patched checksum_fuzzer_dsl BOTH image (ASan + UBSan; AddrAU.f_deflate_rle, 4144
   bytes; listing                                                    l.105903-      ), the kit and the prologue.
   Made by                                           from the ASan text D6A/DRlA6a_1.v (                's           
   over        's DSlA6a_1,          's zlib 1.4 edits), editing only what the both listing changes:
   - the frame is 208 bytes (ASan 256): the 13 saved registers at SP + 104 .. SP + 200 (ra at SP + 200, s0 at
     SP + 192, .., s11 at SP + 104) and 12 spill slots below them (SPLL), all stored by the prologue and none
     stored again;
   - the stack window K = 208 + TFB_FRAME6a (both TreesApiF6a: 128 + 4608): 4944, from the names;
   - the shadow base is s2; the loop head is f + 0xf4; its registers are HREGSL below (s0 .. s8, s11 and t1 / t2 /
     t3: the live-in of the head by b4_livein2 50680277,                                           );
   - the both code CALLS flush_pending (three sites) where the ASan code inlined it (_tr_flush_bits and
     __asan_memcpy): the ASan inline copy's store tower is gone; the stops are the both code's block heads;
   - UBSan's checks go to the one trap at f + 0xd8c and none is taken; the prologue's is S & 7 (f + 0x44);
   - the image: the .got slot AddrAU.a___asan_memcpy_2 holds the shadow variable's address (AddrAU.d___asan_shadow_memory_dynamic_address);
     DKF's image ranges in the AU kit's names (AddrAU.img_lo .. AddrAU.img_hi and its shadow, DeflKitF6a.dkf_imgsh). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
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
Ltac2 kr_t_DRlA6a_1 () := KReplay.lz_vm "#%>4C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC<!spZ4D17b4DUAU3Tr23D6A9DeflKit6a7DI_initC=!t'l8DRlA6a_13FXG<DRLE_FRAME6a!t3{9!t3&6a!vBx2DI!s~n:!s~&A6a6dka_af!t'y4AF6a!|m83and00!zW_7BitsLib2BR!u3n6Segs6a8s6a_segs!x;yFdC56Stdlib6ZArith6BinInt1Z3mulC:!#3}ZZlibSpec6zmodel<DeflateState>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#9:>0!w^~_!yf$!t-x<ds_hash!t1$!#=?9x!#=Y39Datatypes6option00I!#3qZ4LibA5ExecF7mstepsF!#>Wgmkst!#4gt7s6a_rom!#6X^6MemRel9!s7$_outK!v|;4list02!wD<4prod00K!sFA1!#5c<sub!tKB1C>!vbl!#=g/4Walk5FRMSL!t1~lk4SPL!t0~alk6HREGSL!wl=bool!#<{`9!#DT$Tac6reg_inK!t;A2!#>8f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#5pk9TreeM!s0$tree_len!t{i9dsl_pendA!#3>e6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#En7no!#5E<!#9C&2!vDf5cell!x+i8p!#AQ%!u/<3nat!#PT3!sE21!zel6ZIface7arr_len!s~xge!~Vi6p!#C}$!srjhea!{_aZ!#4>&z!#4>q6p_strm!tkh9zsl_inpu!#@On<DeflBlkApi6a:zsl_outA!#SUy6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!#Cq;2le!#D5<p!#52-!#LK5!#Dp=ad!#Sr<2lt!{vh6zp_out!t6<6of_natC!#9N;length!#MXx:cs_out_!#R;{<cs_avail!#Bkc!vn'5zp_in!t|y8cs!#4is!{R,5dsh_K!t%x9dsh_flush!#a?}hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!#3d%s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#FFd!|-'8z!#G<&!vqm8RtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!#LK75proj1!wIr9shbase_ok!wOq6uar_on!}1]Lib4Step8rw!{7%!|<w8A_UARGOTI!tv_5!ss$4cell00K!spk!#xiA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#8G$!t,o!|5%E1<!|6&!#UNc!#V?%!xR$!~&r7A_SHGOT!s}wVAR!#8KrSHBI!#gD@!#koe3rdn!#[XC1!$/F:?!s<26BvBase=!}2$le_byte!#4Gn7TrApi6a6ubt_S8!#FcxUBT_!#Ml<6modulo!w@e9u64_range!#4w@;bv_unsigned!ugx8apart_ijC4!uj&9micromega;ZifyClasses;rew_iff_rev!#<o2Peano2lt!siB5mkrelI!#`8?0!wA34Znat5Nat2Z6inj_lt!$2O72eq!#S04!sb-9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!x{;>pow_po!t#'!#wh7!$47$0!sj<:pow!sf9!v7,:comparison!sp>7!sL%eI!uV5:ZM!wV,!s\$!yT$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#5b<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#tKA1!sxA=!sx0C!xo<4fin!#g3_:FillWinMem5apar!#\/,5Lists7ListDef3nth!#QY_@!#bB,_free:zr_!#S_%!#6Px!#s&$_i!#^R;3fst!uJq3ZRF!t==s!y,/!v}16Forall02I!#C<^!#{h$8sideco!$:[b!st+c_deno!#_]_!#}R+3mkE!v@=app!t5i6NoVa!#G&`!ss,2F!$$Gi3F0'K!xOo1K!$Lb?5Instr;branch_!sX$2!tN_!$H7,4expr0;!stp!tjq1!w0p3!stf6!#5E$!thr5C!vTi2ed!#?n?2!#?PE8!sJF5!#=LH3!#>>D4!sIE!u'G3!sJF6!t9E3!$>98or!$4ej=symex_read_le!#_d78eq_ind_r!w&I!#u&<9mod_small!#JkA9and_morph!sOB6eq_if!$/888!#L?$f!t;C6mkapp2!sLB3in!#M\68ZifyInst7Inj_Z_Z!#M=Dapp!xfE7!#TFRbytes_le_to_Z!#>OB1!#=Ye9scs!#=Zn=!tj%_of_rev!#On73and01C3!#SZ$7tactics<f_equal_help!#8;o3!uPi7pins_okI!tjo0!#7Gjvv!u\i8vb_go!#AUk8f!sup7rg!su$I!#<_l!#G-f7flat_ok!sqf6sok_ok!#3>J>Riscv!sE+8store!tXb!w5,>!#9L$!s{'!#:c2!#\B%e!#[XEe!#6OA7!#]Q%!#?L?3!#a&<to_na!#4qi8!y{&!zr]!$Sz,6acc_in!sqg<rng_acc_litZ!$N0~k3FRf!t/~!t/$i!ws_7!ws%F7accs!{Ub!sr'8run_accs!$k%z5drlCA!zbi;entry_state!usg<!~H$F!#]6%!#4ud9sym!tl%!$rzA3!#>%o8!stp:!#9]fs!wp$!#|E]!sr51I!wgp!#;Hf3run!$f>=N00!#pR@5bv_eq!#<yfregs!#<yj_reg!#@Hjchang!$VU`!st-sr_pi!$Y4`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#LJd!vF+_log!#yL[7CatExec6w!#|a$!#@X:4lxor!$J,<div!#=/~k:DI_st_topS!uadD!$J5$_!$#R0!u4~k>AF_!v~%!u8$!#y|9x!#S?a!$-~$@!s7$_out!tA&!szf>!sz,!#X@$!u666!#Ze$!#\?75Fals!#7wb!tY%:in_frang!uOh;sub!su+!xp~k<cell_wo_offS!u/_<BuildTreeLibB!s|%rite_same_!$Rk=4andb!}w=leb!#oI<orb!v<~lkC!u>3eqS!%2o{mod8!wM%!#bl:tra!#:ag6s!$e#c!#<I+:!$r_$_sub".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the stack window below the entry sp: the 208-byte frame (both listing l.105904, add sp,sp,-208) and, below it,
   the deepest callee's window, written from the laid names (          's ruling                                  ):
   the callees are _tr_flush_block (Both/D6A/TreesApiF6a.TFB_FRAME6a = 128 + BT_FRAME6a = 4736), fill_window
   (Both/D6A/CalleeFw6a.FW_STK = 4608) and flush_pending (its frame 112 + __asan_memcpy's 4096 = 4208, FlushPendF6a's
   HK96), so the deepest is _tr_flush_block: 208 + 4736 = 4944, computed from the names at each build *)
Definition DRLE_FR6a : Z := 208.
Definition DRLE_FRAME6a : Z :=
  Eval vm_compute in (DRLE_FR6a + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a).

(* stops (both): the loop head, the fill's return, the scan's dispatch, the scan loop's head, the no-run test, the
   run's tally and its splits as the ASan text's (f + 0x4e8: a0 = the length code; f + 0x524: after the length tree
   count, a0 = &_dist_code; f + 0x570: after the distance tree count: a store at a symbolic offset from S and a
   later fixed-offset access of S never share a run,        's lesson (1)), the run's
   join, the literal and its splits, the loop's flush and its two call returns (_tr_flush_block, flush_pending);
   need_more, the break, the other flush, the FINISH flush's two call returns, the other flush's two call returns,
   block_done and the epilogue; and the callees *)
Definition drlCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xf4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x164)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x220));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x3a0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x3b4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x4e8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x524));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x570)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5d8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5fc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x76c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x778)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x7c4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x848)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x878));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xaf0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xaf8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xb74)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xc10));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xc40)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xce8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd18)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd4c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd50));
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
Local Abbreviation K := DRLE_FRAME6a.
Local Abbreviation FR := DRLE_FR6a.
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
    symexF s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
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
    symexF_open s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, DRLE_FRAME6a in H.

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
  unfold DRLE_FR6a, DRLE_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DRLE_FR6a; lia | lia]|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DRLE_FR6a; lia)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, DRLE_FRAME6a in *;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in G1, G2;
  pose proof HSPL as (L64 & L56 & L32 & L88 & L96 & L40 & L48 & L16 & L8 & L24 & L80 & L72);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in L64, L56, L32, L88, L96, L40, L48, L16, L8, L24, L80, L72;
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
(* both: the 208-byte frame, ra .. s11 at SP + 200 .. SP + 104 (listing l.105905-      ) *)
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

(* both: the 12 spill slots in the prologue's store order (deflate_rle+0x40 .. deflate_rle+0xf0): flush (SP + 64), &block_start (56),
   the 32-bit mask (32), &dyn_ltree (88) and its complement (96; `not` = Z.lxor x (-1)), &dyn_dtree (40) and its
   complement (48), the shadow-check bounds of lookahead / match_length / strstart (16, 8, 24: k mod 8 + 3),
   &sym_end (80) and match_length's shadow byte (72) *)
Definition SPLL (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 64) 8 flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 56) 8 (S + 152)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 32) 8 4294967295 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 88) 8 (S + 212)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 96) 8 (Z.lxor (S + 212) (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 40) 8 (S + 2504)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 48) 8 (Z.lxor (S + 2504) (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 16) 8 7
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 8) 8 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 24) 8 7
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 80) 8 (S + 5904)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 72) 8 ((S + 160) / 2 ^ 3 + 2147450880).

(* both: the registers at the loop head (f + 0xf4): s0 = S, s1 = &strstart, s11 = strstart's shadow byte, s2 = the
   shadow base, s3 = &window, s4 = lookahead's shadow byte, s5 = &match_length, s6 = &lookahead, s7 = &sym_next,
   s8 = &sym_buf, t1 = -1, t2 = &sym_end, t3 = match_length's shadow byte (b4_livein2's live-in at f + 0xf4) *)
Definition HREGSL (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 96)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 160) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5900) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5888) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5904)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 160) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.

(* both: back from fill_window (f + 0x114): the callee-saved registers, s9 = the window field's shadow address
   without the base (set at f + 0xf8), and sp *)
Definition FRETR (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 96)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 160) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5900) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5888) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 96) / 2 ^ 3)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.
(* at the fill_window call (ra = f + 0x114) *)
Definition FREGSR (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) /\ FRETR R.
(* the tail and the dispatch: FRETR and t1 / t2 / t3 (put back after the fill at f + 0x134 .. 0x14c; kept on the
   head's path) *)
Definition TREGSR (R : bvmap 5 word) : Prop :=
  FRETR R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5904) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 160) / 2 ^ 3 + 2147450880).
(* the scan's dispatch and the literal: TREGSR, a2 = lookahead *)
Definition SREGSR (R : bvmap 5 word) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  TREGSR R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X).
(* gp / tp, which deflate_rle never writes, across a block *)
Definition K34 (regs R : bvmap 5 word) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
(* both: the scan loop's head (f + 0x220) at turn j: a0 = window + strstart, a3 = prev = window[strstart - 1],
   a4 = strend = window + strstart + 258, a5 = 8 j *)
Definition LREGSR (R : bvmap 5 word) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (j : Z) : Prop :=
  SREGSR R X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X - 1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (8 * j).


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

(** * The prologue: entry -> +0xf4 (the loop head).  both: one branch (S & 7 at +0x44, to the trap at +0xd8c, not
    taken), two image reads (the shadow-base .got slot, then the shadow base) *)
Lemma pro_blkL : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xf4)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI M M ds /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 208, 208)] mem M /\ FRMSL M regs /\ SPLL M /\ HREGSL R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [2; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18; 19; 20; 21; 22; 23; 24; 27;
                                  28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_1 ()) [] "#D#ap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3O2g006mS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gp,5flush!sl12!sl-!ue,J!si-J!si/2sp!sf13!sf-3O1!s^-!s7%!sc$S1KO2p,2raO3g0087p,3ROMp,3memp,1Sp,1pp,2zpp,2ds!tx'!sX$!tB$g009TS1Lg00;9S1Mp,2HHO<g00<[S1N!suC2spQ1LQ1!sI+!s+%2dsO<S1Og00>3!taS!sw'2HA!tW$?PS1P!tKFO8S1Qf1Q!tE$@kS1Rg00AFg00BMS1S!wO'!s%21!s/-!s%5!sA+!x,&TO1S1UO1S1VO1!s$/S1W!s71!s;%X!tD:!s{%WO1S1Y!s\5Z!tz=!sT6[g00Ch!v?=O6S1\!wE1g00E@S1]g00E]S1^!wx%1!tE$7O1O2S1_!x:/;S1`Q!vn$GB!y%Xg00HZS1a!t7&g00J:S1b!s5,KXS1c!s5,M6S1d!s5&O?S1eQ1RQ1?g00NTS1fg00O2S1g!u-+!s0'O3S1h!sR%Q!sM$PRS1i!sM+i!sM-j!sJ%Q!ut-^!sE-kO2S1lO2S1mO2S1ng00R5S1oQ1>!s%$o!#4;$ROS1pQ!#5;%8!wW%qO1S1rpB1000S1sQ1s!vZ%S1S1tQ1Sp,3RNGg00T?S1up,2fxf:!~L$<!xg-1!s+'1!s54!s857O1S1vO1S1wO1S1x!y2'y!s,%z!yL3!s=%{Q1EO3S1|!wk+UFS1}O5Q!te'1!te42!tM7!t-:~!t-%20f0Q1}O5S21O4!wd$!#3_Lf0f0!w]%<S22!sc$!~kAf0O8S23!w9%V`S24g00WmS25g00XMS26!xd$fO2S27g00XmS28!s9%g00YMS29!st&B!}44TO1S2:O1S2;!uX$2<O1S2=O1S2>O2S2?Q2>O4g00YjS2@Q27!yb$2A!u^%f0O3S2B!th%ZJS2Cf0f:O2!s7%[mS2Df0O1!s5%]OS2Ef1O1!ys$5O1S2F!{h%_3S2Gg00_SS2Hf0Q25Q2F!#8{&J!w9&I!s=1B!u2&!sE'K!sE4!x7%!#5=$2LO1S2M!sR&N!sR48O1S2O!sE&P!sE4vO1S2Q!sE&R!sE1D!s=&S!s=1I!s=&T!ss4UO1!sB$!s?32:!s?:12Q!u6%!s`;11!sG&V!sG;9O1S2W!t+;!uV%XO1S2Y!u,&Z!sM4wO1S2[!sE&\!sl7CO1S2]O1S2^!sM&_!w[7!sM$`O1S2a!sM&b!st7HO1S2cO1S2d!sM&e!st7!sM$fO1S2g!sM&h!st7UO1S2iO1S2j!sM&k!vd7!{p$lO1S2m!sM&n!wT7!st$o!w3&S2pQ2@Q2FO1O3!s$KS2qO2g00``S2rO3S2s!#A^,f1O2S2tQ1@f<f1O2O3!#6y$i201rpB1120O2!s$/i211MpB0121O2i221R!s3$2O2f0Q1`Q1nQ1RQ1eQ1mQ!#8?/!#7q%Q!#7l,!#6$'>Q!#6E&Q1}O5Q!#5A&!#4b$23!s+$B!s+$Cf0f>!~U$Q!~P+Q!~K&2FQ!uS+!uJ%@!uJ/!uE7!u@'!u;/!u2%RQ1hQ1l!u;MB!u;QB!u;LD!u;W!u2%RQ1jQ1k!u;MF!u;QF!u;LH!u;WjQ1kg00a@Q1SQ1XQ1ZQ1[Q!#Bo2Q!#BN/f=O<!#8T$bK!s]/!#;u3dsO8S2u!sR%c\!v&%!sI+2dsO4S2v!sE%dlS2w!#@y'Rg00fI!sW/p!sW+x!u|$4!ts-3memO3S2y!s_%gXS2z!t8,g00hbO3S2{!s_$z!#?4'j0S2|p,1pO1Q1_O3S2}!#Al$kCS2~!vz$r!#;a'1g00k\S30Q1qO1S31O3O1Q!sM21O1Q!s@%!~B'31x!wQ$3S32O2S33O2S34O2S35O2S36O2S37O2S38!xV&uQ38!ycMK!ycQK!ycLM!ycV!u2&RQ2vQ37!u;MO!u;QO!u;LQ!u;W!u2%RQ!zL,36!uBMS!uBQS!uBLU!uBW!u90RQ2xQ35!uBMW!uBQW!uBLY!uBW!u2%RQ2yQ34!u;M[!u;Q[!u;L]!u;W!u2%RQ2{Q33!u;M_!u;Q_!u;La!u;W!u2%RQ2}Q32!u;Mc!u;Qc!u;Le!u;W}Q32fVQ1e!#9&$l>S39!#9f'g00mGS3:!#8k&!#]i$g00nUS3;g00o4S3<!s8$oSS3=Q1fQ!#V<'O2g010kS3>!s=2O7S3?Q1RQ!t8012CS3@!t8'JQ3;!s%$<O1O1S3AQ!t+&!#W3&O2Q!t#&b!t#0B!t#53OS3C!t#-!sr+c!sr4c!sr0D!v2$14[!st/5lS3E!st%!#R7%1SQ!#XT+6S3F!s]%78!#=N,2zp!sK-4S3G!sK%8G!sH93S3H!sH%9j!#ZiW!sr-<S3Ig01;F!s7$!wP,!vY,!uo,!s]-5S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3P!{ZMh!{ZQh!{ZLj!{ZV3?Q3P!y=$BQ3O!u;Ml!u;Ql!u;Ln!u;W!u2%RQ3DQ3N!u;Mp!u;Qp!u;Lr!u;W!u2%RQ3FQ3M!u;Mt!u;Qt!u;Lv!u;W!u2%RQ3GQ3L!u;Mx!u;Qx!u;Lz!u;W!u2%RQ3HQ3K!u;M|!u;Q|!u;L~!u;W!u2%RQ3IQ3J!u;Lp+01A!u>P!sX$!uAKp+01C!uDWI!#8O$<_S3Q!tj%!t7$!#8]-!tH&4g01>=!#8j?!#8#,8!#8v-O3S3R!sk$!#Ow%Q!#e/'LO2S3SQ1LO3S3TQ!#Nw$UO2S3VO2S3W!w&SE!w&TE!w&OG!w&S!sP%f0Q!v}-3W!w$53V!u`SI!u`TI!u`OK!u`[!uO51RQ3RQ3U!uXSM!uXTM!uXOO!x:]!uD$1RQ!zp$!uMSQ!uMTQ!uMOS!uM]!uD&g01?Vp!#}A[HO<!ut$Rg01A8S3XQ1L!$$c$2Q3X!$#Q%1ATS3YQ1J!#h]&1Q2V!#HU$ZO1S3[O2S3\O2S3]O2S3^!sx%Q3Xg01B1S3_p,1SO2S3`!s:&OS3a!#GM$!#qb4!s+'2fO1S3b!#tL33cO2Q!t<%dO2S3e!u6+BlS3fQ3_Q!#Kf&!u:$Q3a!s7+Q1]!u<$!#ym'2S3g!su&O2S3h!u0+!sm$@!sm3!#KT&!s[0i!s[1C!s[3C!tJ1i!tJ-j!sm-k!sm0!#_f&!sm+!#_w-!s[,l!tJ1E!tJ3E!#Ng,!w$$2oO1S3m!vh%n!sp-o!sp/g01CHS3!yZ%!sv/!s8'Q3ag01DTS3qg01E4S3rQ1fg01ET!#9N,!uZ$sO1S3tg01G5!sA3uO2S3v!tQ+w!tN/HXS3x!tN-f!tN$!s8'!#No$g01Ic!s{3yO2S3z!s{+{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43!}h%3^Q43!~{PV!~{TV!~{OX!#>bV!u;%RQ3eQ42!uDPZ!uDTZ!uDO\!uDW!u;%RQ3hQ41!uDP^!uDT^!uDO`!uDW!u;%RQ3iQ40!uDPb!uDTb!uDOd!uDW!u;%RQ3kQ3~!uDPf!uDTf!uDOh!uDW!u;%RQ3lQ3}!uDPj!uDTj!uDOl!uDW!u;%RQ3oQ3|!uDPn!uDTn!uDN20!uDW!u;%RQ3wQ3{!uDO22!uDS22!uDO4!uDWwQ3{g01KB!#C<c!#>4$1M!#=6$1MQ1LO2O2g01L]!t'i!$Fa'2S44Q3X!s6'Q1B!$GG$45O2S46!tC$N<p!$Cy^!tC%g01OYQ3S!#EV+Q!#EQ-2fO1O1S47O2S48O2S49!tJ$Q3!tJcg01RVS4:Q!#R@$2S4;Q1RQ4:!#{q$1SnS4<O2S4=!s=%!#E'+3gO2S4>!s='!#DS-S4?!s='!#D5&3jO2S4@!s=&!#C]/S4A!sT'!#C?%g01U8S4BO2S4C!s?$!#B`+uO2S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4J!{3%4;Q4!#LeO2:!|FT:!|FO<!|FV!u;&RQ4=Q4I!uDP>!uDT>!uDO!$1`V!u;&RQ4>Q4H!uDPB!uDTB!uDO!$1iV!u;&RQ4?Q4G!uDPF!uDTF!uDO!$1rV!u;&RQ4@Q4F!uDPJ!uDTJ!uDOL!uDW!u;%RQ4AQ4E!uDPN!uDTN!uDOP!uDW!u;%RQ4CQ4D!uDPR!uDTR!uDOT!uDWCQ4Dp+02MQ1Q!#9z$VFS4K!tu%!tB$g01WdS4L!uI%!#:z%Q4<O4S4M!v#$!sA,!#:1/4S4N!sF4@!sF0O!sF4!#:C,4S4P!sF3!#:L-4S4Q!sf4!#Vn&4BO4S4R!wT$fQ1fQ3X!#:Y+f!#VO'f2f1O2S4SQ3v!#U;%_f!#@P$Y!#{s+f4f3O4!vw%S4T!w$+000i244len'!w6$4i252P!s2%5!vY%ZK!u3-!#i=&MO2S4UQ29!#>A$O2!xv$g01[b!w?-!u/-x!u/24SQ3zO2Q!tZ1!tR%!tL/]ES4V!wa6!z%$!s@+!$;q/!s@0!#>'/3!v=%Q3yO2!sI-!#X`+y!z;'!z51S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]!|SPW!|STW!|SO!$4oV!|=-4]!v^$MQ4\!uLP[!uLT[!uLO!$5$V!u;&RQ4NQ4[!uDP_!uDT_!uDO!$51V!u;&RQ4OQ4Z!uDPc!uDTc!uDO!$5:V!u;&RQ4PQ4Y!uDPg!uDTg!uDOi!uDW!u;%RQ4QQ4X!uDPk!uDTk!uDOm!uDW!u;%RQ4RQ4W!uDPo!uDTo!uDN31!uDWRQ4Wg01^`g01_;!#:k'O2S4^!#9[$`T!s<-!s9%ai!s9+g01c4Q25g01dQS4_g01e[g01feQ1<g01gKO2O1Q2@Q4_O1O3!#;Q&h!$QN%O1g01j?!s3'!tw%fIO3Q4^g01k^!#=<+0O3!sb%m?S4`!tP/nG!$<k&!s%/AO1S4aO1S4bO1S4cO1S4dO1S4eO1S4fg01o^S4gO5S4hQ!sw-Q4gQ4fg0215O5S4i!#RB%hQ4i!x]O35!x]S35!x]O7!x]WhQ4if1!sq$pg022HS4j!$Rv$4kO1S4lg022hS4m!v+,1GQ3aQ3_!#vJ9!s242=!#vQ2!s$,S4nO2S4oO1Q4fO4g023nS4pQ4kg024PS4qQ4f!t71!$v14!$m=12Q2l!t65r!s95s!v5$3!uu%4lQ!u[84sO2S4t!to&Q!tj$Q!te6!s%G1!s%?3Z!tp3!tt%u!s=7!sI1v!u?%g025M!#\x&g026gp!#_z^!$~b%fg028BS4wp,1SQ2OO2S4xQ3_!t>$8bS4y!z>&9Q1KO2S4z!zi%!#vV%29nS4{Q1<Q4zO2S4|!#HE$4|!#_L,;O1S4}O2S4~O2O2Q!sy+!$t[$5Q2O!%#|+2O!%$\%S50!t8-Q!t3%50O2S5!#wg%51Q!sx3;!sx'Q!sx-Q!sx+2!sx62O2S53!sx&3!sx4<!sx'Y!sx-Y!sx+4!sx64O2S55!sx&5!sx4=!sx'[!sx-[!sx+6!sx66O2S57!sx&7!sx4>!sx'^!sx-^!sx+8!sx68O2S59!sx&9!sx4?!sx'a!sx-a!sx+:!sx6:O2S5;!sx&;!sx4@!sx'd!sx-d!sx+<!sx6<O2S5=!sx&=!sx4A!sx'g!sx-g!sx+>!sx6>O2S5?!sx&?!sx4B!sx'j!sx-j!sx+@!sx6@O2S5A!sx&A!sx4C!$o$,VO1S5B!t$,5B!t$+C!t$6CO2S5D!t$&D!t$4D!t$,2;O1S5E!t$-E!t$+F!t$6FO2S5G!t$&G!t$4E!u|'m!u|-m!sx+H!sx6HO2S5I!sx&I!sx&g02:X!#4Q]Q3<!$Sg&g02<6S5Jg02<aS5K!sA-!#U=&!$UR&O2S5Lg02=9S5Mg02=^S5NQ1fQ5KQ3qQ3fg02>=S5O!sj$_g02>_S5PQ1fQ3_O2S5Q!t$'!sx'Q!sD%!t--RO<g02?9Q3sO1S5S!v'&3tO2S5Tg02?^!#6L+5UQ3`!sH&2O!#UG$3_Q4xO2!#UD-S5Vg02@OS5WQ1JQ3[O2S5X!uR'JO2S5Y!t6'[!uk+3\!sl'S5Z!s/'[!sN&!s\%\g02A7S5]g02ASS5^!t,%f1O3pB0000i262HapB0126S5_Q5\Q5]!t9'\!tt-!sF$`Q!to%47O2S5aQ!td+47!td+48!td,b!s/'c!t#&!tO%47!tO,!tI'd!tI0!sk,!tI'e!tI'}O2S5f!tI-}!tI,~!tI,g!s/'h!tI1}!tI5i!tI1~!tI3jf1Q5Pg02B7g02B]!v}'O2Q5YeS5kO1S5lQ5gf4Q!s3%mQ5bf7!s3&nQ5ZQ2@g02C>S5oO1Q4jQ5o!{?$CjS5pQ1f!s3$DHS5q!s3+fS5rg02EJS5s!s;'F5S5tg02FTS5uQ5ug02G4S5vg02GTS5w!#=h$H?S5x!{:,yg02HbS5zQ!s<%!{2-{O4g02IIS5|O7g02IiQ!t;&Q5vO2S5}g02JKf0f2Q5PQ2Gg02K=S5~O2S60Q1?!s9&]f0f!v,$~O3dg02LI!tM%f1O3O4S61i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q5Lf0i2:7__arith!s<$:i2;7__sat33!s7$;i2<!s7&1!s7$<i2=!s7%29!s7$=i2>!s7&8!s7$>!s='?!s_&0!s7$?!se'@!s=&2!s7$@!t5'A!s=&4!s7$Ai2B4cstr!s4$BO4Q5JQ5K!#3A'3;Q4fO1S62!zX%!#3Q&2QO2S63Q5MQ!#4D0Q5O!#3~4RQ62Q2Q!#4/%2QO2O<Q5SQ5TQ5UQ5VQ5XQ5[Q5_Q5`Q5aQ5cQ5dQ5eQ5fQ5hQ5iQ5jQ!zU$Q!zN$Q!zG'Q!zB/Q!z=&Q!z8&Q5r!xq,tQ!y|$Q5vQ!yr$Q5{Q!y]+!t`$4Q5|O7Q5}Q6!wI%7!x>%!x5&63f!w#%:!vh%!w,%!wJ%!wV/!wK/!w@/!w5%!w,'O@g02Lhg02N5S64Q27Q3<g02NQQ1L!#9V$2sp!#9[0O6S65Q!%6Z&Q3_Q3_O4S66O4Q!si&!w?&65Q66O4O2g02Oj!#:Ya!y#&<Q4f!#4L'2OO2S67!xm:<Q3_Q5QQ4fQ2O!xc'!sX$8!xf~!xfKy!xf-!tc$9!xiD7!xip>!$~Q,2QHS6:!x@&!xv-Qe!xv?!xL$S6;O3g02S7S6<!sh';O3!s;%TS6=g02T5S6>g02UCS6?!#Vy,2VOS6@p+03Hg02WYS6A!v/$5Q1f!#>1$5!s6$?!s9'!$-]%2@!vv$!%3L%6Bg02X6S6CO3S6Dg02YCS6Eg02ZLS6FO4S6GO3S6Hg02[VQ2rg02\dg02]VS6I!$-8%!%;j%6Jg02^dS6K!#Xb6!s%U62O1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO2S6dg02`2S6eQ3_O1O4S6!v{$!wR$a@g02bNS6gQ!sF&Q4n!#TT91Q!#Uh56hO3S6iQ6gQ!vL%!tG%jO1S6kQ2OQ2>O3S6lO2S6m!tE+cZS6n!t@/4fQ6eQ4sO1S6oO4S6p!sR%Q!sM/s!sM'vO1S6qO4S6rQ2@Q6>O1O3S6sO3S6tO3S6uf?!#T7'dhS6vQ6GQ6dO2Q!s1&!v&&2S6wO3eQ!zN-!sE$fO4eQ6=!tO$HQ6mQ6t!#32dp-0p-0!{1$!#3;0g02f2S6xQ1ff!tb$yQ!#@?+fPS6z!#3J6g02g4S6{!#3f8!#3}?!#@>'2!s%O1!s%R!sk8;O1S6|!yY1}!yl3!s$SS6~O2g02gXS70g02h?S71!xl%hbS72!ue$3O2S73!us:y!ss-74O2S75O3S76!#75%g02iES77!vs7f3O6S78O7Q30Q5u!w{$iiS79!w_Tg02jMS7:!#8i&!tx$6hO2O3S7;Q70Q!sB%!uR$Q!uB+2>O2S7<O3S7=Q69O3S7>!#9=&!u%:4O6S7?O7O8!#9_:i2C4__x1pB012Ci2D4__p!s4%Di2E4__p!#dC$E!{=,!#Qx$6~Q29f0Q!ve%@O2f1!wc$k0S7AQ3!$Vb$_!uN$S7BQ3aQ29f1!u<&C!#;N$7DO2f3!#JO/C!s+$D!s+$Ef0!so&!%NT$2S7EQ4oO2Q4!#~~$p+01OO4!#;ojQ!u/+6w!u/$!s1$!#3P$kO2S7F!u,$!#Q>%aQ7F!td$!sW&4nO2O2O2!#3m4m!#3m0pQ6sg02kJS7G!#jh,oQ4fQ4sQ4sfAg02l^S7HQ1!s9$1f!#5=$Q4sf0O3i2F1z!w\$F!#@i~!#@iG!zY$4sO2S7Ig02m<S7JQ7I!#@nB!uE'Q4sO!#FdmQ4wQ4s!#dn&]Q2OQ3q!#Jm$7KO2S7LO2S7M!zg$mcS7NQ4sQ7MQ5J!#Z6,!uC$OQ3!tn$7MO2S7P!#n+$!s<+!t//!{0%QO2S7RO2S7S!t+$nFS7TQ7OQ7P!s+$Sg02noS7U!s4$OQ5Pp-0Q7OO2O3Q5MQ!#H/%fQ1ff!#Sa$3!s4%!#37$oUS7VQ3ff1f0O2O1i2G1y!sM$G!sS%S7W!vm%!#F{%4sO2Q7MQ7Rg0303S7X!t1&!s%/3Y!t=/!s19!sJ$!xY$P!tY$30YS7!s:&g031<S7ZQ3Y!tg&4O2i2H1m!sc$Hi2I1n!s1$I!vN$J!#[V&JO2Q7LQ7QQ!tf81]!tfE!sJ$!tf+Q!ta'Q7ZQ1]!t\,!tW%!tR&!wt$Q68Q7KQ2Og031`!#Jk%!v-&qQ3q!t>:5N!t8&3qf0O!#s2&3!#K8%68O<S7[OBOBS7\O<O6!}PUWQ1JQ!y_%]!#Z?+7Q!#Lq'7R!#Z?'7^!s/'_!#Z?/7Q!#Z?37`!#Z?/!sk,!#Z?%7aQ5lQ7^!~s$g!~s$bf:!#Yt$7b!#3$F!#@'WyQ70!#3/-!sS?7IQ5zg032ES7cQ!#@i+JO2S7dQ1<O3S7e!sq&!#3|>!}y-!#e?$!#4%&i2J!#WK%5!s7$J!#4:cJi2K!sy&6!s7$K!s+$BO4O3O6O8Q1oQ4kQ4!$mB$!#vd96vQ!#MI$IQ6DQ6EQ6FO4S7f!#FX,7g!#9p$!#w+-f0O2S7h!#tU+32hS7if0O1Q6vQ7fQ6oO2O3O2i2L2bs!y@$L!#:Y6p!#:Y0!#HV'Q!#:Y/tQ4fQ4vQ4vf@Q!#:T%v!wh$!#85$vf0!zS$!#:O~!#:OPvO2S7jQ7JQ7j!#:JIvQ4v!#:JsvQ7MO2Q7N!s1%!#:#0!ts$k!zn$!sN%S7!%9-%!s<,RO2S7mO2Q7TQ7kQ7l!s+$mQ7U!s/$k!#9_&k!#9_A7W!uX%!#95&v!#95&Q!#4}Y7]Q7_Q7`Q!#3f6Q!#3_~Q70!xD/!#3_?jQ5zQ!#3AJ!w;'!#3A0!s+$!#36e!s+$!#3'V7gQ4s!~`,!~V,Q!~Q1q!~Q%!~K=rO4eg033eS7n!~P%O2O6!s$%g034FS7o!sX0!#Tj%fQ6uO3S7pO4eQ!sI0!#[5$Q!#[0PQ4j!s-$e!#[9%7qQ6CO3S7r!#5X&Q7pO4g035S!tN$!u=-7f!%l^$6>Q6r!s/'!#Vc'm!u$,!#VN'!t3'sf0O4!u407fQ7s!uI9IQ!t[/s!t[$6gS7t!$3@%!#x\$JQ2SO2S7uQ!&,y-R!sJ3TO2S7v!&,[1S7w!sQ6IO2S7xQ1GQ7EO1S7yO3S7zQ5]O2S7{O2!tj&tQ7wQ7{!wC%7tQ!sI$Q7H!sr$!&-#&!s3$?Q1=f0Q7yO3i2M1b!y3$Mg037BQ1f!sV%!sY'Q7E!#CF&=!#?$$Q1GO2!#7xe!#Xz4Q!#Xk+!}xB3Q7J!#S7&=Q!#R~$|!#7yA!u\$CQ!#:?&f0!#QU%0!#Pt%}!s-$O3!#QH$f0!vP&!sc$!#egf8Q7xp+03GO6Q1EO4O4!$:M$!x\%!yF$!#>9+J!#>9/~Q6cO2!y`1!yS$!~D$~!#`+&jO1S80O1S81!sT4x!sT+g037_S82Q6kQ6eQ2>O1O2S83!sY&5]!#R0$S84eQ8!~z$8mS85Q7~!zN&5Q26!#?G$:;S86O2S87!#mE%86Q1DQ6cO4Q25Q!s=0IQ81!s=6JQ83O4Q2@Q87!#fn'88O3eQ85!v'+!}/,!s6%88O3Q7tQ1RQ3`Q3!#3g$!#^3S!s%~!s%0!#^C&S89O1!s$~1S8:O1S8;O2S8<!#>s$!#??'2?O2S8=Q3fQ2?Q!sJ%>O2S8?!sM&44!vg$!#7=&JO2S8@O2S8A!#3q$8BO2Q7tQ3`Q8<!#d`g!~aB!#dI8!#>^^3!#3%%S8CQ!#`d-Q8C!#^l<!#3>$!s+$DS8D!#^N/3_f0!#^C$!s4&1!#]n6S8Ef0Q3dp,1S!$|_$3!#3\j!wN~!wNZ78!#7bA!#7\$!#cg&3cO2O3!wd$c!s?$dQ10!$CC$3S8F!#C&+!wq'!#8gB!#vs'!{I%G!sh'!xNH!xK+f1!#`}$f0Q!%?V'O2Q3ff1!t#$!xS5f0Q3`!xPvO4Q7tQ8?Q8B!s/$=Q8>!}4~!}4w75!}42H!}4$S8I!xDI!}t&=!x9PS8J!}a074f0O2S8Kf1O2S8L!#Xh&C!}h9Mf0Q3]!#h?&22!}i~!}i~!}ij!}V$!}C+S8NO7S8O!}IJ=Q5zQ!}>`f0!%If$8PO2S8QQ3fQ7C!}=>XQ74!#CD$2S8R!x2w!}K&AQ5]Q7tQ44Q8@!#G9e8DQ8Ef0Q46!$/T'+01S!z:~!z:~!z:o!#Z_%5!$5U'!#8_V2J!se,!zDY!tO$!#8T%2J!z=:44!x'zO4!#JV0!#?h%g03;IS8S!#GS%K!#JX-8TQ6bO2S8U!#gv$8U!|E$!#DI18SQ8TQ6jO2S8V!sO&V!sO=80O2S8W!sO&W!vv%2!#JW,XeQ8Xeg03<SS8YQ8!&Cc$6!#k<$O2S8ZQ28!#kJ%6bQ8;O4S8[Q25Q!s@0j!s@&\!s@380Q2JO4S8]Q2@Q8ZO1S8^!#JY&_O2eQ8Y!v++!#Tb,8_O2Q1EQ5]eQ5]eg03=bS8`!sQ&L!vW-Q8^!sm$!sB,!sm/^O2Q7tg03?1S8a!#U}2M!wG0bQ28g03@?S8cQ2GQ6lQ2rO4S8dO4S8eQ1RQ!si/!sV$Q!sQ&i!sQ&fO4S8g!sQ@gQ6k!#Lo0!&WN'S8h!$0w$8iQ5~O4S8jO4S8k!svQ2iO1S8lO1S8!%V;$8nQ8hO3S8o!s|&pO4S8q!s|N!%Zz$S8rO1S8sQ8nO3S8t!st&uO4S8v!trRc!sw%w!s,%xQ8sO3S8y!sy&zO4S8{!syR`!ve,|Q8xO3S8}!sv&~O4S90!svR]O1S91O1S92!s|$93Q8|O3S94!s|%95O4S96!s|O!&UK&97Q93O3S98!sq&9O4S9:!toRX!sr%!&RF$9<Q97O3S9=!sy&>O4S9?!zIR1!&Xp%!tv'@Q9<O3S9A!s{&BO4S9C!s{H6|O1S9DQ9@O3S9E!sg&FO4S9G!u_R!|/,9HQ9DO3S9I!sv&JO4S9K!svE3nQ9HO3S9L!s_&MO4S9N!tWH2<O1S9OQ3nO3S9P!sg&QO4S9R!sgE4}Q1BQ9;O1S9SO3S9T!sg&UO4S9V!tPH3mO1S9WQ4}O3S9X!sg&YO4S9Z!vjI:O1S9[!tX$!vf$\O3S9]!so&^O4S9_!soH8wO1S9`!s1$!tc$aO3S9b!so&cO4S9d!soE9aQ9OO3S9e!s_&fO4S9!#66E9\!tH$lO1S9hO3S9!#6#%9jO4S9!#6#E9hQ9WO3S9l!s_&mO4S9n!s_E2WQ2jO3S9!#6C%9pO4S9!#6CE2OQ2!t@$r!s_&sO4S9t!s_FjQ9[O3S9u!s_&vO4S9w!wmH92O1S9xQ9`O3S9!#6U%9zO4S9!#6UE9SQ9xO3S9|!s_&}O4S9~!#\K$:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:H!#]k%!$_d$!$9'$OO2S:IO2S:JQ3XQ7EQ4~O2S:K!#Ge~!#GeA!#S2Q!$={&S:L!#S5I:M!tj&!#Ry+!vN$N!#R|5:O!#R|04O3S:P!#FfjS:Q!w/~!w/D!#R6J|!w/$!#y<&S:R!w/KS!w/'Q!#\R$Q7C!#nA$:T!z#&U!w:7Vf0Q!#R+,!w:$W!w:k!#Jq$!{l+6vQ8b!$@N$:X!{w&YO2S:Z!u%&:X!$@T$!t~%[O2eg03AKS:\!s_$lO2eQ2Gp-0Q6<!~d&8dO3g03BVS:]!#3-/6:!sH-S:^O4Q!sm%:^O2n010!s#$20101eQ8eeQ7tQ8gQ:H!}o,4oO2S:_!}d$B!tc&`!$Z`~!$Z`I!$He'!$I%'4nO2O3S:a!$,WB:_!$,Lm!v$~!v$G!$Kg%e!ujD`!$]Wn!{87!$5X':b!$HJ%!{7'b!$I3$!$'m$e!z@&6i!{/7fO3Q!{&<fO3S:c!{&,c!{&6g!{&%kQ:G!#tt&!#9v,8hO2S:dO2Q:!&\E%3XQ!#O'$2S:eQ!$lq%3C`S:f!tT,1GQ:dO1S:g!$+A$5~O3S:h!#}B~!#}B%!#[8P8HQ8NO7S:i!#6g'!#r1]!#~B&!#lb%!vY$jO3S:k!#7?'lQ:R!#[9DQ!#gP$8KQ8PO2S:m!w]07C!t&&nO2S:oQ:U!#[D0!#~m%!#7?$2S:p!{,kQ7tQ:eQ:h!}z~!}zH:j!w6$<!}zDe!}zmg03D`S:q!{K,:dQ4f!#Be~!#BeL:l!#>/Jr!#B8+:o!#=q6sQ!#Atl!#Aq~!#Aqj!}k$:k!$]#$:t!#8k/!vsKu!#A|2:n!%'u$!%#31!w'+vQ!#AelQ5Jg03F5S:wQ3!$t{%!$s}$!'7_$3O1!#Al%x!$t&+:wQ3qQ3Xg03F!$ys7!$O|+!#@I~!#@IG{Q70Q!$sxD:x!~KmS:yO4S:zQ1=!#6y%:d!%4^$f0O2S:{!#h?$:{!x[$dQ7KO2S:|O2O2f7f1g03G1S:}!sb31O2S:~O2S;0!se$~Q:|O2S;1!#<I$!s<+!s{%!w{$;!#i>$;3Q7TQ;0Q;1!sM3!$G,,2OO1S;4O2S;5O2Q7VQ;0O1!$G[@:~Q:~!$;]%!tj%6Q:|Q;5!$X$83a!$YhEa!sS&!$X$43a!$X$8S;7Q:dQ:d!tX'dO2S;8Q7KQ;4Q7[OBS;9O<O6f0O4Q;3!#?-h!$oI63G!um$!$oL$2O2f!zm+O4S;:!$#zv:kQ70Q!$lm%!'H5%2S;;!{X+!sc?;;Q5zQ:t!#t;'S;<!#@[_76Q70Q!tLP!#A0%6Q75O3S;=!tZ->!#6BBi2N4__x!x|%!$]a'R!#QE&}!#@z$;?!$4G$ff1Q3aQ;!#Xh%;@!|+%A!sX&29f1!$l?$;Bf!#uu%2!sW$B!s=$!sT%C!#793Nf0!}Y&>O2p,2spf<O3S;D!#3Wji2O3Hx!#4N$OO2i2P2Hx!ui$P!|C%O8!#vJ2!#R9%!uu%EO2Q:!%ff%!#HE&Q!#H@1;E!z~$H6S;FQ29Q2>!sc$O1!#HO%!#Jk%!#JK08iO4!#Jt4j!#Jt>jO3S;G!#Jt';G!#Jt5k!#Jt$qQ:F!#Jt6nO2S;H!#:B$:d!%Dt&!#J|%n!uj&I!u]:HO1S;J!#Jw,;K!#Jw~!#Jw@!#JXw!v=$LO3S;M!#JX&;N!#3JG!$U_+!#K&F!#Jw5!tI$!|i$P!wc$n!wc&!|A/Q!#Jqp;IQ;K!#?L~!#?LF;LQ70Q:!$_2C;I!#XYm!#Jl-;H!#Jl~!#JlO;N!#FwI;Q!#Jl+;P!#Fg5;R!#Jl~!#Jl~!#Jl^;M!#Jl$;S!#JlV;T!#Jl2;O!#Jl?;U!#Jln!#Fs-;HQ!#Fi0;H!#Fi$;V!#Fi&Q!#Fd';H!#Dn%W!#Eu%;VO2S;X!#FZ%W!#F3+;H!#=T%Y!#<~$ZQ7TQ;WQ;X!sM3!#FJ$[!#FJ%WO!#FJG;6Q;VQ;[!#F?_;7!tN$H!#Ef%;HO2S;\!#Ef/]!#Ef+Z!#EfzQ!#EHx;M!#CjS;S!#C\,^!#32+>!{=H!#C_7nO2S;_!#C_0!%Ff%;`!y1%aQ!#C46Q!#Bwl!s+$O!#KS%!#BjC!u$$b!#@F$;E!#@F,!#@;;bO1Q!#Bm$8h!sf$!#BmAo!#Bm6p!#Bm>pO3S;!#fc+;!#fc6q!#Bm$vQ:E!#Bm6sO2S;d!uM&H!#Bm1s!um&!#EL:dO1S;f!#Bm-g!#Bm~!#Bm~!#Bm9!v=$hO3S;i!#Bm'j!|oG!#Bmd!tI$kO2S;l!wc$O!#Bm~!#Bm%eQ;g!#Bm~!#BmGhQ70Q;L!#BmCe!#Bmz!#f[~!#f[P;j!#>xJm!#Bm,l!#>h6n!#Bm~!#Bm~!#Bm_i!#Bm%o!#BmWp!#Bm3k!#Bm@q!#Bm{d!#Bm2!#bX%;r!#Bm5d!#Bm%s!#Bm&rO2S;!'8<%!s<+!sl%!#<b$u!#<b$vQ7TQ;sQ;t!sM3!#Bm$w!#Bm%sO!#BmKrQ;w!#BmcdQ;!#aU&;dO2S;x!#Bm/y!#Bm+v!#Bm~!#Bmvi!#BmTo!#Bm,z!#BmgsO2S;{!#Bm0{!y1&|!y1%}!#Bm~!#BmT!u$$~!#@F%b!#Bm-!#@;:~!#Bm+n!sf$!#BmAt!#Bm6u!#Bm>uO3S<0!#Bm'<0!#Bm5v!#Bm${Q:D!#Bm6xO2S<!$q>%;!#^\2x!um%<2!uX9<1O1S<3!#Bm,<4!#Bm~!#Bm~!#Bm9!v=$5O3S<!%W]&S<7!|oG!#Bmd!tI$8O2S<9!wc$k!#Bm~!#Bm$<2Q<4!#Bm~!#BmF<5Q70Q;h!#BmB<2!#Bmy<1!#Bm~!#BmO<!#>xJ<:!#Bm+<9!#>h5<;!#Bm~!#Bm~!#Bm^<6!#Bm$<<!#BmV<=!#Bm2<8!#Bm?<>!#Bmz<1!#Bm1<1!#Bm$<?!#Bm4<1!#Bm$<@!#B0%<?O2S<!'M>%!s<+!sl%2OO2S<BO2O2S<CQ7TQ<@Q<A!sM3;4O2S<D!#Bm$<@O!#BmJ<?Q<D!#Bmb<1Q<!&4M&<1O2S<E!#Bm-<F!#Bm'<C!#Bm~!#Bmu<!#{HT<<!#Bm+<G!#BmgxO2S<H!#Bm/<!#dg%<I!y1%J!#Bm~!#BmT!u$$K!#@F%~!#@F,!#@;;K!#Bm+s!sf$!#BmAy!#Bm6z!#Bm>zO3S<L!#Bm+L!#Bm5{eQ7tQ90Q:C!#Bm6|O2S<!',n%<1!#Bm1|!um&N!uX:MO1S<O!#Bm-P!#Bm~!#Bm~!#Bm9!v=$QO3S<R!#Bm'S!|oG!#Bmd!tI$TO2S<U!wc$8!#Bm~!#Bm%NQ<P!#Bm~!#BmGQQ70Q<5!#BmCN!#BmzM!#Bm~!#BmPS!#>xJV!#Bm,!$]+6<W!#Bm~!#Bm~!#Bm_R!#Bm%X!#BmWY!#Bm3T!#Bm@Z!#Bm{M!#Bm2M!#Bm%[!#Bm5M!#Bm%\!#Bm&[O2S<]!#:N%\!#BF,M!#<b%^!#<b$_Q7TQ<\Q<]!sM3!#Bm$`!#Bm%\O!#BmK[Q<`!#BmcMQ<M!#Bm&MO2S<a!#Bm/b!#Bm+_!#Bm~!#BmvR!#BmTX!#Bm,c!#Bmg|O2S<d!#Bm0!#dg%<e!y1%f!#Bm~!#BmT!u$$g!#@F%K!#Bm-!#@;:g!#Bm+x!sf$!#BmA}!#Bm6~!#Bm>~O3S<h!#Bm+h!#Bm490!#Bm$6Q:B!#Bm593O2S<i!uM&M!#Bm0!%,X$2S<j!uX:iO1S<k!#Bm-l!#Bm~!#Bm~!#Bm8!v=%mO3S<n!#Bm'o!|oG!#Bmc!tI%pO2S<q!wc$T!#Bm~!#Bm%jQ<l!#Bm~!#BmGmQ70Q<Q!#BmCj!#Bmzi!#Bm~!#BmPo!#>xJ!$b$,<q!#>h6!$b$~!$b$~!$b$_<n!#Bm%!$b$W<!$b$3<p!#Bm@v!#Bm{i!#Bm2i!#Bm%w!#Bm5i!#Bm%x!#Bm&wO2S<y!#:N%x!#BF,i!#<b%z!#<b${Q7TQ<xQ<y!sM3!#Bm$|!#Bm%xO!#BmKwQ<|!#BmciQ<i!#Bm&iO2S<}!#Bm/~!#Bm+{!#Bm~!#Bmvn!#BmT!$\L,=0!#Bmf93O2S=1!#Bm/=!#dg%=!$ZE$=3!#Bm~!#BmS!u$%4!#@F%g!#Bm-!#@;9=4!#Bm+|!sf$!#Bm@94!#Bm595!#Bm=95O3S=5!#Bm'=5!#Bm56!#Bm$:Q:A!#Bm67O2S=6!uM&i!#Bm17!um&7!uX:6O1S=8!#Bm,=9!#Bm~!#Bm~!#Bm9!v=$:O3S=!|?'S=<!|oG!#Bmd!tI$=O2S=>!wc$p!#Bm~!#Bm$=7Q=9!#Bm~!#BmF=:Q70Q<m!#BmB=7!#Bmy=6!#Bm~!#BmO=<!#>xI=?!#Bm+=>!#>h5=@!#Bm~!#Bm~!#Bm^=;!#Bm$=A!#BmV=B!#Bm2==!#Bm?=C!#Bmz=6!#Bm1=6!#Bm$=D!#Bm4=6!#Bm$=E!#B0%=DO2S=!'h;%!s<+!sl%!#<b$G!#<b$HQ7TQ=EQ=F!sM3;4O2S=I!#Bm$=EO!#BmJ=DQ=I!#Bmb=6Q=6!#Bm%=6O2S=J!#Bm-=K!#Bm'=H!#Bm~!#Bmu=;!#BmS=A!#Bm,L!#Bmg7O2S=M!#Bm0!#dg%=N!y1%O!#Bm~!#BmT!u$$P!#@F$=4!#@F,!#@;;P!#Bm'93!sf$!#BmA8!#Bm69!#Bm>9O3S=Q!#Bm+Q!#Bm5:!#Bm$?Q:@!#Bm6<O2S=R!uM&6!#Bm1<!um&S!uX:RO1S=T!#Bm-U!#Bm~!#Bm~!#Bm9!v=$VO3S=W!#Bm'X!|oG!#Bmd!tI$YO2S=Z!wc$=!#Bm~!#Bm%SQ=U!#Bm~!#BmGVQ70Q=:!#BmCS!#BmzR!#Bm~!#BmPX!#>xJ[!#Bm,Z!#>h6\!#Bm~!#Bm~!#Bm_W!#Bm%]!#BmW^!#Bm3Y!#Bm@_!#Bm{R!#Bm2R!#Bm%`!#Bm5R!#Bm%a!#Bm&`O2S=!+El%!s<+!sl%!#<b$c!#<b$dQ7TQ=aQ=b!sM3!#Bm$e!#Bm%aO!#BmK`Q=e!#BmcRQ=R!#Bm&RO2S=f!#Bm/g!#Bm+d!#Bm~!#BmvW!#BmT]!#Bm,h!#Bmg<O2S=i!#Bm0!#dg%=j!y1%k!#Bm~!#BmT!u$$l!#@F%P!#Bm-!#@;:l!#Bm+7!sf$!#BmA=!#Bm6>!#Bm>>O3S=m!#Bm+m!#Bm5?!#Bm$CQ:?!#Bm6@O2S=n!uM&R!#Bm1@!um&o!uX:nO1S=p!#Bm-q!#Bm~!#Bm~!#Bm9!v=$rO3S=s!#Bm't!|oG!#Bmd!tI$uO2S=v!wc$Y!#Bm~!#Bm%oQ=q!#Bm~!#BmGrQ70Q=V!#BmCo!#Bmzn!#Bm~!#BmPt!#>xJw!#Bm,v!#>h6x!#Bm~!#Bm~!#Bm_s!#Bm%y!#BmWz!#Bm3u!#Bm@{!#Bm{n!#Bm2n!#Bm%|!#Bm5n!#Bm%}!#Bm&|O2S=~!#:N%}!#BF,!%_m$S>0O2O2S>1Q7TQ=}Q=~!sM3;4O2S>2!#Bm%}O!#BmK|Q>2!#BmcnQ=n!#Bm&nO2S>3!#Bm->4!#Bm'>1!#Bm~!#Bmvs!#BmTy!#Bm+>5!#Bmg@O2S>6!#Bm/>!#dg%>7!y1%8!#Bm~!#BmT!u$$9!#@F%l!#Bm-!#@;9>9!#Bm+<!sf$!#BmAA!#Bm6B!#Bm>BO3S>:!#Bm'>:!#Bm5C!#Bm$GQ:>!#Bm6DO2S>;!uM&n!#Bm1D!um&<!uX:;O1S>=!#Bm,>>!#Bm~!#Bm~!#Bm9!v=$?O3S>@!#Bm&>A!|oG!#Bmd!tI$BO2S>C!wc$u!#Bm~!#Bm$><Q>>!#Bm~!#BmF>?Q70Q=r!#BmB><!#Bmy>;!#Bm~!#BmO>A!#>xI>D!#Bm+>!#654DS>E!#Bm~!#Bm~!#Bm^>@!#Bm$>F!#BmV>G!#Bm2>B!#Bm?>H!#Bmz>;!#Bm1>;!#Bm$>I!#Bm4>;!#Bm$>J!#B0%>IO2S>!&2M%!s<+!sl%!#<b$L!#<b$MQ7TQ>JQ>K!sM3!#Bm$N!#Bm$>JO!#BmJ>IQ>N!#Bmb>;Q>;!#Bm%>;O2S>O!#Bm/P!#Bm+M!#Bm~!#Bmu>@!#BmS>!&zV+S>Q!#BmgDO2S>R!#Bm0!#dg%>S!y1%T!#Bm~!#BmT!u$$U!#@F$>9!#@F,!#@;;U!#Bm+@!sf$!#BmAE!#Bm6F!#Bm>FO3S>V!#Bm+V!#Bm5G!#Bm$KQ:=!#Bm6HO2S>W!uM&;!#Bm1H!um&X!uX:WO1S>Y!#Bm-Z!#Bm~!#Bm~!#Bm9!v=$[O3S>\!#Bm']!|oG!#Bmd!tI$^O2S>_!wc$B!#Bm~!#Bm%XQ>Z!#Bm~!#BmG[Q70Q>?!#BmCX!#BmzW!#Bm~!#BmP]!#>xJ`!#Bm,_!#>h6a!#Bm~!#Bm~!#Bm_\!#Bm%b!#BmWc!#Bm3^!#Bm@d!#Bm{W!#Bm2W!#Bm%e!#Bm5W!#Bm%f!#Bm&eO2S>!+eP%!s<+!sl%!#<b$h!#<b$iQ7TQ>fQ>g!sM3!#Bm$j!#Bm%!w:$!#BmHeQ>j!#BmcWQ>W!#Bm&WO2S>k!#Bm/l!#Bm+i!#Bm~!#Bmv\!#BmTb!#Bm,m!#BmgHO2S>n!#Bm0!#dg&o!y1%p!#Bm~!#BmT!u$$q!#@F%U!#Bm-!#@;:q!#Bm+D!sf$!#BmAI!#Bm6J!#Bm>JO3S>r!#Bm+r!#Bm5K!#Bm$NQ:<!#Bm53nO2S>s!uM&W!#Bm0!&wE$2S>t!uX:sO1S>u!#Bm-v!#Bm~!#Bm~!#Bm8!v=%wO3S>x!#Bm'y!|oG!#Bmc!tI%zO2S>{!wc$^!#Bm~!#Bm%tQ>v!#Bm~!#BmGwQ70Q>[!#BmCt!#Bmzs!#Bm~!#BmPy!#>xJ|!#Bm,{!#>h6}!#Bm~!#Bm~!#Bm_x!#Bm%~!#BmV?0!#Bm3z!#Bm??1!#Bm{s!#Bm2s!#Bm$?2!#Bm5s!#Bm$?3!#B0%?2O2S?4!#8#$!s<+!sl%2OO2S?5O!sI$6Q7TQ?3Q?4!sM3;4O2S?7!#Bm$?3O!#BmJ?2Q?7!#BmcsQ>!+02&>sO2S?!&Sl/?!&Sl+?6!#Bm~!#Bmvx!#BmT~!#Bm+?:!#Bmf3nO2S?;!#Bm/?!#dg%?<!y1%=!#Bm~!#BmS!u$%>!#@F%q!#Bm-!#@;9?>!#Bm+H!sf$!#BmAL!#Bm6M!#Bm>MO3S??!#Bm'??!#Bm5N!#Bm$RQ:;!#^\6!w8$@!uM&s!#^\1O!um&A!uX:@O1S?B!#Bm,?C!#^\~!#^\~!#^\9!v=$DO3S?E!#Bm&?F!|oG!#^\d!tI$GO2S?H!wc$z!#Bm~!#Bm$?AQ?C!#Bm~!#BmF?DQ70Q>w!#BmB?A!#Bmy?@!#Bm~!#BmO?F!#>xJI!#Bm+?H!#>h6J!#Bm~!#Bm~!#Bm^?E!#Bm$?K!#BmWL!#Bm2?G!#Bm@M!#Bmz?@!#Bm1?@!#Bm%N!#Bm4?@!#Bm%O!#Bm&NO2S?!+Ke%!s<+!sl%!#<b$Q!#<b$RQ7TQ?OQ?P!sM3!#Bm$S!#Bm%OO!#BmKNQ?S!#Bmb?@Q?@!#Bm%?@O2S?T!#Bm/U!#Bm+R!#Bm~!#Bmu?E!#BmS?K!#Bm,V!#^\g!xr$W!#Bm0!#dg%?X!y1%Y!#^\~!#^\T!ti$Z!#@F$?>!#@F,!#@;;Z!#Bm'3n!sf$!#BmAP!#Bm6Q!#Bm>QO3S?[!#Bm+[!#Bm5R!#Bm$VQ::!#Bm54}O2S?\!uM%!#C$%SO2S?]!#Bx04}!s>&^!uc:\O1S?_!#Bx-`!#Bx~!#Bx~!#Bx8!vH%aO3S?!#gS&S?c!#8bF!#Cc+!v`$dO3S?e!#C9g!tb%fO2S?g!|k'C!t5&h!#CD~!#CD%^Q?!'G&~!'G&G?aQ70Q?d!#CDC^!#CDz\!#CD~!#CDPc!#?OJi!#CD,g!#??6j!#CD~!#CD~!#CD_b!#CD%k!#CDWl!#CD3f!#CD@m!#CD{\!#CD2\!#CD%n!#CD5\!#CD%o!#CD&nO2S?!-du%!s<+!sl%!#=9$q!#=9$rQ7TQ?oQ?p!sM3!#CD$s!#CD%!~3$!#CDHnQ?s!#CDc\Q?\!#CD&\O2S?t!#CD/u!#CD+r!#CD~!#CDvb!#CDTk!#CD,v!#CDf!#9m$w!#CD0w!y1&x!y1%y!#CD~!#CDS!u$%z!#@u':X!#;l%{!#CO-!#@j:z!#_>+S!sq$!#COAT!#CO6U!#CO>UO3S?|!#CO+|!#CO5V!#CO$ZQ:9!#_>6WO2S?}!#Ev%\!#_>1W!ux&~!uX:}O1S@0!#CD,@1!#_>~!#_>~!#_>9WO2S@2O3S@!+={'@4!|zG!#_>d!tI$5O2S@6!wc$f!#Bx~!#Bx%~Q@1!#Bx~!#BxF@2Q70Q?!'bfC?~!#Bxz}!#Bx~!#BxO@4!#?'I@7!#Bx+@6!#>s5@8!#Bx~!#Bx~!#Bx^@3!#Bx$@9!#BxV@:!#Bx2@5!#Bx?@;!#Bx{}!#Bx2}!#Bx$@<!#Bx5}!#Bx$@=!#B;%@<O2S@!-D%%!s<+!sl%2OO2S@?O2O2S@@Q7TQ@=Q@>!sM3;4O2S@A!#Bx$@=O!#BxJ@<Q@A!#Bxc}Q?}!#Bx&}O2S@B!#Bx-@C!#Bx'@@!#Bx~!#Bxu@3!#BxS@9!#Bx+@D!#_>gWO2S@E!#Bx/@E!y1&F!y1%G!#_>~!#_>T!u$$!'JS%?z!#Bm-!#@;9@H!#Bm'4!uh%!#BmAX!#Bm6Y!#Bm>YO3S@I!#Bm'@I!#Bm5Z!#Bm$_Q:8!#Bm6[O2S@J!#_>/\O2S@K!#Bx1[!s>&L!uc:JO1S@M!#Bx-N!#Bx~!#Bx~!#Bx9!vH$OO3S@P!#Bx'Q!#_>P!v`$RO3S@S!#C9h!tb$TO2S@UQ!#_>+!t5$V!#CD~!#CD$@LQ@N!#CD~!#CDGOQ70Q@R!#CDB@L!#CDy@J!#CD~!#CDPQ!#?OJW!#CD,!&R+6@X!#CD~!#CD~!#CD_P!#CD%Y!#CDWZ!#CD3!&R+@@[!#CDz@J!#CD1@J!#CD%\!#CD4@J!#CD%]!#CD&\O2S@!-wk%!s<+!sl%!#=9$_!#=9$`Q7TQ@]Q@^!sM3!#CD$a!#CD%]O!#CDK\Q@a!#CDb@JQ@!,Fj&@JO2S@b!#CD/c!#CD+`!#CD~!#CDvP!#CDTY!#CD,d!#CDg[O2S@e!#CD0e!y1&f!y1%g!#CD~!#CDT!u$$h!#_>/!{K$!&3y-!#@j;h!#_>+\!sq$!#COA]!#CO6^!#CO>^O3S@j!#CO+j!#CO5_!#CO$dQ:7!#CO6`O2S@k!#CO/aO2S@l!#CO1`!s>&m!uc:kO1S@n!#CO-o!#CO~!#CO~!#CO9!vH$pO3S@q!#CO'r!#COP!v`$sO3S@t!#COh!tb$uO2S@v!#CO,!t5$w!#CO~!#CO%mQ@o!#CO~!#COGpQ70Q@s!#COCm!#COzk!#CO~!#COPr!#?ZJx!#CO,!%WA6@y!#CO~!#CO~!#CO_q!#CO%z!#COW{!#CO3!%WA@@|!#CO{k!#CO2k!#CO%}!#CO5k!#CO%~!#CO&}O2SA0!#:}%~!#C$,!'PS$SA1O2O2SA2Q7TQ@~QA0!sM3;4O2SA3!#CO%~O!#COK}QA3!#COckQ@k!#CO&kO2SA4!#CO-A5!#CO'A2!#CO~!#COvq!#COTz!#CO+A6!#COg`O2SA7!#CO/A7!y1&8!y1%9!#CO~!#COT!u$$:!#CO/aO2SA!%96-!#@j:A:!#CO+a!sq$!#COAb!#CO6c!#CO>cO3SA<!#CO'A<!#CO5d!#CO$gQ:6!#CO/@!%uW%?@!#C91a!$Bt$A=!#C99lO1SA>!#C9,A?!#C9~!#C9~!#C9%@!&[9&SA@!sVA!$I]$!#B_]@wO2SAA!w?$G!#BI~!#BI$A=QA?!#BI~!#BIGsQ70Q?D!#BIBA=!#BIzl!#BI~!#BIOA@!#>TIA!&NM'LQAA!#>D5AC!#BI~!#BI~!#BI_t!#BI$AD!#BIVAE!#BI3w!#BI?AF!#BI{l!#BI2l!#BI$AG!#BI5l!#BI$AH!#Ad%AGO2SA!/mA%!s<+!sl%!#<>$J!#<>$KQ7TQAHQAI!sM3!#BI$L!#BI$AHO!#BIJAGQAL!#BIclQ@l!#BI&lO2SAM!#BI/N!#BI+K!#BI~!#BIvt!#BISAD!#BI,O!#BIgaO2SAP!#BI0P!y1&!$a[$AR!#BI~!#BIMA!%p2%?Z!#?o,!#?d:A;!#B3+O!u]$!#B3Ae!#B36!+lw>9fO3SAS!#B3+S!#B35!+lw$9kQ:5!#B30K!#^Q/hO2SAT!#B>1\!s>&U!#B>9KO1SAV!#B>-W!#B>~!#B>~!#B>&!+5e&SAX!#^8P!vG$YO3SAZ!#BWbVO2SA[Q!#^,+!t&$\!#Bb~!#Bb%UQAW!#Bb~!#BbGRQ70QAY!#BbCU!#BbzK!#Bb~!#BbP!&R7JA]!#Bb,[!#>]6^!#Bb~!#Bb~!#Bb_S!#Bb%_!#BbW`!#Bb3V!#Bb@a!#Bb{K!#Bb2K!#Bb%b!#Bb5K!#Bb%c!#Bb&bO2SAd!#:N%c!#B;,K!#<W%!'GQ$AfQ7TQAcQAd!sM3!#Bb$g!#Bb%cO!#BbKbQAg!#BbcKQ@K!#Bb&!ul$h!#Bb/i!#Bb+f!#Bb~!#BbvS!#BbT_!#Bb,j!#Bbg\O2SAk!#Bb0!#d8&l!y1%m!#Bb~!#BbM@i!#]z/hO2SA!&3y-!#@;;i!#Bm+h!uh$!#BmA!+dp69!+dp>9jO3SAo!#Bm+o!#Bm5!+dp$9nQ:4!#Bm/AT!#E1%}!#Bb1h!$AX$Ap!#E<9TO1SAq!#Bb-r!#Bb~!#Bb~!#Bb%AZ!#Bb's!|KB3!#BIaA!{_$tQ3XQ@5!#B>~!#B>%pQAr!#B>~!#B>FAYQ70Q@!-wLCAp!#B>yAT!#B>~!#B>Ps!#>IJu!#B>,t!#>96v!#B>~!#B>~!#B>^AZ!#B>%w!#B>Wx!#B>2A\!#B>@y!#B>zAT!#B>1AT!#B>%z!#B>4AT!#B>%{!#B>&zO2SA!0U>%!s<+!sl%!#<3$}!#<3$~Q7TQA{QA|!sM3;4O2SB0!#B>%{O!#B>KzQB0!#B>bATQAT!#B>%ATO2SB1!#B>-B2!#B>+~!#B>~!#B>u!#T<$!#B>Pw!#B>+B3!#B>ghO2SB4!#B>/B4!y1%B!%\F$B6!#]z~!#]zN!&ju%@!+ag-!#?d;n!#B3+W!u]$!#B3Al!#B36m!#B3>mO3SB7!#B3'B7!#B35n!#B3$qQ:3!$=X52WO2SB8!#^,-2jO2SB9!#BI0!,cp$2SB:!uc9B8O1SB;!#BI,B<!$=X~!$=X~!$=X8!vH%=O3SB!,`+'B?!#^FO!v`%@O3SBAQ!$=Xf!tb%BO2SBC!|`'C!t5&D!#C9~!#C9$B:QB!,@z~!,@zGB=Q70QB@!#C9BB:!#C9yB8!#C9~!#C9OB?!#?DIB!#v@'LQB!#6Y4DSBF!#C9~!#C9~!#C9^B>!#C9$BG!#C9VBH!#C92B!&R+@BI!#C9zB8!#C91B8!#C9$BJ!#C94B8!#C9$BK!#BT%BJO2SBL!#8K$!s<+!sl%!#=-$M!#=-$NQ7TQBKQBL!sM3!#C9$O!#C9$BKO!#C9JBJQBO!#C9bB8QB8!#C9%B8O2SBP!#C9/Q!#C9'BN!#C9~!#C9uB>!#C9SBG!#C9,R!#C9f!#9m$S!#C90!/Yu%BT!y1%U!$=X~!$=XS!u$%V!#^\-!#;l$!&3y-!#@j;V!#CO'2j!sq$!#COA!,$_69!,$_>9pO3SBX!#CO+X!#CO5!,$_$9tQ:2!#CO%!,z~$B8!#C11O!ue&Y!uE9:IO1SBZ!#C1-[!#C1~!#C1b:L!{yG!#B&W:N!v_$!&Px~!&Px%BYQB[!#Aa~!#AaF69Q70QB=!#AaCY!#Aay:IQ4fQ!,~^~!,~^l!#I1$!#>O&\!#>OW]!#>O27D!#>O@^!#>Oz:I!#>O1:I!#>O%_!#>O4:I!#>O%`!#>O&_O2SBa!#5}%`!#>$+:I!#8D%b!#8D$cQ7TQB`QBa!sM3!#>O$d!#>O%`!#>OL_QBd!#>Ob:IQ:I!#>O%:IO2SBe!#>O/f!#>O+c!#>O~!#>Ou7!#>OU\!#>O,g!#>Og!xr$h!#>O0h!s=&i!y1%j!#>O~!#>OG!--|$BV!#>1-!#;j:Y!#>1+!%pH$!#>1Ar!#>16s!#>1>sO3SBk!#>1+k!#>15t!#>1$wQ:1!#ZZ/B!'/M%@J!#>91j!$s{$Bl!#@X99O1SBm!#>9-n!#ZD~!#ZD~!#ZD%B!'m/&SB!+CyA!$zd$!#Yj]BDO2SBp!w?$!+Cn~!+Cn%BlQBn!#YT~!#YTG@Q70Q@O!#>qCl!#YTz9!#YT~!#YTP!+CnJBq!#YT,p!#=~6r!#YT~!#YT~!#YT_A!#B'%s!#B'Wt!#YT3!#B'Au!#YT{9!#YT29!#B'%v!#YT59!#B'%w!#B'&vO2SB!1N<%!s<+!sl%!#;x$y!#;x$zQ7TQBwQBx!sM3!#B'${!#B'%wO!#B'KvQB{!#YTc9QB9!#YT&9O2SB|!#B'/}!#B'+z!#YT~!#YTvA!#B'Ts!#B',~!#B'gjO2SC0!#B'/C0!y1%C!$v9$C2!#YT~!#YTMB!'&$%@h!#B3-!#?d:W!#ug+[!u]$!#B3Au!#B36v!#B3>vO3SC3!#B3'C3!#B35w!#B3${Q:0!#ug59xO2SC!+F2%@k!$9#1x!$rj$C5!uX9C4O1SC6!#B>,C7!%46~!%46~!%469!v=$8O3SC!%YV&SC:!#BWAq!#uCg!tI%;O2SC<!wc$!'H>~!'H>%C5QC7!#Bb~!#BbFC8Q70Q@p!#BbBC5!#BbyC4!#Bb~!#BbOC:!#>mIC!,;;'LQC<!#>]5C>!#Bb~!#Bb~!#Bb^C9!#Bb$C?!#BbVC@!#Bb2C;!#Bb?CA!#BbzC4!#Bb1C4!#Bb$CB!#Bb4C4!#Bb$CC!#A}%CBO2SCD!#8#$!s<+!sl%!#<W$E!#<W$FQ7TQCCQCD!sM3;4O2SCG!#Bb$CCO!#BbJCBQCG!#BbbC4QC4!#Bb%C!tW$H!#Bb-CI!#Bb'CF!#Bb~!#BbuC9!#BbSC?!#Bb+CJ!$9KgxO2SCK!#Bb0!$Zn%C!'NI$CM!%3j~!%3jT!u$$N!#@F$A:!#@F,!#@;;N!#Bm+`!sf$!#BmA!,?069!,?0>9zO3SCO!#Bm+O!#Bm5!,?0%~!/;R%!uM+?]!uB%C4!#Bb1S!ub&P!uM9?]O1SCQ!#Bb-R!#Bb~!#Bb~!#Bb%?!#7M&SCS!|KG!#BI]?hO2SCT!w?$;!#B>~!#B>%PQCR!#B>~!#B>F?dQ70QC8!#B>CP!#B>y?]!#B>~!#B>P!,>YJCU!#B>,T!#>96V!&Kk~!&Kk~!&Kk_e!#B>%W!#B>WX!#B>2?h!#B>@Y!&/q{]!&/q2]!#B>%Z!#B>4?]!#B>%[!#B>&ZO2SC\!#9w%[!#Ao+?]!#<3%]!#<3$^Q7TQC[QC\!sM3!#B>$_!#B>%[O!#B>KZQC_!&/qc]Q?]!&/q&]O2SC`!#B>/a!#B>+^!#B>~!#B>u!&]t$!#B>PW!#B>,b!#B>gSO2SCc!#B>0c!y1&d!y1%e!#B>~!#B>M?{!#?o%N!#B3-!#?d:{!#B3+x!u]$!#B3A|!#B36}!#B3>}O3SCf!#B3+f!#B35~e!/OR'!s$Sg03HVSCg!tL0!/N?$!tO$O2SChQ8dQ25QChQ8f!s/'j!s/'p!s/'u!s/'z!s/'~!s/&95!s/'9!s/'>!s/'B!s/'F!s/'J!s/'M!s/'Q!s/'U!s/'Y!s/'^!s/'c!s/'!tp'9!tp'9m!s/'!ty'9s!s/'v!s/'!u&'9}Q2@QCh!2hFN!s$/SCiO4eQ!vo/!/OO&!/O{,CiO4Q6=Q26!w/$6Q1fO2SCjQ5NO2SCkQCkQ26Q!s7$p-0f0!sM+p-0f1g03IeSCl!14T%28Q1=Q5NQ!07x1S!/Pj,f1O2!0C^$f!0Ay%Q1si2R1kn200112G00012112Q12Ri2S1a!s?&S!s?'G12I!|E$SSCmQ28!tm%Q28!th%Q6kQ8hO4Q4fO4SCn!vo$k!sN:n!sN+o!sN@s!sN+p!sN@x!sN+q!sN@|!sN+r!sN?93!sN+s!sN@7!sN+t!sN@<!sN+u!sN@@!sN+v!sN@D!sN+w!sN@H!sN+x!sN?3!wV,y!sv@O!sN+z!sN?4}!sN+{!sv@W!sN+|!sN=!0`k'!sS+}!s{@[!sN+~!sN@`!sN'D0!sN@a!sN+1!sN@\!sN+2!sN@!|3+D3!sN?2!v;+D4!sN@!w[+D5!vcE!|`+D6!s{@j!sN+7!uC@!}0+D8!sN@S!sN+9Q2@QCkO1SD:O3SD;O3SD<O3SD=O3SD>O3SD?O3SD@O3SDAO3SDBO3SDCO3SDDO3SDEO3SDFO3SDGO3SDHO3SDIO3SDJO3SDKO3SDLO3SDMO3SDNO3SDOO3SDPO3SDQO3SDRO3SDSO3SDTg03K0SDU!#6J&!1[=%74O2SDVQ74!/,\%7Kg03LASD!'e@&7KO2SDXQ:y!#Vl~!#Vl$!$>$V6Q70Q!/5/'!sSA!/&t$!-s],!#VED!#Ag$7@Q;?!#Ag$;@Q3aQ7@!vY&Y!#VJ%!054w:Q!#;CCN!/e/-DZ!/Eu$D[!-qg%!zI$O2SD\eQ!s&'6=QCkQCmQCoQDSQ!y%+!xt%!-gd$7KQDWQ!xd~!xdh!-o;'!#IeAS!xd^_!xd&`Q!xY~!xY@D[!-[5%!x;+]eQ!s&'!x;,pQDR!x;4d!x;~!x;si!x;Io!x;^!#Lb%;|!x;~!x;Es!x;0^eQ!s&'!x;,qQDQ!x;3!-:X$!x;~!x;n!-B/'!sSA!-7`$!x;Y<!&Z_%<I!x;~!x;Ex!x;0_eQ!s&'!x;,rQDP!x;4M!x;~!x;sR!x;IX!x;^!-gZ%<e!x;~!x;E|!x;0`eQ!s&'!x;,sQDO!x;4i!x;~!x;sn!x;I!#A`]=1!x;%=2!x;~!x;D!,Xu$!x;+aeQ!s&'!x;,tQDN!x;3!,Nr$!x;~!x;n=!#cvH!,Kz$!x;Z!-:N%=N!x;~!x;E7!x;0beQ!s&'!x;,uQDM!x;4R!x;~!x;sW!x;I]!x;^!%Wp%=j!x;~!x;E<!x;0ceQ!s&'!x;,vQDL!x;4n!x;~!x;ss!x;Iy!x;]>!,eB%>7!x;~!x;E@!x;0deQ!s&'!x;,wQDK!x;3!+c4$!x;~!x;n!+jc'!sSA!+`<$!x;Z!,Nh%>S!x;~!x;ED!x;0eeQ!s&'!x;,xQDJ!x;4W!x;~!x;s\!x;Ib!x;^!%L?%>o!x;~!x;EH!x;0feQ!s&'!x;,yQDI!x;4s!x;~!x;sx!x;I~!x;]?!&0P&<!x;~!x;D3!#[H0geQ!s&'!x;,zQDH!x;3!'wN$!x;~!x;n!'~}'!sSA!'tV$!x;Z!$`$%?X!}P~!}PEO!x;0heQ!s&'!x;,{QDG!x;4\!x;~!x;sb!x;Ik!x;^w!x;&x!x;~!x;D!'Sc$!x;+ieQ!s&'!x;,|QDF!x;4}!x;~!x;r!'Q7'!sSA!'Fh$!x;Y@E!x;%@F!}P~!}PEW!x;0jeQ!s&'!x;,}QDE!x;,1BQ89O1SDkQ29Q!0{tJ!1ZN'!1ZZ&2iO1!s$GSDlQDkO2SD!1Q^&7Kg03MbSDn!y]l!yZ3!$JV2!y_W!$jG$!u1%oQ70Q!07S,!z?@:Q1fQ:aQ69!0u$%!s7$Do!1Z3%!s~&lO2QDoO3O3SDp!z>D!z5&Dk!1Wj$!$<o$4o!$E'$3aQDkQDmO2SDqO2O!/#pm!#ww@DZ!06I,Dr!1D{-O2SDseQ!s&'!zK,~QDD!#3`2!'9|$!#3`~!#3`mP!#3`HY!#3`]e!#3`%f!#3`~!#3`C[!x;0teQ!s&'!x;+D0QDC!x;4k!x;~!x;sq!x;Iz!x;]A7!x;%A8!x;~!x;E`!x;0ueQ!s&'!x;,1QDB!x;4l!x;~!x;st!x;H!&ab$!x;Z!-&T%AQ!x;~!x;Ea!x;0veQ!s&'!x;,2QDA!x;4K!x;~!x;sS!x;I_!x;^!'9g%Al!x;~!x;E\!x;0weQ!s&'!x;,3QD@!x;3!&80$!x;~!x;n!&?T'!x;Bw!x;]B!%1a%B5!x;~!x;E!$9z0xeQ!s&'!x;,4QD?!x;3!%y2$!x;~!x;n!&%,'!sSA!%v:$!x;Z!37]$QBT!x;~!x;D2!#Mq0yeQ!s&'!x;,5QD>!x;3!%cd$!x;~!x;n7!x;J\!x;^!'L$%Bi!x;~!x;E!#]X0zeQ!s&'!x;,6QD=!x;-kQD!1hn&7KQ!#Qd~!#Qde!#QY$!#Py$5yQ7IO3SD{!#QgMD{!#Qg'!#QFPt!#QF+t!#QF$!#Q;~!#Q;1Dr!1cF-O2SD|eQ!s&'!xH,7QD<!#6r39!#6r~!#6rqA!}]Is!}]]C0!x6%C1!}]~!}]Ej!x;0}eQ!s&'!x;,8QD;!x;3!%@%$!x;~!x;n!%GX'!sSA!%=1$!x;Z!&yo%CL!#AD~!#ADC!$DY0~eQ!s&'!x;,9QD:!#h73]!#mL~!#mLqe!x;IW!x;^c!x;&d!x;~!x;ES!x;/E0eQ!s&'7n!x;%!1rO+!s$Qg03OCSE1!xr'Z!$bM%CnQDTO3SE2O3eQ!sF+!$[L&!$q+,E2O3Q5PQ4j!$b]$E3QE2O2Q1?QE3g03POSE4Q1Sg03Q\SE5Q3;!s%~!s%~!s%m80O1SE6!#l-D!s$~!s$PSE7Q5~Q25Q2GQ2rQ2@Q2GO1O3SE8Q25Q1pQ86O1Q4pQ86Q6oO2!s<6qO2Q2@!s<'!$xY$SE9g03S:SE:Q1{Q88Q8_Q3rQ1fQ6BO2QCiO5O7SE;!y}$d!yk%Q!yf$QE5Q!te%E8QE9Q!sh57q!sh&SE<O7!sh$g03TLp,2fx!sh,!se%!s_%Cip+03PQ7qQ6C!{I%Q1{!3,{-g03U]Q6eQ1~O1SE=Q25!uT$K!0gq$!s4,!4E}'E>!s<'k!sE,4a!sS/4b!s40c!s4,eg03VlSE?!2Wb&E@!sA&82Q6c!tW$!#sL11Q8!2Tv/SEAO1O2SEB!s{'c!si=1!1GU-EC!s_%D!sV%g03WJSEE!tI:!3,V-wO!yX4F!sr%GQE@O2SEH!t['o!t[-IQ6J!td:c!sp,I!sp%JO2Q6eQ6JO1SEKO2SEL!tv+XXSEM!sp,9!0b9$ENQ6JO2SEO!tB3ENO2Q!sk%P!sB4D!sB+Q!sB&EG!wt,6S!wt,q!vw39aO1!{s%!s<%EMQEJ!tS$!{v&!su%N!s/'J!w`?!w$%8rO1SER!vy/S!t31!y,8!sX1T!sX-6KQ6[O1SEU!s7-\O1SEV!u/1D!u/482QEO!s7$SEW!sd-_!{5/6`!s40!{_$@!~b%3!s$aSEXQ25g03YfSEYg03[2SEZ!$uo$Q4fQEW!1zL$EYQ!s=&x!s=$B!s=22j!s=$Q!s=3O!s=$P!s=3W!s=$L!t&3h!s=$H!s=3\!s=$G!s=3a!s=$E!{T:;!wq,[!zy%\!|F$!sl3`!sl$\!s=3[Q!2_0$1!4xk'!s%L!35sDO1SE]O1!tB3!v4$!{_,7O1!t}44}!sJ$!sa4!w-$6KQ6!s}53n!uX$V!sY3H!s=$U!s=3D!sp'Z!to5@!sB'Y!sB5<!sB'X!sB57!sB'W!sB53!sB'V!sB48|!sB'U!sB5x!sB'T!sB5s!sB'2!sB5!2dx$KQ4f!sB5!z>%>O4Q2@QEY!|mWSE^QE6Q25Q8ZQ!1`]'!1`L'8]!s/&!1`U'3!5,5&8:!y/%_!td%!sJ0!0|T%!sB8A!s=84a!s=9b!s=9c!s=9d!s=9e!s=9f!s=862!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9!zB&!1he&!s$c!t-$cQ6l!s/'i!s/&8!s/+o!s/'t!s/'y!s/'}!s/&94!s/'8!s/'=!s/'A!s/'E!s/'I!s/'L!s/'P!s/'T!s/'X!s/']!s/'b!s/'e!s/'!tp'9!u3'9!ty'9r!s/'u!s/'!u&'9|Q2@Q8c!#47X`O!vR&!%Fr$8cO2SEaQ28!s4%Q6iQ6lO!#5B$aO1O3QE`!sU&CkQ86O2SEbQ28!s4%QD6Q6q!xS%!s=/C}Q6o!sl&b!tw&9SEcQ7s!#RP%5PQ26g03\>SEdQ4j!2Dl$2SEeQ28Q!s9,Q!s[$O4SEf!#R[%eg03]M!#Kp6<Q!2E\&8QEfO3dQ60g03^TSEgQ16!3QP$6f1!3>4$1?Q16f2O1f1!3TN$!2QM${f3f2O2!s/%1O2O3SEh!%Nj$!sI,!24F$!s/$0O2!sc&6f3O1!sA$!3R8%SEiQEh!sB&4O1!t$$!sB&g03_2f2!tJ%f0n20!%LV&12!s-%0i2T2b!%O$$Ti2U2b!2m^$U!s+$ISEjQ!uM4EipB112T!s+$U!s+$ISEkf0Q1<Q1|Q1GQ1{O1SE!'b8&1{!vt%!uM$!sK%!uO$Q1<QElO2O3dO4i2V1HpB212Vf6f5f4f3f2Q7HQE3QE2!s+$!#Wo0Q!%HZ-0O3i2W1l!u,$Wf1QE;f0O6O!4dv-Rg03_VSE!%J^&Q!#XX,SEng03`aQEcO1SEo!3YC%Q2F!%Q]%2Hf0g03akg03c9Q88g03dGO2QEoO2O2Q2rO3SEpQ!2Ir&!3ph%Eq!2I~%!4P75!t`%ePSEr!%LI+EnQEcO4!3Y&:!4R,2!sA&f0Q!2DM$!u=$fZ!u=&sO2O1g03gbSEtQEn!s`%g03ho!sH&uO3!so$O!1,?%!v^$2O!4EO-RQ!vP+R!%8P-EvQ!vF0!us+!uj+T!uj8Q!ue0v!ue@R!ueCvQ!u[%QEtQEv!s{'!uL9!3]3OT!tH1SEw!3]6ET!%X&$!3]6HV!y7%xO!3]9P!wY2T!wY0y!wY=!t73!wP4y!wP5Ew!w85y!w8/y!w8;!tr0U!tr0zQEof1!tr5!v7+W!yMFz!yM@U!yM:1!u;'z!u;/z!u;9!yEPX!yE3{!yEFX!yEOZ!yE%|!yER!wK+W!2&=-Eof3!wH51@f!-bO$!t43!wE3!sx%X!xE0}!yU6{!w@+4!w@'}!w@/}!w@;!tf4!+3t$!v$%[!y6E!to%Y!to0~!yI@Y!yI:5!u/'~!u//~!u/7!yGP\!yG2F0!yGF\!yGO^f!3ivT!w<29!w<-]!w<K\!w</F1!w<5F0!v|+8!v|&F1!v|-F1!v|9!t;7]!t;02!xQ@]!xQ:9!tS'2!tS/2!tS5!xOP`!xO33!xOF`!xOOb!xOV!v`5_!~v0!wr43!vE+<Q!2]w-`!w?04!vX/4!vX7!vC9a!vC3!w\,!2cK$~O1SF6g03j8SF7Q!s%j!tA&:g!3nx%!#El%@!ta&!3b`'!5l,$O3SF8!vr&3Q;J!s[82P!sH,f!sH9R!sH+<3!sH9Z!sH,O!sH9\!sH,k!sH9_!sH+=8!sH9b!sH,T!sH9e!sH,p!sH9h!sH+>=!sH9k!sH,Y!w,>5B!w$&9!sV,u!sV?E!sV&:!sV+?B!tP9n!sH,_!sH%!4Rl,F;O3Q@0!s`&!4o4%97O2SF<O2SF=O3Q@M!sE&E]O2SF>O3Q@n!sX1E[O2SF?O2SF@O3QA>!sE%g03k@SFAQF?Q!#r]&2SFBO2SFCO3QAV!sm2FO2SFDO2SFEO3QAq!sE&FAQFD!sh/!sN$GO3QB;!sh+Q4w!sn+IO2SFH!34Y%6JO2SF!s9$!s3'KO2SFLO3QBZ!sf793O2SFMQ!s[%!#q$%FOO2SFPO3QBm!tC8CO2SFQ!s[&R!s[&SO2SFTO3QC6!ub2AO2SFUO2SFVO3QCQ!sE+g03k^SFWQ!tP&!2|;$FXO2SFY!#3R'SFZ!&#^+!#4Y-!#3B1!#4Y'a!#4Y/[QE=!#4Y'!5TH%QE^!#4YCb!#949>QF6!#41U!s%;!#4I>bQ!#46Bb!#46Cb!#46Cb!#46Cb!#46Cb!#46Cb!#46Cb!#46Cb!#46Cb!#46CbQ!#4$BbQ!#3rBb!#3r1!#3b&!#3K&!#3@&!#3%&!~a'!~J'!~/'!}O'!|z'!|M'!|6'!{k-!#>3$ef0O1QFZQEjQ!#Yw&20QF!/hE&1~!#Yo120!#Yo'F6O!#Yo$!#Yj$!#C{&!5s<$~!3tx&<!sj$dO3QF6O3!2z+%F6!sQ$!|69d!|6:@f0!{uV!s%;!|5?d!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5Dd!|5~!|5<012Mf1Q20f0O6!zr;c!zr:?!|\$7!s%k!zs?c!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zsDc!zs~!zs:!$HCe8JQ!2oh2K!2hTm8=!trf:SQ!2AJ2L!trn:Kp!#JU$O!s-&Qg03l;SF!5p'/p,2dsQ:d!xh6h!}H&SF]O2SF^f1!$L|~!$L,$!$Le?=Q!&#e0!$L6B3XQ7}Q;?!$K~{Q3XQ4UQ:dO2eSF_Q7HQ5NQ4fQ5N!$]/%:d!3S@'SF`!tM%!#W5$ISFa!vn~!vnF!2-v%3!vnO;@f0!vm~XQ:|!vC&eSFbQ3rQ1qQF^O2g03mcSFcQ4fQF]O2!3DV$!66LL!#9t/F^O3SFdQF!5<#%<g03o9SFe!sI'!{u7i!{u+fO2SFgf1Q!xa/FaQ!u#,gO2Q!tz&f!$QS$!67cB!tn1gO3O8QF\!#;zAj!#;z,SFhQFh!~,%;H!sS8!#<,$SFiO2SFj!~,~!~,N!&,-,!~,J_!~,~!~,$;H!z<$k!~,6;H!~,-l!~,2m!vn~!vnF!1n7%!~,Q`!~,~!t/$V!~,,n!|+'j!|+,i!~$XQFhQ;JQFjO3SFoQFo!}}&QFe!|@Bk!|@0p!|89k!|8+qO2SFrf1Q!x|/FmQ!uB,r!uB,q!~HLQFp!u6$r!~E,!u-Bl!#GDCl!#GD,SFsQFs!~j&d!sS9R!uX%tO2SFu!~j~!~jOi!~jS{!~j~!~j%!#=q$v!~j7!#=q-w!~j2x!~j~!~jGo!~jV|!~j~!~j$r!~j,y!|N'u!|N,t!~jZsQ;fQFuO3SFzQFz!~j0!|eBm!|eDm!|e0{!|]9m!|]+|O2SF}f1Q!yI/FxQ!ug,}!ug,|!#37M{!u[$}!#37/!uSBn!uSDn!#SXCn!#SX,SF~QF~!#3\$<1!sS9Z!u}$G0O2SG1!#3\~!#3\L!&:~,!#3\H<H!#3\~Q4UQ<1O2eSG2!#3\5<1!#3\+G3!#3\0G4!vn~!vnF!1N{%!#3\O<I!#3\~3XQ<?!#3\'G5!|s&G1!|s+G0!#3\Y~Q<3QG1O3SG6QG6!#3\2!}2Bo!}2Do!}2Do!}2/G7!}&9o!}&+8O2SG9f1Q!yn/G4Q!v4,9!v4,8!#4%LG7!v$$9!#4%2!uxA40!uxC40!uxC40!#`^B40!#`^,SG:QG:!#4N%M!sS9!5dB$G;O2SG<!#4N~!#4NMR!#4NRd!#4N~Q4UQ<M!|]$=!#4N6M!#4N,>!#4N1?!#4N~!#4NEX!#4NUe!#4N~3XQ<[!#4N+@!}@'<!}@,;!#4NXG:Q<OQG<O3SGAQGA!#4N5!}WB1!}WD1!}WD1!}WD1!}W0B!}O91!}O+CO2SGDf1Q!z;/G?Q!vY,D!vY,C!#4sMB!vM$D!#4s5!vEB2!vED2!vED2!vED2!#nVB42!#nV,SGEQGE!#5@%i!sS9!,s2$GFO2SGG!#5@~!#5@Mn!#5@Q=1!#5@~Q4UQ<i!}O$H!#5@6i!#5@,I!#5@1J!#5@~!#5@E!#f9U=2!#5@~3XQ<w!#5@+K!}e'G!}e,F!#5@YEQ<kQGGO3SGLQGL!#5@8!}|B3!}|D3!}|D3!}|D3!}|D3!}|0M!}t93!}t+NO2SGOf1Q!z`/GJQ!v~,O!v~,N!#5eMM!vr$O!#5e8!vjB4!vjD4!vjD4!vjD4!vjD4!#}@B44!#}@,SGPQGP!#62$=6!sS9!+7j$GQO2SGR!#62~!#62L!&V5,!#62IM!#62~Q4UQ=6!~A$S!#625=6!#62,T!#621U!vn~!vnF!0~L%!#62PN!#62~3XQ=D!#62+V!~2'R!~2,Q!#62YPQ=8QGRO3SGWQGW!#62;!~IB5!~ID5!~ID5!~ID5!~ID5!~ID5!~I0X!~A95!~A+YO2SGZf1Q!{,/GUQ!wK,Z!wK,Y!#6WMX!w?$Z!#6W;!w7B6!w7D6!w7D6!w7D6!w7D6!w7D6!$4tB46!$4t,SG[QG[!#6|%R!sS9!,>d$G\O2SG]!#6|~!#6|MW!#6|Ri!#6|~Q4UQ=RO2eSG^!#6|6R!#6|,_!#6|1`!#6|~!#6|E]!#6|Uj!#6|~3XQ=`!#6|+a!~W']!~W,\!#6|Y[Q=TQG]O3SGbQGb!#6|>!~nB7!~nD7!~nD7!~nD7!~nD7!~nD7!~nD7!~n0c!~f97!~f+dO2SGef1Q!{R/G`Q!wp,e!wp,d!#7IMc!wd$e!#7I>!w\B8!w\D8!w\D8!w\D8!w\D8!w\D8!w\D8!$EBB48!$EB,SGfQGf!#7n%n!sS9!0#@$GgO2SGh!#7n~!#7nMs!#7nQ>6!#7n~Q4UQ=nO2eSGi!#7n6n!#7n,j!#7n1k!#7n~!#7nEy!#7nT>7!#7n~3XQ=!$>3+Gl!~|'h!~|,g!#7nYfQ=pQGhO3SGmQGm!#7nA!#3;A9!#3;C9!#3;C9!#3;C9!#3;C9!#3;C9!#3;C9!#3;C9!#3;/n!#3389!#33'oO2SGpf1Q!{w/GkQ!x=,p!x=,o!#8;Mn!x1$p!#8;A!x%B:!x%D:!x%D:!x%D:!x%D:!x%D:!x%D:!x%D:!$VZB4:!$VZ,SGqQGq!#8`$>;!sS9kO!xS$rO2SGs!#8`~!#8`L>@!#8`RR!#8`~Q4UQ>;O2eSGt!#8`5>;!#8`,u!#8`1v!vn~!vnF!0]O%!#8`PS!#8`~3XQ>I!#8`+w!#3I&s!#3I+r!#8`YqQ>=QGsO3SGxQGx!#8`D!#3`A;!#3`C;!#3`C;!#3`C;!#3`C;!#3`C;!#3`C;!#3`C;!#3`C;!#3`/y!#3X8;!#3X'zO2SG{f1Q!|D/GvQ!xb,{!xb,z!#9,My!xV${!#9,D!xNB<!xND<!xND<!xND<!xND<!xND<!xND<!xND<!xND<!$hdB4<!$hd,SG|QG|!#9R%W!v}99O!xx$}O2SG~!#9R~!#9RM\!#9RRn!#9R~Q4UQ>WO2eSH0!#9R6W!#9R+H1!#9R0H2!#9R~!#9REb!#9RUo!#9R~3XQ>e!#9R'H3!#3n&~!#3n+}!#9RY|Q>YQG~O3SH4QH4!#9RG!#4,A=!#4,C=!#4,C=!#4,C=!#4,C=!#4,C=!#4,C=!#4,C=!#4,C=!#4,C=!#4,-H5!#3}8=!#3}&H6O2SH7f1Q!|i/H2Q!y/+H7!y/+H6!#9wLH5Q>YQH7!#9wG!xsB>!xsD>!xsD>!xsD>!xsD>!xsD>!xsD>!xsD>!xsD>!xsD>!${`B4>!${`,SH8QH8!#:D%s!sS9:O!yE$9O2SH:!#:D~!#:DMx!#:DQ?;!#:D~Q4UQ>sO2eSH;!#:D6s!#:D,<!#:D1=!#:D~!#:DE~!#:DT?<!#:D~3XQ?2!#:D+>!#4;&:!#4;+9!#:DXH8Q>uQH:O3SH?QH?!#:DJ!#4RA?!#4RC?!#4RC?!#4RC?!#4RC?!#4RC?!#4RC?!#4RC?!#4RC?!#4RC?!#4RC?!#4R/@!#4J8?!#4J'AO2SHBf1Q!}6/H=Q!yT,B!yT,A!#:iM@!yH$B!#:iJ!y@B@!y@D@!y@D@!y@D@!y@D@!y@D@!y@D@!y@D@!y@D@!y@D@!y@D@!%7NB4@!%7N,SHCQHC!#;6$?@!t?9nO!yj$DO2SHE!#;6~!#;6L!'K9,!#;6IW!#;6~Q4UQ?@O2eSHF!#;65?@!#;6,G!#;61H!vn~!vnF!0D+%!#;6PX!#;6~3XQ?N!#;6+I!#4`&E!#4`+D!#;6YCQ?BQHEO3SHJQHJ!#;6M!#4wAA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4wCA!#4w/K!#4o8A!#4o'LO2SHMf1Q!}[/HHQ!yy,M!yy,L!#;[MK!ym$M!#;[M!yeBB!yeDB!yeDB!yeDB!yeDB!yeDB!yeDB!yeDB!yeDB!yeDB!yeDB!yeDB!%L-B4B!%L-,SHNQHN!#<$%\QF;!#;`~!#;`Mb!#;`Rw!#;`~Q4UQ?\O2eSHO!#;`6\!#;`,P!#;`/!#;]~!#;]Ek!#;]Ux!#;]~3XQ?n!#;]&!#4_%F;O2SHQ!#4b$!%qF,HRO6SHS!#;hUN!%TE&SHTQHT!#;hP!#5+AC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+CC!#5+/U!#4|'HOQHS!#;IIU!yN'!#;IN!yFBD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!yFDD!%`T5SHVQHV!#;T%}QF=!#;T~!#;TL@3!#;TQ@E!#;T~Q4UQ?}O2eSHW!#;T6}!#;T,X!#;T~!#;TQ!04y%!vkP@F!#;T~3XQ@<!#;T2=O2SHY!#I8%F<O2SHZO6SH[!#;OUV!%hf&SH\QH\!#;OS!#52AE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#52CE!#527]!#5&'HWQH[!#;ZI]!yY'!#;ZQ!yQBF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!yQDF!%u3=SH^QH!8{_$Q@JQF>!#;e~!#;eMP!#;eRe!#;e~Q4UQ@JO2eSH!%of6@J!#;e,`!#;e~!#;eRY!#;eUf!#;e~3XQ@\!#;e2>O2SHa!#;e%E]O2SHbO6SHc!#;eU^!%}E&SHdQHd!#;eV!#5=AG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=CG!#5=?e!#55'H_QHc!#;pIe!yd'!#;pT!y\BH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!y\DH!&2$ESHfQH!$mv%@kQF@!#;{~!#;{Mq!#;{QA7!#;{~Q4UQ@kO2eSHg!#;{6k!#;{,h!#;{~!#;{Rz!#;{TA8!#;{~3XQ@}!#;{2@O2SHi!#Pb&?O2SHjO6SHk!#;{Uf!&::&SHlQHl!#;{Y!#5HAI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HCI!#5HGm!#5@'HgQHk!#<-Im!yo'!#<-W!ygBJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!ygDJ!&G3MSHnQHn!#<9%lQFC!#<9~!#<9Mt!#<9RP!#<9~Q4UQ@lO2eSHo!#<96l!#<9,p!#<9~!#<9Q!/w^%!#<9PQ!#<9~3XQAG!#<92CO2SHq!#<9&BO2SHrO6SHs!#<9Un!&OE&SHtQHt!#<9\!#5SAK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SCK!#5SOu!#5K'HoQHs!#<DIu!yz'!#<DZ!yrBL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!yrDL!&\TUSHvQHv!#<O%KQF!$LV~!$LVM!+Iv,!#<OIk!#<O~Q4UQ@KO2eSHw!#<O6K!#<O,x!#<O~!#<OR_!#<OUl!#<O~3XQAb!#<O2EO2SHy!#<O&DO2SHzO6SH{!#<OUv!&df&SH|QH|!#<O_!#5^AM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^CM!#5^W}!#5V'HwQH{!#<ZI}!z,'!#<Z]!y}BN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!y}DN!&r3]SH~QH!&I}%ATQF!&,s~!&,sM!+ZH,!#<eHB4!#<e~Q4UQATO2eSI!%1k6AT!#<e+I1!#<e~!#<eRw!#<eTB5!#<e~3XQAz!#<e2GO2SI!$[?&FFO2SI3O6SI4!#<eU~!&zE&SI5QI5!#<eb!#5iAO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5iCO!#5i^I6!#5a'I0QI4!#<pHI6!z8'!#<p`!z0BP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0DP!z0^!#4a+7QI7!#<{$B8QFL!#<{~!#<{L!+k0,!#<{IS!#<{~Q4UQB8O2eSI8!#<{5B8!#<{,9!#<{~!#<{Q!/e\%!#<{PT!#<{~3XQBJ!#<{2LO2SI:!#<{&KO2SI;O6SI<!#<{TI7!'8:&SI=QI=!#<{e!#5tAQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tCQ!#5tg>!#5l'I8QI<!#=-I>!zC'!#=-c!z;BR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;DR!z;f!#4w+?QI!%BF$Q:IQFP!#=9~!#=9L7!#=9Sh!#=9~Q4UQ:IO2eSI@!#=95:I!#=9,A!#=9~!#=9R\!#=9Ui!#=9~3XQB_!#=92PO2SIB!#=9&OO2SICO6SID!#=9U?!'NE&SIEQIE!#=9h!#6#AS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#CS!#6#oF!#5w'I@QID!#=DIF!zN'!#=Df!zFBT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFDT!zFn!#55+GQIG!#Sb%9QFT!#Sb~!#SbMA!#=OQC0!#Sb~Q4UQB9O2eSI!&pT6B9!#=O,I!#=O~!#=ORs!#=OTC1!#=O~3XQBv!#=O2TO2SIJ!#=O&SO2SIKO6SIL!#=OUG!'df&SIMQIM!#=Ok!#62AU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62CU!#62wN!#6&'IHQIL!#=ZIN!zY'!#=Zi!zQBV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQDV!zQv!#5K+OQIO!#=e$C4QFV!#=e~!#=eLC9!#=eRK!#=e~Q4UQC4O2eSIP!#=e5C4!#=e,Q!#=e~!#=eQ!/Zm%!#=ePL!#=e~3XQCB!#=e2VO2SIR!#=e&UO2SISO6SIT!#=eUO!'{E&SIUQIU!#=en!#6=AW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=CW!#6=~IV!#65'IPQIT!#=pIV!zd'!#=pl!z\BX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\DX!z\~!#5a+WQI!'-m$Q?]QFY!%ex~!%exMe!#={Rc!#={~Q4UQ?]O2eSIX!%QJ6]!#={,Y!#={~!#={RW!#={Ud!#={~3XQCZ!#={2YO2SIZ!#={&XO2SI[O6SI\!#={UW!+::&SI]QI]!#={q!#6HAY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6HCY!#6H~!#6H'^!#6@'IXQI\!#>-I^!zo'O8g040eSI_!+kzK4\!9\@R4!+qHN4!+qHQfvQI_!u&D[!+L&9wQ!;HM'!u;C!9or6w!u;21@fy!+rl+4!9oxIQ!~oU!s%;!#3/>Z!#3/%SI`O2SIaO3SIb!#388Z!#38%SIcO2SIdO3SIe!#3A8Z!#3A%SIfO2SIgO3SIh!#3J8Z!#3J%SIiO2SIjO3SIk!#3S8Z!#3S%SIlO2SImO3SIn!#3\8Z!#3\%SIoO2SIpO3SIq!#3e8Z!#3e%SIrO2SIsO3SIt!#3n8Z!#3n%SIuO2SIvO3SIw!#3w8Z!#3w%SIxO2SIyO3SIz!#4$8Z!#4$%SI{O2SI|O3SI}!#418Z!#41%SI~O2SJ0O3SJ1!#4:8Z!#4:%SJ!s'$3O3SJ4!#4C8Z!#4C%SJ5O2SJ6O3SJ7!#4L&SJ8!#4O&SJ9!#4R&SJ:!$x?'J;!$bn'J<!$M/'J=!$72'J!$6T'SJ!$#i+J@!#Kg'JA!#4j'JB!#;}'J!6<M$!}r9Z!}r:vQ20QJC!}s-!#=NNJCQJ!&AV$O<SJD!se$!#68AJCO8SJE!~Z$4Q!;Qn&QJ!v,$F!#32$QJC!u&$O2SJG!#36$QJCO1SJH!#3:%v!#3:4x!#3:,!:UW5SJIO2SJJO2SJKO2SJLO2SJMO2SJNO2ffQ7tQJDQJNf1!s1$EQJMf0!s1$FQJLg041?SJO!u$-B!#9+$Q!s;0A!#PI$!s;1@!#gP$!s;1?!#~A$!s;1!$<t%!s;1=!$S9$!s;1<!$i@$!s;1;!%#1$!s;1:!%<d$!s;19!%R%$!s;18!%g0$!s;17!%{y$!s;14Q?@QJ6!s;11Q>sQJ3!s;0I}Q>WQJ0!s;1zQ>;QI|!s;1wQ=nQIy!s;1tQ=RQIv!s;1qQ=6QIs!s;1nQ<iQIp!s;1kQ<MQIm!s;1hQ<1QIj!s;1eQ;dQIg!s;1bQ;HQId!s;/!sA&:dQIag042S!s@+!0,Pg:rQ:s!+YE/3AO3SJ!/|MkSJQ!#Lw2F`!/yj%!#Lfi:uQ:v!+Ye/!u:%R!u:kQ3XQ:|!u'$eSJS!#KT%IaO2SJT!#KT%I`O2O6Q!,|S':df0O2Q3!8ed%:dQ3q!s_&!#804[!#J,+2O1!s-%g043eSJU!vS$!s^:\!#>\&JVO2O2Q5N!tL,!s=$WQ3ff2QF`O!#@G&If0Q4f!u'&!s]$6!sZ,!/v2'!7Wc$!/|t%!sl':|O2SJ!,=1%!s;'!7W8%JYQ7TQJWQJX!sA,!7Vt%J!77PBf2!9[X$!7Si$SJZ!7Vq%!7U:,JY!y?e!0%7%!#S,5!/{UD!7SL,!9@q9!-'vW=Q7!/{wQ!8l{'O7Q7?O7SJ[!/{qH!s+$!8Io'fQ;AQ7!7S/&7C!7R}+:TO2!9?m$SJ\!#:p,!/{k%!s+$Df0g044Af!+7I$f<O4SJ]!|}k!s+$O!s+$Pg044^Q2Af1O2SJ^e!u<$!/|?%g045lSJ_Q2A!|n&JTO1O3eO!5o[f;QQ;RQ!#5_n`!#5_3l!#5_p;TQ;UQ!#5Np;V!#5N&!'U4&IdO2SJb!#5N&c!#5N0;H!#5N/;H!#5N@!#X3'!#5N'Q!#5IB!#LT%Jc!#5I0;H!#3C$d!#5I%l!#5I9c!#5I,;!6_w,!7FC$!#5I&!sl&;VO2SJe!#5I%!s;'Y!tO%fQ7TQJdQJe!sA,!7Es%Jd!#5IFJZ!7Eq%!7Dk,Jf!#5?~!#5?E!7CS+!#3`[aQ!#3@<Q!#3-xQ!~z2Q!~u%!z=%JbO1SJg!~xlmQ;n!~xph!~x4w!~xrpQ;q!~xsr!~x'i!~x'gO2SJj!~x'f!~x2!#AH0;!#AHA!#cc'!~xN!#W{$Jk!~x2!#AC%l!~x&w!~x:k!~x/!#AC,!76N$!~x'!sl&;rO2SJ!:?~$!s;,!762$Jn!~x$lQJm!sA,!75~%Jl!~xKrQ;wQ!74v,Jn!~x~!~xGz!~xe}!~x~!~xR!#>o$jO1SJo!~xk<:Q<;!~xpp!~x3G3!~xq<=Q<>!~xr<?!~x'!~?'IjO2SJr!~x'i!~x1<1!~x0<1!~xBZ!~xU!#cJ$Js!~x1<1!~x%t!}Z%G3!~x:s!~x-<!6@5,!6~Y$!~x'!sl&<?O2SJu!~x&!s;'!6~=$Jv!~x$tQJu!sA,!6~1%Jt!~xJ!6~/$!6}%,Jv!~x~!~xF!6{i,!~x[<J!~x~!~xQ!z=%JrO1SJw!~xlVQ<W!~xpx!~x4>!~xrYQ<Z!~xs[!~x'!+jU&ImO2SJz!~x'l!~x2M!~x1M!~xB\!~xU!#nq$J{!~x2M!~x%|!~x&>!~x:{!~x/!60@,!6nd$!~x'!sl&<[O2SJ}!~x&!s;'!6nH$J~!~x$|QJ}!sA,!6n<%J|!~xK[Q<`Q!6m4,J~!~x~!~xGc!~xef!~x~!~xR!z=$JzO1SK0!~xlrQ<s!~xoK1!~x4I!~xruQ<v!~xs!#L`$eSK2!~x'pO2SK3!~x'o!~x2i!~x1i!~xB_!~xU!#z@$K4!~x2i!~x$K5!~x&I!~x9!s]$!~x+!5xK,!6^o$!~x&!sl'<wO2SK6!~x%!s;+!6^S$K7Q7TQK5QK6!sA,!6^G%K5!~xKwQ<|Q!6]?,K7!~x~!~xF!6\#,!~x[=3!~x~!~xR!z=$K3O1SK8!~xk=?Q=@!~xp9!~x4T!~xq=BQ=C!~xr=D!~x':!~x'sO2SK;!~x'r!~x1=6!~x0=6!~xBb!~xU!$,g$K<!~x1=6!~x%=!~x&T!~x:<!~x-=!5hV,!6Nz$!~x'!sl&=DO2SK!3w`%!s;+!6N^$K?!~x$=QK>!sA,!6NR%K=!~xJ!6NP$!6MJ,K?!~x~!~xGL!~xeO!~x~!~xQ!z=%K;O1SK@!~xl[Q=\!~xpA!~x4_!~xr^Q=_!~xs`!~x'B!~x'vO2SKC!~x'u!~x2R!~x1R!~xBe!~xU!$96$KD!~x2R!~x%E!~x&_!~x:D!~x/!5Xa,!6?,$!~x'!sl&=`O2SK!6Zd%!s;+!6>i$KG!~x$EQKF!sA,!6>]%KE!~xK`Q=eQ!6=U,KG!~x~!~xGh!~xek!~x~!~xR!z=$KCO1SKH!~xlwQ=x!~xpI!~x4j!~xrzQ={!~xs!$0|&KJ!~x'yO2SKK!~x'x!~x2n!~x1n!~xBh!~xU!$D]$KL!~x2n!~x%M!~x&j!~x:L!~x/!5Hl,=!$0w-!sl'=|O2SK!;K7%!s;'!6-t%KO!~x$MQKN!sA,2!~x&M!~xK|Q>2Q!6,`,KO!~x~!~xF!6+H,!~x[>8!~x~!~xR!z=$KKO1SKP!~xk>DQ>E!~xp!$=/3Gu!~xq>GQ>H!~xr>I!~x'R!~x'!|<$S!~x'{!~x1>;!~x0>;!~xBk!~xU!$P+$KT!~x1>;!~x%U!~x&u!~x:T!~x->!58w,!5wC$!~x'!sl&>IO2SK!;|Y%!s;+!1O\$KW!~x$UQKV!sA,!5vs%KU!~xJ!5vq$!5uk,KW!~x~!~xGQ!~xeT!~x~!~xQ!z=%KSO1SKX!~xl`Q>a!~xpY!~x3H1!~xrcQ>d!~xse!~x'Z!}d&J0O2SK[!~x'~!~x2W!~x1W!~xA!$h''!~xM!$[S%K\!~x2W!~x%]!}Z%H1!~x:\!~x/!5%&,!5gN$!~x'!sl&>eO2SK!43&%!s;+!#@C%_!~x$]QK^!sA,!5f~%K]!~xKeQ>jQ!5ev,K_!~x~!~xGm!~xep!~x~!~xR!z=$K[O1SK`!~xl|Q>}!~xpa!~x4<!~xq?0Q?1!~xr?2!~x'!,}^&J3O2SKc!#xT&2!~x2s!~x1s!~xB:!~xU!$fz$Kd!~x2s!~x%e!~x&<!~x:d!~x/s!~x,!5WY$!~x'!sl&?!sy$!<3,%!s;+!2yu$Kg!~x$eQKf!sA,!5W1%Ke!~xJ!5W/$!5V%,Kg!~x~!~xF!5Ti,!~x[?=!~x~!~xR!z=$KcO1SKh!~xk?IQ?J!~xp!+v-3HG!~xrLQ?M!~xsN!~x'j!~x'6O2SKk!~x'5!~x1?@!~x0?@!#JlAn!~xT!$rI%Kl!~x1?@!~x%m!~x&G!~x:l!~x-?@!~x-N!~x/!sl&?NO2SK!<:C%!s;+!3dk$Ko!~x$mQKn!sA,!5G<%Km!~xKNQ?SQ!5F4,Ko!~x~!~xGV!~xeY!~x~!~xQ!z=%KkO1SKp!~xliQ?j!~xpq!~x4P!~xrlQ?m!~xsn!~x'rQHQQHR!~e0\!~e1\Q3qQHQO1SKs!~F0HQ!}y-\!}y%!$C}%HP!}y3!t2%!sR'!}q,n!}q/!sd&?nO2SK!$E;%!s;+!55u$Kv!}q$tQKu!sA,!55i%K!$E;J!55g$!54a,K!$E;~!$E;E!53I,!}q\y!}q~!}qR\QKs!}ik@7Q@8!}ip!&sW3HX!}iq@:Q@;!}ir@<!}i'xQHYQHZ!}i0}!}i1}!}i$YO1SKy!}i1Y!}i-}!}i%z!}i&X!}i4Z!}i,}!}i,!4}&$!}i'!sd&@<O2SK{!}i&!s;'!4|f$K|!}i$zQK{!sA,!4|Z%Kz!}iJ!4|X$!4{R,K|!}i~!}iF!4z:,!}i[@G!}i~!}iR}QKy!}ilWQ@X!}ip}!}i4!%&Eq@ZQ@[!}is\!}i'~QHaQHb!}i/@J!}i0@J!}i$aO1SL0!}i1a!}i,@J!}i$L1!}i&!%%03!t2%!sR'!}i,\!}i-!sd'@\O2SL2!}i%!s;+!$DF$L3Q7TQL1QL2!sA,!4k#%L1!}iK\Q@aQ!4iw,L3!}i~!}iGd!}ieg!}i~!}iQ@JQL!$Ngk@xQ@y!}ioL4!}i4h!}ir{Q@|!}is!3n$$eSL5QHiQHj!}i0k!}i1k!}i$iO1SL6!}i1i!}i-k!}i%7!}i&h!}i4j!}i,!3st,!4Yi$!}i'!sd&@}O2SL!=X$%!s;'!4YM%L9!}i$7QL8!sA,!4YA%L7!}iK}QA3Q!4X9,L9!}i~!}iF!4Vy,!}i[A9!}i~!}iRkQL6!}ikABQAC!}ip:!}i4p!}iqAEQAF!}irAG!}i';QHqQHr!}i0l!}i1l!}i$qO1SL<!}i1q!}i-l!}i%!$K;%Hp!}i4r!}i,l!}i,!4I1$!}i'!sd&AGO2SL!$LQ%!s;+!4Hm$L?!}i$=QL>!sA,!4Ha%L!$LQJ!4H_$!4GY,L!$LQ~!$LQE!4FA,!}i\R!}i~!}iRlQL<!}il]QA^!}ip!&\d3Hx!}ir`QAa!}isb!}i'AQHyQHz!}i0K!}i1K!}i$yO1SLB!}i1y!}i-K!}i%C!}i&x!}i4z!}i,!2[e,!488$!}i'!sd&AbO2SL!2bC%!s;+!$Lk$LE!}i$CQLD!sA,!47h%LC!}iKbQAgQ!46`,LE!}i~!}iGj!}iem!}i~!}iRKQLB!}iluQAv!}ip!+vv3I!$3FqAxQAy!}isz!}i'GQI2QI3!}i/AT!}i0ATQ3qQI2O1SLH!}i0I!#rS,AT!}i%I!|S%I!$2G3!t2%!sR'!}i,z!}i/!sd&AzO2SL!<pb%!s;+!4#G$LK!}i$IQLJ!sA+!4#;&LI!}iKzQB0Q!3~3,LK!}i~!}iF!3|s,!}i[B6!}i~!}iQATQL!$U}kBEQBF!}ipL!}i49!}iqBHQBI!}irBJ!}i'MQI:QI;!}i/B8!}i0B8!}i$:O1SLN!}i1:!}i,B8!}i%O!}i&9!}i4;!}i+B8!}i,!3n;$!}i'!sd&BJO2SL!6Ed%!s;+!3mw$LQ!}i$OQLP!sA,!3mk%LO!}iJ!3mi$!3lc,LQ!}i~!}iGR!}ieU!}i~!}iQB8QLN!}ik:MQ:O!}ipR!}i4A!}ir]QB^!}is_!}i'SQIBQIC!}i/:I!}i0:I!}i$BO1SLT!}i1B!}i,:I!}i%!$RQ%IA!}i4C!}i+:I!}i-_!}i/!sd&B_O2SL!$Sg%!s;+!$x~$LW!}i$UQLV!sA,!3a,%L!$SgJ!3a'$!3_},L!$Sg~!$SgE!3^e,!}i\j!}i~!}iQ:IQLT!#<TkqQBr!}ip!&C[3I!%7AqBtQBu!}isv!}i'YQIJQIK!#<T/9!#<T09!}i$JO1SLZ!}i1J!#<T,9!}i%[!}i&!%6B3!t2%!sR'!}i,v!}i/!sd&BvO2SL!&9e%!s;+!3Pw$L]!}i$[QL\!sA,!3Pk%L[!}iKvQB{Q!3Oc,L]!}i~!}iG~!}idC2!#<T~!#<TP9QLZ!}ikC=QC>!}ip!-NN3IQ!}iqC@QCA!}irCB!}i'_QIRQIS!}i/C4!}i0C4!}i$RO1SL`!}i1R!}i,C4!}i%a!}i&Q!}i4S!}i+C!4Ky,!3@B$!}i'!sd&CBO2SL!8A$%!s;+!3?~$Lc!}i$aQLb!sA,!3?r%La!}iJ!3?p$!3>j,Lc!}i~!}iF!3=R,!}i\M!}i~!}iQC4QL!$];kCUQCV!}ipd!}i4Y!}irXQCY!}isZ!}i'eQIZQI[!}i/?]!$:\0]!}i$ZO1SLf!}i1Z!}i,?]!}i%g!}i&Y!}i4[!}i+?]!}i-Z!}i/!sd&CZO2SL!>>k%!s;+!3/Q$Li!}i$gQLh!sA,!3/E%Lg!}iKZQC_Q!3-=,Li!}i~!}iGb!}iee!$:\~!$:\P]QLf!}i%7tQJGQJKQ7t!=3C$QJC!2mO%I`O5Q1R!s=,!2gp$IcO5SLj!s@1!sW%fO5SLk!s@0!2]z$IiO5SLl!s@1M!s@$lO5SLm!s@1i!s@$oO5SLn!s@0!2O1$IrO5SLo!s@1R!s@$uO5SLp!s@1n!s@$xO5SLq!s@0!2@@$I{O5SLr!s@1W!s@$~O5SLs!s@1sQ!$gK$5SL!vP-!21L$J5O5SLuO2SLvO2SLwO2SLxO2SLyO2SLzO2SL{O2SL|O2SL}O2SL~O2SM0O2g047;SM1QJB!6of$!0t[%FYQI`QM1QJA!3f5$!s>'V!s>'@!4\{$!s>'T!s>'?!s>$O!s>'P!s>'>!4]f$!s>'L!s>'=!5<r$!s>'G!s>'<!69-$!s>'E!s>';!5tu$!s>'C!s>':!5uH$!s>'@!s>'9!s>$[!s>'>!s>'8!s>$!t^+=!s>'7Q2?Q4}!s>';!s>'4!sV$!uN'J6!s>'1Q2?Q3n!s>'3!s>&I}!sV$H!s>'0!s>'z!s>$D!s>&I|!s>'w!s>$@!s>'y!s>'t!s>$<!s>'v!s>'q!s>$7!s>'s!s>'n!s>$3!s>'p!s>'kQ2?Q8|!s>'m!s>'h!s>$!xN'Ij!s>'e!s>$s!s>'g!s>'b!s>$!uf'IdQI`g048eSM2!0KC+!:o_$4fQI`Q;8QJQQJSO9Q!<ux+4:ASM3Q!s%'g04:_SM4Q3_!:Hj$M5QM4Q3aQ8nQJgO2SM6!<+/$2Q!sL&hO2SM7!s6&!x}$7KO2SM8!;1@$M9!{C$;<SM:QM4QM6!sY$!s1$8!2on$2O!<wF%fefdO;!tl+Q!tg-!t<'sO2SM;!t:'sQJoO2SM<!tb&SM=Q!tZ%9O2Q!t?&<!t?0s!t?RxO2SM>!t?'xQJwO2SM?!t?+@!t?5?!t?0x!t?R|O2SMA!t?'|QK0O2SMB!t?+C!t?5B!t?0|!t?Q93O2SMD!t?&93QK8O2SME!t?+F!t?5E!t?/93!t?R7O2SMG!t?'7QK@O2SMH!t?+I!t?5H!t?07!t?R<O2SMJ!t?'<QKHO2SMK!t?+L!t?5K!t?0<!t?R!uG$M!t?'@QKPO2SMN!t?+O!t?5N!t?0@!t?RDO2SMP!t?'DQKXO2SMQ!t?+R!t?5Q!t?0D!t?R!v`$S!t?'HQK`O2SMT!t?+U!t?5T!t?0H!t?Q3nO2SMV!t?&3nQKhO2SMW!t?+X!t?5W!t?/3!#3pQ9OO2SMY!uX'OQKpO2SMZ!t?+[!t?5Z!uX0O!t?Q4}O2SM\!t?&4}QKsO2SM]!t?+^!t?5]!t?/4}!uXRWO2SM_!uX'WQKyO2SM`!t?+a!t?5`!uX0W!t?R[O2SMb!t?'[QL0O2SMc!t?+d!t?5c!t?0[!t?R!zS$e!t?'`QL6O2SMf!t?+g!t?5f!t?0`!t?RaO2SMh!t?'aQL<O2SMi!t?+j!t?5i!t?0a!t?R\O2SMk!t?'\QLBO2SMl!t?+m!t?5l!t?0\!t?R!},$n!t?'hQL!~h$o!t?+p!t?5o!t?0h!t?Q2!zd$q!t?&2WQLNO2SMr!t?+s!t?5r!t?/2!zdR2!~W$t!t?'OQLTO2SMu!t?+v!t?5u!t?0!~WR2jO2SMw!t?'jQLZO2SMx!t?+y!t?5x!t?0j!x2RxO2SMz!x2'xQL!|6${!t?+|!t?5{!x20!#@bQ9S!sa%3aQ9SQLfO2SM}!t<+~!t<5}!t<0S!t<67tQLjQM0Q!#MI/nQ!#MI%cQ!#MI/!s>%V!s>'!#MI'!s>%T!s>'!#MI'!s>%P!s>'!#MI'!s>%L!s>'!#MI'!s>%G!s>'!#MI'!s>%E!s>'!#MI'!s>%C!s>'!#MI'!s>%@!s>'!#MI'!s>%>!s>'!#MI'!s>%=!s>'!#MI'!s>%;!s>'!#MI'!s>$J6!s>'!#MI'!s>%3!s>&!#MI+!s>%0!s>'!#MI'!#SY$|!s>'!#MI'!s>%y!s>'!#MI'!s>%v!s>'!#MI'!s>%s!s>'!#MI'!s>%p!s>'!#MI'!s>%m!s>'!#MI'!s>%j!s>'!#MI'!s>%g!s>$2Q1S!&o|%!#Wo&Q;\QJ`QJa!#M%,!zz-=QM5!zw+8!8g]%N!<R#%N1!zm,<Q8n!sO%N0!#K$K@!t+%!sn/?!sn0!|sJC!sn5B!sn0!#J-IF!sn5E!sn/!#I]JI!sn5H!sn0!#I4IL!sn5K!sn0!#HcIO!sn5N!sn0!#H:IR!sn5Q!sn0!#GiIU!sn5T!sn0!#G@IX!sn5W!sn/!#FoJ[!sn5Z!t^0!#:mI^!sn5]!sn/!#EuJa!sn5`!t^0!#=fId!sn5c!sn0!#D{Ig!sn5f!sn0!#DRIj!sn5i!sn0!#D%Im!sn5l!sn0!#CXIp!sn5o!sn0!#C/Is!sn5r!sn/!#B^Jv!sn5u!sn0!zFJy!sn5x!sn0!#AdI|!sn5{!v>0!#7FI~!sn5}!sn0!#@m:kQL~Q!#@m/sQ!#@m%fQ!#@m/!s>%V!s>'!#@m'!s>%T!s>'!#@m'!s>%P!s>'!#@m'!s>%L!s>'!#@m'!s>%G!s>'!#@m'!s>%E!s>'!#@m'!s>%C!s>'!#@m'!s>%@!s>'!#@m'!s>%>!s>'!#@m'!s>%=!s>'!#@m'!s>%;!s>'!#@m'!#kb$6!s>'!#@m'!s>%3!s>&!#@m+!s>%0!s>'!#@m'!s>$I|!s>'!#@m'!s>%y!s>'!#@m'!s>%v!s>'!#@m'!s>%s!s>'!#@m'!s>%p!s>'!#@m'!s>%m!s>'!#@m'!s>%j!s>$!#@U$e!:tb%4fQIfQ;xQJhQJi!#@U8@QM;!z+%!#da$!#@U$2!#@U%3!zU,!;0}$!zU$2!#?eN;O2Q!sn/B!sn0!#?eL!sn3E!sn/!#?eM!sn3H!sn0!#?eL!sn3K!sn0!#?eL!sn3N!sn0!#?eL!sn3Q!sn0!#?eL!sn3T!sn0!#?eL!sn3W!sn/!#?eM!sn3Z!t^0!#?eL!sn3]!sn/!#?eM!sn3`!t^0!#?eL!sn3c!sn0!#?eL!sn3f!sn0!#?eL!sn3i!sn0!#?eL!sn3l!sn0!#?eL!sn3o!sn0!#?eL!sn3r!sn/!#?eM!sn3u!sn0!#?eL!sn3x!sn0!#?eL!sn3{!v>0!#?eL!sn3}!sn0!#?e:lQL}Q!#?e/xQ!#?e%iQ!#?e/!s>%V!s>'!#?e'!s>%T!s>'!#?e'!s>%P!s>'!#?e'!s>%L!s>'!#?e'!s>%G!s>'!#?e'!s>%E!s>'!#?e'!s>%C!s>'!#?e'!s>%@!s>'!#?e'!s>%>!s>'!#?e'!s>%=!s>'!#?e'!s>%;!s>'!#?e'!s>$J6!s>'!#?e'!s>%3!s>&!#?e+!s>%0!s>'!#?e'!s>$I|!s>'!#?e'!s>%y!s>'!#?e'!s>%v!s>'!#?e'!s>%s!s>'!#?e'!s>%p!s>'!#?e'!s>%m!s>$!#?M$h!:qB%4fQIiQ<EQJpQJq!#?M8CQM>!yl%!#{o$!#?M$4!#?M%5!z=,BQ8x!z=&4!#>]N>O2Q!sn/E!sn/!#>]M!sn3H!sn0!#>]L!sn3K!sn0!#>]L!sn3N!sn0!#>]L!sn3Q!sn0!#>]L!sn3T!sn0!#>]L!sn3W!sn/!#>]M!sn3Z!t^0!#>]L!sn3]!sn/!#>]M!sn3`!t^0!#>]L!sn3c!sn0!#>]L!sn3f!sn0!#>]L!sn3i!sn0!#>]L!sn3l!sn0!#>]L!sn3o!sn0!#>]L!sn3r!sn/!#>]M!sn3u!sn0!#>]L!sn3x!sn0!#>]L!sn3{!v>0!#>]L!sn3}!sn0!#>]:mQL|Q!#>]/|Q!#>]%lQ!#>]/!s>%V!s>'!#>]'!s>%T!s>'!#>]'!s>%P!s>'!#>]'!s>%L!s>'!#>]'!s>%G!s>'!#>]'!s>%E!s>'!#>]'!s>%C!s>'!#>]'!s>%@!s>'!#>]'!s>%>!s>'!#>]'!s>%=!s>'!#>]'!s>%;!s>'!#>]'!s>$J6!s>'!#>]'!s>%3!s>&!#>]+!s>%0!s>'!#>]'!s>$I|!s>'!#>]'!s>%y!s>'!#>]'!s>%v!s>'!#>]'!s>%s!s>'!#>]'!s>%p!s>$!#>E$k!:lr%4fQIlQ<aQJxQJy!#>E8FQMA!yT%!$9u$!#>E$!$>3$SN7!y},EQ8|!y}&6!#=UNAO2Q!sn/H!sn0!#=UL!sn3K!sn0!#=UL!sn3N!sn0!#=UL!sn3Q!sn0!#=UL!sn3T!sn0!#=UL!sn3W!sn/!#=UM!sn3Z!t^0!#=UL!sn3]!sn/!#=UM!sn3`!t^0!#=UL!sn3c!sn0!#=UL!sn3f!sn0!#=UL!sn3i!sn0!#=UL!sn3l!sn0!#=UL!sn3o!sn0!#=UL!sn3r!sn/!#=UM!sn3u!sn0!#=UL!sn3x!sn0!#=UL!sn3{!v>0!#=UL!sn3}!sn0!#=U:nQL{Q!#=U-!2M>$FYQIoQ!#=U-!s>&V!s>'!#=U&!s>&T!s>'!#=U&!s>&P!s>'!#=U&!s>&L!s>'!#=U&!s>&G!s>'!#=U&!s>&E!s>'!#=U&!s>&C!s>'!#=U&!s>&@!s>'!#=U&!s>&>!s>'!#=U&!s>&=!s>'!#=U&!s>&;!s>'!#=U&!s>%J6!s>'!#=U&!s>&3!s>&!#=U'!s>&0!s>'!#=U&!s>%I|!s>'!#=U&!s>&y!s>'!#=U&!s>&v!s>'!#=U&!s>&s!s>$!#==$n!:gB%4fQIoQ<}QK1QK2!#==8IQMD!y<%!$Ns$!#==$!$Sz%N!$6I,HQ93!ye&8!#<MNDO2Q!sn/K!sn0!#<ML!sn3N!sn0!#<ML!sn3Q!sn0!#<ML!sn3T!sn0!#<ML!sn3W!sn/!#<MM!sn3Z!t^0!#<ML!sn3]!sn/!#<MM!sn3`!t^0!#<ML!sn3c!sn0!#<ML!sn3f!sn0!#<ML!sn3i!sn0!#<ML!sn3l!sn0!#<ML!sn3o!sn0!#<ML!sn3r!sn/!#<MM!sn3u!sn0!#<ML!sn3x!sn0!#<ML!sn3{!v>0!#<ML!sn3}!sn0!#<M:oQLzQ!#<M/7Q!#<M%rQ!#<M/!s>%V!s>'!#<M'!s>%T!s>'!#<M'!s>%P!s>'!#<M'!s>%L!s>'!#<M'!s>%G!s>'!#<M'!s>%E!s>'!#<M'!s>%C!s>'!#<M'!s>%@!s>'!#<M'!s>%>!s>'!#<M'!s>%=!s>'!#<M'!s>%;!s>'!#<M'!s>$J6!s>'!#<M'!s>%3!s>&!#<M+!s>%0!s>'!#<M'!s>$I|!s>'!#<M'!s>%y!s>'!#<M'!s>%v!s>$!#<5$q!:`b%4fQIrQ=JQK9QK:!#<58LQMG!x|%!$bi$!#<5$:!#<5%;!yM,KQ97!yM&:!#;ENGO2Q!sn/N!sn0!#;EL!sn3Q!sn0!#;EL!sn3T!sn0!#;EL!sn3W!sn/!#;EM!sn3Z!t^0!#;EL!sn3]!sn/!#;EM!sn3`!t^0!#;EL!sn3c!sn0!#;EL!sn3f!sn0!#;EL!sn3i!sn0!#;EL!sn3l!sn0!#;EL!sn3o!sn0!#;EL!sn3r!sn/!#;EM!sn3u!sn0!#;EL!sn3x!sn0!#;EL!sn3{!v>0!#;EL!sn3}!sn0!#;E:pQLyQ!#;E/<Q!#;E%uQ!#;E/!s>%V!s>'!#;E'!s>%T!s>'!#;E'!s>%P!s>'!#;E'!s>%L!s>'!#;E'!s>%G!s>'!#;E'!s>%E!s>'!#;E'!s>%C!s>'!#;E'!s>%@!s>'!#;E'!s>%>!s>'!#;E'!s>%=!s>'!#;E'!s>%;!s>'!#;E'!s>$J6!s>'!#;E'!s>%3!s>&!#;E+!s>%0!s>'!#;E'!s>$I|!s>'!#;E'!s>%y!s>$!#;,$t!:Xz%4fQIuQ=fQKAQKB!#;,8OQMJ!xd%!$uW$!#;,$!${|$SN=!y5,NQ9<!y5&<!#:=NJO2Q!sn/Q!sn0!#:=L!sn3T!sn0!#:=L!sn3W!sn/!#:=M!sn3Z!t^0!#:=L!sn3]!sn/!#:=M!sn3`!t^0!#:=L!sn3c!sn0!#:=L!sn3f!sn0!#:=L!sn3i!sn0!#:=L!sn3l!sn0!#:=L!sn3o!sn0!#:=L!sn3r!sn/!#:=M!sn3u!sn0!#:=L!sn3x!sn0!#:=L!sn3{!v>0!#:=L!sn3}!sn0!#:=:qQLxQ!#:=/@Q!#:=%!s>%!#:='!s>%V!s>'!#:='!s>%T!s>'!#:='!s>%P!s>'!#:='!s>%L!s>'!#:='!s>%G!s>'!#:='!s>%E!s>'!#:='!s>%C!s>'!#:='!s>%@!s>'!#:='!s>%>!s>'!#:='!s>%=!s>'!#:='!s>%;!s>'!#:='!%?E$6!s>'!#:='!s>%3!s>&!#:=+!s>%0!s>'!#:='!s>$I|!s>$!#9}$w!:P2%4fQIxQ>3QKIQKJ!#9}8RQMM!xL%!%/=$!#9}$>!#9}%?O!#95-@!xu&>!#95NMO2Q!sn/T!sn0!#95L!sn3W!sn/!#95M!sn3Z!t^0!#95L!sn3]!sn/!#95M!sn3`!t^0!#95L!sn3c!sn0!#95L!sn3f!sn0!#95L!sn3i!sn0!#95L!sn3l!sn0!#95L!sn3o!sn0!#95L!sn3r!sn/!#95M!sn3u!sn0!#95L!sn3x!sn0!#95L!sn3{!v>0!#95L!sn3}!sn0!#95:rQLw!#950DQ!#95%{!#950!s>%V!s>'!#95'!s>%T!s>'!#95'!s>%P!s>'!#95'!s>%L!s>'!#95'!s>%G!s>'!#95'!s>%E!s>'!#95'!s>%C!s>'!#95'!s>%@!s>'!#95'!s>%>!s>'!#95'!s>%=!s>'!#95'!s>%;!s>'!#95'!s>$J6!s>'!#95'!s>%3!s>&!#95+!s>%0!s>$!#8u$z!:F:%4fQI{Q>OQKQQKR!#8u8UQMP!x4%!%?s$!#8u$@!#8u%AO!#8,-D!x]&@!#8,NPO2Q!sn/W!sn/!#8,M!sn3Z!t^0!#8,L!sn3]!sn/!#8,M!sn3`!t^0!#8,L!sn3c!sn0!#8,L!sn3f!sn0!#8,L!sn3i!sn0!#8,L!sn3l!sn0!#8,L!sn3o!sn0!#8,L!sn3r!sn/!#8,M!sn3u!sn0!#8,L!sn3x!sn0!#8,L!sn3{!v>0!#8,L!sn3}!sn0!#8,:sQLv!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#8,0H!#8,&~!#7m&}!:;:%4fQI~Q>kQKYQKZ!#7m8XQM!%=N,!=0m%N!%W/$SNCO!#6}-H!xE&B!#6}NSO2Q!sn/Z!sn/!#6}M!sn3]!sn/!#6}M!sn3`!t^0!#6}L!sn3c!sn0!#6}L!sn3f!sn0!#6}L!sn3i!sn0!#6}L!sn3l!sn0!#6}L!sn3o!sn0!#6}L!sn3r!sn/!#6}M!sn3u!sn0!#6}L!sn3x!sn0!#6}L!sn3{!v>0!#6}L!sn3}!sn0!#6}:tQLu!#6}/!3gF$FYQJ2!#6}/!s>&V!s>'!#6}&!s>&T!s>'!#6}&!s>&P!s>'!#6}&!s>&L!s>'!#6}&!s>&G!s>'!#6}&!s>&E!s>'!#6}&!s>&C!s>'!#6}&!s>&@!s>'!#6}&!s>&>!s>'!#6}&!s>&=!s>'!#6}&!s>&;!s>'!#6}&!s>%J6!s>$2Q1S!,8\%!%s1&Q?8QKaQKb!#6e8[QMVO!#6e&3!%E<&D!#6e%E!x,,ZQ3!%3<&D!#5uNVO2Q!sn/]!sn/!#5uM!sn3`!t^0!#5uL!sn3c!sn0!#5uL!sn3f!sn0!#5uL!sn3i!sn0!#5uL!sn3l!sn0!#5uL!sn3o!sn0!#5uL!sn3r!sn/!#5uM!sn3u!sn0!#5uL!sn3x!sn0!#5uL!sn3{!v>0!#5uL!sn3}!sn0!#5u6!#5l-!3vP$FYQJ5!#5l/!s>&V!s>'!#Ek'O!#5l&5!#5l/!s>&P!s>'!#Ek'O!#5l&5!#5l/!s>&G!s>'!#Ek'O!#5l&5!#5l/!s>&C!s>'!#Ek'O!#5l&5!#5l/!s>&>!s>'!#Ek'O!#5l&5!#5l/!s>&;!s>$!#5T$4!9yq%4fQJ5Q?TQKiQKj!#5T8^QMYO!#5T&9O!#5T%!?N{$SNG!wd,]Q9O!wd&F!#4dNYO2Q!sn/`!sn/!#4dM!sn3c!sn0!#4dL!sn3f!sn0!#4dL!sn3i!sn0!#4dL!sn3l!sn0!#4dL!sn3o!sn0!#4dL!sn3r!sn/!#4dM!sn3u!sn0!#4dL!sn3x!sn0!#4dL!sn3{!v>0!#4dL!sn3}!sn0!#4d5!6:_:QJ!:wi$JHQJJ!&7e/?\!0V3-!&7j0!54S$F<O5SNH!s@0!5$3$E]O5SNI!s@1k!sZ$?O5SNJ!s@1l!s@$BO5SNK!s@1K!s@$DO5SNL!s@0!4lG$FFO5SNM!s@0!4gL$2MO5SNN!s@0!4bQ$6JO5SNO!sZ19!sZ,P!s@0!4S9$FUO5SNQ!uw-]!s=$XO5SNRO2SNSO2SNTO2SNUO2SNVO2SNWO2SNXO2SNYO2SNZO2SN[O2!#97/!40x$FY!?+:'!#9<-!sC&V!sC0!#9A&!sC&T!sC0!#9F&!sC&P!sC0!#9K&!sC&L!sC0!#9P&!sC&G!sC0!#9U&!sC&E!sC0!#9Z&!sC&C!sC0!#9_&!sC&@!sC0!#9d&!sC&>!sC0!#9i&!sC&=!sC,!#9V$!9p'&!zc,Q?tQKqQKr!#9[8aQM\O!#9[&4!9WR%N\!#9[%]!|[,`Q4}!|[&\!#8kN\O2Q!sn/c!sn0!#8kL!sn3f!sn0!#8kL!sn3i!sn0!#8kL!sn3l!sn0!#8kL!sn3o!sn0!#8kL!sn3r!sn/!#8kM!sn3u!sn0!#8kL!sn3x!sn0!#8kL!sn3{!v>0!#8kL!sn3}!sn0!#UH9NHQN[!#4I/!4>g$FYQF<!#4D/!s>&V!s>'!#FZ'!s>%T!s>'!#FZ'!s>%P!s>'!#FZ'!s>%L!s>'!#FZ'!s>%G!s>'!#FZ'!s>%E!s>'!#FZ'!s>%C!s>'!#FZ'!s>%@!s>'!#FZ'!s>%>!s>$!#3R$8!9`]%4fQF<Q@BQKwQKx!#3M8dQM_O!#3M&9!:{o%N^!#3M%_!w=,cQ9W!w=&^!~]O_O2Q!sn/f!sn0!~]M!sn3i!sn0!~]M!sn3l!sn0!~]M!sn3o!sn0!~]M!sn3r!sn/!~]N!sn3u!sn0!~]M!sn3x!sn0!~]M!sn3{!v>0!~]M!sn3}!sn0!~];IQNZ!~]1[!~]&E]!~]1!s>%V!s>'!~]+!s>%T!s>'!~]+!s>%P!s>'!~]+!s>%L!s>'!~]+!s>%G!s>'!~]+!s>%E!s>'!~]+!s>%C!s>'!~]+!s>%@!s>$!~E%9!9O^%4fQE]Q@bQK}QK~!~E9gQMbO!~E+[!~E&!&:u$SNaO!}U/[!v}&`!}UObO2Q!sn/i!sn0!}UM!sn3l!sn0!}UM!sn3o!sn0!}UM!sn3r!sn/!}UN!sn3u!sn0!}UM!sn3x!sn0!}UM!sn3{!v>0!}UM!sn3}!sn0!}U;JQNY!}U1`!}U&F?!}U1!s>%V!s>'!}U+!s>%T!s>'!}U+!s>%P!s>'!}U+!s>%L!s>'!}U+!s>%G!s>'!}U+!s>%E!s>'!}U+!s>%C!s>$!}=%:!9=L%4fQF?QA4QL4QL5!}=9jQMeO!}=+`!}=&b!}=&cO!|M/`!ve&b!|MOeO2Q!sn/l!sn0!|MM!sn3o!sn0!|MM!sn3r!sn/!|MN!sn3u!sn0!|MM!sn3x!sn0!|MM!sn3{!v>0!|MM!sn3}!sn0!|M;KQNX!|M1a!|M'B!|M1a!|M'B!|M1a!|M'B!|M1a!|M'B!|M1a!|M'B!|M1a!|M'B!|M1a!|M'B!|5';!9'8%4fQFBQAMQL:QL;!|59mQM!&@y%!&JP$!|5%d!|5&e!{E0a!vM&d!{EOhO2Q!sn/o!sn0!{EM!sn3r!sn/!{EN!sn3u!sn0!{EM!sn3x!sn0!{EM!sn3{!v>0!{EM!sn3}!sn0!{E;LQNW!{E1\!{E'D!{E1\!{E'D!{E1\!{E'D!{E1\!{E'D!{E1\!{E'D!{E1\!{E'D!{,'<!8o[%4fQFDQAhQL@QLA!{,9pQMk!{,,!:Ng%N!@AP%Ng!z=0!#Zj%Nf!z=OkO2Q!sn/r!sn/!z=N!sn3u!sn0!z=M!sn3x!sn0!z=M!sn3{!v>0!z=M!sn3}!sn0!z=;MQNV!z=1h!z='F!z=1h!z='F!z=1h!z='F!z=1h!z='F!z=1h!z='F!y}'=!8[B%4fQFFQB1QLFQLG!y}9sQMn!y},!&n%%N!>xC%Ni!y50!#6U%Nh!y5OnO2Q!sn/u!sn0!y5M!sn3x!sn0!y5M!sn3{!sn/!y5N!sn3}!sn0!y5;NQNU!y502!#\H&2M!y50!s>&V!s>'!y5'!s>&T!s>'!y5'!s>&PQ2Mg04;YSNjQ!-D/$!#ls&QFKQBPQ!@4`%wQE!8/i$Q1!@4h&3af0!44s$NkQ2MO!@4s%SN!4]f&2MO2SNmQFJg04=JSNnp!46{$p+01RO3O6QLLQLMO:!xz:q!z$+2!#[s&!&]~$SNp!y8/2!#TS&o!y8OqO2Q!sn/x!sn0!y8M!sn3{!sn/!y8N!sn3}!sn0!y8;OQNT!y81!$&6&6J!y81!$&6&!s>&!y8+!$&6&6JQNjQ!-J9$!#rN&QFOQBe!xs,93!xs2NkQ6J!xi'!xf&6JO2QFNQ!x^&93!x^-RQLS!x^9yQMt!x^,!$$W&q!x^&r!wn0!#wW&q!wnOtO2Q!sn/{!sn/!wnN!sn3}!sn0!wn;PQNS!wn1j!~$:j!~$,NjQ!-N~$!#vd&QFSQB|!}K-!@V'$QNlQNmQFR!w:'EC!w:-XQLY!w:9|QMw!w:,j!w:&s!w:&t!vJ0j!uZ&s!vJOwO2Q!sn/}!sn0!vJ;QQNR!#;[0!&+`$YQFU!#:S&A!7\J%4fQFUQCHQL^QL_!#:S8~QMz!u]+9!&&8&!&gw&!#78,!%qm&u!$4,9!tI%B!7BU%4fQFXQC`QLdQLeO9!#~e:HeQ7t!-V7&JIQ7!@5`+fvQ2PO2SNv!@5],SN!@55/fvQ2RO2SNxQ1GQFQO1SNyO3SNz!sL3nO2SN{!5G9%FWQ!4EC%Q4vO2O1SN|O3SN}!s\3ZO2SN~Q1G!@g{$O0O3S!4qL+!sL'\O2SO2!t&%!~5%a!s{$O3O3S!-Z[%!sU-_O2SO5!tY-H!tY0O6O3SO7!s\3bO2SO8!u]$MO1SO9O3SO:!sL3eO2SO;!sL$HO1SO<O3SO=!sL3hO2SO>!u#-ES!tI%?O3SO@!sU3kO2SOA!sU/T!sU%BO3SOC!sU3KO2SODQ1G!4K<'1SOEO3SOF!sQ3NO2SOG!t}$UO1SOHO3SOI!sL3pO2SOJ!sL$XO1SOKO3SOL!sI0IO2SOMQ1GQ2?O1SONO3SOOO2SOPO2SOQO2SORO2SOSO2SOTO2SOUO2SOVO2SOWO2SOXO2SOYO2SOZO2g04>lSO[Q1=QNv!4J%-4Z!4J%-O\g04?JSO]QE!/'Y'1!zn+frQ2PO!=~m$=!{+,2SO^O6QNwQ!@<I+1S!@<H0!{Y,pB012MQO^Q1@fw!t3$f0O6i2X1!'AL$X!~w$zQOZQ!u$&!@7P&O\Q!th&!-8r$1QNyfrQ2R!tb+NyO2SO_O6QNz!t\&Ny!tV/Ny!tP,_!tP&R!tP%!tK-}QOY!tK'{!tK4n!tK'|frQ2n!tK,|O2SO`O6QN}!tK'|!tK0|!tK,`!tK&n!tK3O1QOX!tK'~!tK4!'`'$1QO0frQ2Z!tK+O0O2SOaO6QO1!tK&O0!tK/O0!tK,a!tK&Z!tK44QOW!tK&!~a%!tK0\!tK'3frQ2\!tK,3O2SObO6QO4!tK'3!tK03!tK,b!tK&\!tK47QOV!tK'5!tK4_!tK'6frQ2_!tK,6O2SOcO6QO7!tK'6!tK06!tK,c!tK&_!tK4:QOU!tK'8!tK4b!tK'9frQ2b!tK,9O2SOdO6QO:!tK'9!tK09!tK,d!tK&b!tK4=QOT!tK';!tK4e!tK'<frQ2e!tK,<O2SOeO6QO=!tK'<!tK0<!tK,e!tK&e!tK4@QOS!tK'>!tK4h!tK'?frQ2h!tK,?O2SOfO6QO@!tK'?!tK0?!tK,f!tK&h!tK4CQOR!tK'A!tK4k!tK'BfrQ2k!tK,BO2SOgO6QOC!tK'B!tK0B!tK,g!tK&k!tK4FQOQ!tK'D!tK4K!tK'EfrQ2K!tK,EO2SOhO6QOF!tK'E!tK0E!tK,h!tK&K!tK4IQOP!tK'G!tK4N!tK'HfrQ2N!tK,HO2SOiO6QOI!tK'H!tK0H!tK,i!tK&N!tK4LQOO!tK'J!tK4p!tK'KfrQ2p!tK,KO2SOjO6QOL!tK'K!tK0K!tK,j!tK&p!tK0!tB&M!tB4I!tB'NfrQ2I!tB,NO2SOkO6QOO!tB'N!tB0N!tB,k!tB&I!tB/!#C38O4O4!#C0%e!-rB$fpf1g04@Tf1Q2qQ2qQ60f0O5O2i2Y2Hr!t3$Y!s+$0!sr5i2Z4HAF!'Vh$Zi2[4HDI!s4%[i2\4HAF!5t4$\i2]4HDI!s4%!'VJ$Z!sN%!sF%!s>~!s>~!s>{i2^3HB!vg%^i2_3HB!vX%_i2`3Hms!s3$`!s+$Vi2a4__rc!s4$!AJo$`i2b4Hinv!s4$b!?>w$n211100001012!s/$0!']s$Vi2c3Hf!xZ%c!sSEd2H!CAi$d!sRC!s+$2!sL'0!sL-123000i2e1e!u-$ei2f5Hacc!uQ%fi2g4Hac!uK%gi2h4Hsok!s4$hi2i3Hfb!s3$ii2j3Hv!s3%ji2k5Hpin!sk%ki2l4Hsc!vf%li2m4Hsc!vg%mi2n2M!s2%ni2o3A0!sM%oi2p3U!'^u%pi2q3U2!|b%qi2r3U2!@m;$ri2s3U2!4^u$si2t3U2!4K|$ti2u3U2!AFF$ui2v3U2!t%%vi2w3U2!tC%wi2x3U1!AGT$xi2y3U1!'`4$yi2z2U!s?%zi2{2U!s>%{i2|2U!sq%|i2}3US!s?%}i2~3G2'!s3$~i303G1!s3$30i312G2pB0131i322G1!s2$!wY,0!x#5212Si332SB!sj$3i343_H3!s_$4i353SST!s3$5!xG7!yA0363_H!tM%6!sSE73_H!tn%7!sSE83_H!s3$38!sSE92_H!sR$9!sRE:3SSS!sS$:!sSE;3RTC!sS$;!sS?2!{r&34i3<2A6!s2$<!wK?!|L'!vV-!sL?7!sLH!vHD!vBK=2A!wo%=!sRE>2A!wn%>!v@Ci3?3HHI!z4$?i3@3Hfl!s3$@i3A3HKF!s3$Ai3B3HIN!sz$Bi3C4HOU!zO%C!u|Ci3D5Hstrm!sU$D!u3EE3HPB!sS$E!sSEF3HHD!sS$F!sSEG3HP!w6%G!sSEH2HW!sR$H!sREI2H!z}%I!sREJ3Hsp!sS$J!wcEK3_H7!sS$Ki3L4HGR!ve%Li3M2MF!s2$M!tBEN3_H!{g%N!sSEO3_H5!sS$O!sSEP3_H4!sS$P!sSC!y?C!sl$4!sLH!}WDi3Q2Zs!sR$Q!sxH!#5TC!sL$!~'f!#4E-R2MP!s2$R!w/ES2M!yy%S!tRH6!sLH!ul~!ul1!u:%T3Hsc!sS$T!sS'1!{a<U4El!A%a$3Ui3V3Eh!s3%!y^Di3W3Ew!sS%W!sSEX3HRZ!sS$X!sSEY2H!#4I$Y!u7+0!u7;Z3HA!#6=$Zi3[3HD!#6d$[i3\2P!#7q$\i3]2P!#=C$]i3^3P1!s?%^i3_3P1!tF$3_i3`4reg!uI%`o").
Qed.

End Walk.
End FXG.
