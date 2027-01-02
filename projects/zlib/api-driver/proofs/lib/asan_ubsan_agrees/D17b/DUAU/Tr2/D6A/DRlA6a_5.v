(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*                           (Both/ layer, deflate half;                                         section 3):
   deflate_rle on the patched checksum_fuzzer_dsl BOTH image, the run's join and the no-run test, from the ASan text
   D6A/DRlA6a_5.v (      's). join_blkR: f + 0x5d8 -> match_length := min (scan end - strstart, lookahead), then the
   match tally f + 0x3b4 or the literal f + 0x5fc. norun_blkR: f + 0x3a0 -> the same two by match_length. Both: the
   length is in a3. Paths checked by b4_path5 3f31b197 (                                   *.tsv, EV-norun-*.tsv).
   Kit: Both/D6A/DRlA6a_1. *)
(* RETARGET     (                               ,                ; decscan r17 hits decided by                   +               ):
   D1 HIS 1, D2 FRi 1: the 11-15 image range and its shadow written in DECIMAL -> the AU image by name (the AU kit
   DeflKitF6a.dkf_open / dkf_imgsh forms). Kept as VALUES (they stand in the ASan twin too): the 2 ^ 16 and 2 ^ 16 + 1
   bounds and `change (2 ^ 16) with ..`. *)
(* PROOF-ONLY (                               ): the HIS lia trap (                ;                frisN form): Local Ltac hisN casts
   HIS to numerals by vm_compute, and the access hook's image-shadow branch uses `let F := hisN in acc_div F`. No statement changes. *)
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
Ltac2 kr_t_DRlA6a_5 () := KReplay.lz_vm "#%7AC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DRlA6a_1<DRLE_FRAME6a!t/w9!t/&!t+p:!v5&A6a4AF!u/y4SPLL!t#w6SREGSR!zl25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!}K>Z01C!{Gx?ds_match_length!tR@2!tRy<ds_lookahead!v?<3mul!tNy9ds_w_sizeC9!t-Z2E17BitsLib2BR!yqn6Segs6a8s6a_segs!#4/xFd!vxy>ds_lit_buf!v}$!u3xRZ!y,~indow!t-y7ds_prev!t+}!|^$!t+|strm!#5@72eq!#=H-!#3O50!#3O|hash!~&$!ti:x00I!~D[4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#A;C!#BP,!uH-4True01!#3yt7s6a_romC>!t$l!#;n&53FXG4Walk6ml_pcR!#<zv3K34!wbfgetr!#8e^:SymEx2Expr2zw!#9Wf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!~Bl9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#Fh7notK!#NoB2!vDf5cell!xyi8p!#>&%!u/<3nat!#R/-!sE7!#Hsl6ZIface7arr_len!s~xge!#3Kh6p!#@V$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_input!#;Cm<DeflBlkApi6a:zsl_outA!#SKo!#HG+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#Qw<sub!tDx<region_facts!tM=pow!sC=ad!#T$<2lt!{Yh6zp_out!t6<6of_natC!#91;!#WI$!#JZx:cs_out_!#NO{<cs_avail!#CCc!vn'5zp_in!t|y8cs!#4Ls!zp,5dsh_K!t%x9dsh_flush!#bsx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!#3&%s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#F%d!|-'8z!#Fw&!#PmmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#M775proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOT!#N_;4list02I!u>_5!t;$4cell00K!spk1C!#a2?7Z_to_bv!xEq5!vO$!vLB1!wqw;rt_!sV$mem!t-w:rt_l!#:8$!#Vbe!wi$!}ar7A_SHGOT!s}wVAR!#93rSHB!#I&;4lxor!#y'?3!#K;<div!xon7TrApi6a6ubt_S8!#F7xUBT_!#M@<6modulo!#A>_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_ao!w?x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#<j2Peano2lt!siB5mkrelI!#`w?!$'N34Znat5Nat2Z6inj_ltK!#uq:1!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!{+;>pow_po!tX'I!#s}<!$-M<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$8==!#:u$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4fin!#i3_:FillWinMem5apar!#^L,5Lists7ListDef3nth!uj=prod00!#8+d!#db%_free:zr_!#VD%K!tGA!#Deo!$;b'TREGS!#~iw5FRET!t$o4DS6aAds6a!$;c/!#5:;8leb_spec!x@<8BoolSpec!#6$=3lebK!yE:6Forall!#Ln]2E16!$$Z$8sidecon!yx_!st/c_deno!#dB_9!sr%Tac3mkE!#gh;3app!t5i6NoVa!#yr`!ss,2F0!usjF0'K!xOo5!st_!$-y,4expr0:!stp3!stp2!stp1!wLp1!#:[A2K!$Ti?5Instr;branch_!sx$!sXU6!#IMn!#Ph$Sym6sh0_rd!#Bn?2!#BPE8!sJF5!#@LH3!#A>D!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$@y8or!$@'f3rdnC!|ii2ed!$2uC1!$]\:?!s<26BvBase=bytes_le_to_Z!#7+h=symex_read_le!#g$78eq_ind_r!zRI1!#>2;9mod_small!#R4A9and_morph!sOB6eq_if!$7@88!#S`$f!t;C6mkapp2!sLB3in!#T}68ZifyInst7Inj_Z_Z!#T^Dapp!#A/B1!#@9e9scs!#@:n=!tj%_of_rev!#V/73and!u2a!t=,7pins_okI!#;0n!#Q86!#TF:3!{TD5Psatz!#5Q7!sO84!#54=3Pol!#QiE!sp&2!u>N!sRO!#S]E5!#5vjvv!y?i8vb_go!#F]k8f!sup7rg!su$!#L8e6!#R-$!#r&]!sr5!#7R<7div_mo!#ge<=mod_pos_boun!sMBneg!sM25!#6<$PreOmega1Z;div_0_r_ext!sL>mod!sL'!|;K5!sOK7!#@vE7!#?e75False!#Ppg7flat_ok!#O}<s!#ZS`!xp'sok!t5@fs!#9/i8!{i&!|`]!$\y,6acc_in!sqg<rng_acc_litZ!$[?~k4FRsd!t0~lk3FR!#4__7!wt%F7accs_ok!srg8run_accs!#^DwdrlCA!z_i;entry!${<$!uog<symexF!#fi$!#7Se9sym!$}&%1!#9>fs!uf$!$gA]!ti8!#5Sf3run!$jj=N00!$,T@;bv_unsigned!sPA5bv_eq!#7Vfreg!|@c!w_+_reg!#?_i6reg!#6#^!#@T0chang!$`1`!st-sr_pi!$c]`!vQ&5sr_i!#;Uginv!x4i4s_pc!snf9mem!#N~d!vF+_log!{yA4BvWf!#~G9x01!#Uq;tra!x:h6sr_get".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DRlA6a_1.
Import DRlA6a_1.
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
Local Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FRAME6a.
Local Abbreviation FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.dkf_imgsh _ _ _ _ _ _ _ HF.
Local Ltac hisN := let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) in let b := eval vm_compute in
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) in constr:(HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b).
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4944) 4944.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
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
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.sh_apartS a lo hi _ _ _ _ H1);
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
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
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
Local Ltac obF_acc_pre :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac scm6 :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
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
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.land7_kS by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.mod8_offS by assumption; reflexivity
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FRAME6a in H.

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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FR6a; lia)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FRAME6a in *;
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

Local Abbreviation FRMSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.HREGSL S sp).
Local Abbreviation FRETR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRETR S sp).
Local Abbreviation FREGSR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FREGSR S sp).
Local Abbreviation TREGSR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.TREGSR S sp).
Local Abbreviation SREGSR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SREGSR S sp).
Local Abbreviation LREGSR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.LREGSR S p sp).
Local Ltac k34 Hfr := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34;
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity].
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
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRMSL in F;
  destruct F as (F200 & F192 & F184 & F176 & F168 & F160 & F152 & F144 & F136 & F128 & F120 & F112 & F104);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SPLL in K;
  destruct K as (K64 & K56 & K32 & K88 & K96 & K40 & K48 & K16 & K8 & K24 & K80 & K72).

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
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.DRLE_FR6a; lia)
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
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SPLL; repeat split; frame_cells|];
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

(* both: the dispatch registers (SREGSR) as pins, a2 = lookahead (var 35) *)
Definition JPINSR : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5904));
   (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat)].

(* the run the scan found, capped by lookahead (D6P/DeflRle6p_2.mlc) *)
Definition mlcR (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (sc : Z) : Z :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? sc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X else sc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X.
Definition ml_pcR (ml : Z) : word :=
  if 3 <=? ml then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x3b4)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5fc)) : word).

(* a run with the store match_length := v *)
Local Ltac j_fin HDI HAF X :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchLength]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
                    | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SREGSR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.TREGSR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRETR; repeat split; reg1 HR Hfr|];
    split; [k34 Hfr | reg1 HR Hfr]
  end.

(* case cut of join_blkR (speed): one run per helper; statement = join_blkR's + the case premise *)
Lemma join_blkR_c1 : forall regs m1 m X sc,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + sc) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 < 2 * ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 3 <= sc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < sc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (ml_pcR (mlcR X sc)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length X (mlcR X sc)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ SREGSR R X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mlcR X sc).
Proof using All.
  intros regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc JCase. open_m HDI HAF HSPL.
  pose proof HRG as (((Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2) & Q6 & Q7 & Q28) & Q12).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (amem_bndS _ _ AM2) as B2.
  unfold ml_pcR, mlcR.
  destruct (Z.ltb_spec (ds_lookahead X) (sc - ds_strstart X)) as [Lc|Lc];
    [ destruct (Z.leb_spec 3 (ds_lookahead X)) as [L3|L3]; [| exfalso; lia]
    | exfalso; clear - JCase Lc; lia ].
  clear JCase.
  run_gen_open (JPINSR ++ [(14, EAdd (EAdd (EVar 37%nat) (EVar 36%nat)) (ELit 258)); (11, EAdd (EVar 37%nat) (EVar 38%nat))])
    30%nat [false; false; true] [RVal (ELit 0)]
    [(35%nat, 65537); (36%nat, 65536); (37%nat, 2 ^ 63); (38%nat, 65536)]
    [ds_lookahead X; ds_strstart X; W; sc].
  6: (obF_acc_pre).
  6-7: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  6-7: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  1-4: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  j_fin HDI HAF X.
Qed.

Lemma join_blkR_c2 : forall regs m1 m X sc,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + sc) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 < 2 * ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 3 <= sc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X = sc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (ml_pcR (mlcR X sc)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length X (mlcR X sc)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ SREGSR R X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mlcR X sc).
Proof using All.
  intros regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc JCase. open_m HDI HAF HSPL.
  pose proof HRG as (((Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2) & Q6 & Q7 & Q28) & Q12).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (amem_bndS _ _ AM2) as B2.
  unfold ml_pcR, mlcR.
  destruct (Z.ltb_spec (ds_lookahead X) (sc - ds_strstart X)) as [Lc|Lc];
    [ exfalso; clear - JCase Lc; lia
    | destruct (Z.leb_spec 3 (sc - ds_strstart X)) as [L3|L3]; [| exfalso; lia] ].
  destruct (Z.eq_dec (ds_lookahead X) (sc - ds_strstart X)) as [Le|Ln]; [| exfalso; exact (Ln JCase)].
  clear JCase.
  run_gen_open (JPINSR ++ [(14, EAdd (EAdd (EVar 37%nat) (EVar 36%nat)) (ELit 258)); (11, EAdd (EVar 37%nat) (EVar 38%nat))])
    30%nat [false; false; true] [RVal (ELit 0)]
    [(35%nat, 65537); (36%nat, 65536); (37%nat, 2 ^ 63); (38%nat, 65536)]
    [ds_lookahead X; ds_strstart X; W; sc].
  6: (obF_acc_pre).
  6-7: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  6-7: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  1-4: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  j_fin HDI HAF X.
Qed.

Lemma join_blkR_c3 : forall regs m1 m X sc,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + sc) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 < 2 * ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 3 <= sc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 ->
  sc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (ml_pcR (mlcR X sc)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length X (mlcR X sc)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ SREGSR R X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mlcR X sc).
Proof using All.
  intros regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc JCase. open_m HDI HAF HSPL.
  pose proof HRG as (((Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2) & Q6 & Q7 & Q28) & Q12).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (amem_bndS _ _ AM2) as B2.
  unfold ml_pcR, mlcR.
  destruct (Z.ltb_spec (ds_lookahead X) (sc - ds_strstart X)) as [Lc|Lc];
    [ exfalso; clear - JCase Lc; lia
    | destruct (Z.leb_spec 3 (sc - ds_strstart X)) as [L3|L3]; [| exfalso; lia] ].
  destruct (Z.eq_dec (ds_lookahead X) (sc - ds_strstart X)) as [Le|Ln]; [exfalso; clear - JCase Le; lia |].
  clear JCase.
  run_gen_open (JPINSR ++ [(14, EAdd (EAdd (EVar 37%nat) (EVar 36%nat)) (ELit 258)); (11, EAdd (EVar 37%nat) (EVar 38%nat))])
    30%nat [true; false; true] [RVal (ELit 0)]
    [(35%nat, 65537); (36%nat, 65536); (37%nat, 2 ^ 63); (38%nat, 65536)]
    [ds_lookahead X; ds_strstart X; W; sc].
  6: (obF_acc_pre).
  6-7: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  6-7: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  2-4: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  j_fin HDI HAF X.
Qed.

(** * The join: f + 0x5d8 -> match_length := mlcR (both: a3 = 258 + scan - strend in 32 bits, then capped by
    lookahead in a2), then the match tally f + 0x3b4 or the literal f + 0x5fc. both: the run's length stays in a3 *)
Lemma join_blkR : forall regs m1 m X sc,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + sc) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 < 2 * ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 3 <= sc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (ml_pcR (mlcR X sc)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length X (mlcR X sc)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ SREGSR R X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mlcR X sc).
Proof.
  intros regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc.
  destruct (Z_lt_le_dec (ds_lookahead X) (sc - ds_strstart X)) as [JCase|JCase].
  - exact (join_blkR_c1 regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc JCase).
  - destruct (Z.eq_dec (ds_lookahead X) (sc - ds_strstart X)) as [JEq|JNe].
    + exact (join_blkR_c2 regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc JEq).
    + exact (join_blkR_c3 regs m1 m X sc HDI HAF HSPL HRG Q14 Q11 Hla Hs1 Hs258 Hsc ltac:(clear - JCase JNe; lia)).
Qed.

(** * The no-run test: f + 0x3a0 -> the literal f + 0x5fc (match_length < 3) or the match tally f + 0x3b4,
    a3 = match_length *)
Lemma norun_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> SREGSR regs X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length X <= 258 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x3a0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (ml_pcR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length X)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SREGSR R X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length X).
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_5 ()) [] "#2NUp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008MS1Ef2f1f0O<g009kS1F!s]:Q1DQ1Ef2O8g00;FS1G!sO%5flush!sI$f3O4g00<_S1H!sC%2spf6!s=&>:S1Ig00>US1Jg00?1S1Kg00?OS1Lf4O1O2Q1JQ!s2%g00A5S1M!vW$1Q!v?%N!uy%OO2O2Q1I!sT$Kg00ASS1Pf5!sh+!s2$g00C6S1QQ!sk&!wD&Rg00CSS!tk$dsO1O2S1TO2O2f5Q!v]H!u~&8f7f6O<Q!uI$E3S1Ug00F:S1V!t?'!s%21!s/-!s%5!sA+!tu&WO1S1XO1S1YO1!s$/S1Z!s71!s;%[!tD:!s{%ZO1S1\!s\5]!tz=!sT6^g00GU!v5=O6S1_!vZ1Q1Qg00HmS1`!w6&!t@$!{i$aO2S1bf8f7O;!ve%JRS1c!wIM9f8g00KjS1df7!x_$MJS1e!s2&NhS1f!s2&PFS1gf7O1O?!t8%QdS1hg00R>S1iQ1Sf7O1Q!y&,3!yt$hQ1ig00R\S1j!sG%j!sG-hQ1iQ1`!s?%!uT'O3O2O2O2g00T?S1kQ1>!s%$Ig00TYS1lQ1Vp,3RNGg00UgS1mp,2fxf<g00VnS1nQ1<!wZ-1!s+4!y_5!s/+!vs$oO1S1pO1S1qO1S1r!x$%s!x5/t!xF3ug00WQS1vO3S1wf:g00WmS1xO5Q!tn'0g00YGS1yQ1Lf9O1O1f:Q1xO5O4!vI$!~M-0f9!s;$g00ZkS1zf<f0O2!vN$=g00\CS1{f0Q1nQ15!ua$1Q!{T%|O1Q!tR%}O2S1~g00]JS20!tA+!v{'i201RpB0120O2f0Q1UQ1VQ1[Q1]Q1^Q!zB5bf:f9!y{$Q!yvO<f;Q1df:O1Q1e!s,%f!s,%gf:!yb&!xv'S!s?%!yX6Q1j!sB%!yS7:!yS7!tvS=f<Q1df;!tv%!s,$f!s,%gf;!tv4;!tv>;!tv;;!tv5Q!{D-Q!{?-!yJ+@Q1wf>Q!y^1Q!yY%=!yY$>!yY<=!s;&zf@!yT,Q1~Q!x}%=!x}/!xx/!vTN?f>Q1df=!vT%!s,$f!s,%g!t-$!vT1>!vT>>!vT;>!vT7!s{-?!s{>?!s{;?!s{3!wODDQ1wfB!wO9A!wO$B!wO<A!wO+D!wO7A!wO;!uY'A!uY>B!uY;B!uY5!s]-C!s];C!s]1!v6DHQ1wfF!v69E!v6$F!v6<E!v6+H!v67E!v6AjfE!u;;F!u;1g00^T!#55CHfGf=!#?s&__S21!sY/f!u0&1pfGO8!sK%a0S22Q1V!sB%fG!#7Y&b@S23fGO1!s5%c]S24!sM'p!sM,dlS25!tY+fH!xH$g00f9S26!sz%g00gCS27!xc%26fHg00hQS28p,1pO1Q1bO3!#8b$idS29!uy$A!sw&0O1g00j=S2:Q1@O1S2;O3O1S2<Q!sP'fJf1O1Q!s?%!#G6$i211xpB1121!w@%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!xL%23fH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!{/DMQ1wfK!{/9J!{/$K!{/<J!{/+M!{/7J!{/:!vl2K!vl+J!vl/L!vl$K!vl+K!vl/L!sV$K!vl5L!v[+L!vl3L!vlAN!vlH!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!xXDQQ1wfO!xX9N!xX$O!xX<N!xX+Q!xX7N!xX;!vJ$O!vJ$N!vJ+O!vJ/P!vJ$O!vJ5P!v9+P!vJ3P!vJAR!vJF!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!wyDUQ1wfS!wy9R!wy$S!wy<R!wy+U!wy7R!wy;3fR!v5/T!v5$S!v55T!u|+T!v53T!v5AV!v5D!tK'U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!wXDYQ1wfW!wX9V!wX$W!wX<V!wX+Y!wX7V!wX;!v%$W!v%$V!v%5X!up+X!v%3X!v%AZ!v%B!t61Y!s}+Y!t63Y!t6A[!t6>!w7D]Q1wf[!w79Z!w7$[!w7<Z!w7+]!w77Z!w7;!ul-[!u[+\!ul3\!ulA^!ul@!sh$]!sy3]!syA_!sy<!veDaQ1wf_!ve9^!ve$_!ve<^!ve+a!ve7^!ve;6f_!uW3`!uWAb!uW>!sf$a!sfAc!sf:!v=DeQ1wfc!v=9b!v=$c!v=<b!v=+e!v=7b!v==c!uDAf!uD:fV!#QcOffeQ1dfdO1Q1e!s,%f!s,%gfd!#]m+j_S2=Q1Vffg00khS2>!ti'MQ13O1g00m6S2?g00mUS2@!s8$n4S2AQ1iQ1dfeO1O2g00oLS2B!s:/O7!x+$!t''10dS2C!t''RQ2?!s%$@O1O1S2DQ!sw&e!sc%Q!sr&e!sr920S2E!sr-!se+f!se1f!se-g013<S2F!sj'4MS2G!sj%!v`&1SQ1g!sX$6!sV%5YS2H!sV$!sH$!sD'4!sD%6hS2I!sA23!sA%8KS2J!wrMgff!sg'<g019gS2K!sK$!vk&!u~&!uF&!sQ'5O!#@h'!~iFjQ1wfh!{R9g!{R$h!{R<g!{R+j!{R7g!{R;!wv$hQ!yj3!xg'!w{'d!sh$!w{+!s5&!xb/iQ!yQ0!yD-h!yD1h!s`6!y?:!s`0f!s`0F!s`&!y57h!y5&Q!y0%i!xm+h!y0&Q2I!s<2!#5]$!x~Njfi!sb'<Q!xy-h!xy%!s,$!u$$!sL'!xy2!us'j!vU<i!vU1i!vU3j!vU<!s`0f!s`0F!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!|NNnQ1wfl!|N9k!|N$l!|N<k!|N+n!|N7k!|N@l!x3<k!x31k!x33m!x3<l!x31l!x33m!x39l!x31m!wu+l!x3-!s<1!x3Tnfm!sb'!x30l!x3%!s,$!u$$!sL'5!{`7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!z|LrQ1wfp!z|9o!z|$p!z|<o!z|+r!z|7o!z|@p!wO<o!wO1o!wO3q!wO9p!wO1q!w9+p!wO-!s<1!wOTrfq!sb'!wO0!u<$e!s,%f!s,%!sL%5!z@0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$f!s,%!sL%5!y\JvQ1wft!y\9s!y\$t!y\<s!y\+v!y\7s!y\;!vk$t!vk9s!vk1u!vU+t!vk-!s<1!vkTvfu!sb'!vk0t!vk%!s,$f!s,%!sL%5!xx-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$f!s,%!sL%5!xPHzQ1wfx!xP9w!xP$x!xP<w!xP+z!xP7w!xP;!vC$x!v,+w!vC-y!s<+x!vCWzfy!sb'!vC0x!vC%!s,$f!s,%!sL%5!x$+Ifz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$f!s,%!sL%5!weF~Q1wf|!we9{!we$|!we<{!we+~!we7{!we;If|!v$+{!v$W~f}Q1gf|!v$3|!v$%!s,$f!s,%!sL%5!wJ&!t2Mp+01@f~Q1gf}!t53}!t5%!s,$f!s,%!sL%5!w5Cp+01CQ1wp+01A!w;8!tF$O1O1!sI,!wA6!sL%!wD&!s{$!wG6!sq+!wJ7!v$QB!t\&g!sz'!#x5$1;@S2!t6$BO1Q1I!sz&!s6+Q25g01<^S2M!t1@!t#&AO1O8!uD$!si%!#[3%!s3$g01>7S2N!s\'O2S2OQ1D!#X<3p+01D!#bo@!x9,!ty+e!s0+f!s0+g!s0&!xEIG!xE&E!xE<D!xE'E!xE?D!xE/G!xE:D!xE7!u`%f0Q2!sJ'!wY0E!wY'Q!wTID!wT'F!sd%!wT-EQ!wB=G!#g3B!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#do>!xz1F!xz+F!xz+F!xz+F!xzKK!xz&I!xz<H!xz'I!xz?H!xz/K!xz:H!xz?!w3,H!w3RH!w3'J!tu$!w3/I!w3>K!#h|B!tNKI!tN'K!tS$!tN/J!tN>L!#fx<!xY1J!xY+J!xY+J!xY+J!xYKO!xY&M!xY<L!xY'M!xY?L!xY/O!xY:L!~UA!vyKK!vy'!y/$L!vy/M!vy>O!#jsAp+01N!sf>P!#js:!w_1N!w_+N!w_+N!w_+N!w_KS!w_&Q!w_<P!w_'Q!w_?P!w_/S!w_:P!w_A!v9$P!v9>S!v9IQ!v9+Q!v9+Q!v9+QO1O5g01>T!#=rB!$RM'ra!#>#-,2HHO<!ud$!$QN$D!sD$O2Q1J!s0$g01@6S2PQ1R!$Ft&!s%/!$O]$2QO1S2RO1S2SO1S2TO1S2UO2S2VO2S2WO2S2X!t3-Kp,1SO2S2YQ1Jg01@SS2Zp,1S!$O>3!$Jh11Q14O1S2[O1S2\O1S2]!wM$!s$-S2^O2S2_Q!tJ%`O2S2a!tJ%g01A0S2bQ1K!#gu'!u`$Q2Z!#h-,TO2!sc$O2S2c!u+/!#_&'!s[,C!s[7d!s[1E!s[3!#Wr'Q!vt$!$<='2S2e!sm-f!sm18!sm3!#r^,!s[,g!s[1G!s[3!s7&!w/3!x0%hO1S2iO1S2j!vk$!s},k!s}/g01ALS2l!yv$!t'/!s8'Q2Zg01BXS2mg01C8S2nQ1ig01CXQ1g!ue'!ug$oO1S2pg01E9!sA/S2qO2S2rO2S2s!tT+t!tQ/F\S2u!tQ,2b!tQ$!s8'!#[i$g01Gg!tA3vO2S2w!s{+xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30!#5F%XQ30!#47FX!#47%V!#47;U!#47&V!#47>U!#47-X!#479UO!#If9!t|%IQ2aQ2~!u,G\!u,&Z!u,<Y!u,'Z!u,?Y!u,/\!u,:Y!u,;!t|%IQ2cQ2}!u,G`!u,&^!u,<]!u,'^!u,?]!u,/`!u,:]!u,;!t|%IQ2dQ2|!u,Gd!u,&b!u,<a!u,'b!u,?a!u,/d!u,:a!u,;!t|%IQ2fQ2{!u,Gh!u,&f!u,<e!u,'f!u,?e!u,/h!u,:e!u,;!t|%IQ2gQ2z!u,Gl!u,&j!u,<i!u,'j!u,?i!u,/l!u,:i!u,;!t|%IQ2kQ2y!u,F20!u,&n!u,<m!u,'n!u,?m!u,-20!u,:m!u,;!t|%IQ2tQ2x!u,G4!u,%22!u,;21!u,&!sI&!u,921!u,/4!u,9!sq%!u,7tQ2xg01IF!#ASdJQ1KQ1E!#;1$1EQ1DO2O2g01Ja!t'i!sN'O2S31Q1J!s6'Q1M!#A&$32O2S33!tC$L@!tC]A!tC'g01M]S34Q2OO!#Cu'Q!#Cp-2\O1S35O1S36O2S37O2S38!tP$O7!tPU!#Ca7rO1!s$/S39!tv0g01PZS3:Q!#[M&39O2S3;!s-&!uA$3:p,1Sg01R2S3=O2S3!zY$3:!#CZ0S3?!s='!#C<-S3@!s='!#Bv&2eO2S3A!s='!#BF-S3B!s='!#B$%g01S<S3CO2S3D!s?$!#A<+rO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3K!#?A$3<Q3K!|hG<!|h&:!|h<9!|h':!|h?9!|h/<!|h:9!|h:!t|&IQ3>Q3J!u,G@!u,&>!u,<=!u,'>!u,?=!u,/@!u,:!$e=:!t|&IQ3?Q3I!u,GD!u,&B!u,<A!u,'B!u,?A!u,/D!u,:!$bs:!t|&IQ3@Q3H!u,GH!u,&F!u,<E!u,'F!u,?E!u,/H!u,:!$aj:!t|&IQ3AQ3G!u,GL!u,&J!u,<I!u,'J!u,?I!u,/L!u,:I!u,;!t|%IQ3BQ3F!u,GP!u,&N!u,<M!u,'N!u,?M!u,/P!u,:M!u,;!t|%IQ3DQ3E!u,GT!u,&R!u,<Q!u,'R!u,?Q!u,/T!u,:Q!u,;DQ3E!sG$Q!%'H<!#8b$+02T!$g,%1TJS3!s~$UO!$fp$1UhS3MQ1V!s;$p,1SQ3!#32%!s=,!#8^/!sB4C!sB>!#8h,!sB4!#8m,!sB4!#St&3C!vC&i!s%$J!#8s+f1O2S3N!#SH$f2!s5%OQ2sO2S3PQ2bQ1Kf2O2S3Qg01W<S3R!t,&Zf4f3O4!#\&$S3S!#\3'000i224len'pB1122i232P!s2%3!vL%XOS3T!tu,!#pq&EO2S3UQ2N!w9%O2S3!$UL$g01YfS3W!w9,!uA-u!uA0XQ1JQ3OQ2wO2S3YQ!tg1!t_%!tY/[IS3Z!we53!vi$Z!w&5!s?1!#<Z-3!vL%Q2vO2S3[!sK&V!#Uj-vO3!tV%!zG%!s$7!|IGY!|I&W!|I<V!|I'W!|I?V!|I/Y!|I:!$Z::!{g%W!wT%!z3+X!{b9X!{b>X!{b>X!{b>X!{b>X!{b;3NQ3PQ3QQ!{-+]!{-1\!yE>Q!zs+XQ3UQ!z[&Q!zV%X!zV/3XQ3YQ!ssBZ!v85!s?1!z59X!z53!z&+Y!z&T!vQ-Y!x$9Y!x$>Y!x$>Y!x$>Y!x$>Y!x$M^!x$1]!x$HY!x$5Y!x$6]!x$EY!x$;Y!x$;Y!x$<Z!x$P!#3&F]!#3&%[!#3&;Z!#3&&[!#3&>Z!#3&-]!#3&9!$b,:!xD+[!ys9\!ys>\!ys>\!ys>\!ys>\!ysMa!ys1^!ysH\!ys5\!ys6^!ysE\!ys;\!ys;\!ys<]!ysR!vO-]!wg>]!wg>]!wg>]!wg>]!wgMb!wg1_!wgH]!wg5]!wg6_!wgE]!wg;]!wg;]!wg<^!wgN!~ZGa!~Z&_!~Z<^!~Z'_!~Z?^!~Z/a!~Z:^!~ZC_!yZ>`!yZ>`!yZ>`!yZ>`!yZMe!yZ1`!yZH`!yZ5`!yZ6`!yZE`!yZ;`!yZ;`!yZ<a!yZP!vM-a!wI>a!wI>a!wI>a!wIMf!wI1a!wIHa!wI5a!wI6a!wIEa!wI;a!wI;a!wI<b!wIL!}{Ge!}{&c!}{<b!}{'c!}{?b!}{/e!}{:b!}{Cc!y<>d!y<>d!y<>d!y<Mi!y<1b!y<Hd!y<5d!y<6b!y<Ed!y<;d!y<;d!y<<e!y<N!vK-e!w'>e!w'>e!w'Mj!w'1c!w'He!w'5e!w'6c!w'Ee!w';e!w';e!w'<f!w'J!}?Gi!}?&g!}?<f!}?'g!}??f!}?/i!}?:f!}?Cg!xv>h!xv>h!xvMm!xv1d!xvHh!xv5h!xv6d!xvEh!xv;h!xv;h!xv<i!xvL!vI-i!ve>i!veMn!ve1e!veHi!ve5i!ve6e!veEi!ve;i!ve;i!ve<j!veH!|[Gm!|[&k!|[<j!|['k!|[?j!|[/m!|[:j!|[Ck!xX>l!xXL31!xX1f!xXHl!xX5l!xX6f!xXEl!xX;l!xX;l!xX<m!xXJ!vG-m!vGM2!vG1g!vGHm!vG5m!vG6g!vGEm!vG;m!vG;m!vG<n!vGF!{wF31!{w&o!{w<n!{w'o!{w?n!{w-31!{w:n!{wCo!x:M5!x:1h!x:G30!x:430!x:6h!x:D30!x::30!x::30!x:;31!x:Fg01\d!~N'g01^Eg01^`!s8'!{z$g01`9!s83aN!s\-bYg01d6S3ig01dVS3jg01e`g01fjQ1<g01gPO2O1g01hdS3kQ3j!ww$4!sr%iD!t%%1g01jd!s2&!tn%fIO3!ud$g01lCS3l!tD-mKS3m!%8{&!s%/DO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sg01nbS3tO5Q!sv,Q3tQ3sg0209S3u!$hv&!sF+2Q3mQ3sQ!s\12!s\%Q3uO!$RiF36!{|%34!{|;33!{|&!sI&!{|933!{|/6!{|9!sq%!{|7!u4'4!uJ85!uJ-!uZ%!%}25!tF$!{U&!s_'7Q2Z!#uK+!$3]1|O1S3v!t`$1O1S3wO2S3x!sM$;O1S3yO2S3zQ3!$4Q'O5!t'5!sW%2jO1O2S3{Q3sQ!$QW3q!t2&2S3|!sj=1:O1S3}O2S3~Q3s!$SJ6!s%a2T!ub'!s$/S40!s=7!sK31!u/>!$P%'[O1S42!s[&2S43!v,81Q!w<,O2S44!t%F1XO1S45O1S46!t_%7O2S48!|-%1LS49Q44g021jS4:!$Vl$2S4;!t%G4O1S4<O1S4=O1S4>!sa%?!u28!%z<1p!vI42S4@!tC=!u3$2S4AQ3sQ49Q4@Q!t|-B!t|>9O1S4CO2S4D!y3&2QO1S4E!sZ>8O1S4FO2S4G!yg-!$Z#$4H!tt>!w-$IO2S4J!tw$!t3?2Q4>O1S4K!u:%L!vU;!vX-!$Z%$S4M!vX/S4NO2S4O!~V/!wu8oO1S4P!w5,Q!t@%g022HS4R!tK1!te$1S4SO2S4T!$@B%4HO2S4UO2S4!&-J:!s%=!|=AS4W!s,%XO2S4Y!%@x0O!#@;M;!#7=%9!#7=;8O!#7=%9!#7=>8!#7=-;!#7=9!sq$!#7=>9Q!#5_>:Q!#5O$!#543:Q!#4y$!#3D3:Q!~z%!~Z4:Q!~2$Q!}p4:Q!}H%!|l4:Q!|\&B!s?5D!z|8:Q!{v%!{i4:Q!{V::Q!{>%!z\1:Q!z:%!xU=!si-;!vB;;!vB;;!vB;;!vB;;!vB;;!vB;;!vB;;!vB;;!vB;;!vB8;!vB@!{oG?!{o&=!{o<<!{o'=!{o?<!{o/?!{o:<!{oC=!x5;>!x5;>!x5;>!x5;>!x5;>!x5;>!x5;>!x5;>!x5;>!x58>!x5B!sg-?!v#;?!v#;?!v#;?!v#;?!v#;?!v#;?!v#;?!v#;?!v#8?!v#>!{4G!%1V%3!%1V;3!%1V&3!%1V>3!%1V-3!%1V93@!{4CA!wr;B!wr;B!wr;B!wr;B!wr;B!wr;B!wr;B!wr;B!wr8B!wr@!se-C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud8C!ud<!zVG!%3g%3!%3g;3!%3g&3!%3g>3!%3g-3!%3g93D!zVCE!wW;F!wW;F!wW;F!wW;F!wW;F!wW;F!wW;F!wW8F!wW>!sc-G!uI;G!uI;G!uI;G!uI;G!uI;G!uI;G!uI8G!uI:!yxG!%4e%3!%4e;3!%4e&3!%4e>3!%4e-3!%4e93H!yxCI!w<;J!w<;J!w<;J!w<;J!w<;J!w<;J!w<8J!w<<!sa-K!u-;K!u-;K!u-;K!u-;K!u-;K!u-8K!u-8!yBG!%5N%3!%5N;3!%5N&3!%5N>3!%5N-3!%5N93L!yBCM!vy;N!vy;N!vy;N!vy;N!vy;N!vy8N!vy:!s_-O!tk;O!tk;O!tk;O!tk;O!tk8O!tk6!xdG!%6S%3!%6S;3!%6S&3!%6S>3!%6S-3!%6S93P!xdCQ!v^;R!v^;R!v^;R!v^;R!v^8R!v^8!s]-S!tP;S!tP;S!tP;S!tP8S!tP4!x-GW!x-&U!x-<T!x-'U!x-?T!x-/W!x-:T!x-CU!vC;V!vC;V!vC;V!vC8V!vC6!s[-W!t5;W!t5;W!t58W!t52!wPG[!wP&Y!wP<X!wP'Y!wP?X!wP/[!wP:X!wPCY!v$;Z!v$;Z!v$8Z!v$4!sY-[!sr;[!sr8[!sr0!vrG_!vr&]!vr<\!vr']!vr?\!vr/_!vr:\!vrC]!ue;^!ue8^!ue2!sW-_!sW8_!sW-!v<Gc!v<&a!v<<`!v<'a!v<?`!v</c!v<:`!v<Ca!uJ8b!uJ-g022e!tJ%1pg024?p!%$4R!%#f'HO<O!&WF%g025ZS4!#hP$!#kA$[Q1KO3g026:!sp&3HWF!wK%1J!#hM0;O!#gk%\O!&[[-2S4]!sR$!s8'!#i'84!&nP'S4^!s,%_O1S4`O2O2g027O!tO;3O!&YI-2Q2b!s5,!#jR&CO2S4a!sq&8d!sq8KQ2q!%AW%q!s^&3}O2S4b!s^&:8!w,^Q2@!&0Y&g02;VS4cg02<AS4d!sA-!u5&K!uO'O2S4eg02<YS4fg02=>S4gQ1iQ4dQ2mQ2bg02=]S4hQ2@Q1Kg02>?S4iQ1iQ1KO2S4j!&1v'!vI'!sD&!t-,kO<g02>YQ2oO1S4l!v''pO2S4mg02?>S4nQ4TQ!#n4$o!sG&4TO2S4p!s4'!sB$q!s4'VO2!$&z-S4rg02?o!yq-sQ2Y!sT'!wL$!s1%[O2S4t!sb1ug02@`S4v!#of+w!vF'RO2S4x!sd'H!v_+!t^%y!si'z!s/'{!sQ&!s_%|g02AHS4}g02AdS4~!t0%f1O3pB0000i242Ha!}]$4S50Q4|Q4}Q4q!$,I,4S51Q!tj%2UO2S52Q!t_+2U!t_+2!v1+S5!$+h%S54!sw'!tG$2U!tG,!tA'5!sH&!sv&!vv/!sF$6!tI&!zi$57!tI,3}!v&,b!tI,8!s/'9!tI03}!tI5:!tI0!sk,!tI';!tI'6O2S5<!tI-6!tI+37!tI,=!s/'>!tI16!tI5?!tI0!sk,!tI'@!tI&!~7$5A!tI,4C!ul,a!tI,B!s/'C!tI04C!tI5D!ul1a!tI3Ef1Q4ig02BHS5Fg02BnS5G!yi'O2Q4xeS5HO1S5IQ5Bf4Q!s3%JQ5=f7!s3&KQ58f:!s3&LQ53f=!s3&MQ4zQ3kg02COS5NO1g02D;S5OQ!s3'[S5PQ1i!s3$E9S5Q!s3+WS5Rg02F;S5S!s;'FfS5Tg02GES5UQ5Ug02GeS5Vg02HES5W!#8F$I0S5X!#3<'5Yg02ISS5ZQ!s<&!#34'5[O4g02J:S5\O7g02JZQ!t;&Q5VO2S5]g02K<f0f2!vE%KnS5^g02LNS5_O2S5`Q1hQ!s9%nf0f2O2Q5_O3dg02MZ!tR%f1O3O4S5ai254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q4ef0i287__arith!s<$8i298__sat106!s8$9i2:!s8'4!s8$:i2;!s8'2!s8$;i2<!s8'0!s8$<i2=7!s8$98!s7$=i2>!s7&7!s7$>!s='?!s=&9!s7$?!se'@!sw'1!s8$@!t7'A!s>'3!s8$A!ta'B!s>'5!s8$B!u3'C!s>'!tE%Ci2D!s8'!th%Di2E4cstr!s4$EO4Q4cQ4d!&CR+?Q3sO1S5b!|<&!#<5&M!$$0$5cO2S5dQ4fQ!#9e0Q4h!#9G4kQ5bQ5c!#9P%5cO2O<Q4lQ4mQ4oQ4rQ4sQ4uQ4wQ4{Q50Q51Q52Q54Q55Q56Q57Q59Q5:Q5;Q5<Q5>Q5?Q5@Q5AQ5CQ5DQ5EQ!|Y$Q!|R$Q!|K$Q!|D$Q!|='!|'$Q!|3&Q!|-&Q!|%&Q5R!zb,TQ!{m$Q5VQ!{c$Q5[Q!{N+!u2$4Q5\O7Q5]Q5a!v^$!wD%!yQ%7Q5df!x~%!w1%!xQ%:!x9%!s+$<!s+$=!s+$>!s2-?!sD-@!sV-A!sh-B!sz-C!s+$D!s+$EO4O@g02N9g02OFS5eg02ObS5f!$@_$O2S5gQ2@g02PBQ39!#Eo'!#@00O6S5hg02Q[S5!#>E$iQ1KQ1KO4S5jO4Q5eQ5g!xP+5hQ5jO4O2!#GK%!#Fn+p+03jp+03!&K4$g02R;S5k!sF0k!#E-%=Q1{!s6$!'+C,XO1S5l!'+>$5mO2Q20Q1Pp+03h!#GE$!#I,F!$OJ%3!$OJ;3!$OJ&3!$OJ>3!$OJ-3!$OJ93!$OJ:!uk2m!$AR%2SVS5n!sA0n!$DS$!v1/n!v1-WO1S5o!v1&p!v1%!$5u&1S5q!sd=4E!s\&r!s\&OO1S5s!wE2!t:-2iO1S5t!s\&u!s\&YO1S5v!uY%!s`0oQ!wi1l!wiL4!$K<%3!$K<;3!$K<&3!$K<>3!$K<-4!$K<93!$K<7!#=S$f0Q!wT140!vn441!vn'F!v8&w!ul$p,1S!uf%!sU95c!sU&x!vC%!$>1511Q4<O1S5y!#LS'5zO2S5{O1S5|!t&=1!$:T$|O1S5}O1S5~!t:%60!t:'Q4RQ5{!#Fm$61Q4XO2O1S62!sz@4PO1S63!sr&4!xo&XO1S65!t[ApO1S66!s_&7!ug047O2S68O1S69!tLA=O1S6:!sk&;!u@/!vZ6!$B1'1S6<O2S6=!uc&>!uc+?!t=@5yO1S6@!t=&A!uc&TO1S6B!tvA!t'$C!s_&D!s_%6!u3$E!s_@2\O1S6!y\&6G!y,?12Q4MO1S6H!u\'O1S6I!uN%J!zb>I!t+&K!t+:!s%$!s|1L!s|%M!xPAYO1S6N!t+&O!vL&RQ68!w=&!yQ$Q!#3c0!sg,R!s_&R!s_%3xO1S6S!}K'!s$1!tT32Q5pO2Q!#5A542Q5rO2Q!#5'242Q5uO2Q!#4e643!#4e0!$@I%!#4eG5!#4e$43!#4e:!zS%!sI,!#4e842!#4e-5!#4e8!{F&!#4e7!#4k'!uN2!#4G@4Q5xO2Q!#3^64Q60O2Q!~}74Q!~g$!~_74Q!~I$!~574Q!}w$!}974Q!|{$!|s74Q!|]$!|U74Q!|?$!{b74Q!{T$!{#74Q!zi$!zV44Q!zH$!z@K5!vX=5!vX=5!vX=5!vX=5!vX=5!vX=5!vX=5!vX=5!vX=5!vX:5!vX?!sk36!}p=6!}p:6!}p>7!}p24!}pM9!}p&7!}p<6!}p'7!}p?6!}p/9!}p:6!}pR7!yu=8!yu=8!yu=8!yu=8!yu=8!yu=8!yu=8!yu=8!yu=8!yu:8!yuO9!v;=9!v;=9!v;=9!v;=9!v;=9!v;=9!v;=9!v;=9!v;:9!v;=!si3:!}0=:!}0::!}0>;!}028!}0M=!}0&;!}0<:!}0';!}0?:!}0/=!}0::!}0R;!yX=<!yX=<!yX=<!yX=<!yX=<!yX=<!yX=<!yX=<!yX:<!yXM=!uv==!uv==!uv==!uv==!uv==!uv==!uv==!uv:=!uv;!sg3>!|N=>!|N:>!|N>?!|N2<!|NMA!|N&?!|N<>!|N'?!|N?>!|N/A!|N:>!|NR?!y;=@!y;=@!y;=@!y;=@!y;=@!y;=@!y;=@!y;:@!y;KA!uY=A!uY=A!uY=A!uY=A!uY=A!uY=A!uY:A!uY9!se3B!{l=B!{l:B!{l>C!{l2@!{lME!{l&C!{l<B!{l'C!{l?B!{l/E!{l:B!{lRC!xv=D!xv=D!xv=D!xv=D!xv=D!xv=D!xv:D!xvIE!u<=E!u<=E!u<=E!u<=E!u<=E!u<:E!u<7!sc3F!{2=F!{2:F!{2>G!{22D!{2MI!{2&G!{2<F!{2'G!{2?F!{2/I!{2:F!{2RG!xY=H!xY=H!xY=H!xY=H!xY=H!xY:H!xYGI!tw=I!tw=I!tw=I!tw=I!tw:I!tw5!sa3J!zP=J!zP:J!zP>K!zP2H!zPMM!zP&K!zP<J!zP'K!zP?J!zP/M!zP:J!zPRK!x<=L!x<=L!x<=L!x<=L!x<:L!x<EM!tZ=M!tZ=M!tZ=M!tZ:M!tZ3!s_3N!yn=N!yn:N!yn>O!yn2L!ynMQ!yn&O!yn<N!yn'O!yn?N!yn/Q!yn:N!ynRO!ww=P!ww=P!ww=P!ww:P!wwCQ!t==Q!t==Q!t=:Q!t=1!s]3R!y4=R!y4:R!y4>S!y42P!y4MU!y4&S!y4<R!y4'S!y4?R!y4/U!y4:R!y4RS!wZ=T!wZ=T!wZ:T!wZAU!sx=U!sx:U!sx/!s[3V!xR=V!xR:V!xR>W!xR2T!xRM!&1a%4!&1a;4!&1a&4!&1a>4!&1a-4!&1a94V!xRRW!w==X!w=:X!w=?Y!s[:Y!s[,!sY3Z!wp=Z!wp:Z!wp>[!wp2X!wpM!&&O%4!&&O;4!&&O&4!&&O>4!&&O-4!&&O94Z!wpR[!vx:\!vx=]!vx=]!vx:]!vx3!s]1^!sx=^!sx:^!sx/!s@0_!wp2\!wpM!%{e%4!%{e;4!%{e&4!%{e>4!%{e-4!%{e94^!wp=!wj2`!v==a!v=:a!v=1!s[1b!s[:b!s[,!s>0c!vp2`!vpM!%tZ%4!%tZ;4!%tZ&4!%tZ>4!%tZ-4!%tZ94b!vpLd!ux:e!ux:f!ux2c!t8%g02U!tm$!$Zz'!t'$p+04I!$[Q,4eQ4TQ3o!tu&d!&zz$2VRQ4H!s:&!'ff%2W4S6TQ1J!s@2Q2b!s5,Q4H!sR%XS6U!sO2O3Q!s:/f!sc$5^Q!s{2g!s{1g!s{&!x@G!$=Z%4!$=Z35^Q1=f2Q1!+Fr1!&{,-!+F%26V!$-<%W!s]7!+G91!s8+s!sl1!sv/X!sv&Yn010!s#$20000!u#,!yv:!$?8-4!$?894!$?881!vx0h!x7&X5S6Zg02XVS6[g02YdS6\!x}&jg02[0S6]p+04lg02\:S6^Q1iQ3iQ1ip,1S!s0%Q3x!s9'!&dc%!s=%!zC%iO1!s6'L!s6+kQ1i!ts$!s$&g02\WS6_!s0$]dS6`g02^mS6aO4S6bO3S6cg02`7S6dg02aES6eg02bSS6fg02caS6g!%[g6!s%U5bO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70g02doS71Q4SO1O2S72!$]&$73Q4X!tl$@O1Q71Q1KO1O4S74Q3iQ!w}$f=S75g02gKS76g02gk!sN'!sV/7!sV%Q6dQ70Q4SQ3oQ!vU2!tY%8O1S79O1S7:O1S7;O1S7<O4S7=!sh&75Q!t6$h]S7>!t1$RO1S7?Q!sM%@Q3kQ6[O1O3S7AO3S7BO3S7Cg02iO!yt'!yV$2^Q4Tp+02?!$O?0n!$?b'7D!$Y$%5{O2Q!$a?'61!#>n0S7E!$Oo/!$P%$!$OuF4n!$9z'7F!t+'8!t:0P!t:3G!$PS/4nQ!$>{&7H!sZ'=!sh0>!sh3If2!$Z7$7JQ5Bf6!s3&KQ5=f9!s3&LQ58f<!s3&MQ53f@!s3&NQ4zp-0!}2$!$QZ0g02jkS7OQ1if!y[$PQ!$Zg+kIS7Q!$Qi6g02kmS7!$R,9!$RD?Yg02lQS7Sg02m8S7T!~H$3O2S7U!$RQ%S7Vg02m[S7W!sp7f3O6S7XO7S7YQ2:Q5UO1Q7VO8!$S1:i2F4__x1pB012Fi2G4__p!s4%GS7Z!v7&1!$kD%f0O2S7[!v+%\!s:&!s3$!&LR+12F!s+$GS7^f0Q2`p,1Sp+03VO!$Y1$8i2H!$XY%7!s8%Hi2I!s8'!$Tf$Ii2J!s8&6!$Tr$Ji2K!s8'!u2%Ki2L!s8'!sn%Li2M!s8'!$Z]$Mi2N!s8'!$[z$N!sP'O!s>'!$\L$Oi2P!s8'!v@%P!t4'Q!s>'!$Zi$Q!t^'R!s>'!$Ub$R!u0'S!uB'!tR%Si2T!s8'!tR%T!s+$Hi2U!s>'!tR%Ui2V!s8'!tR%V!s+$E!~/07DQ!}W\7FQ!}#27HQ7IQ!|H$Q!|A$Q!|:$Q!|3$Q!|+$!$ZZaY!$ZZ+2^O2S7_!$Z]B!$kS%^O2!$Ze/H!w#%!wE%!s+$K!s+$L!s+$M!s+$N!s8-O!s+$P!sP-Q!sb-R!st-S!s+$!w]&!s+$U!s+$!wE>v!&yR&2Q12Q2RO1S7`O1S7aO1S7bO!$mw,7!$`P&K!$ta%7bO2S7c!#4v0!$ik/7b!$ik2!$ih/!sb0!sC$!x|op-0!s%%!$\l%!#5m4n?S7dQ1iQ!s+%!x~&f2!s6&!#61$2O2S7ef2!sE'O4O4S7ff!yV+O4!yX+!#6I;n]S7g!yt8!#6`9!#5n94O6S7h!zh@g02oAS7!ui$7UQ7_O3S7jQ7S!z{&4XO2S7k!z{&O7!tPR5O6S7l!|:A!t=$g02odS7m!vx$!$lI$RO2S7nQ10Q35!#>H$o!tU+O7!#87+Q!vHO!}lA!$mj'2!s%O1!s%Q!#Rp%!s$^S7pO2S7q!vV$30GS7r!vg$T!wx$<O2S7s!uC&39O2S7tO3S7u!#<<'v!wu;6O6S7w!v{-!x#EQ!wz%!wo%7aO1O3!wl'8!#<p<!#<h&W4__x!#K&$W!#<n$i2X4__p!s:%Xi2Y4__p3!s4$Y!}Z2g030jS7xQ1If!'EY%f0!#6m%y!$Yz$2Q1If3Q1JQ7yQ37O!#j\+JQ7pQ2Nf2!vA$O2f5O!sj'2!sj$Q!#4Z2!#=},W!#>'$!s+$X!s+$Yf0Q38Q1JQ34p!'LK$7zQ2Y!$`e$!#>K$2op+037O!#<@$!#8,$!#7gwi2Z!#<@&!w6%Zi2[!s8'!tL%[!s+$!#<R~!#<RF!#6f4Q!#EF+!}yX7U!zR$!#4~&!#4s%!wU${O3S7|!{k+}!soB|Q5ZQ7j!#5P+!{1@Q!#D_&f0!zE%!tB%~O2S80Q2bQ7~Q7y!#SW$112Ff!$Xs%!sj$!#>$~!#>$EO:Q1kQ5O!+c8$81Q81!#_1&?Q81O1S82g031DS83!#N;%kQ20Q2Zg032JS84Q!#U:$mQ!#U5Uj!#U51j!#U56Q6_O3Q6`Q6aO4S85Q73O2!$e=%!#R8&O4g033TS86Q81f0O2S87!#]v%ig0346S88f0O1Q84Q85!#R6'2O3O2i2\2bs!x9$\O2eQ!#Wj+Q6bQ74O4eS89Q6ZQ6[Q6cQ77Q7BQ4j!t+%Q84!sM$!sx'S8:Q8:O3!sn47!sn$;!sn-=Q7Ag035!vw'j!#_%/iO1!s0,f4g036GS8<Q!#XZ/1i!tT&!v^+f0O3i2]1z!uG$]!~C~!~Ce!~+Bg036eS8=Q!#Os'!}>FhQ1if0f0O3!|{'!v:%5?O1!}%~!}%NQ4Z!x0-!'BR%QQ4FQ2mQ3oO1S8>O2S8?O2S8@O2g037L!sX-8@Q4c!#QX'!s?,O2S8A!#cw+!sQ%O2S8B!#;=$!sC3!tH/1aO2S8CO2S8DO2S8E!tE%oQ8AQ8B!s+$Eg038X!s1$AQ4ip-0Q8AO2O3Q4!$~-%!t,$if!#I6$1!s4%!}6%9>Q2bf!}O$O1i2^1y!sJ$^!sP&!{W6!%=h&!uS,Q8@Q8Dg039\S8!xZ%!s%12P!tL/!s19!sJ$Q1i!t,%g03:BS8G!tv+:eS8HQ2P!ty&4O2i2_1m!sc$_i2`1n!s1$`!vW$R!tr'RO2Q8?Q8CQ!tf81Q!tfE!sJ$!tf+Q!ta'Q8HQ1Q!t\,!tW%!tR&4F!s%$!s]%FO2Q8>Q1ag03;I!%/G%!v6&mQ2m!tF:4g!sg&2mf0O1!t0&1Q3oQ1a!uV'aO2O<OBOBO<O6!#3Wq!#Pe$8C!#PM-8!%;5+8D!#Bf&S8I!#PE58C!#PE?!se,!#PE%!#4n9f5!#^Z$8JQ8IQ7LQ5=Q7MQ58f?!s?&KQ53fC!s3&L!#@NE!#K`O7!#@hG!#Ki%O!%2,'S8M!#L{-!t&\5Z!#I@/1:!#I@-7!#I@B!tc$IQ7[!#A8$1OO2S8N!#3z$7]!~W$Q!%K5$!#Gr-!#7>'BO1p+05=O!#[q$8!#6%,T!#6S,!#6e$!#6}$!#7I~B212Z!s+$!#GM%O4O3O6O8Q1kQ!#AV-82Q!#AI2!#?D&0O2Q4SO2O1Q3oO4Q!#?r+Q!#?m0<!#?h$!vf$!#?b6=O4eS8O!#>r,!#j<'!#I4~!#I4dQ!#T/Z4HO2S8PQ7S!#>4,!#QHHn!{-$!s['!ztHJQ4!'LH$2bQ1Rf1!za:?O1fFO2S8!ye%!#>~~!#>~F2b!#EK&?O2S8R!s4'<O2S8S!y]6@O4eg03;nS8T!y_%O2S8UO6!s$%g03<OS8V!sZ/!#qa%4Q7CO3O4S8WeQ8Wg03=\S8X!sk$!t2'kQ85O3S8Y!s['@!s/'!#rP'7!sv,!#r;'O3O3S8ZO3S8[f0O4Q!tO+kQ85Q8[O4S8\eQ8\g03?0S8]!$$=/nQ5wO2S8^!%#Z=nQ5xO2S8_Q5|O3S8`!sG560O2S8aQ62O3S8b!sG64O2S8cQ6!uZ$d!sG67O2S8eQ69O3S8f!sG6;O2S8gQ6?O3S8h!sG6AO2S8iQ6BO3S8j!sG6DO2S8kQ6EO3S8l!sG6GO2S8mQ6JO3S8n!sG6KO2S8oQ6MO3S8p!sG6OO2S8qQ6QO3S8r!sG6RO2S8sQ6SO3S8t!w16pO2S8uQ5qO3S8v!sG6rO2S8wQ5sO3S8x!sG6uO2S8yQ5vO3S8z!sG6mO2S8{!$,z+!+]N%S8|Q4}O2S8!s'$~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2S9;O2fjQ8]Q8`Q9;ff!s1$bQ9:fb!s1$dQ99f^!s1$fQ98fZ!s1$hQ97fV!s1$jQ96fR!s1$lQ95fN!s1$nQ94fJ!s1$pQ93fF!s1$rQ92fB!s1$tQ91fA!s1$vQ90f=!s1$xQ8~f9!s1$zQ8}f8!s1$|Q4}f7Q1vO4!s$A!v`,!|5$Q!#T['n!#T[Vk!#T[1k!#T[D9<Q70O2!}R18_!tZ&9<Q6fQ70Q71Q5zO!ws$=!sT4a!sT06eQ9=!$1?$71!%=t$9>O2S9?!s_4c!s_,9>!sD4e!tS647!tS%@!sT4g!tS3!sZ+6<!sZ%A!tc%!t[%B!sg4i!sg,72!sD4k!ty-A!sD4m!ty66I!tE%C!sT4o!sT7L!sT%D!sT4q!sT-eQ9@!#<o$9E!sO4s!sO-gQ78O1S9F!sL4u!u]-1!%I`,9G!sQ4w!wG7N!tv%H!sT4y!sT13!w/&I!sO4{!tv1:O1S9J!sL&4}!#g'$!s$=S9KeQ9Keg03?KQ9<!|;%3iQ5f!#P0$@YS9LO2S9MQ!%P{$9LQ4FQ70O4Q3iQ!s=/5cQ9=!s=6~Q9?!s=56!uI$!s=56Q9@!s=6:Q9B!s=6@Q72!s=6CQ9A!s=6FQ9C!s=54IQ9D!sT6NQ9E!s=51RQ9F!u\6oQ9G!t&6EQ9H!sT6tQ9I!s=6lQ9JO4Q3kQ9MO!#3l,!s$9S9NO3S9OeS9PQ9OQ8]Q1IQ2YQ2bp!&]S6!s%~!s%K4_O1!s$~!}1$QO1S9RO2S9SO2S9T!|;$!#\+&3xO2S9UQ2bQ3xQ!sM%VO2S9W!sM&31!v]$!#8^%5oO2S9XO2S9Y!sn0!#8q$l!}u%ZQ2b!s8,!%OV%!ua%S9[O2S9\O2S9]!sh1L!sh-^!#]A+!sh,!,j&%9_O2S9`O2S9a!#>5$9bO2S9cO2S9dO2S9eQ8]Q2YQ9S!#M<~!#M<E7ZQ!$221Y!$22&!#IT,!$'g~!$'gM!v6~!v62!$948!#Y5]X!#zKR2TO1O3S9f!#X4'S9g!#PvIU!$1U+!|>%h!#Q%I!s+$G!$8p'!$G<$7y!+?3&9i!#Xz$9R!#Q=0!#yf$f0Q!'a\$!y\~!y\SO4S9jQ8]Q9WQ9d!s/$UQ9V!ys~!ys~!ys;!x{At!#WP07X!#WUJ5Y!s`$rQ!#zK-3wO2O3S9k!yhYQ1JQ39f0O2f!+H#%1KQ2Nf1!t#$S9l!yo;W!%ax&3]!#4N~!#4N~!#4N~!#4N~Q!#f]'!#4;,!yYI9kQ5ZQ!#4,_f0!#4+%Q2bQ9l!#4&<!yp$!y<$O2!yC~!yCXO4S9mQ8]Q9YQ9cQ8]Q31Q9X!#>:~!#>:M33!&5Y'+03>!|n~!|n~!|n~!|n~!|n1!#6a%2!#pM'!#h$K!#>0,5o!se,!|~Y!tO$2!#>%$5o!|}:31!yK~!yK[O4S9n!|v$]Q9b!s/$ZQ9\!|v~!|vO1J!#K9$5B!'?|$2!s5,p+05<!vb~!vbNS9o!}2~!}2I!$Kr/!s%%3iQ5Ng03AgS9pg03BSS9q!#X@$C<S9r!s1&eS9sQ1iQ4:Q1!-8m&O2g03DFS9tQ1iQ2DO2S9uO3Q!sf$Q!s<&!&CO&S9v!s9'@O2S9wO3S9xO3g03DoS9y!s\'w!se03pO2S9z!s4'nO2S9{O3!s]$E[S9|!|`$!#3U%O3!#3W+!$N1,!$My$3O2S9}f4!s;04O2S9~f4!$N6-f1Q7eO4!#4?Zw!#3XA!$]?$!'6y%2S:0!$ML,`!#}v+:1!$Ksy!#ES$s!t6+2!$IL:7O6S:3!tTE!ueG7O2Q8=Q:0!#w~2!v{R!tx98O6S:4!#8WEg03FGS:5!s7$nQ:0!$$z'S:6!#8bV9[!wx-7O8!s$%!#8kEWi2a4__x!$Ki$ai2b4__x4!s4$b!#95%B012X!s+$Y!}q91If4Q1Jf1!yP$S:8!$Kk'1Kf4O2f6!$q_%!'l5$3Q1If9Q1Jf3!+mZ$f4O!#:0'4!uB$!$L#1!$L3<a!s+$b!#:T$!s+$!$L?+!#[],5B!{K%9Q2`Q4!,gc$1S!#7Q'S!&Ra'!#7V,1Op+03Yp+050!#7e$!&8f$!#;I~!#;IGQ8]Q9aQ4}!s/$^Q9`!#;F~!#;FQ!$/w&Q1OO2!$0-2!#EO~!#EO~!#EO~!#EOd!$6A/!#39L_!#Du]8N!#Dn&9_!#Nm<!#e%&!}4%!x{~!x{]O4Q1vO4S::!#zP/!+wM'3FjS:;!#zR%o!#zRVl!#zR1l!#zRD:<Q6~O2S:=!#Rt$:=Q9!&Qz$!#h|-:;Q:<Q78O2S:>!sO&>!sO>9O2S:?!sO&?!#Je$!sO8:O2S:@!sO&@!#9R$!sO8;O2S:A!sO&A!yh%2!#u9/S:BeQ:Beg03H4Q:<Q!#tv$4gQ1iO2S:CQ5i!$Cp%6~Q9RO4S:DQ3iQ!s@/78!s@&E!s@49Q5oO4S:F!s@4:Q9[O4S:G!s@4;Q9_O4S:HQ3kQ:CO1S:I!#qx,:JO2S:KeQ:KQ1vQ4}eQ4}eg03IC!xu%50!xuWm!xu2m!xuDQ:IO2S:LeS:MQ:LQ8]g03JRS:!'b/%4o!t^&1!t^Wn!t^2n!zUFOQ5ig03K`S:PQ5^g03LlS:QQ!%'$$!#pr%!'Py$:RO3S:SQ76O4S:TO4S:UQ1IQ!u3-!su$Q!sp$Q:Q!%&q%!&?H/=!#sH':VO3S:W!su&XO4S:Y!z#$Q8!&i;$KQ4Y!$d0&Q4VQ:RO2!&gS&yO2S:ZO2!#8G~!#8GK!#8J6!$qG/1Q7f!#IlEQ!#HA[!tR$!#G6$2[O2S:[Q7{O3S:\!#G;I!t3G!$HZ-!'Z}&O3S:]!t24VO8O8!#K$|:[!#j7'h!#j7Q!vG%UQ7kO3S:^!#;s'!#H#H!#;{0i!#j%&Zf1!$H#$2S:_!%/H'f!s6$!+>1/!|<$`f3!#jd+Zf!$aj%!$lFA!#x<'Q4VfDp+03[O!tu%!#<[~!#<[Eg03N8S:a!&nr':b!,>R&iQ4UQ1KO3S:cO1S:d!s<'TQ2ZQ1QQ4UQ4VO2Q4Z!sd,eO2O!&ky&:fg03NYS:g!sF,hQ4y!#:S,e!#:H%e!sE$!$TD':ig03O@S:j!s`,kQ2b!t`&2S:lQ1I!s7&!sk$1JQ:e!sB$!sk,mg03OgS:!&qG+:oQ:c!u='V!uS$!sS'pg03PMS:q!sS,r!sS,:eQ4T!sS,s!sd$!s=$1iQ:ap!&qb':t!v]-F!v]&uO1!s9%!sN$!v[&FQ4R!s^-vO2Q4[!v\/wQ:g!sG-x!$Wc%!s4%!vc$4t!uy$[!s:$!un,zQ:j!s_-{!sK$!tZ$2!vT'F!t:$Q1JQ!&zV$!sd-|Q:n!sd-}Q:u!u{'v!vP0~Q:q!sO,;0!sO,4[p,1S!sP+;1!sa$i!t:$if5Q4iQ5FQ!&lx$!u1%Q:yeO1S;!$U5$[Q2bf0!sA&S;3f=!sY1!yA$Q4yeS;4O1S;5!yh+f8!#G'$!%;D$O2S;!$\I'!#9M,!#9GF!&qf%yO2S;!&s1-y!$\4':Z!vS+;!&s1&;!&s11y!&pC3;!&s10!sk,pB1!sF$;!#:d-!#U3'!#`/=Q!#^_+z!s/'r!s+$!#_|'!#\>$;<!#^j&oO2O3S;=!sU'{g03Q3S;>!#``$Q\S;?!{$%O2S;@Q9wO3S;A!#?h%9|O2S;B!tL&;B!#_J+!#_L9!#<6&4!s<82Q9~O4!#_O4!sa89}!sO1!#_s[!#9dFT!vK$vO2S;C!#:Q'w!#]9E!s=8g03RES;D!t]U:]Q8=Q5Y!#;5&6S;E!#;}H:\Q8=!#;}%!#]r$:]Q7UO3S;FQ;C!%&8,!uJD!%2]O:3!#RTA!t`%[!%2=$;G!w5$!%22D!#`XB!so&!%1LO!%5,f9O6!ufG7uQ7tO3S;H!ufJ!t=::!t=C!t/&!%4Le!%1P<;O!#dEL!#C=&!#X5$:RO2O3!#Ej0<O3S;I!#CV,!#d]L!#dU$!#dM:i2c4__p!#dm$ci2d4__p5!s4$di2e4__p6!s4$e!#6jA!#9Y'3O2S;Jf4O2Q:cg03RiS;K!#8N&L!#;I%2Zf4Q4SO2!#Ab'f!%21%!#;]&Q!%3,$7!#M7$f4!%3,$;M!%3,,8Q1JQ;M!%3,+!sY%:!#Mj%2Nf4Q39O!%37$S;N!sa-;!sa$N!%3h85!%3h&=!#N^&f5!#N]$!#:,/!#fma!s+$c!s+$d!s+$e!%4@,Q3;!#Gl'!s1$7z!$Gz$fGQ4UO2f!+1-%2spfHf>fMp+03?p+03Cp+03GO!&xq$!%4apEi2f2H!%Fj$fi2g2H!z3%gi2h2r!s>%hi2i2q!s2%ii2j2H!tR%ji2k2H!%4y$ki2l2H!zi%l!sh'm2H!%J}$mi2n1!'#U$ni2o1q!s1$oi2p2H!#_g$pi2q2H!$nx$qi2r2H!%#I$r!th's1!#IA$!-,S&!#KS%Q84Q:OQ7!z`$O!x|+!yC$;O!xP,O2eg03SFS;PQ:OQ:SO2eQ5^p-0g03TQS;Q!#UZ&TO3g03TnS;R!#U{,g03V8S;S!sL-S;TO4Q!sv%;TO2!%a<,101eQ:UeQ8]Q:Y!#jB%!':k$!&kQ%:V!tg&!#g-~!#g-~Y!#Q{O|!#fbV7\Q:_!}94G!$I}/[!#l<~!#l<~!#l<?;7Q;9Q;:Q!#GA0!x@08JQ;8!$|Q-Q8KQ53Q8L!xF_!$I3K!#:~1V!#:~&!#:p,!xYN9!,4s$Zf1!|$,!xh9!$I1'^!xh0!${-~!${-S!#4O60O2S;U!#Yk%!#4O&U!ud,O2e!#3R%:W!#4J'Q!#4E+XO3Q!#4@/Q!#4;+XO3S;V!#4;+V!#4;5Ye!$i^%g03VU!sn/!#j'$!sq$O2S;WQ:TQ3iQ;WQ:XQ3kQ;W!#LV$S;XO4S;YeS;ZQ;YQ6ZQ5fQ5fQ9LQ1iO2S;[Q4gO2S;\Q;\Q5fQ!s7$p-0f0!sM+p-0f1g03WdS;]!%rO%5iQ1=Q4gQ!$~:'!#gx$7!#gxU54!#gx0!s6%!#gx?f1O2!%5g$f!%3p%t1si2u1kn200112^00012112t12ui2v1a!s?&v!s?'^12`!{6$vS;^Q5i!up%Q5!$`g$i!#hi$O4!%A[+S;_!w&$\!sS70Q4SO4Q3oO4S;`!wI$\O1S;aO3S;bg03XoS;c!v[&2Z!#YK'UO2S;dQ4X!#Ba$2NQ4RQ2NQ2_Q1!'BA';!#\f$S;fQ;dO2!s@,Q4Y!%n]'2m!ty+1S;gg03Z@!%43%;g!#:R~!#:RFQ!%aK`[Q7SQ5!#ef'!%a@:1!'UU,!vA'!%aJ~!%aJM!#_c&UO2Q!#c%&!#_M-U!xH%!'Ya&!x\$h!#HT,!#_J&UO2!#by/;h!#[/$;h!#by/!#_A'!t>$!#bd,!sV$1JQ;h!#_6/!#_3'!sV$!#b,&;d!#_0,!#_,'!sI1h!#_&-!sX$i!t'$iQ:bQ:fQ:hQ:iQ:kQ:mQ:oQ:pQ:rQ!#bx3Q!{I&!v:+Q;e!v9-f!#f=$!{n+i!v80!sc+!v70i!v7&i!v73!t:,!v6/i!v6&i!v63!sU,!uj+f!v51!sH6iQ;e!v3,f!s:&1iQ:tQ:wQ:xQ:zQ:{Q:|Q:}Q:~Q;0Q!#b^0Q;2Q;3Q;5Q;6fEQ;4O1!#OB+!#|Q$f@!uQ&fM!sF2!'XC$fH!sF&!#b:Y!#`o6Q!#Pz/!s%4!#`x2tQ1iQ5bO2!$@a0s!s73r!s7,rQ1iQ;<Q9zO3Q!#`[&!#`]%!t-'p!sS4!sm$6!|@$!t$1q!t$,z!sV-u!s~,!t{';A!s`06i!s`0!sI%!#bi+Q;>!s8$@Q9v!#:C+!tv&!$Bo-!$Bq:!#an/:!#a~4OQ1if7O2O4O4!%jJ'!sV;:!sV&9!sV%!#bx,!s^A5!s^&8!t6&3!s\;!sL$6O2O4!tJ<:!tJ'O!#yzZ!#bSV!$Df%FO2S;j!#b^1!#G=I!$C#$|O2S;k!#bf2;j!#{7&S!#GT$!s3$5}O2S;l!#bvN!#^xO<!#`7C!tU$7`O2S;mQ5ZQ!#{e'!#fuZQ!#f&J!$f4%!#??$kQ7_O3Q5[O3!#f@5:0O3Q;m!vEe!#i|K11Q2h!#Aj$n!#>l'!#ba?n!v\~!v\7!vV+{!vQ8!u=&2!#D%'oO3Q;n!va~!va32iO2S;p!v\'!z`:=!#e,/!vJy!}D/;FQ;p!u|N!t#Al!#3//!vpw7qQ!$oH+!xB%XO2Q7t!u:+!vx;>!vx1!tJV:^!$,[+;o!$,[$;q!{uH!s[&q!~0%!sl+:^!#V;&!uG$:0Q7U!~U&!%RJ/!s$3!#j6Ri2w4__x!#in$wi2x4__x!#in$xi2y4__x!sb%yi2z4__x8!s4$zi2{4__x9!s4${i2|5__x1!#zj$|!#W[%B!$PZC!s%4:uQ!#jQ&!$PS%5!$%M'f:!$Pl$!#Cl'1If;Q2bf9!#BS&!#k'+NQ2Zf7!%us$!#Nz+!#k8'5O2f;!sp0!#CM%:!#CM$:!sx5Zf9!#k}16O2f<!sk7;O2f@!sc-f;!s[,7!#j{$!s[,!sG$<Q1K!%8e%!#kQ&;!#kQ&D!#kj'!tR%XO2S;rQ2Zf:!s3&s!#Xy+s!ud1!sN$!st$f9!v$/!s$%!#\%'!s+S!#lV<w!s+$!/U7$y!s+$z!s+${!s+$|!#]7$!s+$!%z&/2bfU!#IG$!v`%GO2fAfGfNfUf@!#l^-OfVfFf>fMf=fTf<f[p+01i!&9t$F!{P$!#lgdE!s+$!'oU$gi2}3H1!#R0$}i2~3H1!|f%~i302r2pB2130i312q!s2%1i323H1!tU$32i333H17!s3$3i343H1!}G$34!sk'53H1!s3$35i362r1!s2$6i372q!s2%7i383H13!s3$8i393H1!t:%9i3:3H1!sM%!'i3$}i3;2H9!s8$!$Wi$!'q7$i!s+$j!s+$k!s+$!#n>%!s+$m!s+$n!s+$o!s+$!'r:$!#n@$!#mt%!s+$sO:Q!#]%C2!$E{Vo!$E{1o!$E{D;t!%v[8O2S;ueQ!s&'6ZQ;\Q;^Q;`Q;aQ!#[[&!#Uc$^!%tt%8>g03[b!%iH&>!#Z^~!#Z^~!#Z^/!%eX$aO2S;v!#ZiNa!&=0~!&=0b!wJ~!wJ31!&'{V!&'5C!#=n$|Q;v!#>0%!&'@Q80!#8=%7~!wq$!&'4~!&'4b!#32=;t!%hI3O2S;weQ!s&'8T!}o%O2!%a-%]CS;x!sw&;t!#gB%;_Q;bO3S;yO3S;zeS;{Q;zQ4iQ5O!#g:%|Q;yO2S;}Q1hQ;|g03^OS;~Q1Vg03_\S<0Q6rQ5_Q3iQ5^Q76!s/-kQ5^!#lI%<!#4P$?Q9LO1Q86Q9L!&&$+!sA6<!#W<$!s<&!sk'2g03a6S<3Q1uQ9NQ:JQ2n!#6,R50!#l010!#6,6O2Q;XO5S<4O7Q!v>$<5dQ<5g03bHS<6p,2fxQ1VQ!uw%<1Q<2!ta&;Xp+054!tcQ1!tc21!tc7S<7Q6_!#7k$Q1u!&b[$52Q1xg03cYS<8Q71Q6VO1S<9Q3!%O4$g!#k9$!s4,!#k?&!s9&9F!sB,3n!sP/3o!s40p!sY,G!s/'H!s/&70!s8'=!s8'?!sa,6i!sa,J!sF'<!sF-l!t7/6m!s40!ta06!ta,9>!s/'@!s/'B!t&'2!s8'A!s/'C!s/'D!s/'E!s|-x!s|,!u,'9I!sF-{!tR0|!s40}!wp%!zf$3!s$aS<:Q3kg03dhS<;!#=-$7;O1S<!vK$:CQ!$a,'!$`t'!$`c'!$`R':HQ!$`[12@!$[x%9QO1O1S<!%WT%!sJ0!#qQ%!sB8D!s=83n!s=9o!s=9p!s=9q!s=9r!s=9s!s=85b!s=86h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9!vI96!vI96!vI96!vI96!vI96!vI96t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=%!$hk-!s$cS<>!t5$PQ:S!s/'WQ3kQ:P!#:$&?Q3k!$$d%:PO2O1S<@!sH'Q!$%#$;\Q9LO2S<AQ5i!s4%Q;`Q7<!u;%!s=0_!&j_+Q3kQ<A!t6'BO9S<CQ8[!#=Q%4iQ5fg03f4S<DQ5O!%va$2S<EQ5iQ!s9,Q!s[$O4S<FO2Q1hQ<Eg03gCS<G!#:S+5_!#:V%!#<?4<7!#;G'HQ!%wp&8Q<FO3dQ5`g03hJS<IQ16f0O1Q16f1O!&D>'6f2O1f1f0O!&B7+hhS<Jf3f2O2Q!s/$1O2O3S<!#WY/Q<J!-@k$!s/%0O2!sh&6f3O1!sA$!$Wg&<LQ<K!sB&4O1!t$$!sB&g03iR!0I-%3f0n20!$-&&12!s-%0i3<2b2pB013<i3=2b1!s2$=pB012`S<MQ!uR4<LpB113<!s+$=pB1!sO$Nf0Q1<Q1wQ20Q1uO1S<O!&5d&u!w@%!uM$!sK%!uO$Q1<Q<OO2O3dO!#R&$sS<Pf6f5f4f3f2Q8<Q;|Q;y!s+$!#C:&!#P,$5!$-0V2O!#?A0!s6$!#P,@<Qf0O3i3>1l!v7$>S<Rf1Q;~!yS7HO7f0O6ON!&{x-g03j6S<SQ<Qg03kAS<TQ<CO1S<Uf!+4'&6Q15O1S<VQ!+G9%3lKS<Wf0g03mXS<Xg03nfQ9Ng0404O2S<YQ<!#\L$76O3S<Z!v~$=Q1{!-G:%<[!%y9$57!yv'!-=r+12n!tf$41=S<]!$3g$53Q<QQ<CO4!&}x95!+&&%5!+%_$S<^!&}{,!%n>$<Qg042GS<_!uW&`O2O1g043OS<aQ<Q!se$g044\S<b!sJ&cO!+&X&!#\?&!&|/$!'#[/<S!xe&6!xeW3!xe23!xeFdQ!we,<VQ!w#+!vv+8!vv'e!vv2Q!vq+4Q<d!vq@!,Vt%5!,VQ$S<f!vq5dQ!vd%Q<aQ<d!s|&!vR9!'',E57!t@&5!t@&g!t@-6W!s@,!'%F854!'%F,57!'%F85!'}|%O2O2S<h!x@,f0!x<38!x<W5!x<25!x<Fi!x<C:!x<'j!x<<6Q<i!x<@8!vz&6!vz&k!x<5i!x</i!s|&!x<3!vA09!vAW6!vA26!vAFlQ<Uf1!vA51{!#:A$!vG&;!vG'm!vG<7Q<l!vG@!+'b%5!+'?$S<n!vG+1!vG'l!vG/l!s|&!vG1!{UG!,PN%5!,P'$S<o!{U4!,PE>5!,PE-5!,PE95!,PE,S<p!{U0!x4+;!x4W8!x428!x4FqQ<U!%A$%!x436!x4->!x4'r!x4<:!u1&<!u1W9!u129!u1Fs!yJ@!-l6%5!-kk$S<t!x8+4!yJ's!yJ/s!sS%!yJ4!v547!v5-?!v5'u!v5<!%7A%5=!v5W:!v52:!v5Fv!v5@!+'3%5!+&h$S<w!v5+5!v5'v!v5/v!sS%!v50!|WG!,Q6%5!,Pk$S<x!|W4!,Q,>5!,Q,-5!,Q,95!,Q,,S<y!|W1!wz19!wz-A!wz'z!wz<>!wz&@!wzW=!wz2=!wzF{!wz@!-r:%5!-qo$S<|!vj+8!wz'{!wz/!}h%!wz3!uV-?!uV&A!uVW>!uV2>!uVF}!uV@!+%7%5!+$l$S<~!uV+9!uV'}!uV/}!sS%!uV-!zPG!,PR%5!,P/$S=0!zP4!,PI>5!,PI-5!,PI95!,PI,S=1!zP1!wC'A!wC&C!wCW@!wC2@!wCE=2!wC@!-w$%5!-v]$S=3!v5+<!wC&!t}%D!t}WA!t}2A!t}F4!xY-=4!ti%!xY0!u>9!'~~%5!'~[$S=!'J1+=Q20!#fX$=6!sH,O4S=7!&`=+!s{-!sa3!uy+E!uyWB!uy2B!uyF8Q<9!uy+8!u&%3kQ<;O1O3S=9!v%BF!v%&D!v%&:!uF+>Q!uy%!s@%!-%R&ef0O1Q=7Q<MQ!#TE&6WQ=6!#T=%6V!#T=16W!#T='=6!#T=/!{z'n!sM$VQ1vg045eS=;!s7%O2dO3Q=6O3Q8<Q1=Q=6!sV$!u?9!-|U%5!-|2$S=<!u?+@!}K%!-|K&i3?1bpB013?S==f1Q6Wf0O6!s~;!,Te%5!,TB$S=>!s~+?!~i&!,T\&g046HS=?!#3dC!'~1%5!'}f$S=@!#3d3!'~$>5!'~$-5!'~$95FO1O1S=A!#3g&B!#3g&f@Q8]!{&1!vI-!tN&!/#o:@!uf$O4S=C!tQ,Hf@O2S=D!#<1+@Q1}O2S=E!t^,E!t^%FO3S=GO2S=HO2S=If0Q8]Q=CQ=H!&>]%1I!sn/5wO2S=J!&VR,S=K!sJ3xO2S=L!&VR$=M!sD260O2S=N!&VO$=O!sD34O2S=P!&VL$=Q!sD37O2S=R!&VI$=S!sD3;O2S=T!&VF$=U!sD3AO2S=V!&VC$=W!sD3DO2S=X!&V@$=Y!sD3!v@$Z!&V=$=[!sD3KO2S=\!&V:$=]!sD3OO2S=^!&V7$=_!sA0RO2S=`!&V1$=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=l!wD3pO2S=m!&Ve$=n!sD3rO2S=o!&Vb$=p!sA0uO2S=q!&V\$=!sN$sO2S=t!{6,!sM$mO2S=uQ!&Vb&!y`%O3!yN$lQ=t!s/$KQ=k!#3+%!#C@$H!+]V$1=!sr%f0!yY-!~[%p+01EQ=Jf8Q5wQ4iQ5^Q<WQ5wQ3iQ<V!+ex,<O!0xc$!s?'}Q3kQ<V!#7;$S=v!#S`$O6!tX$MQ=j!tX3x!tX15|!tR/AQ=Lf8Q5x!tR-xQ!s|2OQ=i!s|260!s|162!s|'f|Q=Nf8Q60!sy,60!sy3QQ=h!sy34!sy25!sy+xQ=Pf8Q64!sy-4!sy3SQ=g!sy37!sy29!sy+tQ=Rf8Q67!sy-7!sy3UQ=f!sy3;!sy2?!sy+pQ=Tf8Q6;!sy-;!sy3WQ=e!sy3A!sy2B!sy+lQ=Vf8Q6A!sy-A!sy3YQ=d!sy3D!sy2E!sy+hQ=Xf8Q6D!sy-D!sy3[Q=c!sy3G!sy2J!sy+dQ=Zf8Q6G!sy-G!sy3]Q=b!sy3K!sy2M!sy+`Q=\f8Q6K!sy-K!sy3_Q=a!sy3O!sy2Q!sy+\Q=^f8Q6O!sy-O!sy0!sp1R!sp2S!sp+[Q=`f8Q6R!sp-R!sp-O!&_f88]Q=nQ=s!}W3p!}W2q!t7+WQ=mf8Q5p!}T-p!u|3pQ=r!sy3r!sy2s!sy+SQ=of8Q5r!sy-r!u|=5u!sp2v!sp+RQ=qf8Q5u!sp-u!u|4!sv3m!#5n2!#6W%!+=s%!t&&QQ=uf8Q5m!t&-m!t&0Q=Ce!uu$DQ=GQ!&l},f@!+sF&H!'iQ$=wO2S=x!tQ+!s6%yO3!sY51a!sY&zO2S={!sY,!s6$|!#D:+y!u:/!sL%I!t#$!u8'Q4i!sO%O2Q=xf8Q=!#84,=w!w75=|!sy8z!sy5|O2Q={f8Q=z!sy-z!v<2Deg046b!sX$E!#J;/H!#J;VE!#J;1E!#J;Cg047@Q<:Q1!%i;$1Q=Ff<Q1}!'1E%=Q=F!uv$=G!uy'A!y03!t9$G!y0/!sa'AO2Q1{fA!t+$f0O6i3@1ApB213@O4O4S=}O4O4i3A3Hms!s>$!,3K$si3B4__rc!s:$B!s|$Ai3C4Hinv!s4$C!'00$n211100001012!#yR%pB0!sh$D3Hfr!sS$D!sSEE2HR!sR$E!sRC!s+$0!sL'0!sL-!sO%i3F1e!u-$Fi3G5Hacc!uQ%Gi3H4Hac!uK%Hi3I4Hsok!s4$Ii3J3Hfb!s3$Ji3K3Hv!s3%Ki3L5Hpin!sk%Li3M4Hsc!$L^$Mi3N4Hsc0!s4$Ni3O2L!wJ%Of0O!'76$Lp!'qv$!&ic$!'#}+4Q!&x82!'kt,5_Q7>Q!'kg&=~!$#`'3S>0O3S>!s0$2Q!'A[1>1Q!'@}1>0Q!'%C-!sp,!$FT~!$FTd!$`mU!%yb$8P!$`m2!s[C7SQ7n!$b@+!$F{C!%Z\$HO2!&,X$1!&Iu1Q!'%$~!'%$M1JQ8SQ8R!'$j4=~O4eQ!'$Z+Q!'$U9>2O3O4S>3eQ>3Q!'$P$!'$@'=~Q8ZO3S>4!'#o5>4O4S>5eQ>5Q!&g~'9TQ9eQ!&XK-!&KH-!&A\7!&>7~!&>7Y!${11!$x]%?!sD$RO2Q9{O3Q9x!$zX'!&<O?!$vJ&3!%[F+3!%[o2!&<@]lQ!&;S]:2!%[TH!sd:3Q!&8g/!&82&!$gAQ!$f>CIf3Q!&7e&;J!'\C$!%Q,$f2!&7R%!+&7%Q2bf3!&7R<!$b,6!$a[2!&742!&7&@<O!'qi$!&,G~!&,GH!&,B,!&%U%Q!&#V%!%~#$!%={$!$Qh$!$QU&!$4P2!$QK15_Q!$QK->6Q<2Q!$OH+>7dQ>7Q!$OC3!sN%!$OC0!$NH;Q!$NC%XO1S>8Q<:!#dc&Q<<Q<>Q<?Q!$>i,<BO9S>9Q>4!#^r%4iQ!$=b3!sF$O4S>:O!$=b%Q!$=]1!u@&!$=A->:!$=A$Q!$9R8!$7v6!sl'!$7v6Q<SQ<QQ<TQ>9O1S>;!$,o,1h!#F$$f0Q<XQ<YQ>;O!$7K'><Q!$7'3Q!$6~0>9!#gm1!$6d7Q<_!tJ&=!#q;'!$6Z$Q<b!s@&>!$6UI<dQ!u80><Q!$5$B!ts5!$4f7!tk-!$4f%!tc:!#s4;!$4L0!}K$!$4L'!$3_:<i!uF5!$22A!uF5!$1p7!uF-!$1p%!uF4!tR'lQ>;!$0Z,><Q!$0=B!tR5!$/{7!tR-!$/{%!tR2!vj=o!vj4!#nv'!$-t4<qQ>;!$,^,><Q!$,A?<s!u86!$'i7!u8-!$'i%!u84!t@+!$'L><v!t@6!$%t7!t@-!$%t%!t@0!vP=x!vP4!$%Z'!$$m4><Q!$$P?<{!t~6!#~x7!t~-{!sb%!t~2!#~x/<}!s~6!#}H7!s~-!#}H%!s~-!u|<!#}-0!u|$!#}-'!#|A<=2!td5!#zi5=4!td-!#yS&!td0!sf/!#y92XO1S>?p!#y9->@!#y9J=8Q>8!#T_$!#wf7!#wL/!t4%!#wL6>@!#wL/YQ>!#Tk$iQ6XO!#wL1Y!#wL'>?!#wL=XQ1vQ!#wG%X!#wG$>?!#Z3'>?Q!#vP$Y!#vP3!#v60!wq$!-Kl'!#v1:!#uo0!sZ$!#uo'!#u#L!s^$!#u#'=If0Q!#W@$p!#W9,p!#W1,p!#W%Gp!#VzGp!#Vtg!tl$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$Np!#V%'n200213?!s}%2!t-$!s'$i3P2b!t,%P!s+$?!+L}F!/=Z%4!/=Z;4!/=Z&4!/=Z>4!/=Z-4!/=Z94!/=Z7ei3Q4C16!u1%Qi3R3Q1!$V#$Ri3S3Q28!s3$Si3T2Q7!s2$T!#[nDU2Q6!sR$U!wR7!sR1V2Q!t?%Vi3W3Q25!s3$W!t3+0!s_;X3Q24!sS$X!t`EY3Q2!#[:$Y!sSEZ3Q2!tb%Z!sSE[3Q2!$YE$[!sSE\3Q2!s3$3\!sSE]3Q19!sS$]!veE^3Q1!wr%^!t$E_3Q!#O4$3_!sSE`2Q!tT%`!tTEa2Q!tS%a!sRC!sFL!xn6!#d&$b3A!,vY$3bi3c3Wao!s3$ci3d4Wlb!#49$di3e3Ww!s3%ei3f3US!%0@$fi3g3L7!xV%gi3h3L8!wa%h!v2Ei3L!z:&i!v3Ej2L!v3%j!sREk3L1!|I%k!sSEl3L4!t$%l!u%Em3L4!uV%m!sSEn3L9!tU%n!sSEo3L8!tU%o!sSEp3L3!w:%p!sSEq3L5!tU%q!sSEr3L6!wZ%r!vY?!yS%s2G!tT%si3t2G!}w%t!z3Bvi3u3_H!s_%ui3v3SST!s3$v!wsEw3SP!#;_$w!sSEx3_H!tb%x!sSEy3_H!xH%y!sSEz2_H!sR$z!sRE{3SSS!sS${!sSE|3RTC!sS$|!wEC!#;bE2!-Mx%2!-Mx;2!-Mx&2!-Mx>2!-Mx-2!-Mx92!-Mx7e!xU'}2A!zC%}!y6?!u|%~2A!#:_$~!sRC!xL2!sL?!xED!x?J402A!yl$40!sRE12A!s2$41!x=g:!x=&8!x=<7!x='8!x=?7!x=/:!x=:7!#@y8423HHIpB2142i433Hfl!s3$3i443HKF!s3$4i453HIN!uq$5i464HOU!~C$46!xmD475Hstrm!sU$7!w&E83H!~r%48!sSE93HHD!sS$9!sSE:3HPV!sS$:!sSE;2HW!sR$;!sRE<2H!~q$4<!sRE=3Hsp!sS$=!yZCi4>2HC!sR$>i4?4HGR!vd%?i4@2MF!s2$@!tAEA3_H!}c$4A!sSEB3_H!}d$4B!sSEC3_H4!sS$C!sSC!y>ED3_H3!ss$D!sSCpB013u!syEE2Z!sR$4E!sxH!#9NCp!#4$i!#O|$014Di4F2MP!s2$F!w6EG2M!z#%G!tRHu!sLH!ul~!ul1!u:%H3Hsc!u;$H!sS'1!{g<I4El!+Ae$4Ii4J3Eh!s3%J!xjEK3Ew!sS%K!sS=i4L3HS!z4%Li4M3HRZ!s3$M!t/EN2H!#4V$N!u>+!#Hf:4O3Hlk!sS$Oi4P3Hml!s3$Pi4Q3HRG!s3$Qi4R4HSPL!s4$Ri4S3HA!~C%Si4T3HDI!s3$Ti4U1X!s1$U!tZ$_i4V2m!#:c$Vi4W4reg!up%Wo").
Qed.

End Walk.
End FXG.
