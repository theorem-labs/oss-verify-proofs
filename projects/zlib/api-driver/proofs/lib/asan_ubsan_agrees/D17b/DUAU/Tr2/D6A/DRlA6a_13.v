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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DRlA6a_13 () := KReplay.lz_vm "#%BXC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DRlA6a_1<DRLE_FRAME6a!t/w9!t/&!t+p:!v5&A6a4AF!u/y4SPLL!yi25Logic2eq00C8!ya[PropExec4getrK!{=D!|R>1Z!|K/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=pow!we83and00!s^<2le!vp@1C!#3'w;ds_strstart!tj>t!wW_7BitsLib2BR!{xn6Segs6a8s6a_segs!#55xF!xu>mul!w[y>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strmI!~H?0!w^~_!yf$!t-x<ds_hash!t1$!#:?9x00I!#3OZ4LibA5ExecF7mstepsF!#;5gmkst!#4Et7s6a_rom!w2y?set_block_start!#E9;3nat00!#7c^6MemRel4cell!#5a;6of_na!#8s_8DSLayout6p!|12!uI24bool!uJa9!#>`$Tac6reg_inK!t;<list!#@\3!sF31K!t{A2!#<+f6BR_ou!w&i;dsl_scalars!swh:dsl_arrays!{Xl9TreeM!s0$tree_len!t{i9dsl_pendA!|#f9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#F_7notK!#RJB2!vDf5cell!xyi8p!#@:%K!#6@?2!sEA!#Hjl6ZIface7arr_len!s~xge!#7Okprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#>fn<DeflBlkApi6a:zsl_outA!#V2o!#Ic+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_fact!z>i6zp_outC!#6Z;length!#EAx:cs_out_!#N0{<cs_avail!#@lc!vN'5zp_in!t|y8cs!~it!yR,5dsh_K!t%x9dsh_flush!#cwx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!}d&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#CRd!|-'8z!#DH&!#hnmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#J`75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#rgA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!|1r7A_SHGOT!s}wVAR!#7[rSHB!#bh;4lxor!#vG?3!wbn7TrApi6a6ubt_S8!#DBxUBT_!#t4<6modulo!#?I_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#O/x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#:u2Peano2lt!siB5mkre!#j}34Znat5Nat2Z6inj_lt!$&472eq01!sb>9is_nonneg!tT69SatDivModCZ_div!sP&!sWJmod!sW2!ze;>pow_po!tX'!#r~7!$+M$!$%Y<:pow!sf9!#Rj+:comparison!sp>7!sL%eI!uV5:ZM!wh,!s\$!yf$!$7,=!#lr$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#r5A1!sxA=!sx0C!xo<4fin!#d$_:FillWinMem5apar!#[p,5Lists7ListDef3nth!xk=prod!#vV]!#7E'!#`K%_free:zr_!#Sh%K!tGA1!#7jm4DS6a=ds6a!$4J+!t+r9!t+'m!#L876eq_ind!$$,d3rdn!#pcC1!$F}:?!s<26BvBase=Z_to_le_bytes!#5|<add_0_!#B,,!ye16Forall02I!z{^6!#|z$8sidecond!$$<a!st'c_deno!#b-_!#~d+3mkE!#eT;3app!t5i6NoVa!#u/`!ss,2F!$%Yi3F0'K!xOo5!st_!$B{,4expr0:!stp3!stp2!stp1!wLp1K!$S9?5Instr;branch_!sX$2!tNp3!stf6!#9Q$!#92o9!#Pt$Sym6sh0_rd!#C^?2!#C@E8!sJF5!#A<H3!#B-D!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$>H8or!#8v`!$OJ-ed!#<,Rbytes_le_to_Z!#6dh=symex_read_le!#?:78!#?:$_r!yBI1!#=n;9mod_small!#QMA9and_morph!sOB6eq_if!$2588!#Ry$f!t;C6mkapp2!sLB3in!#T>68ZifyInst7Inj_Z_Z!#SwDapp!#`4n!$[_'sh_apartS!#AmB1!#@we9scs!#@xn=!tj%_of_rev!#Vm73and!u2a!t=,7pins_okI!#;nn!~wlvv!u\i8vb_go!#C`k8f!sup7rg!su$I!#<~l!#Yo=div_mo!#cU<=mod_pos_boun!sMBneg!sM25!~k%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#6[5!#[Y:3!#7/C5Psatz!#;t7!sO82!sOK4!#<$=3Pol!#YM7!u>;!tDL5!sOK7!tLN1!#?UE!#>gE5!#>g75False!#Pbg7flat_ok!#Oo<s!#Ze`!|S'sok!t5@fst!#@?J>Riscv!sE+8store_ok!#3@h>!#@B$!s{'!wG3!#ir%!#fP5!#iO3e!#xX@;bv_unsigned!#=oA7!#kS%!#p><to!$Vib!#71,!#6:%!#71\!$]+,6acc_in!sqg<rng_acc_litZC>!#@tk9!#@t&33FXG4Walk4FRsd!t1~alk3FR!#;2_7!wv%F7accs!{db!sr'8run_accs!#Drv5drlCA!zai;entry!$}Z$!uog<!~S$F!#j?%!#5Ed9sym!%#H%1!#?ifs!uf$!$,|]!sr5!tfg!u]-!#:'f3run!$ls=N00!#6P@5bv_eq!#;\freg!|bc!w5+_reg!#FTjchang!$^I`!st-sr_pi!$au`!u\&5sr_i!#>fginv!w?i4s_pc!snf9mem!#QCd!vF+_log!#pO[7CatExec6w!#oJ$!$+OvADI_s!$pV/!$B0x9AF_!u=&!v,cD!$UA$_!#r_0!wt_!$e%$;sub_frang!suhA!su-_later!s{f@!s{/here!$/t9x!#gvp!yE+7DI_eqs!$lVf@cell_write_other!#ag;tra!#4eg6s!$fwc!#6M+:!$v4$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Let HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.dkf_imgsh _ _ _ _ _ _ _ HF.
Local Ltac hisN := let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) in let b := eval vm_compute in
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) in constr:(HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b).
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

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

Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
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

Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.land7_kS by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.mod8_offS by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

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

Local Ltac frame_agree :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.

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

Local Ltac bcond_close :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.mod64_negS by lia ];
  lia.

Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRMSL in F;
  destruct F as (F200 & F192 & F184 & F176 & F168 & F160 & F152 & F144 & F136 & F128 & F120 & F112 & F104);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SPLL in K;
  destruct K as (K64 & K56 & K32 & K88 & K96 & K40 & K48 & K16 & K8 & K24 & K80 & K72).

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

Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

Local Ltac got_rd :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m ?a0 8 _ |- _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; lia);
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.length_code_bound i); lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ ?a0 _ _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

Lemma tfbr0_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xce8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_block_start X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd18)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 9; 10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_13 ()) [] "#4{xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Eg008MS1Ff2f1f0O<g009kS1G!s]:Q1EQ1Ff2O8g00;FS1H!sO%5flush!sI$f3O4g00<_S1I!u;%=9S1Jf6g00>@S1KQ!vE$>cS1L!v3/Mg00?AS1Ng00?]S1OQ15Q1MO2dO3O2g00@@S1Pg00AJS1Q!t\&L!v~11!s+'!sz&RO1S1SO1S1TO1!s$%S1UO2S1VO1S1WO3Q!ts$Q1Jf7Q!ti$!sz$!wb$XQ1NQ!tU&X!tU&Q1Pp,1SO1!s`/8!s`-1Q!xL%YO1S1Z!sh-Z!sh,g00AgS1[p,1S!u9-1!u6'!ya$\!u#'O1S1]O2S1^O1S1_!tG/9!tG-2Q!tB%`O1S1a!tG-a!tG,!vN4!s%D1!s%O!w;&bO1S1cO1S1dO1S1e!u?,!uI/f!s=7!sE,g!s,%hO1S1i!uj/:!uj1\O1S1jO1S1k!uj-k!uj/[g00BDS1lQ!w94!uX%!vV$mO1S1n!tD%oO1S1pO2S1qg00BaS1rQ1M!xN'!u]&sO2S1tO2S1uQ1hO2S1vO1S1w!t{/;!y01!zH$xO1S1y!t{-y!t{0Q1lQ1^Q!t$%z!t$&{O1S1|O3g00C>S1}g00CYS1~g00D5S20g00DSS21f9O1!|:$F5S22Q!s7%Q!u4,dO1S23O2S24O2O2f9Q!#33G!~T&<f;f:O<Q!tN$FQS25g00GXS26!yo:1!y]@2Q!}V$27O1S28!xo229O!y+52:!{$=1Q29O1S2;!s\5<!tm<!sT7=g00I3!v$=O6S2>!vM1g00JKS2?g00JhS2@!sV$O1!tE$!uT$AO2S2Bf<f;O;!v]%LMS2C!wAM=f<g00MeS2Df;O1g00OES2E!s2&PcS2F!s2&RAS2Gf;O1O?Q1}Q1Ig00S_S2Hg00T=S2If;O1Q2I!tr&O3!sL%Q!sG$U]S2J!sG%J!sG-IQ2HQ2@!s?%!uT'O3O2O2!z+$W@S2KQ1>Q1>Q2KQ1B!s%$}g00WZS2LQ26p,3RNGg00XhS2Mp,2fxfA!|'$<!#5X31!s57!s2+nO1S2N!wy1O!x45PQ1NO3S2Qf?g00YoS2RO5Q!tI'1!tI4!#93-2!tF4o!t/3!t9/S!t9&Tf0Q2RO5S2UO4!vt$!|jN@f0g00[IS2Vf>Q21f>O1O2!|{$Q!#<|B0O8S2WQ1}!x3%\oS2X!s1%]NS2YQ26fB!#=v%5Q1~Q1Vf!~b$Z!s3$[f4g00^VS2[f3O1O2!t%$O2S2\Q!sc%6f5f4f3O5!#?Z$!#?`%2]!s/%i201vpB1120i211w!s1$1i221a!s1$2!yw&!#5h$1!#5h,\O1!vY&^!#;^&_6S2_p,1p!vy%`O3S2a!sg9Z!sb&b!#68,!#8,$tO2S2c!#69$2dO1S2eO3S2f!tW<3!tW+gO2!zT:!#39'!z'6h!sd&iO3S2jQ16Q15O1S2k!}5%`BS2lg00`bS2m!xV$aoS2nQ2kQ2gQ!s/&b!s/'^g00bOS2oQ2k!|t$3O3S2p!|w$boS2qO3S2r!u?,3f1O2S2sQ1JfCf1O2O3!w_'31r!wI$!}`&!s$'i241MpB0124O2i251R!s3$5O2f0Q25Q26Q2:Q2<Q2=Q!#5A2Q2Bf>f=O;!z,$!#4pM@f?Q2Df>O1Q2E!s,%F!s,%G!{R$?!#46'Q2I!s?%!#4R5Q2J!sB%!#4M6>!#4M6!tvSAf@Q2Df?!tv%!s,$F!s,%Gf?!tv4?!tv>?!tv;?!tv5Q!#6>6Q!#69,!#4i'EQ2QfCQ!#4}$!#3oUDf0Q2VfBQ21fB!#3j+!#3F&Q2X!s+$!~W$!#J4&5Q!~K'!~F%!~A%!~<,!}Y%!|o%2j!{+$!z_'!zV%G!zb%t!zY'!zT7!zO'!zJ/!w~NCfBQ2DfA!w~%!s,$F!s,%GfA!w~4B!w~>B!w~;B!w~6!s{/C!s{>C!s{;C!s{3!xyMIQ2QfG!xy]H!xy%FQ21fF!xyBJ!xykK!#4Q-!xvJ!w$+E!w$>F!w$;F!w$4!s]/G!s];G!s]1!w]MMQ2QfK!w]]L!w]%JQ21fJ!w]BN!w]kO!w]]JfI!vb;J!vb1g00cO!#9UCLfKf=!#K,&dZS2u!sY/fL!sR'fKO8!sK%ekS2vQ26!sB%fK!w:$g00g;S2wfKO1!s5%hXS2x!sM'p!sM,igS2y!tY+fL!yo$g00k4S2z!sz%g00l>S2{!z2%2zfLg00mLS2|!#@;$Q2BO3!#X<$n_S2!#?N$A!sw&0O1g00o8S2~Q1@O1S30O3O1S31Q!sP'fNf1O1Q!s?%!#=U&61x!wP$6!wP1!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!zA%2wfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|VMRQ2QfP!|V]Q!|V%OQ21fO!|VBS!|VkT!|VV!x;2O!x;+N!x;/P!x;$O!x;+O!x;/P!sV$O!x;5P!x&+P!x;3P!x;AR!x;G!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!z#MVQ2QfT!z#]U!z#%SQ21fS!z#BW!z#kX!z#W!wq$S!wq$R!wq+S!wq/T!wq$S!wq5T!w`+T!wq3T!wqAV!wqE!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!yHMZQ2QfX!yH]Y!yH%WQ21fW!yHB[!yHk\!yHWwfV!w\/X!w\$W!w\5X!wK+X!w\3X!w\AZ!w\C!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!y#M^Q2Qf\!y#]]!y#%[Q21f[!y#B_!y#k`!y#W!wP$[!wP$Z!wP5\!w?+\!wP3\!wPA^!wPA!t62]!s}+]!t63]!t6A_!t6>!x^MbQ2Qf`!x^]a!x^%_Q21f_!x^Bc!x^kd!x^W!w;-_!w&+`!w;3`!w;Ab!w;?!sh%a!sy3a!syAc!sy<!x4MfQ2Qfd!x4]e!x4%cQ21fc!x4Bg!x4kh!x4Wzfc!v~3d!v~Af!v~=!sf%e!sfAg!sf:!wdMjQ2Qfh!wd]i!wd%gQ21fg!wdBk!wdkl!wdYg!vkAj!vk:fV!#^bOjfiQ2DfhO1Q2E!s,%F!s,%Gfh!#^b%g00oZS32Q26fjg010cS33!ti&!#jJ%g0121S34g012PS35!s8%oS36!vo$Dfi!#y|$14GS37!s:/O7Q1}Q!t',5_S38!t''MQ34!s%$5O1O1S39Q!sw&E!sc%Q!sr&E!sr96kS3:!sr-!se+F!se1F!se-g0187S3;!sj$Q!#n8&!v[&1SQ2G!sS$6!sQ%9HS3<!sQ$!sH$!sD'4!sD%:WS3=!sA23!sA%<:S3>!wmMkfj!sg'<g01=VS3?!sK$!vf&!uy&!uA&!sQ'5!y|/!|tMoQ2Qfm!|t]n!|t%lQ21fl!|tBp!|tkq!|tV!y@%lQ!{43!z1'!yE'Dfk!yE/!s5&!z+/mQ!zs0!zf-l!zf1l!s`6!za:!s`0F!s`0!z\$m!z\9l!z\&Q!zW%m!z<+l!zW&Q3=!s<23!s<$!zMNnfm!sb'<Q!zH-l!zH%!s,$!u$$!sL'!zH1!us+n!vU<m!vU1m!vU3n!vU<!s`0F!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}uWsQ2Qfq!}u]r!}u%pQ21fp!}uBt!}uku!}u\p!yZ<o!yZ1o!yZ3q!yZ<p!yZ1p!yZ3q!yZ9p!yZ1q!yD+p!yZ-!s<1!yZTrfq!sb'!yZ0p!yZ%!s,$!u$$!sL'5!}/7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|KUwQ2Qfu!|K]v!|K%tQ21ft!|KBx!|Kky!|K\t!xv<s!xv1s!xv3u!xv9t!xv1u!x`+t!xv-!s<1!xvTvfu!sb'!xv0t!xv%!s,$F!s,%!sL%5!{g0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$F!s,%!sL%5!{'S{Q2Qfy!{']z!{'%xQ21fx!{'B|!{'k}!{'W!x:$x!x:9w!x:1y!w|+x!x:-!s<1!x:Tzfy!sb'!x:0x!x:%!s,$F!s,%!sL%5!zG-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$F!s,%!sL%5!ywPp+01@Q2Qf}!yz]~!yz%|Q21f|!yzAp+01A!y}jp+01B!z$W!ws$|!w]+{!ws-}!s<+|!wsW~f}!sb'!ws0|!ws%!s,$F!s,%!sL%5!yX+=f~!tJ+}!tJV!x7$f~!se'!tM0}!tM%!s,$F!s,%!sL%5!y@RDQ2Q!w=$!yC\p+01C!yF$!xy$Q21!s-$!yLEE!yLnF!yLW=!tw$!wj'!w5$!wmZC!va&G!uq'!ws/!s:&Q2E!s0+F!s0+!sX+5!yL&!tGQ!t'$C!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!yFPH!yF&F!yF`G!yF+E!yF&E!yFEI!yFnJ!yFW!waQF!uU&!w/$D!wa$1}g01>oS3@!sG$O1Q1}!sz&!s6+Q2yg01@MS3A!t1@!t#&EO1O8!vq$!si%!#gT%!wi%!$de'EO2S3BQ1E!#c13!xB$!#r%@!yg1F!yg+F!yg+F!yg+F!ygTL!yg&J!yg`K!yg+I!yg&I!ygEM!ygnN!ygS!sP%f0Q!x{%H!x{2I!x{'Q!xvIH!xv'!t\$I!xv/IQ!xi=K!#wlB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#t%>!zI1J!zI+J!zI+J!zI+J!zITP!zI&N!zI`O!zI+M!zI&M!zIEQ!zInR!zI[!xZ,L!xZRL!xZ'N!uf%!xZ-M!xZ>O!#y]B!tNKM!tN'O!tS$!tN/N!tN>P!#v2<!z$1N!z$+N!z$+N!z$+N!z$TT!z$&R!z$`S!z$+Q!z$&Q!z$EU!z$nV!#5K[!xHLO!xH'!vN$P!xH/Q!xH>S!#{TA!wC%!sf=T!#{T:!y-1R!y-+R!y-+R!y-+R!y-TX!y-&V!y-`W!y-+U!y-&U!y-EY!y-nZ!y-]!w`$T!w`>W!w`IU!w`+U!w`+U!w`+UO1O5g01Af!vwC!%$w'ra!w+/,2HH!vn%1}Q1~Q1E!sD$O2Q1~!sN&!$w''eO1S3CO2S3DO2S3EO2S3F!sa,20p,1SO2S3G!$kf$p,!$zR2!$nk74O1S3HO1S3IO1S3J!$hu33KO2S3LQ!tE%MO2S3N!tE&22Q20!#vX'!u+$Q1[!#vi+2?Q1M!$Yp,2S3OO2!sp$O2S3P!u4/!#lP'!sm,!#la&!s[0Q!s[1:!s[3:!tJ1J!tJ-R!sm-S!sm0!$&d&!sm+!$&u-!s[,T!s[1!$n0&2S3U!s^'!s:&!w?4bO1S3VO1S3WO1S3X!vy%Y!t'&S3ZO2S3[!t-/g01CHS3\!y]$!uX/!s8'!t>$[g01DTS3]Q2Hg01E4Q2G!ui'!th$^O1S3_g01FU!sA/S3`O2S3aO2S3b!uW+c!tL/H8S3d!tL,22!tL$!s8'!#gl$g01IC!tA3eO2S3f!s{+gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3n!#Ql%FQ3n!#5@O]!#5@%[!#5@_\!#5@'Z!#5@%Z!#5@D^!#5@m_!#PVV!vK$1}Q3NQ3m!vTPa!vT&_!vT``!vT+^!vT&^!vTEb!vTnc!vTW!vK$1}Q3PQ3l!vTPe!vT&c!vT`d!vT+b!vT&b!vTEf!vTng!vTW!vK$1}Q3QQ3k!vTPi!vT&g!vT`h!vT+f!vT&f!vTEj!vTnk!vTW!vK$1}Q3SQ3j!vTPm!vT&k!vT`l!vT+j!vT&j!vTEn!vTno!vTW!vK$1}Q3TQ3i!vTO21!vT&o!vT_20!vT+n!vT&n!vTD22!vTm23!vTW!vK$1}Q3[Q3h!vTP5!vT%23!vT`4!vT'22!vT%22!vTE6!vTn7!vTW!vK$1}Q3cQ3g!vTP9!vT&7!vT`8!vT+6!vT&6!vTE:!vTn;!vTWcQ3gg01Jbp!#Lec~Q20Q1F!#F\%FQ1EO2O2g01L=!t'i!sN'O2S3oQ1~!s6'Q1L!#Lk%pO2S3q!tC$M\!tC]A!tC'g01O9S3rQ3B!#O/71Q!#N%$sO1S3tO2S3uO2S3v!tP$PS!tPU!#OJ6!%@:0O1S3w!tv,S3x!#m[$R6S3y!#lN'3wO2S3z!s-&{!{~$yp,1Sg01SNS3|O2S3}!s=%!#OK+3OO2S3~!s='!#Ns-S40!s='!#NU&3RO2S41!s=&!#M}/S42!s='!#M\%g01TXS43O2S44!sm$!#Lj'3aO2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4!w[$3{Q4;!~=PA!~=&?!~=W!w2%+02@!~=+>!~=&!%B>G!sf$f0O8S4=Q!~a8B!~anC!~aW!vo$1}Q3}Q4:!vxPE!vx&C!vx`D!vx+B!vx&!%9L,!vT;F!vTnG!vTW!vK$1}Q3~Q49!vTPI!vT&G!vT`H!vT+F!vT&F!vTEJ!vTn!%7,V!vK%1}Q40Q48!vTPM!vT&K!vT`L!vT+J!vT&J!vTEN!vTn!%5|V!vK%1}Q41Q47!vTPQ!vT&O!vT`P!vT+N!vT&N!vTER!vTnS!vTW!vK$1}Q42Q46!vTPU!vT&S!vT`T!vT+R!vT&R!vTEV!vTnW!vTW!vK$1}Q44Q4!#niO2Y!vT&W!vT`X!vT+V!vT&V!vTEZ!vTn[!vTW4Q45!yP%!#>IA!uY$!%?\%1UfS4>!vY$O!%?G$1WDS4?!uK&!%$X$3|!ve%!s=,!#C6/!sB48!sB>!#C@,!sB3!#CE-!sB4!#j$&43!sB%2HQ2HQ1~!#CK+f1O2S4@!#iN$f2!s5%AQ3bO2S4B!#mt$f2O2S4Cg01XXS4D!t,&^f4f3O4!w5%S4E!w>+000i274len'!wL$7i282P!s2%!v^&YkS4F!tu+!$4J'FO2S4GQ1Q!w9%O2S4H!u/$g01[BS4I!w9,!uA-d!uA0JQ1~Q4AQ3fO2S4KQ!tg1!t_%!tY/\eS4L!we53!vi$L!w&5!s?0!#G2/3!#qB&eO2S4M!sK&Z!#ku-e!z]'!zW1!s$/!}pP^!}p&\!}p`]!}p+[!}p&[!}pE_!}pn!%-LV!}6%[!x{%!{Z+\!}19\!}1>\!}1>\!}1>\!}1>\!}1;4@Q4BQ4CQ!|U+a!|U1N!zl>Q!|B+\Q4GQ!|&&Q!{}%\!{}/4JQ4KQ!ssBL!v85!{C-\!{\;\!{\3!{Q+]!{QS!vQ/]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1O!x$H]!x$5]!x$6O!x$E]!x$;]!x$;]!x$<^!x$P!#4QOb!#4Q%`!#4Q_a!#4Q'_!#4Q%_!#4QDc!#4Qm!%6?V!yk+_!{B9`!{B>`!{B>`!{B>`!{B>`!{BMe!{B1P!{BH`!{B5`!{B6P!{BE`!{B;`!{B;`!{B<a!{BQ!vO/a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1Q!wgHa!wg5a!wg6Q!wgEa!wg;a!wg;a!wg<b!wgN!#4%Of!#4%%d!#4%_e!#4%'c!#4%%c!#4%Dg!#4%mh!#4%^c!{%>d!{%>d!{%>d!{%>d!{%Mi!{%1R!{%Hd!{%5d!{%6R!{%Ed!{%;d!{%;d!{%<e!{%O!vM/e!wI>e!wI>e!wI>e!wIMj!wI1S!wIHe!wI5e!wI6S!wIEe!wI;e!wI;e!wI<f!wIL!#3JOj!#3J%h!#3J_i!#3J'g!#3J%g!#3JDk!#3Jml!#3J^g!zc>h!zc>h!zc>h!zcMm!zc1T!zcHh!zc5h!zc6T!zcEh!zc;h!zc;h!zc<i!zcM!vK/i!w'>i!w'>i!w'Mn!w'1U!w'Hi!w'5i!w'6U!w'Ei!w';i!w';i!w'<j!w'J!~fPn!~f&l!~f`m!~f+k!~f&k!~fEo!~fm30!~f_k!zE>l!zE>l!zEL31!zE1V!zEHl!zE5l!zE6V!zEEl!zE;l!zE;l!zE<m!zEK!vI/m!ve>m!veM2!ve1W!veHm!ve5m!ve6W!veEm!ve;m!ve;m!ve<n!veH!~&O32!~&%30!~&_31!~&+o!~&&o!~&D33!~&n4!~&_o!z#=30!z#M5!z#1X!z#G30!z#430!z#6X!z#D30!z#:30!z#:30!z#;31!z#I!vG/1!vGM6!vG1Y!vGH1!vG51!vG6Y!vGE1!vG;1!vG;1!vG<2!vGF!}FP6!}F&4!}F`5!}F'33!}F%33!}FE7!}Fn8!}F^33!yaM9!ya1Z!yaH4!ya54!ya6Z!yaE4!ya;4!ya;4!ya<5!yaFg01^@!#3u&g01_ag01`<!s8'!}I$g01aU!s83bj!s\-d5Q2ng01eRS4[g01f\g01gfQ1<g01hLO2O1Q2oQ4[O1O!wF%g01i`!sw%1g01k@!s2&!td%fIO3!uZ%!yb+5g01l_S4\!%iC&!s%/9O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bg01n6S4cO5!sv-Q4cQ!sA$oMS4d!%7}&!sF+6Q4\Q4bQ!s\16!s\%Q4dO!$+4O3;!}<&9!}<`:!}<+8!}<&8!}<E<!}<n=!}<V!tW+8!vq89!vq-!w%%!&tj5!us$!}o&!s_';Q1[Q1VQ1LQ1;O1S4eO2S4fQ4b!$L@'5!sW;3XO1O2S4gQ4bQ1q!sO=1:O1S4hO2S4i!sR$LQ11!s%R!&p`?!$KC%4j!tR>!$L#&3H!sT'k!u5%l!ta$!&t^5!&vT'O2S4m!t%F27O1S4nO1S4o!s^'p!|-$20`S4qQ4mg021>S4r!&pw$2S4s!s~AjO1S4t!sQ%u!tw8!$vg'!s/%m!v642S4v!t3=!tx$2S4w!yU$qQ4vQ!tl-x!tl>9O1S4yO2S4z!xC'bO1S4{!sZ;XO2S4|!sR$!ul>4n!tI%}!t_${!v=@4tO1S4~!sW$50!v=;!v@-!$yo4O2S51!|Y/!xG5`!sP,2!t2%Q!&vm2!tR$1S53O2S54!&e{$55!&e{$56!%n20!s$'!#5QO@!#5Q%>!#5Q_?!#5Q'=!#5Q%=!#5QD!%RNm3B!#5Q^=Q!#4G>>Q!#479>Q!#3|$!~|4>Q!~Z%!~:4>Q!}m$Q!}S4>Q!};%!|_4>Q!|O&x!s?5z!{/8>Q!{q:>Q!{a:>Q!{I%!zm1>Q!zS%!y|<!si/?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB;?!vB8?!vB@!}>P!%V@%3B!}>`!%V@'3!%V@%3A!}>E!%V@m3F!}>_A!y\;B!y\;B!y\;B!y\;B!y\;B!y\;B!y\;B!y\;B!y\;B!y\8B!y\A!sg/C!v#;C!v#;C!v#;C!v#;C!v#;C!v#;C!v#;C!v#;C!v#8C!v#>!|[P!%YU%3F!|[`!%YU'3!%YU%3E!|[E!%YUm3J!|[_E!yA;F!yA;F!yA;F!yA;F!yA;F!yA;F!yA;F!yA;F!yA8F!yA?!se/G!ud;G!ud;G!ud;G!ud;G!ud;G!ud;G!ud;G!ud8G!ud<!{}P!%[k%3J!{}`!%[k'3!%[k%3I!{}E!%[km3N!{}_I!x~;J!x~;J!x~;J!x~;J!x~;J!x~;J!x~;J!x~8J!x~=!sc/K!uI;K!uI;K!uI;K!uI;K!uI;K!uI;K!uI8K!uI:!{GP!%\i%3N!{G`!%\i'3!%\i%3M!{GE!%\im3R!{G_M!xc;N!xc;N!xc;N!xc;N!xc;N!xc;N!xc8N!xc;!sa/O!u-;O!u-;O!u-;O!u-;O!u-;O!u-8O!u-8!ziP!%]R%3R!zi`!%]R'3!%]R%3Q!ziE!%]Rm3V!zi_Q!xH;R!xH;R!xH;R!xH;R!xH;R!xH8R!xH9!s_/S!tk;S!tk;S!tk;S!tk;S!tk8S!tk6!z3P!%^W%3V!z3`!%^W'3!%^W%3U!z3E!%^Wm3Z!z3_U!x,;V!x,;V!x,;V!x,;V!x,8V!x,7!s]/W!tP;W!tP;W!tP;W!tP8W!tP4!yUP\!yU&Z!yU`[!yU+Y!yU&Y!yUE]!yUn^!yU_Y!wj;Z!wj;Z!wj;Z!wj8Z!wj5!s[/[!t5;[!t5;[!t58[!t52!xwP`!xw&^!xw`_!xw+]!xw&]!xwEa!xwnb!xw_]!wO;^!wO;^!wO8^!wO3!sY/_!sr;_!sr8_!sr0!xAPd!xA&b!xA`c!xA+a!xA&a!xAEe!xAnf!xA_a!w4;b!w48b!w41!sW/c!sW8c!sW-!wcPh!wc&f!wc`g!wc+e!wc&e!wcEi!wcnj!wc_e!vq8f!vq-g021\!u|'g0236!v=C!%Jj3!vJ%!%MY$O!'Gx%g024QS57!#w<$XO2S58Q20O3g0251!sp&3HWF!xr%1~!#xs0!'ib%S59O!'M\-2Q1~!s5,!#yN3!s%$5!'kT'S5:!s,%;!wx$2g026F!tI;3O!'Iu-2Q22!s5,!%NF%4yO2S5<!sq&7[!sq720Q3`!se%3`!s^'hO2S5=O2S5>!sa$8o!w&^Q35!&m]&g02:MS5?g02;8S5@!sA-!u8&0!uR'O2S5Ag02;PS5B!zm&5@Q2[Q22g02<5S5CQ35Q20g02<WS5D!{7$0O2S5E!&nu'!vG'!sD%!t%-FO<g02=1S5GQ3^O1S5H!v+'_O2S5Ig02=VS5JQ!#|~'K!sG&54!xE&0!s?&L!s?'!%}3'!s+%S5MQ5J!'sw'5N!s\'^O2Q!s\+1z!s\3Og02>G!zG-PQ!%{5$20!s7$!t='8O2S5!$nI/S5Rg02?8S5SQ1MQ1sO2S5T!vw'MO2S5U!so's!w8,!tl$!$Oc%S5!$L,%S5X!sQ'!s_$Yg02?`S5Zg02@<S5[!t0%f1O3pB0000i292Ha!~3$9S5\Q5YQ5ZQ5L!~g-9S5]Q!tj%3CO2S5^Q!t_+3C!t_+3D!v1'S5_!s/'`!sw'!tG$3C!tG,!tA'a!sH&!sv&D!vv-!sF$b!tI&!{E%c!tI,4h!tI+5=!tI,d!s/'e!tI04h!tI5f!tI0!sk,!tI'g!ul'!w1$h!ul-t!ul,u!tI,i!s/'j!ul1t!tI5k!ul1u!tI3l!ul'!~k$m!ul-y!ul,<!tI,n!s/'o!ul1y!tI5p!ul1<!tI3q!tI&23O2S5r!tI,23!tI+!#8W$!t@%s!s/'t!tI023!tI5u!tI0!sk,!tI'v!}0$q!{B&w!{0'qO2S5x!}3-u!}33yf2Q5Dg02@`S5zg02AFS5{Q!{m&O2Q5UeS5|O1S5}Q5sf5Q!s3%~Q5nf8!s3%60Q5if;!s3&1Q5df>!s3&2Q5_fA!s3&3Q5WQ2og02AgS64O1g02BSS65Q!s3&C3S66Q2H!s3%QS67!s3+oS68g02DSS69!s;'E>S6:g02E]S6;Q6;g02F=S6<g02F]S6=!#;,$GHS6>!#6''6?g02GkS6@Q!s<%!#5{+6AO4g02HRS6BO7g02I2Q!t;&Q6<O2S6Cg02ITf0!vR$Q2lg02JFS6DO2S6EQ1I!s9&ff0f2O2Q6DO3dg02KR!tM%f1O3O4S6Fi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q5Af0i2=7__arith!s<$=i2>8__sat109!s8$>i2?!s8'7!s8$?i2@!s8'5!s8$@i2A!s8'3!s8$Ai2B!s8'1!s8$Bi2C7!s8$9!t#%Ci2D!s7&!s~%Di2E!s7&8!s7$E!sN'F!sq'0!s8$F!sw'G!s>'2!s8$G!tI'H!s>'4!s8$H!ts'I!s>'6!s8$I!uE'J!s>'!tF%J!s+$>i2K!s>&1!tF%Ki2L!s8'!uK%Li2M!s8'!tR%Mi2N4cstr!s4$NO4Q5?Q5@!'+1+4Q4bO1S6G!}s%!#<J&1ZO2S6HQ!#==3Q5C!#<w4FQ6GQ1Z!#=$&ZO2O<Q5HQ5IQ5KQ5MQ5NQ5OQ5PQ5RQ5TQ5XQ5\Q5]Q5^Q5`Q5aQ5bQ5cQ5eQ5fQ5gQ5hQ5jQ5kQ5lQ5mQ5oQ5pQ5qQ5rQ5tQ5uQ5vQ5wQ5yQ!}g$Q!}`$Q!}Y$Q!}R$Q!}K$Q!}D'!}2$Q!}:&Q!}5&Q!}0&Q68!{i,:Q!|t$Q6<Q!|j$Q6AQ!|U,ZO2O4Q6BO7Q6CQ6!xh%:!s+$;!s+$<Q6Hf!we%=!w}%!xC%!xa%!s+$A!s+$B!s+$C!s+$D!s+$E!s8-F!sJ-G!s\-H!sn-I!t$-!y9&!s+$K!s+$L!s+$M!s+$NO4O@g02L1g02M>S6Ig02MZS6J!}i$HO2S6KQ35g02N:Q3w!#D:$2sp!#D?0O6S6Lg02OSS6M!s`%Q20Q20O4S6NO4Q6IQ6K!y4+6LQ6NO4O2Q3xQ!%iCY4!$c;%4!$c;_4!$c;'3!$c;%3!$c;D4!$c;m4!$c;V!%hw\4!$\I%4!$\I_4!$\I'4!$\I%4!$\ID4!$\Im4!$\IV!%hw\4:!vT&8!vT`9!vT+7!vT&7!vTE;!vTn<!vTW!%hw[4>!vT&<!vT`=!vT+;!vT&;!vTE?!vTn@!$cMV!%hw[4B!vT&@!vT`A!vT+?!vT&?!vTEC!vTnD!vTW!%hw[4F!vT&D!vT`E!vT+C!vT&C!vTEG!vTnH!vTW!%hw[4J!vT&H!vT`I!vT+G!vT&G!vTEK!vTnL!vTW4Q45g02P3!u9$!u[++04Hp+03i!#bo,4IQ1^Q4!&IH%4H!&X0$2Q!vZ$J!sa/Ip+03j!sa/J!$ZY&!#N=$OQ4b!$o@'!sl$RkQ2HQ6OQ2H!uN$?Q65!+$i$6PO1S6Qg02SGS6R!sw&LQ1Pf0O1Q4bO4g02TMS6SQ6Pg02ToS6T!t/02O2S6UO3i2O1z!ut$Of0p,1Sg02UlS6Vp!+Y8$6Q1IQ6QQ!t4+K!+YT'!t6$Q6UO3g02VMS6Wg02VnS6Xg02X<S6!u`'Lg02YHS6Zp+04Ng02ZRS6[!xc$nQ2H!u{%n!u]$V!s9'!&3}%!s=%!v|%KO1!s6'!$r_&2oQ2HO1O3S6\!+Bc$!t[$ZoS6]!s0$\<S6^g02]ES6_O4S6`O3S6ag02^OS6bg02_]S6cg02`kS6dg02b9S6e!$nV6!s%U6GO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}g02cGS6~Q1]O1O2S7!#`v$S71Q1h!tl$5O1Q6~Q20O1O4S72Q2nQ!x#$dUQ2qg02ec!sF'!sN/3!sN%Q6bQ6cQ6dQ6}Q6~Q!yi%!t2&4!t2:5!sb&!sk0}Q1]Q4^Q!w:/!u;$76O1S77O1S78O1S79O4S7:!tu+fUg02gcS7;!tW$}!tJ&<Q1!&:J$1Q!+]4%7=O3S7>Q7;Q6}Q!#g~%2Q4k!sD%?O3S7@O2S7A!td,!sm%!u96B!u9920Q4b!u9&!t|%CO1S7DO4S7EQ2oQ6X!zc$7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7Mg02hoS7N!|K'!|,$3KQ1^p+01]!#S&~!#S&Pp-0!}C$!#S00g02jKS7OQ2Hf!z9$PQ!#]D+jiS7Q!#S?6g02kMS7R!#S[8!#Sr??g02l1S7Sg02lXS7TQ2HQ13O2S7U!#T#%S7Vg02m;S7W!sp7f3O6S7XO7S7YQ2~Q6;O1Q7VO8!#T_:i2P4__x1pB012Pi2Q4__p!s4%QS7Z!v7&!#pf&f0O2S7[!v+%\!s:&!s3$!#:~-P!s+$QS7^f0Q3!+8z$+036O!#\|$=i2R!#ZE%8!#]H$Ri2S!s8'!sJ%Si2T!s8'!#Z{$Ti2U!s8&7!#]I$Ui2V!s8'!#]J$Vi2W!s8'!t$%Wi2X!s8'!t$%Xi2Y!s8'!#]#$Y!sP'Z!s>'!#]#$Z!sz'[!s>'!#]#$[!tL'\!tp'!#X@$\!tv']!s>'!#\s$]!uH'^!s>'!tF%^!s+$Ri2_!s>'!tF%_i2`!s8'!uN%`i2a!s8'!tR%a!s+$NS7_!#\W~!#\W~!#\W3?!#\W+3KO2S7`!#\ZB!#mz%KO2!#\b/R!w6%!wT%!s+$U!s+$V!s+$W!s+$X!s+$Y!s8-Z!sJ-[!s\-\!sn-]!t$-!x+&!s+$_!s+$`!s+$!w`+a!w`7S!&J&&!#{p$cO1S7bO1S7!s0$dO2!#mg+!s4$!#t|%rQ1M!s7$S7e!#lL0!#ml/7d!#ml2!#mi/!sb0!sC$!y?up-0!s%%Q2H!#6Q8m_S7f!x`$!y5%f1Q!s6%!s+&OQ2Hf2O2S7gf2!sK'O4S7h!s5/O4!ym+!#7,;n=S7i!z18!#7D9!#6R94O6S7j!z}@g02naS7k!u8$UQ7`O3S7lQ7S!#di&hO2S7m!{8&O7!tPR5O6S7n!|OA!t=$g02oDS7o!v~$!tH%MO2S7pQ10Q3s!#=Q$q!tU+O7!#8s+Q!vHO!~%A!#q''2!s%O!%->Q!$,/$!s$_S7rO2S7s!vV&gS7t!vg$!#<e$YO2S7u!#4@&wO2S7vO3S7w!#<x'x!wu;6O6S7y!v{-!x#EQ!wz%!wo%7c!%9G%!wl$8!#=T<!#=L&b4__x!#O`$b!#=R$i2c4__p!s:%ci2d4__p3!s4$d!}Z2g030JS7zQ1}f!&yb%f!#6U$S7{!zx$O2Q1}f3Q1~Q7{Q3u!#Q#$!#>T%7rQ1Qf2!vA$O2S7|f5O!sm'2!sm$Q!#4c2!#>d,b!#>j$!s+$c!s+$df0Q3vQ1~Q3rp!'$h$7}Q3G!#kY&Sp+02Np+02VO!#;e$!#8E$!#7y}i2e!#<m&!#?a$ei2f!s8&9!#9q$!#x6$NS7~!#=#~!#=#R!#6~3Q!#FB+!~9X7U!zj$!#5>&!~H&]O2S80O3S81!|''82!soA81Q6@Q7l!#5h+!{I@Q!#E[&f0!z]%!tB%3O2S84Q22Q83Q7{!#XU$112P!#UW$O!#Di$!#>U~!#>UQO:Q2KQ6PQ6!'/&$!#W70M!,+n&30dS85Q!#Ve$OQ!#V`ULO1Q!#VG+Q6]O3Q6^Q6_O4S86Q71O2!~9%!+$^'O4Q6SQ6Pf0O2S87!$>C+31nS88f0O1Q85Q86!#PT'2O3S89O2i2g2bs!wo$gO2eQ!#X|+Q6`Q72O4eQ6WQ6XQ6aQ73Q7LQ5!$&%$HQ85Q6`!sx,S8:Q8:O3!sk43O4eS8;!sn-5Q7KQ!#Pj5q!#Pj$7_Q7aQ!}E~!}E~!}EbpO2S8<O3S8=!}E+>!}EB=!}Eb!tB$?O2S8@!}E$?!}E~!}E~!}E7!{\&74!|A7!|7$89!#eM%!{e75!{e4JQ!{/0:Q7Ig032kS8A!#d-+!#eb,KO1!s0,f2g034?S8BQ!#b,0H!|`&!~^+f0O!#>/$O!{j~!{jq!{SBg034]S8CQ!#X]'!zeAS8D!v6+f0!v-%1!s>$Ef0!vG&cO1!zV~!zVZQ57!xI-!#Oe$2?Q1XQ2[Q4^O1S8FO2S8GO2S8HO2g035DS8I!s[-8HQ5?!#ZW'!s?,O2S8JQ!&}B&!sQ&O2S8K!#CX$!sC3!tK0AO2S8LO2S8MO2S8N!tH%gS8OQ8JQ8K!s+$Ng036PS8P!s4$JQ5Dp-0Q8JO2O3Q5!zu%H!t3$Hf!#Q]$6!s4%!#9d$76S8QQ2!#pH$2O1i2h1y!sM$h!sS%S8R!|#7!$6=%!u_-Q8HQ8Mg037TS8S!tF'!s%-1r!tR0!s18!sJ$Q2H!t,%g038:S8T!t|+8]S8UQ1r!t|&4O2i2i1m!sc$ii2j1n!s1$jS8VQ1MQ1M!$84&!v_$WQ8GQ8LQ!tl82?!tlE!sJ$!tl+Q!tg'Q8UQ2?!tb,!t]%!tX'XQ1!s%$!tX&XO2S8YQ8FQ2Ag039AS8Z!#tx&!s%%[!s%$!tO9!sm'2[f0O1!t9&6S8[Q4^Q2A!sD'AO2O<OBOBO<O6!#4>lSQ1MQ8L!#Y--!s4$!#Y-$8M!#K>&S8\!#X~58L!#X~?!se,!#X~&!#5UN8\Q61Q5iQ62Q5dQ63Q5_fD!$Fe$8]!#>NE!#T?O7V!#>hC6@!#Ps/1d!#Ps,S8^!#Ub-!t2l:!#R#-7!#R#B!zM$}Q7[Q22f!$L1$S8_!#4F$7]!~r$Q5=!#?=%!#PV'!#7q'fO!s,$\O!#eN$=!#6V,!#7|~!#7|Je!s+$!#P7%O4O3O6O8!#?fL6}O2S8`Q1]O2O1Q4^!#?d&!#Go%!#Hp-79O2O3!#?{=:!#?{0AQ7HQ8B!#J~'HQ7z!#Tq$Q2cQ7=O2S8af0!#U-&!sK$7?O2S8bQ2d!$#d'Og039f!#~j%SQ8b!#Hc$|!s,&fH!#H[~!#H[~!#H[N!#q`'8c!|=H!#HBU!#Na$d!|4%!#H6~!#H6jS8e!u2%!y2'O2S8fQ22!y0$!yg&3|O2S8gO2O2e!yA~!yAs8c!w~E8d!wf~!wffQ8fe!#JC~!#JC~!#JC1!#Rj07?!#WL$h!}Q$l!#JTG!|w$!#d4%7?O2!|p$!x-~!x-g1~Q8bQ8gO2eO<Q6OQ!$4d,!#7q'!#Yb$7<O2S8iQ7=O2!s<,!#9T$jQ20!#fY$!sW%j!uw%1[Q8i!#g0%!#9C5A!#9C0BQ7G!#Z74!~X$!#Z808e!#T-O<!#T-XB!#T-3F!#T-0!$-U'!#;H0!tg>NQ!'wa%4b!#<s7!$9Q'!#<q,!#;g$Q!#U9+!t6$!$9~,!s/+f0!tW%!s@-!#U2'!sI+!#U1~!#U1Y8DQ!#S^$!ut'!#S]~!#S]\!vs'!#S\2bO1S8kO2S8lO2S8mO2Q8I!sU,8m!#SV%3UQ22!s>/O2S8!'hV&!sB1!t1/!#M}$oO2S8pO2S8qO2Q8OQ3UQ8n!s+$qQ8PQ3UQ3U!#S8%3U!#S8A8R!yS5!#N-&!$@k'Q8mQ8pQ!#R^^!#Qq'8WQ8lQ8o!#Qf_!#Q5'8YQ8k!s/$!#P}L8[Q4b!sc%O<S8r!#P`t!{m;!#Px$o!#Px/o!#Px+p!#Px+s!#Px6o!#Px@p!#Px2!}+'8!}+%s!}+$n!#P`4Q!#PY~!#PY9!#<Q03Y!ze$!#za11eO1O3S8t!#G4'u!#Pot<O3S8v!#PmU!#{''!'vF'8w!#Pu0!%'|%eO2S8x!#Q$6!|o&p+02e!#Q#~!#Q#s!#>[0!#<mF`!#>T$!#;5;!#=6%D!#Q&AEO4eg03;DS8y!#<j$O2O6!s$3g03;eS8z!sa/!$E@%2Q7MO3O4S8{eQ8{g03=2!so$!t6'MQ86O!$Ef&7E!$Ex2!$F2+!$F_&!$Gl&!sJ-!$Hi372!$F5+!s$3S8|f0O4Q!t}+MQ86Q8|O4S8}eQ8}g03>FS8~Q!$T<$!$T9$P!,l9&MQ1NO3O2S90Q!-'c$}!sO9X!sO+1!-'X,S92!sX52bO2S93Q1_O3S94!sy<a!sy+5Q1iO3S96!sR<k!sR+7Q1wO3S98!sR<y!sR+9Q1|O3S9:Q5ZO2S9;O2S9<O2S9=O2S9>O2p+04IQ8~Q92Q9>p+04H!s4$4Q9=p+04G!s4$6Q9<p+04F!s4$8Q9;p+04E!s4$:Q5Zp+04DQ1NO4!s$,!tm,90Q1PQ!#|;'P!#|;VMO!#|;<9?Q6eQ76O1S9@O2!+T/&!tK&1!tK&9?Q6}!sD43!sD,70!sD45!sb-~Q1hO1S9A!sL47!sL-dQ74Q9AO2S9B!sO49!sO11!sO&C!sO&5ZO!$[S,S9DeQ9Deg03>aQ9?!yr&nQ6J!#in$?oS9EO2S9FQ!$t|$9EQ1MQ9@O4Q2nQ!s=0XQ6}!s=6ZQ70!s=6aQ9A!s=6kQ9B!s=6yQ9CO4Q2oQ9F!}X1S9GO3S9HeQ9!yl$1}Q3G!#Vq'!$9SR!s%~!s%&5;O!$9fB9I!sIC!s$CS9JO1S9KO2S9L!$7%%!'jk'VO2S9MQ22Q1VQ!sJ%NO2S9O!sM&3o!v]$!'i},RO1S9PO2S9QO2S9R!sv0!|J%NO1O2S9S!#s\+N!%%2$9IO1S9TO2S9UO2S9V!t4'!#Gj0!tV%WO2S9X!#3O%YO2S9!s0$[O2Q8~Q3GQ9L!#Lx~!#LxQ7ZQ!$Qr19!$Qr&!#=G,!#L{~!#L{G!$Y4~!$Y4d!#F?]X!$AgF!#Eq+9\O7S9]!$BLIU!$Pv+!zZ%^!sn+_!#EXB!s+$Q!$Xc'f1Q!$AI%DO2S9`O2S9a!#EV$!t%%b!$Xd4f0Q3G!ym~!ymcO4Q8~Q9OQ9[!s/$MQ9!z%~!z%~!z%H!yAAv!#m#/Q7X!$IIJ6?!s`$tQ!#N#-1UO2S9cO3S9d!#Lb&!z-QQ1~Q3wf0O2f!%SN&0Q1Qf1!t&&!$U60!z/-!+J<$p+03=!#4w~!#4w~!#4w~!#4w~!#4w?U!#4w/!ytK9dQ6@Q!#4f'!#4cVf!%Os$!#XN$9eQ9K!yQ:!z0$!yT$!-<W%!y[~!y[_!#4e%RQ9ZQ8~Q3oQ9Q!#?8~!#?8Zq!%[^'+02^!}C~!}C~!}C~!}C~!}CI!#^R%p!%F$'!$ZdK!#?>-P!se,!}SZp!}S&f1!st$!#7}8o!yc~!ycg!}K&VQ9Y!s/$SQ9U!}K~!}K[!#LH'fO1Q24O2!$3V2!}\~!}\~!}\~!}\~XQ!$:%/!}&MT!}&^8_!|{+T!#;O<2!$9_,!y;~!y;k!}4&XQ5!#;Y$UQ9W!#;Y~!#;YZZ!#kS1!||~!||~!||~!||~XQ!#r6/!#R`V8wO2Q!#RH:U!xJ~!xJhO4!#hH/!#^?-g03A=S9f!#hH%Q!#hHVNO!#hH=gQ6|O2S9!%py%9hQ9KO2!#`d19fQ9gQ76O2S9i!sO&i!sO>7O2S9j!sO&j!#?q$!sO88O2S9k!sO&k!#6>$!sO8CO2S9l!sO&l!tI'!#h>-S9meQ9meg03BGQ9g!#h7&XQ2HO2S9nQ6M!#~a%6|Q9KO4S9oQ2nQ!s@/76!s@&p!s@47Q9PO4S9q!s@48Q9TO4S9r!s@4C!st&sQ2oQ9nO1S9t!#h'-uO2S9veQ9vQ1NQ5ZeQ5Zeg03CV!x^&R!x^WO!x^=Q9tO2S9weQ9wQ8~g03DeS9x!#t#%Q!tD&S!tDWP!y|?yQ6Mg03F3S9zQ2lQ7;Q!%A2$7=O3S9{Q2qO4S9|O4S9!xk$!tb-!sc$Q!s^,4!s^,~!s^%:0O4S:1!s^?@!sP&2O4S:3!sP?>!sP&4O4S:5!tZA6}Q1pQ53O3S:6Q6DO4S:7O4S:8!#h4$:9O2S::O2S:;!#h4$!#X}%{!$:}'1z!$;K$8xO2!#82&!#8+$!#88$!#8+-!#8>$!#82~5_fB!$Ut$:<!#89,!#8<5!%/T,!%/j&2Q7hO4f1!%/V,:=!#8cC!s=9!#]pF!$+q$!%%_$\O2S:>Q80O3S:?!#^k&!%,-A!t3G!$,e-!-zf&O3S:@!t24VO8S:AO8!%-Lw!t[$:>!#gL&:BQ7j!#a?Q!%26'mO3S:C!#E~'S:D!#<_Gb!#<e/2!&0f&1[f1!$Uf$!&/c+f2O2S:!+96%S:F!$4;%1}Q:Ef3!#al+[f!$B+%!$4f&:G!#=Y3b!#=_+!-Sa$1zfFp+03;O!%AU$=!#<E,!#=_~!#=_Eg03G?S:H!&2z':I!,1-%2HQ1tQ2!z]$JO1S:K!s<'^Q1[Q2?Q1tQ1zO2Q57!sd,L!%X|+S:Mg03G`S:N!sF,OQ5V!#;q+:!$bS%:L!sE$!vs,Pg03HGS:Q!s`,RQ22!t`&2S:SQ1}!s7&!sk$1~Q:L!$HU%!sk'Tg03HnS:U!sk,VQ:J!u='z!uS$!sS'Wg03ITS:X!sS,Y!sS,:LQ1^!sS,Z!sd$!s=$2HQ:!#9h$1XO2S:[!v]-X!v]&\O1!s9%!sN%[!$@j&l!s^-]O2Q58!v\/^Q:N!sG-_!$;z%!s4%`Q1}Q5QQ22Q58!s:$!un,aQ:Q!s_-b!vF$!tZ$2!vT'X!t:$Q1~Q!&?B$!sd-cQ:U!sd-dQ:\!u{']!vP0eQ:X!sO-f!sO,58p,1S!sP,g!sa$H!t:$Hf5Q5DQ5zQ!&/2%!u1$Q:`eO1S:hQ!$cO,!sA%S:if=!sY1!yA$Q5VeS:jO1S:k!yh+f8!#QH$8!sK&S:l!#:A&!#K;RS!$:h':!&4Y-e!$@K+x!vS,!&4Y&:!&4Y1e!&363:!&4Y0!sk,pB1!sF$q!#;R:!%96'!%Cs3!s%/nQ64g03J:S:rg03JfS:s!$-:$KOS:tQ2HQ4aO2S:uQ!s?$Q!s:&`O2S:vQ!sS'L8S:w!s1&a!sG$!'AB':x!sZ'_O2S:yO3S:z!s9'^O2S:{!#B0$g03MBS:|!s{+MnS:}!s1%NW!|0%O2S:~!sc&35O2S;0O3S;1!tk'w!s+$!t@+bO2S;2O3!sE'z!s/'{Q!t$$Q!ss,!&CS&S;3O3S;4!#Cn&g03O@S;5!y5$;6!vP%Q;6!#>o&!#D:$!#>s5!#?#66!%G_%4O2S;7O4f6!#?1+f6!sY83!sY&6O2S;8!sY1O4f1!t<>2!sa&!vF$9!t<4!%HtL!%I3;3OlS;:!#>+U!#wQ$XO2S;;Q8CQ6!#@`&O6S;<!#>4H:>Q8C!#>4$g03PPS;!s=$;;!#Ai&TO2S;>O3!s6&4nO2S;?!%C9,!#@W|!t@%28O2S;!#B#&S;A!%Ea:8O6S;!#CVE!s=:!wIW:@!w>4C!w>J?!w>+Q;!sr'7UO3S;DQ;@O3S;E!w%L!t8@;?!tr0!v<D!%PUf9O6S;F!#d@Ak!z>&7`O3S;G!x`$!%PE&S;H!%PHS:O6S;I!v'B!t5%!%O}&S;J!%P$G!v2g;O6S;K!v2G7wQ7vO3S;L!v22M!v2T<O6S;N!v2BL!v22O!%S4]!%P8<=O6S;P!#jNK!$j;1=!$Th&!$SK'S;QO8!s$/!#KcFi2k4__x!$bp$ki2l4__x4!s4$li2m4__x5!s4$mi2n4__x6!s4$!%/@$Q!s+$c!s+$di2o4__p!sb%oi2p4__p!sb%pi2q4__p!sb%q!#?&G:\g03Q3S;!+<H%S;S!#C_$f3!#F;'f6O2f4!#F,+!#B`+5O2f7O2S;TQ:JQ!sj,U!#G<&[f5Q1]!$j>$2?Q1tf3!sY'V!su,!t>$6Q20O3Q!%S'$;!#V~$f6!%S'$;W!%S',<Q1~Q;W!%S'+!sY%>!#WY&Qf6!%VK$;X!s-&Y!sd-?!sd$Y!%Si87!%Si%fA!#XP&f7!#XO+!#CB'!s+G!#P/0k!s+$l!s+$m!s+$n!#PG$!s+$!%TD%!s+$o!s+$p!s+$q!%TV,Q3zO2S;!&Sx'!s4$[Q7!$I%%fI!#L7$;\fCfIfBp,!&AX%fJfHf@fOfyp+02_p+02cp+02gO!&CO$!#QV$!#Q2vNi2r2H!%Tj$ri2s2H!#Rp$si2t2r!s>%ti2u2q!s2%ui2v2H!%kC$vi2w2H!%Vz$wi2x2H!%l#$x!sh'y2H!%lQ$y!s+$3i2z1q!s1$zi2{2H!#jd${i2|2H!$\i$|i2}2H!$k7$}!tc'~1!&F/$~!#iN%!#UO%Q85Q9yQ71O2S;]!yT+!yv$;]!y$,O2eg03QPS;^Q9yQ9{O2eQ2lp-0g03R[S;_!#_t%9|O3g03S8S;`!#`=,g03TBS;a!sL-S;bO4Q!sv%;bO2n010!s#$20101eQ9}eQ8~Q:1Q:;!#`A,v!#`A+u!#`A4!#qM-!#`A~!#`A6Q!#`:A!#_k~!#_k$:>Q8<O3S;c!#?r2!#^O/!#\WfpO2S;dO2S;eQ!#\G'!#[}Guf7!#[}~!#[}]Q:H!&]j';fQ!#[b+q!#[b,u!#[b%!sN'g!#X+,;hQ:N!sA,i!#[]/;g!#Sk$;g!#[]0;jQ:Q!s[,kQ!#[M-!s[$1~Q;g!#Ww0;lQ:U!s[,m!#[H,u!#Wv-;nQ:X!sN,o!sN,;gQ1q!sN,p!s_$!s=$2HQ:[Q:^Q:_Q:aQ:bQ:cQ:dQ:eQ:fQ!#XF0Q:hQ:iQ:kQ!#W:[:mQ:oQ:pQ!#U{\nQ64Q!#TA&Q:y!#Sn3{O3S;q!#Ur0]O2S;rQ;!$[o%Q;5O2S;s!#SA&s!#SA-S;t!#k9?4!%sw/3O2S;uf4!#kG,;v!#RdC;7O4!sZ/!s2/O4S;w!#}nY;AQ7yO7S;x!#NvZ!#N0I;cQ8CQ!#MlM!#Ilg7O6S;yQ!#L=>;BQ!#KMv;FQ!#JO>;IQ!#I_b;K!sd-!#H\&S;z!#H[J!#HS$!#HK$!#H/4!#H#$!#Gw$!#GoG!#G4'!{G${!#[f$|Q!#G'-4Q1p!#G'-2O2!#Zw$}!#G''!#FC$7!#EL%4!#Fv%~!#F8,8Q1~Q;~!#Fv2:!#Fv+4Q3wO!%s,$S<0!sa-;Q1~Q<0!#Fs85!sW&1O2f=!#Fv'5!#Fv>S<2!#FmK!#FaG;ZQ!#FK';\fI!#F=-@fO!#F92?S<!$/M-!#F<w!s+$!&hd$s!s+$!&lu$u!s+$v!s+$w!s+$x!sJ-!#Ed%!s+$z!s+${!s+$|!s+$}!sz-!#EH94O2S<4!#EH0<4!#EH/!#DK%9~!#EC'Q!#E>':0O3Q!#E9/Q!#E4':0O3S<5!#E4'<5!#E44:1!#E4$3Q::!%7R0!$~T'8b!tW$S<6O!%6p'~Q3GQ<6!$h-~!$h-c;O3S<!%zl-!$;?~!$;?~!$;?8!#>nE!v]9:!%/Y;!$;Q[!$gOJ!%Db$!%,u+!$;_N9a!#4W%1!%Aw$!#pk1!$g16>O3S<!#Pn$!%,^~!%,^e!%,X1!#3-46}O2S<9!%Dz0<9!v%,!#3-+7@!#3-62!#3-=2O3S<:!#3-+:!#3-53!#3-$5Q:9!#Q<+2d!tZ%8a!#Q4YJ!#Lz$tO2Q3G!'%f+2c!#9{0!#3>pf?Q5|O1Q5_fC!s0&!#Qev:B!#Q,p7]!#PpP2cf@p+03<!#Pp/`!z[-!{c~!{cFN!$&:'tO2S<;!#Pw'p!$&#,t!xz$Q!'A#&!sP$<!#Py,<=!$&#'!sB$>!#Pz/<<!#Pz$<<!#Pz0<?!$%|'!s\$@!#P{/!s\$1~Q<<!#P{0<A!$%t'!s\$B!#PT+2c!#P|-<C!$%t'!sO$D!sO,<<p!$%t-<E!sa$H!t:$!#P~~!#P~v!#Os,!#NTD!#N5~!#yW,!#N56!#JG~!#JG?!#J3,f4Q!#Ir,!#GtlQ!#G>~!#G>~!#G>B<O2S<F!#G>1F!#G>67>!#;664!#;6=4O3S<G!#;6+G!#;655!#;6$8!$[0%1}Q5xQ1~Q54!tM&!u'&!$GW$2S<!%VN$lg03T_S<I!tH+1PQ1qO1S<J!&iH%DO3S<K!#;t8!#D8~!#D8NQ2!%Lkp9\!#UV-!$'/[!&6;+<L!#w}O!wi%M!#x$1!%LMN9`!xa%;e!#E]'53!zJ+!~#/!%cW$!#EV$!%L3~!%L3iQ8~Q<HQ<K!#O3~!#O3Q!z93!#a7%!%h}H8<Q7SQ<M!#lj&!xO:Q<Hf!&]9~!&]9Wg03U_!#3A+qQ4b!$dX~!$dX~!$dX-!&in+<L!#O[HS<N!t=&7\Q;e!#OO4S<OQ!#U4~!#U4~!#U4~!#U4~!#U4A!#6r$8=Q;;O3S<P!#UBUS<!#UE2Q;d!'\<$!#UF8S<RQ!#U9~!#U9jQ5?g03W4S<S!&xH'4b!#@h%!'Kh&XO2S<T!'Kh+<SQ2[Q1~g03WN!s]+!'Kj,!%f6+!#7c~!#7c~!#7c26AQ7SQ;;!#7cCT!#7c~!#7cXS<UO4Q1=!#DH&qg03X0S<VQ1<f0O2S<W!#QE%WQ1[Q1qQ8kO2S<!$TN$+03_f1g03XZ!sg+Q!sb%1O2S<YO2S<Z!se$YQ<!yA$[!#?y$!s<+!s{%!$Rx$O2S<\Q8OQ<ZQ<[!sJ3!%nK-XO1S<]O2S<^O2Q8QQ<ZO1!%p1@<YQ<Y!%o}%<YO2Q<XQ<^!%ow9[!%o%D!sJ$Q!&Ai71[!&Ai8!u`$q!&Af&qO2Q8kQ<]Q8r!%n|$f0O4Q<\!{~~!{~T!#\M7!#{K%g!$h6/<_!#H9Y!#AO@=!$Ks+1!0jS%2S<!&wz+!sc?<`Q6@Q<P!#Ga'!#IE_!%8#$!tIP!&7;,!#T{H!z>'!|Z$8?f1!%,f&1[Q8?!#6l%a!#O1+f1f2!sI%2!#IV$3K!|W%!#TT4f0!}P&JO2p,1SfHO!$|t~!$|tWi303Hx0pB2130O2i312HxpB013!'+y$6O8!$}42!#gz%1pO2S<b!#h5-!#LY,Q1}Q!#RK&Q!#RF0<bO1g03YAQ1QQ53!so$!&cK$D!0LY$e!#TA1:6O4!#Ti47!#Ti=7O3S<c!#Ti+c!#Ti58e!%#f/g03Ya!st/!$|8$!sw$O2S<dQ9|Q2nQ<dQ:0!s/'2!s/'4!s/'7Q2oQ<d!%d?-S<eO4S<feQ<fQ6WQ6J!t#$EQ2HO2S<gQ2!yz$hQ<hQ6JQ!s7$p-0f0!sM+p-0f1g03[0S<i!'Ff%6MQ1=Q2X!&0x+!$ze$Y!$zeVVO!$ze;f1O2!&T}$f!&S'$321si331kn200112h000121132133!s:&2!s:&2h12j!y^$2S<jQ6M!uT%Q6M!uO%!${V$O4!&2u+S<k!vi$h!sS74!sS4l!sS<6}Q1]O4Q4^O4S<m!sN@pO4Q4bO4S<n!tK=<!tK4o!s{?20!s{+p!y&$hO1S<qO3S<rO3S<sO3S<tO3S<uO3S<vg03\;S<w!'L5&dQ1[Q1QQ1lQ1QQ3L!'o1,<x!#gX%y!#im$!s@-zQ1{!#D1'2[!t|+1S<{g03]LS<|!#=$&{O2S<}!#DA~!#DA~!#DA86A!#DAB!#Gp-!vV'!#DS~!#DSZ~Q<;Q<=Q<>Q<?Q<@Q<AQ<BQ<CQ<DQ!#m#2IQ:MQ:OQ:PQ:RQ:TQ:VQ:WQ:YQ!$sn3Q!yT'=0!$BR+<x!#pX+<y!$BR$!sN+!'Q4,S=2Q:N!sA,3!#pV/=!+-v%=1!#pV0=4Q:Q!s[,5!#pU/=!%^N%=1!#pU0=6Q:U!s[,7!#p',y!#pT-=8Q:X!sN,9!sN,=1Q<x!sN,:!s_$!s=$!#pRZfEQ:jO1S=;!uk+f@!#>K$@!ui&S=<fM!sL&=!sL,HO2S=>Q22fH!sO+?!$s]Z!#q=AQ!#H+4!s%0!$CF$r!$B~/6fO2S=@!s:'u!$p',!$oq$9O2S=A!#8n%!$D''!$ps:6gO2S=B!$ps'!t$,!sE%GO2S=C!sb3;rO3Q!$pt+!$DT%O2!u%4!sW'=@!$q}+v!$Ef,!sF+AO3S=D!u+<=B!$FC2!$F5';r!tX9!$E|&S=E!$rB?!$E@&:!s625!$F4%8O2O4O4f2!s\:;8O4!sc4:!sc&:!sc%!$Fc3!tC;!s^'9!tC&3!s\84!sL&7O2!tJ$!$G6,O4S=F!$$oY!$qqJ!$p,%7O2S=G!$md2!$qw'7bO2O3Q;>!$qi,S=H!$C|Y!$grB!#Lt%1Q3VO1O2S=IQ6@Q!%4u'O7S=J!#zO~2H!%nI&!v&$=GQ7`O3Q6AO3!$p~6!t|'!#>L%=KO3Q=I!vH0L!vHZ!#q,E!tM%3WO2S=M!#NqG=M!vm4N!vm~!vm$!vg'80!vb8<`O3S=OQ=MO3S=!#Q~'!$xe~!w|%xO2S=Q!vU'!$mp/!v$y!|s0DQ=Q!${KM!t#@;>!$wHP!#UoVsQ!%wL+!z5%HO2S=R!$sp$=S!tJ&S=T!$R$:>O6!#WDa:C!$aB+<`!%>`$=U!{_H!zD&U!~$%!$b0+!wV'!uP%=KQ7U!~M&!&qB/!$QQ%=V!$s4P!s+$!$-6-!&{3$ni344__x7pB0134i354__x8!s4$5i364__x9!s4$6i375__x10!s5$!sW$!$-{1!#?kI!$rm'5!#EO&Xf:O2f6!#EB-W!$Pr$22f9!#Ak'X!$R_,Q!$pW$3K!#Lr-!#FG'f5O2f;!sv/Y!#Bn+:!#C<$:!s~+Z!$S_/9!$sd16O2f<O2S=[!$t[4;O2f@O2!$1:+;!s^,7!$RZ$!$tA1<!$tA$1!$S3,;!$s$&D!$+a+!tU$hO2S=\Q1[f:!s3&]!#Yh'=]!um1!sN$!st$f9!v1/!#]61!$S{2=^!sA;!s++!$3?<!$s|,34!s+$5!s+$6!s+$!,aD$!'IZ522fW!wB$!vc&IO2fCfIfPfW!$sk0QfX!$so%?fVf>f]p+01I!'b3$FS=!#MQ$!$4Ep!$49/i383H!+>v$38i393H15!s3$9i3:2r2!s2$:i3;2q!s2%;i3<3H18!s3$<i3=3H17!s3$=i3>3H16!s3$>!sk'?3H14!s3$?i3@2r1!s2$@i3A2q!s2%Ai3B3H13!s3$Bi3C3H!+@3$3Ci3D3H!+@R$3D!tr'E2H9!s2$!+;_$!$6Fr:Q!#\rCT!#\rVQO!%XY<=`!'F68O2S=aeQ!s&'6WQ<hQ<jQ<lQ<uQ!#YC-<zQ1v!#Xh'<{Q<|Q<}Q!#SmO;fQ;hQ;iQ;jQ;kQ;lQ;mQ;nQ;oQ!$l@1=0Q=2Q=3Q=4Q=5Q=6Q=7Q=8Q=9Q!#Q>fQ=;Q=<Q==Q!#PS~!#PSE!#Mh&!#O2';2!#Mh&!#PQ,!$lc&!#M]%Q!#MQ/!#JvD!#ITD!#HSD!#FvD!#EP~!#EP1<!#EP$!#E46!#=ij!#=a$!#=Y$!#=Q$!#=Hb=WQ=XQ=YQ!#;q4pO2Q!#;`,!#9F~!#9F4Q!#8R~!#8R$pB213!#7w$!#6W$!wU$3!wU$3<!s+$!tL$!#7{&!s+$?!s+$@!s+$A!s+$B!s+$Cp!#7S,p!#7M~!#7M==`!'LC8O2S=beQ!s&'!#6N+mQ<t!#6N'p,!'}c&Q4^Q8Fg03^oS=c!#}-&F!$ELm!#g|~!#g|L>!{k$AO2S=d!#h/M2A!#h&~!#h&Z!$${~!$${U!$8w=!#NS8!'b?B!$8o%1Q=d!#Ms%!'6gQ84!#H/%83!x1$!'Ww~!'Wwn!~OA6}O2S=e!'?+-O2S=feQ!s&'!~M,nQ<s!~M5qQ4bQ8kQ!~H,kO2S=gQ<U!yj~!yj~!yj-!'^dA!$?M$!y_+S=h!ybK@Q1~Q<a!yZ$S=i!y]~!y]~!y]$=e!$'1%Q4b!yR%jeQ!s&'!yR,oQ<r!#HI22d!#HIa!#Gw~!#Gw+!#Gq~!#Gq0!%5Z:{!#n=+!#H$%D!#Ge3!#nB'!%5;?!#mo83Q!%`C2!#m[,!sK'!%ak84Q!%aa4O4!%5=ZB!#b{AQ!#g@1!#Hk~!#k+2R!#k+6=O!#dQP!#g7\;!%zO&Q;F!#g+~!#g+$R!#g+/!#pf/!#f8~Q2!%^'$v!t>+Q;I!#egg!%};'!#>dF:C!#eY@<`!#eY?!#Ncd!#NKL1}f6Q22f5!#c:%!#d725!#d72!%Wq-!#c3&6O2f9O2S=k!#c6+7!#c6+4O2f8!%YH37rQ;XO2S=lf<!#b}-!-/z%=mQ=m!#bs+m!#bs1m!#bs%6!++L$!#bsH!#P8P!#b@9O!#b@$=>fH!1Qa&2spfIfPf?fNf>fUp+02nO!+r]$!#PO~!#PO+!#Ow~!#Owa<!#Ow9neQ!s&'!#=|+pQ<q!%700!t+7!+Z$'!%7:'!#E'1!s,$!#E+'!#Dy~!#Dy~!#Dy0c!#4#F7UQ;;!#KeYd!}6&!,:_%!#Kd~!#Kdm!%3B0!#E;=!'9i,O2S=oeQ!s&'8y!z=%!'940g03`QS=p!sw&=`!$B5%<kQ<vO3S=qO3S=reQ=rQ5DQ65!$B&$=sQ=qO2Q1IQ=sg03a]S=tQ26g03bjS=uQ6zQ6DQ2nQ2lQ2q!s/7oQ2l!$Hx&S=vQ2nQ1?Q9EO1Q6SQ9E!+-\,=w!sD/!s41!sR%79!$4X$!sJ@D!#D-$!s<&!$JD/=xg03dDS=yQ2PQ9GQ9uQ3]!{&$!#kMNRO!#kM-O2Q<eO5O7Q!vd%zdQ=zg03eVp,2fxQ26Q!vH%=vQ=x!tD&<ep+04V!tFQS!tF0S={Q6]!#ln$Q2!,tR%4TQ2Rg03fg!vw$SO1S=|Q2n!w0$e!$F2%n!w>'h!s4+9@!sK,4]!sK,eQ4^!s40_!s40`!s40a!s4,}!s/'dQ7<Q9A!w~%!we$!sW,6g!se/6h!s40i!s40j!s40k!s40l!s40m!uJ,A!s=-o!s=,B!s=-q!sb0r!s40s!s40t!s40u!s40v!t',C!s=-x!sK0y!s40z!s40{O1Q2o!zo%3!s$aS=}Q2ng03h6S=~g03iB!&J,%4bQ79!'8]$=~O1O3S>0Q34Q7C!tZ&nQ!&Q/'!&Pv'!&Pe'!&PT'9s!s/&!&P]'3!2B_&9JO1O1S>1!':&%!sJ/!#R:%!sB89!s=84]!s=9^!s=9_!s=9`!s=9a!s=9b!s=86G!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=%!&Xm-!s$c!t2$zQ9{!s/'~!s/&7@!s/'>!s/&:6!~u$z!}d%2!sh/!$^w$9zO2S>3Q!&US$!sa%7@O!~C$>3O1O3Q>!$IS$JQ<hQ9EO2S>4Q6M!s4%Q<pQ7D!um%!s=0o!+o4+!sB4m!#3M%!s=2l!sY>k!sB/oQ>4!#5>/9S>5Q8|!#@'%5DQ6Jg03jNS>6Q65!'Pl$2S>7Q6MQ!s9,Q!s[$O4S>8!#@1$>7g03k]!#<_+6D!#<b%!#>-4={!#=M%S>9Q2!'Qx%8Q>8O3dQ6Eg03ldS>:Q16f0O1Q16f!-rE%1IQ16f2O1f1f0!'UB'<Vf3f2O2!s/%!+I3$>;!#P0&!sI'!'3_$!s/$0O2!sc%16f3O1!sA$!$6C&><Q>;!sB&4O1!t$$!sB&g03m!0$3&3f0n20!$eI&12!s-%0i3F2b2pB013Fi3G2b1!s2$GpB012jS>=Q!uM4><pB113F!s+$GpB1!sO$>f0Q1<Q2QQ1PQ2PO1S>?!'do&P!w8%!uM$!sK%!uO$Q1<Q>?O2O3dO!%}z$~!2D^&f2Q8BQ=sQ=q!s+$!#Ea&!$/4$W!$/4VTO!$/4<>@f0O3i3H1l!uu$Hf1Q=t!y16>9O7f0O6ON!,-v+1}g03mfS>AQ>@g03o1Q>5O1S>B!xa%}Q2k!uu$lQ!2CI$40;g041IQ9Gg042WO2Q>B!$R'$qO3S>CQ!'Ud&!xr%S>D!'Up%Y!,,O4!tM$43`S>E!$jJ%UQ>@Q>5O4!,0T:W!#D'%U!,0T%!s@%f!'U3&>@g044j!u;&FO2O1g0462S>GQ>@!s_$g047?!sG&HO!0?Z$O4!#W#&!,-r$!v?/Q>A!x%&X!x%WU!x%?IQ!w/0!v\+!vS+Z!vS8Q!vN+VQ>I!vN@!--/%4V!vN:IQ!vD%Q>GQ>I!sy&!v59!,5DOZ!tF&!1yc$S>J!,5GZY!,5G'W!vp&!1yo,!,5G:[!,5Gm\!{,%K!wL1!#]I&!v?-!,5J0!yR2Z!yRWW!yR?L!yR=!t{3!yI0XQ>L!yI5>J!y25L!y2/L!sb&!y23!u\0[!u\WX!u\?MQ>Bf1!u\5!we+]!|0BYQ>M!|0@[!zh&Y!|01!'`@&>M!u|/M!sy&!u|1!|$P!/uM%4!/uM$S>N!|$[!/uP'4!/uP%4!/uPD4!/uPm4`!|$%O!|$R!yD+]!yDWZ!yD=Q>Bf3!yA51Jf6f1O2Q!tx3!y>0\!tc&^!tcW[!{%?P!||6N!y~+4!y~'P!y~/P!ta%!y~3!uP57!'O$$!wV$a!{qB]!uY&_!uYW\!uY?Q!|p@_!{X&]!|p1!'iN&>Q!up/!sP&!up0!|nP!/qj%4!/qj$S>R!|n[!/qm'4!/qm%4!/qmD4!/qmm4!2%-W!y519!y5-c!y5B`!y5&b!y5W_!y5?S!{h6R!xv+8!xv'S!xv/S!ta%!xv1!t}/a!t}&c!t}W`!t}?T!{4@c!yv&a!{41!'pe&>T!u</T!sP%!u<-!{2P!/ls%4!/ls$S>U!{2[!/lv'4!/lv%4!/lvD4!/lvm4!/lvV!xY+c!xY&e!xYWb!#9#>!zU4U!x?+<Q!'x~-f!tIWc!y|?V!y>/!wa$d!y>1!y%9g!y%&e!y%&W!u#+=Q1P!#i~$>Xg048HS>Y!sP%<JQ!,Qb%!te$d!xi$!t7'S>Z!%F]+!v%/!t$2!v%+g!v%Wd!v%?[Q=|!v%+[!u&%>0!v%D!-='%4f!}@1>Q>XQ!uq%f!uq3e!uq0!zL%ef0O1Q>ZQ>=Q!#Ua'TQ>!+bp'S!#UY2T!#UY+X!#UY/!#6w&K!sM$S!3${&<!sj$dO3Q>XO3Q8BQ1=Q>X!|/$!uQ9!/l$%4h!uQ1@f0!uP&h!uP3g!uP0i3I1bpB013If1Q2Tf0O6!t:;!0uw%4g!t:1?!u{$!t;$g!t;3f!ve1!w0$!#4@Qi!u<$!u0%<g049Pp!-:f\!vQ$!s|,!tt&hO1Q1qf0!$#&~!$#&o!#~h?8=Q8C!%md+!#~[E!zq$8?Q8?O3pB!#~O~!#~OcC!yUSj!zY&i!zY3h!zY'V!xy2O2O<!{3%!0L[D4jO8g04;7!zRT!0kT+!13[+p+04kQ1q!tv0j!#fh$\!z]~!z]U<NQ<O!&?7/UO!'SM~!'SMX8BQ2X!vh$X!$8u%1q!+s>'S>]!%eM%!#g'$^!%zQ~!%zQc<QQ<R!&=V/X!w70!%g@~!%g@^1~Q<X!&GI$>_eQ3]Q1@Q>\O2S>`g04<WS>a!{R4bO6!x&/g04=mS>c!1LpF!|W%O8S>d!x[-!&sp$jg04?<Q6!-/3&3BQ1Q!sa%O2!#qX$6K!sE+p,!0?t&!s>1!0311!sC38!sC?!/s_/!sC2!/hx0!sC3!+4L&43!s}6!/\f+_O4Q2oQ6K!+:91>eO3!%ej$g04@!&8+$3|Q>e!s;%!#;?~!#;?o8>!#:mD8@!#:b~!#:bd!+nT%!-FG$>feQ>!+j&~!+j&q=h!wGE=i!wG~!wGiQ<XQ8gO2S>geQ>geO7O5Q>cQ!#3<$8kO3eQ>`Q>bO!&Tu~!&TuQ!&HU<!%jqx!$Un$!%i>+!'Q<L!,Cm1<`O3S>h!$U8+!$QtJ!&s^-}Q7]f!&;5$f1!%pH$!#Uf%1!$Nr6Qf0Q5>Q3`Q3_p+01I!#N9%!#FK~!#FKRE!3EPB!#F:%kQ<JQ>\O3O8g04AeS>i!#[aK50!#Nt%n!#Nt%!#[^Xo!#[^'m!#=B%m!#[^C51!#[^l52!#[^PfDQ>i!#^uCo!v:&m!#R00EQ!3K2'!vKXn!vK+l!vK&l!vKE0!vKJ!#f1'EQ2^O2S>jQ2`!+Zi0fE!+Z4$>kQ2e!sA5gO2S>lQ2iO3!w21t!w2&1!w2I!z\&l!#Mp2!07T$3S>mQ8~!wA;!08y%4l!wA1DQ2TQ>m!wB]m!sd$!wC$k!t^/S>nO<S>o!sy$!#O>@Q>mO8S>p!wn84!09_'S>qQ2ZQ!3O+&!v+%52!v+251!tL%rO3!3OL6!xX;S>s!w}0D!x[&t!x[$S>u!sD3!x^$v!x^$S>w!sD3!xa$x!xa$S>y!xd01JfF!#lk+5!0;B5S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2f4Q8~Q>oQ?0g04B?!wtU>nQ>n!-\m$1CQ>nO2O?!sz$pQ>~f0!s1$sQ>!wS-!w@'g04C\!|N&2!v}%Q1qQ>rf!%+9'Gf5O1!$be$Q2[f!'R7$?1!#=f~!#=fM!$eJ0!$qU0!$qC+AQ;0O!$q?4S?2!$qB?!%^n&;uf3!$q07!s+&g!sE/!sQ1!#?=B!$oDFuQ9c!$\a%!%Pu'!$lQX7xQ7n!sd\:BQ!,oJ/7V!$jjW!$jX&!x'21~Q9e!,?X$}Q7|f!#t4%!$iv$4!%P2$Q;{!~Z:!$h<4!$h&%f0Q3MQ3v!|X%2spfNfJp+03Ap+03]O!&=t-!#@c~!#@cEi3J5cst!'?r$3!-]9$N!}=1!}-h!&D+x!$od2!|jB2Q!'0|/!%h[,!}%%7!'1P/?3!|[d>hQ!'rt-!|P[y!$tzA>Q!'PT-!%^Ex!#Jv$=R!$w$'!,ypK>!&uy2O!&cBb!xg5!$i[%f1O2S?4!#K8$}f5Q1~f3!'+a%Q;T!sM&3!~F$!'L=;!$sM<!~=0!$uC$3z!&6-$!#;i$2[fPO1fQfLp+03Dp+03`O!,ws$!#a$~!#a$a!~U+!$wQ&2[f4!#<a$5!vE$e!~ov!#iEv]!#iE~!#iEV!vx+!#dG'!#i$+!#6[~!#6[d!#i25`!#i2~!#i2h!w6+!#i,,rO2S?6Q!#i$,!#IT%?7!#i$0!,FA'f6!#EK'!&HV$1~Q>]f6!#M['j!{v~!{v8!%'o6!%7}<!#EN/!sM2v!sM-3!#Eu5O!%883g!#;v33Q!#;ak!#9F+!#:QA!#F2E=R!#F2Ui!t<V!%7J$SQ7v!t<%=K!%2dM=K!%8@$7SQ!%sA'!#=H[=T!#GD1!#>-sK!#>-7!vUW!x_%!u{+8<O3S?8!vXN?8!%%=+!xN'!%5uc!#?9??4!+4z&1Qf4Q1U!+oy%!,RJ'<1Q3w!'g@$Q!'Ep$<1O!$HY%=lf7O2Q=k!#3^+5f6O2!%sO$1pO2S?9!t+&[Q?9Q1X!'G9$O!%4X^!#KH3!-:,%Q2[fGO1fHfCf!2O}$p+03;p+03WO!vG%!%4Cp!#;XB!v3%?5!#6`'<X!us%eQ?6Q?7O6O=i3K3Ha!$fB$Ki3L3Ha!$fC$Li3M2Hc!s2$Mi3N2v!%xt$Ni3O2w!s2%Oi3P2a!s2%PQ8~Q>uQ>|g04E0S?:Q1=Q>t!$:X/n!$:XVkO!$:X<?;g04ENS?<Q=}Q2^O2O2O1Q2`f@Q2^!,M\$1=Q2`O2S?=O6Q>u!$8L%2`Q1=!#[1$f0Q2`!#{R$3IQ?=Q>jf0O6i3Q1!%8$$Q!uR$wQ>{Q!uM&v!uM&?;Q!tI&b!tI'ef@Q2b!tI,eO2S?>O6Q>w!tI'e!tI0e!tI,>Q>kf0O6!tD-yQ>z!tD'x!tD4g!tD&1PQ2hO1S??f@Q2g!tL+??O2!-if$!sf%??!$;E'??!tT0i!tT+!$<t,??Q2i!$<t&h!$<t1??!$<t'2i!$<t0>l!u<-2kQ2rf>f1g04FXf1Q2pQ2pQ6Ef0O5O2i3R2Hr!tJ$!4+=$3O4!s$3i3S4HAF!%up$Si3T4HAF!#SV$Ti3U4HDI!sB%Ui3V4HDI!sB%Vi3W3Hm!%=G$!|x%~i3X4__rc!s:$X!tE$Wi3Y4Hinv!s4$Y!&aq$n211100001012!s/$0!$C'$~i3Z3Hf!u$%Z!sSE[2H!uN$3[!sRC!s+$5!sL'0!sL-126000i3\1e!u-$\i3]5Hacc!uQ%]i3^4Hac!uK%^i3_4Hsok!s4$_i3`3Hfb!s3$`i3a3Hv!s3%ai3b5Hpin!sk%bi3c4Hsc!vg%ci3d4Hsc!vg%di3e2C!s2%!tP%ei3f4C17!%zX$fi3g3AM!&,I$gi3h3AM!%na$h!uE+0!v?;i3AM!%o<$i!sSEj3AM!%oo$j!sSEk3AM!{<%k!vt7!sS1l3AM!#5^$l!sSEm3AM!#5~$m!sSEn3AM!#5{$n!sS?!z\%o3A!/B9$3oi3p3Wao!s3$pi3q4Wlb!wr%qi3r3Ww!s3%ri3s3US!%EC$si3t3L7!u?%ti3u3L8!tJ%u!ziEv3L2!v{%v!uLEw2L!&2s$w!sREx3L1!x~%x!sSEy3L4!t$%y!u%Ez3L4!uV%z!sSE{3L9!tU%{!sSE|3L8!tU%|!sSE}3L3!w:%}!sSE~3L5!tU%~!sSD403L6!wZ$40!ySD412G!tT$41i422G!z`$42!|7?2122i433_H!s_%3i443SST!s3$4!wsD453SPB!sS$5!sSE63_H!tb%6!sSE73_H!s3$47!sSE82_H!sR$8!sRE93SSS!sS$9!sSE:3RTC!sS$:!wEC!$\GN2!/y?%2!/y?_2!/y?'2!/y?%2!/y?D2!/y?m2!/y?Se!y|';2A!{j$4;!z]?!wK%<2A5!sR$<!sRC!ys2!sL?!ylD!yfK=2A!{;%=!sRE>2A!{:%>!ydp?!yd&=!ydW!2?1'>!yd+<!yd&<!yd,!2?1:@!ydnA!ydTi4?3HHIpB214?i4@3Hfl!s3$@i4A3HKF!s3$Ai4B3HIN!w@$Bi4C4HOU!#59$C!z<ED5Hstrm!sU$D!xQEE3H!#5h%E!sSEF3HHD!sS$F!sSEG3HPV!sS$G!sSEH2HW!sR$H!sREI2H!#5g$I!sREJ3Hsp!sS$J!{%Ci4K2H!#6;$Ki4L4HGR!vd%Li4M2MF!s2$M!tAEN3_H!#32$N!sSEO3_H!#33$O!sSEP3_H!#<K$P!sSC!y>EQ3_H3!ss$Q!sSC!sL$3!syER2Zs!sR$R!sxH!#<DC!sL$!#5Oe2!sL'Qi4S2MP!s2$S!w6ET2M!z#%T!tRH3!sLH!ul~!ul1!u:%U3Hsc!sS$U!sS'1!{g<V4El!-d@$4Vi4W3Eh!s3%W!xjEX3Ew!sS%X!sS=i4Y3HS!z4%Yi4Z3HRZ!s3$Z!t/E[2H!#4V$!#QO+0!u>;\4Hstr!sT$\i4]3P27!s3$]i4^3P2!sz$4^i4_3P18!s3$_i4`2P9!s2$`i4a2P!s>%ai4b2P!#EC$bi4c4HSPL!s4$ci4d3HA!~u%di4e3HDI!s3$ei4f1X!s1$f!u4$ii4g2m!#<d$gi4h4reg!vJ%ho").
Qed.

Definition tret0_pc (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd50)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd4c)) : word).

Definition TRPINS0 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)].

Lemma tret0_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xd18)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (tret0_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P9 P18 P2 Hav. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as UB.
  pose proof (ubt_strm1 _ _ UB) as UZ1. pose proof (ubt_strm8 _ _ UB) as UZ8.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32.
  unfold cell in C0, Z32. rewrite Z.add_0_r in C0.
  unfold tret0_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - run_gen_open TRPINS0 20%nat
      [false; false; false; false; true] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)].
    6: (obF_acc_pre).
    6-9: ((try symexF_acc); scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    5: (L1SymSplitE1.l1sx_cut_sok).
    6-8: ((L1SymSplitE1.l1sx_go); scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    5: ((L1SymSplitE1.l1sx_go); scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
    2-9: ((symex_auto); scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    1: ((symex_auto); scm6; try solve [rewrite Hz in *; first [lia | bcond_close]]).
    all: try solve [spill_rd | region_sep | bcond_close].
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|]; split; [intros _; reg1 HR Hfr | split; [reg1 HR Hfr | fr_weak Hfr]]
    end.
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run_gen_open TRPINS0 20%nat
      [false; false; false; false; false] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)].
    6: (obF_acc_pre).
    7-9: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
    6: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
    5: (L1SymSplitE1.l1sx_cut_sok).
    6-8: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
    5: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
    4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
    3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
    2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
    1-9: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|]; split; [intros ?; exfalso; lia | split; [reg1 HR Hfr | fr_weak Hfr]]
    end.
Qed.

End Walk.
End FXG.
