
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
Ltac2 kr_t_DRlA6a_2 () := KReplay.lz_vm "#%N=C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DRlA6a_1<DRLE_FRAME6a!t/w9!t/&!t+p:!v5&A6a4AF!u/y4SPLL!t#w5FRETR!zk25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!}J>Z01C!{Fx<ds_lookahead!tk<3mul!tl@2!tly9ds_w_sizeC!vq8not!w282eq!#39-!u#6!wO?tC9!uCZ2E17BitsLib2BR!ywn6Segs6a8s6a_segs!#45xFd!x5y>ds_lit_buf!x:$!u3xRZ!zB~indow!t-y7ds_prev!t+}!~9$!t+|strm!#4J|hash!~_$!~F:x00I!}d[4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#@aC!#Av,!uH-4True01!#3At7s6a_romC>!#;<s23FXG4Walk8fret_pcR!t4~!t4'stR!#DC;3nat00!#7m^6MemRel4cell!#;]<sub!sC=ad!#<?<6of_nat!u7<4bool00C!sF<and!tI>eq!sC>ltbK!tFA2!#AQv6SREGSR!t%w3K34!#=Jf6BR_ou!#>=_8DSLayout;dsl_scalars!swh:dsl_arrays!#6mk9TreeM!s0$tree_len!t{i9dsl_pendA!};f9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufK!#ROB2!v'f5cell!x`i8p!#A\%K!#7;?2!sEA!#LTl6ZIface7arr_len!s~xge!#32h6p!#D0$!srjhea!{FaZ!#4r&z!#4rq6p!#D]$!tkg9zsl_input!#9Im<DeflBlkApi6a:zsl_outA!#W'o!#Ky+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!#AR<pow!z[h6zp_out!#CF;6length!#MNx:cs_out_!#Pc{<cs_avail!#Adc!vN'5zp_in!t|y8cs!#3-s!yo,5dsh_K!t%x9dsh_flush!t,n!#e5,6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~%&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#DJd!|-'8z!#E@&!#MUmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#kI75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOT!#ZD<list02I!u>_5!t;$4cell00K!spk1C!#c~?7Z_to_bv!xEq5!vO$!vLB1!wqw;rt_!sV$mem!t-w:rt_l!#:8$!|qr7A_SHGOT!s}wVAR!#8CrSHB!#I';4lxor!#z<?3!#Ig<div!x#n7TrApi6a6ubt_S8!#EGxUBT_!#h$=modulo!#@N_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#PQx8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;z2Peano2lt!siB5mkre!#n634Znat5Nat2Z6inj_lt!#sI72eq01!sb>9is_nonneg!tT69SatDivModCZ_div!sP&!sWJmod!sW2!ze;>pow_po!tX'I!#ub<!$'0<:pow!sf9!#8K+:comparison!sp>7!sL%eI!uV5:ZM!wh,!s\$!yf$!$9H=!#9f$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#v5A1!sxA=!sx0C!xo<4fin!#f>_:FillWinMem5apar!#\u,5Lists7ListDef3nth!xk=prod!#|3]!#7E'!#am%_free:zr_!#Tm%K!tGA1!$&gegetr!vg`SymEx2Expr2zw!#9Km4DS6a>ds6a!$<'E8eqb_spec!wq<7reflect!#58=3leb!#_Ex@set_match_!#c[%!#7r69False_in!u^>lt!u^B8BoolSpec!u_>8le!sl%!#6~?2!#6`E8!#48H3!#5&D!t<G3!#;I75!vU$00K!}x:6Forall!#Or]2E16!{M%8sidecond!$/`a!st'c_deno!#gF_9!sr%Tac3mkE!#jl;3app!t5i6NoVa!#{X`!ss,2F0!usjF0'K!xOo5K!#5lh4expr0:!stp3!stp2!stp1!wLp1K!$Yg?5Instr;branch_!sX$2!sXT!u$q3!stf6!#>>$!utV6!#O=n!#VX$Sym6sh0_rd!#7IE5!#9I?3!shF6!#8zD!#9EE7!sIE4!t[F7!#:~H1!$G`8or!$Fjf3rdn!#C$jed!$5JC1!$ci:?!s<26BvBase=bytes_le_to_Z!#7sh=symex_read_l!$W>88eq_ind_r!#@t;9mod_small!#VHA9and_morph!sOB6eq_iff!t^9!#Wt$f!t;C6mkapp2!sLB3in!#Y968ZifyInst7Inj_Z_Z!#XrDapp!#U%<div_mo!#EE<=mod_pos_boun!sMBneg!sM25!u&%PreOmega1Z;div_0_r_ext!sL>mod!sL'!}56!#Vk:3!}aD5Psatz!#3g7!sO84!#3J=3Pol!#T6E!sp&2!u>N2!s{K5!sOK7!tLN!#V|E5!#H7B1!#GAe9scs!#GBn=!tj%_of_rev!#aJ73and!u2a!t=,7pins_okI!#B8n0!#8Tjvv!u\i8vb_go!#J&k8f!sup7rg!su$I!#Bnl!#O[f7flat_ok!#Nh<s!#]q`!u&'sok!t5@fst!#>%J>Riscv!sE+8store_ok!woi>!#>+$!s{'!#B&2!#l~%!#i\5!#l[3e!#|I@;bv_unsigned!#<$A7!#n_%!#;:;6to_na!#4Li8!zi&!{`]!$e>,6acc_in!sqg<rng_acc_litZ!$bN~k4FRsd!t0~lk3FRs!t/~!t/$f!x}_7!x}%F7accs!|kb!sr'8run_acc!$0So!$|w'drlCA!{hi;entry!%+0$!uog<symexF!#nR%!#6Ld9sym!%,v%1!#9Gfs!uf$!$2t]!sr5!tfg!u]-!#;2f3run!$~a=N00!#7W@5bv_eq!#<cfreg!|bc!w5+_reg!#@2i6reg!#7R^!#A#0chang!$eN`!st-sr_pi!$hz`!vQ&5sr_i!#@bginv!x4i4s_pc!snf9mem!#Knd!vF+_log!#[x[7CatExec6wbytes!#ZfRZ_to_le_!sc&!}N?4BvWf!$2_wBDI_s!#v&1!$IFw9AF_!vF&!w6cD!tv%_!v_1!x}_!$mP$;sub_frang!suhA!su-_later!s{f@!s{/here!$6,9x!$DKo!yF,7DI_eqst!$n:r3arr!szl4Prog3blk!%F~x5cstrm00K!t+x!%H+11!yKgcell_write_other!#f`;tra!#9xg6sr_get".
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

Definition HPINSR : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5904));
   (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)].

Definition FPINSR : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)].

Lemma hregs_fretR : forall R, HREGSL R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 96) / 2 ^ 3) -> TREGSR R.
Proof.
  intros R (Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q6 & Q7 & Q28 & Q2) Q25.
  unfold DRlA6a_1.TREGSR, DRlA6a_1.FRETR. repeat split; assumption.
Qed.

Definition head_pcR (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x164)) : word).
Definition head_stR (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259 then X else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length X 0.

Lemma head_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xf4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (head_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (head_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 259 -> FREGSR R) /\ (259 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X -> SREGSR R X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 12; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hlk. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q6 & Q7 & Q28 & Q2).
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. unfold cell in C180.
  unfold head_pcR, head_stR. destruct (Z.ltb_spec (ds_lookahead X) 259) as [Hlo|Hhi].
  - run_gen_open HPINSR 20%nat [false; false] [RVal (ELit 0); RVal (EVar 35%nat)] [(35%nat, 65537)] [ds_lookahead X].
    6: (obF_acc_pre).
    6-7: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
    5: (L1SymSplitE1.l1sx_cut_sok).
    5-6: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
    4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
    3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
    2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
    1-4: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      di_fwd HDI M (@nil OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.skind); af_fwd_rec HAF M;
      exists R, M; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
      split; [intros a0 w0 v0 Hc _ _; exact Hc|];
      split; [intros _; unfold DRlA6a_1.FREGSR, DRlA6a_1.FRETR; repeat split; reg1 HR Hfr|];
      split; [intros; exfalso; lia | fr_weak Hfr]
    end.
  - run_gen_open HPINSR 30%nat [false; true; false] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
      [(35%nat, 65537)] [ds_lookahead X].
    6: (obF_acc_pre).
    6-9: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
    5: (L1SymSplitE1.l1sx_cut_sok).
    6-8: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
    5-5: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
    4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
    3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
    2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
    2-6: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
    1-1: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      di_fwd HDI M [KMatchLength]; af_fwd_rec HAF M;
      exists R, M; split; [exact Hms|];
      split; [eq_DI; destruct X; reflexivity|];
      split; [the_AF|];
      split; [intros a0 w0 v0 Hc Ha1 Ha2;
              repeat (apply cell_write_other;
                      [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                      | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
              exact Hc |];
      split; [intros; exfalso; lia|];
      split; [intros _; unfold DRlA6a_1.SREGSR, DRlA6a_1.TREGSR, DRlA6a_1.FRETR; repeat split; reg1 HR Hfr | fr_weak Hfr]
    end.
Qed.

Definition fret_pcR (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if (flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259) then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xaf0)) : word)
  else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0xaf8)) : word)
  else if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x164)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x5fc)) : word).
Definition fret_stR (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  if (flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259) then X
  else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X =? 0 then X
  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length X 0.

Definition FRDS3 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat)].
Definition FRDS6 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  FRDS3 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5904))].

Local Ltac fret_run dirs rds X :=
  run_gen FPINSR 30%nat dirs rds [(35%nat, 65537)] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X];
  try solve [spill_rd | region_sep | bcond_close].
Local Ltac fret_run_open dirs rds X :=
  run_gen_open FPINSR 30%nat dirs rds [(35%nat, 65537)] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X].

Local Ltac fret_keep HDI HAF REGS :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M (@nil OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.skind); af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
    split; [intros a0 w0 v0 Hc _ _; exact Hc|];
    REGS HR Hfr
  end.

Local Ltac fret_ml HDI HAF X :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchLength]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; destruct X; reflexivity|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
                    | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRETR; repeat split; reg1 HR Hfr|];
    split; [intros _ _; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.SREGSR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.TREGSR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.FRETR; repeat split; reg1 HR Hfr | k34 Hfr]
  end.

Lemma fret_blkR_c1 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  flush = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 259 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof using All.
  intros regs m1 m X HDI HAF HSPL HRG Hlk PF PL. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2).
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. unfold cell in C180.
  unfold fret_pcR, fret_stR.
  destruct (Z.eqb_spec flush 0) as [F0|F0]; [| exfalso; exact (F0 PF)].
  destruct (Z.ltb_spec (ds_lookahead X) 259) as [Llo|Lhi]; [| exfalso; clear - PL Lhi; lia].
  cbn [andb].
  fret_run_open [false; false; true] FRDS3 X.
  6: (obF_acc_pre).
  6-8: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  5-7: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  1-6: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  fret_keep HDI HAF ltac:(fun HR Hfr =>
    split; [unfold DRlA6a_1.FRETR; repeat split; reg1 HR Hfr | split; [intros E; discriminate E | k34 Hfr]]).
Qed.

Lemma fret_blkR_c2 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  flush = 0 ->
  259 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof using All.
  intros regs m1 m X HDI HAF HSPL HRG Hlk PF PL. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2).
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. unfold cell in C180.
  unfold fret_pcR, fret_stR.
  destruct (Z.eqb_spec flush 0) as [F0|F0]; [| exfalso; exact (F0 PF)].
  destruct (Z.ltb_spec (ds_lookahead X) 259) as [Llo|Lhi]; [exfalso; clear - PL Llo; lia|].
  cbn [andb].
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; [exfalso; lia|].
  destruct (Z.leb_spec 3 (ds_lookahead X)) as [L3|L3]; [| exfalso; lia].
  fret_run_open [false; false; false; false; false; true] FRDS6 X.
  6: (obF_acc_pre).
  7-12: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  6-6: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  9-9: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  6-8: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5-5: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  9-13: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5-8: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  1-4: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  fret_ml HDI HAF X.
Qed.

Lemma fret_blkR_c3 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  flush <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 259 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X = 0 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof using All.
  intros regs m1 m X HDI HAF HSPL HRG Hlk PF PL PZ. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2).
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. unfold cell in C180.
  unfold fret_pcR, fret_stR.
  destruct (Z.eqb_spec flush 0) as [F0|F0]; [exfalso; exact (PF F0)|].
  destruct (Z.ltb_spec (ds_lookahead X) 259) as [Llo|Lhi]; [| exfalso; clear - PL Lhi; lia].
  cbn [andb].
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; [| exfalso; exact (L0 PZ)].
  fret_run_open [false; true; true] FRDS3 X.
  6: (obF_acc_pre).
  6-8: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  5-7: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  1-6: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  fret_keep HDI HAF ltac:(fun HR Hfr =>
    split; [unfold DRlA6a_1.FRETR; repeat split; reg1 HR Hfr | split; [intros _ L; exfalso; exact (L L0) | k34 Hfr]]).
Qed.

Lemma fret_blkR_c4 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  flush <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 259 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof using All.
  intros regs m1 m X HDI HAF HSPL HRG Hlk PF PL PZ P3. open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q27 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q2).
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. unfold cell in C180.
  unfold fret_pcR, fret_stR.
  destruct (Z.eqb_spec flush 0) as [F0|F0]; [exfalso; exact (PF F0)|].
  destruct (Z.ltb_spec (ds_lookahead X) 259) as [Llo|Lhi]; [| exfalso; clear - PL Lhi; lia].
  cbn [andb].
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; [exfalso; exact (PZ L0)|].
  destruct (Z.leb_spec 3 (ds_lookahead X)) as [L3|L3]; [| exfalso; clear - P3 L3; lia].
  fret_run_open [false; true; false; false; true] FRDS6 X.
  6: (obF_acc_pre).
  7-12: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  6-6: ((try symexF_acc); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5: (L1SymSplitE1.l1sx_cut_sok).
  7-9: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  5-6: ((L1SymSplitE1.l1sx_go); scm6; try solve [spill_rd | region_sep | bcond_close]).
  4: (L1SymSplitE1.l1sx_ob_fb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  3: (L1SymSplitE1.l1sx_ob_vb; scm6; try solve [spill_rd | region_sep | bcond_close]).
  2: (L1SymSplitE1.l1sx_ob_pins; scm6; try solve [spill_rd | region_sep | bcond_close]).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn).
  8-12: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  2-7: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  1-1: ((symex_auto); scm6; try solve [spill_rd | region_sep | bcond_close]).
  fret_ml HDI HAF X.
Qed.

Lemma fret_blkR_c5 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  flush <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 259 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 3 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof using All.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_2 ()) [] "#8tmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Eg008MS1Ff2f1f0O<g009kS1G!s]:Q1EQ1Ff2O8g00;FS1H!sO%5flush!sI$f3O4g00<_S1I!sC%2spf6O3g00>9S1Jg00>TS1Kg00?0S1Lg00?NS1Mf4O1O2Q1KQ!s2%g00A1S1Ng00ANS1O!v`/Pg00AlS1Q!ti$O1O2S1RO2O2g00CLS1Sg00CeS1Tg00D?S1U!tq'Q1LO3S1VO1S1Wg00D]S1XQ1Mf6O1Q1OQ11!s%$;O1!t7%YO2Q1SQ1TQ1UQ1Mf7O1!si$O1Q!s^%8!s^,!tj&ZO2f8Q!wLH!vm&;f:f9O<Q!v:$E9S1[g00F@S1\Q!um&!s%21!s/-!s%5!sA+!t_&]O1S1^O1S1_!uM%!s$'S1`!s71!s;%a!tD:!s{%`O1S1b!s\5c!tz=!sT6dg00G[S1e!v8=O6S1f!v]1Q!x|$I3S1g!xg&!tC$!|^$hO2S1if;f:O;!vh%JXS1j!wLM<f;g00L0S1kf:!z=$MPS1l!s2&NnS1m!s2&PLS1nf:O1O?Q1J!y3'Qf:O1Q!zQ,3!sB+g00QjS1o!sG%o!sG-!s`%g!s?%!uJ'O3O2!{2&SMS1pQ1>!s%$pQ!~L$!uS%SgS1qQ1\p,3RNGg00U5S1rp,2fxf@g00V<S1sQ1<!w\1!yO>2!s+-1!vr&tO1S1uO1S1vO1S1w!x&%x!x=3!xE,yg00V_S1zO3S1{f>g00W;S1|O5Q!tk'1g00XUS1}f=O1f0Q1|O5O4!vJ$!|AN?f0g00Z;S1~f=O1!|K$Q!#4eB0O8S20!sP$Ug00[aS21!s1%\@S22Q1\fA!#5_%5Q1Kg00]HS23!si&O!{>4]O1S24O1S25!uy+26O2S27f3O2S28!sl&eS29f4g00^BS2:f3O1O2!s|$O2S2;Q!tI%6f5f4f3O5!#8%$!#8/%2<!s/%i201vpB1120i211w!s1$1i221a!s1$2!uM$!#6p,1O3S2=!zB%g00^bS2>g00_BS2?g00_`S2@!#5l-2S2Ag00`=S2BQ1Mf=O1Q1Y!zF&`ZS2CO3!#5a/>!#5a'g00a:S2D!tK,3f?O4!u>/g00bUS2Ef@f1!{D%!s$'i231MpB0123O2i241R!s3$4O2f0Q1[Q1\Q1aQ1cQ1dQ!~n5if=f<!~O$Q!~JO?f>Q1k!uZ%l!s,%m!s,%n!ye$!~61=!~6:Q1o!sB%!~17=!~17!tvS@f?Q1k!w1%l!s,%m!s,%nf>!tv4>!tv>>!tv;>!tv5Q!#3z6Q!#3u,!~'+DQ1{fBQ!~?1Q1}fA!~:^Cf0Q1~fA!~5'!}i'Q!}d$!|<&E!}_+!|0'!|'%!{~%!{y,!{i'Q2>Q2?Q2AQ!{E%A!{E+Q!{@4B!{@+Q!{;1C!{;1Q2EfD!{63!{1'!{+/!x`NBfAQ1kf@!x`%!s,$m!s,%nf@!x`4A!x`>A!x`;A!x`7!s{-B!s{>B!s{;B!s{3!y[MHQ1{fF!y[6E!y[^G!y[%E!y[@I!y[bE!y[>F!y[;G!y[5H!y[G!we'D!we>E!we;E!we5!s]-F!s];F!s]1!xBMLQ1{fJ!xB6I!xB^K!xB%I!xB@M!xBbI!xB>J!xB;K!xB5L!xBMofH!wG;I!wG1g00cm!#;YCKfJf=!#Jn&e8S2F!sY/fK!sR'fJO8!sK%fIS2GQ1\!sB%fJ!wb$g00gYS2H!um%Jg00i6S2I!sM'p!sM,jES2J!tY+fK!zT$g00kRS2K!sz%g00l\S2L!zo%2KfKg00mjS2Mp,1pO1Q1iO3Q1=!w6'A!sr&0O1g00o=S2NQ1@O1S2OO3O1S2P!sP+fMf1O1Q!s?%!#Ad&51x!xZ$5!wK1!tK$!v,1L!v,+K!v,$Q!v$%!s=$fK!zd%2HfK!u{$Q!uv%L!sV&!sC%!uq-!uV,!sf$Q!ug-LQ!ub4!u;/N!u;4!u65!}6MQQ1{fO!}66N!}6^P!}6%N!}6@R!}6bN!}6>O!}6;P!}65Q!}6F!xx2N!xx+M!xx/O!xx$N!xx+N!xx/O!sV$N!xx5O!xg+O!xx3O!xxAQ!xxH!tl'P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!zdMUQ1{fS!zd6R!zd^T!zd%R!zd@V!zdbR!zd>S!zd;T!zd5U!zdG!xV$R!xV$Q!xV+R!xV/!zt%R!xV5S!xE+S!xV3S!xVAU!xVF!tW$S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!z,MYQ1{fW!z,6V!z,^X!z,%V!z,@Z!z,bV!z,>W!z,;X!z,5Y!z,GHfU!xA/W!xA$V!xA5W!x0+W!xA3W!xAAY!xAD!tK'X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!ydM]Q1{f[!yd6Z!yd^\!yd%Z!yd@^!ydbZ!yd>[!yd;\!yd5]!ydG!x5$Z!x5$Y!x55[!w|+[!x53[!x5A]!x5B!t61\!s}+\!t63\!t6A^!t6>!yCMaQ1{f_!yC6^!yC^`!yC%^!yC@b!yCb^!yC>_!yC;`!yC5a!yCG!wx-^!wg+_!wx3_!wxAa!wx@!sh$`!sy3`!syAb!sy<!xqMeQ1{fc!xq6b!xq^d!xq%b!xq@f!xqbb!xq>c!xq;d!xq5e!xqGKfb!wc3c!wcAe!wc>!sf$d!sfAf!sf:!xIMiQ1{fg!xI6f!xI^h!xI%f!xI@j!xIbf!xI>g!xI;h!xI5i!xIIf!wPAi!wP:fV!#drOifhQ1k!u6%l!s,%m!s,%nfg!#dr%g00o_S2QQ1\fig010hS2R!ti'OQ13O1g0126S2Sg012US2T!s8$34S2U!v?$kfhO1O2g014LS2V!s:/O7!w:$!t'+5dS2W!t''PQ2S!s%$T!#s7$XQ!sw&l!sc%Q!sr&l!sr970S2Y!sr-!se+m!se1m!se-g018<S2Z!sj'9MS2[!sj%!v`&1SQ1n!sX$6!sV%:YS2\!sV$!sH$!sD'4!sD%;hS2]!sA23!sA%=KS2^!wrMjfi!sg'<g01>gS2_!sK$!vk&!u~&!uF&!sQ'!#XdYnQ1{fl!}^6k!}^^m!}^%k!}^@o!}^bk!}^>l!}^;m!}^5n!}^G!z&$kQ!{v3!zs'!z/'kfj!z//!s5&!zn/lQ!{]0!{P-k!{P1k!s`6!{K:!s`0m!s`0Z!s`&!{A7k!{A&Q!{<%l!zy+k!{<&Q2]!s<2!#9u$!{2Nmfl!sb'<Q!{,-!x'$!u[$!u$&!sL'!#Zq4!us$m!vU<l!vU1l!vU3m!vU<!s`0m!s`0Z!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0!{>$!u[$!u$&!sL'!#\ZWrQ1{fp!~Z6o!~Z^q!~Z%o!~Z@s!~Zbo!~Z>p!~Z;q!~Z5r!~ZLo!z?<n!z?1n!z?3p!z?<o!z?1o!z?3p!z?9o!z?1p!z%+o!z?-!s<1!z?Tqf!sb+!z?0!w?$l!s,%!u$$!sL'5!}l7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<$l!s,%!u$$!sL'!#_]UvQ1{ft!}06s!}0^u!}0%s!}0@w!}0bs!}0>t!}0;u!}05v!}0Ls!y[<r!y[1r!y[3t!y[9s!y[1t!yE+s!y[-!s<1!y[Tuft!sb'!y[0!v]$l!s,%m!s,%!sL%!#`w0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50!xP$l!s,%m!s,%!sL%!#aaSzQ1{fx!{h6w!{h^y!{h%w!{h@{!{hbw!{h>x!{h;y!{h5z!{hG!xw$w!xw9v!xw1x!xa+w!xw-!s<1!xwTyfx!sb'!xw0!u{$l!s,%m!s,%!sL%!#bK-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0!wF$l!s,%m!s,%!sL%!#bzQ~Q1{f|!z\6{!z\^}!z\%{!z\?p+01@!z_b{!z_>|!z_;}!z_5~!z_G!xR${!x<+z!xR-|!s<+{!xRW}f|!sb'!xR0!uU$l!s,%m!s,%!sL%!#cT+]f}!tJ+|!tJW~f}!sb'!tJ0!v]$l!s,%m!s,%!sL%!#c}Np+01CQ1{p+01A!yz5!xq$!y}]p+01B!z$$!so&!z'AD!z'a!t2&!z-;!uY$!z1:!tw$!z44!v;$!z7G]!tI$!xU+~!xUV!tP$!wL&n!vL,!x^,!uT+l!s0+m!s0+!sX+!#e+&!tGQC!tL$!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!z1PG!z1&E!z19D!z1aF!z1+D!z1CH!z1eD!z1AE!z1>F!z18G!z1G!xOQ!s~$D!wu&C!v3&g01@@S2`!tt+J!sz&!s6+Q2Jg01A^S2a!t1@!t#&DO1O8!uN$!si%!#m7%!s3$Q!$Y_'EO2S2bQ!sF%!#h//!us'!#y-=!zU1E!zU+E!zU+E!zU+E!zUTK!zU&I!zU9H!zUaJ!zU+H!zUCL!zUeH!zUAI!zU>J!zU8K!zUC!sT%f0Q!yi%G!yi2H!yi'Q!ydIG!yd'I!sd%!yd-HQ!yW=J!$#_B!t`,I!t`RH!t`'J!sd%!t`-I!t`>K!#{7>!{71I!{7+I!{7+I!{7+I!{7TO!{7&M!{79L!{7aN!{7+L!{7CP!{7eL!{7AM!{7>N!{78O!{7K!yH,K!yHRK!yH'!u8&!yH-L!yH>N!$%YB!tNKL!tN'N!vA%!tN-M!tN>O!#}I<!zn1M!zn+M!zn+M!zn+M!znTS!zn&Q!zn9P!znaR!zn+P!znCT!zneP!znAQ!zn>R!zn8S!#7#L!y6KN!y6'Pp+01O!y6/P!y6>R!$'YA!x1%!sf=S!$'Y:!yt1Q!yt+Q!yt+Q!yt+Q!ytTW!yt&U!yt9T!ytaV!yt+T!ytCX!yteT!ytAU!yt>V!yt8W!ytM!xN$S!xN>V!xNIT!xN+T!xN+T!xN+TO1O5g01C7!wMC!%,u'ra!wZ/,2HH!wN%1JQ1KQ1E!sD$O2Q1K!s0$g01DYS2cQ1P!%+K,!s%+!%&>$2dO1S2e!s2%fO1S2gO2S2hO2S2iO2S2j!t0-Lp,1SO2S2kQ1KQ29p,1S!$yQ6!$||14O1S2lO1S2mO1S2n!$|h32oO2S2pQ!tE%qO2S2r!tE'XQ1L!#~K'!uS$Q29!#~\,RO2!s^$O2S2s!tz/!#sL'!s[,W!s[7t!s[1Y!s[3!#j0'N!vg$!$cn'2S2u!sm-v!sm1M!sm3!$3@,!s[,w!s[1[!s[3!s7&!w&3!w{%xO1S2yO1S2z!vf$!s},{!s}/g01E6S2!#[i$!t'/!s8'!s3$:g01FBS2}Q1Ug01FbQ1n!u`'!ub$~O1S30g01HC!sA/S31O2S32O2S33!tO'34!tL/IfS35!tL-XQ29Q!s8+!#mz$g01K1!tA236O2S37!s{+8O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?!#7I%jQ3?!#6:O\!#6:%Z!#6:8Y!#6:`[!#6:'Y!#6:B]!#6:dY!#6:@Z!#6:=[!#6:7\!#T`F!w9%JQ2rQ3>!wBP`!wB&^!wB9]!wBa_!wB+]!wBCa!wBe]!wBA^!wB>_!wB8`!wBG!w9%JQ2sQ3=!wBPd!wB&b!wB9a!wBac!wB+a!wBCe!wBea!wBAb!wB>c!wB8d!wBG!w9%JQ2tQ3<!wBPh!wB&f!wB9e!wBag!wB+e!wBCi!wBee!wBAf!wB>g!wB8h!wBG!w9%JQ2vQ3;!wBPl!wB&j!wB9i!wBak!wB+i!wBCm!wBei!wBAj!wB>k!wB8l!wBG!w9%JQ2wQ3:!wBO20!wB&n!wB9m!wBao!wB+m!wBB21!wBem!wBAn!wB>o!wB720!wBG!w9%JQ2{Q39!wBP4!wB%22!wB821!wB`23!wB'21!wBC5!wBd21!wB@22!wB=23!wB84!wBG!w9%JQ34Q38!wBP8!wB&6!wB95!wBa7!wB+5!wBC9!wBe5!wBA6!wB>7!wB88!wBF!w9$g01LPp!#S9cKQ1LQ1F!#L|$1FQ1EO2O2g01Mk!t'i!sN'O2S3@Q1K!%K4+O!#Rp$3AO2S3B!tC$OJ!tC]A!tC'g01PgS3CQ2b!#U[+Q!#UV-2mO1S3DO1S3EO2S3FO2S3G!tP$RA!tPU!#UO1!%Rx,S3H!tl0g01SdS3I!#u}'3HO2S3J!s-&K!|_$Ip,1Sg01U<S3LO2S3M!s=%!#UC0S3N!s='!#T}-S3O!s='!#T_&2uO2S3P!s='!#T/-S3Q!s='!#Si%g01VFS3!sp$S!s?$!#R}'!#R;$TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3Z!#Q/$3KQ3Z!~sP@!~s&>!~s9!%U|X!wD%+02?!~s+!%U}E!s\$f0O8S3[!#3?8A!#3?d=!#3?@>!#3?=?!#3?7@!#3?F!w]%JQ3MQ3Y!wfPD!wf&B!wf9A!wfaC!wf+!%OV'!wB;E!wBeA!wBAB!wB>C!wB8!%OeF!w9&JQ3NQ3X!wBPH!wB&F!wB9E!wBaG!wB+E!wBCI!wBeE!wBAF!wB>G!wB8!%MLF!w9&JQ3OQ3W!wBPL!wB&J!wB9I!wBaK!wB+I!wBCM!wBeI!wBAJ!wB>K!wB8!%LLF!w9&JQ3PQ3V!wBPP!wB&N!wB9M!wBaO!wB+M!wBCQ!wBeM!wBAN!wB>O!wB8P!wBG!w9%JQ3QQ3U!wBPT!wB&R!wB9Q!wBaS!wB+Q!wBCU!wBeQ!wBAR!wB>S!wB8T!wBG!w9%JQ3SQ3T!wBPX!wB&V!wB9U!wBaW!wB+U!wBCY!wBeU!wBAV!wB>W!wB8X!wBGSQ3T!wo$!#CmB!t6%!%XN$1WTS3!un$XO!%X9$1Y2S3]!v'&!%?H$3L!w;%!s=,!#He/!sB4W!sB>!#Ho,!sB4!#Ht,!sB4!#ud&3!sz&1!$b<$K!#Hz+f1O2S3^!#u8$f2!s5%_Q33O2S3`!#yC$f2O2S3ag01ZFS3b!t,&]f4f!#Ul'S3c!wH/i264len'!xg$6i272P!s2%!%$+%[YS3d!tu,!$CP&FO2S3eQ23!w9%O2S3f!u/$g01]0S3g!w9,!uA,!#un'!u2%h!s:$_Q37O2S3iQ!tg1!t_%!tY/^SS3j!we53!vi$j!w&5!s?1!#La-3!#|i%!#w+$k!sK&Y!#w_,36O3!tV%!zW1!s$/!~^P]!~^&[!~^9Z!~^a\!~^+Z!~^C^!~^eZ!~^A[!~^>\!~^8!%EEF!}|%!tI$!|H-[!}w9[!}w>[!}w>[!}w>[!}w>[!}w;3^Q3`Q3aQ!}C+`!}C1l!{Z>Q!}0+[Q3eQ!|p&Q!|k%[!|k/3hQ3iQ!ssBj!v853!s?0!|J9[!|J3!|?+\!|?T!vQ-\!x$9\!x$>\!x$>\!x$>\!x$>\!x$Ma!x$1m!x$H\!x$5\!x$6m!x$E\!x$;\!x$;\!x$<]!x$P!#5?Oa!#5?%_!#5?8^!#5?``!#5?'^!#5?Bb!#5?d^!#5?@_!#5?=`!#5?7!%MAF!zY+^!|09_!|0>_!|0>_!|0>_!|0>_!|0Md!|01n!|0H_!|05_!|06n!|0E_!|0;_!|0;_!|0<`!|0R!vO-`!wg>`!wg>`!wg>`!wg>`!wgMe!wg1o!wgH`!wg5`!wg6o!wgE`!wg;`!wg;`!wg<a!wgN!#4oOe!#4o%c!#4o8b!#4o`d!#4o'b!#4oBf!#4odb!#4o@c!#4o=d!#4o7e!#4oNb!{o>c!{o>c!{o>c!{o>c!{oMh!{o1p!{oHc!{o5c!{o6p!{oEc!{o;c!{o;c!{o<d!{oP!vM-d!wI>d!wI>d!wI>d!wIMi!wI1q!wIHd!wI5d!wI6q!wIEd!wI;d!wI;d!wI<e!wIL!#48Oi!#48%g!#488f!#48`h!#48'f!#48Bj!#48df!#48@g!#48=h!#487i!#48Nf!{Q>g!{Q>g!{Q>g!{QMl!{Q1r!{QHg!{Q5g!{Q6r!{QEg!{Q;g!{Q;g!{Q<h!{QN!vK-h!w'>h!w'>h!w'Mm!w'1s!w'Hh!w'5h!w'6s!w'Eh!w';h!w';h!w'<i!w'J!#3TOm!#3T%k!#3T8j!#3T`l!#3T'j!#3TBn!#3Tdj!#3T@k!#3T=l!#3T7m!#3TNj!{3>k!{3>k!{3L30!{31t!{3Hk!{35k!{36t!{3Ek!{3;k!{3;k!{3<l!{3L!vI-l!ve>l!veM1!ve1u!veHl!ve5l!ve6u!veEl!ve;l!ve;l!ve<m!veH!~pO31!~p&o!~p9n!~p`30!~p+n!~pB32!~pen!~pAo!~p=30!~p731!~pOn!zm>o!zmM4!zm1v!zmHo!zm5o!zm6v!zmEo!zm;o!zm;o!zm;30!zmJ!vG,30!vGM5!vG1w!vGG30!vG430!vG6w!vGD30!vG:30!vG:30!vG<1!vGF!~4P5!~4%33!~4832!~4a4!~4'32!~4C6!~4d32!~4@33!~4>4!~485!~4N32!zOM8!zO1x!zOH3!zO53!zO6x!zOE3!zO;3!zO;3!zO<4!zOFg01_n!#4c&g01aOg01aj!s8'!~7$g01cC!s83dX!s\-ecg01g@S3yg01g`S3zg01hjg01j4Q1<g01jZO2O1g01knS3{Q3zO1O3!vN$g01lN!t%%1g01mn!s2&!tn%fIO3!ud%!zL+4g01oMS3|!&''&!s%/XO1S3}O1S3~O1S40O1S41O1S42O1S43g020dS44O5!sv-Q44Q!sA$2;S45!%MU'!sF'5Q3|Q43Q!s\15!s\%Q45O!%-?O3:!~4&8!~497!~4a9!~4+7!~4C;!~4e7!~4A8!~4>9!~48:!~4F!u7+7!w_88!w_-!wo%!'405!tP&!xV0:Q29Q27Q1OQ1;O1S46O2S47Q43!$X4'5!sW;2zO1O2S48Q43!%+a4v!$V0%2S49!sj=1:O1S4:O2S4;Q43!%-L6!s%a2f!%,h0!$Wl%4<!s=7!sK3=!u/>!%'8'lO1S4>!sY'?O2S4@!v081Q!'&-+O2S4A!t+F1^O1S4BO1S4C!t/%DO2S4E!}r%3NS4FQ4Ag023lS4G!%1q$2S4H!t%G4O1S4IO1S4JO1S4K!sa%L!u28!'021u!vL42S4M!tC=!u3$2S4N!zc$FQ4MQ!t|-O!t|>9O1S4PO2S4Q!y6&2dO1S4R!sZ>8O1S4SO2S4T!sZ$Z!tg>!vy$UO2S4V!tj$!s~?2Q4KO1S4WO1S4XO2S4Y!vK;!vN-!%5+$S4Z!vN/S4[O2S4\!}{/!wk8tO1S4]!s['^O2S4_!tC%g024JS4`!tN14W!sP%aO2S4b!$aZ&ZO2S4cO2S4d!tv4!s%C!|9AS4!%8p$4fO2S4g!&2Y0!s$'!#8zO?!#8z%=!#8z8<!#8z`>!#8z'<!#8zB@!#8zd<!#8z@=!#8z=>!#8z7?!#8zN<Q!#7p>=Q!#7`$!#7E3=Q!#72$!#5U3=Q!#50$!#4h3=Q4E!s?$H!s?5L!s?$M!s?5!~j%O!s?5Q!}?8=Q!~+:=Q!}q:=Q!}V%!|t1=Q!|O%!zj=!si->!vB;>!vB;>!vB;>!vB;>!vB;>!vB;>!vB;>!vB;>!vB;>!vB8>!vB@!~+P!%pr%3!%pr83@!~+a!%pr'3@!~+C!%prd3!%pr@3!%pr=3!%pr73C!~+O@!zJ;A!zJ;A!zJ;A!zJ;A!zJ;A!zJ;A!zJ;A!zJ;A!zJ;A!zJ8A!zJB!sg-B!v#;B!v#;B!v#;B!v#;B!v#;B!v#;B!v#;B!v#;B!v#8B!v#>!}IP!%t2%3!%t283D!}Ia!%t2'3D!}IC!%t2d3!%t2@3!%t2=3!%t273G!}IOD!z/;E!z/;E!z/;E!z/;E!z/;E!z/;E!z/;E!z/;E!z/8E!z/@!se-F!ud;F!ud;F!ud;F!ud;F!ud;F!ud;F!ud;F!ud8F!ud<!|kP!%vH%3!%vH83H!|ka!%vH'3H!|kC!%vHd3!%vH@3!%vH=3!%vH73K!|kOH!yl;I!yl;I!yl;I!yl;I!yl;I!yl;I!yl;I!yl8I!yl>!sc-J!uI;J!uI;J!uI;J!uI;J!uI;J!uI;J!uI8J!uI:!|5P!%wF%3!%wF83L!|5a!%wF'3L!|5C!%wFd3!%wF@3!%wF=3!%wF73O!|5OL!yQ;M!yQ;M!yQ;M!yQ;M!yQ;M!yQ;M!yQ8M!yQ<!sa-N!u-;N!u-;N!u-;N!u-;N!u-;N!u-8N!u-8!{WP!%x/%3!%x/83P!{Wa!%x/'3P!{WC!%x/d3!%x/@3!%x/=3!%x/73S!{WOP!y6;Q!y6;Q!y6;Q!y6;Q!y6;Q!y68Q!y6:!s_-R!tk;R!tk;R!tk;R!tk;R!tk8R!tk6!zyP!%y4%3!%y483T!zya!%y4'3T!zyC!%y4d3!%y4@3!%y4=3!%y473W!zyOT!xs;U!xs;U!xs;U!xs;U!xs8U!xs8!s]-V!tP;V!tP;V!tP;V!tP8V!tP4!zCP[!zC&Y!zC9X!zCaZ!zC+X!zCC\!zCeX!zCAY!zC>Z!zC8[!zCOX!xX;Y!xX;Y!xX;Y!xX8Y!xX6!s[-Z!t5;Z!t5;Z!t58Z!t52!yeP_!ye&]!ye9\!yea^!ye+\!yeC`!yee\!yeA]!ye>^!ye8_!yeO\!x=;]!x=;]!x=8]!x=4!sY-^!sr;^!sr8^!sr0!y/Pc!y/&a!y/9`!y/ab!y/+`!y/Cd!y/e`!y/Aa!y/>b!y/8c!y/O`!wz;a!wz8a!wz2!sW-b!sW8b!sW-!xQPg!xQ&e!xQ9d!xQaf!xQ+d!xQCh!xQed!xQAe!xQ>f!xQ8g!xQOd!w_8e!w_-g024g!vR'g026!%b'T!vx%!%dr$O!'ra%g027\S4hp,1SQ!$'q$i!u_$g028<!sp&3HWF!y`%1K!$%+0!+?m&4jO!'y&-!%fp$!s5'!$%_84j!$%0+k!s,%!'3:$2g029Q!tI;3O!'t^-2Q1X!s5,!$''%!$-d$m!sq&:f!sq8LQ3!se&3!s^+:O2S4nO2S4o!sa$<:!w&^Q2T!':n&g02=XS4pg02>CS4q!sA-!u8&L!uR'O2S4rg02>[S4s!{M&4qQ2:Q1Xg02?@S4tQ2TQ1Lg02?bS4u!zb$LO2S4v!'<-'!vG'!sD&!t%,wO<g02@<S4xQ2~O1S4y!v+'0O2S4zg02@aS4{Q4bQ!$-f$|!sG&4bO2S4}!s4'!sB$~!s4'dO2!{i/S50g02AR!yl,51Q!&?x$1L!s7$!s1'iO2S5!sb23g02BCS54!$0@'55!vD'PO2S56!sd&1Z!v]+!t^$57!si'8!s/'9!sQ'!s_$:g02BkS5;g02CGS5<!t0%f1O3pB0000i282Ha!}X$8S5=Q5:Q5;Q4~!#3[,8S5>Q!tj%2gO2S5?Q!t_+2g!t_+2h!v1'S5@!s/'A!sw&!tG%2g!tG,!tA'B!sH&!sv&h!vv-!sF$C!tI&!zj$5D!tI,4:!v&,n!tI,E!s/'F!tI04:!tI5G!tI0!sk,!tI'H!tI&3EO2S5I!tI,3E!tI+3F!tI,J!s/'K!tI03E!tI5L!tI0!sk,!tI'M!ul'!x4$N!ul-P!ul,m!tI,O!s/'P!ul1P!tI5Q!ul1m!tI3Rf1Q4ug02CkS5Sg02DQS5T!yi'O2Q56eS5UO1S5VQ5Of4Q!s3%WQ5Jf7!s3&XQ5Ef:!s3&YQ5@f=!s3&ZQ58Q3{g02E2S5[O1g02E^S5\Q!s3&F>S5]Q1U!s3%\S5^!s3'G:S5_g02G^S5`!s;'HIS5ag02HhS5bQ5bg02IHS5cg02IhS5d!#8A$JSS5e!#3?'5fg02K6S5gQ!s<&!#37'5hO4g02K]S5iO7g02L=Q!t;&Q5!}%$jg02L_f0f2Q4uQ2>g02MQS5kO2S5l!#<Y$g02N1f0f!vL$kO3dg02N]!tM%f1O3O4S5mi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q4rf0i2<7__arith!s<$<i2=8__sat106!s8$=i2>!s8'4!s8$>i2?!s8'2!s8$?i2@!s8'0!s8$@i2A7!s8$98!s7$Ai2B!s7&7!s7$B!s='C!s=&9!s7$C!se'D!sw'1!s8$D!t7'E!s>'3!s8$E!ta'F!s>'5!s8$F!u3'G!s>'!tE%Gi2H!s8'!th%Hi2I4cstr!s4$IO4Q4pQ4q!'M`+SQ43O1S5n!|7&!#<1&O!$@`$5oO2S5pQ!#9c3Q4t!#9E4wQ5nQ5o!#9N%5oO2O<Q4yQ4zQ4|Q50Q51Q53Q55Q59Q5=Q5>Q5?Q5AQ5BQ5CQ5DQ5FQ5GQ5HQ5IQ5KQ5LQ5MQ5NQ5PQ5QQ5RQ!|T$Q!|M$Q!|F$Q!|?$Q!|8'!{~$Q!|-&Q!|%&Q!{|&Q5_!z],aQ!{h$Q5cQ!{^$Q5hQ!{I+!u2$4Q5iO7Q5jQ5m!v^$!x4%:!s+$;Q5pf!x~%<!wU%!ws%!x9%!s+$@!s+$A!s+$B!s2-C!sD-D!sV-E!sh-F!sz-G!s+$H!s+$IO4O@g02O<g02PIS5qg02PeS5r!|?$UO2S5sQ2Tg02QEQ3H!#Eb'!#@%0O6S5tg02R^S5!#>C$UQ1LQ1LO4S5vO4Q5qQ5s!xP+5tQ5vO4O2p+03f!+Ne-p+03m!$XR$1TQ1=g02S>S5wp+03nQ1sQ15Q4SQ1zO3S5xO2g02TES5yp,1S!'#k&!s_$Q!sZ15o!sZ&zO2Q5y!$Nc611Q4IO1S5{!#DX'5|O2S5}O1S5~!t&=1!&&h$4O1S60O1S61!t:%62!t:'Q4`Q5}!#>t$63Q4fO2O1S64!sz@4]O1S65!sr&6!sr%4fO1S67!t[AuO1S68!s_&9!ug04DO2S6:O1S6;!tLAJO1S6<!sk&=!u@/!vZ6!$Rf&O1S6>O2S6?!uc&@!uc$S6AO1S6B!t@@5{O1S6C!t@&D!uf&bO1S6E!tyA>O1S6F!s_&G!s_%6?O1S6H!s_@2mO1S6I!s_&J!y0?12Q4ZO1S6KO!$Lq+6L!x6%M!t4=4U!t+&N!t+:!s%$!s|1O!s|%P!xSA_O1S6Q!t+&R!vL&`Q6:!w@&SO1S6T!#N7%!sg4P!s_&U!te&7O1S6V!+TE&!s$1!#TSN4!$wD%3!$wD83!$wD`4!$wD'3!$wDB4!$wDd3!$wD@3!$wD=4!$wD74!$wDF!wu-40Q5x!wg$!#55941Q!#5#$~!sA762O2Q!#3k541Q66O2Q!#3M541Q69O2Q!~{641Q!~e$!}|641Q!}f$!}^641Q!}H$!}@641Q!}&$!|M641Q!|?$!{j641Q!{T$!{A341Q!{3$!{'=!sm12!vX=2!vX=2!vX=2!vX=2!vX=2!vX=2!vX=2!vX=2!vX=2!vX:2!vX?!~[P!$wk%4!$wk84!$wk`4!$wk'4!$wkB4!$wkd4!$wk@43!~[>!$wk745!~[R4!z`=5!z`=5!z`=5!z`=5!z`=5!z`=5!z`=5!z`=5!z`=5!z`:5!z`A!sk16!v;=6!v;=6!v;=6!v;=6!v;=6!v;=6!v;=6!v;=6!v;:6!v;=!}sP9!}s&7!}s96!}sa8!}s+6!}sC:!}se6!}sA7!}s>8!}s89!}sR8!zC=9!zC=9!zC=9!zC=9!zC=9!zC=9!zC=9!zC=9!zC:9!zC?!si1:!uv=:!uv=:!uv=:!uv=:!uv=:!uv=:!uv=:!uv::!uv;!}9P=!}9&;!}99:!}9a<!}9+:!}9C>!}9e:!}9A;!}9><!}98=!}9R<!y~==!y~==!y~==!y~==!y~==!y~==!y~==!y~:=!y~=!sg1>!uY=>!uY=>!uY=>!uY=>!uY=>!uY=>!uY:>!uY9!|WPA!|W&?!|W9>!|Wa@!|W+>!|WCB!|We>!|WA?!|W>@!|W8A!|WR@!ya=A!ya=A!ya=A!ya=A!ya=A!ya=A!ya:A!ya;!se1B!u<=B!u<=B!u<=B!u<=B!u<=B!u<:B!u<7!{uPE!{u&C!{u9B!{uaD!{u+B!{uCF!{ueB!{uAC!{u>D!{u8E!{uRD!yD=E!yD=E!yD=E!yD=E!yD=E!yD:E!yD9!sc1F!tw=F!tw=F!tw=F!tw=F!tw:F!tw5!{;PI!{;&G!{;9F!{;aH!{;+F!{;CJ!{;eF!{;AG!{;>H!{;8I!{;RH!y#=I!y#=I!y#=I!y#=I!y#:I!y#7!sa1J!tZ=J!tZ=J!tZ=J!tZ:J!tZ3!zYPM!zY&K!zY9J!zYaL!zY+J!zYCN!zYeJ!zYAK!zY>L!zY8M!zYRL!xb=M!xb=M!xb=M!xb:M!xb5!s_1N!t==N!t==N!t=:N!t=1!ywPQ!yw&O!yw9N!ywaP!yw+N!ywCR!yweN!ywAO!yw>P!yw8Q!ywRP!xE=Q!xE=Q!xE:Q!xE3!s]1R!sx=R!sx:R!sx/!y=PU!y=&S!y=9R!y=aT!y=+R!y=CV!y=eR!y=AS!y=>T!y=8U!y=RT!x$=U!x$:U!x$1!s[1V!s[:V!s[,!x[PY!x[&W!x[9V!x[aX!x[+V!x[CZ!x[eV!x[AW!x[>X!x[8Y!x[RX!wc:Y!wc,g02UO!sR$!v[++04Wp+049!$Ru,4XQ6?Q3~!u1,O5g02VnS6W!,[v/g02WPS6XQ1VQ2AO2!v/$>Q!s7%!xwO!&VJ%4!&VJ$S6Y!xz-2>Q1=Q2?f3!w3,!&T^&S6ZO2S6[Q!,co21!s/11!s811Q1wO1S6\!$-B+!$-H&]!s3,!$,F%^!tP'@!tK/LO2S6_!tF71Q!sk6`!sk%g02X3S6aQ1Z!ss,O2Q!,e~81!$0@/!s%+6\O1S6!,jp3!t@2c!s{7!s~/!v/-!ss=S6d!sv&en010!s#$20000!s401S6f!s71!}n_`f0!vL$CQ6[!vA$!s4'_!s4$g02XPS6g!sA%1LO2!th1S6h!s71!~YA!&\+FS6i!~\36[!~E8!&[p=4!&[p'S6j!~H0af1O2S6k!~K@1Q1Vg02Z7S6l!|jE!|P8Q5kQ!|?%mQ6^Q!wzzm!w_%!wL?!vm6m!vm%!v8+!v+Ap+04Vf0O1O2i2J2F!$P{$Jf0O1Q1Wg02ZV!wW&!$n0&g02[8S6n!,wZ$!s@/Q1KQ1Y!s;,O2!#3n+!$nn'!#4&,!'cd&!u,$!sv-^!sv7!~=&!#5aM!&W<%4!&W<$S6o!x772Cf3O2S6pQ!#4M4b!#4M'qQ!#3~&Q!#3y-b!tb$6cQ!~2Cr!y6md!y6,p!tR$!s4'q!s4%!~,%b!~,8s!~,O!&YBFS6t!z>4p!~,8!&Y-&S6uO1S6v!~35!&Y4'S6w!~30e!~3%x!~3CX!#3@-YO2Q6W!s8&`!x7&Q6X!tc0!s>&3!xa,!sP'O2!s:,!$pA%!ze%!sg1!'g'&!zVP!&QZ%4!&QZ$S6y!zV3f3!z,9f!z,I!yt_h!yt'!wZ%f!ye&f!ye6!yTA!&R^WC!yQ$S6z!yT3!&RJ=4!&RJ74!&RJ/S6{!yK:6uQ!#8SG!wj/6`!w$b!x:%<Q!td9p+04\!#78&K2L!#78$Kf0O1Q6vg02[\!y%,d!y%%nQ1K!s;3!{v+dO1!$hM$!yb/!sJ$O3!s:0e!#7Y$>!sv3f!sv1f!sv'!{[O!&Ma%4!&Ma$S6|!{[7!{@5!w0_lf0!z}&j!~2%!zo@!&MyP!za5!&MW=4!&MW74!&MW1S6}!#5-8!wP-g!x]%!zpG!w#/6c!vf,!t47p-0Q1U!$]H2g02\>S6~Q1Uf1O2S70Q!$fP+\\S71!$]W8!$]n?!$f3$ZO2S72g02]@S73g02]gS74!sA$3O2S75!$^-&2NQ5bO1Q!t:W75Q5gQ72!sr2g02^JS76!s`7f3O6S77O8O8!$_Q:i2L4__x1!vZ$Li2M4__p!s4%M!vf&!wx$f0!|B$f!|:%f3!xo/!yd$L!s+$Mf0g02^nS78!xR&iO1f1p!#Fd&212<O2i2N2L3!t3$N!#By$X!#5p-ZO2g02_KS79g02_lS7:g02a:S7;!{D&ig02bFS7<!zi$g02cPS7=!xc$yQ1Up,1S!s0%Q27!s9'!#QU%!s=%!t<%hO1Q3{!vU$O3!s$%g02cmS7>!s0$e:S7?g02fCS7@O4S7AO3S7Bg02gMS7Cg02h[S7Dg02iiS7Eg02k7S7F!&9V6!s%U5nO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^g02lES7_Q6>O!|8$`!{I&aQ4f!tl$TO1Q7_Q1LO1O4S7bQ3yQ!wk$mSS7cQ2Cg02naS7d!sL'!sT/e!sT%Q7CQ7^Q6>Q3~Q!vS/!tT%fO1S7gO1S7hO1S7iO4S7j!s`-FQ!sI%kQ46Q43!s7$!sU$lO4S7m!sP'cQ5kQ7dQ7l!tQ/n!sE,!tz$oSQ7i!sG/o!t8-kQ4^!t0$EQ7D!s+$^Q7_Q4a!v;%p!v;&q!s;$!tb$rO2S7sO4S7t!sn-q!v\:u!sJ'!v7&g030Eg031SS7vQ!uW&?O3S7wQ7vQ7^Q4aQ1O!$_k$7xO3S7yO2S7z!u&1X!u&'!t|%[!t|%{O4S7|!uu132_!uu'!sy$}O4S7~Q3{Q7:O1O3S80O3S8!s0$2O3S83O3S84O3S85O3S86O3S87O3S88O3S89O3S8:g033QS8!}h+!}J$2oQ6?p+02;!$nz&{!$g3'8<!$xX%5}O2Q!%$o'63O!%$308=!$oX&!$oR-!$od$!$oXE4{!$aN'8>!t2':!t@0S!t@3?!$p6/4{Q!$fR&8@!sZ'?!sh0@!sh3Af2!$ym$8BQ5Of6!s3&CQ5Jf9!s3&DQ5Ef<!s3&EQ5@f@!s3&FQ58!#:s8Q!#:d+!#9K9g034mS8G!#:{UfQ73Q!#:['S8HQ77O7S8I!#:f'8H!#9P<!#9H$!#9@$S8J!#9C&!%1z%f0O2S8Kf1O2S8L!s:&!s3$M!#9K4S8Nf0Q2qp,1Sp+03RO!$wk$<i2O!$w;%9!s8%Oi2P!s8'!$sH$Pi2Q!s8&8!$w_$Qi2R!s8'!$zJ$Ri2S!s8'!sn%Si2T!s8'!$y?$Ti2U!s8'!$z\$U!sP'V!s>'!#;#$Vi2W!s8'!$yK$W!t4'X!s>'!$yK$X!t^'Y!s>'!v`%Y!u0'Z!uB'!tR%Zi2[!s8'!tR%[!s+$Oi2\!s>'!tR%\i2]!s8'!tR%]!s+$IS8O!}1&8<Q!|Yb8>Q!|%28@Q8AQ!{J$Q!{C$Q!{<$Q!{5$Q!{-$!$y?af!$y?+2oO2S8P!$yBB!%23%oO2!$yJ/O!w&%!wH%!s+$R!s+$S!s+$T!s+$U!s8-V!s+$W!sP-X!sb-Y!st-Z!s+$!w`&!s+$\!s+$!wH+Q!wH74!'z#&2Q12Q2eO1S8RO1S8SO1S8TO2!%0I+!s4$!uM&cQ1P!s7$S8U!#3{0!%0N/8T!%0N2!%0K/!sb0!sC$!y#op-0!s%/!~e$!s%'!#Hs335QS8VQ1UQ!s+%!#I#$3O2S8Wf2!s;04O2S8Xf4!yY'O4S8YO4f!yj+O4!#5sD5oS8Z!z08!#629!#H996O6S8[!z|@g036SS8\Q!#ID$8PO3S8]Q73!{7&4fO2S8^!{7&O7!tPR7O6S8_!|NA!t=$g0376S8`Q!#L0+PO2S8aQ10Q3D!#>1$b!tU+!#K~D!#9TW!%4^'2!s%O1!s%Q!%Ev$!s$_S8cO2S8d!vV&YS8!u/$!#OE$4IO2S8f!uC&3HO2S8gO3S8h!#;{'i!wu;8O6S8j!v{z!#=Q$!#Q9$7O2S8k!t_+l!t_;9O6S8m!t_Dg038<S8n!tdU!t^&!-eA%2S8og038`S8pQ5f!z,'6S8q!v1D!tKV8kQ!t63r!wA}8o!w6+s!w6;:O6S8t!w6-!}pEQ!}k%!}`%8S!&d:%!uF$8!s$,!#Bp@i2^4__x!#X|$^i2_4__x!#T;$_i2`4__x4!s4$`!#CB$i2a4__p!sV%ai2b4__p!sV%bi2c4__p!sV%ci2d4__p5!s4$d!#8D=g039GS8uQ1Jf4Q!'h]$0!#=f%v!%21$2Q1Jf5Q1KQ8vQ3F!#\B$!#Dl%8cQ23f4!|~$O2f7!s?+1L!#8b$wf9O2!#]e$f4!#iH$7!%Jv&8x!s?&6!s?3y!sl,6O2f=!#qh$29f6!ti&zQ!#<R2!s+>!#F;&^!s+$_!s+$`!#FM$!s+$!-_A$b!s+$c!s+$df0!tM$Mp+05;O1Q1RO2Q3BQ3GQ1KQ3Cp!+gF$8{Q2kp,2sp!$&R+!sZ'!#GH%2kp+033p+034p+053p+055p+056O!%:o$!#A;$!#@uwi2e!#EQ&!#H,$ei2f!s8'!#Fw$!%DZ$IS8|!#Ec~!#EcE!#Mh@!~^W75!}^$!#={&!#8h$6>O2S8}O3S8~!~w'90!~OB~Q5gQ8]!#>M+!~5@Q!#Ms&f0!|]%!tB$91O2S92Q1XQ91Q8v!#kh$112Lf0!ye$!#Jw$!#G9~!#G9EO:Q1pQ5\!-ND$93Q9!$9M'?Q93O1S94g039aS95!#qG&!%8P$g03:gS96Q!#aA$lQ!#a<Ui!#a<4Q7>O3Q7?Q7@O4S97Q7aO2!%?R%!#Za&O4g03<1S98Q93f0O2S99!$5x%Ug03<SS9:f0O1Q96Q97!#[7'2O3S9;O2i2g2bs!x&$gO2eQ!#cb+Q7AQ7bO4eQ79Q7:Q7BQ7eQ89Q4v!#ki%96!sJ$!sx'S9<Q9<O3!sk4eO4eS9=!sn-jQ88g03=PS9>!sQ+!$7:-hO1!s0,f@g03>dS9?Q!#db/1U!#mB/iO1f0O3i2h1z!uG$h!~4~!~4e!}uC8p!#XC+!}&AS9@!v&+f0f0O3!|j%S9Af0!#7;%>O1!|s~!|sNQ4h!x1-!&iK%NQ4SQ2:Q3~O1S9BO2S9CO2S9DO2g03?BS9E!s[-9DQ4p!#;l'!s?,O2S9F!#l3+!sQ%O2S9G!#=1$!sC3!tK/1hO2S9HO2S9IO2S9J!tH%eS9KQ9FQ9G!s+$Jg03@NS9L!s4$FQ4up-0Q9FO2O3Q4sQ!#?@%X!wO$!wc$!%bV$!#?T%A4S9MQ1Xf1f0O2O1i2i1y!sM$i!sS%S9N!{g7!%e]&!u_,Q9DQ9Ig03ARS9OQ!#@c,!s%&2c!tR0!s18!sJ$Q1U!t,%g03B8S9P!t|+B[S9QQ2c!t|&4O2i2j1m!sc$ji2k1n!s1$kS9R!vf$P!tu'PO2S9SQ9CQ9HQ!tl81N!tlE!sJ$!tl+Q!tg'Q9QQ1N!tb,!t]%!tX'TQ4S!s%$!sZ$4SO2S9UQ9BQ1hg03C?S9V!#zA%!vE&:Q2:!v=;!w>'2:!#~w$!wj'WQ3~Q1h!ue'!yP$XO<S9YOBOBO<O6!#4#r4Q1PQ9H!#Yt-!s4$!#Yt$9I!#D=&S9Z!#Yl59H!#Yl?!se,!#Yl&!#5>8f5!#g-$9[Q9ZQ8DQ5JQ8EQ5Ef?!s?&\Q5@fC!s3&]!#gT]!#yyF!#Th%YO2S9!#WS&S9_!#McC!#g],!#B688H!tMG!#Lq-1:!#Lq-7!#LkD!s+$!#zw'Xf0!u>&`Q1JQ8Mf2O2S9a!#J#+!s6$bQ1Xf2Q4n!#At%!#I]6M!#I3-A!#I3%S9c!s8,p+05:p+05<!#{O&!#7D,[!#7n,!#8$$!#8@$!#8d~B212e!s+$!#H]%O4O3O6O8Q1pQ!#Bc-94Q!#BV2!#@c&^O2Q6>O2O1Q3~O4Q!#A9+Q!#A40iO2O!$'%&!#@~6j!#@~0mQ87Q!#@1,!&w'/!s-++01]Q9?!#C_-1!#<}%!s7'!#='$!#?z~!#?zI9@Q9Af0!&y?'!#>R~!#>RN!vX+!#>P143O1S9dO2S9eO2S9fO2Q9E!sT+9f!#>I%3@Q1X!s=-O2S9g!#>5$!sA1!t-/!#8n$hO2S9iO2S9jO2Q9KQ3@Q9g!s+$jQ9LQ3@Q3@!#>%%3@!#>%A9N!y53!#8u$!w7+2Q9fQ9iQ!#=L^!#<_'9SQ9eQ9h!#<T_!#;{'9UQ9d!s/$!#;kL9WQ43!sc%O<OBOBS9k!#;Hv!%lO-!#;T$!w}$l!#;W,h!#;W+i!#;W+!+3W%S9n!#;Z0h!%wp39o!#;]0i!#;]0S9p!|p,9mQ9[!|v$!#;M+Q9\Q5@Q9]!#IrD!#`wP!#:/E!#l''3A!%nU'S9q!#`d,!#;3i<O3S9r!#;1,!#UeG8K!#Uh$3AO2S9s!}N%8!#G1$!&/b&6O2S9t!#:z/!#Uv%!#6e'3:O!#yf$!#:R~!#:R~!#:R-kO2S9u!un$O1Q43!#:U>l!#:UAm!#:U0nQ86f<!$AB+!#TW%lO2Q9<O3O1!sg4n!sg1oQ85f4!sg4iO2S9v!sj;o!sj1tQ84!#<&/!&9@%Q4gfs!#;u$Q4g!y7$!t2$4g!#;k-!#I6$gO2Q4hQ4gQ!#8G%!s1%g03CdS9wQ4b!&2&%!tw'4SQ1LO3S9xO1S9y!s<'bQ29!#8B&`!s\'S9z!t,&!s6'{O2!'P5&g03DES9|!t1,!&+R$!sN$}!#Q3+9{!sB%9{!sB$!z{'g03DlS9~!se/!tj%2S:!+}H$!s7$!se%KQ9{!$G3$!se,ESS:1!se+9!#gU%Q9z!uW$!sM+F9S:2!sM6{Q4b!sM'!s[$!s:$1UQ9wp!&5j':3Q!vB'!$5-$!vC,!sK-4O2Q4i!v9,S:5Q9|!sG-6Q!v0%5!u]%i!v$0S:7Q9~!sT-8Q!uw/4i!uw%!&>3$!s\-9Q:1!s\-:!uR,:4!uy-S:;Q:2!sO-<!sO,!$7T$!sP,=!sa$U!t:$Uf5Q4uQ5SQ!&0Z$!u%%Q9}eS:>O1S:?!#4f&Xf0!sD&S:@f=Q:>O1!#Hh+8O2S:AQ1Xf8!sj'!#WB-29f:!#|?$:BO2S:CQ1XQ:B!#@/$:D!#5_$!s<,iO2S:E!#?l$:CQ:D!s+$EQ9L!s/$C!#?l%:C!#?lCQ:BQ:B!|V&:B!#?]+!#=4-!&&9R9lQ9nQ9oQ9p!#pe1!$&15!s%/3yQ5[g03F_S:Fg03GKS:G!#Vd$H4S:H!s1&]!wd$!'J+':Ig03I>S:JQ1UQ7NO2S:KO3S:LQ!sd$Q!s?&!|c$M!s:1KO2S:NQ!t%$Q:I!s='GO2S:OO3S:P!#e9$S:Qg03IgS:RQ!ta'JSS:S!s1%K<Q!#VF&:T!sk&2TO2S:UO3S:V!tC1OO2S:W!s:1IO2S:X!s:1HO2S:Y!s:04!yv$ZQ!tG$Q!t:,!&C'&S:[O3S:\O3S:]!$I\+3KeS:^!z5$!w&$Q!u='!t9'MO2S:_!s:'!v++NO3S:`!tP13O2S:aQ:VO3S:bO3O3Q:^O2S:c!t&4M!sw4!t<%JO2S:dO3Q!sf0e!sf'F!s]4_O3S:f!s='N!s/'d!t$35nO2O3S:g!w|'h!t\-!wL+K!s/'!vz+OQ!vL,Q!vG1FQ!skBO!v=10O2Q!wF%i!sv8!u\+c!t0-Q!t07W!tu-!sr3!#Db$!u%'!u1+!#Dr&!$3Y-!s+/!$30%f8!$3Z%6O2S:jO4f3!$3K+!$3}'!sY14!sY&8O2S:kO4f8!sY,O4f1!t<F7O2!s^1f8!$58/5O2S:l!t#1O4S:m!#G7B!$&Wm!$4J%!~$$n!$&b2:o!$%4H!$+i$2lO2S:pQ8p!#v_$g03LQS:q!xB$n!sK'!uk$rO!$-~&4BO2S:s!$%`,S:t!$0C~Q1UQ1_O2S:u!#J/&:v!saA:uQ5gQ:n!#x:+!tnB!s=:!vmK!#z=$:p!wc'aO2S:wO3S:x!v{+Q!vv,5O3Q:u!v`-!v]D!$19D!$0KDZ!wIU!u/%8hQ8gO3S:yQ73Q:p!#r&'!v1H8PO3S:zQ73Q!$7,'!$_aa:s!{^0S:{!usZ!zU]!u|+S:|!t{B!uq%!#fX':}!$?0<8t!srH!$>J&S:~O7S;0!$:SE!$B1f;O6S;!{pB!y:%!ud,;2!$AnS<O6S;3!t5H!v#+;4O7O7S;5!#47Y!$>U<=O6S;6O7S;!$>XZ!$=x<>O6S;8O7S;9!t&Z:|!t&;?O6S;:!y0F!#3af!uo:!$<Y;@O6S;;!#ZsD!}?F!$I5+^O3S;<!y$+=!sdA;<Q5gQ!#[H/!s$?!#omE^!s+$_!s+$`i2l4__x!$<j$li2m4__x6!s4$mi2n4__x7!s4$ni2o4__x8!s4$o!s+$!/p2$!&^{$b!s+$c!s+$di2p4__p!sn%pi2q4__p!sn%q!#L7P9x!$<X+;>!$&Q%5!#S?'f8O2f6!#S1,;?!#P9+7O2S;@Q1Xf7!#P9&!si'Q29f7!#;F$;A!st,3O2f9!st,Q8xQ8yQ8u!$=g$Q23f8!$H|$;B!s-&C!$>q$KQ29f9!$>-$;DQ;B!t<$!t|%;!#Xp$;E!so$!tk';O2S;F!s`&;!s`&G!$@S,?Q1KQ;G!$@S+!$A-$A!tZ,;!tR&H!s-&I!sd-B!sd$I!$A98<!$A9&DO!$A9,<O2S;Jf!&jP-f?O2S;KfH!uC+=!$A41;L!s?&?!s?3MQ1JQ;KfL!sv-Q29f?!#TM$;N!#ZC$;NQ!#bc1!s+w!$B4<l!s+$m!s+$n!s+$o!#x#$!s+$!$BL5!s+$p!s+$q!#xK-D!$BX&2q!$B[-Q3JO2S;O!uw&!s4%PQ8{f?fEf>!${i'!$Br1DO1fFfDf<fKfPfXp+01Kp+01O!$Bz&38p+03<p+03=p+03Xp+05<p+05>p+05?ON!~W$!$C6dIO4i2r2H!$^C$ri2s2H!$aQ$si2t2r!s>%ti2u2q!s2%ui2v2H!$dc$vi2w2H!$CD$wi2x2H!$Cb$x!sh'y2H!#{]$yi2z1!&]k$zi2{1q!s1${i2|2H!$e3$|i2}2H!#h_$}i2~2H!#vK$~!th&301HpB2130!#gBMuQ4^!#g7Es!#g7At!#eb0uQ83Q!$o'44b!$o'$8OQ8QQ!$FD~!$FD~!$FDL:wO3S;Q!#;2'R!#;2AQ!$F9`!#7v$SO2S;TQ1XQ;S!$F9~!$F9e!#nxIq!$Ds5!zi%9;!zR>u!$D:32Q!$C\/zQ81!zA~!zA$!#=y8!z53!#Wc-2O2S;U!#XV+X!#YJ-O!$eqB!#PN^!$`0$5!#PT$;V!s-&W!$Z7/!soHoQ8PO3Q73Q;V!#PYK!|~W8d!t30Q8[!$aO~!$aO%4O2S;X!tA+_!tAF!$a+\!-@b%2S;Y!#\31!tCw;X!t3S!vk\;Y!#5m'ZQ!$fO/!{$f!$u@%6O2S;[O3S;\!#[9&?O2O3S;]!#7N+8oQ:w!#[''!{FJ!st%7xO2S;^!{Q%!sB%!t8,6!t8%_!#L$7!#KnR!#K65!#3_7!#Hz-0!#G>%`!s-&af1!#Hz'1!#H@%bQ;`!#GF31!#GF&5!#G2-5O2S;c!#Jt$d!#KP'!#Ft1e!s?&7!s?3fQ1JQ;@f;!#I@%!ts'6!wl&g!wa$Q;A!tq+7!v}$Q29Q;g!vl%!#GLL!$a|I!#F>-9!$ap/!#Ee19!$aY%,!&r~$1@p+031p+032p+051!$ac'4O!&u7$!$a^}!s+$I!vc,!$%b%kO2S;h!vd%!s<,^O2S;iQ4a!xS%!sW$;i!vx,h!vx+!#<,3z!#<,0|Q80!$&=/!'<m%Q4\ft!$&=&!{i$!#{S%\!$?&~!$?&O!$W~]!$bo14[!~3%jQ8pQ;j!#3:'!#C,C!#S{&0!si$S;kQ;k!$XE&!#Bv~!#BvRQ4hQ4\!$-|+\!$@@+!#O#$4\O2S;lQ1X!sN'S;m!#3,$!s<,iO2S;n!$#=$;lQ;m!s+$nQ9L!s/$l!$#=%;l!$#=D!yw$!$0m&\!$#=8!ynw!$#a,!$<4~!$<4]!$u042fO1O3S;!$vC';pO7S;q!#`Me!{R-!#>~?j!#`<3!$<^LQ8v!-X{$;rO2S;s!#Y,/1!|G&t!#Y,%tQ!$<j8!%:H$U!$<f~!$<f~!$<f/uQ4X!#TJE{!#TJA|!#7o0!%E8'f0!|r$v!#8z&}!#8U7~O4eg03M4S;u!si%O2O6!s$9g03MUS;v!sg/!%Fq%bQ8:O3O4S;weQ;wg03Nb!s?$!t<'jQ97O3!sU'~!s/'!%GZ'!%H5'!%L6'!%I7'!%Id'!%J]'!%K/'!%KW'j!se4b!%H8+!s$9S;xf0O4Q!uF+jQ97Q;xO4S;yeQ;yg03P6S;z!w\$!%}u&mQ5xO2S;{!&{z=mQ5zO2S;|Q5~O3S;}!sG562O2S;~Q64O3S<0!sG66O2S<1Q67O3S<2!sG69O2S<3Q6;O3S<4!sG6=O2S<5Q6BO3S<6!sG6DO2S<7Q6EO3S<8!sG6GO2S<9Q6HO3S<:!sG6JO2S<;Q6MO3S<<!sG6NO2S<=Q6PO3S<>!sG6RO2S<?Q6TO3S<@!sG6UO2S<AQ6VO3S<BQ5;O2S<CO2S<!u5$EO2S<FO2S<!t{$HO2S<IO2S<!ti$KO2S<LO2flQ;zQ;}Q<LfhQ;zQ<0Q<Kfd!s1$2Q<Jf`!s1$4Q<If\!s1$6Q<HfX!s1$8Q<GfT!s1$:Q<FfP!s1$<Q<EfL!s1$>Q<DfH!s1$@Q<CfD!s1$BQ5;fCQ1z!$,v$!s$5!ud,!ye$Q!$wW'm!$wWVj!$wWB<MQ7^O2!zp1;|!tH&<M!%R5+5|O1O2S<N!sT4~!sT1DQ<N!%fe$7rO2S<O!sW3<1!sW-r!sD43!tK64D!tK%P!sT45!sT1a!tC&Q!sO47!sO-p!sD49!sD-`!sD4;!ta66!$yG$<R!sT4=!sT7O!sT%S!sT4?!sT-DQ<!'T{%<T!sO4A!sO-k!sD&5;O2!s$9S<UeQ<Ueg03PQQ<!x|$mQ3yQ5r!$2m$Q_S<VO2S<WQ!'A3$<VQ4SQ7^O4Q3yQ!s=/5oQ<N!s=561Q<O!s=65Q7r!s=68Q<P!s=6<Q<Q!s=6CQ7p!s=6FQ7`!s=6IQ<R!s=54UQ<S!sT6QQ<T!s=51PQ7kO4Q3{Q<W!#8q=<XO3S<YeQ<YQ;zQ1JQ2kQ1!,z<$!%BCS!s%~!s%&4lO1!s$~1O1S<ZO1S<[O2S<\!#V=%!#CM'7O2S<]Q1XQ27Q!sJ%^O2S<_!sM&!$d$01O!0qF$<`O2S<aO2S<b!sv0!#5,$k!|[%cQ!${r'kO!0}W&!uf%S<dO2S<eO2S<f!#8o%gO2S<hO2Q;zQ2kQ<\!#QZ~!#QZE8JQ!%Yd1UO!%Yd%!#E-,!#Ox~!#Ox;!v6~!v6D!$w7[!$4::7Q;pO7S<i!#M''!#r/B!$wa'!zo%!#Lw&!$v1PJf1Q;rO2S<k!$a{$<[!#L&0!#]3$f0Q2k!xo~!xoWO4Q;zQ<_Q<!#AO$]Q<^!y'~!y'~!y';!#Sm@gQ!%ee-!%eb$<l!yUI!#SC%\!yJYQ1KQ3Hf0O!-2R$<m!#6F&3f1!#de$<n!y\;i!#c2&3Y!#3N~!#3N~!#3N~!#3Ne!#3>B73Q!#Z$'O7S<!$K&I;\Q5gQ!#3m]!#~N$!/,5$<pQ1XQ<n!#3u<!yy$!yB$O2S<q!yL~!yLX!#4'%bQ<gQ;zQ3@Q<a!#=@~!#=@M3B!$rH0!|t~!|t~!|t~!|th!$xb/!#=AL`!$yL'!|OU!$x>$Xf1!sm$!|D83@!xj~!xj[!|:&fQ5;!s/$cQ<e!|:~!|:O!%772<!|<~!|<~!|<q!|9Y!%>0,!{uMd!{uLQ1UQ9`!{e&d!#j~2!%<E1!#k+/!{^~!{^D!#_%+!#P/-g03RmS<r!#^s%n!#^sVk!#^sCsQ7]O2S<!#nX%<tQ<[O2!#RY1<rQ<sQ7fO2S<u!sO&u!sO>gO2S<v!sO&v!#4~$!sO8hO2S<w!sO&w!xX%2!#[Q,S<xeQ<xeg03T7Q<s!#[<%21Q1UO2S<yQ5u!%5S%7]Q<[O4S<zQ3yQ!s@0f!s@&{!s@4gQ<`O4S<|!s@4hQ<dO4S<}Q3{Q<yO1S<~!#Y-'=0O2S=1eQ=1Q1zQ5;eQ5;eg03UF!wt&o!wtWl!wtBQ<~O2S=2eQ=2Q;zg03VUS=3!#lN%n!tI%50!tIWm!y?C=4Q5ug03WcS=5Q2>Q7vQ!&=1$!#WR%!,?4$=6O3S=7Q2CO4S=8O4S=9Q1JQ!tt-!sp$Q!sk&y!sP&:O4S=;!sP?w!sP&<O4S==!sP?v!&;<%!tZ%>!s^&?O4S=@!s^B!&;+&!#\a%1Q4J!#[a'=AO3S=BQ5kO4S=!sz$D!#Z,$=EO2S=FO2S=G!#Z2$!{K%6!$2,'Q6@Q=6O2Q9tO2!#@t~!#@tK!$Be;!$sz0!$ts&;Uf2!$tW1!&%v+=H!$s`Y!#Q4E!$9j%fQ8}!$:D+!$=,A!s}G`Q!$#_'!$?L&1O3S=I!t238HO8S=J!$oeE!$aT\!$m:'=K!$bk:4O6S=L!tf-;=O8S=M!$<;MM!$;u,!$$#+6>O2!&?,$9b!$:M%=N!s/%Q1JQ9bf3O2!sW,!$KR%!%2W&=O!$9l9M!#aD'Q6@f6p+03WO!$V8$!#Am~!#AmF9w!&B%'=P!%:',c!$`9$=QO1S=R!s<&6?!$aW&cQ6@!%9x$!sd+S!$bZ,=TQ9|!sA,UQ57!#;5+=!%9K%=S!sE$!v],VQ9~!s[,WQ1X!tV&2S=X!sf$!s7$!sf%KQ=S!%6v0=YQ:1!sf,ZQ=Q!u-'@!%6u-=[Q:2!sN,\!sN,=SQ6?!sN,]!s_$!s=$1UQ:3Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:<Q!%7E0Q:?Q:@f=!%7K0!u`$Q57eS=^O1S=_Q1JQ!%6}'!sD$S=`!%54&!#5Y-!%5@F4!%E^'=a!+Ch,6O!%Jv't!vF,!{A+c!+Ch06!%Jv3=d!%Jv0t!#Dt/8S=e!#6p-!$iF7!%6ZC!%0j,d!s/'X!%0|3YO3S=fQ:a!#<~%!%-Z5!%2r'g!s/'aQ:\!#=X'!%-e$S=g!tE&=gQ!%-q,!#8G'!%+HD!%%r[:vQ!&-+/!#8nP!$O'V=I!%,E2=h!#K:H!$~K+}O3!%%H2=IQ75O3S=iQ:uO3S=!#]y,!v9C!$tke!$~{r;1Q!$}y>;3Q:~!$W]G!tDQ6Q!$|Y>;8Q!${i$!z'Z8iQ!$yCG!sd:lQ!$x</!x<~!tP;!$z%;AO6S=k!#\:J!$I,1=6O2!$TS$!$@%'S=lO!$y<k!s+$l!s+$!%su$!%sp$!$xtA!s+$p!s+$qi314__p8pB0131!#6RS!$xE$;@f9O2Q=Q!$S~+=m!#;+%29f7Q6>!$O]$1NQ4c!$x<9!sU$f:!#>H%n!$vu%?!#I<$f:!$V6$=o!$vj,@Q1KQ=o!$wP2BQ!$U;':!$W$$=p!s-&q!sd-C!sd$q!$wP5;HO2fE!s8%;FfGO2S=rQ;E!uT-sQ;L!#?J'f=O2S=tfK!#K:&f=!#K9+!#:`'!s+k!$vQypB1131!$W?-K!%o|&=u!$vW%;OQ;PQ8{!$-&$fG!#@b%vfAfGf@!$vQ:KO1fHfFf>fMfWf_p+01Vp+03;p+03?p+03Cp+03Dp+05Cp+05Ep+05FOM!{b$!$WwpI!s+$!$uD$s!s+$!+WL$u!s+$v!s+$w!s+$x!sJ-y!s+$z!s+${!s+$|!s+$}!s+$~!sz,30!#\7%!#I&%Q96Q=4Q7aO2S=w!z;+!z]$=w!y;,O2eg03XoS=xQ=4Q=7O2eQ2>p-0g03Z:S=y!#S0%=8O3g03ZWS=z!#SQ,g03[aS={!sL-S=|O4Q!sv&|!'%4/101eQ=9eQ;zQ=;Q=GQ;zQ!+gV$!+H2%7x!#S7~!#S7R!#m,UI!#7UH!#|U%!$v#'=}!&cfI=~!tj&!&cR&!$P9%aO2S>0O2S>1!}g4MS>2!$0w/W!#iC~!#iCLS>3!xUr=aQ=cQ=dQ!#I$0!xa09[Q=b!$Wv:!xg\!$0mJ!#=>'!$jc&!$V9+!#rUN<!011%f1!|A,!xf5!$0k/ZO3S>!&#7~!&#7_!#4k6^O2S>5!{B&6O2S>7!#4q%>5!um,O2e!#3t%7y!#4l'Q!#4g+:O3Q!#4b/Q!#4]+:O3S>8!#4]'>8!#4]5;!#4]$=Q=F!#`u+47!#6M$4@!#4\~!#4\~!zs$!$23P_!zhX!$1z'9Q<n!$kC%!zi9!$1x+[!#vl~!#vl~!#vl?!#4L~!#4LA!$1AJ]!#4A]p!}S&<n!$qJ$!#4B;!$1',^!xW0!#4@~!#4@gkO2S>9!{'&!#4:&9!ue,!#4:,w!#4:6<!#4:=<O3S>:!#4:+:!#4:5=!#4:$@Q=E!#4:,g!tZ+4d!#n13!zu%!{%%!#n1~!#n1K!#mP~!#mP'!%$n-!{`'!#l?/!#jdZ>1Q!#jI'!#j#F4dfD!#j#~!#j#U!,1,&>;Q!#ii'!%|n+cQ4d!%|c+!sN$<!#ii,>=Q!%|a%!sA$>!#ii/><!#e_$><!#ii0>?Q!%|W%!s[$@Q!#i^-!s[%KQ><!#i^0>AQ!%|M%!s[$B!#i6+4d!#i^->CQ!%|N%!sN$D!sN,><!%|Q,S>E!s_$!s=$!#i^TQ=_Q!#i-[!#8G9!#XCM!%r=2!%pM'P!s/'ZQ:V!#g%,S>F!s[&>F!#g#7!%mJ/!&{7+8Xf6!%mtK6Q:jO4!sW/f6!sI&:l!sn1O4!$;XY:vQ!&tkF!s=:!#g-J!%iE$!#f_~!#f_5!#dwP8m!#f=$!%dDF!%aeD!%a'D!%`IE!#dE~!#fU0!#cB:!#c>c!#c2Gp!#c&SJQ;cf6O2Q!#bm-6Q4a!#bm-!&sZ%!#bm'!#bg$3!%8W0Q;e!#b=%;!#OY%8!#bp$>!%[B-<Q1KQ>!%[B3>Q1KQ;C!%[k3C!%[,89!#c4$>HO2fAO!%:h,9O2S>IfCO!%Zt&9!ts2=sQ=r!tn&;!#bbq!#bVH!#bJP!#b87=vfG!#b&@!#b$+!#a{C!#a#$!#a{~!#a{~!#a{/qO2S>J!#a{0>J!#a{/!#`~&>!#Ft6?!#Ft=?O3S>K!#Ft+K!#Ft5@!#Ft$D!$I]%1J!#aj0=A!tV+!u4&4a!s;$S>LQ!,>\%3\>S>M!tQ+6E!&VD$5kO3S>N!#Tos!#OPcQ!#OMW!%4gD=}!#sMP!vd$O!#]@2!$GzG!%4=$>1!~t&1!wn/!~:/!%42+ZO!%42~!%42]Q;zQ>LQ>N!$MU~!$MUE!y$3!#B>%!%BwH:wQ73Q>O!#M,&!x/:Q>Lf!'EU~!'EUKg03]!%Gc&nQ4bQ3~Q!#gW~!#gW~!#gWc;Q!&j+&hO2S>PO3S>Q!#ZJUS>R!#gh1Q>0!s{$!#ZM9S>SQ!#g\~!#g\^Q4pg03^SS>!,^&'Q3~!#:A$1!,KK&!vN$U!,KC+>TQ2:Q1Kg03^m!s]+1!,KE+!&rX$9X!,K='!~L~!~L}5h!~L$!'Q'C>U!~L~!~LNS>VO4Q1=!#=X&bg03_OS>WQ1<f0O2S>X!#VZ%XQ29Q4bQ9BO2S>YO2!'wa$=f1g03`9!sg+Q!sb%1O2S>ZO2S>[!se$ZQ>YO2S>!%'1%!s<+!s{%1h!#G=$S>]Q9KQ>[Q>\!sJ4!%N0,hO1S>^O2S>_O2Q9MQ>[O1!%N^@>ZQ>Z!%N^%>ZO2Q>YQ>_!&gT99Q!&gTD9!sS&!&|4429!&|48Q4b!s%$!%P2$bO2Q9BQ>^Q9Y!&z{$f0O4Q>]!$ac~!$acH!$Q$;;U!$P\/>`!${Ov;QQ!%l7MoQ5gQ>!#}h&!$Ot-!tIV!%um%!tIO!%u\,!#RvH!y}'!|>$;S!%cr$Xf1Q29Q;!'/V%>a!#G}+f1f!s2$Xf2Q;bO!#q}6^f0!},&HO2p,1SfF!#r$~!#r$Li323Hx0pB2132O2i332HxpB013!%_W$5O8!$dz,!#y^-!#J|1!#Jq&Q!#Jl,5yQ>6O1g03``Q23Q=A!%au$1!#K$%!#M8%!#Lp0BO4!#M@4C!#M@=CO3S>b!#M@+b!#M@5De!%GB/g03a@!st/!$d9$!sw$O2S>cQ=8Q3yQ>cQ=:!s/'<!s/'?!s/'CQ3{Q>c!%=k-S>dO4S>eeQ>eQ79Q5rQ5rQ<VQ1UO2S>fQ21O2S>gQ>gQ5rQ!s7$p-0f0!sM+p-0f1g03bOS>h!+%s%5uQ1=Q21!%zk+!$b}$6!$b}U53!$b}Af1O2!'6c$f!'4i$341si351kn200112i000121134135!s:&2!s:&2i12k!yP$2S>iQ5u!uY%Q5u!uT%!$cn$O4!%|m+S>j!vn$g!sS7^Q6>O4Q3~O4S>k!sN=kQ46O4Q43O4S>l!sN@^!sN+m!sN=q!ts4n!ts?4a!ts+o!tK@X!tK+p!yR$gO1S>qO3S>rO3S>sO3S>tO3S>uO3S>vO3S>wg03cZS>x!xz&29!&hr'cO2S>y!&7l$>zQ29Q23Q4!|y$2p!#CA&O2S>{!sR&|Q>yO2!s@/}Q6A!#Cs'2:!uh+1S>~g03dkS?0!#=&&~O2S?1!#D'~!#D'~!#D'+5h!#D'B!#GN-!vJ'!#D=~!#D=M?2!&o-'cO2S?3!#tZ'!s;$!#t['!xW$!-,2&!sP$4!#t\,?!&o-+!sB$6!#t]/?4!#E%$?4!#t]0?!&o6+!s\$8!#t^/!s\%KQ?4!#t^0?!&o6+!s\$:!#t7,y!#t_-?!&o6+!sO$<!sO,?4p!&o6-?=!sa$U!t:$UQ=PQ=TQ=UQ=VQ=WQ=YQ=ZQ=[Q=\Q!$_k19wQ!{s'?>!#x4+>{!vW-|!#x4$!sN+?!vV/@Q9|!sA,A!vU1?!vU&?!vU2BQ9~!s[,C!vT1?!vT&?!vT2DQ:1!s[,E!vS-|!vS0FQ:2!sN,G!vR-?Q>{!sN,H!s_$!s=$!#x4ZfEQ=^O1S?I!uk+f@!#A0$@!ui&S?JfM!sL&K!sL,!'BP$fH!sL+L!$c0Z!#xt;Q!#JD4!s%5!$ah2_!$aq2=f!&ik&1O2S?M!$ae<L!sj4!&m14ZO3!$ay,!&kN6!sW%!&lu'X!#zf,!sl'!tS'!tU9K!#{@6!&lg4!#{/&S?N!&jr?!#z`&4!#zp3!&8a$:O2O4!&jo;<Q:kO4f5!s=4!sc%<!sc%!#|'3!sN,!s617!s^&;!tC&3!s\:!sL%9O2O4f<!#|K0S?O!$/|Y!&j7Q4O2S?P!&f:6!sF$8RO2O3Q:r!&i|-?Q!#xTY;8!tbG11Q2xO!{-$RQ5gQ!$w6'O7S?S!tIC!s=:!$g#KeQ!#`3'?P!&<t$5h!$g27;YO3Q?R!v80T!v8Z!$4zE!ww&yO2S?U!#PVG?U!v]4V!v]~!v]$!vW+!$j^88oO3Q?UO3S?WO!$&zK!vRb60O2S?!&?V'!$gFF!u}b!|`/=iQ?X!&oiN!$&BD!&AC\]O2S?!&A>2S?Z!tAC!t&@:r!sw0!x=w!&E}$!+%8-1^O2S?[!&H1$?!%V^&S?]!$l0H!yi\?!&BT'?^Q!$kV/!x>\!wEE!$nm<!$mC9BO6!#]Ha;<!$Aw,o!&hC$?_!#]VH!~c%_!#67$!&C_+<!su'!x5$;Y!&xn$5hO3!'YA1!s$3S?`!$2Am!$nY%i364__x9pB0136i375__x10!s5$7i38!s5$1!s5$8i39!s5$2!s5$!sY$!$30=!#CgU!&hh'7!#IH&Sf<O2f8!#I;-aQ1Jf=Q1Xf;!#Eg'b!$3X,3Q;D!#O_+!#J9'f5!+#;$!so,cQ1JQ;JQ1Xf!$Bx&S?d!$4J/;!$p916O2f>O2S?e!$4M+JQ=tfB!$5',f=!sW,7O2f!#KI,Q=n!$2|+!sS%<!$3:1!s<%!%-2$Q!$45-?!&Gt&H!#`B$;KfJO2Q;M!sY&A!so3!#I5&AO2fN!$+t';NQ29f!-4;%?fO!$-y&?f!vS1!sN$Q23fAf?!#Vt-!s$%!t2%!s+YS?g!sMD!$54H!$pd,36!s+$7!s+$8!s+$9!#x:$!s+$!+'uAZ!+'u1XfU!y$$!v`&GO2fAfGfNfU!$pf<ZO1fHfOfV!$pj%=fTf<f[fffnp+01ep+03Rp+03Sp+05Rp+05Tp+05UOPS?!-Gm%!s+$!#W#^!$5b/i3:3H1!#gE$:i3;3H15!s3$;i3<2r2!s2$<i3=2q!s2%=i3>3H18!s3$>i3?3H17!s3$?i3@3H16!s3$@!sk'A3H14!s3$Ai3B2r1!s2$Bi3C2q!s2%Ci3D3H13!s3$Di3E3H1!t:%Ei3F3H1!sM%F!tr'G2H9!s2$!-Bx$!$7or:Q!#elC1!%IkVn!%IkB?i!+$R8O2S?jeQ!s&'79Q>gQ>iQ>kQ>vQ!#am&!#[c$o!'~h%9Bg03fMS?k!#us&BO2S?lQ>V!%Wo~!%Woc!#<n9!+0WC!#;t$~Q>!&aB%!&iOR9!#59&9!$%o$!&iC~!&iCb!z]>?i!$lj$?m!'la-O2S?neQ!s&'!yW,lQ>u!yW+Q3JQ3H!'l5$Q9dg03gnS?!-P]&9dO2S?p!#gB~!#gB~!#gB+!'=X'!#gBF4S!#g=~!#g=Pq!}o~!}o|!#G_@VQ!$p'-!~AG;_Q:n!~A%;W!~AQ1KQ;`!#@>%0!%{Y$?r!%FQ$?s!#@q+s!'[t$;a!~^12sp!~_~!~_pkO2S?t!'dk-O2S?ueQ!s&'!~_,mQ>t!~_4_!~_%Q?oQ?pQ!z6~!z6~!z6F!yg&!&jb'^O2O3S?v!#NwNv!zLe?r!tI$S?w!zB,w!zB~!zB~!u2$t!''k-O2S?xeQ!s&'!z7,nQ>s!z7,>zQ>}Q4g!#zF'>~Q?0Q?1Q?2Q?3Q?5Q?6Q?7Q?8Q?9Q?:Q?;Q?<Q!#s+1>;Q>=Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ!$i91?>Q?@Q?AQ?BQ?CQ?DQ?EQ?FQ?GQ!#pUfQ?IQ?JQ?KQ!#om~!#omE!']'4N!#ov6V!#md/Q!#mX/!#j}D!#i[D!#hZD!#g5D!#eg~!#eg0:w!#eg$!#eN6!#YUvpB0136!s+$7!s+$!%Hh$!#Y2u?aQ?bQ?cQ!#Wi34aO2Q!#WX,!#T,~!#T,LQ!#RRxpB213!ws$3;!s+$!t-$3=!s+$>!s+$?!s+$@!sJ-A!s+$B!s+$C!s+$D!s+$E!s+$F!sz-!#QM~!#QM9?i!'4$8O2S?yeQ!s&'!#6~+oQ>r!#PI3!$V$$9BQ?kQ!#P9~!#P9~Q!':WB!$US$!#P-'S?z!#=HI;TQ1KQ>aQ8vO2S?{!#P+~!#P+u?m!$B9%!#Oy'|eQ!s&'!y/,pQ>q!#D@3Y!#D@~!#D@~!#D@`X!#D@$}!#D@N}!#D@hXO2S?~!#D@+~!#D@~!#D@~!#D@$X!#D@-@0eQ!s&';u!z7%!&rF2g03iOS@1!sy&?i!$Ak%>jQ>wO3S@2O3S@3eQ@3Q4uQ5\!$A`$@4Q@2O2Q1TQ@4g03j[S@5Q1\g03khS@6Q7[Q5kQ3yQ!,T'$!s/%!s85!s/0{Q2>!$I8/@!#`u$?Q<VO1Q98Q<V!+`8,@8!sD6i!$22$!s<2l!s<8s!s<1!sv8{!$1i$!s<&!&ak0S@9g03mBS@:Q1yQ<XQ=0Q2}Q!#c7Ro!#c74O2Q>dO5O7Q!wG%;dQ@;g03nTp,2fxQ1\Q!w'%@7Q@9!tI&>dp+053!tKP50!tK5S@<Q7>!#d]$Q1y!,Se$51Q1|g03oeQ7_Q6dO1S@=Q3y!vD$F!$c`%!s4+!$F:&!s9'k!sB,3}!sP/3~!s4/40!s4,_!+&c'!s9+{!s/'^!s/&<N!s8'}!sk,7H!sX,i!s=-J!t8/7K!s40L!s40M!s40N!s4,r!tF'P!s/'Q!sA'p!s/'`!sA'R!s/'S!s/'T!s|-W!s|+<O!s='s!sF-Z!tR0[!s40\!wz%!zP$3!s$aS@>Q3yg0414S@?g042@!&2N%3~!,G?+Q3{Q@?O1O3S@@Q2SQ7h!t_&yQ!&9P'!&9?'!&9-'<!w\%!&97,2T!&3N%<ZO1O1S@A!&km%!sJ/!#QR%!sB8X!s=83}!s=9~!s=840!s=9!tA942!s=93!s=85n!s=87G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9!yU97Y!s=9Z!s=9[!s=9\!s=%!&AG+!s$cQ3yQ=5Q=7!s/&7y!s/'w!sA'>!s/'BQ3{Q=5!}Y%B!sh/!$_4$=5O2S@CQ!&=n$!sj%7yO!~8%CO1O3Q@B!sU&>gQ<VO2S@DQ5u!s4%Q>pQ7{!uk%!s=0n!#3'-!sB2mQ7s!s=6lQ7l!s=6kQ7i!s=6j!#441D!#5J19S@EQ;!#Gn&4uQ5rg043LS@FQ5\!'2&$2S@GQ5uQ!s9,Q!s[$O4S@!'l5%@Gg044[!#<G+5k!#<J%!#=s4@<!#=5%S@IQ!'36&8Q@HO3dQ5lg045bS@JQ16!,_7$6f1!+BL%TQ16f2O1f1f0!'7_'>Wf3f2O2!s/%!+zt$@K!#Uv%!sI+2f1!sI%!$aH$!sc%6f3O1!sA$!$/o&@LQ@K!sB&4O1!t$$!sB&g046!0[J&3f0n20!$er&12!s-%0i3H2b!$2p$Hi3I2b!$33$IpB012kS@MQ!uM4@LpB113H!s+$IpB1!sO$Nf0Q1<Q1{Q5yQ1yO1S@O!+n%&y!w8%!uM$!sK%!uO$Q1<Q@OO2O3d!+fS$30!4jJ&f2Q9?Q@4Q@2!s+$!#F+&!#~c$4!$eQV1O!#~cA@Pf0O3i3J1l!uz$Jf1Q@5!y67IO7f0O6ON!,jY,Jg046dS@QQ@Pg047oQ@EO1S@R!xf%JQ16Q15O1S@SQ!%7f%499S@Tf0g04:Fg04;TQ<Xg04<bO2Q@RO2!-9k%S@!'JY$=Q5w!y+%S@V!'5P$56!yU%!#\%,z!tZ%=kS@W!$k,$52Q@PQ@EO4!,p_95!2SA%5!2SA10!',u%!uH$?5!uH&XO2O1g04@=S@YQ@P!s_$g04AJ!sG&ZO!/0E$O4!$3t&!,m0$!vL/Q@Q!x;&5!x;W2!x;D[Q!wA,@SQ!va+!vX+7!vX8Q!vS+3Q@[!vS@!/3&%53!vS:[Q!vI%Q@YQ@[!sy&!v:9!,uTN57!tF&5!,uT$@\!,qS-e!,qS%S@]!,u>V56!,u>&5!$b$%!,u>>58!,u>`55O!,u>;56!,u>6!w|&!s$-!v_$!-Au1!yw17!ywW4!ywD^!ywC9!ywB5Q@^!yw5!x=-!y`+^!y`/^!sb&!y`3!uj08!ujW5!ujD_Q@Rf1!uj55w!#:f$!up&:!upB6Q@_!|i@!2\=%5!2\=3!v/&_!v//_!sy&!v/1!|aP;!t>&9!|J&`Q!|MZ:!|M+8!|MF<!|Mb9!|M>:!|M8;!|MF!y[+:!y[W7!y[BQ@Rf3!yX86!yX-=!yXB9!tq&;!tqW8!{NDa!}N6`!zE+4!zE'a!zE/a!tf%!zE4!u^47!u^->!u^B:!u^&<!u^W9!u^Db!}<@<!{|&:!}<1!'H,&@b!uu/b!sP%!uu0!}:P!0{|%5!0{|$S@c!}:[>!}:+<!}:F@!}:b!0{H=5!0{H75!0{HF!yI29!yI-@!yIB=!yI&?!yIW<!yIDd!|%6c!y2+8!y2'd!y2/d!tf%!y22!u&->!u&&@!u&W=!u&De!{M@!2c,%5!2c,1!'Oe&@e!uA/e!sP%!uA-!{KP!0yC%5!0yC$S@f!{K[B!{K+@!{KFD!{Kb!0xg=5!0xg75!0xgF!xm+@!xm&B!xmW?!#9gC!zn4f!xS+<!xS&!tN%C!tNW@!z=Dg!yW/!wz$A!yW1!yB9!2eu%5!2eu$S@h!u++=Q5y!#kW%ig04BSS@j!sP%6Eg04C[S@kQ3~!y/$S@l!t8+S@m!%H;+!v//!t%2!v/+D!v/WA!v/DnQ@=!v/+n!u0%@@!v/D!/2[%5!/2[1>Q@iQ!uw%CQ6EQ!ug-!zQ%ef0O1Q@mQ@MQ!#WN&6eQ@i!#WF%6d!#WF16e!#WF+i!#WF/!#79%!-_j$6dQ1zg04DX!s4%O2dO3Q@iO3Q9?Q1=Q@i!sS$!uD9!0zc%5!0zc1@f0!uC&E!uC2i3K1bpB013K!#OP%O6!t';F!t'&D!t'1?!un$!t+$D!vI3!vw%!#44P!s'$!~N$DO<g04E;!seC!yF%!07_7!v3$!s|,Q1LQ4bf0!$%H~!$%Hc!$%1@QQ8p!&L>+!$$9E!zB$;SQ;!%6,$!$/%~!$/%V!y6TG!z'&F!z'+!#:R$E!#:R%!za&!2ZnC5GO8g04Fc!yuT!3#1+!3MX+p+05HQ4bQ@l!yu~!yuI=~Q!&Q>041O!&Cm~!&CmL9?Q21Q3~Q2!%oT%Q4b!,Uj'S@o!%e2%!#gM$p!%sr~!%srW>RQ>S!&OR-44O!&B5~!&B5]Q1KQ>Y!vn$S@qeQ2}Q1@Q@lO2S@rg04HC!#=c+sO6!w`/g04IYS@t!3fsF!{c%O8S@u!x9-!%V%$kg04JhQ!'io$1UQ2bQ23!sa%O2!#qZ$5s!sE+!#>H$L!s>4!2>-1!sC3W!sC?!1}$/!sC3!1qS/!sC3!1fb/!sC3!1dS+0!#sU$5s!#sU0S@vO3!%eQ$g04L=!uR&Q@v!s;%!#9u~!#9uc;R!%zQET!#9@~!#9@XQ1K!w-$4bO2S@weQ@we!w/~!w/e?z!w/E?{!w/~!w/]Q>Y!&,'&3LO2O2S@xeQ@xeO7O5Q@tQ!~m%9BO3eQ@rQ@s!+;X~!wRG!&M=<!%j1[8sQ!'8C/!#C>?!+_e18oO3S@y!$Vp+!$V[J!&M8,9aQ1Kf1!%n{$!#Rn%1!$T[6Mf0Q4oQ31Q30p+01e!,c5/!#D%~!#D%@E!5jbB!#Cp%H!#Cp&O8g04MQS@z!#XlL!/K4%5!/K4%!#XiYL!#Xi'J!#XiEN!#Xia!/JU=5!/JU75!/JUAfDQ@z!vID!342%5!3421E!#xP+!vZXK!vZ+I!vZF!34-J!5n<-!/TF%!vg5!33q9G!w'%!vg7LfE!vg7!zH&I!zH'S@{Q;z!vg;!1F,%5!1F,1DQ6eQ@{!vh]JQ@{!vi&H!#CB%|O<S@!+=;$!#L`@Q@{O8S@~!w<9!1FV'SA0Q28Q!5s-&!un&O!un'!5s<6!wl;SA1!wo3DO3SA2!wr9!1Fw+SA3!wu0!ur%O4SA!wx0SA5!w{&KfDO2SA6O2SA7O2SA8O2SA9O2SA:O2f4Q;zQ@}QA:g04!3P~D!w95@|Q@|f2Q1!#QcSK!sj$f!/#2%!%aM$1Mf1O!+^-%!s2%Q!6+}$Q1XQ1Mf2O!/2<&!v?,f3!{0,!sL%4O!-zC&!5td1!6$s;3HO6SA;!u01Q1i!xO$f5O;!5/]I!uS+Qp+05PQ1k!6-N$l!s,%m!s,%nf6!5/c$!u8%Q!6-K$!5gp-!s?%o!6-S$!5bm69O!5g60!5Y70p+05T!tr'f:O8!4aI$p+05!#I7+!u2&1SQ1nf;O1O6!4WZ-<!u,%!s,$m!s,%nf<!42#$!+Lg/5WQ6H!,uf%8Q93Q!#d:%Mf=!%@O%!3+,$!5zF%!x'3?!x'3@!x''!#{^']!#dDRf!#dABQ@>fVO3!#j0+\!t9&^!t9TB!#j,H!|%Q^!#3b%]!#Zf,fC!#8p'TQ1CQ6gfD!#5?$A<QA<O3i3L4HDI1pB113Li3M4Hinv!s4$Mi3N2HR!s2$NpB112!s+%Ki3O3Ll!$nR$Oi3P4C180!s4$Pi3Q2HC!s2$Qi3R2Zs!s2$Ri3S3Hsc!s3$Si3T4Elb!sA%Ti3U3Eh!s3%Ui3V3Ew!s3%Vi3W3HRZ!s3$Wi3X2HB!s2$Xi3Y2P3!s2$Yi3Z2P!sJ%Zi3[2P!$@G$[i3\3Hlk!s3$\i3]3HDI!s3$]p!#8<$Ug04OHSA!x%$!s%A!sJ%A=Q!sSG!s%;!se%!s%/!sA2!s2+!sn@g04P\SA>Q1?QA!|'$!s-9g04Qn!sY$!y\P7Pp+07Og04SLSA?frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<!6;Q$f8f7!$DQ+f1f0Os!#8=0QA?fs!ti~!tiLOsO1SA@!#9q$A@!#9m/QA?ft!tu~!tuLOs!#6A5QA?fu!tn~!tnL!tl%!#7r,QA?fv!tj~!tjL!th%!#>P5!#>187TQA?fw!u2~!u2LOs!#?bS7Vp+07UQ1kQA?fx!u>~!u>LOsSA!4hg$Q!s-%m!s-&n!s-$!#AA,QA?fy!u'~!u'L!yI%!#Br5QA?fz!tr~!trL!tp%!#DK5QA?f{!tr~!trL!tp%!#E|>7Y!}0+A?f|!u,~!u,LOs!#GU,7Z!#GU7QA?f}!t}~!t}LOs!#I-1QA?f~!tj~!tjLOsSAB!~Q&B!~Q&B!~Q&B!#Je57\!#Je9QA?p+01@!uM~!uML!w5$!#LA,!tj&A!to~!toO!#>]:p!4zP'!tw~!twM!#>f6p!4zz'!tv~!tvP!#>r+!#Q?&7b!#P+R!uO&D!uT~!uTX!uR$!#S#Ap+02\!#S&,7a!u|&c!u|ZE!v%~!v%[!v#F!#TmT7c!#Tm$7b!#Tm,!u{&F!v$~!v$^Os!#V[&4u!#V[$!t~&G!u'~!u'a!u%'!$os$L!s+$M!s+$NpB012!s+%K!s8$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]i3^7ds_slid!s7$^i3_!s7$trm!s7$_i3`Bds_pending_buf_blk!sB$`i3a;ds_head!s;+ai3b;ds_prev!s;+bi3c=ds_window!s=+ci3d;ds_sel!s|,di3e=ds_high_water!s=$ei3f;ds_bi_va!t}'fi3g9!s;%buf!s9$gi3h9ds_insert!s9$hi3i:ds_matches!s:$ii3j=!u_$atic_len!s=$ji3k:ds_opt!s:+ki3l:ds_sym_en!tG%li3m;!s:&nex!t6%mi3n>ds_lit_bufsize!s>$ni3o8ds_depth!s8$oi3p!vX&p_ma!&_#$pi3q!s;+!tK'qi3r7!s;&!s7$ri3s!u~$l_coun!tH%si3t>!s;%max_cod!tH%ti3u=ds_d!s=1ui3v=ds_!sT2vi3w=!sl%tree_d!$tB$wi3x!s=/fc!s=$xi3y?ds_dyn_d!sV/yi3z!s?1!sX&zi3{!s?'l!sX/{i3|!s?1!sX&|i3}=ds_nice!x,%!s=$}i3~=ds_good!s=-~i40!w[$trategypB0140i418ds_leve!t<$41i42A!x}$x_lazy!sh,42i43C!sA&chain_leng!w{%43i44>!{@'!s>-4i45<ds_lookahea!y8$45i46>!z3'_sta!zK%46i47!ts&!s;,7i48B!sS+availabl!w\$48i49=!tE'!ty,9i4:?!sY+!t]-:i4;!xz%ock!tG-;i4<!|f$ash_shif!s=%<i4=<!s='mas!};$4=i4>!s<+bit!|C$4>i4?!s<+!{E'4?i4@8!}$%_!tQ%@i4A!zs&!v'%Ai4B7!u:&!s7$Bi4C>!~o,!sr+Ci4D9!s>+!s9$Di4E!s9$!tl,Ei4F!s9%!ti+Fi4G!s9%!sr+Gi4H!{L$ast_!$C&$B014Hi4I9ds_metho!tm%Ii4J:ds_gzinde!}D$4Ji4K9!s:$!u<+Ki4L7ds_wr!}B%4Li4M:!#5s+!s:$Mi4N>!#6/,ou!w-%Ni4OC!#6G1!ty+Oi4P>!sC1!s>$Pi4Q9!#4T%u!u_%Q!#Zh~!#ZhB!#d2-i4R1dn0114R0101s114Q14P14O14N14M14L14K14J14I14H14G14F14E14D14C14B14A14@14?14>14=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^p!$O{&Cp+05Ap+05@p+05?p+05;p+057p!,S<%4op+04np+04jp+04Ap+03df`fXfTfPf@f8f2ODO?Q;zQ@~QA9f0Q;zQA1QA8Q!#}='!#}&&g04U!#}H&O!w4%!$JQ%!'\3'xf5O!/oy$LQ2:f5O1O2SAC!$65~!$65A!%bL/3!-G@63}O2!s702XO2Q:UO3!%h1&!&Vm+AD!&Vk7!&Tj&!&U$'W!,h%0!&Uw1;U!-Bl/!,hTO!%U,@!&G/-tO2SAEQ;[O3Q!+wO/!&HV~1UQAEQ8g!'_=+!&E`95!&E`/!tYQ=K!,h^08H!%iZW!%h|&!%ha2KQ<n!/r}$!&?S,2!&?S&!$ko%8wf6!$%{%Lf!/fQ1!$:g9!%hD$!%gf%f0Q2qQ3!'Jg+fLfHp+03]p+049O!,{+$!$;&~!$;&?i4S5cst!,|s$4!s}%I!~D1!~5n!'<Mf!%mm2!}aB!&a$'W!/Yf-!}a-!&aq,Y!}Od@!-<]$!&Ria!/Z,AQ8!'iS$!/X8+!t6Z:|!,q30!uQF!'?F,O!,kLb!%s%5KQ29f0f1O2SAF!',u$!/Md$f3!'WI%Q;d!sM&3!}Y$!'VU;!%rh<!}P0!~W%3J!'-^$!#V|$2:fNO1fOfJp+03`p+04<O!uV%!$Y8~!$Y8U!}h+!v1%5Q2:!7>1$SAG!v9$e!~&|!$`}d9!$`}~!$`}J!v`+!$\I'!$``'!#5V~!#5VY!$`j5<!$`j~!$`j\!vv+@q!$Sb+!$e/-!,q5&f6!#Dp'!'?b$1KQ@of6!$FT'k!{%~!{%2!&$JA!'q+;a!#Du0!sM2X!sM-[!#ED5!&u0I:jO4f2Q:l!#:[$W!#:Ig?[!#:II!#EfE?[!#E[U!&dLf!-$}[?\Q8g!u$%!-&+'!s^G;Y!-0n'!&hI'!#<t[?]Q!/jm]?^Q!/irE!&#~;Z!+_BG!&i:~lQ;1!#IZ-!x;V!#BT%!wa':wO3SAH!x>NAH!&Sj'!zx+!&hY8!'siy!&5JAKQAF!-+z$KQ;gf1O2Q;eQ;f!-$R+>!-NB$!#Kr&8zQ>HO2!#LJ-=pO2f;!s8+1Lf:!/gS&JQ>If?O2Q!+Ue'=tfC!-,>,f;f<O2Q29f=!+Au$AIO!%~D&AIQ1h!t%%O!&dL_!#C@E!'r?A!&c_-`O!-L|1p,!&c@4`!-,l$Q2:fFO1fGfBfCflftp+01gp!-LC%3Yp+044p+05Xp+05Zp+05[O!1|H$!&7kd!#@+H!wP%AG!#;i'>Yf5O2O2!#<K'O=i4T3Ha2pB014Ti4U3Ha1!s3$Ui4V2Hc!s2$Vi4W2v0!s2$Wi4X2w!s2%Xi4Y2a!s2%YQ;zQA2QA7Q!,qR,fD!,qO$AJ!,qO9fD!,qL$AK!,qL$AL!sD262O2SAM!,qI$AN!sD36O2SAO!,qF$AP!sD39O2SAQ!,qC$AR!sD3=O2SAS!,q@$AT!sD3DO2SAU!,q=$AV!sD3GO2SAW!,q:$AX!sD3JO2SAY!,q7$AZ!sD3NO2SA[!,q4$A\!sD3RO2SA]!,q1$A^!sA0UO2SA_!,q'$A`O2SA!|f$bO2SAcO2SAdO2SAeO2SAfO2SAgO2SAhO2SAiO2!%5{%!%FT$K!1s#$1=!t-%f0!we-pB013KSAjp+01KQAJf<Q5xQ4uQ2>Q@TQ5xQ3yQ@S!1xa%<`!0oB$Ak!s=04R!s=&l!s=01OQ4IO!0pm$!s?3!5KZ$!s[$m!sB32y!sB+nQ3{Q@S!$z6-SAoO!y>$pO2O6!zH$LQAi!ui3z!ui2~!uc,qp+01GQAKf<Q5z!uc-zQ!t&'r!t&+NQAh!t&262!t&164!t&,sp+01CQAMf<Q62!t&,62!t&+t!t&+PQAg!t&36!t&27!t&,uf~QAOf<Q66!t#-6!t#+v!t#+RQAf!t#39!t#2;!t#,wfzQAQf<Q69!t#-9!t#+x!t#+TQAe!t#3=!t#2B!t#,yfvQASf<Q6=!t#-=!t#+z!t#+VQAd!t#3D!t#2E!t#,{frQAUf<Q6D!t#-D!t#+|!t#+XQAc!t#3G!t#2H!t#,}fnQAWf<Q6G!t#-G!t#+~!t#+ZQAb!t#3J!t#2M!t#+B0fjQAYf<Q6J!t#-J!t#'B1!t#+\QAa!t#3N!t#2P!t#,2ffQA[f<Q6N!t#-N!t#+3!t#+^QA`!t#3R!t#2T!t#,4fbQA]f<Q6R!t#-R!t#+5!t#$!sv2U!sv2V!sv,6faQA_f<Q6U!sv-U!sv+7O2O6O!,};5O4QA2e!u9$5QA6Q6zQA3Q!+'`$!#6O-F!#9v$B8!#57,SB9!sJ3zO2SB:!#9y$B;!sD26!tY$<!#9y$B=!sD36O2SB>!#9y$B?!sD39O2SB@!#9y$BA!sD3=O2SBB!#9y$BC!sD3DO2SBD!#9y$BE!sD3GO2SBF!#9y$BG!sD3JO2SBH!#9y$BI!sD3NO2SBJ!#9y$BK!sD3RO2SBL!#9y$BM!sA0UO2SBN!#9y$BOO2SBPO2SBQO2SB!s]$SO2SBTO2SB!sQ$VO2SBWO2SBXO2SBYO2SB!#;W0FQAkO2SB[Q5y!&9H+SB\O3SB]!sQ3lO2SB^!sQ$\O1SB_O3SB`!sI0nO2SBa!sI$gO1SBbO3SBcO2SBdO2SBeO2!sU0mO2SBfQ5y!$vW+O1SBgO3SBhQ;zQBZQB!z$$B9QBY!{C0M!#<5$!#;q$MQB8f>Q5xQ!#9}+B;QBX!sY3zO2Q!#9g$IQB:f>Q5zQ!#9T+B=QBW!sY262O2Q!#9>$EQB<f>Q62Q!#9'+B?QBV!sY36O2QAup+01AQB>f>Q66Q!#8]+BAQBU!sY39O2QAwf|QB@f>Q69Q!#84+BCQBT!sV3=O2QAyfxQBBf>Q6=Q!#7c+BEQBS!sV3DO2QA{ftQBDf>Q6DQ!#7:+BGQBR!sV3GO2QA}fpQBFf>Q6GQ!#6i+BIQBQ!sV3JO2QB0flQBHf>Q6JQ!#6@+BKQBP!sV3NO2QB2fhQBJf>Q6NQ!#5o+BMQBO!sV3RO2QB4fdQBLf>Q6RQ!#5F5!1J'%B6fcQBNf>Q6UQ!#4u?;zQB]QBdg04VFSBiQ1=Q!{s%!%Un'M!%UnVJ!%UnBBjg04VdSBkQ@>!};$O2O1QB\fBQAk!/x^%=QB\O2SBlO6QB!/hN$=QB\Q!#7v,B\!#7v&QBlQ5wfG!ss$f0O6i4Z1ApB214Z!u^$`QBcQ!uY&^!uY&BjQ!tP&l!tP'_fBQAl!tP,_O2SBmO6QB!#:J&B_!tP0_!tP,m!tP&l!tP%!tK&!tB&a!tB4n!tB'bfBQAn!tB,bO2SBnO6QB!#>i&Bb!tB0b!tB,n!tB&n!tB/!xM&!tH&f!tH4m!tH'gfBQAm!tH,g!yj$B!#E8'y!%/a+O1SBo!tT/!sC+L!&Lj$!t`&!sp&oO2!th&m!th1QA4ei4[3_H!#N{$[i4\2_H!s2$\Q!#N~0!#HQ%Z!#HL$BpO2SBq!#=s'!s6%rO3!sY6h!sY&sO2SBt!sY,!s6$u!%ZU'Br!uH0!sL$L!t#$!uF3rO2QBqf<QBp!#>l+Bp!#>l%!}A-Bu!sy8s!sy5uO2QBtf<QBs!sy-s!sy-O4QA6e!}m3i4]4HAF1!vp$]i4^4HAF!#{W$^pB213Li4_4HDI!s:%_i4`3Hms!s3$`!sG$0i4a4__rc!s:$a!wB$`!tk$M!+&P$n211100001012!s/$0!'DX$0i4b3Hfr!sY$b!sSC!s+$N!sLG24!sL'0!sL-125000i4c1e!tx$ci4d5Hacc!uC%di4e4Hac!u=%ei4f4Hsok!s4$fi4g3Hfb!s3$gi4h3Hv!s3%hi4i5Hpin!sk%ii4j4Hsc!vm%ji4k4Hsc!vY%!'uy$Nf0O1n200213K!tj%2!ts$!s'$i4l2b!sU%l!v{$K!s[$K!s[$1!sZ$12z!sZ%14c1112k!sN'212z!%mkD!18P:Q5kO2SBvQ6^Q!17QxBvp!17C$!17$=!16I4Bv!1=a%!15f&!15Z@!$G+$O!&>v$!1<$,_O!1#[K!v?;2CO2SBw!v?~w!v?Xw!v?P!+BB[!#gp?9^!#o_O!0,N-!0+-SKQ1Y!1$#,Y!1$#@Q!1#z'a!1#z&Z!1#z,4m3LhipB014m!}P@!}J4J!}Jm!%?=+4!57V%4!57V84!57V`4!57V'4!57VB4!57Vd4!57V@4[O!133<!57V74!57VCe!w>$Pi4n2Q!#g1$ni4o3Q25!s3$o!#93'0!#8e+!|w%p!#:-%p3Q24!sS$p!#:[Dq3Q23!sS$q!sSEr3Q2!tb%r!sSEs3Q2!#i5$s!sSEt3Q2!#A5$t!sSEu3Q19!sS$u!#;k6!sS1v3Q18!sS$v!t$Ew3Q27!sS$w!sSEx2Q!tT%x!tTEy2Q!tS%y!sR?!#?p$z3A!2qz$4zi4{3Wao!s3${i4|4Wlb!#=<$|i4}3Ww!s3%}i4~3US8!s3$~i503L7!wn$50i513L8!tV$51!uJD523L!yR%52!uKD532L!uK$53!sRE43L16!sS$4!sSE53L4!t$%5!u%E63L4!uV%6!sSE73L9!tU%7!sSE83L8!tU%8!sSE93L3!w:%9!sSE:3L5!tU%:!sSE;3L6!wZ%;!ySD5<2G!tT%<i5=2G!}7$5=!s^+!#3;52122i5>3_H!s_%>i5?3SST!s3$?!wsE@3SPB!sS$@!sSEA3_H!tb%A!sSCpB014[!sLH\!tGEB3SSS!tG$B!sSEC3RTC!sS$C!w8C!#;`N2!3Q~%2!3Q~82!3Q~`2!3Q~'2!3Q~B2!3Q~d2!3Q~@2!3Q~=2!3Q~72[!#;`E!z]%D2A!|K%D!{>?!x9%E2A5!sR$E!sRC!zT2!sL>!zTmF2A!{t%F!sREG2A!tr%G!zRp>!zR&<!zR9;!zRX!6,U'=!zR+;!zR'!6,U:?!zRe;!zRA<!zR>=!zR8>!zRDi5H3HHIpB215Hi5I3Hfl!s3$Ii5J3HKF!s3$Ji5K3HIN!x-$Ki5L4HOU!#6`$L!{&EM5H!$u_&5M!y?EN3H!#77%N!sSEO3HHD!sS$O!sSEP3HPV!sS$P!sSEQ2HW!sR$Q!sRER2H!#7C$R!sRES3Hsp!sS$S!{oC!sY$Qi5T4HGR!v^%Ti5U2MF!s2$U!t;EV3_H!#3r$V!sSEW3_H!#3s$W!sSEX3_H!#=l$X!sSC!y8EY3_H3!ss$Y!sSC!sL$>!sLG3R!srH!#=_~!#=_/!x@'5Yi5Z2MP!s2$Z!w0E[2M!ys%!tRH!v:-1!ul~!ulL!wT+!{T+1!{T?!%&_%!xNHV!sL=i5\3HS!yi%!%'&$W!syH!{2+!#QU6!ts+!%+6/i5]2P!}G%]!s8$\i5^3HRG!s9$^i5_4HSPL!s4$_i5`3HA!sT%!#ew$]i5a1X!s7$!$B1$ji5b2m!#<E$bi5c4regs!s4$co").
Qed.

Lemma fret_blkR_c6 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  flush <> 0 ->
  259 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof using All.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_2 ()) [] "#8vFp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Eg008MS1Ff2f1f0O<g009kS1G!s]:Q1EQ1Ff2O8g00;FS1H!sO%5flush!sI$f3O4g00<_S1I!sC%2spf6O3g00>9S1Jg00>TS1Kg00?0S1Lg00?NS1Mf4O1O2Q1KQ!s2%g00A1S1Ng00ANS1O!v`/Pg00AlS1Q!ti$O1O2S1RO2O2g00CLS1Sg00CeS1Tg00D?S1U!tq'Q1LO3S1VO1S1W!t:$OQ11!s%$;O1!t'%XQ1Mf6O1O2f6Q!vlH!v5&9f8f7O<Q!uZ$E9S1Yg00F@S1ZQ!u5&!s%21!s/-!s%5!sA+!uk&[O1S1\O1S1]!ty%!s$'S1^!s71!s;%_!tD:!s{%^O1S1`!s\5a!tz=!sT6bg00G[S1c!v8=O6S1d!v]1Q!xD$I3S1e!x/&!tC$!{~$fO2S1gf9f8O;!vh%JXS1h!wLM:f9g00L0S1if8!y]$MPS1j!s2&NnS1k!s2&PLS1lf8O1O?Q1JQ1TQ1UQ1Qf8O1Q!yq,3!sB+g00QjS1m!sG%m!sG-!s`%e!s?%!uJ'O3O2!zR&SMS1nQ1>!s%$nQ!}l$!uS%SgS1oQ1Zp,3RNGg00U5S!uP$fxf>g00V<S1qQ1<!w\1!yO>2!s+-1!vr&rO1S1sO1S1tO1S1u!x&%v!x=3!xE,wg00V_S1xO3S1yf<g00W;S1zO5Q!tk'1g00XUS1{f;O1f0Q1zO5O4!vJ$!|AN=f0g00Z;S1|f;O1!|K$Q!#4,B0O8S1}!sP$Ug00[aS1~!s1%\@S20Q1Zf?!#5#%5Q1Kg00]HS21!si&O!{>4[O1S22O1S23!uy+24O2S25f3O2S26!sl&eS27f4g00^BS28f3O1O2!s|$O2S29Q!tI%6f5f4f3O5!#7I$!#7O%2:!s/%i201vpB1120i211w!s1$1i221a!s1$2!uM$!#68,1O3S2;!zB%g00^bS2<g00_BS2=g00_`S2>!#54-2S2?g00`=S2@Q1Mf;O1Q1X!zF&`ZS2AO3Q1S!zr'Mf<O1Q1LO3!{y$a:S2B!tK,3f=O4!u>/g00bUS2Cf>f1!{D%!s$'i231MpB0123O2i241R!s3$4O2f0Q1YQ1ZQ1_Q1aQ1bQ!~n5gf;f:!~O$Q!~JO=f<Q1i!uZ%j!s,%k!s,%l!ye$!~61;!~6:Q1m!sB%!~17;!~17!tvS>f=Q1i!w1%j!s,%k!s,%lf<!tv4<!tv><!tv;<!tv5Q!#3z6Q!#3u,!~'+BQ1yf@Q!~?1Q1{f?!~:^Af0Q1|f?!~5+!}i&Q!}d$!|<&C!}_+!|0'!|'%!{~%!{y,!{i'Q2<Q2=Q2?Q!{E%?!{E+Q!{@4@!{@+Q!{;1A!{;1Q2CfB!{63!{1'!{+/!x`N@f?Q1if>!x`%!s,$k!s,%lf>!x`4?!x`>?!x`;?!x`7!s{-@!s{>@!s{;@!s{3!y[MFQ1yfD!y[6C!y[^E!y[%C!y[@G!y[bC!y[>D!y[;E!y[5F!y[G!we'B!we>C!we;C!we5!s]-D!s];D!s]1!xBMJQ1yfH!xB6G!xB^I!xB%G!xB@K!xBbG!xB>H!xB;I!xB5J!xBMmfF!wG;G!wG1g00cm!#;YCIfHf=!#Jn&e8S2D!sY/f!#>c%1pfHO8!sK%fIS2EQ1Z!sB%fH!wb$g00gYS2F!um%Jg00i6S2G!sM'p!sM,jES2H!tY+fI!zT$g00kRS2I!sz%g00l\S2J!zo%2IfIg00mjS2Kp,1pO1Q1gO3Q1=!w6'A!sr&0O1g00o=S2LQ1@O1S2MO3O1S2N!sP+fKf1O1Q!s?%!#Ad&51x!xZ$5!wK1!tK$!v,1J!v,+I!v,$Q!v$%!s=$fI!zd%2FfI!u{$Q!uv%J!sV&!sC%!uq-!uV,!sf$Q!ug-JQ!ub4!u;/L!u;4!u65!}6MOQ1yfM!}66L!}6^N!}6%L!}6@P!}6bL!}6>M!}6;N!}65O!}6F!xx2L!xx+K!xx/M!xx$L!xx+L!xx/M!sV$L!xx5M!xg+M!xx3M!xxAO!xxH!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!zdMSQ1yfQ!zd6P!zd^R!zd%P!zd@T!zdbP!zd>Q!zd;R!zd5S!zdG!xV$P!xV$O!xV+P!xV/Q!xV$P!xV5Q!xE+Q!xV3Q!xVAS!xVF!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!z,MWQ1yfU!z,6T!z,^V!z,%T!z,@X!z,bT!z,>U!z,;V!z,5W!z,GFfS!xA/U!xA$T!xA5U!x0+U!xA3U!xAAW!xAD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!ydM[Q1yfY!yd6X!yd^Z!yd%X!yd@\!ydbX!yd>Y!yd;Z!yd5[!ydG!x5$X!x5$W!x55Y!w|+Y!x53Y!x5A[!x5B!t61Z!s}+Z!t63Z!t6A\!t6>!yCM_Q1yf]!yC6\!yC^^!yC%\!yC@`!yCb\!yC>]!yC;^!yC5_!yCG!wx-\!wg+]!wx3]!wxA_!wx@!sh$^!sy3^!syA`!sy<!xqMcQ1yfa!xq6`!xq^b!xq%`!xq@d!xqb`!xq>a!xq;b!xq5c!xqGIf`!wc3a!wcAc!wc>!sf$b!sfAd!sf:!xIMgQ1yfe!xI6d!xI^f!xI%d!xI@h!xIbd!xI>e!xI;f!xI5g!xIId!wPAg!wP:fV!#drOgffQ1i!u6%j!s,%k!s,%lfe!#dr%g00o_S2OQ1Zfgg010hS2P!ti'OQ13O1g0126S2Qg012US2R!s8$34S2S!v?$iffO1O2g014LS2T!s:/O7!w:$!t'+5dS2U!t''PQ2Q!s%$R!#s7$VQ!sw&j!sc%Q!sr&j!sr970S2W!sr-!se+k!se1k!se-g018<S2X!sj'9MS2Y!sj%!v`&1SQ1l!sX$6!sV%:YS2Z!sV$!sH$!sD'4!sD%;hS2[!sA23!sA%=KS2\!wrMhfg!sg'<g01>gS2]!sK$!vk&!u~&!uF&!sQ'!#XdYlQ1yfj!}^6i!}^^k!}^%i!}^@m!}^bi!}^>j!}^;k!}^5l!}^G!z&$iQ!{v3!zs'!z/'ifh!z//!s5&!zn/jQ!{]0!{P-i!{P1i!s`6!{K:!s`0k!s`0X!s`&!{A7i!{A&Q!{<%j!zy+i!{<&Q2[!s<2!#9u$!{2Nkfj!sb'<Q!{,-!x'$!u[$!u$&!sL'!#Zq4!us$k!vU<j!vU1j!vU3k!vU<!s`0k!s`0X!s`&!vU7j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0!{>$!u[$!u$&!sL'!#\ZWpQ1yfn!~Z6m!~Z^o!~Z%m!~Z@q!~Zbm!~Z>n!~Z;o!~Z5p!~ZLm!z?<l!z?1l!z?3n!z?<m!z?1m!z?3n!z?9m!z?1n!z%+m!z?-!s<1!z?Tofn!sb'!z?0!w?$j!s,%!u$$!sL'5!}l7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0!yn$j!s,%!u$$!sL'!#_]UtQ1yfr!}06q!}0^s!}0%q!}0@u!}0bq!}0>r!}0;s!}05t!}0Lq!y[<p!y[1p!y[3r!y[9q!y[1r!yE+q!y[-!s<1!y[Tsfr!sb'!y[0!v]$j!s,%k!s,%!sL%!#`w0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50!xP$j!s,%k!s,%!sL%!#aaSxQ1yfv!{h6u!{h^w!{h%u!{h@y!{hbu!{h>v!{h;w!{h5x!{hG!xw$u!xw9t!xw1v!xa+u!xw-!s<1!xwTwfv!sb'!xw0!u{$j!s,%k!s,%!sL%!#bK-!te$w!tO+v!te-!s<1!teTxfw!sb'!te0!wF$j!s,%k!s,%!sL%!#bzQ|Q1yfz!z\6y!z\^{!z\%y!z\@}!z\by!z\>z!z\;{!z\5|!z\G!xO$y!x9+x!xO-z!s<+y!xOW{fz!sb'!xO0!uU$j!s,%k!s,%!sL%!#cQ+[f{!tJ+z!tJW|f{!sb'!tJ0!v]$j!s,%k!s,%!sL%!#czNp+01AQ1yf~!yt6}!yt]p+01@!yw%}!yw?p+01B!yzb}!yz>~!yz:!tn$!y}4!v+$!z$G[f}!xC+|!xCV!v=%~Q1l!v=&!xF-!uE$j!s,%k!s,%!sL%!#d]&!t5QA!t:$Q1lf~!t83!v;$j!s,%k!s,%!sL%5!yVPEQ1yp+01C!yY5!xM$!y\aD!y\$!so&!y_AF!y_a!t2&!yb;!uY$!ye>D!ye8E!yeG!x@Q!s~$BQ1l!xM$!v3&g01@@S2^!tt+J!sz&!s6+Q2Hg01A^S2_!t1@!t#&BO1O8!uN$!si%!#lY%!s3$Q!$Y%'EO2S2`Q1EO!#gQ2!us'!#xP=!zI,!tt+j!s0+k!s0+l!s0&!zURI!zU&G!zU9F!zUaH!zU+F!zUCJ!zUeF!zUAG!zU>H!zU8I!zUC!sT%f0Q!yi%E!yi2F!yi'Q!ydIE!yd'G!sd%!yd-FQ!yW=H!$#%B!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#zY>!{71G!{7+G!{7+G!{7+G!{7TM!{7&K!{79J!{7aL!{7+J!{7CN!{7eJ!{7AK!{7>L!{78M!{7K!yH,I!yHRI!yH'K!u8%!yH-J!yH>L!$${B!tNKJ!tN'L!vA%!tN-K!tN>M!#|k<!zn1K!zn+K!zn+K!zn+K!znTQ!zn&O!zn9N!znaP!zn+N!znCR!zneN!znAO!zn>P!zn8Q!#7#L!y6KL!y6'Np+01M!y6/N!y6>P!$&{A!x1%!sf=Q!$&{:!yt1O!yt+O!yt+O!yt+O!ytTU!yt&S!yt9R!ytaT!yt+R!ytCV!yteR!ytAS!yt>T!yt8U!ytM!xN$Q!xN>T!xNIR!xN+R!xN+R!xN+RO1O5g01C7!wMC!%+_'ra!wZ/,2HH!wN&JQ1KQ1E!sD$O2Q1K!s0$g01DYS2aQ1P!%'A,!s%+!%%`$2bO1S2c!s2%dO1S2eO2S2fO2S2gO2S2h!t0-Lp,1SO2S2iQ1KQ27p,1S!$xs6!$|F14O1S2jO1S2kO1S2l!$|232mO2S2nQ!tE%oO2S2p!tE%g00D]S2qQ1L!#}r'!uX$Q27!#~',RO2!sc$O2S2r!u#/!#rs'!s[,U!s[7s!s[1W!s[3!#iW'N!vl$!$c='2S2t!sm-u!sm1K!sm3!$2g,!s[,v!s[1Y!s[3!s7&!w/3!x$%wO1S2xO1S2y!vk$!s},z!s}/g01E6S2!#Yo$!t'/!s8'!s3$8g01FBS2|Q1Ug01FbQ1l!u`'!ub$}O1S2~g01HC!sA/S30O2S31O2S3!tO+33!tL/IfS34!tL,2qQ27Q!s8+!#mI$g01K1!tA235O2S36!s{+7O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>!#7N%hQ3>!#6?OZ!#6?%X!#6?8W!#6?`Y!#6?'W!#6?B[!#6?dW!#6?@X!#6?=Y!#6?7Z!#TeF!w9%JQ2pQ3=!wBP^!wB&\!wB9[!wBa]!wB+[!wBC_!wBe[!wBA\!wB>]!wB8^!wBG!w9%JQ2rQ3<!wBPb!wB&`!wB9_!wBaa!wB+_!wBCc!wBe_!wBA`!wB>a!wB8b!wBG!w9%JQ2sQ3;!wBPf!wB&d!wB9c!wBae!wB+c!wBCg!wBec!wBAd!wB>e!wB8f!wBG!w9%JQ2uQ3:!wBPj!wB&h!wB9g!wBai!wB+g!wBCk!wBeg!wBAh!wB>i!wB8j!wBG!w9%JQ2vQ39!wBPn!wB&l!wB9k!wBam!wB+k!wBCo!wBek!wBAl!wB>m!wB8n!wBG!w9%JQ2zQ38!wBO22!wB%20!wB9o!wB`21!wB+o!wBB23!wBeo!wB@20!wB=21!wB722!wBG!w9%JQ33Q37!wBP6!wB&4!wB823!wBa5!wB'23!wBC7!wBd23!wBA4!wB>5!wB86!wBF!w9$g01LPp!#S>cKQ1LQ1F!#L|$1FQ1EO2O2g01Mk!t'i!sN'O2S3?Q1K!%J[+O!#Ru$3@O2S3A!tC$OJ!tC]A!tC'g01PgS3BQ2`!#U`+Q!#U[-2kO1S3CO1S3DO2S3EO2S3F!tP$RA!tPU!#UT1!%RG,S3G!tl0g01SdS3H!#v&'3GO2S3I!s-&J!|_$Hp,1Sg01U<S3KO2S3L!s=%!#UC0S3M!s='!#T}-S3N!s='!#T_&2tO2S3O!s='!#T/-S3P!s='!#Si%g01VFS3QO2S3R!s?$!#R}'!#R;$SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3Y!#Q/$3JQ3Y!~sP>!~s&<!~s9!%UKX!wD%+02=!~s+!%ULE!s\$f0O8S3Z!#3?8?!#3?d;!#3?@<!#3?==!#3?7>!#3?F!w]%JQ3LQ3X!wfPB!wf&@!wf9?!wfaA!wf+!%N}'!wB;C!wBe?!wBA@!wB>A!wB8!%O4F!w9&JQ3MQ3W!wBPF!wB&D!wB9C!wBaE!wB+C!wBCG!wBeC!wBAD!wB>E!wB8!%LsF!w9&JQ3NQ3V!wBPJ!wB&H!wB9G!wBaI!wB+G!wBCK!wBeG!wBAH!wB>I!wB8!%KsF!w9&JQ3OQ3U!wBPN!wB&L!wB9K!wBaM!wB+K!wBCO!wBeK!wBAL!wB>M!wB8N!wBG!w9%JQ3PQ3T!wBPR!wB&P!wB9O!wBaQ!wB+O!wBCS!wBeO!wBAP!wB>Q!wB8R!wBG!w9%JQ3RQ3S!wBPV!wB&T!wB9S!wBaU!wB+S!wBCW!wBeS!wBAT!wB>U!wB8V!wBGRQ3S!wo$!#CmB!t6%!%Wu$1WTS3[!t2$O!%W`$1Y2S3\!v'&!%>o$3K!w;%!s=,!#He/!sB4U!sB>!#Ho,!sB4!#Ht,!sB4!#ud&3!%GW%1U!s%$K!#Hz+f1O2S3]!#u8$f2!s5%^Q32O2S3_Q2qQ1Lf!s3$`g01ZFS3a!t,&[f4f3!w?'S3b!wH/i264len'!xg$6i272P!s2%!%#S%[YS3c!tu,!$CU&FO2S3dQ21!w9%O2S3e!u/$g01]0S3f!w9,!uA,!#un'!u2%g!s:$^Q36O2S3hQ!tg1!t_%!tY/^SS3i!we53!vi$i!w&5!s?1!#La-3!vL%Q!#w+$j!sK&W!#w_,35O3!tV%!zW1!s$/!~^P[!~^&Y!~^9X!~^aZ!~^+X!~^C\!~^eX!~^AY!~^>Z!~^8!%DlF!}|%!tI$!|H-Y!}w9Y!}w>Y!}w>Y!}w>Y!}w>Y!}w;3]Q3_Q3`Q!}C+^!}C1k!{Z>Q!}0+YQ3dQ!|p&Q!|k%Y!|k/3gQ3hQ!ssBi!v853!s?0!|J9Y!|J3!|?+Z!|?T!vQ-Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$1l!x$HZ!x$5Z!x$6l!x$EZ!x$;Z!x$;Z!x$<[!x$P!#5?O_!#5?%]!#5?8\!#5?`^!#5?'\!#5?B`!#5?d\!#5?@]!#5?=^!#5?7!%LhF!zY+\!|09]!|0>]!|0>]!|0>]!|0>]!|0Mb!|01m!|0H]!|05]!|06m!|0E]!|0;]!|0;]!|0<^!|0R!vO-^!wg>^!wg>^!wg>^!wg>^!wgMc!wg1n!wgH^!wg5^!wg6n!wgE^!wg;^!wg;^!wg<_!wgN!#4oOc!#4o%a!#4o8`!#4o`b!#4o'`!#4oBd!#4od`!#4o@a!#4o=b!#4o7c!#4oN`!{o>a!{o>a!{o>a!{o>a!{oMf!{o1o!{oHa!{o5a!{o6o!{oEa!{o;a!{o;a!{o<b!{oP!vM-b!wI>b!wI>b!wI>b!wIMg!wI1p!wIHb!wI5b!wI6p!wIEb!wI;b!wI;b!wI<c!wIL!#48Og!#48%e!#488d!#48`f!#48'd!#48Bh!#48dd!#48@e!#48=f!#487g!#48Nd!{Q>e!{Q>e!{Q>e!{QMj!{Q1q!{QHe!{Q5e!{Q6q!{QEe!{Q;e!{Q;e!{Q<f!{QN!vK-f!w'>f!w'>f!w'Mk!w'1r!w'Hf!w'5f!w'6r!w'Ef!w';f!w';f!w'<g!w'J!#3TOk!#3T%i!#3T8h!#3T`j!#3T'h!#3TBl!#3Tdh!#3T@i!#3T=j!#3T7k!#3TNh!{3>i!{3>i!{3Mn!{31s!{3Hi!{35i!{36s!{3Ei!{3;i!{3;i!{3<j!{3L!vI-j!ve>j!veMo!ve1t!veHj!ve5j!ve6t!veEj!ve;j!ve;j!ve<k!veH!~pPo!~p&m!~p9l!~pan!~p+l!~pB30!~pel!~pAm!~p>n!~p8o!~pOl!zm>m!zmL32!zm1u!zmHm!zm5m!zm6u!zmEm!zm;m!zm;m!zm<n!zmJ!vG-n!vGM3!vG1v!vGHn!vG5n!vG6v!vGEn!vG;n!vG;n!vG<o!vGF!~4O33!~4%31!~4830!~4`32!~4'30!~4C4!~4d30!~4@31!~4=32!~4733!~4N30!zOM6!zO1w!zOG31!zO4!uH%!zO2w!zOD31!zO:31!zO:31!zO;32!zOFg01_n!#4c&g01aOg01aj!s8'!~7$g01cC!s83dX!s\-ecg01g@S3xg01g`S3yg01hjg01j4Q1<g01jZO2O1g01knS3zQ3yO1O3!vN$g01lN!t%%1g01mn!s2&!tn%fIO3!ud%!zL+2g01oMS3{!&&R&!s%/VO1S3|O1S3}O1S3~O1S40O1S41O1S42g020dS43O5!sv-Q43Q!sA$2;S44!%MK'!sF'3Q3{Q42Q!s\13!s\%Q44O!%-DO38!~4&6!~495!~4a7!~4+5!~4C9!~4e5!~4A6!~4>7!~488!~4F!u7+5!w_86!w_-!wo%!'2w5!tP&!xV08Q27Q25Q1OQ1;O1S45O2S46Q42!$X4'5!sW;2yO1O2S47Q42!%+f4t!$V0%2S48!sj=1:O1S49O2S4:Q42!%-Q6!s%a2d!%,m0!$Wl%4;!s=7!sK3<!u/>!%'8'jO1S4=!sY'>O2S4?!v081Q!'%U+O2S4@!t+F1\O1S4AO1S4B!t/%CO2S4D!}r%3NS4EQ4@g023lS4F!%1v$2S4G!t%G4O1S4HO1S4IO1S4J!sa%K!u28!'/Y1s!vL42S4L!tC=!u3$2S4M!zc$EQ4LQ!t|-N!t|>9O1S4OO2S4P!y6&2bO1S4Q!sZ>8O1S4RO2S4S!yj-!%51$4T!tt>!w-$UO2S4V!tw$!t3?2Q4JO1S4WO1S4XO2S4Y!vX;!v[-!%5>$S4Z!v[/S4[O2S4\!~0/!wx8rO1S4!'9r%S4^O2S4_!tC%g024JS4`!tN14W!sP%aO2S4b!$ag%4TO2S4cO2S4d!tv4!s%C!|FAS4e!s,%fO2S4g!&250!s$'!#9/O=!#9/%;!#9/8:!#9/`<!#9/':!#9/B>!#9/d:!#9/@;!#9/=<!#9/7=!#9/N:Q!#7}>;Q!#7m$!#7R3;Q!#7?$!#5b3;Q!#5=$!#4u3;Q4D!s?$G!s?5K!s?$L!s?5!~w%N!s?5P!}?8;Q!~9%!~+4;Q!}q:;Q!}V%!|t1;Q!|O%!zj=!si-<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB;<!vB8<!vB@!~+PA!~+&?!~+9>!~+a@!~++>!~+CB!~+e>!~+A?!~+>!%p`73A!~+O>!zJ;?!zJ;?!zJ;?!zJ;?!zJ;?!zJ;?!zJ;?!zJ;?!zJ;?!zJ8?!zJB!sg-@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#;@!v#8@!v#>!}IP!%tD%3!%tD83B!}Ia!%tD'3B!}IC!%tDd3!%tD@3!%tD=3!%tD73E!}IOB!z/;C!z/;C!z/;C!z/;C!z/;C!z/;C!z/;C!z/;C!z/8C!z/@!se-D!ud;D!ud;D!ud;D!ud;D!ud;D!ud;D!ud;D!ud8D!ud<!|kP!%vZ%3!%vZ83F!|ka!%vZ'3F!|kC!%vZd3!%vZ@3!%vZ=3!%vZ73I!|kOF!yl;G!yl;G!yl;G!yl;G!yl;G!yl;G!yl;G!yl8G!yl>!sc-H!uI;H!uI;H!uI;H!uI;H!uI;H!uI;H!uI8H!uI:!|5P!%wX%3!%wX83J!|5a!%wX'3J!|5C!%wXd3!%wX@3!%wX=3!%wX73M!|5OJ!yQ;K!yQ;K!yQ;K!yQ;K!yQ;K!yQ;K!yQ8K!yQ<!sa-L!u-;L!u-;L!u-;L!u-;L!u-;L!u-8L!u-8!{WP!%xA%3!%xA83N!{Wa!%xA'3N!{WC!%xAd3!%xA@3!%xA=3!%xA73Q!{WON!y6;O!y6;O!y6;O!y6;O!y6;O!y68O!y6:!s_-P!tk;P!tk;P!tk;P!tk;P!tk8P!tk6!zyP!%yF%3!%yF83R!zya!%yF'3R!zyC!%yFd3!%yF@3!%yF=3!%yF73U!zyOR!xs;S!xs;S!xs;S!xs;S!xs8S!xs8!s]-T!tP;T!tP;T!tP;T!tP8T!tP4!zCPY!zC&W!zC9V!zCaX!zC+V!zCCZ!zCeV!zCAW!zC>X!zC8Y!zCOV!xX;W!xX;W!xX;W!xX8W!xX6!s[-X!t5;X!t5;X!t58X!t52!yeP]!ye&[!ye9Z!yea\!ye+Z!yeC^!yeeZ!yeA[!ye>\!ye8]!yeOZ!x=;[!x=;[!x=8[!x=4!sY-\!sr;\!sr8\!sr0!y/Pa!y/&_!y/9^!y/a`!y/+^!y/Cb!y/e^!y/A_!y/>`!y/8a!y/O^!wz;_!wz8_!wz2!sW-`!sW8`!sW-!xQPe!xQ&c!xQ9b!xQad!xQ+b!xQCf!xQeb!xQAc!xQ>d!xQ8e!xQOb!w_8c!w_-g024g!vR'g026!%b8T!vx%!%e#$O!'r=%g027\S4hp,1SQ!$'~$i!u_$g028<!sp&3HWF!y`%!+>r%!$$c'!+>u&4jO!'x^-2S4k!sR$!s8'!$%b84j!$%3+!$'b%mO1S4nO2O2g029Q!tO;3O!'t@-2Q2q!s5,!$'1&OO2S4o!sq&:f!sq8LQ30!se%30!s^'9O2S4pO2S4q!sa$<:!w0^Q2R!':P&g02=XS4rg02>CS4s!sA-!u8&L!uR'O2S4tg02>[S4u!{S&4sQ28Q2qg02?@S4vQ2RQ1Lg02?bS4w!zh$LO2S4x!';h'!vG'!sD&!t%,yO<g02@<S4zQ2}O1S4{!&;2&~O2S4|g02@aS4}Q4bQ!$-l$~!sG&4bO2S50!s4'cO2S51!s4'dO2!{o/S52g02AR!yr,53Q!&@8$1L!s7$!s1'iO2S5!|S0S55g02BCS56!$0F'57!vD'PO2S58!sd'T!v]+!t^%9!si'!~j&S5;!sQ&!s_%<g02BkS5=g02CGS5>!t0%f1O3pB0000i282Ha!}^$8S5?Q5<Q5=Q51!#3a,8S5@Q!tj%2eO2S5AQ!t_+2e!t_+2f!v1'S5B!s/'C!sw'!tG$2e!tG,!tA'D!sH&!sv&f!vv-!sF$E!tI&!zj$5F!tI,49!v&,p!tI,G!s/'H!tI049!tI5I!tI0!sk,!tI'J!tI&3DO2S5K!tI,3D!tI+3E!tI,L!s/'M!tI03D!tI5N!tI0!sk,!tI'O!ul'OO2S5P!ul-O!ul,o!tI,Q!s/'R!ul1O!tI5S!ul1o!tI3Tf1Q4wg02CkS5Ug02DQS5V!yi'O2Q58eS5WO1S5XQ5Qf4Q!s3%YQ5Lf7!s3&ZQ5Gf:!s3&[Q5Bf=!s3&\Q5:Q3zg02E2S5]O1g02E^S5^Q!s3&F>S5_Q1U!s3%\S5`!s3'G:S5ag02G^S5b!s;'HIS5cg02HhS5dQ5dg02IHS5eg02IhS5f!#8G$JSS5g!#3?'5hg02K6S5iQ!s<&!#37'5jO4g02K]S5kO7g02L=Q!t;&Q5!{d$lg02L_f0f2Q4wQ2<g02MQS5mO2S5n!#<_$g02N1f0f!vL$mO3dg02N]!tM%f1O3O4S5oi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q4tf0i2<7__arith!s<$<i2=8__sat106!s8$=i2>!s8'4!s8$>i2?!s8'2!s8$?i2@!s8'0!s8$@i2A7!s8$98!s7$Ai2B!s7&7!s7$B!s='C!s=&9!s7$C!se'D!sw'1!s8$D!t7'E!s>'3!s8$E!ta'F!s>'5!s8$F!u3'G!s>'!tE%Gi2H!s8'!th%Hi2I4cstr!s4$IO4Q4rQ4s!'MB+QQ42O1S5p!|7&!#<1&O!$@f$5qO2S5rQ!#9c3Q4v!#9E4yQ5pQ5q!#9N%5qO2O<Q4{Q4|Q4~Q52Q53Q55Q57Q5;Q5?Q5@Q5AQ5CQ5DQ5EQ5FQ5HQ5IQ5JQ5KQ5MQ5NQ5OQ5PQ5RQ5SQ5TQ!|T$Q!|M$Q!|F$Q!|?$Q!|8'!{~$Q!|-&Q!|%&Q!{|&Q5a!z],cQ!{h$Q5eQ!{^$Q5jQ!{I+!u2$4Q5kO7Q5lQ5o!v^$!x4%:!s+$;Q5rf!x~%<!wU%!ws%!x9%!s+$@!s+$A!s+$B!s2-C!sD-D!sV-E!sh-F!sz-G!s+$H!s+$IO4O@g02O<g02PIS5sg02PeS5t!|?$UO2S5uQ2Rg02QEQ3G!#Eh'!#@%0O6S5vg02R^S5!#>C$UQ1LQ1LO4S5xO4Q5sQ5u!xP+5vQ5xO4O2p+03d!+NG-p+03k!$Xe$1TQ1=g02S>S5yp+03lQ1qQ15Q4RQ1xO3S5zO2g02TES5{p,1S!'#b&!s_$Q!sZ15q!sZ&|O2Q5{!$Nv611Q4HO1S5}!#D['5~O2S60O1S6!t&>1!&&{$2O1S6!s'$3!t:%64!t:'Q4`Q60!#>t$65Q4fO!sN$6!sz@4]O1S67!sr&8!sr%4fO1S69!t[AsO1S6:!s_&;!ug04CO2S6<O1S6=!tLAIO1S6>!sk&?!u@/!vZ6!$Ry&O1S6@O2S6A!uc&B!uc$S6CO1S6D!t@@5}O1S6E!t@&F!uf&bO1S6G!tyA=O1S6H!s_&I!s_%6AO1S6J!s_@2kO1S6K!s_&L!y0?12Q4ZO1S6MO!$Lw+6N!x6%O!t4=4U!t+&P!t+:!s%$!s|1Q!s|%R!xSA!y4$S!t+&T!vL&`Q6<!w@&UO1S6V!#N=%!sg4P!s_&W!te&5O1S6X!+T#&!s$1!#TYO!$wW%3!$wW83!$wW`3!$wW'3!$wWB4!$wWd3!$wW@3!$wW=3!$wW73!$wWF!wu/nQ5z!wg$!#55:oQ5|O2Q!#4L6oQ64O2Q!#3k6oQ68O2Q!#3M6oQ6;O2Q!~{7oQ!~e$!}|7oQ!}f$!}^7oQ!}H$!}@7oQ!}&$!|M7oQ!|?$!{j7oQ!{T$!{A4oQ!{3$!{'=!sm040!vX<40!vX<40!vX<40!vX<40!vX<40!vX<40!vX<40!vX<40!vX<40!vX940!vX?!~[O4!$w~%4!$w~84!$w~`4!$w~'4!$w~B4!$w~d4!$w~@4!$w~=4!$w~743!~[Q42!z`=3!z`=3!z`=3!z`=3!z`=3!z`=3!z`=3!z`=3!z`=3!z`:3!z`A!sk14!v;=4!v;=4!v;=4!v;=4!v;=4!v;=4!v;=4!v;=4!v;:4!v;=!}sP7!}s&5!}s94!}sa6!}s+4!}sC8!}se4!}sA5!}s>6!}s87!}sR6!zC=7!zC=7!zC=7!zC=7!zC=7!zC=7!zC=7!zC=7!zC:7!zC?!si18!uv=8!uv=8!uv=8!uv=8!uv=8!uv=8!uv=8!uv:8!uv;!}9P;!}9&9!}998!}9a:!}9+8!}9C<!}9e8!}9A9!}9>:!}98;!}9R:!y~=;!y~=;!y~=;!y~=;!y~=;!y~=;!y~=;!y~:;!y~=!sg1<!uY=<!uY=<!uY=<!uY=<!uY=<!uY=<!uY:<!uY9!|WP?!|W&=!|W9<!|Wa>!|W+<!|WC@!|We<!|WA=!|W>>!|W8?!|WR>!ya=?!ya=?!ya=?!ya=?!ya=?!ya=?!ya:?!ya;!se1@!u<=@!u<=@!u<=@!u<=@!u<=@!u<:@!u<7!{uPC!{u&A!{u9@!{uaB!{u+@!{uCD!{ue@!{uAA!{u>B!{u8C!{uRB!yD=C!yD=C!yD=C!yD=C!yD=C!yD:C!yD9!sc1D!tw=D!tw=D!tw=D!tw=D!tw:D!tw5!{;PG!{;&E!{;9D!{;aF!{;+D!{;CH!{;eD!{;AE!{;>F!{;8G!{;RF!y#=G!y#=G!y#=G!y#=G!y#:G!y#7!sa1H!tZ=H!tZ=H!tZ=H!tZ:H!tZ3!zYPK!zY&I!zY9H!zYaJ!zY+H!zYCL!zYeH!zYAI!zY>J!zY8K!zYRJ!xb=K!xb=K!xb=K!xb:K!xb5!s_1L!t==L!t==L!t=:L!t=1!ywPO!yw&M!yw9L!ywaN!yw+L!ywCP!yweL!ywAM!yw>N!yw8O!ywRN!xE=O!xE=O!xE:O!xE3!s]1P!sx=P!sx:P!sx/!y=PS!y=&Q!y=9P!y=aR!y=+P!y=CT!y=eP!y=AQ!y=>R!y=8S!y=RR!x$=S!x$:S!x$1!s[1T!s[:T!s[,!x[PW!x[&U!x[9T!x[aV!x[+T!x[CX!x[eT!x[AU!x[>V!x[8W!x[RV!wc:W!wc,g02UO!sR$!v[++04Up+049!$R{,4VQ6AQ3}!u1,O5g02VnS6Y!,[X/g02WPS6ZQ1VQ2?O2!v/$<Q!s7%!xwO!&V]%4!&V]$S6[!xz-2<Q1=Q2=f3!w3,!&Tq&S6\O2S6]Q!,cQ21!s/11!s811Q1uO1S6!,iT3S6_!s3,!$,F%`!tP'>!tK/LO2S6a!tF71Q!sk6b!sk%g02X3S6cQ4T!ss,O2Q!,e`81!$0@/!s%+6^O1S6!%a67O!u:$e!tC&f!s~7!t%/!v2-!sv=!ss&gn010!s#$20000!s401S6h!s71!}n_^f0!vL$CQ6]!vA$!s4'a!s4$g02XPS6i!sA%1LO2!th1S6j!s71!~YA!&\?FS6k!~\36]!~E8!&\'=4!&\''S6l!~H0_f1O2S6m!~K@1Q1Vg02Z7S6n!|jE!|P8Q5mQ!|?%oQ6`Q!wzzo!w_%!wL?!vm6o!vm%!v8+!v+Ap+04Tf0O1O2i2J2F!$P{$Jf0O1Q1Wg02ZV!wW&!$n6&g02[8S6pQ2q!s@2Q1KQ1X!s;,O2!#3n+!$nt'!#4&,!'cw&!u,$!sv-\!sv7!~=&!#5aM!&WO%4!&WO$S6q!x772Af3O2S6rQ!#4M4`!#4M'sQ!#3~&Q!#3y-`!tb$6fQ!~2Ct!y6mb!y6,r!tR$!s4's!s4%!~,%`!~,8u!~,O!&YUFS6v!z>4r!~,8!&YA&S6wO1S6x!~35!&YG'S6y!~30c!~3%z!~3B!yU+]!yU'!~=H!y+:Q5mO2S6{!~=$!x,y{!ww&!w\>!v}6{!~=&!vB'!v6Ap-0Q1U!$QB2g02\>S6|Q!+$n$S6}Q!$ZJ+\\S6~!$QQ8!$Qh=g02]gS7!t<$13O2S71!$Qx+1XO2S7!$Q{'2LQ5dO1Q!t5VQ72g02]@S73Q71!sw2g02^JS74!se7f3O6S75O8S76O8!$SN:i2K4__x1!v]$Ki2L4__p!s4%L!vi&2qf0!#4L,f1O2f!&+r%S77!|7-K!s+$Lf0g02^nS78!z]&_O1f1p+04XO!$[,$<O2i2M3Llo!t7$M!#6z$!#5Q,]!#3m$Y!s5&^!#4E%Q6Z!|q0!s>&3!#4o+!sP'O2!s:,!$xU%!#6s$!sg1!'oL&!#6dO!&Y{%4!&Y{$S79!|^3f3!#6;8d!#6;H!|{_f!|{'!#3h$d!#5s%d!#5s5!#5b@!&[#WA!}`$S7:!#5b2!&Zk=4!&Zk74!&Zk/S7;!#5Y96w!#5JG!wj06b!w$b!x:%<Q!td9!$_Y&}!$Wj'7<!$i7%60O2Q!$qN'65O!$qN07=!$`7&!$`1-!$`C$!$`7E4}!$R,'7>!t2'<!t@0U!t@3?!$`m/4}Q!$W1&7@!sZ'A!sh0B!sh3Af2!$jL$7BQ5Qf6!s3&CQ5Lf9!s3&DQ5Gf<!s3&EQ5Bf@!s3&FQ5:!#7X8Q!#7I+!#65X1g038`S7GQ5h!#7-2!#5h>!#5`$!#5X/!{1$f0!#31$!#5I8Q!#5D&58O1fFp+051!#5D&i2N!$g>%9!$h$$Ni2O!s8'!$cK$Oi2P!s8&8!$gb$Pi2Q!s8'!$jM$Qi2R!s8'!sn%Ri2S!s8'!$iB$Si2T!s8'!$j_$T!sP'U!s>'!td%Ui2V!s8'!$iN$V!t4'W!s>'!$iN$W!t^'X!s>'!vN%X!u0'Y!uB'!tR%Yi2Z!s8'!tR%Z!s+$Ni2[!s>'!tR%[i2\!s8'!tR%\!s+$IO2i2]2L!#Hi$]f0O1Q6xg02[\!#6L+b!#6L$pQ1K!s;3!#AO'bO1!$y~$!#7,-!sJ$O3!s:0c!s^%<!sv3d!sv1d!sv'!#8~N!&_M%4!&_M$S7H!#8~6!#8c4!#4S^jf0!#8H%!#Yc$!#8:@!&_eP!#8+4!&_C=4!&_C74!&_C1S7I!#Ql8!wP-eO1O2g02_KS7Jg02_lS7Kg02a:S7L!u?&gg02bFS7!td%g02cPS7NQ1UQ3xQ1!,b#$!s0$Q25!s9'!#]%%!s=%!t9%fO1Q3zQ1UO1O3!s$%g02cmS7O!s0$e:S7Pg02fCS7QO4S7RO3S7Sg02gMS7Tg02h[S7Ug02iiS7Vg02k7S7W!&E=6!s%U5pO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7og02lES7pQ6@O1O2S7q!%+-$7rQ4f!tl$RO1Q7pQ1LO1O4S7sQ3xQ!wk$mSS7tQ2Ag02naS7u!sL'!sT/v!sT%Q7TQ7oQ6@Q3}Q!vS/!tT%wO1S7xO1S7yO1S7zO4S7{!s`-WQ!sI%|Q45Q42!s7$!sU$}O4S7~!sP'tQ5mQ7uQ7}!tQ-80!sE,!tz$oSQ7z!sG/1!t8-|Q4^!t0$VQ7U!s+$oQ7pQ4a!v;$82!v;%83!s;$fO1S84O2S85O4S86!sn,83!v\987!sJ'!v7&g030Eg031SS88Q!uW&>O3S89Q88Q7oQ4aQ1O!$k?$8:O3S8;O2S8<!u&1X!u&'!t|%[!t|%=O4S8>!v</g032_!uu&4TO1S8?O4S8@Q3zQ7KO1O3S8AO3S8BO3S8CO3S8DO3S8EO3S8FO3S8GO3S8HO3S8IO3S8JO3S8Kg033QS8!}h+!}J$2mQ6Ap+02;!#As%7<Q!#ACa7>Q!#@k17@Q7AQ7BQ5QQ7CQ5LQ7DQ5GQ7EQ5BQ!#?p_g034mS8M!#@4T5hQ!#O>-S8NQ75O7S8O!#@:'8N!#@:HS8P!#@=&!%;K%f0O2S8Qf!xP$R!s:&!s3$S!#@Q4S8Tf0Q2op,1Sp+03RO!#?J$!$|M$N!#>&$!#>H$!s+$Q!s+$R!s+$S!s+$T!s8-U!s+$V!sP-W!sb-X!st-Y!s+$!#>`%!s+$[!s+$!#>H%S8U!y&~!y&F!%$dah!#Uj+2mO2S8V!%$gB!%9X%mO2!%$o/!wH~!wHCW!wH76!+%_&2Q12Q2cO1S8XO1S8YO1S8ZO2!%7n+!s4$!uM&aQ1P!s7$S8[!#Ji0!%7s/8Z!%7s2!%7p/!sb0!sC$!y#op-0!s%+!|^$U!~t6g035QS8\Q1UQ!s+%!#\L$2O2S8]f3!s;03O2S8^f3!yS'O4S8_O4f!yd+O4!#3iD5oS8`!z&8!#4$9!#[^95O6S8a!#]rA36SS8bQ1UQ71Q8VO3S8cQ73!{1&4fO2S8d!{1&O7!tPR6O6S8!#5pA!t=$g0376S8!|Y%!#_?$PO2S8gQ10Q3C!#9|$!#OD&!tW$!#_PA!#7JW!%;}'2!s%O1!s%Q4l!#vC:!s$KS8iO2S8j!vV&YS8k!x-$!{&$4HO2S8l!uC&3GO2S8mO3S8n!#9q'o!wu;7O6S8p!v{z!#;G$!|v%7O2S8q!t_+r!t_;8O6S8s!t_Dg038<S8t!tdU8qQ!#V6-O6S8u!t;+!zuEQ!zp%!ze%8Y!&hq%!sp$8!s$%!#=g@i2^4__x!#Ly$^i2_4__x3!s4$_!#>'$i2`4__p!sH%`i2a4__p!sH%ai2b4__p4!s4$b!#4{7g039GS8vQ1Jf3Q!'ln$0!#:?%w!%6/$2Q1Jf4Q1KQ8wQ3E!#Ng$!#?A%8iQ21f3!y]$O2f6!s?+1L!#5A$xf8O2!#Y,%4!#Y,%8!#[x%8y!t?&4!t?$Q!#8V2!s+2!#@/&^!s+$_!#@;$!s+$`!s+$!-b@$bf0Q3AQ3FQ1KQ3Bp!+j]$8zQ2ip,2sp!%T{+1Sp+02kp+033p+034p+053O;!wF$!#<Y$!#<;wi2c!#X9&!#Zm$ci2d!s8'!#Y_$d!s+$IS8{!#A%~!#A%E!#G&@!~EW71!{}$b!s2&!#44$6@O2S8|O3S8}!~S+~!|nB}Q5iQ8c!#9q+!|X@Q!#G5&f0!{J%!tB$90O2S91Q2qQ90Q8w!#fE$112Kf0!yQ$!#]_$!#BW~!#BWEO:Q1nQ5^!-Pi$92Q9!$;['?Q92O1S93g039aS94!#k|&!%;;$g03:gS95Q!#XX$jQ!#XSUg!#XS4Q7OO3Q7PQ7QO4S96Q7rO2!%B=%!#Qx&O4g03<1S97Q92f!w-$8!$8c%Ug03<SS99f0O1Q95Q96!#RN'2O3S9:O2i2e2bs!x&$eO2eQ!#Zy+Q7RQ7sO4eQ7JQ7KQ7SQ7vQ8JQ4x!#\{%95!sJ$!sx'S9;Q9;O3!sk4vO4eS9<!sn-{Q8Ig03=PS9=!sQ+!$9}-fO1!s0,f@g03>dS9>Q!#[y/!#gO&!v_,f0O3i2f1z!uG$f!~4~!~4e!}uDG!#yu,!}&@S9?!v&+f0f0O3!|j%S9@f0!#jC%<O1!|s~!|sNQ4h!x1-!+N}%NQ4RQ28Q3}O1S9AO2S9BO2S9CO2g03?BS9D!s[-9CQ4r!#;G'!s?,O2S9E!#gb+!sQ%O2S9!%hw%!sC3!tK/1fO2S9GO2S9HO2S9I!tH%eS9!s^$9F!s+$Ig03@NS9K!s4$EQ4wp-0Q9EO2O3Q4u!wL$U!t3$Uf!#M]$5!s4%!}C%A4S9LQ2qf1f0O2O1i2g1y!sM$g!sS%S9M!{g7!%hH&!u_,Q9CQ9Hg03ARS9NQ!#MJ'!s%+2a!tR/!s19!sJ$Q1U!t,%g03B8S9O!t|+B[S9PQ2a!t|&4O2i2h1m!sc$hi2i1n!s1$iS9Q!vf$P!tu'PO2S9RQ9BQ9GQ!tl81N!tlE1N!tl/Q!tg'Q9PQ1N!tb,!t]%!tX'SQ4R!s%$!sZ$4RO2S9TQ9AQ1fg03C?S9!#kS&!vE&8Q28!tO;~!sm&28!$9t$!wj'VQ3}Q1f!ue'!yP$WO<S9XOBOBO<O6!#4#r6Q1PQ9G!#U:-!s4$!#U:$9H!#CW&S9Y!#U259G!#U2?!se,!#U2&!#5>8f5!#y:$9ZQ9YQ7DQ5LQ7EQ5Gf?!s?&[Q5BfC!s3&\!#`n$!#U%0xQ5]g03IgS9]g03GKS9^!z+%JSS9_!s1%K<S9`Q!y`+ag03I>S9b!sh$}O2S9cO3Q!s_$Q!s<%!#;R&2S9d!s9'!xj$eO3S9fO3g03KeS9gO2!#79&O3!#7;'!#VR%]f!s1+_!#V8-O4S9h!#{aB!#C&9!#UMA!#NF&!/9J%2S9i!#UJ,n!%_;'O7S9j!#Ot~!tT$rO2S9k!#9i&8eO7S9l!tDZ8N!#EvEg03LQS9m!w:$gQ9i!#Nu'S9n!#P|,!t2]5i!#P%/1:!#P%-7!#P%F!s+$^!s+$!#Oq%!s+$`!{A3!#O?%f1!w~%2S9oQ1JQ8xf5O2S9p!#No+!sC$qQ1Kf2!,64$f3!sW%r!#:E$8xQ2qf3Q4p!#GM%!#NbOf0Q2oQ4kp,1S!%~v-Mp+05?O1p!,K[%3Up+05:O!$%3$<!#=9,Z!#=c,!#=u$!#>5$!#>Y~B212c!s+$!#NR%O4O3O6O8Q1nQ!#HX-93Q!#HK2!#FX&oO2Q6@O2O1Q3}O4Q!#G-+Q!#G%0zO2O!#{>&!#Fs6{!#Fs0~Q8HQ!#E~,!'#i/!s-++01]Q9>!#IT-1!#Br%!s7'!#Bx$!#Eo~!#EoI9?Q9@f0!'%}'!#DG~!#DGN!vX+!#DE142O1S9sO2S9tO2S9uO2Q9D!sT+9u!#D>%3?Q2q!s=-O2S9v!|c%!sA1!t-/!#>c$wO2S9xO2S9yO2Q9!sW$9v!s+$yQ9KQ3?Q3?!#Cv%3?!#CvA9M!y53!#>j$!w7+2Q9uQ9xQ!#CA^!#BT'9RQ9tQ9w!#BI_!#Ap'9TQ9s!s/$!#A`L9!&;]$RQ9TO<OBOBS9z!#A=v!%u/-!#AI$!w}${!#AL,w!#AL+x!#AL+|!s/'}!#AO0w!&$P39~!#AR0x!#AR0S:0!|p,9|Q9Z!|v$!#AB+Q9[Q5BQ9\!#OgD!#<?u!#h<&@!#>x'S:1!#<7t<O3S:!#@&+!#<1B!yX$JQ8Q!#[]$3@O2S:!$n0%8SQ2qf!&8z'5O2S:4!#;>/!#[k%!#6e'3:O!$:C$!#:R~!#:R~!#:R-|O2S:5!un$O1Q42!#:U>}!#:UA~!#:U/80Q8Gf<!$8I+!#ZL%}O2Q9;O3O1!sg380!sg11Q8Ff4!sg4zO2S:6!sj;1!sj16Q8E!#<&/!&A~%Q4gfs!#;u$Q4!#rM$!t2$4g!#;k-!#O'$gO2Q4hQ4gQ!#8G%!s1%g03CdS:7Q4b!&:b%!tw'4RQ1LO3S:8O1S:9!s<'bQ27!#8B&`!s\'S::!t,&!s6';O2!'Y$&g03DES:<!t1+!&52%!sN$=!#W$+:;!sB%:;!sB$!z{'g03DlS:>!se/!tj%2S:?Q1J!s7&!se$1KQ:;!$>:$!se,ESS:@!se+:8!uA&::!uW$!sM+F9S:A!sM6;Q4b!sM'!s[$!s:$1UQ:!%{t%!u?$BQ!vB'!$2:$!vC,!sK-CO2Q4i!v9,S:DQ:<!sG-EQ!v0%54!uL$i!v$0S:FQ:>!sT-GQ!uw/4i!uw%!&Fq$!s\-HQ:@!s\-I!uR-C!uy-S:JQ:A!sO-K!sO,4ip,1S!sP,L!sa$U!t:$Uf5Q4wQ5UQ!&9:$!u%%Q:=eS:MO1S:N!#4f%2qf0!sD&S:Of=Q:!/0#%!#IH$8O2S:PQ2qf8!sj'!#]7-27f:!#}X$:QO2S:R!yB$Q!#@/$:S!#5_$!s<,xO2S:T!#?l$:RQ:S!s+$TQ9K!s/$R!#?l%:R!#?lCQ:QQ:Q!|V&:Q!#?]+!#=4-!&2qR9{Q9}Q9~Q:0!#uA-!$'G5!s%2!#US&F_S:UQ!#UN&H4S:V!s1&]!w_$!'Rr':W!#Tz%7^O2S:XO3S:Y!#UN/7\O2S:Z!s:1[O2S:[Q!s|$Q!sj+5pO2S:\O3S:]!#j|$S:^Q9]!sb'_!s+$`Q!#[}&:_Q9eO3S:`!t+1_O2S:a!s:1YO2S:b!s:1XO2S:c!s:040O2S:d!t:&:_Q9dO3S:!t4$f!#lb'9g!yW$!vL$!tn,!sq3!v>$g!s4&3~O2S:h!se+!sc4!v@'!v227ZO2S:i!#YC':gQ:`O3S:j!sq+S:k!st&!wz'!sk4]O2S:lO3S:m!sH'[!s/'i!sT342O2O3S:n!wJ'o!tu-!w1':X!ul3:\Q!vA;:UQ!skB\!vY'cQ!w3%p!sn8k!vU4l!uh3:[O3S:qQ!v?-!tT-^!tT7a!uA,!tF4!#\x&!s$1!#]-2!s+4!#]0%f8!$4[%6O2S:rO4!#]K-f2!sY84!sY&8O2S:sO4f8!#]~-f1!t<F7O2!s^1f8!$69/5O2S:t!t#1O4S:u!#FwB!#G6:!$+}U!#_#%!}~$v!$,02:w!$,0H!#^T$2jO2S:xQ7G!#|<%!#]E$:v!sF'3O2S:yO!#_+&4AO2S:z!$,W,S:{!#`I~Q1UQ1!}:$|!#Ij'}!saA:|Q5iQ:v!#}j+!tnB!s=:!vhK!vW%:x!w^'aO2S:~O3S;0!vv71O3Q:|!v`-!v]D!y9V9i!y-3;1!t6Du!sHD`!tXU!uu%8nQ8mO3S;2Q73Q:x!#xH'!vwH8VO3S;3Q73Q!$8o'!$tua:z!v?0S;4!usZ!{C]!u|+S;5!sVA!uq&!$@o&S;6!$@rS:O6S;7!t5H!v2,8O7S;9!$<XE!$D6f;O6S;:!tpB2!v#2;!v#T<O6S;<!t5H!v#,=O7O7S;>!#mEZ!$@Z;=O6S;?O7S;@!t&[!$?};>O6S;AO7S;B!t&Z;5!t&;?O6S;C!y0Fu!#8k|9i!wf+D!tv;@O6S;E!#[jD!t=F!$KE+dO3S;F!tK+G!ycBFQ5iQ!#\?/!s$=!#qdLi2j4__x!$B5$ji2k4__x5!s4$ki2l4__x6!s4$li2m4__x7!s4$mi2n4__x8!s4$!$$r$!#rR&B012!&h^$bi2o4__p!sv%oi2p4__p!sv%pi2q4__p!sv%q!#M<P:8!$BX+;H!$1K%5!#TD'f8!$CF$!#R/';I!#Q>+7O2S;JQ2qf7!#Q>&!si'Q27f7Q4aO2!sq,3O2f9!sq,Q8y!t=&6!$D01;KQ8v!$D3$Q21f8!$KU$;L!s-&Mf9!#Tn$27f9!$Ek$;NQ;!%'\$!sx%;!sx%8v!t{,;O2S;O!s]&;!s]&P!$FJ,?Q1KQ;P!$FJ+!$F}$A!tW,;!tO&Q!s-&R!sd-B!sd$R!$G08<!$G0&D!$G0-<O2S;Sf!&tE-f?O2S;TfH!u@+>!v:1!sP,>O2fK!sa-Q27f>!#UM$;U!#[C$;UQ!#cc1!s+q!#xe6j!s+$k!s+$l!s+$m!s+$n!#y'-!s+$!$Hg%!s+$o!s+$p!s+$qf!&sm$Mp+05BO1Q!-2>$o!$I6-Q3IO2S;V!uq&!s4%WQ8zf?fEf>p!$sj&!#ur+!st'fFfDf<fKfPfX!#z:&1O!$I_&38p+03<p+03=p+03Xp+05<p+05=OM!~W$!$IxdIO4i2r2H!$`K$ri2s2H!$z{$si2t2r!s>%ti2u2q!s2%ui2v2H!#|$$vi2w2H!$J-$wi2x2H!$JL$x!sh'y2H!$|'$yi2z1!&g@$zi2{1q!s1${i2|2H!$f9$|i2}2H!#iT$}i2~2H!#w@$~!th&301HpB2130!#h7L:5Q4^!#h+D85!#h+@86!#fW07Q8DQ!$m+44b!$m+$8UQ8WQ!$M-~!$M-~!$M-L!#L4$X!#;0'Y!#;0AX!$L{`4aO2S;ZO2S;[Q2qQ;Z!$L{~!$L{e!#omH83!$K]5!zi%9:!zR>7!$J|3CQ!$JF-8<Q8B!zA~!zA$!$:B3!z/2!$8l-_O!$g]B!#PP^!$at$1!#PV%\!s-&]!#D8/!soG9iQ8VO3Q73Q;\!#P[K!|\W8j!t30Q8a!$c;~!$c;%4O2S;^!tA+e!tAF!#V^U;^!#V^1!#H/+!xPe!$tN%!u@$_O3S;`!#YQ&>O2O3S;a!#4T+9iQ:~!#YC'!xnJ!st%8:O2S;b!xy%!sB%!t8,5!t8%c!#I+3!$;Vh!#EG-0!#Cf%d!s-&ef!-H6'f1!#Dh%fQ;d!#Cn31!#Cn&4!#CZ-4!#Gi$S;g!#H,'!#Fn1h!tM04!w0&i!v}$Q27f5Q4a!t;%!tR$5!vH$Q27Q;i!v7%!#Cj@!$<m@3AQ3F!$d-/,!&xH$1@p+031p+032!%?V$!v~%!$d3}!s+$I!v+,!#~B%|O2S;j!v,'!s<'oO2S;k!v90Q;k!v:,j!v:+!#7p3<!#?D0>Q8A!#~u/!'B3%Q4\ft!#~u&\!y@$!#x3$\!$;b~!$;bO!$ZS]!$eD14[!|p%lQ7GQ;l!}w+!#>pC!#OV&0!si$S;mQ;m!$Zr&!#>a~!#>aRQ4hQ4\!$'\+\!$<x+!#Je$4\O2S;nQ2q!sN'S;o!~$%!s<,xO2S;p!#{u$;nQ;o!s+$pQ9K!s/$n!#{u%;n!#{uD!yw$!$,M&\!#{u8!ynw!#|A,!$8l~!$8l]!$u|42dO1O3S;!$xL';rO7S;s!#\6e!{R-!#<P?l!#[}3!$9>LQ8w!-^S$;tO2S;u!#Te/1!|G&v!#Te%vQ!$9J8!%67$U!$9F~!$9F~!$9F-:5Q4X!#P5E=!#P5A>!#7o0!%>|'!#VB$!#8w$8?O2Q:6!sd6@O4eg03M4S;w!si%O2O6!s$9g03MUS;x!sg/!%@]%sQ8KO3O4S;yeQ;yg03Nb!s?$!t<'hQ96O3!sU&8@!s/'!%AF&!%Ay+!%Ez&!%B{'!%CP'!%DI'!%Ds+!%EC'{!se37s!%A|+!s$9S;zf0O4Q!uF+hQ96Q;zO4S;{eQ;{g03P6S;|!w\$!&'5&kQ5zO2S;}!'%:<4kQ5|O2S;~Q61O3S<0!sG564O2S<1Q66O3S<2!sG68O2S<3Q69O3S<4!sG6;O2S<5Q6=O3S<6!sG6?O2S<7Q6DO3S<8!sG6FO2S<9Q6GO3S<:!sG6IO2S<;Q6JO3S<<!sG6LO2S<=Q6OO3S<>!sG6PO2S<?Q6RO3S<@!sG6TO2S<AQ6VO3S<B!sG6WO2S<CQ6XO3S<DQ5=O2S<EO2S<!u5$GO2S<HO2S<!t{$JO2S<KO2S<!ti$MO2S<NO2flQ;|Q<0Q<Nfh!s1$2Q<Mfd!s1$4Q<Lf`!s1$6Q<Kf\!s1$8Q<JfX!s1$:Q<IfT!s1$<Q<HfP!s1$>Q<GfL!s1$@Q<FfH!s1$BQ<EfD!s1$DQ5=fCQ1x!$&n$!s$5!ud,!ye$Q!$z+'k!$z+Vh!$z+B<OQ7oO2!zp1;~!tH&<O!%Ky+5~O1O2S<P!sT3<1!sT1UQ<!'V`$Q8!{7$Q!sW43!sW,84!sD45!tK64C!tK%R!sT47!sT1r!tC&S!sO49!tC-2!sD4;!sm-q!sD4=!ta66N!ta%T!sT4?!sT7Q!sT%U!sT4A!sT-UQ<R!%Qv$<V!sO4C!sO-|!sD&5=O2!s$9S<WeQ<Weg03PQQ<O!yY%3xQ5t!$==$Q_S<XO2S<YQ!'FK$<XQ4RQ7oO4Q3xQ!s=/5qQ<P!s=563Q<Q!s=67Q84!s=6:Q<R!s=6>Q<S!s=6EQ82!s=6HQ7q!s=6KQ<T!s=54UQ<U!sT6SQ<V!s=51PQ7|O4Q3zQ<Y!#8q=<ZO3S<[eQ<[Q;|Q1JQ2iQ2qp!'A$5!s%~!s%L4mO1!s$~1O1S<\O1S<]O2S<^!#U8%!#CM'5O2S<_Q2qQ25Q!sJ%`O2S<a!sM&!$``01O!0v@$<bO2S<cO2S<d!sv0!#5,$i!|[%eQ!$~G'iO!'SX$1!uf&S<fO2S<gO2S<h!#8o%iO2S<jO2Q;|Q2iQ<^!#QZ~!#QZE8PQ!%US1UO!%US~!%USK!%[T~!%[T|!$0-;5Q;rO7S<k!#M''!#mrB!%V:'!zo%!#Lw&!%tkPJf1Q;tO2S<m!$^[$<]!#L&0!#\_$f0Q2i!xo~!xoWO4Q;|Q<aQ<j!s/$_Q<`!y'~!y'~!y';!#Sm@mQ!&1l/75O7S<n!yUI!#SC%`!yJYQ1KQ3Gf0O!-7}$<o!#6F&1f1!#d-$<p!y\;g!#c$&3Y!#3N~!#3N~!#3N~!#3Ne!#z2E!#Z$'O7S<q!yII;`Q5iQ!#3m]!#z9$!/2`$<rQ2qQ<p!#3u<!yy$!yB$O2S<s!yL~!yLX!#4'%dQ<iQ;|Q3?Q<c!#=@~!#=@M3A!$o$0!|t~!|t~!|t~!|th!$uB/!#=ALb!%5~+!|OT:3O2!#=;%b!|D:3?!xj~!xj[!|:&hQ5=!s/$eQ<g!|:~!|:O!$9b'?!$9b&!%4'-5!|K~!|K~!|Ku!$-63!$cC0!$iG%a!$gI&|O2S<tO3Q9f!$c@'!%@X3!%@6D!%?,D!%>1\pQ!%=L/!}wMf!}w-!$$P]B012a!vx69oQ9pQ1Jf7Q9r!~M%3!tC$!#~[R!s+$a!{I&L!{=,!$B,$!%<bL!#~u-!#3H~!#3HB!#bk+!#Sq-g03RmS<u!#b]%l!#b]Vi!#b]CvQ7nO2S<!%1g%<wQ<]O2!#VC1<uQ<vQ7wO2S<x!sO&x!sO>xO2S<y!sO&y!#8h$!sO8yO2S<z!sO&z!z@%2!#_;,S<{eQ<{eg03T7Q<vQ!#^~%~Q1UO2S<|Q5w!%5u%7nQ<]O4S<}Q3xQ!s@0w!s@&~!s@4xQ<bO4S=0!s@4yQ<fO4S=!v^$<|O1S=2!#\p'=3O2S=4eQ=4Q1xQ5=eQ5=eg03UF!wt&m!wtWj!wtBQ=2O2S=5eQ=5Q;|g03VUS=6!#p8%l!tI&n!tIWk!y?C=7Q5wg03WcS=8Q2<Q88Q!&:_$!#[<%!,H<$=9O3S=:Q2AO4S=;O4S=<Q1JQ!tt-!sp$Q!sk&;!sP&=O4S=>!sP?9!sP&?O4S=@!sP?8!&8j%!tZ%A!s^&BO4S=C!s^A!&8Z'!#`K%1Q4I!#_K'=DO3S=EQ5mO4S=FO4S=G!#]o$=HO2S=IO2S=J!#]t$!{K%6C!$1v'6BQ=9O2Q:!&RG+!#D^~!#D^D!$B@<!$t\/!$uU']f2!$u91!&'Y+=K!$tBY!#TvE!$=H%lQ8!$o0+!#;_B!s}G!$'I,1!,T?&O3S=L!t238NO8S=M!$pLE!$a#\!#Q/&S=N!$b>:4O6S=O!tf-;GO8S=P!#=<ML!#<|,!$'i+6@!#6r$1Q9!-4o%S=!+DX%Q1JQ9qf3O2!sW,!$K#%!%2y&=R!#=G9L!#e-'Q6Bf6p+03WO!$Ue$!#EH~!#EHF:7!&ZL'=S!%:M,c!%:M$=TO1S=!$8N&6A!$`w&cQ6B!%:B$!sd+V!$aw,=WQ:<!sA,XQ59!#;5+=V!#;&$=V!sE$!v],YQ:>!s[,ZQ2q!tV&2S=[Q!%7@%c!sf%1KQ=V!%7@0=\Q:@!sf,]Q=T!u-'B!%7?-=^Q:A!sN,_!sN,=VQ6A!sN,`!s_$!s=$1UQ:BQ:DQ:EQ:FQ:GQ:HQ:IQ:JQ:KQ!%7g0Q:NQ:Of=!%7m0!u`$Q59eS=aO1S=bQ1JQ!%7G'!sD$S=!#VY&!#5Y/!%5bF6!%F$'=d!+Lj,5O!%>^&:!/pC'S=e!s/'f!+Lj05!%K@3=g!%K@/!sk,!{=$8S=h!#6p-!$hc7p!%6|B!%1{,i!s/'b!%/K3cO3S=iQ:g!#<~%!%/<5q!s/'n!s/'gQ:e!#=X'!%/G$S=j!tE&=j!#Ks+!#Ku,!%,&D!%&Y[:}Q;!%%O\!$P?V=L!%#w2=!#n6I!$~D+|O3!%&/2=LQ71O3S=lQ:|O3S=m!#X:+!uSB!%%Gf!$~tr;:Q!$}r>;<Q;8!$WTG!tDQ?Q!$|7>;AQ!${G$!#RXZoQ!$xyG!sd:rQ!$wg/!wr\!uT;!$y2;AO6S=!#TaK!$LM1=9O2!$VX$!$CI'S=o!$xEd!s+$j!s+$k!s+$l!s+$!%yn$!$wu;!s+$!&z<$p!s+$qi314__p8pB0131!#6-S!$w>$;Jf9O2Q=T!$V[+=p!#:`%27f7Q6@O!$w8'c!$w86;K!sU%f!%Nr$S=q!$u^%?!#Hp$f:!$XO$=r!$uS,@Q1KQ=r!$v92BQ!$Wz':!$YA$=s!s-&t!sd-C!sd$t!$v95;QO2fE!$N@%OfGO!$ul&<!$Y81=u!sI$SfJ!$Xs'<!#Jg+!#:6'!s+e!$uIypB1131!#bk-I!#bk%S=v!$uO%;VQ;WQ8z!$1<$fG!#@2%wfAfGf@!$uI:IO1fHfFf>fMfWf_p+01Vp+03;p+03?p+03Cp+03Dp+05Cp+05DOL!{Q$!$[+pI!s+$!$t<$s!s+$!+_q$u!s+$v!s+$w!s+$x!sJ-y!s+$z!s+${!s+$|!s+$}!s+$~!sz,30!#[Z%!#HM%Q95Q=7Q7rO2S=x!z&+!zL$=x!y0,O2eg03XoS=yQ=7Q=:O2eQ2<p-0g03Z:S=z!#RS%=;O3g03ZWS={!#Rt,g03[aS=|!sL-S=}O4Q!sv&}!'%K/101eQ=<eQ;|Q=>Q=JQ;|Q!+o{$!+PW%8:!#RZ~!#RZR!#p:UO!#7BH!$#b%!$tw'=~!&bbI>!#5[&!&bN&!$SF%aO2S>1O2S>!#o{5S>3!$4+/W!#lA~!#lALS>4!xUr=dQ=fQ=gQ!#HK0!xa09ZQ=e!$[':!xg\<k!#='Q!$lU&:!#ubW<m!#84%1!|A,!xf5!$3x/ZO3S>!#S_-!$Y0~!$Y0S!#4k6oO2S>6!{B&7O2S>8!#4q%>6!um,O2e!#3t%8;!#4l'Q!#4g+=O3Q!#4b/Q!#4]+=O3S>9!#4]'>9!#4]5>!#4]$@Q=I!#`@+46!#6M$4?!#4\~!#4\~!zs$!$5@Pc!zhX!$5/'7Q<p!$nP%!zi9!$5,+[!#yj~!#yj~!#yj?!#4L~!#4LA!$4NJa!#4A]r!}S&<p!$tW$!#4B;!$48,^!xW0!#4@~!#4@g|O2S>:!{'&!#4:&:!ue,!#4:,9!#4:6?!#4:=?O3S>;!#4:+;!#4:5@!#4:$CQ=H!#4:,g!tZ+4d!#mT3!zu%!{%%!#mT~!#mTK!#ls~!#ls'!%&`-!{`'!#kb/!#j/Z>2Q!#il'!#iJF4dfD!#iJ~!#iJU!,9R&><Q!#i4'!%|[+cQ4d!%|P+!sN$=!#i4,>>Q!%|N%!sA$?!#i4/>=!#e&$>=!#i40>@Q!%|D%!s[$AQ!#i%-!s[$1KQ>=!#i%0>BQ!%|:%!s[$C!#hY+!'MD$!t`+DQ!%|;%!sN$E!sN,>=!%|>,S>F!s_$!s=$!#i%TQ=bQ!#hQ[!#8G9!#X2M!%sd::!s8+dQ:`!#fL,S>G!s[&>G!#fJ7!%mO/^!#wf'!%m&$4O2S>Hf6!%n'K6Q:rO4!sW/f6!sI&:t!sn1O4!$>oY:}Q!&tBE!s=;!#f[J!%iY$!#f4~!#f45!%bMg9O6S>I!#f,$!%cjF!%a3D!%`QD!%_oE!#d5]!#e{/!#c28!#c-c!#bzGp!#brS!%:Z&5O2S>Jf6O2Q!#bg-6!%Zy/cf2O2f7!#bg,!#`t$3!%Wb1!%;-%Jf;!#Od%8!#bj$>K!#b+,<Q1KQ>K!#bj2>Q1KQ;M!%ZN3M!%Yh89!#c-$>LO2fAO!%<{,9O2S>MfCO2Q=q!#b_+>N!sI,:O2S>O!%Z6$!#da%!#bij!#b]H!#bQP!#b?7=wfG!#b1@!#b/+!#b&>!,9M$!#b&~!#b&~!#b&-83O2S>P!#b&0>P!#b&/!#a,&A!#F{6B!#F{=BO3S>Q!#F{+Q!#F{5C!#F{$G!$Lq%1J!#aq0=D!tV+!u4&4a!s;$S>RQ1TQ2<g03\>S>S!tQ+6G!&V8$5mO3S>T!#Tvs!#OWcQ!#OTW!%7{D=~!#sAP!vd$U!#]G2!%7gG!%7Q$>!%Iu+!wn-!~5/!%7F+ZO!%7F~!%7F]Q;|Q>RQ>T!$T#~!$T#E!y$3!#B;%!%F3H:~Q73Q>U!#M4&!x/:Q>Rf!'F\~!'F\Kg03]>!}h+4bQ3}Q!#g^~!#g^~!#g^c;X!}H&1fO2S>VO3S>W!#ZQUS>X!#go1Q>1!s{$!#ZT9S>YQ!#gc~!#gc^Q4rg03^SS>Z!'ZE'3}!#:A$1!,Sw&!vN$[!,So+>ZQ28Q1Kg03^m!s]+1!,Sq+!&xA$9W!,Si'!~L~!~L}5j!~L$!'R2C>[!~L~!~LNS>\O4Q1!&Sr&4bg03_OS>]Q1<f0O2S>^!#Va%^Q27Q4bQ9AO2S>_O2!+8G$=f1g03`!#W;&4bQ!sb%1O2S>`O2S>a!se$`Q>_O2S>b!#>l$!s<+!s{%1f!#G9$S>cQ9!sD$>b!sJ4!&dI,fO1S>dO2S>eO2Q9LQ>aO1!%Qr@>`Q>`!%Qr%>`O2Q>_Q>e!&gH97Q!&gHD7!sS&!'%u427!'%u8Q4b!s%$!%SF$bO2Q9AQ>dQ9X!'$d$f0O4Q>!$qI~!$qIF!#XO%!$PR8]!$P-/>f!$~cv;XQ!%kXL9iQ5iQ>W!#AZ'!#BiB!st@!$y`$!tIP!%t[,!#R|HQ!#Qh-;Zf1!$p/&27Q;Z!#68%g!#G}+f1f2!sI%2Q;fO!#r+6^f0!},&HO2p,1SfF!#r/~!#r/Li323Hx0pB2132O2i332HxpB013!%bk$5O8!$dL,!#ye-!#J|1!#Jq&Q!#Jl,5{Q>7O1g03``Q21Q=D!%e1$1!#K$%!#M8%!#Lp0EO4!#M@4F!#M@=FO3S>h!#M@+h!#M@5Ge!%JV/g03a@!st/!$cc$!sw$O2S>iQ=;Q3xQ>iQ==!s/'?!s/'B!s/'FQ3zQ>i!%A#-S>jO4S>keQ>kQ7JQ5tQ5tQ<XQ1UO2S>lQ1~O2S>mQ>mQ5tQ!s7$p-0f0!sM+p-0f1g03bOS>n!'}1%5wQ1=Q1~!%yj+7Mp+054!$bOU51!$bOAf1O2!'<L$f!':R$341si351kn200112g000121134135!s:&2!s:&2g12i!yP$2S>oQ5w!uY%Q5w!uT%!$c@$O4!%{l+S>p!vn$m!sS7oQ6@O4Q3}O4S>q!sN=|Q45O4Q42O4S>r!sN@^!sN+s!sN<83!ts4t!ts?4a!ts+u!tK@X!tK+v!yR$mO1S>wO3S>xO3S>yO3S>zO3S>{O3S>|O3S>}g03cZS>~!xz&27!&hf'cO2S?0!&6`$?!1<U$1Q4!|y$2n!#CA&O2S?2!sR&3Q?0O2!s@/4Q6C!#Cs'28!uh+1S?5g03dkS?6!#;V%?5O2S?7!#D'~!#D'~!#D'+5j!#D'B!#GN-!vJ'!#D=~!#D=M?8!&nz'!xA$9!#ta'!s;$!#tb'!xW$!-5d&!sP$:!#tc,?;!&nz'!sB$<!#td/?:!#E%$?:!#td0?=!&o&'!s\$>!#te/!s\$1KQ?:!#te0??!&o&'!s\$@!#t>+?0!#tf-?A!&o&'!sO$B!sO-:p!&o&-?C!sa$U!t:$UQ=SQ=WQ=XQ=YQ=ZQ=\Q=]Q=^Q=_Q!$_=27Q!{s+D!#x;+?!#hG+Q?3!#x;$!sN+E!vV/FQ:<!sA,G!vU1E!vU&E!vU2HQ:>!s[,I!vT1E!vT&E!vT2JQ:@!s[,K!v&-3!vS0LQ:A!sN,M!sN-EQ?!u0-N!s_$!s=$!#x;ZfEQ=aO1S?O!uk+f@O2S?PQ2qf@!ul&S?QfM!sO&R!sO,H!#AY$H!sL+S!$b]Z!#x~;Q!#JG4!s%5!$a=2l!$aF2=iQ!&m`$!$a/8Y!s_4!&mr3:dO3!$aC,!&kv5!sW&!&mE'!$ba'c!sl-h!se,!&m7F]!&m76!#{-&S?T!&jv?!&j=+!#ze2!#{F$:O2O4!&js;<Q:sO4f5!s=4!sc%<!sc%!#{x3!sN,!s617!s^&;!tC&3!s\:!sL%9O2O4f<!#|@0S?U!$/{Y!&j;Q!{1$V!&j;;8!+d=$:y!&j,-?W!#xPZA!tbG11Q2w!#=u$XQ5iQ!$vX'O7S?Y!#~l~1!&7H&!v&%?V!&<5$5j!$fT8!t|'!#?s&ZO3Q?X!vH0[!vHZ!$51E!x/&xO2S?\!#P^G?\!vm4]!vm~!vm$!vg+!$j889iO3Q?\O3S?^O!$'#J!vRc6!{[$_!vR'!$fxF!u}b!|p/=lQ?_!&p&N!$&ND!$oSU!z{&[O2S?`!$o^2?a!tAC!t&@:yQ!+Tr7!x=n!&EN$!+&M-1\O2S?b!&GZ$?!#Y&&S?d!$kbH!yi\?!%[5&S?eQ!$kR/!t9:!v{E!$m}<!$2G9BO6!#]-a;FQ!&EF-8dO3S?f!#3\G!~A&f!#5}%!&E>'F!$B[&!wk$?Z!&xe$5jO3!'Yw3!s$/S?g!$2'm!$n3%i364__x9pB0136i375__x10!s5$7i38!s5$1!s5$8i39!s5$2!s5$!sY$!$2r=!#CHU!&g;'7!#I+&Rf<O2f8!#Hw-hQ1Jf=Q2qf;!#EH'i!$38,1Q;N!#OC+!#Iu'f5O2f!$B}-?jQ1JQ;SQ2qf<!sp+k!$4&/;!$ok16O2f>O2S?l!$4,+!#G,&=O2fB!$4j,f=!s^,7O2f?!$4b,>NQ=u!sM&@!$pK$?mQ!$3[-?!&IU&H!#_l$;TfJO2Q?m!&eu/?PfM!$+2';!u%$?!#V4%n!$-7'?n!v,1!sN$Q21f@f>!#V2-!s$%!#ch'!s+PS?o!sMD!$4?H!$ov,36!s+$7!s+$8!s+$9!#wJ$!s+$!$4c5!$o|-X!%Si&!$4`$2qfU!xT$!wu&GO2fAfGfNfU!$ox<XO1fHfOfV!$o|%=fTf<f[fffnp+01ep+03Rp+03Sp+05Rp+05SOOS?!-Oq$!$4yd!$4m/i3:3H1!#fP$:i3;3H15!s3$;i3<2r2!s2$<i3=2q!s2%=i3>3H18!s3$>i3?3H17!s3$?i3@3H16!s3$@!sk'A3H14!s3$Ai3B2r1!s2$Bi3C2q!s2%Ci3D3H13!s3$Di3E3H1!t:%Ei3F3H1!sM%F!tr'G2H9!s2$!-JW$!$6zr:Q!#dwB4o!%HHVl!%HHB?q!+,F8O2S?reQ!s&'7JQ>mQ>oQ>qQ>|Q!#`x&!#Zn$m!+'\%9Ag03fMS?s!#t~&AO2S?tQ>\!#t=~!#t=H!$'l=!#<z:!$6-G8}Q>!&_n%!&gYR91!#5-%90!$'M$!&gM~!&gMa!z]>?q!$k|$?u!'k`-O2S?veQ!s&'!yW,rQ>{!yW+Q3IQ3G!'k4$Q9sg03gnS?w!yV'sO2S?x!#fM~!#fM~!#fM+!'<t'!#fMF4R!#fH~!#fHPy!}o~!}o|!#G+@\Q!$o=-!~AG;cQ:v!~A%;]!~AQ1KQ;d!#@3%0!%}x$?z!%E-$?{!#@f+{!'Zs$;e!~^12sp!~_~!~_p|O2S?|!'cj-O2S?}eQ!s&'!~_,sQ>z!~_4_!~_%Q?wQ?xQ!z6~!z6~!z6F!yg&!&kf'^O2O3S?~!#NDN~!zLe?z!tI$S@0!zB+@0!zB~!zB~!uE$|!'%u-O2S@1eQ!s&'!z7,tQ>y!z7,?1Q?4Q4g!#yQ'?5Q?6Q?7Q?8Q?9Q?;Q?<Q?=Q?>Q??Q?@Q?AQ?BQ!#r71><Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ>EQ!$hK1?DQ?FQ?GQ?HQ?IQ?JQ?KQ?LQ?MQ!#o`fQ?OQ?QQ?RQ!#nu~!#nuD!']#5[!#n~6`!#lw/Q!#lk/!#j8D!#hnD!#gmD!#f8D!#dj~!#dj0:~!#dj$!#dQ6!#X|vpB0136!s+$7!s+$!%Gi$!#XYu?hQ?iQ?jQ!#W834aO2Q!#W#,!#T$~!#T$LQ!#RRxpB213!ws$3;!s+$!t-$3=!s+$>!s+$?!s+$@!sJ-A!s+$B!s+$C!s+$D!s+$E!s+$F!sz-!#QM~!#QM9?q!'228O2S@2eQ!s&'!#6~+uQ>x!#PI3!$U3$9AQ?sQ!#P9~!#P9~Q!'8aB!$T^$!#P-'S@3!#=HI;[Q1KQ>gQ8wO2S@4!#P+~!#P+u?u!$AD%!#Oy&@5eQ!s&'!y/,vQ>w!#D@3Y!#D@~!#D@~!#D@`XO2O3S@6!#D@M@6!#D@hXO2S@7!#D@+7!#D@~!#D@~!#D@$X!#D@/8eQ!s&';w!z7%!&te2g03iOS@9!#DO&!$Bk&>pQ>}O3S@:O3S@;eQ@;Q4wQ5^!$@k$@<Q@:O2Q1TQ@<g03j[S@=Q1Zg03khS@>Q7lQ5mQ3xQ!,ST$!s/%!s85!sA0zQ2<!$HC/@?Q3xQ1?Q<XO1Q97Q<X!+e+,@@!sD6z!$1E$!s<2}!s<785!s<1!sv78=!$0|$!s<&!&d20S@Ag03mBS@BQ1wQ<ZQ=3Q2|Q!#c7Rm!#c74O2Q>jO5O7Q!wG%CdQ@Cg03nTp,2fxQ1ZQ!w'%@?Q@A!tI&>jp+051!tKQn!tK5S@DQ7O!#d]$Q1w!,Ik%oQ1zg03oeQ7pQ6eO1S@EQ3x!v~$W!$bk%!s4+!$EE&!s9'|!sB,3|!sP/3}!s40~!s4,p!+%g'!s9'8=!sB'o!s/&<P!sA'?!sk,7Y!sk,z!s=-[!t8/7\!s40]!s40^!s40_!tO,4!tF'R!s/'S!sA'2!sX'q!sA'T!s/'U!s/'V!s|-h!s|+<Q!sj'5!sF-k!tR0l!s40!yG&!zP$3!s$aS@FQ3xg0414S@Gg042@!&1'%3!,E#,Q3zQ@GO1O3S@HQ2QQ7y!t_&|Q!&8,'!&7t'!&7c'=!sJ'!&7l'2R!&2'%<\O1O1S@I!&n4%!sJ/!#QR%!sB8V!s=83|!s=9}!s=9~!s=840!s=9!tX942!s=85p!s=87X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=%!&?|+!s$cQ3xQ=8Q=:!s/&8;!s/'9!sA'A!s/'EQ3zQ=8!}Y%J!sh/!$^?$=8O2S@KQ!&<K$!sj%8;O!~8%KO1O3Q@J!sU&>mQ<XO2S@LQ5w!s4%Q>vQ8=!uk%!s=0t!#3'-!sB2sQ85!s=6rQ7}!s=6qQ7z!s=6p!#441L!#5J19S@MQ;z!#@N%4wQ5tg043LS@NQ5^!'4I$2S@OQ5wQ!s9,Q!s[$O4S@P!#@T%Og044[!#<G+5m!#<J%!#=s4@D!#=5%S@QQ!'5U&8Q@PO3dQ5ng045bS@RQ16!,rm$6f!0{A&TQ16f2O1f1f0!'9~'>]f3f2O2!s/%!,#h$@!,LF%!sI,2f1!sI%!$`S$!sc%6f3O1!sA$!$/>&@TQ@!&6>$6f4O1!t$$!sB&g046!-he&3f0n20!$d}&12!s-%0i3H2b!$2?$Hi3I2b!$2Z$IpB012iS@UQ!uM4@TpB113H!s+$IpB1!sO$Vf0Q1<Q1yQ5{Q1wO1S@W!+ru&w!w8%!uM$!sK%!uO$Q1<Q@WO2O!/h}$2130!4qc&f2Q9>Q@<Q@:!s+$!#F+&!$d\$2!#~cVoO!#~cA@Xf0O3i3J1l!uz$Jf1Q@=!y67QO7f0O6ON!,dz,Jg046dS@YQ@Xg047oQ@MO1S@Z!xf%JQ16Q15O1S@[Q!%6q%499S@\f0g04:Fg04;TQ<Zg04<bO2Q@ZO2O!-AJ$S@]!v]$=Q5y!y+%S@^!'7o$54!yU%!#\%,z!tZ%=kS@_!$j8$50Q@XQ@MO4!,fe95!2[3%50!-E#00!'0<%!uH$?5!uH&`O2O1g04@=S@aQ@X!s_$g04AJ!sG&bO3!,f}%!$3i&!,sd%!vL-Q@Y!x;&3!$iqV0!x;DcQ!wA,@[Q!va+!vX+5!vX8Q!vS+1Q@c!vS@!/:a%51!vS:cQ!vI%Q@aQ@c!sy&!v:9!,kZN55!tF&!so%S@d!,xn-f!,kA%S@e!,kDV54!,kD&52Q!,kDC56!,kD`53O!,kD;54!,kD6!w|&!s$-!v_$!-IT1!yw15!ywW2!ywDf!ywC7!ywB3Q@f!yw5!x=-!y`+f!y`/f!sb&!y`3!uj06!ujW3!ujDgQ@Zf1!uj55y!#:f$!up&8!upB4Q@g!|i@!2d/%5!2d/3!v/&g!v//g!sy&!v/1!|aP9!t>&7!|J&hQ!|MZ8!|M+6!|MF:!|Mb7!|M>8!|M89!|MF!y[+8!y[W5!y[BQ@Zf3!yX86!yX-;!yXB7!tq&9!tqW6!{NDi!}N6h!zE+4!zE'i!zE/!xd$7!zE5!u^47!u^-<!u^B8!u^&:!u^W7!u^Dj!}<@:!{|&8!}<1!'Jz&@j!uu/j!sP%!uu0!}:P!1'a%5!1'a$S@k!}:[<!}:+:!}:F>!}:b!1',=5!1',75!1',F!yI29!yI->!yIB;!yI&=!yIW:!yIDl!|%6k!y2+8!y2'l!y2/l!tf%!y22!u&-<!u&&>!u&W;!u&Dm!{M@!2jw%5!2jw1!'RJ&@m!uA/m!sP%!uA-!{KP!1%$%5!1%$$S@n!{K[@!{K+>!{KFB!{Kb!1$L=5!1$L75!1$LF!xm+>!xm&@!xmW=!#9gC!zn4n!xS+<!xS&!tN%A!tNW>!z=Do!yW/o!xm%!yW0!yB9!2mg%5!2mg$S@p!u++=Q5{!#kW%qg04BSS@r!sP%6Gg04C[S@sQ3}!y/$S@t!t8+S@u!%GF+!v//!t%2!v/+B!v/W?!v/DvQ@E!v/+v!u0%@H!v/D!/::%5!/::1>Q@qQ!uw%AQ6GQ!ug-!zQ%ef0O1Q@uQ@UQ!#WN&6fQ@!/~m&6e!#WF16f!#WF+q!#WF/!#79%!-gF$6eQ1xg04DX!s4%O2dO3Q@qO3Q9>Q1=Q@q!sS$!uD9!1&H%5!1&H1@f0!uC&C!uC2i3K1bpB013K!#OP%O6!t';D!t'&B!t'1?!un$!t+$B!vI3!vw%!#44P!%l=+BO<g04E;!seC!yF%!0?>7!v3$!s|,Q1LQ4bf0!$%H~!$%Hc!$%1@XQ7G!&KP+!$$9E!zB$;ZQ;ZO3pB!$/%~!$/%WC!y6SE!z'&D!z'+!#:R$C!#:R%!za&!2b`C5EO8g04Fc!yuT!3-{+!3UJ+p+05FQ4bQ@t!yu~!yuI>0Q!&PP041O!&C#~!&C#L9>Q1~Q3}Q1~!$/Q%4b!,Z^'S@w!%d=%!#gM$x!%r}~!%r}W>XQ>Y!&Nd-44O!&AG~!&AG]Q1KQ>_!vn$S@yeQ2|Q1@Q@tO2S@zg04HC!#=c+{O6!w`/g04IYS@|!3njF!{c%O8S@}!x9-!%U4$ig04JhQ5!#kv$UQ2`Q21!sa%O!'mY%5u!sE+!#>H$K!s>4!2Ex1!sC3U!sC?!2+r/!sC3!1yE/!sC3!1nT/!sC3!1lE'2~!#sU$5u!#sU0S@~O3!%d\$g04L=!uR&Q@~!s;%!#9u~!#9uc;Y!%y\E[!#9@~!#9@XQ1K!w-$4bO2SA0eQA0e!w/~!w/e@3!w/E@4!w/~!w/]Q>_!&+6&3KO2O2SA1eQA1eO7O5Q@|Q!~m%9AO3eQ@zQ@{!+=w~!wRG!&LO<!%i<[;DQ!'6x/!#C>?!+]o19iO3SA!%y<O!'7S4JQ8Sf!&2;$f1!%n5$!#Ru%1!$Tb6Lf0Q4!0`P$~p!3]Q&!#D0~!#D0IE!5r&B!#Cw%F!#Cw&O8g04MQSA3!#XsL!/Rr%5!/Rr%!#XpYJ!#Xp'H!#XpEL!#Xpa!/R;=5!/R;75!/R;AfDQA3!vID!3<'%5!3<'1E!#xW+!vZXI!vZ+G!vZF!3<#J!5u\-E!#lq$!vg5!3;j9G!w'%!vg7JfE!vg7!zH&G!zH'SA4Q;|!vg;!1Mq%5!1Mq1DQ6fQA4!vh]HQA4!vi&F!#CI$A5O<SA!+>V$!#Lg@QA4O8SA7!w<9!1NB'SA8Q26Q!5zN&!un&M!un'!5z\6!wl;SA9!wo3DO3SA:!wr9!1Nc+SA;!wu0!ur%O4SA<!t@/SA=!w{&IfDO2SA>O2SA?O2SA@O2SAAO2SABO2f!wq$A6QABg04!3XwD!w95A5QA5f2Q1!#QjSI!sj$f!-~b%!%`_$!4<|$!%8Z%!4=0$!63e$!s7$XQ1Mf2!sF%!5{^1!6/m;3GO6SAC!tb1Q1gp!|^$3O;!56WI!u,+!wW$LQ1if4O1Q1j!s,%k!s,%lf4!56]$!x'%Qf5O!5nj1!s?%mf6O!5ig97O!5n00!5`10p+05P!tr'f8O8!4hC$p+05Q!#Hp'!u2&1SQ1lf9O1O6!4W}-:!u,%!s,$k!s,%lf:!49W$!+Ng/5SQ6J!,tF%7Q92Q!#cs%Mf;!%?}%3!w],<!w]%!zv,f!/{L,!-pr&f>!sL$!#{?'Y!#c}Rf!#czBQ@FfTO3!#ii+X!t9&Z!t9T@!#ifH!{[Q!#3<&Y!#ZG,fA!#8J'TQ1CQ6ifB!#4q%DQADO3i3L4HDI1pB113Li3M4Hinv!s4$Mi3N2HR!s2$Ni3O2L3!s2$OpB112]i3P3Lhi!s9$Pi3Q4C180!s4$Qi3R2HC!s2$Ri3S2Zs!s2$Si3T3Hsc!s3$Ti3U4Elb!sA%Ui3V3Eh!s3%Vi3W3Ew!s3%Wi3X3HRZ!s3$Xi3Y2HB!s2$Yi3Z2PL!s2$Zi3[3Hlk!s3$[i3\3HDI!s3$\p!#7\$Ug04OHSAEQ1U!s%B!sJ%AEQ!sSG!s%;!se%!s%/!sA2!s2+!sn@g04P\SAFQ1?QAFO1!s-;g04Qn!sY$!yJP7Np+07Mg04SLSAGfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:!6B=$!$Cx+f1f0Os!#7]0QAGfs!ti~!tiLOsO1SAH!#9$$AH!#952QAGft!tx~!txLOs!#:f6!#:G87PQAGfu!u/~!u/LOs!#;xS7Rp+07QQ1iQAGfv!u>~!u>LOsSAIO1Q1jQ!s-%k!s-&l!s-$!#=W,QAGfw!u'~!u'LOs!#?09QAGfx!tr~!trL!tp%!#@a5QAGfy!tr~!trL!tp%!#B:>7U!}0+AGfz!u,~!u,LOs!#Ck,7V!#Ck7QAGf{!t}~!t}LOs!#ED1QAGf|!tj~!tjLOsSAJ!~Q&J!~Q&J!~Q&J!#F{57X!#F{9QAGf}!uJ~!uJL!#98$!#HT/QAGf~!tl~!tlL!#:|&!#J,+QAGp!4}l$!tn~!tnJ!~f%!#Ka0!tn&A!ts~!tsO!v_&!#M@&7^!#L,R!uF&B!uK~!uKR!w<$!#NzAp+02Z!#N},7]!uv&_!uvZC!u{~!u{U!uyF!#PbT7_!#Pb$7^!#Pb,!uu&D!uz~!uzXOs!#RJ&4w!#RJ$!tx&E!t}~!t}[!t{'!$k=$L!s+$M!s+$N!s+$OpB012]!s2$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\i3]7ds_slid!s7$]i3^!s7$trm!s7$^i3_Bds_pending_buf_blk!sB$_i3`;ds_head!s;+`i3a;ds_prev!s;+ai3b=ds_window!s=+bi3c;ds_sel!s|,ci3d=ds_high_water!s=$di3e;ds_bi_va!t}'ei3f9!s;%buf!s9$fi3g9ds_insert!s9$gi3h:ds_matches!s:$hi3i=!u_$atic_le!%IL$ii3j:ds_opt!s:+ji3k:ds_sym_en!tG%ki3l;!s:&nex!t6%li3m>ds_lit_bufsize!s>$mi3n8ds_depth!s8$ni3o!vX&p_ma!&YH$oi3p!s;+!tK'pi3q7!s;&!s7$qi3r!u~$l_coun!tH%ri3s>!s;%max_cod!tH%si3t=ds_d!s=1ti3u=ds_!sT2ui3v=!sl%tree_d!$oX$vi3w!s=/fc!s=$wi3x?ds_dyn_d!sV/xi3y!s?1!sX&yi3z!s?'l!sX/zi3{!s?1!sX&{i3|=ds_nice!x,%!s=$|i3}=ds_good!s=-}i3~!w[$trategy!s;$~i408ds_leve!t<$40i41A!x}$x_lazy!sh,41i42C!sA&chain_leng!w{%42i43>!{@'!s>-3i44<ds_lookahea!y8$44i45>!z3'_sta!zK%45i46!ts&!s;,6i47B!sS+availabl!w\$47i48=!tE'!ty,8i49?!sY+!t]-9i4:!xz%ock!tG-:i4;!|f$ash_shif!s=%;i4<<!s='mas!};$4<i4=!s<+bit!|C$4=i4>!s<+!{E'4>i4?8!}$%_!tQ%?i4@!zs&!v'%@i4A7!u:&!s7$Ai4B>!~o,!sr+Bi4C9!s>+!s9$Ci4D!s9$!tl,Di4E!s9%!ti+Ei4F!s9%!sr+Fi4G!{L$ast_!$>@$B014Gi4H9ds_metho!tm%Hi4I:ds_gzinde!}D$4Ii4J9!s:$!u<+Ji4K7ds_wr!}B%4Ki4L:!#5s+!s:$Li4M>!#6/,ou!w-%Mi4NC!#6G1!ty+Ni4O>!sC1!s>$Oi4P9!#4T%u!u_%P!#Z3~!#Z3F!#_y&i4Q1dn0114Q0101s114P14O14N14M14L14K14J14I14H14G14F14E14D14C14B14A14@14?14>14=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]p!$K9&Ap+05?p+05;p+057p+053p+04op+04np+04jp+04Ap+03df`fXfTfPf@f8f2OBO?Q;|QA7QAAf0!s1$9QA@Q1!#xB&!#x/&g04U2!#mW%M!w&%!$E]%!'VQ'z!#r9$!'8n$8f5O1O2SAK!$1A~!$1AA!%]X/!%cC1<t!s/&!-s/%VO2Q9eO3!+YM3SAL!&Q&7!&O%&3Q!/J2%!&QG/]!-<u/!-sN/!$2fB!%Ow@k!u&$kQ;_O3Q!0#C6!&B@z9kQ8m!'Y6+!,`s]=N!,`>08N!%d%W!-q9:KQ<pf0O!&8z&!&9[$2!,\2-;gQ8x!$#{9!+[=;!-pa$3Fp!$#P'LfHp+0!}A$49!-pQ/!$5<~!$5<9i4R5cst!,u>$4!s}%I!}Q1!}Bn!'5qf!%h-2!|vB!&ZT'^f4!|]/!}0+!&[E2>H!sO1!}0bA!-5C$l!|}a!/SFCl!t4$!/R{+!t6Z;5Q!/Ob/!uQF:!+eU_j!}J@!49x$7f0f1O2SAM!$?6$Jf5Q1Kf3!'P{%Q1JQ>Jf!%]7'f3!}d$!'P/;!%mB<!}i0!~b%3I!'$C$!#V$$28fNO1fOfJp+03`p+04<!+eg/!$Sj~!$SjO!~%+!v1%5Q28!7?D$SAN!v9$e!~C|!$[Wd9!$[W~!$[WJ!v`+!$V{'!$[:'!#5o~!#5oY!$[D5<!$[D~!$[D\!vv+@y!$N<+!$_a-!,n-&f6!#D>'!'9G$1KQ@wf6!$A#'i!{%~!{%2!%z|A!'jp;g!#DK0!sM2b!sM-d!#Dr5!&nuI:rO4f2Q:t!#:t$^!#:Pg?b!#:PI!#ENE?b!#ENU!&cAC!&^KE!,|[[?cQ8m!u$%?Z!%q%M?Z!-%t'?c!#<{b?d!'nbG!sd;eQ>I!&cD~!v7,!+X{F!&cA^;:!#Im-!xCV!#Bc%!wi':~O3SAO!xFNAO!&NL'!{$+!&b`6!'mZy!&0&AKQAMf5!#A6%1f6Q!05h$O2Q;h!#y-$f7Q!'ll0!,}k'>!-HW$!/fU$!#6u&mO2Q>!-HQ%!#L|&=sO2f;!#BM%Of=!s0&Mf?O2Q!+OY'B!'m:%!sp$:!sV$27f<!+;~$AP!t3'QAPQ1fO2f:O!&_8[!#CWE!'l6A!&^K-^O!-Er1p,!&^+4^O1p,1SQ28fFO1fGfBfCflftp+01gp!-E9%3Yp+044p+05Xp+05YO!1~w$!&2Wd!#@>H!wE%AN!#;{'>_f5O2O2!#<]'O=i4S3Ha2pB014Si4T3Ha1!s3$Ti4U2Hc!s2$Ui4V2v0!s2$Vi4W2w!s2%Wi4X2a!s2%XQ;|QA:QA?Q!,n],fD!,nZ$AQ!,nZ9fD!,nW$AR!,nW$AS!sD264O2SAT!,nT$AU!sD38O2SAV!,nQ$AW!sD3;O2SAX!,nN$AY!sD3?O2SAZ!,nK$A[!sD3FO2SA\!,nH$A]!sD3IO2SA^!,nE$A_!sD3LO2SA`!,nB$Aa!sD3PO2SAb!,n?$Ac!sD3TO2SAd!,n<$Ae!sA0WO2SAf!,n6$AgO2SAhO2SAiO2SAjO2SAkO2SAlO2SAmO2SAnO2SAoO2SApO2!%0g%!%A@$I!1uJ$1=!t-%f0!we-pB013KSAqp+01KQAQf<Q5zQ4wQ2<Q@\Q5zQ3xQ@[!1{+%<b!0qe$Ar!s=04Q!s=&s!s=01OQ!15C$x!%k7$!s?/!5N8$!s[$t!sB32x!sB+uQ3zQ@[!$tz-SAvO2O2SAwO2O6!zH$SQAp!ui3|!ui16!uc-xp+01GQARf<Q5|!uc-|Q!t&'y!t&+UQAo!t&264!t&26!t&,zp+01CQATf<Q64!t&,64!t&+{!t&+WQAn!t&38!t&29!t&,|f~QAVf<Q68!t#-8!t#+}!t#+YQAm!t#3;!t#2=!t#,~fzQAXf<Q6;!t#-;!t#'B0!t#+[QAl!t#3?!t#2D!t#+B1fvQAZf<Q6?!t#-?!t#+2!t#+]QAk!t#3F!t#2G!t#,3frQA\f<Q6F!t#-F!t#+4!t#+_QAj!t#3I!t#2J!t#,5fnQA^f<Q6I!t#-I!t#+6!t#+aQAi!t#3L!t#2O!t#,7fjQA`f<Q6L!t#-L!t#+8!t#+cQAh!t#3P!t#2R!t#,9ffQAbf<Q6P!t#-P!t#+:!t#+eQAg!t#3T!t#2V!t#,;fbQAdf<Q6T!t#-T!t#+<!t#$!sv2W!sv2X!sv,=faQAff<Q6W!sv-W!sv+>O2O6O4!s$7QA:e!u9$=QA>Q7:QA;Q!'}W$!#6O-F!#9v$B?!#57,SB@!sJ3|O2SBA!#9y$BB!sD264O2SBC!#9y$BD!sD38O2SBE!#9y$BF!sD3;O2SBG!#9y$BH!sD3?O2SBI!#9y$B!u036FO2SBK!#9y$BL!sD3IO2SBM!#9y$BN!sD3LO2SBO!#9y$BP!sD3PO2SBQ!#9y$BR!sD3TO2SBS!#9y$BT!sA0WO2SBU!#9y$BVO2SB!s8$XO2SBYO2SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`O2SB!#;W0FQArO2SBbQ5{!&44+SBcO3SBd!sQ3sO2SBe!sQ$\O1SBfO3SBg!sI0uO2SBh!sI$gO1SBiO3SBjO2SBkO2SBlO2!sU0tO2SBmQ5{!$q<+O1SBnO3SBoQ;|QBaQBl!s/$@QB`!{C0K!#<5$!#;q$MQB?f>Q5zQ!#9}+BBQB_!sY3|O2Q!#9g$IQBAf>Q5|Q!#9T+BDQB^!sY264O2Q!#9>$EQBCf>Q64Q!#9'+BFQB]!sY38O2QA|p+01AQBEf>Q68Q!#8]+BHQB\!sY3;O2QA~f|QBGf>Q6;Q!#84+BJQB[!sV3?O2QB1fxQBIf>Q6?Q!#7c+BLQBZ!sV3FO2QB3ftQBKf>Q6FQ!#7:+BNQBY!sV3IO2QB5fpQBMf>Q6IQ!#6i+BPQBX!sV3LO2QB7flQBOf>Q6LQ!#6@+BRQBW!sV3PO2QB9fhQBQf>Q6PQ!#5o+BTQBV!sV3TO2QB;fdQBSf>Q6TQ!#5F5!1LN%B=fcQBUf>Q6WQ!#4u?;|QBdQBkg04VFSBpQ1=Q!{s%!%PZ'K!%PZVH!%PZBBqg04VdSBrQ@!};%O2O1QBcfBQAr!/x>%=QBcO2SBsO6QBd!u`&BcQ!#7v,Bc!#7v&QBsQ5yfG!ss$f0O6i4Y1ApB214Y!u^$gQBjQ!uY&e!uY&BqQ!tP&s!tP'ffBQAs!tP,fO2SBtO6QB!#:J&Bf!tP0f!tP,t!tP&s!tP%!tK&!tB&h!tB4u!tB'ifBQAu!tB,iO2SBuO6QB!#>i&Bi!tB0i!tB,u!tB&u!tB/!xM&!tH&m!tH4t!tH'nfBQAt!tH,n!yj$B!#E8'{!%&F+O1SBv!tT/!sC+J!&GV$!t`&!sp&vO2!th&t!th1QA<ei4Z3_H!#N{$Zi4[2_H!s2$!-,+$!#5w&D!#IE&T!#HL$BwO2SBx!#=s'!s6%yO3!sY51f!sY&zO2SB{!sY,!s6$|!%UA'By!uH0!sL$J!t#$!uF3yO2QBxf<QBw!#>l+Bw!#>l%!}A-B|!sy8z!sy5|O2QB{f<QB!#LP,Bz!sy-O4QA>e!}m3i4\4HAF1!vp$\i4]4HAF!#|&$]pB213Li4^4HDI!s:%^i4_3Hms!s3$_!sG$0i4`4__rc!s:$`!wB$_!tk$M!'|G$n211100001012!s/$0!'>k$0i4a3Hfr!sY$a!sSC!s+$N!sLG24!sL'0!sL-125000i4b1e!tx$bi4c5Hacc!uC%ci4d4Hac!u=%di4e4Hsok!s4$ei4f3Hfb!s3$fi4g3Hv!s3%gi4h5Hpin!sk%hi4i4Hsc!vm%ii4j4Hsc!vY%j!to$Of0O!14%,e!0qX'!0}]F!0pI-6g!%2<+!0mV6!%=V~!%=VK!%B,=!#kCV!,cm-4T!2]{+!#dx&!0zvQ!/W-$TO2!0zsC<!0zs&5!%<s~!%<sM2!yc,n200213K!{O%2!{X$!s'$i4k2b!z:%!{,$3!ut%]!s[$1!sZ$12z!sZ%14b1112i!sN'212z!zOE!1;R;2AO2SB}!1;R|B}p!1;RUB}!1;RO!$M?$P!w'@!v}4J!v}m!%::+4!5:L%4!5:L84!5:L`4!5:L'4!5:LB4!5:Ld4!5:L@4!5:L=4!5:L74!5:LCe!w>$Qi4l2Q!#gI$li4m3Q25!s3$m!#9K'0!#9K8i4n3Q24!sS$n!#:sDo3Q23!sS$o!sSEp3Q2!tb%p!sSEq3Q2!#iM$q!sSEr3Q2!#AM$r!sSEs3Q19!sS$s!#<'6!sS1t3Q18!sS$t!t$Eu3Q27!sS$u!sSEv2Q!tT%v!tTEw2Q!tS%w!sR?!#@0$x3A!2t]$4xi4y3Wao!s3$yi4z4Wlb!#=T$zi4{3Ww!s3%{i4|3US8!s3$|i4}3L7!wn%}i4~3L8!vy%~!uJD503L!yR%50!uKD512L!uK$51!sRE23L16!sS$2!sSE33L4!t$%3!u%E43L4!s3$54!sSE53L9!tU%5!sSE63L8!tU%6!sSE73L3!w:$57!sSE83L5!tU%8!sSE93L6!wZ%9!ySD5:2G!tT%:i5;2G!}7$5;!s^+!#3;52122i5<3_H!s_%<i5=3SST!s3$=!wsE>3SPB!sS$>!sSE?3_H!tb%?!sSCpB014Z!sLH[!tGE@3SSS!tG$@!sSEA3RTC!sS$A!w8C!#;`N2!3Tg%2!3Tg82!3Tg`2!3Tg'2!3TgB2!3Tgd2!3Tg@2!3Tg=2!3Tg72Y!#;`E!z]%B2A!|K%B!{>?!x9%C2A5!sR$C!sRC!zT2!sL>!zTmD2A!{t%D!sREE2A!tr%E!zRp<!zR&:!zR99!zRX!60K';!zR+9!zR'!60K:=!zRe9!zRA:!zR>;!zR8<!zRDi5F3HHIpB215Fi5G3Hfl!s3$Gi5H3HKF!s3$Hi5I3HIN!x-$Ii5J4HOU!#6`$J!{&EK5H!$uM&5K!y?EL3H!#77%L!sSEM3HHD!sS$M!sSEN3HPV!sS$N!sSEO2HW!sR$O!sREP2H!#7C$P!sREQ3Hsp!sS$Q!{oC!sY$Ri5R4HGR!v^%Ri5S2MF!s2$S!t;ET3_H!#3r$T!sSEU3_H!#3s$U!sSEV3_H!#=l$V!sSC!y8EW3_H3!ss$W!sSC!sL$<!sLG3S!srH!#=_~!#=_/!x@'5Wi5X2MP!s2$X!w0EY2M!ys%Y!tRG!v:-1!ul~!ulL!wT+!z?+1!{T?!%&A%!xNH!yB>i5Z3HS!yi%!%&v$X!syH!w%+!#QU6!ts+Zi5[2P!};%!%'v$[i5\3HRG!s9$\i5]4HSPL!s4$]i5^3HA!sT%^!sT$\i5_1X!s7$!$Bg$hi5`2m!#<9$`i5a4regs!s4$ao").
Qed.

Lemma fret_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FRETR regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle + 0x114)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fret_pcR X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fret_stR X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 208 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FRETR R
    /\ (((flush =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <? 259))%bool = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <> 0 -> SREGSR R X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DRlA6a_1.K34 regs R.
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hlk.
  destruct (Z.eq_dec flush 0) as [PF|PF].
  - destruct (Z_lt_le_dec (ds_lookahead X) 259) as [PL|PL].
    + exact (fret_blkR_c1 regs m1 m X HDI HAF HSPL HRG Hlk PF PL).
    + exact (fret_blkR_c2 regs m1 m X HDI HAF HSPL HRG Hlk PF PL).
  - destruct (Z_lt_le_dec (ds_lookahead X) 259) as [PL|PL].
    + destruct (Z.eq_dec (ds_lookahead X) 0) as [PZ|PZ].
      * exact (fret_blkR_c3 regs m1 m X HDI HAF HSPL HRG Hlk PF PL PZ).
      * destruct (Z_lt_le_dec (ds_lookahead X) 3) as [P3|P3].
        -- exact (fret_blkR_c5 regs m1 m X HDI HAF HSPL HRG Hlk PF PL PZ P3).
        -- exact (fret_blkR_c4 regs m1 m X HDI HAF HSPL HRG Hlk PF PL PZ P3).
    + exact (fret_blkR_c6 regs m1 m X HDI HAF HSPL HRG Hlk PF PL).
Qed.

End Walk.
End FXG.
