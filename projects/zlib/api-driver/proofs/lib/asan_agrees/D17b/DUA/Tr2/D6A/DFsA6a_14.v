(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 099831213a7104c2b0673df373f4c25b *)
               
(*                   (ASan deflate side, footprint form; pc-inflate's split         the fast lz arm's second half):
   deflate_fast on the dsl ASan image, the loop flush's end, as       's DRlA6a_10: fpd_blk f + 0xab8
   (__asan_memcpy's return) -> next_out, pending_out, total_out += len, avail_out, pending -= len, pending_out =
   pending_buf when pending is 0, ra, t0, t2, t3, t5, a7 reloaded -> f + 0xb58; ftl_blk f + 0xb58 -> s5 .. s10
   reloaded from the frame (HREGSL); strm->avail_out == 0 ? f + 0x1328 (a0 = 0) : the loop head f + 0x150.
   Kit: DFsA6a_1's (pc-inflate's;                          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DFsA6a_14 () := KReplay.lz_vm "#%A@C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DFsA6a_1=DFAST_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!wpi!sx&37FPDREGS!z^25Logic3and!zy4!sA%2eq00C8!zqUPropExec4getrK!|GD!}\>1Z!}U/!tj-4True01C9!tlT2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!tiY8DSLayout6p_strm!t1=sub!sC<2lt!vr@1!s`>eC!#4Sq:ds_pending!t%s<cs_avail_out!t's7ds!wI%!s~r>!v-,!u,$!xP<mul!tJwlit_bufsize!wVwtota!wV$!#3Z9x00I!|%U4LibA5ExecF7mstepsF!#:oh6Segs6a8s6a_segs!#5F_mkst!tcn7s6a_rom!#9Wo9fp_tower!#9\q6FT!#9[5!#A;+4bool00!#5mX9!#7X$Tac6reg_inK!t5<list!#9'3!sF31K!tuA2!tuY7BitsLib2BR!#BKqFd!swrRZ!~[s9ds_window!#70vprev!s~whead!v$x_!#6_wds_hash!t'%!zb`6BR_out!#@5a;dsl_scalars!sqb:dsl_arrays!vUf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#@b'bufC!#K07notK!#S%B2!v2`5cell!xUc8p!#4u%!t{<3na!#9Y>!sE$1!{&f6ZIface7arr_len!sxrget!#Kjdprev!slehea!{/[Z!#47&z!#47c!sq'9zsl_inpu!#CRg<DeflBlkApi6a:zsl_outA!#V4h!#=f+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_fact!yfc6zp!#OO?6of_natC!#5r;length!#TFscs_out_!}x]!uW'5zp_in!tns8cs!}<m!xH,5dsh_K!szq9dsh_flush!s~g!#b>,6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!|>&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#@o^!{J'8z!#A_&!#T;fRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#GL75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje1C!#o^?7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#OS_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#v1<6modulo!#=cY@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_a!#K[q8apart_ijI!#{Y<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#9w2Peano2lt!siB5mkrelI!#XM?0!xt34Znat5Nat2Z6inj_lt!#}n72eq01I!tN5:ZM!tY,!sw$!vl$!$0C=!#lW$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#qrA1!sxA=!sx0C!xo<4fin!#]'Y:FillWinMem5!}i$!|w,5Lists7ListDef3nth!xe=prod!#v/W!#4?'!#Yj%_free:zr_!#Nc%K!tAA!#cAm3arr!#5Zq!#im$_i!#X};3fst!vSk3ZRF!t7=snd!#Cl@;bv_unsigne!#wfg4DS6a<ds6a!$/x'!s|k@!s|/_o!#Ylh!t$6buf!#T8a=zsl!$1l,!ssa<zsl_next!srf!tg$!$-}'!#A=;8eqb_spec!~X<7reflec!#<45!$2;+eqb!$-%U7CatExec6wbytes!$Gt:?!s<26BvBase=Z_to_le_!sc$K!#5'96Forall02I!#ITX!$'q$8sidecond!$+aZ!sn+c_deno!xKZ!$,O+3mkE!~i=app!t/c6NoVa!#tlZ!sm,2F!$02c3F0'K!x'i5!snY!$B@,4expr02!t^j3!sn`6!#</$01!uLj:!snj3!snj1!w+j1K!$TU?5Instr;branch_!sX$2!zrc=symex_read_le!#_A78eq_ind_r!#J2?3!sD@2!#GaD3!sIE2!#H+H!$H5<9mod_small!#NjA9and_morph!sOB6eq_if!$'@88!#P>$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#Q<Dapp!#Pu=9is_nonneg!sp69SatDivModCZ_div!sP&!sWJmod!sW2!wo;>pow_pos!sNC:pow!sJ&K!#L,?!#R\/!y^E5Psatz06!sOK2!tLN1!#R~E8!{PI3!sqF5!|fE4!smF!}UF7!$I;^3rdnC!#75b2ed!$5AC1!#CDRbytes_le_to_Z!vHF6!vHE5!$Nc8or!$Msh!$K;+sh_apartS!#P\g!#e'$Sym6sh0_rd!|+K4!v0>3Pol!$\yA3!#GYB1!#Fi_9scs!#Fjh=!t^%_of_rev!#`773and!t~[!t7,7pins_okI!#@Nh0!x7K5!sOK7!~%evv!vDc8vb_go!#J:e8f!soj7rg!so$I!#Gtf!#OG`7flat_ok!sk`6sok_ok!#=5;7div_mo!#oB<=mod_pos_boun!sMBneg!sM25!z1$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#VK;:comparis!w0$!uW<!sL%e!#8eE7!#8B75False00!#:3J>Riscv!sE+8store!x5\!zX,>!#I~$!su'!tz3!#oI%e!#n_Ee!#EWA7!#pX%!#uF<to_na!#73c8!|z&!}kW!$c},6acc_in!ska<rng_acc_litZC>!#<ye!$tf'3FXG4Walk3FRz!t%}s!t%z4FRzd!u,}f!u,}sd!#IjM3!{4Y7!{4%F7accs!~D\!sl'8run_accs!#E:o5dfsCA!}dc;entry!%&/$!u\a<symexF!#uJ%!#:|^9sym!%'i%1!#=H`s!uT$!$57W!sl5!#_+j4!snj<I!w'j!#@_`3run!%0W=N00!#s{@5bv_eq!#B2`regs!#B2d_reg!#EAdchang!$c/Z!sn-sr_pi!$fCZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#P:^!v-+_logC!}6c6szwrap!{>A4BvW!#b~86!#fW$!#;iy>!#uG&_sx32F!$3}9x01!#hC;tra!z6b6s!$eF]!{j,:!${C$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_13.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Let HIS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 5040) 5040.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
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
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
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
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a in H.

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
  unfold DFAST_FR6a, DFAST_FRAME6a in *.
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
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L136 & L128 & L208 & L112 & L120 & L48 & L40 & L32 & L104 & L8 & L16 & L192 & L200
                      & L24 & L144 & L176 & L168 & L160 & L152 & L184 & L88 & L80 & L72
                      & L64 & L56);
  unfold cell in L96, L136, L128, L208, L112, L120, L48, L40, L32, L104, L8, L16, L192, L200, L24, L144, L176, L168, L160, L152, L184, L88, L80, L72, L64, L56;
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
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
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
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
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
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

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
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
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

Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation FTREGS := (DFsA6a_13.FTREGS S sp).
Local Abbreviation FPDREGS := (DFsA6a_13.FPDREGS S p sp).

Lemma le_bytes_sx32F : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof. intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.

(* the six frame reloads (ra, t2, t3, t5, t0, a7) as read values *)
Local Notation RLD := [RVal (EAdd (EVar 32%nat) (ELit 128)); RVal (EAdd (EVar 32%nat) (ELit 144));
                       RVal (EAdd (EVar 32%nat) (ELit 140)); RVal (EAdd (EVar 32%nat) (ELit 88));
                       RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EAdd (EVar 32%nat) (ELit 5888))].

(* the registers across __asan_memcpy (DFsA6a_13.FPDREGS) as pins: strm = var 35, len = var 36 *)
Definition FPDPINS : list (Z * expr) :=
  (*                       zlib 1.4's registers (DFsA6a_13.FPDREGS): len in s10, &pending_out in s3 *)
  [(26, EVar 36%nat); (19, EAdd (EVar 32%nat) (ELit 32));
   (25, EAdd (EShr (EAdd (EVar 32%nat) (ELit 32)) 3) (ELit 2147450880)); (20, EAdd (EVar 32%nat) (ELit 40));
   (8, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); (24, EAdd (EVar 35%nat) (ELit 32));
   (23, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880)); (18, EVar 32%nat); (22, EVar 35%nat);
   (27, ELit 2147450880); (2, EVar 33%nat); (9, EVar 32%nat)].

(** * f + 0xab8 (__asan_memcpy's return): next_out, pending_out, total_out += len, avail_out, pending -= len,
    pending_out = pending_buf when pending is 0; ra, t0, t2, t3, t5, a7 reloaded -> f + 0xb58 *)
Lemma fpd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLL M0 -> FPDREGS regs len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0xab4)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_fast + 0xb54)) : word) (fp_towerL M0 X len) s6a_rom)
    /\ FTREGS R
    /\ (forall r : reg, reg_in r [1; 5; 7; 10; 11; 17; 28; 30]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_14 ()) [] "#@@^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Eg008XS1Ff3f2f1O<g00:0S1G!s]:Q1EQ1Ff3O8g00;DS1H!sO%5flush!sI$f4O4g00<V!si-spf7f3O5g00=lS1Ig00>GS1J!u`%>aS1Kf8g00?bS1LQ!vj$@ES1M!vX$1!s+'!va&NO1S1OO1S1PO1S1Qg00@cS1RO3S1SO2g00A?S1Tf4O1O3Q1IQ!t6$Q1Kf8Q!t+$Q1M!sv$1Q!wU%UO1S1VO1S1WQ!sm%XO2Q1Tg00BCS1Yp,1S!sZ$!wt$ZO2S1[O1S1\!t,A2Q!ty%]O1S1^O1S1_!t,&`!t,$Q1Yg00B`S1aQ1[g00C=S1bQ!ul&!uc&c!st'!s6&dO2S1eO2S1f!sP'!s%M1!s%O!t?&gO1S1hO1S1iO1S1jO1!s$5S1k!s=7!sE,l!s,%mO2S1nO1S1o!vY>!tz%!|c$pO1S1qO1S1r!vY&s!vY'!w[+2Q!sH%tO1S1uO2S1vO1S1w!t0>!}6$x!sx&y!sx'Q1aQ1vQ!v|%zQ!t|%{O1S1|!t|A!xO$}O1S1~!sz%20!xO-CZS21p,1pO1Q!yS$22O1S23!zZD4O1S2!s'$5O1S26!t&&7!t~/22!t~%28!t~%29O1S2:!t~AUO1S2;O1S2<!sz&=!sz$p,1S!|B@2Q!t^%>O1S2?!sb&@!t^%!uZ'O1S2A!uRAO!sL%B!sg&C!uG&mO1S2D!sa;c!sT&E!}Q'D`S2F!#4C%!{o/tO1S2GO1S2H!t6%IO2S2JO1S2KO3!tc9!v0$L!t0&M!v'0O2!s$5Q1Ig00E=S2Ng00EYS2Of5O2S2Pg00F7S2Qf5g00FSS2Rf6O1!sZ$2NQ2Rf7O1Q1bQ!~6&iO1S2SO2S2T!s|$Q2Qf7g00GnS2Ug00IKS2Vf!#8K$2W!sk&W!sg'!yc$X!t'%QQ2Og00JcS2Yf9O1!s:%1YQ2Yf:O1f9O2g00LBS2Zg00L_S2[p,2dsO1!tW$7O1S2\O2S2]!tW'!sw%N>S2^Q2Vf;!tS%_!tS&_!u<-!ya$`O2S2aO2!t6$O[S2bQ1>!s%$Ig00P5S2cg00Q=S2dp,3RNGg00RQS2ep,2fxf@!wT$<!x9-1!#4a0!#4p:VO1S2f!#3s,2gO!#4262h!xM&if>g00SRS2jO5Q!tN'0!tN=!#6=,!t&;k!t&&lg00TeS2!#<d0f>f=f<O6Q2jO5O4!v0%V<S2n!sM%2spf0O3S2oQ16Q1!~L$pQ1Jg00WQS2qg00X1S2rf0g00Y8S2sQ2p!z|-3O1!tN&tQ!sB3!}f$u!sE&v!sE4gO1S2w!sE&x!sE4p!t$&!s?324!s?:11!#6\$2y!tb+z!sJ4!vl%!tI${O1S2|!sR+}!sR7hO1S2~!sJ'3!u{$XS31Q2p!}W$!s$0S3!z@%Z8S3!s5$4!~P,2f1O2S35Q1KfBf1O2O3!#B%$i201rpB1120O2O2i211RpB0121O2!sH%!s+Af0!t3,:Q1SO2Q1T!~W$!#4{0;Q!#?@$\!s>5`O2Q!#;\3;Q!#;6$w!s>5yO2Q!#:63;Q20O2Q!#9R3;Q27O2Q!#8f3;Q!#8H>;Q2@O2Q!#7t3;Q2CO2Q!#7Q3;Q2EO2Q!#6d0;Q!#6NH!sX,<!vC:<!vC:<!vC:<!vC:<!vC:<!vC:<!vC@<!vC:<!vC:<!vC7<!vCEQ1IQ2NQ2Of9O2Q2Qf9Q2Rf:!#9R/;O1Q!#9?,;Q2UQ2Vf<O1O1S36!sN%36Q!#9&-Q2Yf=!#8}0>O1f=O2Q!#8Y/Q!#8T$?!sr%7!sr&7Q!#8A$Q!#8<,Q2cQ!#82&!#6]'DQ2ifBQ!#6q12lQ!#6%2BfAf@!#6%-Q2oQ2pQ!}~+!}u%F!}u/!}p,!}k[>!z2:?!z2:?!z2:?!z2:?!z2:?!z2:?!z2@?!z2:?!z2:?!z27?!z2I!sV+@!v%:@!v%:@!v%:@!v%:@!v%:@!v%@@!v%:@!v%:@!v%7@!v%CQ!}3+!{~$Qf=Q2Rf>!}30?!}31?!}3&@!|?%8!|?&8!}34A!}31BO1fAO!}39C!sr%9!sr&9!}3KHQ2ifF!}3FFfEfD!}3EJ!}3qB!yp:C!yp:C!yp:C!yp:C!yp:C!yp@C!yp:C!yp:C!yp7C!ypG!sT+D!ug:D!ug:D!ug:D!ug:D!ug@D!ug:D!ug:D!ug7D!ugAQ!|W+!{J$QfAQ2RfB!|W0C!|W1C!|W&D!{c%:!{c&:!|W4E!|W1FO1f!tn$!|W6G!sr%;!sr&;!|WKLQ2ifJ!|WFJfIfH!|WEN!|WqF!yV:G!yV:G!yV:G!yV:G!yV@G!yV:G!yV:G!yV7G!yVE!sR+H!uM:H!uM:H!uM:H!uM@H!uM:H!uM:H!uM7H!uM?Q!{{+!s_$QfEQ2RfF!{{0G!{{1G!{{&!#X0$3<!{/&<!{{4I!{{1JO1fIO!{{9K!sr%=!sr&=!{{KPQ2ifN!{{FNfMfL!{{ER!{{qJ!y<:K!y<:K!y<:K!y<@K!y<:K!y<:K!y<7K!y<C!sP+L!u3:L!u3:L!u3@L!u3:L!u3:L!u37L!u3=Q!{G+!z:$QfIQ2RfJ!{G0K!{G1K!{G&L!zS%>!zS&>!{G4M!{G1NO1fMO!{G9!#bU$3?!sr&?!{GKTQ2ifR!{GFRfQfP!{GEV!{GqN!xz:O!xz:O!xz@O!xz:O!xz:O!xz7O!xzA!sN+P!tq:P!tq@P!tq:P!tq:P!tq7P!tq;!zk,!y^$QfMQ2RfN!zk0O!zk1O!zk&P!yw%@!yw&@!zk4Q!zk1RO1fQO!zk9S!sr%A!sr&A!zkKXQ2ifV!zkFVfUfT!zkEZ!zkqR!x`:S!x`@S!x`:S!x`:S!x`7S!x`?!sL+T!tW@T!tW:T!tW:T!tW7T!tW9!z7,!y&$QfQQ2RfR!z70S!z71S!z7&T!yC%B!yC&B!z74U!z71VO1fU!z7:W!sr%C!sr&C!z7K\Q2ifZ!z7FZfYfX!z7E^!z7qV!xF@W!xF:W!xF:W!xF7W!xF=!sJ+X!t7:X!t7:X!t77X!t77!yU,!xH$QfUQ2RfV!yU0W!yU1W!yU&X!xa%D!xa&D!yU4Y!yU1ZO1fY!yU:[!sr%E!sr&E!yUK`Q2if^!yUF^f]f\!yUEb!yUqZ!w~:[!w~:[!w~7[!w~;!sH+\!su:\!su7\!su5!xs,!wf$QfYQ2RfZ!xs0[!xs1[!xs&\!x#%F!x#&F!xs4]!xs1^O1f]!xs:_!sr%G!sr&G!xsKdQ2ifb!xsFbfaf`!xsEf!xsq^!wd:_!wd7_!wd9!sF+`!s[7`!s[3!x?,!w2$Qf]Q2Rf^!x?0_!x?1_!x?&`!wK%H!wK&H!x?4a!x?1bO1fa!x?:c!sr%I!sr&I!x?KhQ2iff!x?Fffefd!x?Ej!x?qb!wJ7c!wJ=`!wJ%`Q2R!v\%!wJ+b!wJ1b!wJ&!vV&J!vV&J!wJ4d!wJ1eO1fd!wJ:f!sr%K!sr&K!wJ&feQ!$=GG!$<h%ifhfgO<!$#j$ZXS3LQ2d!$/g0!$%541Q!$&l2^O!$%6-3M!s,%NO!$%P23O!t&:1Q!sT7P!tX=!s/$!t7%!s^5Qg00[Y!up=O6S3R!v=1Q2]fifhO;!v%%\jS3S!veMjfig00^;S3TfhO1g00_US3U!s2&`mS3VfhO1Q2!s,$O?!~Y'Cg00bES3W!sD$3W!$0R%!#3W+Cg00c_S3X!sG%X!sG-JQ1CQ2[!s~%!$14&!#?L'!}ACmQ2ifk!}AFkfjfi!}AEo!}AAf0Q!yq%3OQ3PQ3QQ!wG7kfj!wG$Q!wBOmflQ3TfkO1Q3U!s,%V!s,$2!s,$!w3-Q3W!sF%!w-6Q3X!sB%!w%7k!w%8!tvRnfmQ3Tfl!tv%!s,$V!s,$2!s,$!tv2l!tv>l!tv;l!tv5!xwDqQ2ifo!xwFofnfm!xwEs!xwE!vSNpfoQ3Tfn!vS%!s,$V!s,$2!s,$!vS2o!vS>o!vS;o!vS6!s{/p!s{>p!s{;p!s{3!wNDuQ2ifs!wNFsfrfq!wNEw!wND!uX+r!uX>s!uX;s!uX4!s]/t!s];t!s]1!v5DyQ2ifw!v5Fwfvfu!v5E{!v5KXfv!u:;w!u:1g00e<!#52Cyfxf=!#<X&fAS3Y!sY/fy!sR'fxO8!sK%gLS3ZQ2d!sB%fx!$>%&hVS3[fxO1!s5%imS3\!sM'p!sM,k6S3]!tY+fy!xG$g00l=S3^!sz%g00mAS3_!xb%3^fyg00nIS3`p!$K#$2]O3!$S[$oVS3a!uy$A!sw&0O1g00ooS3bQ1@O1S3cO3O1S3dQ!sP'!w4$1Q!s?%!w9%i221x!w>$!#a:'!#6M,!v21z!v2+y!v2$Q!v,%!s=$fy!xS%3[fy!v$$Q!u{%z!sV&!sC%!uv-z!u[+!sf$Q!ul-zQ!ug3Q!u;/|!u;4!u65!{-D~Q2if|!{-F|f{fz!{-Dp+01A!#6hD!vn1|!vn+{!vn/}!vn$|!vn+|!vn/}!sV$|!vn5}!v]+}!vn3}!vn@p+01@!vqG!to+~!to$}!to+}!to/~!to$}!to5~!t^+~!to3~!toDA!toD!x`Cp+01CQ2i!st$!xfE!sM$!v9%~!xlHE!xlEZQ2d!s~%,1S!t&$!va'!s<$!vd-p+01B!tZ$!s?$!vj3!sE$!v\'!sR'!vp/!s:$!vsDD!vsE!tl+B!tl2C!tl'B!tl8C!tX/C!tl6C!tlDE!tlB!x_GG!x_&E!x_IE!v4$!u6%!xbGI!xbE!v[$D!v[2F!v['E!v[8F!vG/F!v[6F!v[DH!v[C!t]/G!t]'F!t]8G!tI/G!t]6G!t]DI!t]@!x8GK!x8&I!x8II!u{$!u4%!x8GM!x8E!vL'I!vL'H!vL8J!v8/J!vL6J!vLDL!vLA!tB5K!t-/K!tB6K!tBDM!tB>!wfGO!wf&M!wfIM!u^$!u2%!wfGQ!wfE!v11M!uu/N!v16N!v1DP!v1?!sn+O!t&6O!t&DQ!t&<!w3GS!w3&Q!w3IQ!uD$!tg$!w3HU!w3E!u]$Q!uq6R!uqDT!uq=!sl+S!slDU!sl:!v]GW!v]&U!v]IU!u+$!te$!v]HY!v]JU!u[DX!u[:fV!#TcN!sp$!un%3!u=$VO1Q3U!s0+V!s0'2!s0'O?Q1Ig010QS3e!#5M%Xg011TS3f!u%&!$bx%g012\S3gg013;S3h!s8$3ZS3iQ1C!t>&WO1O2g014lS3j!s=2O7!xd$!t4/6>S3k!t4'cQ3g!s%$h!#b%$lQ!t$&U!si+Q!s{&U!s{?7DS3m!s{-!sn+V!sn4V!sn1g018JS3n!ss'!$oq'!w3&1S!vW&WO1O6!sW%9US3o!sW'!sN$!sJ-4!sJ%:^S3p!sG83!sG%<:S3q!xTPY!to&!sp+<g01=OS3r!sT$!w>,!vK,!ue,!s]-5O!#D2-!|`F\!|`&Z!|`IZ!t{,!|`H^!|`E!xZ'ZQ!z`3!yT'Q!zQ/Y!x_/!s8,!yO2[Q!zG0!z:1Z!z:4Z!si9!z5=Z!z54!si/!z0'[!z0<Z!z0&Q!z'+[!yb/Z!z'&Q!y~%!sB4!#7]$!yyQ\!t`&!sk+<Q!yt1Z!yt+Z!yt+Z!yt+Z!yt4!vK/\!w6?[!w64[!w66\!w6?[!w64[!w66\!w6<[!w64\!vr/[!w61!sB4!w6W]!t`&!sk+!w63[!w6+[!w6+[!w6+[!w61!~&G`!~&&^!~&I^!tt,!~&Hb!~&M^!x}?]!x}4]!x}6_!x}?^!x}4^!x}6_!x}<^!x}4_!xa/^!x}1!sB4!x}W`!t`&!sk+!x}3^!x}+^!x}+^!x}+^!x}2!vI/`!vI?_!vI4_!vI6`!vI<_!vI4`!v,/_!vI1!sB4!vIWa!t`&!sk+!vI3_!vI+_!vI+_!vI+_!vI/!|FGd!|F&b!|FIb!tr,!|FHf!|FMb!x8?a!x84a!x86c!x8<b!x84c!wt/b!x81!sB4!x8W!t`'!sk+!x83b!x8+b!x8+b!x8+b!x80!u\/d!u\<c!u\4d!u@/c!u\1!sB4!u\We!t`&!sk+!u\3c!u\+c!u\+c!u\+c!u\,!zlGh!zl&f!zlIf!tp,!zlHj!zlE!wK'f!wK<e!wK4g!w//f!wK1!sB4!wKWh!sp$!sk-!wK3f!wK+f!wK+f!wK+f!wK-!u-/h!tj/g!u-1!sB4!u-W!x:$h!sk-!u-3g!u-+g!u-+g!u-+g!u-'!yQGl!yQ&j!yQIj!tn,!yQHn!yQE!vu'j!vY/i!vu1k!sB/j!vuZl!sp$!sk-!vu3j!vu+j!vu+j!vu+j!vu+!te+l!te/k!teZm!sp$!sk-!te3k!te+k!te+k!te+k!te%!xZF20!xZ&n!xZIn!tl,!xZG22!xZE!s~&!vT-m!vTY20p+01o!sk&n!vT6n!vT+n!vT+n!vT+n!vT&!tGU1!vh&!sm$o!tG6o!tG+o!tG+o!tG+oO1O5!wsG4!ws%22!wsH22!tj,!wsH6!wsE!v6Q3!t{&V!tW$!v6$1Ig01>aS3s!sG$O1Q1I!sz&!s6+Q3]g01@8S3t!t1@!t#&2O1O8!v=$!si%!#c3+23Q!%JA'EO2S3uQ1E!#_o625!#kX@!x<0!tt$!x<$!s0%V!s0'2!s0'!x<I8!x<&6!x<I6!tv$!u^$!x<H:!x<A!s>%f0Q!wP%5!wP26!wP'Q!wKI5!wK'7!sd%!wK-6Q!w>=8!#opB!t`,7!t`R6!t`'!te%!t`/7!t`>9!#m'>!xv17!xv+7!xv+7!xv+7!xvK<!xv&:!xvI:!tt$!uO$!xvH>!xvI!w/,9!w/R9!w/';!tm$!w//:!w/><!#q4B!tNK:!tN'<!tS$!tN/;!tN>=!#ne<!xU1;!xU+;!xU+;!xU+;!xUK@!xU&>!xUI>!tr$!uM$!xUHB!~MK!vuK<!vu'!tX%!vu/>!vu>@!#r\D2?!sf>!$2#:!w[2?!w[+?!w[+?!w[+?!w[KD!w[&B!w[IB!tp$!u]$!w[HF!w[K!v5$A!v5>D!v5IB!v5+B!v5+B!v5+BO1O5g01AJ!#=]B!%l>'ra!#=j-,2HHO<Q1I!uk$QQ1E!sD$O2Q2Q!sN&!%[\'jO1S3vO2S3wO2S3xO2S3y!sa,2Op,1SO2S3z!$Y6$p,!%fO+!$Wl625O1S3{!$V;4|O2S3}Q!t5%~O2S40!t5'NQ2O!#mF'O!$ZG&!#mW'2ZQ1c!$Gp,2S41O2!sp$O2S42!t|/!#c1'!sm,!#cB&!s[03!s[1m!s[3m!tJ1X!tJ-4!sm-5!sm1!#y>%O2S46!sp'!#yR,!s^%S47O2S48!sa0!%en'2S49!$]@&!%h^'!w5'2|O1S4:!vo$4;O2S4<!sy&=O2S4>!sy/g01BeS4?!yF$!t#%@!t#&!s;+Q1Yg01CkS4Ag01DKS4BQ1Cg01DkS4CQ2V!um'!se$DO1S4E!$_Z$!s?+S4FO2S4GO2S4H!t[&IO2S4J!tX/FFS4K!tX+Q2N!tU$!s8'!#^W$g01GKS4L!t+1MO2S4NO2S4O!w<+PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4W!#4w%yQ4W!#3hFI!#3h%G!#3hHGp+02Fp+02E!#3hGK!#I&D!tx$1IQ40Q4V!u%GM!u%&K!u%I!tV$J!ub$!u%HO!u%D!tx%1IQ42Q4U!u%GQ!u%&O!u%IOp+02N!ub$!u%HS!u%E!tx$1IQ43Q4T!u%GU!u%&S!u%ISp+02R!ub$!u%HW!u%E!tx$1IQ45Q4S!u%GY!u%&W!u%IWp+0!#9o$U!u%H[!u%E!tx$1IQ48Q4R!u%G]!u%&[!u%I[p+02Z!ub$!u%H_!u%E!tx$1IQ4>Q4Q!u%Ga!u%&_!u%I_p+02^!ub$!u%Hc!u%E!tx$1IQ4JQ4P!u%Ge!u%&c!u%Icp+02b!ub$!u%Hg!u%EJQ4Pg01Hd!#@hc!#;}$1F!#=I%FQ1EO2O2g01J8!t'i!sN'O2S4XQ2Q!s6'Q2uO2S4Y!t;$KP!t;]A!t;'g01LfS4ZQ3u!#C&71!#B4$4[O1S4\O2S4]O2S4^!tP$N9!tPU!#CE4!#CB$fO1S4_!#C@14`!t~,S4a!#[b$OUS4b!#ZU'4`O2S4c!s-&d!zS$bp,1Sg01PfS4eO2S4f!s=%!#C^+41O2S4g!s='!#C--S4h!s='!#Bh&44O2S4i!s='!#B5-S4j!s=&!#Ai&g01QjS4kO2S4lQ4b!#A%,!#@9$mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4t!sz$dQ4s!|jGm!|j&k!|jIkp+02jp+02i!|jH!$rfD!tx%1IQ4fQ4r!u%F31!u%&o!u%Iop+02n!ub$!u%G33!u%E!tx$1IQ4gQ4q!u%G5!u%%33!u%H33p+032!ub$!u%H7!u%E!tx$1IQ4hQ4p!u%G9!u%&7!u%I7p+036!ub$!u%H;!u%E!tx$1IQ4iQ4o!u%G=!u%&;!u%I;p+03:!ub$!u%H?!u%E!tx$1IQ4jQ4n!u%GA!u%&?!u%I?p+03>!ub$!u%HC!u%E!tx$1IQ4lQ4m!u%GE!u%&C!u%ICp+03B!ub$!u%HG!u%ElQ4m!v[%!&D8<!#8L$+03E!$pN%1S2S4up+03FO!$p9$1TIS4vQ2d!s;$p,1SQ4e!tk%!s=,!#8E/!sB4k!sB>!#8O,!sB4!#8T,!sB3!#SD'4k!sB%1CQ1CQ2Q!#8Z+f1O2S4w!#Rt$!&,N%4xQ4HO2S4y!%3T%2O2S4zg01UVS4{!t,&Kf4f3O4!v{%S4|!w++000i234len'!w:$3i242P!s2%4!vL%VbS4}!tu,!#o`&FO2S4~Q2F!w9%O2S50O!sY&X2S51!w9,!uA-K!uA/52!s:$xQ4OO2S53Q!tg1!t_%!tY/YNS54!we53Q1IQ!s?+!$R;0!s?,!#<A/3!#Zd%4NO2S55!sK&G!#U:,4N!zK'O2!s$;!|EGJ!|E&H!|EIH!tV$!vZ%!|EGL!|EE!{c$H!wP%!z/+I!{^9I!{^>I!{^>I!{^>I!{^>I!{^;4wQ4yQ4zQ!{&+N!{&056!yA>Q!zo+IQ4~Q!zW&Q!zR%I!zR/52Q53Q!ssA!y2%I!z1;I!z1;I!z13!y~+J!y~S!vQ/J!x$9J!x$>J!x$>J!x$>J!x$>J!x$MO!x$17!x$HJ!x$5J!x$67!x$EJ!x$;J!x$;J!x$<K!x$P!~~GN!~~&L!~~IL!tT$!v+%!~~GP!~~E!x@'L!yo9M!yo>M!yo>M!yo>M!yo>M!yoMR!yo18!yoHM!yo5M!yo68!yoEM!yo;M!yo;M!yo<N!yoQ!vO/N!wg>N!wg>N!wg>N!wg>N!wgMS!wg19!wgHN!wg5N!wg69!wgEN!wg;N!wg;N!wg<O!wgN!~VGR!~V&P!~VIP!tR$!v&%!~VGT!~VMP!yV>Q!yV>Q!yV>Q!yV>Q!yVMV!yV1:!yVHQ!yV5Q!yV6:!yVEQ!yV;Q!yV;Q!yV<R!yVO!vM/R!wI>R!wI>R!wI>R!wIMW!wI1;!wIHR!wI5R!wI6;!wIER!wI;R!wI;R!wI<S!wIL!}wGV!}w&T!}wIT!tP$!v$%!}wGX!}wMT!y8>U!y8>U!y8>U!y8MZ!y81<!y8HU!y85U!y86<!y8EU!y8;U!y8;U!y8<V!y8M!vK/V!w'>V!w'>V!w'M[!w'1=!w'HV!w'5V!w'6=!w'EV!w';V!w';V!w'<W!w'J!};GZ!};&X!};IX!tN$!u~%!};G\!};MX!xr>Y!xr>Y!xrM^!xr1>!xrHY!xr5Y!xr6>!xrEY!xr;Y!xr;Y!xr<Z!xrK!vI/Z!ve>Z!veM_!ve1?!veHZ!ve5Z!ve6?!veEZ!ve;Z!ve;Z!ve<[!veH!|WG^!|W&\!|WI\!tL$!u|%!|WG`!|WM\!xT>]!xTMb!xT1@!xTH]!xT5]!xT6@!xTE]!xT;]!xT;]!xT<^!xTI!vG/^!vGMc!vG1A!vGH^!vG5^!vG6A!vGE^!vG;^!vG;^!vG<_!vGF!{sGb!{s&`!{sI`!tJ$!uz%!{sGd!{sM`!x6Mf!x61B!x6Ha!x65a!x66B!x6Ea!x6;a!x6;a!x6<b!x6Fg01Zb!~J'g01\<g01\W!s8'!{v$g01]i!s83_7!s\-`<Q2sg01aRS5Cg01bVg01cZQ1<g01d@O2O1Q31Q5CO1O3!vD$g01eM!sw%1g01ff!s2&!td%fIO!$`y$g01h>S5D!t:-i@S5E!%>V&!s%/lO1S5FO1S5GO1S5HO1S5IO1S5JO1S5Kg01jPS5LO5Q!sv,Q5LQ!sA$k`S5M!$gH&!sF+cQ5EQ5KQ!s\1c!s\%Q5MO!$Q>F3g!{n&e!{nIep+03!t7%!{nHi!{nD!u0+e!uF8f!uF-!v4%!'=P5!u?$!{G&!s_'hQ1YQ2J!$2x,}O1S5NO1S5OO1S5PO2S5QQ5K!$5l'5!sgB2Q2yO1S5R!$3O%2S5SQ5K!$PQ32~O1S5!&AR$5UO2S5V!t&A;O1S5WO1S5XO2S5Y!s{-4;O2S5Z!tjF1!&I|$5[!tj'\!tj12!z3$]O2S5^!su:!t;%_!uJ711!t/&!t+'`!sj:!ug%a!sj82Q2>!ts%b!s,%cO2S5d!uS=!wu%eO2S5f!sx45!&S^$5gO2S5!x+<uO2S5i!t]:!$8s$!$8n12S5j!st;ZO2S5k!st$MQ1kO1S5l!u5>[!su%m!tM;!&,{,!$V_$S5n!tZ3o!t-;xO2S5pQ5KQ2w!y6>9O1S5qO2S5r!tU$!w5;!vf%s!ty%Q1a!xq7!x,%!th't!'=Y$5u!'=Y$5v!zdG^!sh/w!t<4!{h%x!t$&y!t$&z!t$;~O2S5{!wV'1!s%R!'D'?!s$%S5|!~vG!}x$}O1S5~!s\$60O2S61Q5KQ5x!w7;cO2S62!y2-!s\%3!veG1Q1pO1S64!tw+65O2S66!}s:2y!sO,7O2S68!td;]O2S69!sm15bO1S6:O2S6;!tlGV!t;,<O2S6=!#491GO1S6>O2S6?!|L>nO1S6@O2S6A!|O>2!sO&B!w{-6CO2S6D!t&:!u?%E!vH:!vq,O2S6F!sj;!u4$G!x'/!u`$H!uF>~!sy%I!s[-5PO2S6J!s[:2`O2S6K!y\$t!#;\-!s|-4:!s|%L!uE:11Q!v9/O2S6M!%LW0!s$G!#?1F!%14%3!%14H3jp+03!sW$!%14G3n!#?1LjQ!#=o>kQ!#=M$!#=+3kQ!#<i$!#<]3kQ!#<;$!#<#3kQ!#;t$!#;T3kQ!#;I$!#:{3kQ!#:h$5!td6i!s?$j!s?5k!s?$l!s?5m!s?$o!s?5!#8e8kQ!#8R9kQ!#8G$!#7i3kQ!#7J$!#7$3kQ!#6u$!#5u3kQ!#5M9kQ!#5B$!#563kQ!#4d$!#4A3kQ!#46$!#3z3kQ!#3X$!#3D3kQ!#31$!~Y4kQ!~N%!~-4kQ!}{%!}o4kQ!}_%!}S4kQ!}H7kQ!}8%!|kX!t,/l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\;l!z\8l!z\\!#8GE4!%<y%3!%<yH3np+03m!te$!#8GF42!#8GLn!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K;o!|K8o!|K]!t'-40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA:40!zA740!zAZ!#7dF!%Hj%4!%HjH42p+041!tc$!#7dG6!#7dK42!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|0;3!|083!|0[!t%/4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~;4!y~84!y~X!#7-F!%S\%46!#7-H6p+045!ta$!#7-G:!#7-L6!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m;7!{m87!{mY!t#/8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc;8!yc88!ycV!#6PF!%]6%4!%]6H4:p+049!t_$!#6PG>!#6PL:!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R;;!{R8;!{RW!s}/<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH;<!yH8<!yHT!#5rF!%fS%4!%fSH4>p+04=!t]$!#5rGB!#5rL>!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{7;?!{78?!{7U!s{/@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,;@!y,8@!y,R!#5<F!%p4%4!%p4H4Bp+04A!t[$!#5<GF!#5<LB!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt;C!zt8C!ztS!sy/D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj;D!xj8D!xjP!#4^FH!#4^%F!#4^HFp+04E!tY$!#4^GJ!#4^LF!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY;G!zY8G!zYQ!sw/H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO;H!xO8H!xON!#4$FL!#4$%J!#4$HJp+04I!tW$!#4$GN!#4$LJ!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>;K!z>8K!z>O!su/L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x4;L!x48L!x4L!#3JFP!#3J%N!#3JHNp+04M!tU$!#3JGR!#3JLN!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{;O!y{8O!y{M!ss/P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq;P!wq8P!wqJ!~lGT!~l&R!~lIRp+04Q!tS$!~lHV!~lMR!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`;S!y`8S!y`K!sq/T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV;T!wV8T!wVH!~6GX!~6&V!~6IVp+04U!tQ$!~6HZ!~6MV!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE;W!yE8W!yEI!so/X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;;X!w;8X!w;F!}XG!'K:%4!'K:H4Zp+04Y!tO$!}XH^!}XMZ!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&;[!y&8[!y&G!sm/\!vx;\!vx;\!vx;\!vx;\!vx;\!vx;\!vx;\!vx;\!vx;\!vx;\!vx;\!vx8\!vxD!|zG!'J2%4!'J2H4^p+04]!tM$!|zHb!|zM^!xg;_!xg;_!xg;_!xg;_!xg;_!xg;_!xg;_!xg;_!xg;_!xg;_!xg;_!xg8_!xgE!sk/`!v];`!v];`!v];`!v];`!v];`!v];`!v];`!v];`!v];`!v];`!v]8`!v]B!|DG!'J0%4!'J0H4bp+04a!tK$!|DHf!|DMb!xL;c!xL;c!xL;c!xL;c!xL;c!xL;c!xL;c!xL;c!xL;c!xL;c!xL8c!xLC!si/d!vB;d!vB;d!vB;d!vB;d!vB;d!vB;d!vB;d!vB;d!vB;d!vB8d!vB@!{fG!'K&%4!'K&H4fp+04e!tI$!{fHj!{fMf!x1;g!x1;g!x1;g!x1;g!x1;g!x1;g!x1;g!x1;g!x1;g!x18g!x1A!sg/h!v#;h!v#;h!v#;h!v#;h!v#;h!v#;h!v#;h!v#;h!v#8h!v#>!{0G!%BS%4!%BSH4jp+04!sW$!%BSG4!%BSL4j!wn;!%=v:4!%=v:4!%=v:4!%=v:4!%=v:4!%=v:4!%=v:4!%=v74!%=v>!se0!%8~:4!%8~:4!%8~:4!%8~:4!%8~:4!%8~:4!%8~:4!%8~74!%8~<!zRF5!%8^%4!%8^H4np+04m!tE$!zRG5!%8^L4n!wS;!%4-:4!%4-:4!%4-:4!%4-:4!%4-:4!%4-:4!%4-74!%4-<!sc/5!%/6:5!%/6:5!%/6:5!%/6:5!%/6:5!%/6:5!%/675!%/6:!ytG!%-n%5!%-nH52p+051!tC$!ytH!%-nL52!w8;!%&>:5!%&>:5!%&>:5!%&>:5!%&>:5!%&>75!%&>:!sa0!$}F:5!$}F:5!$}F:5!$}F:5!$}F:5!$}F75!$}F8!y>G!$|~%56!y>I6p+055!tA$!y>H!$|~L56!vu;!$xN:5!$xN:5!$xN:5!$xN:5!$xN75!$xN8!s_0!$sV:5!$sV:5!$sV:5!$sV:5!$sV75!$sV6!x`G!$s6%5!$s6H5:p+059!t?$!x`H!$s6L5:!vZ;!$n^:5!$n^:5!$n^:5!$n^75!$n^6!s]0!$if:5!$if:5!$if:5!$if75!$if4!x&G!$iF%5!$iFH5>p+05=!t=$!x&H!$iFL5>!v?;!$dn:5!$dn:5!$dn75!$dn4!s[0!$_v:5!$_v:5!$_v75!$_v2!wLG!$_V%5!$_VH5Bp+05A!t;$!wLH!$_VL5B!u|;!$Z~:5!$Z~75!$Z~2!sY0!$V-:5!$V-75!$V-0!vnG!$Uf%5!$UfH5Fp+05E!t9$!vnH!$UfL5F!ua;!$Q675!$Q60!sW0!$L>75!$L>-!v8G!$Kv%5!$KvH5Jp+05I!t7$!v8H!$KvL5J!uF8!$GF-g01ll!ta'g01n?p!'9VR!'9$'HO<O!+r?%g01oSS6!+Tq$1xO2S6OQ2OO3g0203!sp&3HWF!wG%2Q!%r6+5!,Fk$6PO!+vN-2Q2Q!s5,!%v#512Q6!&'K'S6Q!s,%!,Hx%g021B!tD;3O!+t7-2S6SQ2N!s8,!'=0%5qO2S6T!st&2Q!st72OQ4!,=B%4!,=B&g023_S6U!vu^Q3h!+G5'1Rg0256S6Vg025RS6Wg026=S6X!sL-!tQ%2O!uU'O2S6Yg026US6Zg027:S6[Q1CQ6XQ4AQ2Ng027YS6\Q3hQ2Og028;S6]Q1CQ2OO2S6^!tN,!vO&!sD%!t--_O<Q31g028US6`O1g029AS6aQ!s3'aS6bQ1C!s3$:?S6c!s3+]S6dg02;AS6e!s;';lS6fg02<KS6gQ6gg02<kS6hg02=KS6!'V@$2>6S6j!tu,kg02>YS6lQ!s<%!tm-mO4g02?@S6nO7g02?`Q!t;&Q6hO2S6og02@Bf0f2Q6]Q2qg02A4S6pO2S6qQ1J!s9&Tf0f2O2Q6pO3dg02B@!tM%f1O3O4S6ri254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q6Yf0i287__arith!s<$8O4i297liafas!sO%9Q1RQ6VQ6WQ6X!+M3+gQ5KO1S6s!xa%!{5+LO2S6tQ6ZQ!xW1Q6\!x95_Q6sQ2L!xB&!sb%u!x=$!x'$Q!x3&Q!x-&Q!x%&Q6d!vb,fQ!wm$Q6hQ!wc$Q6mQ!wN+!sy%vO4Q6nO7Q6oQ6r!v>%!v2%!v%'tf0!uv'!uk%O@g02B_S6wg02CfS6xg02DBS6y!&C#$O2S6zQ3hg02DbQ4`!|g%2sp!|l1O6S6{g02F5S6|!&Ca%2OQ2OO4S6}O4S6~Q6xQ6z!v:+6{Q!s?$70O2Q4aQ!'DMP5!&dK%5!&dKH5Tp+05Sp+05!&dKG5!&dKE!'DMR5!&\9%5!&\9H5Xp+05W!ub$!u%H!&\9E!'DMR5!&Tc%5!&TcH5\p+05[!ub$!u%H!&TcE!'DMR5!&Mq%5!&MqH5`p+05_!ub$!u%H!&MqE!'DMR5f!u%&d!u%Idp+05c!ub$!u%Hh!u%E!'DMR5j!u%&h!u%Ihp+05g!ub$!u%Hl!u%E!'DMR5n!u%&l!u%Ilp+05k!ub$!u%G60!u%E!'DM&[!'tl05m!'tl&!s0%V!s0'2!s0'!#HC$1!,7W$!+`<+5nO1O2!&Rl'!sF0U!sF,!,;98!+Li+!sM'X!sM2g02FUS71Q!'mY$!sO&1Q4M!so/1YQ4AQ4BQ1CQ!'oI$!sO'O2O1S72!'oF%!s<'S73O2!&T=$!#CY'!s9$2QQ4EQ7!#b<,!#M<G63!xF%61!xFH61!ws$p+05o!xFH5!xFD!w^460!w^A61!w^H!sM'!w^3Q!wY-!sJ$!wYG!sO%!wY%4!wY+!s<%S75!wY55!wY,4!wY0!uH82!uHI2!uHF2!uHK2!uH,6!uH,!s<$S77!uH57!uH,6!yyQ7!yy&5!yyI5p+064p+063!yyH9!yyQ!w7$4!w7I5!w7F5!w7K5!w7,8!w7,!s<$S79!w759!w7,8!yW>!sl$6!twF6!twK6!tw,:!tw,!s<$S7;!tw5;!tw,:!y-O;!y-&9!y-I9p+068p+067!y-H=!y-Q!u[$8!vfF9!vfK9!vf,<!vf,!s<$S7=!vf5=!vf,<!x]2!tN/:!tNK:!tN,>!tN,!+'5$7?!tN5?!tN,>!x4M?!x4&=!x4I=p+06<p+06;!x4HA!x4G!v=/<!v=K=!v=,@!v=,!s<$S7A!v=5A!v=,@!}B3!t/8>!t/,B!t/,!&_'$7C!t/5C!t/,B!wDK!,Dj%6!,DjH6Ap+06@!w}$!wDHE!|RJ!uv8@!uv'!us,!s9&!up2!sE+A!sE&!u|%!sx5!sF&!s&$2!sf6B!sfBB!sf,!v{G!,C-%6!,C-H6Ep+06D!w\$!v{H!,C-D!uU2D!uUBE!uU,g02Gc!#`a^5I!#Zo/5IQ5!,m[%1M!/#I$7D!#dg$7E!#Ze85IQ7D!#ZR%7DO2S7FQ5KQ1x!#`&&!sc$G!#Zfcj!t/,H!#Zq+!t+%I!#ZqB7E!#Zq3>Q3^!vR%g02I:S7!{H%C!#Yx%5Ig02IW!#Zk>!#Z9%KO3g02JcS7L!sh&7K!&t,$=!zz'!'xn'2K@S7MQ1<f0O2S7N!w1%7NQ4<O2O2S7Op+048f1f2f1f!y>$i2:2Hx!yD$:!s+$2Q1=Q7O!+CH-6J!+CH0!sQ$1122g02Kj!zC$!y/++06Hp+05<!#kQ,6IQ1vQ5KQ2R!sF$!+CQ$2M@!t&$!sa/Ip+05=!sa/JQ1[!x_$!'3F-Y!sR$!zd$5g02NZp+06K!so/Jp+05>!so/!&_W+qO2S7PQ5!,Dg+!sl$P4!sP&L!vp+!wU&!+lc&6KO1p+04VO7!s~,LQ22Q5G!|n,K!|N$5g02QA!sJ&M!sx<L!sx%W!sx/MQ1!+@v-~O2S7Q!uz&!&|;,!}o4L!#5-,5g02RM!sw&N!tM<M!tM%X!tM/N!tM1uO2S7R!x+$^!s\,!uX&SZQ2F!xE&N!sr$6MO2S7SQ2OO2g02T<S7T!#8,%!s<%3g02T_S7U!s6&2O2Q7U!sm,O!sm%!zz$OO2Q2qQ!sh+!sK+P!sK%!sF$O!,fXDp+06!#c3%6!#c37qQ1Bf2g02U<S7VQ!s%1!s\%1TQ7QO1S7Wg02V>S7X!wY&!w\BS!w\,S7!zw$RO2O2O3Q1\Q!sk/!{E2S!sX%Z!sX0TQ7RO1S7[!s`,!w\+!-BU$7\!sW/23!sO$G!vX$U!sO1]!t$0w!sx&!w%+S!w%%!sG&S7^!t~,!|E+2S7_O3Q7^n010!s#$20101!#:TE!#fZB1!x`3Q!t]%P!x`&S7`g02W;S7ag02W\S7bg02XdS7c!{,&Sg02YjS7!s3$Ug02ZnS7e!sz$sQ!,ZU%!s0$Q2J!s9'!+4z&!s=%!{i'!sC%+06Q!s@&!x`B!&~[$2S7fO1S7gO2S7h!s`,!xU2R!sQ%i!tC'U!sk/S7j!s>'^!s>1k!s>'R!s;&!s6&!t++31Q1CO1O3S7l!/#O2O3!}<$[KS7m!s0$\RS7ng02]US7oO4S7pO3S7qg02^YS7rg02_aS7s!'-U6!s%^6sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?Q1~Q5KQ!uW+!s=%@O1S8AO1S8BO4S8!yN$7bQ7rQ7sQ!so%DQ1Z!s`,!sS%EO1S8FO4S8G!sX%g02`iS8Hg02b1S8Ig02c7S8Jg02d?S8KQ8?g02eGS8LQ1uO1S8MO2Q1dO2S8NQ1mQ1!&zv$!/?/$8OO3S8PQ8IQ8DQ5qQ5eO3S8QO2S8R!tq&8HQ!sH&!uQ%!sH$SO2S8T!u;,!t&%3!#rh%8LQ2OO1O4S8U!u,+fOS8VQ33g02gWS8W!sL'!sT/X!tB-SQ!tV%Y!t4-?Q1u!v{1!v?$ZO1S8[O1S8\O4S8]!sl-IQ8JQ!v5$Q8LQ1!sP$^O2S8_!v3&`Q1mQ!u~%aQ!uN%b!sf-a!tT&c!tT-`!ub:d!tF07sQ!y2%eQ60Q5gO3S8f!t0&g!sP-f!t0&h!t0-!sY%K!u/$DQ8LQ5X!~8$8iO4S8j!sP05c!sP0!#c1$S8kO4S8l!sz15!sP17!sP%mO4S8n!sz1]!sP1!&xb$8oO4S8p!sz1<!sP1>!sP%qO4S8r!sP1@!sP1C!sP%sO4S8t!v-'X!x[1ZQ5G!vg$!w~$uO4S8v!xK7DQ8MO2S8w!xC&x!xC,y!w9&z!s^-y!w9&{!t<-x!xC:|!ti7D!zF0!z9%}O1S8~O4S90!sY'VQ33Q8WQ8~!u;$@O1S91O4S92!u;:LQ5qO1!}g'93!u=+94!u%%95!s`,94!uQ%96!th,!sY%!u=597!u=3!tI3^O2S98!tG&9!tG,:!tG&;!tG-:!tG&<!tG-9!tG:=!v^95q!v^-}O1S9>O1S9?O4S9@Q31Q7bO1O3S9AO3S9BO3S9CO3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9MO3S9NO3S9!uA$PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`O3S9aO3S9bO3S9cg02hIS9d!#>r&Q!#H7$7hQ7hf5g02iWS9eQ1CQ7hQ1C!#FG&Yf0O3i2;1zpB012;S9f!#RF%!#N`$!#QA1g02j5S9g!$1D$jSS9hQ1Cf2O2S9if!#Q`'O4S9j!#QeGg02k1S9k!s1&TS9l!tH$3O2S9mQ!s4&!/SP%2S9nO3S9og02l7S9pQ9o!#R/Ai2<4__x1!uT$<i2=4__x!#B{$=S9q!u\&!#ZS&f0f!t4$rQ9rO3pB112<!s+$=S9sf0!#AX5T!#G:&S9t!#B%+O2!#SJ$i2>;!$23%_de!$2o$>S9uQ6N!wM$bQ1cQ2ZQ1xQ4A!$28$9vO2S9wO2S9xO2S9yg02l^S9zQ7hQ9xQ6W!#^`,hO2S9{Q2!st$!sV%|O2S9}Q1IQ!s?+!t5/1!sK$~O2S:0O2S:1O2S:2g02mAS:3Q9{Q9|Q9{Q:1g02mj!s7${Q6]p-0Q9{O2O3Q6Z!vT&2NQ1Cf0!#Sr%!s4$!x5%nPS:4Q2N!#TH%1i2?1y!sM$?!sS%S:5!zX%!#X]&hO2Q9xQ:0g02nnS:6!w_'!s%/b!t=/!s1:b!sS&!s~$g02oTS:7!tg'307S:8Q1b!tg&4O2i2@1m!sc$@i2A1n!s1$AQ1cQ1c!#Z6&cO2Q9wQ9~Q!tf82Z!tfE2Z!tf/Q!ta'Q:8Q2Z!t\,!tW%!tR'xQ1xQ7GQ9vQ1xg030[S:9!#\G%!s%%4AQ4A!tA:6[!t;&4Af0!zQ%!wA%:Q!#\d$7GO<S:;OBOBO<O6S:<g031@S:=Q7fO1S:>!y}'gO2S:?Q:=Q4DO1S:@!s?&4EO2S:Ag031eS:B!/Yn':C!sG&1vO2S:D!s4'!sB$E!s4'zO!-P9/S:Fg032Vp!$Dp':GQ!+tE$2O!s7$!s1&6OO2S:H!sb1Ig033GS:J!x%$dO2S:K!$AJ&cO2S:L!so'dO!$Ac'!t^$M!so1N!sN'!s\$OQ6Vg033oS:P!t$%f1O3pB0000i2B2Ha!vt$BS:QQ!sS$Q:E!#Op,BS:RQ!tb%3!v%$SQ!tW+3v!tW+3w!v%3T!st'!tD$3v!tD,!t>'U!sH&!ss&!sh/!sF$V!tF&1ZO2S:W!tF,1Z!tF+2X!tF3X!tF01Z!tF5Y!tF0!sh0!sF$Z!tF&4\O2S:[!tF,4\!tF+4]!tF3\!tF04\!tF5]!tF0!sh0!sF$^!tF&5qO2S:_!tF,5q!tF+6T!tF3`!tF05q!tF5a!tF0!sh0!sF$b!tF&2`O2S:c!tF,2`!w-,a!tF3d!tF02`!tF5e!w-1a!tF3f!tF'SO2S:g!tF-S!tF,!uf4h!tF1S!tF5i!tF1!uf4j!tF&!#9:$k!tF,9~!tF+:0!tF3l!tF09~!tF5m!tF0!sh0!sF$nQ:B!/dW':o!tn'2O2S:pQ!#3\'28!tI3qQ:BQ!'N]&:r!y+'tO2!s\,5u!s\3s!s\$!'N9%:t!sN'x!s\0y!s\3uQ:BQ1[!s\&v!sN&1[O2S:w!s_,1f!s_3xp-0!s%%!#9W5!#9]%sQ6`g034SS:yg035?S:z!#:u$5hS:{Q1CQ5JO2S:|Q!s?$Q!s:&IO2S:}!s:1FO2S:~!s4&3hO2S;0O3S;1!#YG$36QS;2O2!tC%Q:y!sd1KO2S;3!s:1GO2S;4Q!sm%5O3Q!sf$!#Dm%O3S;6O3!#o7'9gQ1C!s+0!#Dg%f8!s<'hQ1Cf6O2S;7f8!#E-+O4f2!sY@8O2S;8f4!sY/O4f1!t<83!sa07O2S;9!t</S;:O4!t/+!t?-!sV$5O2S;;O4S;<O4O4!#Fn&g037=S;=!#Fs8!#qq?kg037aS;>Q9n!#FW%S;?Q3bQ6gO1Q!szYQ;>!#Gn&4O2S;@!t$+A!t$`9k!s+$nQ;@O3Q9p!s7'!t9$6!t9$B!s4&2>O2O3S;C!tI+D!tIBg038HS;E!ugV!$U`'2!s%O!'X}Q!$\^$!s$_S;FO2S;GQ;>g038lS;H!v],2{O2S;I!uC&4`O2S;JO3!v]+Kg039OS;L!v#7f:O6S;MO7S;N!xPC!w$X!yi%m!t\+O!y?HmQ;CO3!ue%:3S;P!wt-cO2S;QQ10Q!,[K$S;R!t++SO7S;T!u?~!|&%qO2!tA+UQ!vx:;O6S;VO7!t\~!t\%h!t\-W!t\;<O6S;X!t\/!tE]!#SO&S;Y!x<BoQ6lQ!x+%;QQ1<O3S;Z!sd&O7S;[O8!s$/!#TH:pB012<!s+$=i2C4__x3!s4$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__x6!s4$Fi2G4__x!sr%Gi2H4__x8!s4$Hi2I4__p!#UP$Ii2J4__p!#Ls$Ji2K4__p!t>%K!#<jEQ!$a$$2S;\!s3&3O2S;]!#V8+3f4O2S;^Q1Yf8f9O2S;_!$1J';FQ2Ff6!~#$O2S;`f;!$0~,!s`%aQ!+hv$4Q1Yf:f;O2!,>O&;b!sS/:O2S;cf>O2S;dQ1IQ;cf@!$1t-1Yf7!#;M$e!#Bp$;e!-tT%S;f!#?]-!s+D!#XL'!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0Q3~Q4=Q4^Q4FQ4E!#}S,!$+X%!#s++k!#5j$g!#YZ5!'hh$2O1S;h!#YZ+fHfVfZp!'+g&9p!&fS&QOB!#Yt&L8__sat209!s8$Li2M!s8&1!$-d$Mi2N!s8'1!s8$Ni2O!s8'!#Zd$Oi2P!s8'3!s8$Pi2Q!s8'!$/L$Qi2R!s8'!{L%Ri2S!s8'!{X%Si2T!s8'7!s8$Ti2U!s8'8!s8$Ui2V!s8'!u&%Vi2W!s8&2!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8'!u&%`i2a!s8&3!u&%ai2b5cstr!s5%bi2c4cst!~u%cO4O3O6O8Q2bQ6a!-c]$;iQ;iQ!$>O%?Q;iO1S;jg03:VS;k!#cl%T!00n&3;VS;lQ!#{i$VQ!#{daR!s@&7Y!s/'Z!s/']!s/'\Q!#zU-SO1Q!#z<8Q7mO3Q7nQ7oO4S;mQ8?O2S;nQ1~O2O1Q5KO4g03<ZS;oQ;if0O2S;pO!$vU'3=<S;qf0O1Q;lQ;mQ8BO2O3O2i2d2bspB012dO2S;reQ!#~p+Q7pQ8CO4S;seQ7aQ7bQ7qQ8GQ9bQ!#gJ,!$3W$7iQ7if8Q!#gE%iQ1!#gE'Zf0O!#5|$;S;t!#g@%9qQ9sf0!#~5%TO1!$%},!x?$!y-%>S;!#co$i!#by$;vQ9z!s4%!so%!#6v'!#6y5!#K?2!#L-'~!#K=/!#lb%O2S;w!#KB%xO3S;y!#KG%S;z!sq3;4!sh1lO2S;{!sc&|O3S;}!sa&~!sa&!s/,z!#L?+!xL&!#L@6!#JF&2!#JF%4O2S<0O4S<1!#KN95Q;;O4S<2f3!#KC,<3O4S<!#Jv'!#GP<>9S<5!#?nN!#C8Jg03>]S<6Q!#Eo'1NO2!$rC&\O2S<7O3S<8O3S<9Q;>!#CV&mO2S<:!#?9&<;O7S<<!t\<!#@l87O6S<=!twA!tC%!#?s+0Q4[O1O3S<>!tK+?O7!#C7x;G!tK$!#I,,1OO2Q!#Hw-<@!uT;8O6S<AO7S<B!tjZ;O!t&;9O6S<C!ukE!#OEH!uQ&!0D;%2S<DO3Q;>Q<8!u\+E!u9D?!#GXy6lQ<D!tV+FQ;MO7S<G!t<,[!#EbR!#EZ$!#ER$!#EJ$!#Dp$!#Dh$!#D`$i2e4__p!#Ex$e!#4v=g03?@S<H!#CE+0O2S<I!#Cr%0Q2Zf3!|X$O2S<J!|G&KO2Q1If5Q2QQ<JQ4]O2S<L!$Nb,!#D~$5!#D~&<Mf7O2S<N!t5,!s=$!0,=&Q1Yf4f5O2S<PQ2Zf6!}r&Q!#jr&!sB%R!se$NQ2Of7O2f=!#E'16!t3%!#b=%<S!#E'%!#Dzi!#Dh/!s+$ef0Q2Q!#:G$!#<T$T!z>%TQ47Q4^Q2QQ4Z!$<q-<U!#E'%!%1A&!sc&!#:F3p+03Fp+03^p!'|k%5^p!$vx&bO?!#:d-!#@%+!#?y-;jQ!#?l2!#=6&DO2S<VQ1Z!#=v'Q!#=g+Q!#=b0F!#=b$!#=\'<W!#=\3GO4S<X!#=\-RQ9ag03?ZS<YQ7RQ7P!$IG'eO2S<!+U2/!s>$4efV!#}m+!$P,2!#:D$!v_$[!#9c+!}FV9mQ;>!#UE+!#8Z%uO2S<\O3S<]!}_+^!#7}A]Q6l!so34;O2S<_O3S<`!#P}'!~0A!tN$IQ2Qf0!|}%!t[%aO2S<b!{+$a!s>%!t&%c!{6&12<f0!vc+O1S<d!#@f/<eQ!$P~0Q7R!{|%7R!$JQ/4kO2S<fO2O2eS<gfj!wK=!wA-!w&U5qO2S<hO3S<i!w&+j!v:E!v7,!sh%!t}$l!ux'p,1SO1!up/Q2!-g3$7PO2S<meS<n!uHf!uB2!{&$oO3S<p!ua63|O2S<qO3S<r!ua&!u^G!u\&!t&$s!s3%!sp%t!x`,!uf8Q<Z!|l'4!sd$u!x:$vO<Q<H!t#%Q;l!}`$NO2S<wQ8OO2S<x!s?-!~p$y!w&&z!#79&Q<y!t_&{!s4$w!#8L%!te$}O2!~h4RO4!~e/TQ9`Q!~`&!,m#0!s|%~!zF/!s2/fVQ<g!~o?!zJ`1~O2S=0O3S=1!zJ'=2!zJO!sh%3O2S=4!wb%Q!}71!}11QO2eS=5!uEe!z-%!#3c'!ymH<sQ<c!yY'!tu6<~Q<f!to$6!yH+!y20?O2S=7!uj&8!y2+=7!x4%=9Q<|O2!x|6TO4eS=:!y#-UQ9_g03A1S=;!sQ+!xf,;Q7R!,`m$!#N<&!vKB!#Eej3O6S=<O7S==!#Bv+O!#BlGIS=>!#B4&IQ<If1O2S=?Q;\!#??3IS=@f0Q4=!#\T++03fO3!wY/S=A!y>&!$dR`!#EO$_!y@B!$$}&;O2!$dD&!s+$9S=B!#Ra1!uX$!#=15!#P5/!#Pu;iO4f2!#PH,=CO4S=D!x8C!#PCQ!xL94O6S=E!|hB`!|h$:!#=M+!t2Q5O6S=F!t2H!#O^&!#O[]!#Ns<6O6S=GO7S=H!t&+!tcF!#QV-5TO1O3S=!$jh&!#K]O!#KK/!yR3<HQ1If2Q2QQ<cQ1m!#JN%f3!s8&4]O2!#Jb32!#Jb&=Jf5O2S=K!#;s%2!#AJ$=L!,h7+!u1$2S=M!#Ik3!#IS0!#g'2!#Hy'!#B0'2Q49!#Hy%!}b-Bp+03^O7!}g1NQ<eO:!#HNMNO2!ut%!-rr'!#HP>!$Ic%2O3S=O!#HX+!#6m3UO4eS=P!#6m,XQ9^Q6^!s|'!#7u$!su'S=QQ=QO3!sn4X!sn$R!sn-YQ9]Q!%UFa!$L%%!$sk1!s=,O!%OT/7DO2S=S!%OTK!$t$$7F!%OIh7H!#65B=S!$sK2!$v:2!%Qv&7D!%P:$=T!$v2>7F!%Qg&!%Q\c!$ui%!%QQC=T!u93S=UO@S=VQ6wQ70!$uS'!%PH'=WO2S=X!#=3/!#8c>!#8S3!$-X2hQ1Cf3O2S=YO4S=ZO4!$Mw/=[!#8mY!#[|H<qO3S=\!#~h/!#6&F!$-w'O7S=]!#^YZKQ=FO7S=^!sg+!uCW!#KG/nQ<hO3S=_!uCH!s[,oO3S=!uQ$!#G6,a!#8GQ!#\~$I!y,0!#KE&f1!#L9$=bf0!#Dn$<!,~\$2S=c!#8;/3!#8;'df4O2S=e!sk,2Q5eO2Q1Yf3!#Ko$=f!#\&'3!#Eb%g!sO%1~!#9?$!#[$EIf0Q4^!$}k&!#Ed+f2p+03_O6!#8:-i2f2A!$RC$f!tg&=9Q!#MG&<{Q=8O2S=h!#7D5Y!#M10]Q9\!#oN-!$w\$7kQ7kf4!#oN&!wh$!#oN%\!#oN+!#M,g9p!{\/!xS?S=i!tV+f0!tU%1!s>$jf0!$oS+!+og$=k!#QV16NQ7kQ9xO2Q9z!s1%!u6H!#IQS!ugC6lQ!$+3'S=lO7S=m!}2+=m!{QCQ!#IW&Q2Nf0Q2aO2S=n!#@:$;\Q2Nf1!#bM2!#ZC$=kp+05]!#t#0!#`AMnQ1u!#`6E\!#`60!z>4]O4eS=o!zA-bQ9[Q<YQ22Q7QQ!#T;?!wwH!#_ukZO2S=pO3S=q!wv+r!soA=qQ6lQ!#_\]!tB$sO2S=tQ2NQ=!#S;$!#S=9S=u!#_E2!/Fp$NQ22Q!#_4&=vfVQ=5Q!#S^,!#S[+`O2S=!#Z$%=xQ!#S^&=9Q1YQ=!#Y_%=y!#S^7b!x9$z!x9-cQ9Z!x9'PQ!#e5:=vfjQ<nQ!#[a,=x!#4l/yO2S={!tA6c!#4l0dQ9YQ!#Tq9!-fM$cQ=AQ=BQ=NQ=u!#GCO`!#GC;!#F|?d!v3$|!ts-gQ9X!#F4bh!#F/3h!#F&'2O!#E}%}!#E}9hQ2OQ6^!#Eslk!#EsI}!#Es3!#C`$~Q6wQ6~Q=WO2S>0!#CO2!#CL3j!#B^|!#z2%mQ;JO3S>1!s-&2!#B?/S>3!#@RJ_!#x@$>1!#Bz+>4!#|A|!t6+S>5Q=EO7S>6!#CO_!v42!$$N%IO2O3S>7!#hG&g!s6%8!#C{/=0!#}d'!#5{A`!s^,!sz+60O2S>9O3S>!$%D'>;O7S><!#UOQ!#U=-!#5B$2Ff0!$IQ$>=!s-&>f1O2S>?!#DG'4;O2Q>=O2O2S>@!#D;/1!#D;%f3O2S>A!s~02!v;$S>B!,$W$>!$@0$!#D#%Q2QQ=gQ1YQ>B!uW$O2S>D!#UjB!#U^%!#UE&,2sp!#D3&5!#8L-!s+$f!#7x3eO2S>E!t]&F!#7x1>E!w/&G!t[%H!#4n3gO4S>I!#6c-hQ9W!}Y|!|hC!#M-$!|]0J!|]C!{ib!{=%!#L++>;!#\jS!zA/!yz%=b!ys+KQ!yZ+>CQ=fO2Q!y'J!$CS'ft!#[G$5S>L!y%/!s}'F!#<<->GO2S>M!#:J5h!#<<0jQ9V!#J&-!&gI&Q5xp+01]!#J,%5xQ!#J,'5x!#J,o!#u61X!#3m$NQ9pQ>N!#JCG!ti,!#tu$XO2S>OQ>O!#JL&!#tk76NQ5x!#J;'!s1$!#J;~!#J;9<rQ;>Q!$T>+>PO7S>Q!{U,!$Q&[!v[-!{`@N!#Kd/O7!#KSMQQ<t!$M[$>RO2S>S!$/8/1!wP&T!#@A$>T!#Kj7!{F$+04:O2S>U!wh/!$,1SeO2S>V!#6s$!#KyBi!#KyAjO4eS>W!|8-lQ9U!|80!&hQ%Q63p+01Y!|8&63!zM,63!|8x!#;x$X!|0$X!|0W!#8]$YQ>Y!|0C63!|0+!s1$!|0_!{<iX!{<IX!{<V!z~4!vF%!$wx%>Z!z~6Q!zq[>VQ5c!zfFk!zfBl!zf$[!zf-nQ9T!zf0!&he%Q68p+01U!zf'8!zf-8!#7x}67!#7x$\!zn$\!znX7O2S>]Q>]!znD8!zn,8!zn~!znM\!znI\!znh!vF$^!zn&^!znr65!znFm!znBn!zn$_!zn-pQ9S!zn0!&i_%Q6;p+01Q!zn';!zn-;!zn~6:!zn%`!zn$`!znX:O2S>aQ>a!znD;!zn,;!zn~!znM`!znI`!znh!vF$b!zn&b!#6^r]!znFo!znBp!zn$c!zn-rQ9R!zn0!&k7%Q6?p+01M!zn'?!zn-?!zn~6!$xL$>d!zn$d!znX>O2S>eQ>e!znD?!zn,?!zn~!znMd!znId!znh!vF$f!zn&f!#6^r<!znFq!znBr!zn$g!zn-tQ9Q!zn0!&mE%Q6Dp+01I!zn'D!zn-D!zn~6C!zn%h!zn$h!znXCO2S>iQ>i!znDD!zn,D!zn~!znMh!znIh!znh!vF$j!zn&j!zns@!znFs!znBt!zn$k!$2W0PQ!$1y/vQ9O!{$/!%u^$7jQ7jf6!#zN&j!y:,7]!z}4=iQ!#y$$U!#y$/>l!#y$5j!%O`3GO1S>m!#Zh$n!#yC%jQ>n!#^`'!$?IB=C!$,3-!#VICO!#gc|!$d~/]!$d~1>oQ=E!$=o[!$?%B!#{N%!$=D,1:O1!tL-p!%&JD;OQ>p!#`%$!$=oU!$=f/IQ1IQ=J!#f_$q!$aH%Nf2!0t-&1IQ;]Q2Nf3!s8&!#`;1!$=2=!$_A,>lO2!$'j&Q>lf?!$^V&5`!$<y0!#}+P!$^<%G!}1?u!}1Bv!}1$r!|w-zQ9NQ<YQ1v!#}+$!#we%!#}#/!$Y[H!$D&:!$]0G!$Vy'!#|9I!$\['<tO!$\Q,!#8`4S>s!#5x$!uO$1!%OI%1vQ<uO2O2eS>t!#{}=xO2S>u!#{}$>v!#k'2!,mp%>wO!#{}6z!w2$x!w2-{Q9M!w2'PQ<Z!w2&!#{x&jQ>t!#{x3>v!#fb/wO2S>y!t<6{!#fb0|Q9L!#{x,!t1$3|Q1vp+037!#5x&>Q=@f0Q3~!#_x+!$OC0>z!sQ&!xf3!$OCVq!#>6A!#{'%3|!$OC3>{!#6u-!#6x<!$N_r!$NDCrQ!$NDH!$N%C!so%!$N%N!$MGK!t%$!$M4~QQ<t!$M43t!$M4+!$Lp,3|O2S>|Q!$L`[!~?$2Q3z!$;H'p+03V!$LV6>}Q>s!$+9Ox!$+9X|!~G$~!#@^0K!#@^/90Q9J!%+V/!&9j,RO1!s0,f9!#@l%!sB,!#@s'!%/@'!%+r,?0!#@}2!$r7'!#5^0?1Q6N!s|-9xO2S?2Q9z!s;0!#@n5!%+k3g03BFS?3!s1&o!s-%CP!$zn&?4Q;4O3S?5Q;x!%Q/3!#A^1!#Ad%Z!$Ye-!$G}/?6!~3C!#A:@!$$r&9n!%M'$6k!#?d&?!#A,Z>o!$G4$?8!sgC!#ATRi!#AT-?9!#DCv!#74$!$-s+?:Q=GO7S?;!t<+=m!$}vY!#BT6!z},F!%r+$!&5{$?<Q=e!#B\%TO2S?!&Da$N!%B]&?>f7!#Bq%aQ2Nf4!%Ai&??!#Bt7!#3L6C!#C$1<T!$Gb'!#Jt$!|:'!$&W$^p+05a!$zP$9!|K/!#C/L<V!$A5H~!#C/0S?@!#3]290O4S?A!#=k,92Q9I!}V9!#;O2!|BE!{bE!{CE!#;3:G!{]BnQ!%Qd/?BO7S?C!#:mH!$J%%!z|,D!zgo!zS%1If6Q2Qf3f!z-$EO2S?F!x5%f3f4O3S?G!z<V!{B$!#7h$2!zFEbO8S?H!zD/!y_'!#Eq$~O2!s1&9!$_S$?I!yY42!#DC/95Q9HQ<YQ7P!#EV9!#I]^j!#?mAi!#I]WlQ2NQ<k!#I]D?J!sV$mQ2N!uS$!#IT%?K!#Gx3!#IT'93O2S?L!#IT$?M!#H6-1YQ?L!#IT$?N!#IT695!vy16Q9G!vy'!#M]<?K!#K23?M!#Jt-!t;:6!t;17Q9F!#IS57P!#IS$>zQ>{Q>}Q?J!#A5N93!#A5W97!#K@0XQ9E!#A20;Q9DQ<YQ1[!z5u!$N#I!z5R!$Mk+!z5DO!#Pl-[O2S?PQ2NQ1[!zA,Q!zA>9O2S?R!zA&S!zA3R!zA&T!y+8;!y+1<Q9C!w,'!zA>Q!zA5S!zA0!t;9<!t;1=Q9B!#Pn6[!zA3O!zAP9!zAY=!zA4A!zA1!&8R'!$]Z/!&Y^/!s/+f7!#HP%!s@+!#@P'!sI+!#bJ:!%;A'!#bA3!ss+!#hj&!s7-!#R;1!#At3!#HQ5!%N>5;{Q;xO3S?UO3S?V!%N-&?W!sa&?W!#HR+!#HT3!%Lw;3!%Lw$?Xf5!#Hb+O4S?Y!#Sqp<=Q<;!#SG<<AQ<?O7S?ZO7S?[!#@$Y<@Q<CO7S?\!sgZ;O!%FN$?]!#Io`!$MT$@!#KZ$!%I0/?^!tiDA!u3Z?:Q!%jH/!#I\+O!%HXm!s+$ei2g4__p!%gJ$g!{AB!#VH$5Q!%H5&6Q!%H&$S?_Q1IQ<Mf8O2S?`!s3$Of:O!$je&5f4O2Q!%G\,6O2S?a!#Jg+!s6$bf>!#Jg$?aQ2Nf6!%GM~B112e!s+$g!#K6%7Q4^Q<UQ46!%G11!%G++!#4=$!%G1I@!#3`-!#K_O5q!#K_D9?!#gh@9@O4eg03CnS?c!#6\$O2S?dO6!s$ig03DOS?e!tB/!&Ih%CQ9cO3O4S?feQ?fg03EVS?g!tS$!tr'TQ;mO3S?!&R\&9@Q!&JN1!&J`'!&K5'!&KR+!sJ+!&LM&!&Lz'!&M?'!&N&'!&NU+!&Lq'!&OB'!&Oo&!&P4+v!sS4!&QZ'!&R5&!&Rh'!&SC'!&Sv'!&TQ'!&U+'!&UI+!&U|'!&VQ&!&Vn+!&W_'Y!tL4!&Y>%Q!&Yk'!&Z>+!&[`%Q8C!#;z&O3O3S?i!%dz6!s$SS?jf0O4Q!xO+TQ;mQ?jO4S?keQ?kg03FdS?l!zZ$=!&eg%WQ1SO2S?mQ1T!y+$!'4>-!sK-XO2S?nQ1\O3S?o!sG6`O2S?pQ1oO3S?q!sG6sO2S?rQ1wO3S?s!sG6yO2S?tQ1|O3S?u!sG520O2S?vQ2!uc$w!sG67O2S?xQ2:O3S?y!sG6=O2S?z!1jG,S?{!sM6@O2S?|Q2AO3S?}!sG6CO2S?~Q2DO3S@0!sG6EO2S@1Q2KO3S@2!sG6MO2S@3!tX/@4Q6VO2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2p+06LQ?lQ?oQ@>p+06H!s4$qQ@=p+06D!s4$sQ@<p+06@!s4$uQ@;p+06<!s4$wQ@:p+068!s4$yQ@9p+064!s4${Q@8p+060!s4$}Q@7p+05lQ?lQ@0Q@6p+05h!s4$2Q@5p+05d!s4$4Q6Vp+05cQ1R!&3]$!s$5!v6,!z>$Q!%o;'W!%o;b!sW'!&ky/9tO2!s>,!&kW1TO1!sD+>l!s/&=!&k60T!%o_I@?!#V7$!|Y0?n!uY&@?Q98!sD4p!sD,8KQ99Q8LQ1mO1S@@O2S@A!sW4r!sW-w!sD4t!su08xQ!sm%B!sO4v!sO-_!sD4x!sm1`!sm&C!sO4z!sO-DO2O1S@!1yj/?|!sG-?!se4~!sD,@@!sD3@1!sb-e!sD43Q!t9$6V!#oz$!s$5S@EeQ@Eeg03G?Q@?!}9&sQ6y!#j}$HGS@FO2S@GQ!'^@$@FQ1QQ91O4Q2sQ!s=0WQ98!s=6_Q@A!s=6rQ8w!s=6xQ@B!s=6~Q8_!s=526Q@C!s=6<Q8D!s=6!v~$!s=5BQ@@!tA6cQ8e!sT6L!t&%31Q@GO1!{X7O3O3S@HO3S@IeS@JQ@IQ?lQ1IQ3zQ2!'oA%!&9NR!s%~!s%&!&wL%!&9a>@KO1S@L!sNC!s$AS@MO1S@NO2S@OO2S@P!zp$!$8^&2JO2S@QQ2NQ2JQ!sM%RO2S@S!sM&4X!vc$!#5=%7DO2S@TO2S@U!sG'9!sc$!#5P&!si%VO2S@W!t8/!#4e$2S@!sv$!#F3$MQ!uY%YO2S@ZO2S@[!tk0!&{-AU!uX$2S@\O1S@]O2S@^O2S@_Q2NQ@^!xd&@!1|O$@`O2S@aO2S@b!t33!#7$1U!s|%cO2S@d!sr$cQ!se%eO2S@f!v_1U!t\/S@gO2S@h!s\$g!uX$LO1S@iO2S@jO2S@k!sd1^!sd1lO2S@m!sd$l!tB&nO2S@o!s\1R!tu-p!wE$!s8'Q!vk%qO2S@r!wh'6Q2!#WC,!wh%sO2S@t!#>$%uO2S@vO2S@wO2S@xO2S@yO2S@zO2S@{O2S@|O2S@}O2S@~Q?lQ3zQ@O!$,9;=!$,90!#XJ'Q!$B?W!#aM:<Q>PO7SA0!#mlK!';^'!uz$A!${w'A2!#RzG!$r''If1Q>RO2SA3!%5|$!sv%4!#P_3If0Q3z!v5:O4SA5Q?lQ@SQ@}!s/$QQ@R!vLy!#|-@J!#qd/Q=<O7SA6!vvI!$F?%7!$,S'!vhPQ2QQ4`f0O!/~$$A7!{J'Ff1!$|>$A8!$Er0!vw,x!#pm&4A!z/~!z//!ywC!$qj-O7SA9!vaI>7Q6lQ!zN+!zKU2Qf0!0SP&A:Q2NQA8!zS$!vW8!w9$!vZ$O2SA;!vd;O4SA<!zU$UQ@|Q?lQ4XQ@T!~T24Y!%3v'+03b!wO~!wOR!%--%u!&Hb'!#^U,!#3/E!%4B'!wTZ!tG$2!~}%7D!wP:4X!v[>O4SA=!wF$WQ@{!wF$9Q@V!wF3!%eQ0i!wG~!wGL!%_g%!$z\'A>O7SA!&,d+!#6nV!%_5$3wO2SA@O2SAAQ!#6o949!v0?O4SAB!vt$[Q@z!s/$XQ@Z!#6t~!#6t9!$0s%!#6t/!#fu+O!#6GSN!&-h%f1O2!%kr7!$KF'V!#>o%WO1O2SAC!s:$p+05e!$Cb1AD!$,b8!$8=6IOSAE!s1%J8SAF!sK$\O2SAGQ;4O3Q?U!$86H<1!&a?-!#nr'=Y!&aV0!zz[!$-8A;@!$6o39O!$6o,AHO!$8a]<=!&8/h!$TW$7O2SAIQ9m!#mx%6!u7&<7!t~-J!t>`!#=t$A!$DI&SAK!#BLUY!&Xf+AL!#nK_!$93:CQ1If4!$8y$!+=U$!#?B%!%<e$4!%<e&6!#mn'3f2O2Q2Zf4!&7p%!$9:'@Y!#mO?!#mC<!$1}+4^Q6S!#lz8W!#lz$Vfyp+03a!$9E,:!#4U0Q?lQ@bQ@y!s/$_Q@aQ:=Q@\O1SAM!#A\%@]O2SANQ:@Q:AQ:CQ:FQ:GQ:IQ:KQ:NQ:QQ:RQ:SQ:TQ:UQ:VQ:WQ:XQ:YQ:ZQ:[Q:\Q:]Q:^Q:_Q:`Q:aQ:bQ:cQ:dQ:eQ:fQ:gQ:hQ:iQ:jQ:oQ:qQ:rQ:sQ:tQ:uQ:vQ!&ol,!#zpE!&n5$HO2SAOQ;1!#z_&AP!~rB!#zO05!s6&;;!#zP0!%eg35Q=Y!&m`/!sh3!s6,<0O4SAQ!#3`G!&ANZ;K!~_$SAR!#z:\<AO7SAS!sg[UQ!&E:F!sd;WQ;M!sd/Y!#yRz!yj?;\Q1IQ=d!~'$!#x}$8O2SAT!#S$'f7O2SAUf:!sG%AUf<!#y5&!#yI$6O2SAVO2SAW!#xkv!&_&+I!%HN0!&_#&!#Ws4l!#Ws$O1SAX!&^m,Fp!-dW&:p!-FC&RO>!#30,!%C;$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!$lM$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$b!s+$c!#>^;!~^8;4Q!&U<'!~PB!}P'!~136!~Z'7!&x}Q;;f6!#33/6!#?4O!$&pDD!~t^A!&%n\CQ;S!#LIKo!#=+,`O2SAY!#=/'Z!~$fF!~-0!y';<OQ1!$w\&2f3O2QAVO3Q?`Q1If:!#=6&Q;e!&jj%!$ef$<P!u%&[!}c^F!}i/f0Q4@!&i^'!#=E%!#`^&!+WF$A\!}b6W!#bW%A]O1SA!/kp,fB!}g$3ap+03eO<!vV$!#=g0fQ@x!s/$dQ@e!|K9!|B+?U!|7Bi!#GC+Z!&\s-!#GC[<@!$W[$A_!#:?\=G!{2F?!#9:3!$N[h>qQ1IQ;\f5O2Q;]!#8B%;^!$q]G!$NK247!$qY'!#CB'!$19/!xV$m!$NH%!x[/!$=D4Q!#5oC!#M5'SA`!sE&A`!$<}7!&b<CQ!$;DD!$:}D!&[fD!&ZP,!#3Dg!#>FQ?_Q?`Q2QQ;^Q2Zf5!#P|%a!#Ir%Pf;O2Q!#34_!#=q8AC!$7U:!#Sb%!yB8I!#Ie0eO=!~|6kQ@w!s/$hQ@jf@!#jW|p!#^KP!#9$%i!#_2+!#Z^TNf0!2q:'Nf1!st$!wP4!#WJ-A\O2QA\p+05c!#Zb4b!vF$oQ@v!s/$mQ@n!#^X12N!#pn+!#7t%cQ2aO2QAcp+05`!#^i~!#^i,=l!w3Q!#=&'!w'U=n!v|+`!#f{<2OQAc!u};O4SA!$/`$rQ@u!s/$pQ@q!#:IA!#4t$?3!s+$4Q:~O3SAe!$lI?!$b^~!$b^+!$i$,;OO!$a=u!#_^%3O2SAff6O2Q;]!#9bUAC!$`}-!#`/,f5!#3?'e!#9[0!#9n$!#3?$tQ6VQ?lQ46Q@s!#gH27!#47/m!#`r2g!#:LSAOQ!$PK+Ah!#:L&h!#:L7!$OlD!#:Lf!$M&~:!#RT0A2!#RT~!#RT:!#;4'1Yf4!#G[$aO2Q!&ln%P!#R@$Nf5!#rU0!#;@~!#;@-!#]s1!#;@>b!{1%>!#3{0!$<L;!$%0-g03JaSAi!$<L%X!$<LbT!s@&@^!s/'c!s/'g!s/'!$<1&!$&A+!$<$FAjQ8;O2SAk!#L'$Ak!w^$!#@%$!$'O'AiQAjQ8<O2SAl!sO&l!sO>=O2SAm!sO&mQ7D!sO;>O2SA!#8Z$QAn!sx>@O2SAo!sO&o!#f$$!sO8AO2SAp!sO&pQ@`!sO;EO2SA!'Yt%Aq!sO>ZO2SAr!sO&r!#?C$!sO8[O2SA!&JY%As!sx>}O2SAt!sO&t!uC=9!v=$u!sO&u!v='!$<g:SAveQAveg03KeQAjQ!$<`$6[Q1CO2SAwQ6|!&/R%8;Q@NO4SAxQ2sQ!s@0<!s@&y!s@4=Q7DO4SAz!s@4>!sZ&{!s@4@Q@YO4SA|!s@4AQ@`O4SA}!s@4E!s@&~!s@4ZQ@iO4SB0!s@4[!sZ%B1!s@4}!tP%B2!s@39!u+&B3Q31QAwO1SB4!|@7O3SB5O2SB6eQB6!#9{$eQ6Veg03Ln!~B&Y!~BcU!s@&!$8[AV!#_f&O!$H%<V!sD-!#U~'!s_$!s;'^!s;7R!s8&!#3?FQB4O2SB7eSB8QB7Q?lg03N7SB9!$Rk%X!v6&Z!v6cV!v67A^!uu>W!uu-A!';P&Ac!u]0W!#5vIB:Q6|g03O?SB;Q2qQ8SQ33O4SB<O4SB=Q1IQ!uj-!sU$Q!sP&Q!sP&>O4SB?!sP?P!sP&@O4SBA!sP?a!sP&BO4SBC!sP?f!sP&DO4SBE!sP?y!sP&FO4SBG!sP>94!sP&HO4SBI!sP?:!sP&JO4SBK!tL?!+5T&1ZO3SBLQ6pO4SBMO4SBN!s^BDQ1ZQ1uO3SBO!s^&PO4SBQ!t>Eu!+6l$BR!s^&SO4SBT!s^EZQ1MQ5}O1SBUO3SBV!sf&WO4SBX!t~E!tF'Y!s^&ZO4SB[!$@,$B\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBfO2Q?l!#9'%7QO2SBgQ!&rw$2!s[$h!#P<a!&pc,!#|mE!&W&+Bi!#O{O=?Q!#o\'!+Ma%BjO2SBk!#P&7!$2j1kO3SBl!#JK/Bm!uob!$1|,!$2a@pQ;>!&QT,Bn!uoPAA!#GQ%!&|F$!w|&o!ul99!ul5p!#Et2!#?$&!$y~$B:!&xR$Bq!vs&rO2SBs!tB%QBq!tC/tO2eg03PESBu!s_$SO2eQ2qp-0Q7L!{,&B<O3g03QJSBv!{N/7J!sG-SBwO4Q!sl%BwO2!+K<0eQB=eSBxQ?lQB?QBf!{$-PO2SBy!{$$!&#U$SBz!{$~!{$5!'-`'!z}^5qO2!$CQ:!$JY'?O3SB{!x+/!zoc!$J=+!zBS3Q!z0:!$II+!t}$|!|q1}!z-9DO2SB~!u|&!z$'~!z$-C0O2e!y5&8Q!y{7>O3Q!yv;>O3SC1!yv+C1!yv6?e!ys$AQBe!ys,!0ES$7R!'uV$C!%&{$SC3O2SC4!tv&C2Q8O!tv+5Q:=QA]O1SC6!#Hg&^O2SC7!$-G0!$-A-!$-S$!$-GpB!u+,8!|8'RO2SC9!'w\+C!$xT1SC:!$/$=Q!#T`-!z&3!#z;64!s64!$-/1!sU4iO4!s\+!s+%<0!$;6/!#{\1SC;!#cAC!s=9!~5F!$9D/VO2SC<Q<\O3SC=!$?|&!#YjA!t3F!$<:/!4hl&O3SC>!t24OO8SC?O8SC@!tGC!%X&,!#[UP!u$FC<!#:U&CA!$=IG!t9];!$<H'CB!$2:$CC!#7?N!%vD'<:O3SC!'Ml'CE!#]w$SCF!$<YaB!'k4<!#8''3!'C&$CG!+&H$<O!|{'!+7W%Q=KQ1IQ<R!%Nn&<R!'LT&!sg%4!%[c%!#^'4SCI!#^4E!'i9;!$124C2f4!'hJ'Ap+04UO;!#7h,!$0_~!$0_>`!s+$!$0e%g03RNSCJ!#58+K!+o8&CQ1e!%R}$CLO1SCM!s<&!'FD%ZQ1eQC2O2Q6N!sd,NO!+c4'SCOg03RoSCP!sF,QQ:M!#:S+C!+q0%CN!sE$!w]'SCRg03SVSCS!s`,TQ2N!t`&2SCU!sk$!s7$!sk%QQCN!+jE%!sk'Vg03T=SCW!sk,XQCL!u=&C!%UR$!sS'Yg03TcSCZ!sS,[!sS-NQ7R!sS,\QC2!s=&1CQC!1Ok$1xO2SC]!v]-x!v]&^O!+e}%!sN%Y!+GT&a!s^-_O2Q6O!v\/`QCP!sG-a!#mW$!s4&bQ1IQ:HQ2NQ6!s:%!un,cQCS!s_-d!vF$!tZ$2!vT'x!t:$Q2QQ!,_/$!sd-eQCW!sd-fQC!'/'&C_!vP0gQCZ!sO-h!sO,6!27^$!sP+iQC_!s>%Q1Cf5Q6]g03UISCjg03UoSCk!uO'O2QCbeO1SClQ!&s8,!sA%SCmf=Q6]QCjQ!sY&!yK$Q:MeSCnO1SCo!yr+f8O2SCpQ2Nf8!x>&qO2SCr!#tOG!%@W'!#tX';{O3SCs!$&e&wQAEQ1CQ!$Q5$!ux%t!'gM$Cu!#Wo%!+4R1Cv!#=x1!#=C&!$9E:=ZO4SCw!+3N+!$1C&!$18,!$1D0O4SCx!$VAy;!+#d'1Q2{O1O2SCy!#8T'z!$2-$C{!#:`C!s=8g03VPSC|!thUC>!%dv/O6SC}!#:vHC=!+3]+!$R0$C>Q9mO3SC~QCyO3SD0!#KS'SD1!#=2Y!%\pC!tO$C<!&kN'!$]e+D2!#~OK!&4R08OO2!ss&!#Rw'D3O8SD4!#zwl!$G8$3O2SD5QCLg03W4SD!1`K%SD7!#3<&G!#8}'f2O2SD8f4O2SD9!~~+D:!%]|&!#=y$4;!$<~,!s:&!#J4+D!1E~%SD<!#=U-!#=L9!$6c,9Q2Nf;!~j%D=f;!#=I'f<f2fAp+04;O8SD!#sw/i2h2H!%xO$hi2i2H!vO%ii2j2!'zM%ji2k2q!s2%ki2l2H!sb%li2m2H!%rf$mi2n2H!w,%n!sh'o2H!&sj$o!s+$0i2p1q!s1$pi2q2H!#|m$qi2r2H!'%8$ri2s2H!%O6$s!tc't1!%`$$t!#Ou8NO2SD?!%uj&!#M}$D?!vo,O2SD@!#Ou'PO2SDA!#Ox4@!#Ox=@O3SDB!#Ox'DB!#Ox2SDCeQBA!#O{$CQBd!#O{+29O2SDD!tf&28!xW/EQC6Q!#OR~!#OR6!#NqX!#MR~!#MR$C<Q=pO3SDF!#L;2C?O8SD!$;i+!#HW~!#HW-ZO2SDHO2Q!#HK'!#Ghr28!#Gh$8p+04@p+04T!#Gh~!#GhK!$QI&CJ!+PB'DIQ!#GG'22!#GG+28!#GG$!sN+J!#Ci,DKQCP!sA,L!#GB/D!4,$%DJ!#GB0DMQCS!s[,NQ!#G2-!s[%QQDJ!#C\0DOQCW!s[,P!#FX+28!#C[-DQQCZ!sN,R!sN,DJQ2!u0-SQ28!s=&1CQC]QC`QCaQCcQCdQCeQCfQCgQChQ!#D'0QClQCmQCoQ!#Bg:!#A\,!#@YD!#?UZQ!#>bJDFQ9pQ!#>F/!+DZ+!#<;nD5Q!#;x'DHQ!#;d-UQ!#;0NQ!#:^0!s+$!,xU$i!s+$j!s+$k!s+$!#ky$m!s+$n!sJ-!#:-%!s+$!#iW$!#:5$!u\%s!sz-!#9j9`O2SDV!#9j1V!#9j0W!#9j'aO2SDX!#9j4B!#9j=BO3SDY!#9j+Y!#9j4ZeQBC!#9j$EQBc!#9j+6!,Hd%5s!$C+$!#fva!%-=P:!#iVV!%-+'1YQA8!'&u%!x|4!%-&1C!$EMo!%,9K8!#EM/!u]Q!$Z2%QA8Q5g!yB&!u]8!%+{,!u]2!zO9eO2SD[!vW&!zO'[!t3,!#j/,f!#j/6D!zI>DO3SD\!zI,\!#j/5EeSD]!zI$GQBb!#j2,{O2SD^!t`&1z!#A5-_!#A5~!#A5PQ!#A/;!#QJ$Cw!$dB<iO4SD`!#Q^0SDa!#Af~Q1CQ;I!#h/$Db!#Af8c!#90B!$]1[CB!$]10!#dP$SDd!#8zj!#Bc'2!&1V$!#B`,!&Oy$4!#[/$;a!$y}&!#C:'!#d&3SDe!#MVI3~!'1D-Q1zfD!#Bz'T!$JO/!#Bu~!#BuI!+xz&Df!#Bu+1v!#Bu+1z!#Bu$!sN+g!#Bu-hQCP!sA,i!#Bu0g!#Bu%g!#Bu1jQCS!s[,k!#Bu0g!#Bu%g!#Bu1lQCW!s[,m!#BM+1z!#Bu/nQCZ!sN,o!#Bu,gQ1v!sN,pQ1z!s='!#Buz!~F9D`!#t;,Cw!~N3q!#CQ~!#CQHb!#CQ3r!#Zq~Q;IQ<q!#Zq3s!~x-!#Z1$t!#Dtp!#YC13|!#YC+!#Y1+u!#E#Lf0Q3zQD=f;p,1S!#Xz+OO8SDv!tt$!#EB~!#EBCxO2SDw!#EB1w!#EB0x!#=t'yO2SDy!#=w4F!#=w=FO3SDz!#=w+z!#EB4{eQBG!#EB$IQBa!$%'3P!}p&|!$%'$D}!ty,|!ty,!#>/lB!tA'QBy!$$2+D|!#8K0!#>W~!#=x~!#=x+hO3SD~!#=x6!|s,!#<fv!$0'%!#<f'!#<4ZD|f;!#xr'U!#<4~!#<4K!#xm/QCJ!z{+E0!#<:+7P!#<:+D|!#xR%!sN'!,\`,SE2QCP!sA,3!#<:/E1!#<:$E1!#<:0E4QCS!s[,5!#<:/!s[%QQE1!#<:0E6QCW!s[,7!#;j,|!#<:-E8QCZ!sN,9!sN,E1Q7P!sN,:QD|!s=&!#<:{!#;^~!#;^J~!#;^1!|H,t!#X-x=f!#X-,Q!#:&NQ!#9g~!#9gI93O2SE;!#9g0E;!#9g-!#9d&94!#PZ6H!#9a=HO3SE<!#9a'E<!#PZ5I!#9^$KQB`!#9^,n!tZ+1f!#9Hv!#8xRvQ:x!#8~$!#j`~!#j`N;I!#j`$E=!#8~?!#j]~!#j]'2!&uY$!#jZ}1ff2!#jZ~!#jZe!,:%&E>!#Nc,[!#Nc,f!#Nc%!sN'?!#9O-@QCP!sA,A!#9O0!5<o%E?!#9O1BQCS!s[,C!#9O0!-5h%E?!#9O1DQCW!s[,E!#Nc,f!#9O/FQCZ!sN,G!#9O,?Q1[!sN,HQ1f!s='!#9O~!#9O~!#9OEE=!#9O~!#9O-U!#9;~!#9;x9O2SEI!#9;1I!#9;7:!#9;6J!#9;=JO3SEJ!#9;+J!#9;5K!#9;$NQB_Q!&#l$!$\g$2!#MK'EK!u-&!$`j$2SE!{5$2qg03WQSE!-%'&XQ7W!&Bf$6pO3SENO2SE!%vq&!%-`n;OQA>O7SEP!zw,!sP9Bi!zXA=q!#hr0!'a&MA@O2SE!$c#$k!w~%f!60B%ER!vY&!zC/!+`x,!$[:$2SE!#6O$!$T5&ETQ?lQELQEN!vS&!vP3!#Y?%!vU+!uRA0Q;>Q=p!#;&&!uN:QEL!'#~1EUg03XQSEV!xG,QQ5KQ!$_q~!$_q/!#==$=1Q7IO3SEW!#m_]!$_|%QBj!,Z:%!#m_7Q!$_e0SE!+AV%Q6Wg03Y`SEY!+Fd+K!}^&!6%C&xO2SEZ!+#e+EYQ4AQ2Qg03Z:SE[!+Fi7!,]q'!xSa6mQ;>Q!-;6DEZ!xS'SE\!+DY'E]Q!-:2'7QQ!-9u,1YQ7QQ9vO2SE^!~d%_fAf1g03Z\SE`!s[-MQ1<f1O2SEaO2SEbQ2NQEaQE^O2SEc!#hO$!s<+!s~%!$Bd$O2SEdQ:3QEbQEc!sJ4!,ad,xO1SEeO2SEfO2Q:4QEbO1!,f_=:5!tP$a!,b8%!tg%gQE^QEf!,dK81YQ!,f3DY!sS&!,dK41Y!,dK8SEh!vB$Q!,gg&QO2Q9vQEeQ:;!,cV$f0O4SEiQEdQ:=!$xr2Z!%Nv%EjO1SEk!#93%4AQ!s7%lO2SEm!%dz~!%dzG!ve,!{23=!%t5w=1Q!+,w-!#3RAnQ6lQEW!#81'SEn!#@~B!+IF,!tnW!+;W%!&wt'Eo!tqG!+;>,SEpO8SEq!#AQU!#K-/!}Z$=3!'$,$Nf1Q1YQ=3!#4`%r!}8%s!%>S&Q!%X$$SEt!'Cr$=L!#Fy-u!#B/@!+HN+!~o&IO2SEv!$AP+G!$AL$6SEw!#6h,!#KB~!#KBEi2u3Hx!#5o$u!}p&!-Gz%O8!%7q,!$pv-!#=x$x!#=x%Q1IQ!#AE&Q!#A@,1TQBrO1g03[CSEyQ2FQ1Z!,<:%!#AW%!wE%ze!#CD1BLO4SE{!#Co4M!#Co=MO3SE|!#Co+|!#hg3E}eQBN!#Cr$QQB^!#Cr%:!33=$v!#Cr'~!#Cr&Z!$^_$F0!uS6\!#Cm,F1O2SF2!#Cm^!'VNg!+E=+F!+/|A<]!#C{U!'VQ-ERO2SF4!#C{+!vG$5!#C{7!$q,+2SF!s|%!#?K&F7Q?lQF0QF1!#Cvg!+s]$!'s^BQF0!#Cv1F8Q!#Cq,!-N{%!$wPjF3!#C6HSF9!t=&=?QF!&/M5SF:Q!$ve0SF;!$vhl!#EfFq!#Ef$F<!#Ef]3!#OI&R!#Ef@!$wH0F=Q!#C2-1[!#C211[!#C2$F>!}|$F?p+059f1Q!#C0'1[!#A=$F@!#BD%F>O2SFA!#4q$!s<+!sr%!#B~'FBQ:3QF@QFA!sJ3EeO2SFC!#Bn$F@O!#BnGEgQF>QFC!#Bc_Eh!tr$!,~v&1[!#B28FDQFBQEkQ!#AX~!#AX~!#AX^q!#?h0FE!#?hFF<!#?h+FF!#A[d!#A-I!'-E+SFGO8SFH!#A-hsf1O2SFI!#A1+s!#A1$FJ!{C%K!#A1%!#A$&>|!#A$,FL!#A$KEvp,1S!#@q+FM!}s-!#@q~!#@qE!s+$!#@j>!#\~'B!#Z|%FNO2SFO!#A$&~!#:}%P!#A$,!#>S7TQFNO1Q!#@{%u!'`%%!#@{-FQ!#@{3OO4SFR!#@{4P!#@{=PO3SFS!#@{'FS!#@{3FTeQBQ!#@{$TQB]!#@{%C9QBhO2SFU!#5k&u!+h@$FV!uF57[!#@s-WO2SFX!#@s^!#]CD!#@sE!,@%+FYQB!s-$Z!#@LF!#]>$!xY%F5O2SF[QBoO2SF!&Ak/Q!#]$1F!vX$FVQFW!#@0f<\!u:$!-@ZBQFV!#@02^!#@0-!+k+$!#@0lY!#@0J_!#@0,[!#@06`Q!%?c1Fa!#^p~!#^p3<]!#@0%b!#@0/SFc!#^sXF5!#@3+SFd!#^vDFe!#@6/7R!#\B2R!#@6%f!~o%gfA!#@3-7R!#@3%h!#@3&fO2SFi!#3|%h!#[g,R!#@3,jQ:3QFhQFi!sJ3!#@3$k!#@3%hO!#@3KfQFk!#@3b7RQ7R!#[?&R!#@39lQFj!#@3~!#@3~!#@3a!#NF$!#ZeOFb!#>j,!+rW+!#Xxi<a!#Xx/<a!#>m%n!y}%oQ!#XTBQ!#X'~!#X'R!s+$!#>8Hq!#=z%pO2QBt!||&V!#=z8p!#=z'5e!'Zt%SFq!#=}/r!#=}3RO4SFs!#=}4S!#=}=SO3SFt!#=}+t!#=}4ueQBT!#=}$XQB\!#Wz&p!#4m%!%\1'BU!#vK'SFv!#>;&Z!s>$SFw!u_523!'yI$!#>;$!xs$y!#>;~hQF!+jCH!$}-&!u0%z!$}11!#WqH!#>K$!#Wf,!v=-!#>L?{Q?lQFwQFx!#WVlFz!#>LCw!#>L2|!#>L-!+/&$!t^%F9QF:!#<r3}!#td~!#td4qQ<7O3SF~!#tdeERQ2\!#tdKG!'o\&6WQ!#t_-G!#t_02\O2SG1!#t_4Q!#tZ9GQ2\!/ds&!sb$2!#teh<7!xjCG1!xj'SG3!#te'G4!#?I+22!#?I122Q>mO2SG5!~M$G6!#?I022!#?I$G7!#>g%G5O2SG8!#5K$!s<+!so%!&Xu$O2SG9Q:3QG7QG8!sJ3!#?'-\O1SG:O2SG;!#?Y$G7O!#?YJG5QG;!#?Yb22Q22!wq'2O2Q>mQG:Q!-YEM::!x^&G2O<!#@7,G<QG9!#@7~!#@7~!#@7D!#XoI~!#?e+G=!#?eo!#WM0!|u%!#`[$G?!#?^~!#?^~!#?^?Ex!$4]'Bq!#9y-!v+$w!#?c7Ex!#?c'BU!#V_5G@!#?`3VO4SG!%3M5W!#?`=WO3SG!%3M+G!%3M4GCeQBX!#?`$[!&47%1IQ:DQBzO2SGD!#Ax;w!#VT,GEO2SGF!#pIi!#U`H>SQ!#UJ1!#nT1GG!#UJ%GEQ!#S~0!+&|$!#<X%_QF`!#kV2GH!#kVl!#QiR3Q!#QV8!#jf0GI!#jf0v!#jf2v!#QV$G!#aX$GK!#jf4v!#96%L!#96&JO2SGM!#96%L!#8j+1v!#QY+GNQ:3QGLQGM!sJ3EeO2SGO!#8~%L!#8~LJQGO!#jfcvQ1v!#jf&v!#QY8GPQGN!#8H~!#8H~!#8H,!#P>,!#h0cFoQ!#gFBQ!#g+~!#g+yFPO2QC0!#Og@PO1Q!#OW0G!#fV4YO4SG!#fV5Z!#6u=ZO3SG!#fV+G!#fV4GTeQB[e!'QN=O4g03[cSGU!t2/!&4m$!t5$O2SGVQB<Q2sQGVQB>!s/'@!s/'B!s/'D!s/'F!s/'H!s/'J!s/'M!s/'P!s/'S!s/'W!s/'ZQ31QGV!'H[-SGW!&,D2SGXO4SGYeQGYQ7aQ6yQ6yQ@FQ1CO2SGZQ6[O2SG[QG[Q6yQ!s7$p-0f0!sM+p-0f1g03\lSG\!/G5%6|Q1=Q6[Q!'sW'!&0[$`!&0[b!&/t&!&3kA]!&3k+SG]Q!&0w:]!sG%!&?{&!&3q'!se$SG_!s>'^!s>1`Q!&1@-]!&1@Hf1O2!-}F$f!-{a%v1si2w1kn200112?00012112v12wi2x1a!s?&x!s?'?12A!|S$xSGaQ6|!wT%Q6|!wO%!&-F$O4Q5KO4SGb!xw$[!sN7DQ1Z!sN+c!sN&!sW+!s8+!s`6NQ1mO4!'x^+SGd!sS=?Q1u!t5+e!t+'e!sW=`!t+4f!sS=eQ60!t++g!sN?5c!sN+h!sv@5!sN+i!sv@]!sN+j!sv@<!sN+k!sN@@!sN+l!vl@!w{$GO4SGm!vl'm!sW=x!vl4n!y%@!wr,o!t+'o!sW<93!t+4p!sS=9!sS4q!tY?5q!tY+r!tY'cQ31QG[O1SGsO3SGtO3SGuO3SGvO3SGwO3SGxO3SGyO3SGzO3SG{O3SG|O3SG}O3SG~O3SH0O3SH1O3SH2O3SH3O3SH4O3SH5O3SH6O3SH7O3SH8O3SH9O3SH:g03^1SH;!/UA&!#4C&4;!$Po%9vg03_<SH<!#@b%9vO2SH=!#F3%E!#;l$9SH>!#HBH!%';92!#P:@!$P~$!,W,R=4Q2QQEr!,Vq>O:Q!#8$C[!#8$bWQ!#8$GX!&DmEX!&Dm6X!&Dm6X!&Dm3X!&B6IH!'bt$SH@!-Vi-O2SHAeQ!s&&SHBQ7a!z|$aQGcQH9Q!y\'p!+0r'!yW+`WSHCQH=Q!y=b!+6CA!$8U$!+6CVQQFJ!+6CC!yBAH!'fk$SHD!-CG-O2SHEeQ!s&&SHF!vT-bQH8Q!vf37Q!sJ0dQH6!vx+Q!%-0$!yw+1eO2SHG!%-6$HHQ1YQ2F!sH$FQ4<Q!0KZ+HI!sR&JQHGO2!s@/KQC3!#c%'4A!#4v'1SHLg03b2SHM!~Y&HLO2SH!$^Hg!#c4$6!,jGB!#e:-!u&+!#i21HOQCJ!v23P!%ZP,!s@+!$nz&!uy$!/fO,!sZ&Q!$o$,HRQCP!sG3S!$o-/HQ!#RE$HQ!$o-0HTQCS!sa3U!$o4/!sa%QQHQ!$o40HVQCW!sa3W!$nj+HG!$o:-HXQCZ!sT3Y!sT-!,du+!sZ,ZQHG!sC&1CQCKQCOQCQQCRQCTQCVQCXQCYQC[Q!%{N3Q!y[+[!v{,HI!vu-J!vu%!sN+\!vo/]QCP!sA,^!vi1!/7G%H\!vi2_QCS!s[,`!vc1\!vc&\!vc2aQCW!s[,b!v/-J!v]0cQCZ!sN,d!sN-\QHI!sN,eQH!s='!$rqZfEQCnO1SHf!uk+f!7+U$f@!ui&SHgfM!sL&h!sL,!6l,$fH!sL+i!#[W'!#cv0!s%-2!-c=:!+<p,!%{H2wO3SHjQ!%z~&!%{$&!%|%2!/2?'}!&l4+!s/&e!sc$SHk!sf/!#3'%O3O3SHl!#32'!%{:/!s+4;7f7!%{L,!s2;!+_n0!ss<9!ss>!sI%<0!s=/O4!%}''!%G$&7!s64;;!#R{&SHm!#j?Y<C!#j?A!-^|'9!#7Q$nQ6lQ!&:O'SHoO7SHp!$DCB!s=:!$xxJ!+bu%!%'+$B!%zg$6m!/1,-!%|N'<DO3QHnO3SH!$UP&O8SH!%HXZ!$<kE!vA&:O2SHsO!$-sFHs!vc0O7SHt!v`~!vZ1\!vU89nO3QHsO3SHu!vU-v!vU~!vU%iO2SHw!ye+x!'G~1!yeyB!ux,C~QHwO3SHy!um-z!$']B!t,@CDQ;!-1--:O3SH{!y0H!s[%H{!{D%!%wB+D!x/'!{o$<D!'X8$6mO3!'X-'O7SH|O8O8SH}O!'@OjG!#dS%B!'@U?1CQ1If7Q2Nf6!#8r'~!%<~+2FQ1Yf5!&&V$!#Ay'!#=K'f4O2SI0f8!#=A,I1Q1IQAUQ2Nf7!sz'I2!sz,1Yf7Q1u!sm/5O2SI3f9O2SI4!%>='1IQCpf<O2SI!%>a+f9!s],6O2SI6f:!tL,!#m&&Yf6!#FU$I7!t>&!s3$!-RE+I8!uE1!sN$Q2Ff8!'NQ$!sB'!s$%!#h#'!uW$!4W72!s+/!#hH6!/-8:!%Iq+2NfK!#?/$I:!#=P%=O2SI;f=fDfK!$k;+>fEfLf4fCf3fJf2fQO?SI!'C&/!s+$!%-r%i2y3H!/,G%yi2z3H!/+R%zi2{2r!&+g${i2|2q!s2%|i2}3H!/+A%}i2~3H!/+`%~i303H!/,#$!/&9%zi313H!/,^$31i322r1!s2$2i332q!s2%3i343H!/-=$34i353H!/-\$35i363H!/-{$3!{D%yi372H9!s8$!tE%!%1#r!#NAC!-I:6O2SI=eQ!s&'!#Mt+eQH5Q!#XL8R!#Qs$QH<!#Qnd!,2yB!$J;$!#X,R<bQ2QQFn!#X,YH@!+r`-O2SI>eQ!s&&SI?!vD14Q!s80fQH3!vV,HHQHKQ29!#PU'HLQHMQHNQHOQHPQHRQHSQHTQHUQHVQHWQHXQHYQ!#KS1DIQDKQDLQDMQDNQDOQDPQDQQDRQ!&#y1H[QH]QH^QH_QH`QHaQHbQHcQHdQ!#H|fQHfQHgQHhQ!#H<F!#FU,!#D9D!#C5D!#AeD!#@?~!#@?0=p!#@?$!#?~-I!&Xc+!#;3~!#;3:H~QI1Q!#:+4ZO2Q!#9p,!#81rQ!#7J<!s+$y!s+$z!s+$!$'H$!$%\$}!s+$~p!#6s,!s2$!#6f%!s+$!#6Y%!s+$!v\$!#6K&p!#6E~!#6EA`!#6E9AeQ!s&'!~m,gQH2!~m,4cQ!1rs'9vg03cNSIB!#6Dd!zr@>1Q!&&`-!{GG>:Q7I!#Cq$>2!#6yP2QQ>=!#?V%0!+2@$I!-1i%ID!#@1+!0Mm$Q>>!#b602sp!#b7ReO2SIE!,xM-O2SIFeQ!s&&SIG!wV-hQH1!wV42!#:o%!wQ~!wQ/!w&&!-5y'cO2O3SIH!wgNIH!wgeI!tI%SII!w],I!w]eIE!,u9-O2SIJeQ!s&&SIK!wR-iQH0!wR46!wR~!wRE65!wR%L!wROL!wRh65O2SIM!wR,M!wRh!,qu,O2SINeQ!s&&SIO!wR-jQG~!wR49!{~~!{~F]!wR%P!wROP!{~i]O2SIQ!wR,Q!{~i]!wR0ReQ!s&&SIS!wR-kQG}!wR4=!{~~!{~F<!wR%T!wROT!{~i<O2SIU!wR,U!{~i<!wR0VeQ!s&&SIW!wR-lQG|!wR4A!wR~!wRF@!wR%X!wROX!wRi@O2SIY!wR,Y!wRi@!wR0ZeQ!s&&SI[!wR-mQG{!#QI8!$_=$>mQ!$&j'>mO!%=<&G!&@w$9!#|M~!$^~$!$&dStQ2QQG>!#Q]]!,aH+O2SI\eQ!s&&SI]!vX1zQ!s80nQGy!#|'1!&nS$eO2SI^!#\B%_Q!#{~-3}!#{d,I`!sR&aQI^!#{~/IbQ1{!#RO,g03diSIc!#RT%!&rU&!sc$d!#v-'p!&rB,e!sy%!1Q/&!sP$e!#_m-f!&rB'!sB$g!#v1/I!/e8%Ie!#v10Ih!&r?'!s\$i!#v2/!s\%QQIe!#v20Ij!&r7'!s\$k!#uc+I^!#v3-Il!&r7'!sO$!&:4,Iep!&r7-InQI^!s>%Q1CQDfQDhQDiQDjQDkQDlQDmQDnQDoQ!&:72JQ!w=+o!#y`+I`!vW-a!#y`$!sN+p!vV/qQCP!sA,r!vU1!'V<%Ip!vU2sQCS!s[,t!vT1!6,w$QIp!vT2uQCW!s[,v!v&-a!vS0wQCZ!sN,x!sN-pQI`!sN,yQIa!s=&!#Wb~!#Wb+!s%%2s!0'f$fESIz!'jd3{!t6$sO2SI{O3!#xE2;4QHj!#x@%!#xu'Cu!#xu&!sc$7tO2SI|!#z,2Ae!#z,+!&v/$Ct!#z#$I}!$3a,;2O!#z$5!0+3+!#z13?5!#ze3!#y}-I~!#y}J9!'5%/9!s2:2!sg7hQ1Cf9O2SJ0!s_;SJ1!s5/!#zc@8!sl=2f9!#z=19!#z=%!#zf3!sO67!#zf'J3!#zfC!#\E9!&w@U7I!&w@1!#]0I!#tg$!vw$4!#vI27I!sF&5RO2O3QCy!#qW+8SJ5!#vNY;VQHoO7SJ6!#|X~!#|X1J4!&DN$!#|X&!#|?-J7!#aX~!#aXMJ4!#zq'!#aX-J!,YFZHxQ;XO7SJ9!u5~!u/&9pQ!#ym-J:!tAC!sw@Cy!{50SJ!'x?+!#xg$O8SJ<O8!#d^qHi384__x9pB013!0#d$!#y#F!s%$C^Q!&}#'J=!#wB%4!#<S&xf9O2f5!#<F,J>!+:x$CqO2SJ?!#yY26!,oZ$J@!#w=13!#x+-SJA!$4I+!8\6$f9!#<x%SJB!#fS/8!#yY'I6f;O2SJC!#xs-;cf?O!#g,+f:!#>]'f7O2SJDf<!#yL-!sJ$;Q2OO3!#yY+!9$C%JEQ1Yf9!s3&!6'?&YQJF!uB1!sN$Q2Ff:f8!#yY4SJ!,^j5SJH!s;5!s+2!#h]NHpB1!xX$!#yt/I:QI;f7!#yb$f6p,1S!#y_%<!#ya-p+01_OCSJI!#HJ-!s+$!#iB~!#iB~!#iBGx!#iB8JJeQ!s&'!#JR+oQGx!$KQ4v!#x\&C!#x\~!#x\/!-+WU!#x\$!$KL\HD!#xa1JKeQ!s&&SJL!vD1wQ!s80pQGv!#N&+I_QIbQD}!#xa-!#M3'IdQIfQIgQIhQIiQIjQIkQIlQImQ!#JT1E0QE2QE3QE4QE5QE6QE7QE8QE9Q!&HQ1IoQIqQIrQIsQItQIuQIvQIwQIxQ!#G}~!#G}>!#E?,!#B:D!#@,D!#?fD!#>W~!#>WSh!#>W3!sh+!#;Pv!#;HVJ>QJ?QJAQ!#9p35qO2Q!#9f,!#7l~!#7l$Q!#7;~!#7;~!#7;Y!,kK7O2SJMeQ!s&'!#3c+qQGu!#3c21n!#3cb>QE@QEAQEBQECQEDQEEQEFQEGQ!&Be1!#3c~!#3c~!#3c~!#3c~!#3cB!$,n5!#3c~!#3cq1Z!#3c~!#3c~!#3c~!#3co9!#3c9NeQ!s&'!#3c+rQGt!#Cx3!,pB$!#Cxjj!{?G<i!#n}'!,~}VQQ1YQ<k!#nj$!#D3`!,do,O2SJOeQ!s&'!vT,cQGsQHFQ?c!s8%O2SJP!,c~D!s$/g03g1SJQ!tV&H?!$t~&bQH:O3SJRO3SJSeQJSQ6]Q6a!$u:$JTQJRO2Q1JQJTg03h7SJUQ2dg03i>SJV!xa$!s%s9>O1SJ!+dc$!s$TSJXQ6pQ2sQ2qQ33!s/Q31Q2q!,O]0SJ!0IU$?Q@FO1Q;oQ@FQ8BO2SJZ!s?6FO2SJ[!s?6!/gY'J\!sD6\O2SJ]!s?/!sM8iO2SJ^!s?6kO2SJ_!s?6mO2SJ`!s?6oO2SJa!s?6qO2SJb!s?6sO2SJc!s?6uO2SJd!u3D~O2SJe!sM=!s[79?!#gx$!s<&O1SJf!wd/!s$9SJgg03jQSJhQ2hQ@HQB5!$wg%2!$xfZX!s@&!$xfAY!zD$!$xf@Y!$xf6!s_$!s;'^!s;7R!s8&!$xf9O2SJiQGXO5O7Q!~,%jdQJjg03k]SJkp,2fxQ2dQJVQJXQJYQJg!v9&GXp+06]!v;]Y!v;7El!uz>Z!uz7Z!uz7Z!uz4Z!uz<SJlQ7m!${c$Q2!3$A%6[Q2jg03lhSJ!/ri$kO1SJnQ2sQ@FQ7s!#FW$!s4%8i!s/'e!sF,5FO1SJo!s7-GO1SJp!sQ'q!s@-IO1SJ!s7'8k!s/&@B!s8'D!s/&9?!s8'!1JB%!si+7v!s40w!s40x!s40y!s40z!u<,s!t=48!s8'w!sX,80!sX,!t]'@C!s8'_!s8'A!sj'!sS'@@!sJ'm!ss-8!ss,!vI-8:!1Sc$!}u$3!s$ISJr!sA=sQ2sg03n1SJtg03o7SJuQ!1Ph'9!,a9%JtQ!s=&uQ5Kg040=SJvQ8~Q91O2SJw!sM0!1HV%g041EQ1ZQJvQ8u!,iA$2!sO3uQ!1IZ%\!sG%!t=2Z!sE'F!sE5!1S?&8KQ8B!sE'31QJt!%@l/JxO3SJyQJWQ!+MA$!+P+'!+Os'!+Ob'!+OQ'!+O@'!+O/'!+Nv'!+Ne'!+NT'!+NC'B3Q!+NL13hQ@`!u+%!s=0!#Oe%!sB8l!s=85F!s=9G!s=9H!s=9I!s=9J!s=9K!s=86s!s=87t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!xQ982!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=%!+VO:!s$cSJ!}?$B;Q8S!s/'Q!s/'P!s/'a!s/'f!s/'y!s/&94!s/':!s/&BL!s/'O!s/'R!s/'V!s/'YQ31QB;!#3<0{!tk3Q!%Nw'B;O2SJ|Q!+Lt$!t=%8S!vM%!s=3Q!s=64!sT94!sT8!1Vz$!s=8SO4SJ}!s@4f!sW9f!sW&~!s@4a!sW9a!sW%K0!s@4S!sW9P!sW&1!s@7Q!#7C%|O1SK2!v{3!w,-J{!w0&G[Q@FO2SK3Q6|!s4%QGr!#:2'!s=0q!1V@+!sB4p!sB>oQ8~!s=6n!sY>mQ8u!s=6lQ8s!s=6kQ8q!s=6jQ8o!s=6iQ8m!s=6hQ8k!s=6gQ8i!s=6f!u3>eQ8\!s=6d!sY>cQ8F!s=6bQ8B!xA%K3!#?r@SK!#35&9SK5Q?j!#Tl&]Q6yg042MSK6Q6a!-48$2SK7Q6|Q!s9,Q!s[$O4SK8!#SB$K7g043VSK9!#HO+6p!#HR%!#Kk4JlO2SK:QGXO5SK;Q!-5J&8QK8O3dQ6qg044WSK<Q16f0O1Q16f1O!5yX$JQ16f2O1f1f0!-<>'7M!,Q6%!s/$!-Z:$K=!#^S%!sI+!,Zh$!s/$0O2!sc&6f3O1!sA$!$#?&K>QK!$$S$6f4O1!t$$!sB&g0455!2%c%3f0n20!%\q&12!s-%0i392b2pB0139i3:2b1!s2$!%_=$ASK?Q!uM4K>pB1139!s+$!2&%$ASK@f0Q1<Q2iQ1TQ2hO1SKA!%wc&h!w>%!uM$!sK%!uO$Q1<QKAO2O3d!%{U%tSKBf6f5f4f3f2Q9eQJTQJR!s+$!#X{&!%J8$^!%J8b!0xl&!#PPA[!#PPE[!#MT6[!#MT6[!#MT3[!%J8IKCf0O3i3;1l!wg$;SKDf1QJU!{%6K;O7f0O6ONQ!2#@,g045YSKEQKCg046^SKFQK5O1SKG!zY%IQ2pQ!%dT$!9zP$47bSKHg048jQ@Hg04:2O2SKIQKGO2O2Q3!}S$J!xI$!1{c,!2_9%SKK!#fD,0!tP%;5SKL!%cT%\QKCQK5O4!2%&:!2a1%6!2a1$SKM!2%,,!-0X$!uA$<9SKN!uA&OO2O1g04=;SKPQK!%`l$g04>BSKQ!sJ&RO!7#Q$O!2Pc%!{Q$!x0$!2&e,KE!z#&_!z#c[!z#I\!z#F\!z#7\!z#7\!z#4\!z#KSQ!y#0!xN5a!xN'T!xN2Q!xI+]QKS!xI@_!xI&]!xI&U!xI5SQ!x<%QKPQKS!s|&!x&9Q!2/gE!3jF%6!3jF$SKV!2/j0!2/]7^Q7W!2-%+G]!vf%2O!2-}2G^!s@/!2-]-G`!s@/!2-N-G_!st0!2-?3]!,&j$!sG&SKW!t@$_!uv+!ua$!2,u9!3k{7SKX!{R,f0!{N3a!{Nc]!{NI^!{NF^!{N7^!{N7^!{N4^!{NKY!{NC!7BM%SKZ!{N<_QKY!{N@!7D@%6!7D@$SK[!{N5Y!{N/Y!s|&!{N3!wq0b!wqc^!wqI_!wqF_!wq7_!wq7_!wq4_!wqK\QKGf1!wq51K!#Au$!ww&!2p#%SK]!ww<`QK\!ww@!2qr%6!2qr$SK^!ww+!-CD&K\!ww/\!s|&!ww1!#4?F!3nA%6!3nA$SK_!#4?Eb!#4?/!x,Ba!x,,SK`!tv$!#4j5!xA5a!sX%a!sX/!2<a7!t/$SKb!sO/!2<a7!sO&c!tR0!#5H3a!#5H$!sG&SKd!#5HM!3q#7SKe!#5H/!|O+d!|Oc!%wR&K!s/+a!s/'!,&/&Kb!{R0a!{RKfQKGf3!{R86!{R-!7Mo%SKg!{R<c!ud&e!udc!uR'!z-Bb!#35Eb!#356b!#356b!#353b!vaKh!~@@!7RP%6!7RP$SKi!}-+4!~@'h!~@/h!sS%!~@3!we57!we-!2{7%SKj!we<d!we&f!wecb!weIc!weFc!we7c!we7c!we4c!weKk!we@!3#p%6!3#p$SKl!we+5!we'k!we/k!sS%!we0!#6}F!#t=&!3uX$SKm!#6}Ef!#6}Ne!w6,!tq$!#6zGe!sU3!#6w7!t%$!sL/!#6t7!sL4!#6q4e!sG0SKn!#6qMjf1O2SKo!#6t4p!#6t/!|429!|4$KoO3SKq!|'<g!|'&i!|'ce!|'If!|'Ff!|'7f!|'7f!|'4f!|'Kr!|'@i!zs&g!zs&s!zs+8!|''r!|'/r!sS%!|'1!w-/h!w-&j!w-cf!w-Ig!w-Fg!w-7g!w-7g!w-4g!w-Kt!w-@!32z%6!32z$SKu!w-+9!w-'t!w-/t!sS%!w--!#41F!3zY%6!3zY$SKv!#41Ej!#41Ni!w4,SKw!tr$!#44Gi!sX%x!sX/!#477!t/$SKy!sO/!#4:7!sO&z!tR0!#4=3i!#4=$!sG&SK{!#4=M!3}?7SK|!#D00!{^'j!{^&l!{^c!s@'Kw!s/'x!s/'z!s/'y!za0i!zaK}!za@!7b;%6!7b;$SK~!yS+<!za&!uX%m!uXc!2Z:&!z&Bj!~8Fj!~87j!~87j!~84j!vUJL0!}O-L0!vA%!}O0!vn9!3<J%6!3<J$SL1!vn+=Q1T!$3l$L2!}K9l!}K=;hO2SL3!u8%!}2Gk!}2$L4!sX/!}28!1j[$L5!sO/!}2'g04?ESL6Q1ZQ2FQ;g!sK,!}09k!}0%!sn&SL7!}02SL8!&T&+!v_-!vE3!z5+n!z5c!2a1&L3!s/'4!s/&;!,`'&L5!y80k!y8K9QJnO2O1SL:!y;$9!x2%Jy!y;Do!y;&m!y;&;!ut+>Q!y3;m!y3=AX!#Cs$k!y0Hl!#DJ&k!y,?l!#C|&k!#762!x}+!}1+!sR2!y19l!su0SL<!y12!#6p$ef0O1QL8QK?Q!#rj'lQL!&kG'k!#rb2l!#rb'L!t$$!#rb+L=!#D]&L!sP$kQ1Rg04@!s^%kO2dO3QL!t[$>Q9eQ1=QL2Q1=!w|:7!7o;%6!7o;$SL?!w|+@f0!w{9o!#<UN!3DY'!we%m!x<Hn!sU3!x<8n!wh'!sL&SL@!x??!sU/SLAO2O2SLB!xE8n!s~-SLCO3SLD!xH2i3<1bpB013<f1Q2lf0O6!w&;!44a%6!44a$SLE!w&+?!#@Z;n!w'Om!w'1l!w'Hm!sU3!w'8m!vT'l!|AE!sR2!|A9m!su0SLF!vw2g04A0SLGQ;iQLBQ;i!vt;2!vt%70!vt&H!vt+A!vt;70!vtOo!#DP,LI!y-%!vwGo!sX%J!sX/!vz8!t/$SLK!sO-SLLQ23!#kA$!vY4o!vY%!'3+$LMO3SLN!#3w3013;f0!wj'AO2SLOg04ALQLAO1SLP!zf2!~P/!vV0!|\%LO!tY%!{l%Q!ws5C2SLR!#IEB7!3O+%7!2xO$SLS!#IED71!wsN70!{i1o!wpG!s[$!sU0!wm7!t%%!sL/!#I<6!sL5!x-470!sG0SLT!#I9L7!3Q^7SLU!#I9&fAQ?l!xG1!{w;!yy$!u85!zM'V!{P0wQ!z#%!#va7!:}@,AO3SLX!u201KfC!#a,+74!u85SLYO2SLZf0Q?lQLXQLYQ!/?c,fAQ2tO2SL[Q1TQ5xO1SL\O3SL]Q1I!sL0xO2SL^Q1TQ63O1SL_O3SL`!sL3}O2SLa!sL$8O1SLbO3SLc!sL23!vv$d!sL$;O1SLeO3SLf!sr3vO2SLg!sL$?O1SLhO3SLi!sL3zO2SLj!sL$DO1SLkO3SLl!sL3CO2SLm!/>i$Ln!sD3EO2SLo!/>f$Lp!sA0MO2SLq!/>`-LrO2SLsO2SL!vX$uO2SL!tz$wO2SL!vF$yg04CLSLzQ1=Q!vz%!#Eq&72!#Eqbn!#EV&I!s/'!s`&QL!,pe&LK!#Eq/o!#EqJ{g04CjSL|QJs!y/$O2O1QL\f=Q2tO1SL}Q6]!uJ$\O2SL~O6QL]!#A:&\!vT$JQ1=f0QL\O3!#=R$QL~Q1KfB!sv$f0O6SM0i3=1ApB213=!zU$`QLxQ!vL&^!vL&L{Q!tV&x!tV'_f=Q2xO1SM1!tV'_O2SM2O6QL`!tV'_!tV0_!tV+M2!tV&x!tV'3!tQ-cQLw!tQ'a!tQ4}!tQ'bf=Q2}O1SM4!tQ'bO2SM5O6QLc!tQ'b!tQ0b!tQ,5!tQ&}!tQ'6!tQ-fQLv!tQ'd!tQ330!tQ'ef=Q30O1SM7!tQ'eO2SM8O6QLf!tQ'e!tQ0e!tQ,8!tQ%30!tQ'9!tQ-iQLu!tQ'g!u|4v!tQ'hf=Q2vO1SM:!tQ'hO2SM;O6QLi!tQ'h!tQ0h!tQ,;!u|&v!tQ'<!tQ-lQLt!tQ'j!tQ4z!tQ'kf=Q2zO1SM=!tQ'kO2SM>O6QLl!tQ'k!tQ0k!tQ,>!tQ&z!tQ'?!tQ-nQLs!sh&!#6W$2!:<o$!sr-2D!sr'p+06CQLmf9Q2CQ6]!$9w$Q2CQ32!t{$2O6!s|$pQLr!s|3E!s|2K!s|/?QLof9Q2E!s|-E!s|/!ss2M!ss1!#4b+!sy,>QLqf9Q2M!sy-M!sy-O4O4SM@!&wk-QLXe!#9k$f;f1g04Dnf1Q32Q32Q6qf0O5O2i3>2Hr!t5$>pB0120SMA!se%i3?3Hms!v|$?!s+,2ti3@4__rc!s:$@!sb$?i3A4Hinv!s4$A!+0V$n211100001012!$D-%!t2$ti3B3Hf!tE%B!sSEC2HR!sR$C!sRC!s+$1!sL'0!sL-122000i3D1e!u-$Di3E5Hacc!uW%Ei3F4Hac!uK%Fi3G4Hsok!s4$Gi3H3Hfb!s3$Hi3I3Hv!s3%Ii3J5Hpin!sk%Ji3K4Hsc!$}C$Ki3L4Hsc0!s4$Li3M2Hz!u=$Mf0O1Q3aQ7`O1Q!/m3+CQ!/X72!33X'!$b1$eO3SMBO2SM!sQ+!/Xt'!/Y-'!32y0!sU%DQ!/Yo2!31q0!sL%E!s:'!/ZX'!3150!sL%F!s:'!/[A'!/[S'!/[e'!/[w'!/\1'!3-w3!/\g+!3-/0!t3%!ux+!3,l3!3,K-6p!3,K%91O4SMH!$M9'3SMIO3SMJO3SMKO3SMLO3SMMO3SMNO3SMOO3SMPO3SMQO3SMRO3SMSO3SMTO3SMUO3SMVO3SMWO3SMXO3SMYO3SMZO3SM[O3SM\O3SM]O3SM^O3SM_O3SM`O3SMaO3SM!2A//!3%S/!0U7&hQ9fQ9uQ9yQ!2|]-9}Q:2Q:<Q:>Q:?!'2I~!'2I-kQ:lQ:mQ:n!-vkV!s%22!-vz67uO2SMc!%bj+;0O3!&\a9!%a_-;5!sM,!%aI,!%aF=!%^h&4!%_o+:!%`B/!-lH2:!%a8/:O2SMd!-kk0!,pf;!-wu&J0!t22!%`U2:Q;9!#7;%!%8GA!%-4?!,l&%B!%W[&Me!%7fC!-y&C!%aBV!%^6$AI!&[F$!,Yg1Mf!%Z7_;BQ!'{|/Mg!uZD!-p2~Q!2^20!sd:!2ahZ!2a3<=O6SMh!,ra[!2`V<>O6SMi!t#]!s|9?O6SM!05~BDQ!/1J/Mk!tT/!2`X1!%>Oxi3N5__x10!s5$N!sA$!-RoQ!s%2Cp!-s^+2F!/xE%2OO3!%`9+MlQ2Qf;!s@$C!#Q[$CQ1Yf6f9O2Q1Yf=f>!#VO$IQ!/2Y';!/2Y&!2_U%AU!%^@%7Q1Yf?f@O2!,+8+1!%`/&?O2SMmfC!s:%MmfE!s0$fGQ2Qf<f=O2SMn!sW-Q1Yf;f<O2SM!-NL%Mo!'bc2!s+_!%A<Y3N!s8$!+j>/!s+$ef!0?R,jO2!2a&D;g!#tX1Q!2`f/GfHfIfU!2`l:p+069O!%Bi-!+}^~!+}^Da!s+$!'D~%!2]`';reQ!2Yr2Ma!2YrE;tQ;uQ!2Xz<Q!#=tD|Q;}!#=7%SMp!sE&AP!s/3Mp!#=U-!#=Y;<0f2Q;;!#<_;6Q;7!,oL2SM!+j;C!#:1D!0209<<Q?Z!#6&D!-a^E!00dC!2R6}<FQMkO7SMr!#6m;!#6ec!+v,E!s%&!#6%&!/@X%!#6%0s!00@$Q!2oa$1Yf1QAaO2SM!0_m$SMu!#5#$7Q2QQM!0_p$SMv!#5\,!#6=$7!1tl&Mw!#6d$IQ;]f!4-k%AVQ2Zf8!/Aw&!00d-!&h<$!2pc$O2Q!2o&w!+xE2!00V&!,cl%!-cb+Rp!00S-!#pO$!2Ph-!0Mi$!00_Q<WeQ!2OI/MCQM!2Cb&1[!1i%;!2JpK=r!%LoD=t!vL%!1$w7?PeSMx!0E'-!2@S$<y!+:z$MyO2Q!2F36MC!2F32M_Q!2@D1M^Q!20g1M]!0B//MDQM\Q=VQ!2&=,!{06!uw3!#4t3<2O4f1Q=YO4SMz!#4PB!2$LD!#4rD!/B}[<A!~~&!+y:+!2%8e=pO3SM|!#Ct%Q!2$U&O!-n}h!w[8=c!#3e+!-nk$!#3e1}!~g$`f7O2SM~Q1If9Q2Q!/B8%N0O2SN1!0L7'f4!2$u'5!z8%N2!#3G$!s8$5eO2SN3!sO%!2$u9!~{O!&sa-!/t$,N4!/2++!~o$U!~o%T!#n@$!}a&f2f3p!7{0%5c!,+I/!1dT0=9Q!|N$!2%P6MD!2%P2M[Q!1zG1MZQ!1uF-MEQMY!1uF%!#3C==vfjQ!~21=x!tW&!1u;5ME!1u;2MXQ!1sX1MWQ=~Q!1pI,!x~3!}XD!&6P+N5!}`&!}]C!1o/D!}]E!};:>5!/9yH!}y:=Q!#Me/><!|z`!|t=>@Q!|T%=J!/L7%f8QN0O2Q!1m&-4!&dP$N6!,e&$!|P%!1m#'!|C$QN6!,eW%!|DZ!|>,!|1$!|+2!#J%,2sp!|,2:!|,6>HeQ!1ld/MFQMV!yt+!yk;!1ldC!1ks~!1ks,!#6g+!1ks^!1k`1DH!1k`GQ!1kI:!~?$!1k>6MF!1k>2MUQ!1b>1MTQ!1Zh1MSQ!1S21MRQ!1KT1MQQ!1Cv1MPQ!1<@1MO!1<@2MNQ!12Y1MMQ!1-_-MGQML!1-_%1[!1-_;!#590>v!ux&!1-T5MG!1-T2MKQ!0|X1MJ!0|X2MI!0|XZ?0Q?1Q!0{[=!~A,2!/0D3;|O!/5f]!#b@9?7O6SN!#MrD!/6&D!0yBZ?:Q?BO7SN!t1,!0xm]!va/?<!#?[+N9Q=eQ!0xR$?>Q2Q!#@%$O2Q!0x=T!+]F+!xp%!#JA'!0x448!}I/!#Ir%?@eQ!0vv/!#pA+!#<58!#5E2!x[E!x?h!-VI+!yR;DO6!wmZ!#:w7!wj&FQ?G!x#+!w\M!#:#$Q!0u%13aQ?IO1!~W4HO4eQ!0VUZQ!0V>9MbO3O4SN:eQN:Q!0V9$!0V%'MH!#v:3!0U03!#vp+!0U0r!#y#+!0U03!#yh+!0U03!#zQ+!0U0<MCQ!0TjVSN;!0TX5N;O4SN<eQN<Q!0B,'@PQ@~Q!04]-!0,1-!0$u-!/}37!/y~0!#Kw5!#6i2!-Ok$GQAO!&Yn':~Q;|O3SN=O!/b_G?X!'RE7<0!/n2-SN>!#FkD!#rx\9n!'Fq$!&UG9!#FYS!/z[a!/c+E!/yeD!/y8,!u6RCQEo!tP-!/yA+!#RiiB!#_Y@!#Ro&1!2T`$!#Ro-!,rz%Nf4!/yt,;`f!'GZ'f5f3!0hU&?aQ1If<!#Ic$2Nf6!/yhB!#I=H!/C?5!#Ra-VO2SN?!/z8A!#;N%!/zB'5!/zD3!/CC8?!/zI3AMQ!/z6~!/z6R!#t->;6!$%<G;:O4f2Q;<!#js;!3gY&;8!3i31!$$T28!&as'!#k7C!$$#e!#SPD!#~YE!3b2Z;OQ!3^y];U!#~uH!#}R;!#~8]Mi!#U`0!/{3-!#3{e!#|C3!#|-7B!0uqE!s%+AUQ<OQ!#{l$:!-3t&!#l8'8!#l8&N@f<!sB%<R!0uM&!#{<$<O2SNA!#{p&NAfB!#W?$D!sx%;O2SNB!#5%$!#{9$9f:!#{%_!#zuS!#zi6!s+$g!#5B-k!#zo+IQ4^!3\s9!$j;/Q!/|e/EfFfJfVp!/|k5p+06:OF!#5W,!/|p~!/|pQ!y4?!#QD5}!#A@H<0!3v};;8!$7HK;:!#yg2!#ydd!$3xg!#51[V!/|h0!sdRX!#3e0!/pP+!#3_~!3inFMsQ<R!$0++3!/c[$!3iN%N@!3i<%f=Q!3hq%f?Q2Q!3hL$!$-y$<SQ!/hM/!~b~2Kf0QN?!/}^4A\!#@Z1Q!/}?/5!/}A0!#@d$A!w&$!#@d0!/}F;!#KK>N=!|eAN5f1Q<3!{hh!#GR9@!08x$NC!sgC!08YE!$%e[C!#<0<!#H}~!{+'!126$6O2QATQ;aQ1If;Q2Q!3R2%NDO2Q!07fr!zL&7!#sq1!zC+!#H8+!$#b'!/lN'!0#0%p!/xl4!$2lSAOQ!#RE'SNE!sE&NE!$I17!$1m}!#{n<!1<w?CQ!3`N$SNF!{f];MO7SNG!u0D!$2MC!$1d,!#7K-!$1`~!$1`0!$1C&f7Q!$1,&8Q!$0z$SNHQ1IQMwf:O2SNIQ2QQ!3[5$7!+jU$NJ!#CS$?bQNDO2SNKQ2NQAV!#7HH!#7BH!$0V3!/m::!{rI!0%`3!#P|6kQ@wQ!/~C-!/zS?!|73;~!#kGW!#ejf!#jB,!/z/[!#eH41IQAfQ?E!/yuQ!#i}0!/yl:!1oZ/p!/yl;!/y?3Q!#4VC!'9/';4QN=O!$V`&SNL!#4a&L!$VlC!#E8&!$@>?4!$@>5!#`E|<D!1lx4O6SNM!y3D!#5FC!#5#D!/{P~:!&_sAnQ;>!3ka,NN!#F_-2!#F_o!$@vT!&/u$!#`F0NHQN!'-Q&6f4O2QNJO2QAUQNK!#`&%N!#FHq!#6+K!#_{9!#6+@!#>}%!3iC0!/|L=!/u2%Q!/q;%!/n4&Q!/kI?MB!/hU$NOO4SNP!sP$!/j}$C!s+$!/j5$GQB`O2SNQO2SNRO2SNSO2SNTO2Q!/]<$NPQNTQ?lQ:wQBzQF;Q!/XJ&FOQ!/Wt-MB!-0z5NO!+j\<NOO3SNU!+j\'NU!-0z4NP!/Wt&NSQ?lQC4QC5!-Bw~!-Bw9C8Q!/VR?!{<9!$6S>!#5h+!s616!'Es&!$O::<0!#c3,!#U7%7!#U7-!#UC2SNV!#6DC!/T8C!#5mD!3{t[CA!0]E^CB!+<EH!#Uu;!#5V/!/SX&O8O8SNW!#5YsB!$^oE!#`G'5!,Ez$NX!-Fj-Ms!0SJ$QCpf:O2QI5Q1If>QND!#a&'I7!#5dBSNY!#5g^!s+$!$\L/n!$\L-!#`U:!%>t&QC2f4fMp!/TN0p+06=!$NC/!-Zd~!-ZdM!+TrL!-Edbp!#{zDO!'Ts+!#Bs%{Q!/Lc:NZ!#4$2i!#a/;<2O4SN[!#3_'N>!0k<0O4SN\!#3MB!}Y;z!#X6%!$NuC!/I_D!#46D!#R,<!/II/!sdRCQNNO7SN!#C>+D3O8SN_!#30$`O!#z|~!#z|'IQ;af5O2SNa!'&S+NXQ1YQD8!$NU$b!%@g&SNc!$ES$f!:b5%f6!/IT/1If;Q!$O+$d!#{F&!-Gj+!sj'e!#3=0f!#B+Q!#{0;hO2SNgQ49Q!/J,/!#30%!%h1&!-p@$!,m}%p+067O=SN!'%]$!$Eg-!-KI~4QD@eQDAeQ!/Gp0NRQ?lQDDQ!/GR~!/GRU!#?qH!#>RD!/FT,!#;O~!#;OCN2!#;E-!#:WrmO2SNi!#:ZD!%Z#&Q28f4fLp!-[d0p+06<!#:Z~!#:ZK!#:T&!+CsL!#:Tv!#9p,!#9+D!#8eE!$~p+!#6h~!#6h,!#6^/2Q!#6T+Q!#5Y`Q!#4k~!#4k8WeQDXeQ!/Bq0NQQ!/;Z+`Q?lQD^Q!/;<~!/;<R!wZ6!#MdH!$gp%!s=%AQ!#\<P!/:8D!#[eE!#r+CC!sHD!#?M,!#KX-!{]~!{]%!#KA'4!/:|3MsQ!4E\$AUf9O2Q!#>s$!#Ko'm!$,9G!#q]Si!-~32!#7411zfD!#74,!#7/%!#qN-!#7/~!#7/G!'}oL!#7/~!|=;AQ!|=-N[!|=Q!#7`Er!#IG~!/7w/!#HY$!#8l~!#8l-!#H'0J@!#G|&!#GW0!{ecg!/8M-!#GB=O!#GB%!u^$!#9R~!#9R1xeQDyeQ!/7%-!-j4&EKQEOQ!-ew-EUQ!-dN6EX!,WG%!-^m$Q!-Zw$!,T'~!,T'L!#9|E!$zLD!-Y3D!$zLf!$z,,Ep!#]W&j!{sh!u~8EsQM}QM~QN1!$?B$!4W-%NkQ2Nf5!#9;$4;!$nq:SNl!{}S!#I,,70O2SNm!$'G07!%o]$70Q!-Y</fO!#PL'?O;SN!{U%!#8k~!#8kK!s+$!,WJ8EzeQE{eQ!-W'6E~QF2Q!-Rj-!-QF6F;Q!-Lr'!-LL+!-IY~!-IYR!|lh!-HDD!|lrFG!|l'o!|l}FK!|l0!|c03|!|c=p!|cV!|V?p,1S!|Q5!#8b$!|Q~!|QhFQeQFReQ!-FY6FUQFXQ!-C3-!-Ag6FaQ!-=5'!-<g%!-9t~!-9tR!|Ni!,gJ+!#8}~FoQ!#8@TQ!#7S~!#7SmFreQFseQ!-6\6FvQFyQ!-2g-!-1C6F}QG0Q!-'l$!-'F%!-#e~!-#eR!z$h!,~},!z$~QG?!z$~!z$~!z$HG@eQGAeQ!,||6GDQGFQ!,zkBGHQ!,xa'!,x;+!,uH~!,uHR!#5,so!#5,~Q!#<bTQ!#</~!#</mGQeQGReQ!,t2BQ!,t%3!,sv-NO!s8'!,sv?!,r}0SNrO4SNseQNsQ!'pc+!,m=3!s86!,m'&!,ld4!,l@'!,ky'!,kZ'!,k;'!,jt'!,jU'!,j6'!,io4!,iK'!,i+-GsO3SNtO3SNuO3SNvO3SNwO3SNxO3SNyO3SNzO3SN{O3SN|O3SN}O3SN~O3SO0O3!&5U$O2O3S!v$$O4O3SO5O3SO6!,\|2O5!,\|0bQO4!sJ43!,]H2O2!,2z2!,\Q,!,2zX!$%[L!,2z~!,2z=!}r6!s%/!$&E1I{!%ut5!$&W%!+ZW&AOO3SO7!,TAC!,T83;4Q!,T3<O8!#`?7!s+%J2!+Y$/!,Sg<J!1oe,7!+XT1!+W[E!%v<%O4SO9!#6gB!+/@D!,60f!,N+D!+R3D!,L%-!sH9!$J'\;@QAI!$J'4O!+RUC!$tF:!tDBAIQ;>Q!5`?+O;!#d8,!+Rq&O8SO<O!$HZj!+1b<B!$hAH1C!#d^$CqO2SO=!+R?27!,Lr5I0!+R</O>!+2L29!+Q{+3f;O2SO?!#wP';d!+Qt+;!sI$6!+Qj4!+P}$9!%'r6BQNBO2QJ!30q8!t^$@!sA;!#>KE!+3ZA!s+$!$/Y-79O2SOA!+QC%!,K}0!#Tg%:!#Tg$9!,L44fXp+06HODS!5Ra&!s+$!+4Y~!+4Y~!+4Y-!,JX:O1!,G:0eQO0!,GL2N~!,GL~!,GL~!,GL\!}YB!#9w,!#8K~!#8KN!,FQ,!#4~~!#4~UO=Q!#4B7ZO2Q!#48,!#3-~!#3-$Q!~5~!~5~!~5?!,FH9N}Q!,B&1N|Q!,=h1N{Q!,9N1NzQ!,541NyQ!,0r1NxQ!,+X1Nw!,$~0mQNv!,%82N!+MO4!,$F-!+MOV!#~qL!+MO~!+MO=!#=|B!s%$!#Gy2|!#H&;!+{R+}O3!#Gv9!+|#4McO!+zB6Cs!sc&!+{t;vO2!#Hj2O7!s8'~Q!+{c6!$hmB!#Hy50!$YI/;!s2-!#I90!sg6hQ1Cf;O2!s\0!s2:!+zu?Md!si<!2::2;!#Il%!#J=3;!sO58!#UO'!#8mB5!#F}\Ho!$N'D!+S:f!+vL^!&=0F!+uPD!#JCD!+uE,!vfRjQ!#J89!s$/!#<9t3Ni3O5__x1!'s/$O!#<NY!s%%!+v<'6Q!+v<';O2f7!#IC-If<Q2Nf:!+uD%!#J|28!0B'$!+v:2!#J-/!%@p&;O2QD=O!,]Z0:!+v,-=!s]1NAfA!+v&-<Q1YQJD!&>g$!sM'!#K4&;!39-$!#K40!s]$>!+v=&fFQ!&>7,!tK%mO2SO!tX$!0-}$SO!,Wo+OD!uO1!sN$Q2Ff<!2@+$!,pz<!s+V!#@>Y!&>d$3O!#@J4f0Q!#LE'!+vb/!#LD8<!#LF31_!#LK$!%aH/!#?5,!#A9~!#A9~!+v?:NtQ!+s32sQJLQ!+UvJQ!+Ui7O6O3SOEO3SOFeQOFQ6]QJTQOEO!+Ua%!'y=2!+ScC6pQ!+Sc1SOGQ2!+Od,!+ST/!+SI0!+P61!+S-=!+R{0!+Rp0!+Re0!+RZ0!+RO0!+RD0!+R9>JeQ!+QG@SOH!++O/JiQNrO5O7Q!v}%IdQOIQ!+N\3OGQOH!sY&Nrp+06]Q!+LJ;QJmQ!+L=K!+L5'!+L,4!+K}F8~!sS'wQ!+Ht=OJQJxQJWQ!+;f4MBQ!+;fF!+:m0Q!+9C4M!3+w%J|Q!+9I7!sF/!+986!sF-!+9#7!sF/1!sF4P!sF%!+8f6QJ{QK4O9SOKQN!#J,&6]Q!+3+3!sF$O4SOL!|e%K7Q!+3#1!xu%!yV/K:!yV$SOMQ!+2t+OL!+2t$Q!+/25OEQ!+'~6!t$%OM!+'~6QKEQKCQKFQOKO1SON!+'t7QKHQKIQO!1ub$3!xd$OQ!+'I3Q!+'D0OK!'Ab1!+'&7QKN!tJ&P!'S8'!+&x$QKQ!s@&QO!'e4-O!+&s;KSQ!u80OOQ!+#nB!ts5!+#T7!tk-!+#T%!tc:!'U1;!+#:2KW!',_&!'|i:KY!uD5!'ydA!uD5!'yJ7!uD-Y!sb%!uD4!tR'\QON!'v\,OOQ!'v?B!tR5!'u}7!tR-!'u}%!tR2!vh=!'uc1Kd!vh+!'r13KfQON!'p@,OOQ!'o{?Kh!u66!'ls7!u6-!'ls%!u63!t@,!'lV>Kk!t@6!'iN7!t@-!'iN%!t@0!vN=!'i41Kn!vN+!'ec3OOQ!'eO?Kr!t|6!'bG7!t|-!'bG%!t|1!'bG0Kt!s~6!'_?7!s~-!'_?%!s~-!uz=!'^}1K{!uz+!'[K;K}!tb6!'Y@4L0!tb-!'VR&!tb0!sf-!'Rq/L2QL!<7L$O4SOR!'SJD!'QI1x!t2:!'Q/1L<!sL&!xF%!'NK$ORQL=Q!'M9=!'Lw1LD!sk+!'Ii<!'IO2LF!tn'!'FM:!'=:2LN!t5/;f0QLOQ!'C9CLQ!t6+!'Bh9!'BN2LT!sX+!'?$ML!#7Z'!'=I3L]QLyQ!'9I1!'0#$OJ!'7S-QL}Q!'7A&M!'#]$!'6dBOJ!'6d-QM1Q!'6R&!'5zIOJ!'5z-QM4Q!'5h&!'58IOJ!'58-QM7Q!'4~&!'4NIOJ!'4N-QM:Q!'4<&!'3dIOJ!'3d-QM=Q!'3R&!'2z'!'0#5!'/M&!sH$!'/F/!s2$!'/>%p!'/6Gp!'//Gp!'/%g!tl$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Li3P3Hn!'-=$Pf0O1n10213<12001021113D1112!'=r$!-5P$0!'nJF!;v%%6!;v%H6Pp+06Op+06!;v%G6!;v%Aei3Q3Z4!v3%Qi3R3Z!6K7$3Ri3S3Z!#T[%Si3T3C!-G0%Ti3U3C!s@&Ui3V3C!sg&Vi3W3MZm!s3$Wi3X2T!sY%Xi3Y3Ho!+Lp$Yi3Z3Hao!s3$Z!wo+0!x=9i3[4Eou!xk%[!sTE\3_H!uU$3\!xr7!sS1]3_H!#_5$]!sSE^3_H!&v6$^!sSE_2_!#`K$_!sR?!'8\$`3AM7!sS$`i3a3AM6!s3$a!ucEb3AM5!sS$b!sSEc3AM!#8J$c!sSEd3AM!'<+$d!ucEe3AM!w:%e!sSEf3AM!w:%f!sSEg3AM!w:%g!vfEh3A0!#\Q$hi3i3Wao!s3$ii3j4Wlb!'9Z$ji3k3Ww!s3%ki3l3US8!s3$li3m3L5!wC%mi3n3L6!vN%n!#3zBi3o3L7!uy%o!sSEp3L8!uL%p!sSEq3L8!#g$$q!sSEr4L18!u'%r!sTEs4L15!u+%s!sTEt4L16!u,%t!sTEu4L16!u-%u!sTEv4L17!w@%v!sTEw4L14!u\%w!sTEx3L2!sS%x!sSEy4L2!s4%3y!sTEz4L19!v_%z!sTE{3L1!uZ%{!{`E|2L!v\%|!sRE}4L10!uY%}!tUE~3L3!u&%~!sSD403L4!s3$40!sSE13L4!u'$41!sSE24L12!t%%2!sTE34L11!u+$43!sTE44L20!tX%4!sTE54L12!sT%5!sTE64L13!x5$46!sTE73L9!sS%7!x6?2!sS$82G!uY%8i492G1!s2$9!s^+0!s^8xpB013\i4:3SST!sY$:!yID4;3SPB!sS$;!sSC!t-$]!sLH^!sLH_!tmE<3SSS!tm$<!sSE=3RTC!sS$=!w&C!#BpE3!8^9%3!8^9H!&yu$Ep+03!8^9G3!8^9Ae!x='>2A!yO%>!xo?!ux%?2A5!sR$?!sRC!x;20!x;~!x;+@2A!{1%@!sREA2A!s2$4A!x9f2k!x9%2i!x9H!sR%hp+02g!x9G2m!#H'B4B3HHIpB214Bi4C3Hfl!s3$Ci4D3HKF!s3$Di4E3HIN!um$Ei4F4HOU!~#%F!xiEG5Hstrm!sU$G!v~EH3H!~V&H!sSEI3HHD!sS$I!sSEJ3HPV!sS$J!sSEK2HW!sR$K!sREL2H!~i%L!sREM3Hsp!sS$M!yVCi4N2H!#3=$Ni4O4HGR!vd%Oi4P2MF!s2$P!tAEQ3_H!}_%Q!sSER3_H!}`%R!sSES3_H4!sS$S!sSC!y>ET3_H3!ss$T!sSCpB!#MT/!sy<U2Zs!sx$U!sxH!#99~!#99/!#W&$014Ti4V2MP!s2$V!w6EW2M!z#%W!tRH\!sLH!#<#~!#<#5X3Hsc!u;$X!sS'1!{g<Y4El!6tD$4Yi4Z3Eh!s3%!#TCD4[3Ew!sS%!#TB=i4\3HS!z4%\i4]3HRZ!s3$!#9wCi4^2H!#4V$!v9+10!u>;_4Hto!xa%_i4`4Hpo!#9g$`i4a4Hpo!s|$4ai4b3Hav!s3$bi4c3Hpd!s3$ci4d4Hlen!s4$di4e2P9!s2$ei4f2P!#Bt$f!u+Eg3P!$7K$4g!wE?!sS%h3P2!t$%h!xGEi3P1!#Ez$i!sSEj3P2!w=%j!tUEk3P!#M6$4k!t$El2P!tT%l!t#Em3P!#IW%m!t#En3P2!#5p$!#StD4o3P1!wf%o!t$Ep3P2!#7G$p!sSEq4HSPL!sT$qi4r3HA!#8W$ri4s3HDI!s3$si4t3!yD'ti4u1X!s1$ui4v2!#WV$4vi4w2m!zE%wi4x4reg!|?%xo").
Qed.

Definition FTPINS : list (Z * expr) :=
  [(1, EAdd (EVar 32%nat) (ELit 128)); (7, EAdd (EVar 32%nat) (ELit 144)); (28, EAdd (EVar 32%nat) (ELit 140));
   (30, EAdd (EVar 32%nat) (ELit 88)); (5, EAdd (EVar 32%nat) (ELit 80)); (17, EAdd (EVar 32%nat) (ELit 5888));
   (27, ELit 2147450880); (2, EVar 33%nat); (21, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880));
   (9, EVar 32%nat)].

Definition ftl_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) =? 0 then ((waddr! (AddrA.f_deflate_fast + 0x134c)) : word)
  else ((waddr! (AddrA.f_deflate_fast + 0x14c)) : word).

(** * f + 0xb58: s5 .. s10 back from the frame (the loop head's HREGSL); strm->avail_out == 0 ? f + 0x1328 with
    a0 = 0 : the loop head f + 0x150 *)
Lemma ftl_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> FTREGS regs -> getr regs 21 = zw (S / 2 ^ 3 + 2147450880) ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0xb54)) : word) m s6a_rom)
           (mkst R (ftl_pc X) m s6a_rom)
    /\ HREGSL R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [9; 10; 11; 21; 22; 23; 24; 25; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL (P1 & P7 & P28 & P30 & P5 & P17 & P27 & P2 & P9) P21 Hav. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32.
  unfold cell in C0, Z32. rewrite Z.add_0_r in C0.
  Local Ltac ft_fin :=
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      split; [unfold DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
      split; [first [intros ?; exfalso; lia | intros _; reg1 HR Hfr] | fr_weak Hfr]
    end.
  Local Ltac ft_run X dirs :=
    (*                       zlib 1.4 reads strm through s1 (= S), with no reload of S from the frame *)
    run_gen FTPINS 40%nat dirs
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EAdd (EVar 32%nat) (ELit 96));
       RVal (EAdd (EVar 32%nat) (ELit 180)); RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)];
    try solve [spill_rd | region_sep | bcond_close].
  unfold ftl_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - ft_run X [false; false; false].
    all: try solve [rewrite Hz in *; first [lia | bcond_close]].
    ft_fin.
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    ft_run X [false; false; true].
    ft_fin.
Qed.

End Walk.
End FXG.
