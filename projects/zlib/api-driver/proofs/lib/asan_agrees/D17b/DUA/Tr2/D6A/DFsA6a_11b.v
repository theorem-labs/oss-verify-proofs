(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 f7b05ac59767655c30088a88b59210f8 *)
               
(* pc-inflate            (ASan deflate side, footprint form;          , the fast lz arm): deflate_fast on the dsl ASan
   image, the match without inserts (f + 0x708): strstart += match_length, match_length := 0, ins_h := window[strstart],
   ins_h := UPDATE_HASH(ins_h, window[strstart + 1]), then the loop's flush (f + 0x970) or the loop head (f + 0x150) on
   bflush. DeflFast6u_M.fml0_st in the code's store order. Kit: DFsA6a_1's (                    ). *)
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
Ltac2 kr_t_DFsA6a_11b () := KReplay.lz_vm "#%W#C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DFsA6a_1=DFAST_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp6MREGSL!z>25Logic2eq00C8!z6UPropExec4getrK!{dD!|y>1Z!|r/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!}3r?ds_match_length!t-s;ds_sym_next!t&s:!t&&end!yL83and00C56Stdlib6ZArith6BinInt1Z2le!x]@1!v&xtrstart!td<3add!sC=mul!tds9ds_w_size!vH>!t~>powI!ve?0!u#s<ds_hash_mask!tf=sub!tH|!vL$!#;Ms!t''hif!|:g6ZIface7arr_get!yNxindow!#5-X7BitsLib2BR!#9>f6Segs6a8s6a_segs!#?+qFd!v^s>ds_lit_buf!ye$!t~qRZ!t~s7ds_prev!s~whead!s~wstrm!#?79x00I!zvU4LibA5ExecF7mstepsF!#@#amkst!{fn7s6a_romC>!sye:!#By&1b3FXG4Walk6nx_pcL!t,{7nml0_st!#KL;3nat00!#3xX6MemRel4cell!#9-;6of_nat!#FYpHREGSL!#:J<div!uh<4bool!ui[9!#Dk$Tac6reg_inK!t5<list!#Fa3!sF31K!tuA2!#8Z`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!#4Ne9TreeM!s0$tree_len!toc9dsl_pendA!{z`9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#JA7notK!#X@B2!v2`5cell!xUc8p!#BJ%K!#5o?2!sEA1!#E+qlen!uNb6p!#?:$!sldhea!z5[Z!#3=&z!#3=k6p_strm!t_b9zsl_inpu!#:+g<DeflBlkApi6a:zsl_outA!#[]h!#EO+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!yfb6zp_outC!#5F;!#[Ix:cs_out_!#JZu<cs_avail!#>t]!v<'5zp_in!tps8cs!}ym!y,,5dsh_K!szq9dsh_flush!#hLq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!|{&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#AH^!{J'8z!#B8&!#LMfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#G}75proj1!x/k9!t>&ok!x5j6uar_o!#F:V3Lib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#u+A7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!{Mk7A_SHGOT!svpVAR!#6FkSHB!vbg7TrApi6a6ubt_S8!#AOqUBT_!#v?<6modulo!#<yY@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_a!#KVq8apart_ijI!$%B<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#952Peano2lt!siB5mkre!#fC34Znat5Nat2Z6inj_lt!$'872eq01I!t/5:ZM!t:,!sw$!vM$!$5&=!#dC$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wA7!su%5eKi!$%^3!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#i^A1!sxA=!sx0C!xo<4fin!#]MY:FillWinMem5!}J$!|X,5Lists7ListDef3nth!xe=prod!#msW!#3x'!#YF%_free:zr_!#MZ%K!tAA1!#62nhsz!#c`l3arr!#FS76eq_ind!#?,g!#rx&9amem_bndS!s}g4DS6a=ds6a!$3-+!s}k;!s}$!$'w%!s{k?!s{$!$-t,!t#k:!t#$ins_!#]es8ds!t#&!t{k>!u|,mask!s~lA!s~$!$=4/!#;w<9is_nonneg!#4]59SatDivModCZ_div!sP&!sW'!#BL:>pow_pos!sNC:pow!tKJmod!tK1K!#=^L2!#9fC5Psatz06!sOK4!#;'=3Pol!$D?A3!t6K2!u\N1!#?t?3!sD@2!#?tE8!#=oD2!#=oH!#>aE3!t_F5!t<I3!t<E4!t<F!smF5!{O<4lan!#Kc<4lxor!#>LY!$I[+5zaluwK!$Va?5Instr5aluop03!$$hf!#5x%Lz;update_has!#6ys9set!#7{x@set!$L6~e<set!#='+!#Cxb@!w'-_sllw!zSE7!z5<8eqb_spec!#DT;7reflect!$L{=3eqbK!#EX96Forall02I!unX6!{B%8sidecond!$7e[!sn'c_deno!wLZ!$5h+3mkE!#vJ;3app!t/c6NoVa!$+iZ!sm,2F!$8Kc3F0'K!x'i5K!#57b4expr0:!snj3!snj2!snj1!w-j1!#8PF;branch_!sX$2!tHj3!sn`6!#PN$01!#]Ng!#cA$Sym6sh0_rd!#=wE6!$Ig8or!$Hw`3rdn!#=rc2ed!$9dC1!$mt:?!s<26BvBase=bytes_le_to_Z!#30b=symex_read_le!#SN78!#SN$_r!#9C;9mod_small!#a=A9and_morph!sOB6eq_if!$=Z88!#bi$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#cgDapp!#Vjpsh_apartS!#K=J5!sOK!#?C<7div_mo!#Fs<=mod_pos_boun!sMBneg!sM25!v{%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#A+;:comparison!#A/=7!sL%e!#N`M!#LCF7!#4475False!t\?ad!uO$!#AXY!$EH$!~p&!}z$atC3!#xQ$7tactics<f_equal_help!#CyB1!#C1_9scs!#C2h=!t^%_of_rev!#m+73and!t~[!t7,7pins_okI!#>Lh0!#9%dvv!uJc8vb_go!#E`e8f!soj7rg!so$I!#?Pf!#Jm`7flat_ok!#J$<s!#lQZ!tv'sok!t/@fst!#>2J>Riscv!sE+8store_ok!wWc>!#>5$!su'!#4k2!#w|%!#4h5!#wY3e!$,I@;bv_unsigned!#<1A7!#y]%!#6';6to_na!#3bc8!zK&!{<W!$g6,6acc_in!ska<rng_acc_litZ!$e;z4FRsd!t'{3FRs!t&~f!v3~w!v3~R!$u|Z!ze%F7accs!~G\!sl'8run_accs!#Eoo5dfsCA!}=c;entry!%7k$!u\a<symexF!#~G%!#7a^9sym!%9M%1!#Uvi6!snj8!snjA!#<r`s!w|$!$?SW!sl51I!wsj!#>Q`3run!%-Q=N00!#;&@5bv_eq!#?|`reg!~M]!vu+_reg!#C3dchang!$lDZ!sn-sr_pi!$oXZ!uJ&5sr_i!#Bnainv!vyc4s_pc!sh`9mem!#M2^!v-+_log!#]oU7CatExec6wbytes!#\cRZ_to_le_!sc%!$?Io>DI_st!$/$o!t',B!t'%!#s1/!t/p;!t/%!$,8k!$Tx,9AF_!wt&!x^]D!uk%_!x/1!zAY!#Vm$;sub_frang!sobA!so-_late!#XU`@!su/here!$D;9x!#hzi!xq+7DI_eqs!$|9`@cell_write_oth!v&[!#6}+:!%+/$_sub".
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

(* DeflFast6u_M.fml0_st in the code's store order: strstart, match_length, ins_h twice *)
Definition nml0_st (T : deflate_state) : deflate_state :=
  let str' := ds_strstart T + ds_match_length T in
  let c0 := arr_get (ds_window T) str' in
  let T1 := set_match_length (set_strstart T str') 0 in
  let T2 := set_ins_h T1 c0 in
  set_ins_h T2 (update_hash T2 c0 (arr_get (ds_window T) (str' + 1))).

Lemma nml0_eqL : forall T, nml0_st T = DeflFast6u_M.fml0_st T.
Proof. intros T. destruct T. reflexivity. Qed.

Definition nx_pcL (sn se : Z) : word :=
  if sn =? se then ((waddr! (AddrA.f_deflate_fast + 0x970)) : word)
  else ((waddr! (AddrA.f_deflate_fast + 0x14c)) : word).

(* MREGSL, match_length (t4, var 41), sym_next / sym_end (a3 / a4, vars 42 / 43) as pins: S = var 32, SP = var 33 *)
Definition NPINSL : list (Z * expr) :=
  [(1, EAdd (EVar 32%nat) (ELit 128)); (5, EAdd (EVar 32%nat) (ELit 80)); (7, EAdd (EVar 32%nat) (ELit 144));
   (17, EAdd (EVar 32%nat) (ELit 5888)); (24, EAdd (EVar 32%nat) (ELit 180)); (22, EAdd (EVar 32%nat) (ELit 5900));
   (9, EAdd (EVar 32%nat) (ELit 152)); (23, EAdd (EVar 32%nat) (ELit 96)); (26, EVar 32%nat);
   (25, EAdd (EVar 32%nat) (ELit 172)); (27, ELit 2147450880); (28, EAdd (EVar 32%nat) (ELit 140));
   (30, EAdd (EVar 32%nat) (ELit 88)); (2, EVar 33%nat);
   (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3); (19, EShr (EAdd (EVar 32%nat) (ELit 172)) 3);
   (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880));
   (12, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (29, EVar 41%nat); (13, EVar 42%nat); (14, EVar 43%nat)].

(* vars: 35 strstart, 36 W, 37 c0 = window[strstart + match_length], 38 hash_shift, 39 c1 = window[.. + 1],
   40 hash_mask; &match_length (SP + 208), ins_h's shadow address (SP + 200) *)
Definition NRDSL : list (option expr) :=
  [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (ELit 0);
   RVal (EVar 36%nat); RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 128)) 3) (ELit 2147450880));
   RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0);
   RVal (EVar 39%nat); RVal (EVar 40%nat)].

Lemma nx_blkL : forall regs m1 m T,
  DI m1 m T -> AF m -> SPLL m -> MREGSL regs ->
  getr regs 29 = zw (ds_match_length T) -> getr regs 13 = zw (ds_sym_next T) -> getr regs 14 = zw (ds_sym_end T) ->
  3 <= ds_match_length T <= 258 -> 0 <= ds_strstart T -> ds_strstart T + ds_match_length T + 2 <= 2 * ws ->
  ds_strstart T + ds_match_length T + 2 < 2 ^ 31 ->
  ds_hash_mask T = hs - 1 -> 0 <= ds_hash_shift T < 32 ->
  0 <= ds_sym_next T < 2 ^ 31 -> 0 <= ds_sym_end T < 2 ^ 31 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window T) j < 256) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x708)) : word) m s6a_rom)
           (mkst R (nx_pcL (ds_sym_next T) (ds_sym_end T)) M s6a_rom)
    /\ DI m1 M (nml0_st T) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ getr R 18 = zw ((S + 96) / 2 ^ 3) /\ getr R 19 = zw ((S + 172) / 2 ^ 3)
    /\ (forall r : reg, reg_in r [10; 11; 12; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_11b ()) [] "#Ck+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Eg008:S1Ff2f1f0O<g009RS1G!s]:Q1EQ1Ff2O8g00:fS1H!sO%5flush!sI$f3O4g00<8S1I!sC%2spf6O3g00=LS1J!uP%=fS1Kf7g00>gS1LQ!vZ$?JS1MQ11!vK$1!s%$!vQ&NO1S1OO1S1PO1S1Qg00?hS1Rg00@DS1SQ15Q1QO2dO3O2g00@gS1Tg00AkS1Uf4O1O1O3Q!tK$Q1Kf8Q!tA$Q!t<0!t9&VO1S1WO1S1XQ1RQ!t&&X!t&&Q!s}$CKS1Yf5!s}39!s}-!t{$Z!sh-Z!sh0DgS1[f6!sh%g00FBS1\g00F]S1]!tf'!t`&^Q1Uf7O1O2Q1]!s2&!sI$!u-%!yQ$_!sQ%`O2!sL$g00G9S1ag00GWS1bf8!se&g00I3S1cQ1cQ1bf9O1Q1Uf9!sD%M!zd/d!vg$IPS1eQ1dg00ImS1f!xz$O1O2S1g!sG$KGS1hQ!sw+:!sw%:!sw%!sj%KcS1iQ1d!uM'1Q!x>%jO1S1kO1S1lO2S1mO2Q1Jg00L@S1ng00L^S1of;O1g00N;S1pg00NXS1q!tS&!sv$3!t[%rO3Q1\!v>$ag00P5S1sf<!tT%hQ!s2%!sV$!||$t!vE%!sV&Q1Yf=!sQ+!s2$Q1m!sI2[f>!sI+!s2$!sI+n!sL+f0O2S1uQ1hf0Q1g!sh0g00QSS1vQ!uQ$ReS1wfAO1f1O3S1x!t#&x!wJ'2!xE&yO1S1zO1S1{O2O2!~T%i201jpB1120f?Q!~NH!}o&BfAf@O<Q!z%$T?S1|g00U@S1}!tG-!s%+1!s+1!s//!s5+!|<$~O1S20!{2$!s$&S2!s,&2!s</!s9%3!t::1Q!sT74!th=!s/$2!sX2!s^'5g00VTS26!v0=O6S27!vU1Q1eg00WeS28!y{/7O1S29O2S2:fBfAO;!v`%YDS2;!wDMCfBQ!xd%g00ZUS2<!s2&[mS2=!s2&]ES2>fAO1O?!yR$J!yw$ffAO1Q!}5,3!sB-q!sB%q!sB-!s?$28!s?$!u@+O3O2O2!}H$^]S2?Q1>Q1>Q2?Q1B!s%$\g00_7S2@Q1}p,3RNGg00`?S2Ap,2fxfGQ1LQ1<!wW11!x0012!y>7!s%%!vc$BO1S2CO1S2D!wn%EO1S2F!x27!sF%GQ1RO3S2HfEg00a@S2IO5Q!ta'1g00bSS2JQ1YfDO1Q1[fDO1O2f0Q2IO5O4!vG$!|1NFf0g00d2S2K!sp$<!sg$!#;WA0O8S2L!sP$ng00eRS2M!s1%f1S2NQ1}fH!#<Q%5!~m$p!sd&!{A52Q14O1S2OO1S2PO1S2QO1S2RO1S2S!v1%TO2S2Uf3O2S2V!su$cf4g00g3S2Wf3O1O2!t,$O2S2XQ!tM%6f5f4f3O5!#3I$!#>}%2Y!#3X&11vpB1121i221w!s1$2i231a!s1$3!y3%gSS2Z!#=k+1O3S2[!zH'=Q1Kf1!#;H,2Q!x\%\O1S2]!x5&^!#;G&hgS2_Q1cp,1S!u~1~O1S2`O1S2aO1S2bO1S2cO2S2dQ!#9=%^O2S2eO2S2fO1S2gO3S2h!tV;!z+%i!tN&j!tN$Q!tI7!#41$!w>$k!z>,lO2S2mQ!t=%nO1S2oO3S2pQ16Q15O1S2q!#:T$iDS2rg00idS2s!y[$jkS2tQ2q!tZ-OO1!tW$Q!s?211!xe&u!sG;!v4$v!u<&w!sE4j!s^;9O1S2x!sB$g00kKS2yQ2q!~l$!s$&S2z!~s$kkS2{O3S2|!vf,3f1O2S2}Q1KfIf1O2O3!yH'41r!y2$4!#3\$!s$'i251MpB0125O2i261R!s3$6!}I$1|Q1}Q23Q24Q25Q!#6|32:fDfCO;Q1\Q!#6XNFfEQ1w!~_$2<!s,%=!s,%>!}{$!#6I0D!#6I=D!#6I:D!#6I6!tvSGfFQ1wfE!tv%!s,$=!s,%>fE!tv4E!tv>E!tv;E!tv5Q!#8:6Q!#85,!#6M'KQ2HfIQ!#6a0Q!#6\$H!#6\$H!#6\_Jf0Q2K!sk$<!tS$!#63%Q2M!s+$NQ1}fL!#6%'!#4N&!#4I$!#4D$!#4?'Q!#4&$!~X%2pQ2qQ!zy+!zp%M!z|%~!zs'!zn7!zi'!zd-!x@OIfHQ1wfG!x@%!s,$=!s,%>fG!x@4H!x@>H!x@;H!x@6!s{/I!s{>I!s{;I!s{3!y;MOQ2HfM!y;9L!y;%L!y;`N!y;%L!y;@P!y;kQ!#5,-!y8J!wB+K!wB>L!wB;L!wB4!s]/M!s];M!s]1!wwMSQ2HfQ!ww9P!ww%P!ww`R!ww%P!ww@T!wwkU!ww]qfO!v|;P!v|1g00lK!#:KCRfQf=!#Mf&mPS30!sY/fR!sR'fQO8!sK%n[S31Q1}!sB%fQ!w3$g00oeS32fQO1!s5$11<S33!sM'p!sM+12ES34!tY+fR!z1$g013LS3!t>&g014PS36!zL%35fRg015XS37p,1pO1Q2:O3Q1=g016eS38!uy$A!sw&0O1g017>S39Q1@O1S3:O3O1S3;Q!sP'fTf1O1Q!s?%!#>K&71x!wP$7!wP1!tP$!v21S!v2+R!v2$Q!v,%!s=$fR!z:%32fR!v$$Q!u{%!sV'!sC%!uv-S!u[+!sf$Q!ul-SQ!ug3Q!u;/U!u;4!u65!|pMXQ2HfV!|p9U!|p%U!|p`W!|p%U!|p@Y!|pkZ!|pV!xU2U!xU+T!xU/V!xU$U!xU+U!xU/V!sV$U!xU5V!xD+V!xU3V!xUAX!xUG!tl+W!tl$V!tl+V!tl/W!tl$V!tl5W!t[+W!tl3W!tlAY!tlD!zAM\Q2HfZ!zA9Y!zA%Y!zA`[!zA%Y!zA@]!zAk^!zAW!x3$Y!x3$X!x3+Y!x3/Z!x3$Y!x35Z!wz+Z!x33Z!x3A\!x3E!tW%Z!tW/[!tW$Z!tW5[!tF+[!tW3[!tWA]!tWB!ybM`Q2Hf^!yb9]!yb%]!yb`_!yb%]!yb@a!ybkb!ybW2f\!wv/^!wv$]!wv5^!we+^!wv3^!wvA`!wvC!tK+_!tK$^!tK5_!t:+_!tK3_!tKAa!tK@!yAMdQ2Hfb!yA9a!yA%a!yA`c!yA%a!yA@e!yAkf!yAW!wj$a!wj$`!wj5b!wY+b!wj3b!wjAd!wjA!t62c!s}+c!t63c!t6Ae!t6>!xxMhQ2Hff!xx9e!xx%e!xx`g!xx%e!xx@i!xxkj!xxW!wU-e!wD+f!wU3f!wUAh!wU?!sh%g!sy3g!syAi!sy<!xNMlQ2Hfj!xN9i!xN%i!xN`k!xN%i!xN@m!xNkn!xNW5fi!w@3j!w@Al!w@=!sf%k!sfAm!sf:!w~MpQ2Hfn!w~9m!w~%m!w~`o!w~%m!w~@q!w~kr!w~Ym!w,Ap!w,:fV!#aDOpfoQ1wfnO1Q2<!s,%=!s,%>fn!#aD%g017`S3<Q1}fpg018cS3=!ti&!$$_%g019kS3>g01:JS3?!s8$:iS3@Q1nQ1wfo!$#q$v!s5/O7!yh$!s~+<;S3A!s~'dQ3>!s%$?O1O1S3BQ!sr%2<!sr0!s5'!sr3=AS3C!sr-!se+=!se1=!se-g01>GS3D!sj'?RS3E!sj%!v[&1SQ2>!sX$6!sV%@XS3F!sV$!sH$!sD'4!sD%AaS3G!sA23!sA%C=S3H!wmMqf!sg+<g01DRS3I!sK$!vk&!u~&!uF&!sQ'5!y|/!}6MuQ2Hfs!}69r!}6%r!}6`t!}6%r!}6@v!}6kw!}6W!y_$rQ!{N3!zP'Q!{?+q!{?1q!zK3sQ!{:0!{,-r!{,1r!s`6!{$:!s`0=!s`0D!s`&!zv7r!zv&Q!zq%s!zV+r!zq&Q3G!s<2!#9&$!zgNtfs!sb'<Q!zb-r!zb%!s,$!u$$!sL'!zb1!us+t!vU<s!vU1s!vU3t!vU<!s`0=!s`0D!s`&!vU7s!vU1t!v?+s!vU-!s<1!vUTuft!sb'!vU0s!vU%!s,$!u$$!sL'5!~7WyQ2Hfw!~79v!~7%v!~7`x!~7%v!~7@z!~7k{!~7\v!yt<u!yt1u!yt3w!yt<v!yt1v!yt3w!yt9v!yt1w!y^+v!yt-!s<1!ytTxfw!sb'!yt0v!yt%!s,$!u$$!sL'5!}I7x!uq<w!uq1w!uq3x!uq9w!uq1x!u[+w!uq-!s<1!uqTyfx!sb'!uq0w!uq%!s,$!u$$!sL'5!|eU}Q2Hf{!|e9z!|e%z!|e`|!|e%z!|e@~!|ejp+01@!|h\z!y;<y!y;1y!y;3{!y;9z!y;1{!x}+z!y;-!s<1!y;T|f{!sb'!y;0z!y;%!s,$=!s,%!sL%5!|+0!u5$|!u59{!u51|!tw+{!u5-!s<1!u5T}f|!sb'!u50{!u5%!s,$=!s,%!sL%5!{HRp+01BQ2H!y1$!{N9~!{N%~!{N_p+01A!{Q%~!{Q?p+01C!{TnD!{TW!xc$~!xc9}!xc0!vT$!xP+~!xf,!s?5!xiS!vP$!w\&!sh%!xo0~!xo%!s,$=!s,%!sL%5!z|-!tq'A!tX'!sv$!tt1!sB4!twWB!sp$!sk-!tz/!s:&Q2<!s0+=!s0+!sX+5!zuTF!zu&D!zu8p+01C!zx$!s0&!z{aE!z{$!sq'!z~@G!z~nH!z~W!xe'C!xI/B!xe1D!sB/C!xeZE!wE&!sk+!xe3C!xe+C!xe+C!xe+C!xe+!te+E!te/D!teZ!tj%!sk-!te3D!te+D!te+D!te+D!te%!zJPJ!zJ&H!zJ<G!zJ+G!zJcI!zJ+G!zJCK!zJnL!zJW!xD$G!xD/F!xDZI!v~&>!uo,!xD1G!xD+G!xD+G!xD+G!xD&!tGUJ!tL$!sm&H!tG6H!tG+H!tG+H!tG+HO1O5!ycPN!yc&L!yc<K!yc+K!yccM!yc+K!ycCO!ycnP!ycW!w~QL!uK$!wL&J!uS&g01EdS3!xB$LO1Q1\!sz&!s6+Q34g01G;S3K!t1@!t#&KO1O8!vg$!si%!{A%5!x-%!sa$!sW$O2S3LQ1E!#fl3p+01N!#vZ@!z+1L!z++L!z++L!z++L!z+TR!z+&P!z+<O!z++O!z+cQ!z++O!z+CS!z+nT!z+S!sP%f0Q!y@%N!y@2O!y@'Q!y;IN!y;'P!sd%!y;-OQ!y-=Q!#|bB!t`,P!t`RO!t`'Q!sd%!t`-P!t`>R!#x]>!zf1P!zf+P!zf+P!zf+P!zfTV!zf&T!zf<S!zf+S!zfcU!zf+S!zfCW!zfnX!zf[!xw,R!xwRR!xw'T!ud%!xw-S!xw>U!#~VB!tNKS!tN'U!tS$!tN/T!tN>V!#zi<!zE1T!zE+T!zE+T!zE+T!zETZ!zE&X!zE<W!zE+W!zEcY!zE+W!zEC[!zEn\!#6,\!xeKU!xe'W!x<$!xe/W!xe>Y!$$PA!w`%!sf=Z!$$P:!yK1X!yK+X!yK+X!yK+X!yKT^!yK&\!yK<[!yK+[!yKc]!yK+[!yKC_!yKn`!yK]!w}$Z!w}>]!w}I[!w}+[!w}+[!w}+[O1O5g01HM!vmC!%1x'ra!vz/,2HH!vn%1!%%>$E!sD$O2Q1]!sN&!%+H-kO1S3MO1S3NO2S3OO2S3PO2S3Q!si-ap,1SO2S3R!$uR$p,!$sH2!%$J32uO1S3SO1S3T!$yY33UO2S3VQ!t=%WO2S3X!t='hQ1a!#{='!u+$Q1c!#{N,gO2S3Y!sa&ZO2S3[!tx/!#pg'!sa,A!sa-!s^$O2S3\!s[1C!s[3!#gk'e!vK$!$]V'2S3]!sm-^!sm17!sm3!$/h,!s[,_!s[1E!s[3!s7&!w$1OO1S3`O1S3a!vb%b!sx-c!sx/g01IhS3d!yC$!s~/!s8'Q1cQ2Wg01JnS3eQ1ng01KNS3fQ2>!u^'!u`$gO1S3hg01LiS3i!sD/S3jO2S3kO2S3l!tU+m!tR/NFS3n!tR-h!tR$!s8'!#k^$g01OKS3o!t%1pO2S3qO2S3r!t%+sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3z!#6^%QQ3z!#5OOc!#5O%a!#5O;`!#5O'`!#5Obb!#5O'`!#5OBd!#5Ome!#R%V!vh$1\Q3XQ3y!vqPg!vq&e!vq<d!vq+d!vqcf!vq+d!vqCh!vqni!vqW!vh$1\Q3[Q3x!vqPk!vq&i!vq<h!vq+h!vqcj!vq+h!vqCl!vqnm!vqW!vh$1\Q3\Q3w!vqPo!vq&m!vq<l!vq+l!vqcn!vq+l!vqB20!vqm21!vqW!vh$1\Q3^Q3v!vqO23!vq%21!vq;20!vq'20!vqb22!vq'!sq$!vq@4!vqn5!vqW!vh$1\Q3_Q3u!vqP7!vq&5!vq<4!vq+4!vqc6!vq+4!vqC8!vqn9!vqW!vh$1\Q3cQ3t!vqP;!vq&9!vq<8!vq+8!vqc:!vq+8!vqC<!vqn=!vqW!vh$1\Q3mQ3s!vqP?!vq&=!vq<<!vq+<!vqc>!vq+<!vqC@!vqnA!vqWmQ3sg01Pdp!#O7c!%R6$F!#IH%FQ1EO2O2g01R8!t'i!sN'O2S3{Q1]!s6'Q1M!%@|$3|O2S3}!tC$SP!tC]A!tC'g01TfS3~Q3L!#QY93SO1S40O1S41O2S42O2S43!tP$V9!tPU!#Ql41Q12Q2DO1S44!#Q_145!t~,S4!$S:%WUS47!#pD'45O2S48!s-&9Q1\Q47p!%+D$XfS4:O2S4;!s=%!#Q}14<!s='!#QY-S4=!s='!#Q;&3]O2S4>!s='!#Pc-S4?!s='!#PE%g01YjS4@O2S4A!s?$!#O^'3kO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4I!sz$9Q4H!~bPG!~b&E!~b<D!~b+!%OZZ!wY%+02F!~b+!%O[E!s\$f0O8S4JQ!#3-7H!#3-mI!#3-U!w4%1\Q4;Q4G!w=PK!w=&I!w=<H!w=+H!w=cJ!w=+!%DA'!vq;L!vqnM!vqW!vh$1\Q4<Q4F!vqPO!vq&M!vq<L!vq+L!vqcN!vq+L!vqCP!vqn!%A}V!vh%1\Q4=Q4E!vqPS!vq&Q!vq<P!vq+P!vqcR!vq+P!vqCT!vqn!%@wV!vh%1\Q4>Q4D!vqPW!vq&U!vq<T!vq+T!vqcV!vq+T!vqCX!vqnY!vqW!vh$1\Q4?Q4C!vqP[!vq&Y!vq<X!vq+X!vqcZ!vq+X!vqC\!vqn]!vqW!vh$1\Q4AQ4B!vqP_!vq&]!vq<\!vq+\!vqc^!vq+\!vqC`!vqna!vqWAQ4B!z2%!#@GA!uO$!%KV%1[2S4!tB$_O!%KA%\IS4L!uK&!%3\$4:!v[%!s=,!#EQ/!sB4A!sB>!#E[,!sB4!#E`,!sB4!#o+&4@!x7&n!s%$]!#Ef+f1O2S4M!#n]$f2!s5%NQ3lO2S4O!#ri$f2O2S4Pg01]VS4Q!t,&df4f3O4!w5%S4R!w>+000i284len'!wL$8i292P!s2%9!vL%^bS4S!tu+!#I=&1FO2S4TQ1!w9&O2S4!%FV$g01`2S4V!w9,!uA-n!uA0WQ1]Q4NQ3rO2S4XQ!tg1!t_%!tY/aNS4Y!we5!z4$!s?+!$|30!s?-!#IM-3!#v7&qO2S4Z!sK&`!#p~-q!z]'!zW1!s$/!~5Pd!~5&b!~5<a!~5+a!~5cc!~5+a!~5Ce!~5n!%9SV4!tu'!{w0b!}N9b!}N>b!}N>b!}N>b!}N>b!}N;4MQ4OQ4PQ!|r+g!|r1[!{1>Q!|_+bQ4TQ!|G&Q!|B%b!|B/4WQ4XQ!ssBY!v853!s?0!{y9b!{y3!{n+c!{nS!vQ/c!x$9c!x$>c!x$>c!x$>c!x$>c!x$Mh!x$1\!x$Hc!x$5c!x$6\!x$Ec!x$;c!x$;c!x$<d!x$P!#4nOh!#4n%f!#4n;e!#4n'e!#4nbg!#4n'e!#4nBi!#4nm!%AIV!z0+e!{_9f!{_>f!{_>f!{_>f!{_>f!{_Mk!{_1]!{_Hf!{_5f!{_6]!{_Ef!{_;f!{_;f!{_<g!{_Q!vO/g!wg>g!wg>g!wg>g!wg>g!wgMl!wg1^!wgHg!wg5g!wg6^!wgEg!wg;g!wg;g!wg<h!wgN!#4FOl!#4F%j!#4F;i!#4F'i!#4Fbk!#4F'i!#4FBm!#4Fmn!#4F^i!{F>j!{F>j!{F>j!{F>j!{FMo!{F1_!{FHj!{F5j!{F6_!{FEj!{F;j!{F;j!{F<k!{FO!vM/k!wI>k!wI>k!wI>k!wIL30!wI1`!wIHk!wI5k!wI6`!wIEk!wI;k!wI;k!wI<l!wIL!#3gN30!#3g%n!#3g;m!#3g'm!#3gbo!#3g'm!#3gA31!#3gl32!#3g^m!{$>n!{$>n!{$>n!{$M3!{$1a!{$Hn!{$5n!{$6a!{$En!{$;n!{$;n!{$<o!{$M!vK/o!w'>o!w'>o!w'M4!w'1b!w'Ho!w'5o!w'6b!w'Eo!w';o!w';o!w';30!w'J!#3'O4!#3'$32!#3':31!#3'&31!#3'a33!#3'&!sq$!#3'?5!#3'm6!#3']31!zb=32!zb=32!zbM7!zb1c!zbG32!zb432!zb6c!zbD32!zb:!uU2!s?1!zb:3!zbK!vI/3!ve>3!veM8!ve1d!veH3!ve53!ve6d!veE3!ve;3!ve;3!ve<4!veH!~GP8!~G&6!~G<5!~G+5!~Gc7!~G+5!~GC9!~Gn:!~G_5!zD>6!zDM;!zD1e!zDH6!zD56!zD6e!zDE6!zD;6!zD;6!zD<7!zDI!vG/7!vGM<!vG1f!vGH7!vG57!vG6f!vGE7!vG;7!vG;7!vG<8!vGF!}cP<!}c&:!}c<9!}c+9!}cc;!}c+9!}cC=!}cn>!}c_9!y~M?!y~1g!y~H:!y~5:!y~6g!y~E:!y~;:!y~;:!y~<;!y~Fg01bb!#4:&g01d<g01dW!s8'!}f$g01ei!s83g7!s\-h<Q2tg01iRS4hg01jVg01kZQ1<g01l@O2O1Q2yQ4hO1O3!vD$g01mM!sw%1g01nf!s2&!td%fIO3!uZ%!yb+;g020>S4i!%uW&!s%/BO1S4jO1S4kO1S4lO1S4mO1S4nO1S4og021NS4pO5!sv-Q4pQ!sA$2^S4q!%@n&!sF+<Q4iQ4oQ!s\1<!s\%Q4qO!${LO3A!}Y&?!}Y<>!}Y+>!}Yc@!}Y+>!}YCB!}YnC!}YV!tW+>!w68?!w6-!wF%!',@5!ui$!vG%!s_+AQ1cQ2UQ2cO2S4rQ4o!$Q;'5!sO81!&tz18O1S4s!$Ns'2S4tQ4o!$zD7!z7$uO1S4v!$OE$wO2S4x!t7>yO1S4yO2S4z!s{-3bO2S4{!toG2Q1WO1S4|!t?%}!s,%~O2S50!tu12SO1S51O2S52!t$:!tF$53!uU81Q!t2%!u{&54!sj:!uj$55!vA;2!$}P$56!tw$57!s,%8O2S59!uf=!$+O$S5:!s}42b!sh%;O2S5<!sh>Q!sh%=!tg;1Q12Q!$TO12S5>!sy;tO2S5?!st$MQ!&zz5!s%-3M!s|0!s$&S5@O1S5A!u&=!x<$2S5B!vk=!%%F%2Q!%%<$S5C!u73D!y\>8O1S5EO2S5F!u?'NO1S5G!sZ:2xO2S5H!sR$^!sJ:!wP%I!u%%!&vT9!xl%!u#%JO2S5K!&vL$5L!uV4!s%C5@O1!s$=S5!wA$S5NO2S5O!|_F!'-3+S5PO2S5Q!u@4!}f$5R!u%&SQ!t'%T!z:>`O1S5UO2S5V!yGH!s%5!u]A!u#'W!uWG\O1S5XO1S5Y!s\%ZO2S5[Q4oQ5R!xC;!}W$\!zF-!s\%]!t?G!&|%'O2S5^!#3c:sO1S5_!u@'`O2S5a!t\;!sp$b!sp157O1S5cO2S5d!tdGCO1S5e!t>'fO2S5g!#6/1RO1S5hO2S5i!sx=!}$$2S5j!}[>2!sL$S5k!ws/lO2S5m!uY;!u?$nQ4oQ2!sJ<!ti$o!w[/!u=$p!t{>Y!t{%q!t#$!vF?;O1S5rO2S5s!y0$K!#<{-!sO-3!#7@%!#;Z8!zz%!um0uO2S5v!&-U0!s$G!#BCO!%iL%3!%iL;3!%iL'3C!#BCb!%iL'3C!#BCB!%iLm3H!#BC^CQ!#AA>DQ!#@r$!#@I3DQ!#@6$!#@&3DQ!#?U$!#?A3DQ!#?6$!#>n3DQ!#>c$!#>53DQ!#=}$!#=d3DQ!#=T$!#=&3DQ!#<w$!#<:3DQ!#<&$!#;K3DQ!#;8$!#;03DQ!#:}9DQ!#:r$!#9;3DQ!#8q$!#8O3DQ!#8<$!#7<3DQ!#6l9DQ!#6a$!#6U3DQ!#66$!#5h3DQ!#5]$!#5I3DQ!#4|$!#4h3DQ!#4X$!#4$3DQ!#3u9DQ!#3j$!#3^3DQ!#3N9DQ!#3;6DQ!#3'$!~[X!t,/E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\;E!z\8E!z\\!#:7O!%u9%3!%u9;3!%u9'3G!#:7b!%u9'3G!#:7B!%u9m3L!#:7^G!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;;H!~;8H!~;]!t'/I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA;I!zA8I!zAZ!#9TO!&%&%3!&%&;3!&%&'3K!#9Tb!&%&'3K!#9TB!&%&m3P!#9T^K!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x;L!}x8L!}x[!t%/M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~;M!y~8M!y~X!#8vO!&3t%3!&3t;3!&3t'3O!#8vb!&3t'3O!#8vB!&3tm3T!#8v^O!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}];P!}]8P!}]Y!t#/Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc;Q!yc8Q!ycV!#8@O!&=N%3!&=N;3!&=N'3S!#8@b!&=N'3S!#8@B!&=Nm3X!#8@^S!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B;T!}B8T!}BW!s}/U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH;U!yH8U!yHT!#7bO!&Fk%3!&Fk;3!&Fk'3W!#7bb!&Fk'3W!#7bB!&Fkm3\!#7b^W!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#;X!}#8X!}#U!s{/Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,;Y!y,8Y!y,R!#7+O!&PL%3!&PL;3!&PL'3[!#7+b!&PL'3[!#7+B!&PLm3`!#7+^[!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d;\!|d8\!|dS!sy/]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj;]!xj8]!xjP!#6NOb!#6N%`!#6N;_!#6N'_!#6Nba!#6N'_!#6NBc!#6Nmd!#6N^_!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I;`!|I8`!|IQ!sw/a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO;a!xO8a!xON!#5pOf!#5p%d!#5p;c!#5p'c!#5pbe!#5p'c!#5pBg!#5pmh!#5p^c!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-;d!|-8d!|-O!su/e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x4;e!x48e!x4L!#5:Oj!#5:%h!#5:;g!#5:'g!#5:bi!#5:'g!#5:Bk!#5:ml!#5:^g!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k;h!{k8h!{kM!ss/i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq;i!wq8i!wqJ!#4\On!#4\%l!#4\;k!#4\'k!#4\bm!#4\'k!#4\Bo!#4\l40!#4\^k!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P;l!{P8l!{PK!sq/m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV;m!wV8m!wVH!#3~N42!#3~$40!#3~;o!#3~'o!#3~a41!#3~'o!#3~A43!#3~m4!#3~^o!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5:40!{5740!{5I!so/1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;;1!w;81!w;F!#3HO6!#3H%4!#3H:43!#3H&43!#3Hb5!#3H&!sq$!#3H?7!#3Hm8!#3H]43!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr;4!zr84!zrG!sm/5!vx;5!vx;5!vx;5!vx;5!vx;5!vx;5!vx;5!vx;5!vx;5!vx;5!vx;5!vx85!vxD!~jP:!~j&8!~j<7!~j+7!~jc9!~j+7!~jC;!~jn<!~j_7!zW;8!zW;8!zW;8!zW;8!zW;8!zW;8!zW;8!zW;8!zW;8!zW;8!zW;8!zW88!zWE!sk/9!v];9!v];9!v];9!v];9!v];9!v];9!v];9!v];9!v];9!v];9!v]89!v]B!~4P>!~4&<!~4<;!~4+;!~4c=!~4+;!~4C?!~4n@!~4_;!z<;<!z<;<!z<;<!z<;<!z<;<!z<;<!z<;<!z<;<!z<;<!z<;<!z<8<!z<C!si/=!vB;=!vB;=!vB;=!vB;=!vB;=!vB;=!vB;=!vB;=!vB;=!vB8=!vB@!}VP!+G~%4@!}V<?!}V+?!}VcA!}V+?!}VC!+H/m4D!}V_?!yy;@!yy;@!yy;@!yy;@!yy;@!yy;@!yy;@!yy;@!yy;@!yy8@!yyA!sg/A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#;A!v#8A!v#>!|xP!%_[%4!%_[;4!%_['4!%_[b4!%_['4!%_[B4!%_[m4!%_[^4C!y^;!%Z~:4!%Z~:4!%Z~:4!%Z~:4!%Z~:4!%Z~:4!%Z~:4!%Z~74!%Z~>!se0!%V-:4!%V-:4!%V-:4!%V-:4!%V-:4!%V-:4!%V-:4!%V-74!%V-<!|BP!%Uf%4!%Uf;4!%Uf'4!%Ufb4!%Uf'4!%UfB4!%Ufm4!%Uf^4G!yC;!%Q6:4!%Q6:4!%Q6:4!%Q6:4!%Q6:4!%Q6:4!%Q674!%Q6<!sc0!%L>:4!%L>:4!%L>:4!%L>:4!%L>:4!%L>:4!%L>74!%L>:!{dP!%Kv%4!%Kv;4!%Kv'4!%Kvb4!%Kv'4!%KvB4!%Kvm4!%Kv^4K!y$;!%GF:4!%GF:4!%GF:4!%GF:4!%GF:4!%GF74!%GF:!sa0!%BN:4!%BN:4!%BN:4!%BN:4!%BN:4!%BN74!%BN8!{-P!%B-%4!%B-;4!%B-'4!%B-b4!%B-'4!%B-B4!%B-m4!%B-^4O!xe;!%=V:4!%=V:4!%=V:4!%=V:4!%=V74!%=V8!s_0!%8^:4!%8^:4!%8^:4!%8^:4!%8^74!%8^6!zPP!%8>%4!%8>;4!%8>'4!%8>b4!%8>'4!%8>B4!%8>m4!%8>^4S!xJ;!%3f:4!%3f:4!%3f:4!%3f74!%3f6!s]0!%-n:4!%-n:4!%-n:4!%-n74!%-n4!yrP!%-N%4!%-N;4!%-N'4!%-Nb4!%-N'4!%-NB4!%-Nm4!%-N^4W!x/;!%%v:4!%%v:4!%%v74!%%v4!s[0!$|~:4!$|~:4!$|~74!$|~2!y<P!$|^%4!$|^;4!$|^'4!$|^b4!$|^'4!$|^B4!$|^m4!$|^^4[!wl;!$x-:4!$x-74!$x-2!sY0!$s6:4!$s674!$s60!x^P!$rn%4!$rn;4!$rn'4!$rnb4!$rn'4!$rnB4!$rnm4!$rn^4_!wQ;!$n>74!$n>0!sW0!$iF74!$iF-!x$P!$h~%4!$h~;4!$h~'4!$h~b4!$h~'4!$h~B4!$h~m4!$h~^4c!w68!$dN-g023j!ur'g025=!v3C!++#3!v@%!+-n$O!-2d%g026QS5wp,1SQ!&So$xQ1aO3g0271!sp&3HWF!y7%1]!&Ga&zO1S5yO1S5z!-8[,2S5{!sK$!s8'Q!&S475y!&H<+!&[]$5}O1S5~O2S60O2g028@!tK;3O!-4c-2Q1h!s5,!+/]%2xO2S61O2!sq$9O!sq8aQ3j!se%3j!+0=&tO2S62O2S63!sa$:]S64!w/^Q3?!,V-'1Rg02<4S65g02<PS66g02=;S67!sL-!t_%1a!u`'O2S68g02=SS69!z}&67Q2WQ1hg02>8S6:Q3?Q1ag02>ZS6;Q1nQ1aO2S6<!tI,!vU&!sD&!t%,=O<Q2yg02?4S6>O1g02?`S6?Q!s3&@@S6@Q1n!s3%^S6A!s3'A<S6Bg02A`S6C!s;'BKS6Dg02BjS6EQ6Eg02CJS6Fg02CjS6G!z/%DUS6H!tu,Ig02E8S6JQ!s<&!tm,KO4g02E_S6LO7g02F?Q!t;&Q6FO2S6Mg02Faf0f2Q6;Q2rg02GSS6NO2S6OQ1J!s9%H3f0f2O2Q6NO3dg02H_!tM%f1O3O4S6Pi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q68f0i2=7__arith!s<$=O4i2>7liafas!sO%>Q1RQ65Q66Q67!,\#+>Q4oO1S6Q!x\&!wd&1M!-V;$6RO2S6SQ!x_4Q6:!xA5=Q6QQ6R!xJ&!sb%T!xE$!x3$Q!x;&Q!x6&Q!x1&Q6B!vj,DQ!wu$Q6FQ!wk$Q6KQ!wV+!sy%UO4Q6LO7Q6MQ6P!vF%!v:%!v1'Sf0!u~'!us%O@g02I>S6Vg02JES6Wg02JaS6X!wD$nO2S6YQ3?g02KAQ45!|j%2sp!|o1O6S6Zg02LTS6[!s`%!|/$aO4S6\O4Q6WQ6Y!v7+6ZQ6\O4S6]O2p+04eQ!-qJ,p+04l!&qd%Z!s<0m!s<%!#7{$!#7x$mQ2^O2Q2g!sA8jO2Q2o!sA7!-XH+PO1S6^!-Wf$6_O2Q1T!&`7%52!&`'$6`!&`'$6aO1S6bO3!t53w!s\,n!sQ&cO1S6d!-T='!#<wM5!'Fw%4!'Fw;4!'Fw'4!'Fwb4!'Fw'4!'FwB5!'Fwm5!'FwV!x{2!xE550!-\M,!}c$!xB$e!wd%5RO1S6f!s\=3|!sW&g!sW&iO1S6h!sW=5!-g%%6i!sW&]O1S6j!tf@4sO1S6k!s_&l!s_&mO1S6m!t8>U!sW&n!sW&KO1S6!uxA56O1S6p!s_&q!s_&vO1S6r!s_=6R!sW&s!sW&pO1S6t!t8@3SO1S6u!s_&v!s_%2dO1S6w!v'A|O1S6!-a:$S6y!s_$p,1S!,?<&!s]:20O1S6z!s]&{!t>&!vb$|!y'A1!&u=$6}O1S6~!sg%70!u`&NO1S7!tHA3`O1S72!s_&!-{z$Q5aO1S74!u`AuO1S75!s_&6!s_&dO1S77!#3V0!s\,d!sT&8!uW&UO1S79!#3Y&!s$5!tM31!#5q;51!#5q;51Q6_O2Q!#5=251!#5=$!#5&Y!'Hv%5!'Hv;5!'Hv'51!#5&a5!'Hv'!sq$!#5&?!'Hvm5!'HvS!sP%!-U[%!w-'2Q6eO2Q!#4W63Q6gO2Q!#4A63Q6iO2Q!#4'63Q6lO2Q!#3e63Q6nO2Q!#3O63Q6qO2Q!#3163Q!~{$!~s73Q!~]$!~U73Q!~?B3Q!~%$!}y73Q!}[$!}S73Q!}=$!}573Q!|w$!|o43Q!|a$!|YO4!w@=4!w@=4!w@=4!w@=4!w@=4!w@=4!w@=4!w@C4!w@=4!w@=4!w@=4!w@:4!w@C!so35!#4q<5!#4q<5!#4q95!#4q_!'KH%5!'KH;5!'KH'5!'KHb5!'KH'5!'KHB5!'KHm5:!#4qg6!|<=7!|<=7!|<=7!|<=7!|<=7!|<=7!|<=7!|<C7!|<=7!|<=7!|<=7!|<:7!|<S8!v{=8!v{=8!v{=8!v{=8!v{=8!v{=8!v{C8!v{=8!v{=8!v{=8!v{:8!v{A!sm39!#47<9!#47<9!#4799!#47_!'Mt%5!'Mt;5!'Mt'5!'Mtb5!'Mt'5!'MtB5!'Mtm5>!#47g:!{w=;!{w=;!{w=;!{w=;!{w=;!{w=;!{wC;!{w=;!{w=;!{w=;!{w:;!{wQ<!v^=<!v^=<!v^=<!v^=<!v^=<!v^C<!v^=<!v^=<!v^=<!v^:<!v^?!sk3=!#3U<=!#3U<=!#3U9=!#3U_@!#3U%>!#3U;=!#3U'=!#3Ub?!#3U'=!#3UBA!#3UmB!#3Ug>!{Z=?!{Z=?!{Z=?!{Z=?!{Z=?!{ZC?!{Z=?!{Z=?!{Z=?!{Z:?!{ZO@!vA=@!vA=@!vA=@!vA=@!vAC@!vA=@!vA=@!vA=@!vA:@!vA=!si3A!~s=A!~s=A!~s:A!~s`D!~s&B!~s<A!~s+A!~scC!~s+A!~sCE!~snF!~shB!{==C!{==C!{==C!{==C!{=CC!{==C!{==C!{==C!{=:C!{=MD!u|=D!u|=D!u|=D!u|CD!u|=D!u|=D!u|=D!u|:D!u|;!sg3E!~9=E!~9=E!~9:E!~9`H!~9&F!~9<E!~9+E!~9cG!~9+E!~9CI!~9nJ!~9hF!zx=G!zx=G!zx=G!zxCG!zx=G!zx=G!zx=G!zx:G!zxKH!u_=H!u_=H!u_CH!u_=H!u_=H!u_=H!u_:H!u_9!se3I!}W=I!}W=I!}W:I!}W`L!}W&J!}W<I!}W+I!}WcK!}W+I!}WCM!}WnN!}WhJ!z[=K!z[=K!z[CK!z[=K!z[=K!z[=K!z[:K!z[IL!uB=L!uBCL!uB=L!uB=L!uB=L!uB:L!uB7!sc3M!|u=M!|u=M!|u:M!|u`P!|u&N!|u<M!|u+M!|ucO!|u+M!|uCQ!|unR!|uhN!z>=O!z>CO!z>=O!z>=O!z>=O!z>:O!z>GP!t}CP!t}=P!t}=P!t}=P!t}:P!t}5!sa3Q!|;=Q!|;=Q!|;:Q!|;`T!|;&R!|;<Q!|;+Q!|;cS!|;+Q!|;CU!|;nV!|;hR!yyCS!yy=S!yy=S!yy=S!yy:S!yyET!tZ=T!tZ=T!tZ=T!tZ:T!tZ3!s_3U!{S=U!{S=U!{S:U!{S`X!{S&V!{S<U!{S+U!{ScW!{S+U!{SCY!{SnZ!{ShV!yV=W!yV=W!yV=W!yV:W!yVCX!t==X!t==X!t=:X!t=1!s]3Y!zk=Y!zk=Y!zk:Y!zk`\!zk&Z!zk<Y!zk+Y!zkc[!zk+Y!zkC]!zkn^!zkhZ!y9=[!y9=[!y9:[!y9A\!sx=\!sx:\!sx/!s[3]!z1=]!z1=]!z1:]!z1``!z1&^!z1<]!z1+]!z1c_!z1+]!z1Ca!z1nb!z1h^!xt=_!xt:_!xt?`!s[:`!s[,!sY3a!yO=a!yO=a!yO:a!yO`!,G2%5!,G2;5!,G2'5!,G2b5!,G2'5!,G2B5!,G2m5f!yOhb!xW:c!xW=d!xW=d!xW=d!xW:d!xW4!s_2e!t==e!t==e!t=:e!t=1!ylP!,@0%5!,@0;5!,@0'5!,@0b5!,@0'5!,@0B5!,@0m5!,@0V!v~/g!wt=h!wt=h!wt:h!wt2!s]2i!sx=i!sx:i!sx/!xlP!,8V%5!,8V;5!,8V'5!,8Vb5!,8V'5!,8VB5!,8Vm5n!xlbk!wW=l!wW:l!wW0!s[2m!s[:m!s[,!x2O6!$i$%5!$i$;5!$i$'5!$i$b5!$i$'5!$i$B6!$i$m62!x2bo!w:960!w:-46Q!-#zY65!wI%63!wI;62!wI'62!wIb64!wI'!sq$!wI@6!wIn7!wIV!-#V\69!vq&7!vq<6!vq+6!vqc8!vq+6!vqC:!vqn;!vqW!-#V[6=!vq&;!vq<:!vq+:!vqc<!vq+:!vqC>!vqn?!vqW!-#V[6!+l7%6!+l7;6!+l7'6!+l7b6!+l7'6!+l7B6!+l7m6!+l7V!-#V\6E!vq&C!vq<B!vq+B!vqcD!vq+B!vqCF!vqnG!vqW!-#V[6I!vq&G!vq<F!vq+F!vqcH!vq+F!vqCJ!vqnK!vqW!-#V[6M!vq&K!vq<J!vq+J!vqcL!vq+J!vqCN!vqnO!vqWAQ4Bg02M4!u?&!%?C7!-ni-7:!s@$!0v|/2Q5}O1S7;O1S7<O2S7=O2!w5%!vYRN!ws$!vc$!vW%!0ab2!0r#;45O6S7>!t61Q2:!s|,!0b/N!t_+O!sf$!-ve$6MO!-ve%!s0%=!s0+>!s0&!0[/0!sE'!0Uq9!sE+!0Q?5!t$+!0bJ3!{\O!-;e%6!-;e;6!-;e'6!-;eb6!-;e'6!-;eB6!-;em6!0U^W!yk1!yL:Pp+06O!yLXR!w<%!yL%!/7v'6!/7v'6!/7v'!vK$!yL4P!yLAP!yL>PO!0hp_!u9+S!u>$!u9&Q!u9+Q!u9+Q!u9+Q!u97Q!u9AQ!u9>QO!0i3\p+06!-@Q%6!-@Q;6!-@Q'6!-@Qb6!-@Q'6!-@QB6!-@Qm6!-@QV!xpRU!uK$!xp&S!xp+S!xp+S!xp+S!xp'3<!ub&U!,:i,!/~e9!wE+!/~h'!s8+!/sd,!ss&!/tI8!si3!s8-!si5!/kJ8!si4=!si3D!si,!,?-%!vQ&1S!uu&T!/cb26U!sI$!sE-!yq$3G!sB8!xc$!/NbH!z5,!t`%!sk,!/Sb16!/=U'6!/=U'6!/=U'!sX$!%~p3!}u/U!}uAU!}u>U!}ub!-GU%6!-GU;6!-GU'6!-GUb6!-GU'6!-GUB6!-GUm6]!#pG[!{8+W!|pIV!|p4V!|,6X!|p?W!|p4W!si9!|p=W!|p4W!|p6X!|p<W!|p4X!|T/W!|p1!sB4!|pW!z$%!sk-!|p3W!|p+W!|p+W!|p+W!|pCX!|pAX!|p>X!|p5!%Qz$!to1Y!to+Y!to+Y!to+YO1!%j3$!t$%!yJ/Z!wt%!#pN,n!y#0!sF&!u37!xc/!sM&q!sM2g02NCS7?Q!/6b$!sO&1Q3p!u|0cQ2WQ3e!s{$f!sO/O2O1S7@Q!/8L$!s<'S7AO2!-F5%!%cU&!s9$1]Q3hQ7@!wR0!#4>N!$+0%6!$+0;6!$+0'6!$+0b6!$+0'6!$+0B6!$+0m6b!#kwY!yN1\!yNB]!yNI]!yN9Q!yI/]!yIK]!yI,B!yI,!s<$S7C!yI5C!yI,B!uw/g02OQS7D!uj3^!t{%n!#5_+`!#7?;f0!#7//_!#5Y$i2?1z!vv$?f7Q1gf1O6!st,_!#85<1g!su0!tX$O7g02Om!,VG-fU!uW/!s?'O2S7E!u`$YQ4!xQ%!{J$!-V5D6a!0r&$4!yP%O!-K[/6!-K[86!-K[=6!-K[=6!-K[=6!-K[=6!-K[L6!-K[07F!{k+!{q'!,[;56!-K[46!-K[5!ssBY!v853!s?0!,[;76!-K[;6c!-TK}6!/Av%6!/Av;6!/Av'6d!#5^b!/Av'6d!#5^B!/Avm6!/AvV4!tu'!z?0!-Fh86e!{n>e!{n>e!{n>e!{n>e!{nMj!{n1G!{nHe!{n5e!{n6G!{nEe!{n;e!{n;e!{n<f!-TK]6f!x$9!-Kj=6!-Kj=6!-Kj=6!-Kj=6!-KjL6!-Kj07H!x$H!-Kj46!-Kj5!ssBY!v853!s?0!x$9!-Kj;6g!-TK{6!/Ks%6!/Ks;6!/Ks'6h!#4nb!/Ks'6h!#4nB!/Ksm6!/KsV!z0+h!{_9!-GB=6i!{_>i!{_>i!{_>i!{_Mn!{_1I!{_Hi!{_5i!{_6I!{_Ei!{_;i!{_;i!{_<j!-TK[6j!wg>!-L'=6!-L'=6!-L'=6!-L'L6!-L'07J!wgH!-L'46!-L'5!ssBY!v853!s?0!wg9!-L';6k!-TKy6!/UH%6!/UH;6!/UH'6l!#4Fb!/UH'6l!#4FA7!/UHm71!#4F^l!{F>!-G~=6m!{F>m!{F>m!{FL72!{F1K!{FHm!{F5m!{F6K!{FEm!{F;m!{F;m!{F<n!{FNg02QD!s[$!z/++06mp+06HO!&BN+6nQ2mQ4kQ1b!u[&O5g02R!{1$o!sa/np+06I!sa/oQ2dQ4!-FR+!s`$T0!zW$!s`/op+06J!s`-70Q5]!tC$s!sF$!sa&UI!zF$!sa-70p+06!&DN-71Q5RQ4kg02V]!sH$!sc&X6!x[$!sc/1p+06L!sc/2Q5a!tF$o!sF$!sa&YNp+073!sa/2p+06M!sa/3Q52!sa$U!sF$O1O5Q!#Vi$!ss%3O1!}Q05!t9%f0O5!#V7%1Q1rp+06gO6!sM,4!t`'rO5Q1c!wM%74O1!t7&4!#Wb%p+06ef0!&@\&!sO'5!sO+5!#V-$LO2!#Ya$f0Q7LO3S7MeQ7Mg02ZiQ3gO1S7N!#Ve&hO2S7Og02[NS7PQ!1is&7Q!sG&2mO2S7R!s4'!sB$S!s4'n!#ig&!|g'TQ7P!&81'7U!sN&52O2S7VQ!s_+6`!s_3Wg02\?S7XQ!1la&7Y!&D?&dO2S7Z!sa&1^O!&DX&!t3%!-yF/S7!/RI'!s\$]Q65g02\gS7^!t$%f1O3pB0000i2@2Ha!w^$@S7_Q!sS$Q7S!~#-@S7`g02]Kp!&JD'7aQ!/zi%a!s7$!s1'xO2S7!-Od/S7cQ!uF%3NO2S7dQ!u;+3N!u;+3O!v%3e!tX'!u$$3N!u$,!tz'f!sH&!ss&!sh/!sF$g!tF&4!x|$h!tF,4!&H5+42!tF3i!tF041!tF5j!tF0!sh0!sF$k!tF&1tO2S7l!tF,1t!tF+6!tF4m!tF01t!tF5n!tF06!tF4oQ7PQ2d!y#&p!z\'!xp$q!z4,2f!tI3r!u#&2!x+$s!u#,2x!u#,1!s\3t!u#02x!u#5u!u#11!u#3v!vG'lO2S7w!vG-l!tF+1m!tF3x!vG1l!tF5y!tF0!sh0!sF$z!}U$!,}h%7{!zz'KO2!vD,5L!tF3|!s\$!,|C%7}!sN'RO2S7~!s_-S!s_280p-!s%&!#;x%!s%/2tQ6>g02^<S81g02^hS82!&M>$_QS83!s1%`:!s-&[!&M2&84g02a9S85Q1nQ4mO2S86O3S87Q!sf$Q!s?%3BO2S88!s:1!&Py&S89!s9'?O2S8:O3S8;O3S8<O3g02abS8=O2!&Ji&O3S8>Q!&P'+bNS8?!s}$?!tl%blS8@Q1nf4O2S8Af2!s@%!&KA&f6Q!sE%5O2S8BO4S8CO4f1!sL23!s\:6O2S8DO4O4O4S8EQ!&QB+cJS8F!&L<8!&LS=g02cnS8G!wO$3O2S8Hg02dQS8Ig02e8S8J!uS$!sG%7O2S8K!s4'1!wM+LO3!&M0%S8MQ39Q6EO1Q!t]9g02e[S8N!tyT!&Rx,2!s%O!-'IR!-5U+!s$ZS8OO2S8Pg02f?S8Qg02ffS8R!vg-OO2!uE&4!xv$S!v_-Tg02gIS8U!v%7f8O6S8VO7S8W!w/BQ!w&XIQ8Q!tt'jO2S8X!tg+YQ!tb:9O6S8ZO7S8[!tbC!tK@!z&&H!xX'dO2S8\O3Q!vb$gmS8]!sG$\!to'2!z@+^O3S8_!ty+`!tV`!u{&K!su+a!w1x!u[%^O2S8b!t?$L!t?+c!w1;:O6S8dO7S8e!tb,!xV]H!t@+f!waBHQ6JQ!w$+O7O8!s$,!&X]:i2A4__x1pB012Ai2B4__x!#P=$Bi2C4__x3!s4$Ci2D4__x4!s4$Di2E4__x!#GN$Ei2F4__x6!s4$Fi2G4__p!sz%Gi2H4__p!sz%Hi2I4__p!sz%I!#9g>!#G8&1cf3f2O2O3S8gQ1\Q1]Q8OQ1pf5!}P&hO2S8if7O2S8j!sH&1a!s6%kf9O2S8l!s:$cf3!zp$!0=A$f4O2O2S8mQ8k!s\'^!s\%nf=O2S8o!ss,6O2S8pQ1hf6!sd&!sO$qO!#AV1!s+>12A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0!tM$Up+07JO1Q1`O2Q3WQ4!#Lg%2sp!#Js%J!#Js'!s0$!#~J&fEfDp+05;p+05Wp+07@p+07Ap+07BO?!&^F$i2J8__sat209!s8$Ji2K!s8&1!&^j$Ki2L!s8'1!s8$Li2M!s8'2!s8$Mi2N!s8'3!s8$Ni2O!s8'!&_R$Oi2P!s8'5!s8$Pi2Q!s8'6!s8$Qi2R!s8'7!s8$Ri2S!s8'8!s8$Si2T!s8'!u&%Ti2U!s8&2!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\4cstr!s4$\i2]8heq_str'!s8$]O!$Tk'a!$#D-75O1f0O3S8r!#Dx$8rQ!2J+%+06fQ1cf!2Lx-8s!#P[26!xf+6!sH%t!#P['1Q8tO3S8ueQ8uQ7NQ7OQ7QQ7TQ7UQ7WQ7YQ7\Q7_Q7`Q7aQ7cQ7dQ7eQ7fQ7gQ7hQ7iQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7rQ7sQ7tQ7uQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q7}Q!#D{@!#B}+Q!#AW+!#7_;!#@=BQ!#<VE!#;<C!#:-D!#9YE!#8?g!#<P'KO3S8v!&iF'!#8J?v!#8JU!#8B$!#8:$!#82$!#8&$!#7z$!#7r$!#7j$!#7b$!#7ZD8gQ8jQ8lQ!#6S$!#6?,Q1cf6!{0/w!{V&wQ!#6C~!#6C2K!#6C?K!|[+!22Y/fF!#6C$<p+05X!#6>+p+07C!#6C&!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!wO%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#3_;6O1Q8sO3S8!#Rz%8x!#3`%!sM07O1f2O3!s7$!s=-8O1!#;u%!wx,y!sM%!#_#-9!#_#$1J!#Km$hPS8zg02hnS8{g02iLS8|g02jSS8}f2!#aq$7:O1O3f1O2f!&|0$k?S8~g02lXS90g02n2S91g02oSS92!sW$f5O2Q1aO2f2O2f2f1O3O!#?$$?g0310Q90Q91Q!sT%9f4!sT'1O2S93f1!tG&9!$89$!u0+!#6I%!sB'O2!s8'o!s8,1RQ65!{S02tQ6>Q81!#Qa/4jO2S94Q8;O3S95Q!#QE$!sP8kO2S96!s:'!vq$84Q89O3S97Q8:O3O3Q!#R,0O3!#6,+!#R#+!#Q?;2!#Q?%3O2S98O4O4f!&vU'O4!#6mC!#4hVK!#KY,VO2S99!#4eG99Q8Q!#H4%7<O2S9:!#4p'!#IFY8T!#Hf:5O6S9;O7S9<!#Lq`HQ8IQ!#P:$99Q6K!#P#'!#8LB!#I8Gg032BS9=!s7$\Q10Q1!|@$S9>!v:+S9?!#8%WG!#7]0!$md-f!{T$]f1!wO$!#3\'!#H8$3Q45O2O2S9@f4O2S9A!#?J%2!sD%!#3+'!$@a,!z=%BQ1hf3Q62!#82;!#7x6Gf0Q43!#7A%!$o:+!}N$;O1f_p+04l!#nF$!#DQ$=i2^;!'$a%_de!'%E$^!'$e%1n!'#L3!|0%1O2S9C!{xZ!#NNH!#PQ%tO2!#O-&9DO7S9E!yC+9E!x6C!ws'!2hK&tO2S9FO2S9G!w5,!uB$HQ1hf1!sH&I!#b-/Af0!#5B%;O1p+06nO!#G&$!#:Y$^O9!#oR%mO6!$I0%8zQ8{Q8|Q8}!#6C-O3f0O2Q1rO2Q8~Q93f1f0O3O3g032e!#|K$7!%/''7:O1O2g033GS9J!$J2&!sJ63g033jS9K!sh9O2Q!sA+!+1~'7;O1O2Q2rQ!t%2!0Dp'7<O1!%=aP7C!#~x$7A!#~x3rQ1=f3Q1!2dX4!2dR-!0iR-!2d'<9L!&u2$9M!sv4!sp/!sv112Q2E!sy;O1S9N!s{&On010!s#$20!$]8$!$$jZ7B!$$j&7@!$$jBD!$$jmE!$$jS1!xp0!&Np'7=!#6=$Pg034GS9Qg034hS9Rg0360S9!#~~%7?g0376S9T!xj$g038:S9U!uV$tQ1np,1S!s0%Q2U!s9'!0Fr%!s=%!#Ds$>O1!s6&!$#''!s5$f6!sM's!sM0f5!s>'r!s/'U!sn1!uF%!s6-[!s6+yQ1nO!2`},!s$1g038WS9V!s0$9^S9Wg03:aS9XO4S9YO3S9Zg03;eS9[g03<mS9\g03>5S9]g03?=S9^Q3>!s%f6QO1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eO1S9fO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vg03@ES9wQ2lO1O2S9x!#`^$9yQ5N!tl$?O1Q9wQ1aO1O4S9zQ2tQ!y3$AMS9{Q2{g03BUS9|!sL'!sT/}!sT%Q9[Q9vQ2lQ4kQ!vS/!tT%~O1S:0O1S:1O1S:2O4S:3!t6+CGS:4g03DOS:5Q9\Q9]Q9vQ9wQ!&~F$S:6!u&%:7Q5NQ!''K$!-p]%:8O3S:9Q:5!tN$cQ5!s7$:O2S:;!tj,!s`%!ud5:<!sJ'!u?':4!sr$^Q!u'%=Q5P!#5@/6}!#3s':>O3S:?Q!t<%@!t<-=Q4~Q4oQ:6O4S:A!t%1!uV-2c!uV%B!uV&CQ5NQ!uI%D!s}&E!s}-C!u;:F!u;3!wT&cQ4o!wT&!w?%GO1S:HO4S:I!tb6:H!s+$2Q!{\5!s`%JO1S:KO1S:LO1S:MO1S:NO1S:OO2S:PO2S:Q!u@&R!u@,S!u@&T!u@-R!u@:U!u@6!wJ%4o!vU$!v[-4y!v[%V!tA&W!yH$!t^$XO2S:YO4S:Z!u^0:W!te,[!te&\!t8-W!te:]!sl1QQ!$'8$3S:^!sl&_!sl-!sE$!sl+^Q!vV%`O4S:a!z,:!{Z/Z!uM%b!uM&c!u%,d!t;&e!t;-c!u%:f!t8?:Q!sQ$!#F4%1O2!t:&g!t:,h!t:&i!t:-g!t::j!z505Z!~c&!yA%kO4S:l!unF`!un%m!tZ&n!tZ,o!tZ&p!tZ-n!tZ:q!wO1!$bz19^Q!zz%rO4S:s!td3!u7&`!u7'!{H$tO4S:u!sH'{Q2{Q9|!|e'!z,$vO1S:w!s9'!s4$xO1S:yO4S:zQ2yQ9RO1O3S:{O3S:|O3S:}O3S:~O3S;0O3S;1O3S;2O3S;3O3S;4O3S;5O3S;6O3S;7O3S;8O3S;9O3S;:O3S;;O3S;<O3S;=O3S;>O3S;?O3S;@O3S;AO3S;BO3S;CO3S;DO3S;EO3S;FO3S;GO3S;HO3S;IO3S;JO3S;KO3S;Lg03EUS;M!#>R&p,1SQ3UQ2mp+04J!#Uf/!#Jr2!#Jh^!#Qj93O6S;NO7S;O!#Pk+f!#O^GGS;P!#OU&\Q1uf1O2S;QQ9H!#N93GS;Rf0Q3Wp,1Sp+05MO3!#J9-S;S!#M`%!'N'`I!#M#+3UO2S;TO!'N'A!$63%UO2!'N3&!s+$>S;U!wQ+!#bl/!#ON3!#Xh/1!#Xx4!#Y072O2S;VO4O4S;WO4S;X!xHBg03FjS;Y!xdP!xa94O6S;Z!#|tI;TO3S;[!#Y<+5NO2S;\!#Y<+!tK:9;!t0A!sz%!#W+-40!}y$;]!#h2+7!#|bv8PQ8Q!#YU%8XQ8SO3S;^!#SC&;_!vV;6O6S;`O7S;!#kn+!uYSv!uY%b!uY'!#YXN!#jC>g03GNS;cQ1\f!15z%f0!{j&d!wz$O2Q1\f3Q1]Q;d!$rX%!#Y{12!#Y{&;e!#d?$!0G2$!sm&f!0j$+!u=$2S;g!#Yh3!#Yb0!#jD24!tM$3~p,1SO2S;hQ3Rp,!'WN$Sp+04ip+051!#Yh&!~z'i!#Y\<!#5h-!xyWH!#ow0!{H$2lO2S;jO3S;k!y++l!xYBkQ6JQ;[!{},!#YfG]!$#e$0!tB&mO2S;nQ1hQ;mQ;d!#]h%12Af0!vQ$1!v6/O:Q2?Q6?!2px$;oQ;!#os$JQ1?Q;oO1S;pg03GhS;q!#9c%@!'XO$g03HhS;rQ!#Q@$BQ!#Q;U?!#Q;:7Q!#Q;-?!#QS4!#Q;0?!#Q;1?!#Q;1?!#Q;DQ9VO3Q9WQ9XO4S;sQ9yO2!{Z%!#?~'O4g03IlS;tQ;of0O2S;uO!%0'%g03JNS;vf0O1Q;rQ;s!#@}'2O3S;wO2i2_2bs!x&$_O2eQ!#U%+Q9YQ9zO4eS;xQ9QQ9RQ9ZQ9}Q;KQ6<!#V-%;r!sM$!s{'S;yQ;yO3!sn4}!sn$z!sn,:3Q;Jg03KKS;{!sQ+!$Sb,7>O1!s0,f@g03LYS;|Q!#V+/1!#pP%!x&,f0!#oF&!|jH!#h}FH!#<YA!{`%S;}!t]+f0!tU%1!s>$~f0!tn&@O1!{Q1Q5w!uD/!#45$eQ5EQ2WQ4kO1S<0O2S<1O2S<2O2g03M7S<3!s[-<!#q2'!#t3,!st$cf9!#t3,<4O3S<5!$$r'5Q<5O3S<6eS<7Q<6!sl6?O1f:O3S<8!s\+7Q<8O3S<9eS<:Q<9!$&32@!#xV'@!tD%;!sa+;Q<;O3S<<eS<=Q<<Q66!#eY'!sd&A!sZ%>Q1h!s8,Q<2O2S<?!#7z$!sC3!vR09O2S<@O2S<AO2S<B!vO%ZS<CQ<>Q<?!s+$Bg03N!s7%>Q6;p-0Q<>O2O3Q69!uB$n!t0$nf!$JK$7!s4%!|]%NiS<DQ1hf1f0O2O1i2`1y!sM$`!sS%S<E!tk/!s0+!vE&!u\,Q<2Q<Ag03OGS<F!tF'!s%/i!tR0!s19i!sS&!t,$g03OmS<G!t|+PPS<HQ1i!t|&4O2i2a1m!sc$ai2b1n!s1$b!v`$d!tr'dO2S<IQ<1Q<@Q!ti9e!tiFe!ti/Q!td'Q<HQ1e!t_,!tZ%!tU&5EQ5E!sW&5EO2Q<0Q29g03Q4!#d]%!s%%2WQ2W!tF:2M!sg&2Wf0O1!t0&7Q4kQ2!zl'!y>%JO<S<KOBOBO<O6!$1\rXQ1dQ<@O2!$Qi+!s4$!#He$<A!#?G0!$Qf/<@!$Qf2!$Qc/!sb0!sC$!$2p]!#|W27Q95!#|33!#|1?!#J#25Q8A!#|#%!#|Z@5Q8B!$Ni$!#ObB!#7K@LQ8I!#@x+8^O3S<!$DZ'<M!#{Ss7O6S<N!#|T\YQ8V!sdE!#L3FLQ8\O3S<OQ6J!#H\/1kO1O3S<P!#|L3!ty:f!#KUw!$I-$!#KG'<QQ8Z!t[-!#|x&!$6%c!$5{I!#|e&cf0f1O2S<RO3S<S!#JH/4!$FW$<TO2S<Uf6!#9k$8pf8!}r&cf5!$FG%m!#Jg%af4O2S<V!#:k&^f6O2S<Wf<!sc'!$F:$!#}_=!#}qH!$6k-!$6e;WO!$6e7fR!sF/b!s0&fFp+05Hp+05dp+07Lp+07Np+07OO>!#@6,!$6[~!$6[,i2c!$Cb&!#M?$ci2d!s8'!$ET$d!s+$\!'~~%]i2e6heq_c!#X1$ei2f!s6%!#BD$fO3O6O8Q2?Q!#Je-;pQ!#JX2!#GE&vO2S<XQ2lO2O1Q4kO4Q!#Gv+Q!#Gq/:2O2O3!#9W%!#Gc5:3O4eS<Y!#Fs,;Q;Ig03QYS<ZQ52Q2dQ59p!%,z$!s,&fx!#Oz~!#Oz45!{p$[O3S<!#XI&S<]!soA<\!#Oz`!tB%^O2S<_Q1hQ<^!#OzCS<`!sj%!$mv$2O2S<aQ1hQ52!/bp':O2S<bO2O2e!vdJ!#SIUcO2S<cO3S<d!vM+e!uvF!#Ro+!sh$fO2S<g!uf=!u`'2dO2S<heS<i!uHf!xi28O2S<jO3S<kQ8Q!x?,!uEG!x8&8O2!x&$!u@@Q59Q<bO2eS<lO<Q;c!sf%!#PL%:7O2S<mQ:8O2!s<,!}@%!w7'o!#ZS&Q<!u-'p!s4$m!#[I%!}56;!}5$q!}5-<Q;HQ!#ho452!#ho$;SQ;UQ;iQ<`!#W%$!#3:H:7!#TC5!#3<$;w!~}><!tn$r!#Sb0GQ!#S+/@Q;F!$A?2!#e~8;V!$?PN!#eE9!yTGR!|&'SO3S<s!s-&t!#>%/!soH^Q;TO3Q8QQ<s!#3P+!#dE{!t3+Q;!#?k-!v$f!~x&TO2S<uO3S<v!s9&:>O2O3S<w!#3O,^Q<c!$@D+!vFI<j!vF%!s7%!t,+5P!t,%x!v\+!#eLQ!yi+!}H+1pf0!#A8%y!s-&z!$@,%!$X_$3UO2Q<y!#e831!#e8%f3O2!su02!v7&{!v+$!$LH$!~2%|!s}+3!#3N$1cQ<{!uL%2!#eVB!$@4%1!+6O'!&Oi$1O5!#4&/!#3q2=O2S<}!tY%!#3[&!#3P%}!tH+!}`4@!}`$~!}N-AQ;EQ!#]O,!/07&!#3R$3`Q!#]?$5!4$U$!w}$52!#]1n<\Q8IQ!#=I'!#7XE!yR%^Q<^!#]0&!#<V7=0Q5w!u/$!#\{1oO1S=1O2O2S=2O2Q<3Q52Q=2!#@=H!$Ceo!#n=43MO1O3S=!$s-'=4O7S=5!$[[e!#AM+=6!#AMF!te,<O3S=7!}S-!$EAK]Q;d!2%s$=8O2S=9!#^g,cf1!#Aw$=:O2S=;Q1hQ=:!wu&5rO2S=<!|N0!xX+!#z=$!$EP0!#GFQ!|O$==Q4~!#GF$o!#GF>6!#GFAAO4eS=>!|e-EQ;DQ<ZQ2d!#GAt<e!x+Bd!#FSV<gQ1hQ<f!#F?D=?!sV$hQ1hQ2dQ!#F#+<iQ!#AM7CO2S=@!#AM$!#4Z0=@!#A+<E!vs$A!vs-FQ;C!#A+52d!#A+1=?!#A+OC!#A+XF!tn$B!#A+0B!#A+0IQ;A!#6\-!%A-0!s/+f?!#6e%!%Cy+!#5>&!sI+!#6q2;}Q;~f0!%A{+!#kU3!ss+!#5<&!s7-!$%o1!$]3>!$\V&g03S0S=C!s1&YS=!$`S$dO2S=EQ94O3!$\h8!$&fA;V!#_733Q98O4S=FO4O4S=G!#6|Y!$$nB!#_Q+!%#V14O2S=HO3S=I!#@>$!$%#'S=JO7S=K!#Cdv!#AB%zO2S=LQ8QQ=!#qf';`O7S=!#a8Z;_Q<NO7S=N!u,xIQ6J!%#I,=O!#aM1!#;aX!$XH$!#9l/!$]EYB!#_9+i2g4__p!%#f$g!{e9!$&a&1cf0!$}=%!$V8$!$&o$S=P!#:b%5zf2O2f5O2S=QQ1\Q<Uf7O2S=R!sG$h!$]V%f9!#rN%VQ1hf4Q!#:s1!#^pH!#^d/!s+$gf0Q3ZQ43Q60Q7!2Al$!+gq,!#3>'Pp+0!&lU$1p+05IO;!#;}X<XQ2c!#;rEH!#;rAIO4eS=S!#5{,TQ;@Q<ZQ!2An/c!#yD-!$R&&!wF%T!#<A$!%R~-!#<F&tQ!#xP$!#wx$!#wC$!$zS~!$zSS!#6]/<Q8=O2S=U!#n{5!#6z%4Q8:O3S=V!$l>5S=W!#o67!s+0@Q1n!zT%Xf7!#S]+S=Yf4!s5/Zf2!s5,!#7B'8B!#7B37Q!%?>'=[!#oV_=H!#oV,^Q8LO3S=!#Ez+]!#5D\8ZO7S=^!#5Dy!$nd+9O2S=!%9D'=`Q8dO7S=a!#oye=H!#oy$=!#n9$!#:?'KO3S=c!tA+d!t9`!uC&!#o>'=e!#riZ!%:#;;O6S=fO7S=g!#L1_!#cJ1=!v:$h!u/+i!z%BhQ6J!sd-cO3S=j!#9Q3!#qtaFi2h4__x7!s4$h!#9u4!~xB!#r6$4Q1cf1f2O2S=kO3S=l!#WF/6!$=X&=mf8O2S=!4Ut,!s6$of:O2S=!%R1$cf7!#C$%q!#:j%6O2S=rO2S=s!s\&5O2S=tQ1\Q8nf>O2S=u!sy%f6Q!%&P$cf7f8!tC%vO2S=wQ1hQ=v!sD&!s}$!{q$xO2S=yO!%&hrh!#;I4!#s/-U!#s/9P!+|H-!sP,b!s0'!#;i'Dp+05Fp+05!sB$Kp!#sG&MO@S=z!#;v,!%&z~!%&z9!s+$e!s+$fS={!x[&!#IA+T!#wu$=TQ3Y!#NGBRO2S=|!#NG7|!#NG<TO4eS=}!#=H,UQ;?!#NG,!#<x-Q=TfB!$R@x=OQ;!$$</!$QzJ=~!$Qz,h!4_,%f1O2!$Q~8>0!#B9$!uL'!#Am$!$R'0>1!#MX-Q1!#MO6=C!s+$EQ88!#M1%S>2!#M2@;W!#ir-S>3!vIZ!#5c@LQ!%IJ-!#gl0!t6:!%$},!#J'F!#:M'H!#gH'!$LvW!#6'/!#HC&0!%1:$Q1\Q;ef4O2S>4!$3T%!#4:$!#eLE!#3R$!$Kv$60!#Gc1!#GX+O6!xd15!xd6!#o/@!#R72!#R2$!#R/~Q8HQ8_O3S>6!#Qq/!xSE!$RSJ!t#&!$R@WC!xN=nQ!#Mq$9@f5O2S>7!#:`%!%MA&!&[u$!$QHCC!xP5!#M5A!$QE3>8Q={!#\2OR!#\2XUO4eS>9!#\20>!#\20ZQ;=!#kh/!-;[%Q5Tp+038!#kh&TQ!#?%&Q5T!#[u+S>:!$?/&TO2S>;Q5wQ5TQ=2O2S><Q<3!s4%g03TBS>=Q5R!%nt$>>!2mE&nQ5EQ1aO3S>?O1S>@!s<'RQ1c!#jw&_!s_,AO2!t3$!s6'B!$|r+S>Cg03TcS>D!sF,E!}t&!s4%F!#@^'Q>B!#:{$>B!sB$!xg'S>Gg03UJS>H!sk,IQ1h!tv&2S>!%#B$!s7$!sk%]Q>B!sB$!sk,Kg03V1S>L!sk,MQ>?!uS&>A!ui$!sS'Ng03VWS>O!sS,P!sS-BQ5R!sS,Q!sd$!s=$1nQ>=p!%ri'>RQ!v]'!s;$!v^-!sK-SO2Q5x!vT/TQ>D!sG-UQ!vE%7b!u[$x!v=2VQ>H!sT-WQ!v-/5x!v-%!,?b$!s\-XQ>L!s\-Y!uU-S!v&0ZQ>O!sO-[!sO,5xp,1S!sP,\!sa$n!t:$nf5Q6;g03W=S>]g03WcS>^!xf'O2Q>FeS>_O1S>!$/H$!%3p%!sD%S>af=Q!sE%bQ1\Q=oQ1hf8!sE+c!#cY4!#H78!%m[%3XDS>d!%A935Q1nQ9`O2S>eO3S>f!%Ao/6QO2S>g!%B'0oO2S>hQ87!$WR$S>i!#>B3DQ!$I?%S>j!#>H%k!sk09!zt$l!s:&>h!t01nO2S>m!#Uj+!s|%>j!%C8$>nO3S>o!$Xz'8=!vm$!#?t1!sf,6Q88!#e},!sM2g!v13>mO3S>p!sd,>kO3S>q!si+S>r!sl&!vn<_O2S>sO3S>t!uY3>m!sT34lO2S>uO3S>v!vq'w!tp-!vX'>e!uQ386Q!u~;>dQ!skA8!%G5'8Q!vp%x!sn0S>y!sq'r!vS4s!vS4hO3S>zQ!vE0{!tZ-i!tZ7!xn+mQ!tL4|!#Dc+S>}O!$^]0!#[MB98f6!#Z},6!sI1B!sC2!#EW,~!sT-!#@S&!s66AO4S?0!$L[/!sZ9!s+&D!t40?1!s512!tC8!$pZ$!#ArE!s=8g03Y0S?3!#GUT!#k]%EO2S?4Q8IQ6I!#A/&6S?5!#AiH=_!#^&,]Q1nQ?4!%uv+!29>$S?6O3!s;&4uO2S?7!#Gd,!#]c~!uW$XO2S?8!#J3&!s^@?8Q6JQ?4!#E0K!s=:!v\K!#^Q%_!%ub&yO2S?9O3S?:!vu7HO3Q?8!vZN!$5Q\;^!$8E$?;Q8QQ!#aB'!uEJ;TO3S?<Q8QQ!$tL'!$Roa?7!za0!upZ!#T0:`!tKB!uA%!$y0D8V!soH!$xuN!${~Q!${cA!x>%!u@Gd!soH!${7e;_Q=f!sd\=`!#ex:<O6S?=!#wWD!#3PF!#Q6&;\O3S?!%V&&S??!vCB>!#x:9!#em>S?@!#Pr?!%giBB012gi2i4__p!%y9$i!#DkD>?g03YTS?!5F^&?B!#f5%3!#IB'f6O2f4!#I4+Q1\Q=tQ1hf5!#Fi&!s\'!$Y<$4y!$>2$!sd%3O2f7!sd-!#`S'<T!$?o$?C!$}Q,5!$}Q$?DQ<T!t%$!t\%7Q1aO3!sb$\Q8k!#g2'!sS%E!$~m,;Q1]Q?E!$~m+!%#H$=Q!$@G'7!tE&F!s-&G!sd->!sd$G!%#S88!#hy&?Hf@!sB+1af:O2S?IfB!s:-Q1cf9!%,P$?J!#O\$?J!#{rD!#h,f!#|J5!s+$iS?Kf0!#g|$Q1]Q3~Q48O2S?L!u%&!s4%MQ;hf5f;f4!#hI+<f:f2fAp+02Xp+02\p+059p+05=p+05Ap+05]ODS?N!#Vv-i2j2H!$Z^$ji2k2H!$CI$ki2l2r!s>%li2m2q!s2%mi2n2H!$[T$ni2o2H!#Wl$oi2p2H!#]P$p!sh'q2H!$[p$q!s+$4i2r1!s1%ri2s2H!#ce$si2t2H!$;_$ti2u2H!$2t$u!tc'v1H!s1$v!#~wL==!$D~$!#~wBY!#~w0S?O!#X}3ZO4S?Pe!#Xk,\Q;<Q<ZQ5R!$\1~!$\1D!#?t$Q!#5G'R!#5GAQ!$[~`!#A8$SO2S?T!|9$S!$<eD?U!sj%!#Th$RO2S?VQ1hQ5R!$<qEWO2S?W!#mP6?W!#mP<\O4eS?X!wv-]Q;;!$Vw6R!$<q1?U!#_eOW!#_eX]!tn$!$bv-_Q;:!#_7%=TQ!$Ow/!$,t6?!#sa'?!$,t$!$j0$2d!#YY%9f0O!%[l&?Q!,oDa!%Ge%3!#pm%!,i_2!#^j%!%H<&1dO2S?Z!,iOK3BQ1dQ<I!,iDh8!$NNBQ?Z!,i92!uM1BQ!,ky'd!,j5$?[!uC:!u0&!,kb&!,kWc8\Q6JQ!,kLD?[!,kL4Q6VQ6]!,jE&B!,j@&O2!%,+8Q1cf:!%ny-S?\!#=['6Q?\O3S?]eQ?]!sf6@O1f;O3S?^!sY+8Q?^O3S?_eQ?_!%,i2A!zl+!%,5$?`!s^+<Q?`O3S?aeQ?a!$5I~!$5Ia!#[6094!#ZR+8:O3S?bO!#]o;z!sd46Q89!#Y\,!$5r-!#YH7=Zf2Q8D!$562!#W`'O!#WBC!$4CD!$_l]K!$a}'!%6g,!s^F!$F>,99O3S?c!sl&K!#QIK!#<0W!%H2,=_!#SM%!$ma'?e!${i0!tGQ8aQ8d!#SPa!$68$?c!#SPI!$5RD!$4p,!xT]=h!$7~$?f!#?f,K!$dySK!$dy'!$5['!#N42!$4w^!s+$!$4oT=l!#<^'f4!#Kr%g!$eL/=r!#Mr%2Q1\Q?H!$GC&8pf;!sM+8!#<t$=xO2Q8p!#K%&^f8O2f?!$el/cf7!sW$f9!#Kn$h!%$`%cf:!$F+$!sy':!$eo$?h!#KVS!$4QgV!$4Q1!#zk/fQ!#sQ$!sP,b!s0'!$4Q+fGp+05!s'$cp!$4N'p+07NOA!#DV,!$4P~!$4PEi2w2A!#K{$wQ1cQ=T!#ww$?ig03Z1S?jQ=TO1S?kO6!#E{3QO2S?l!x1%!#E{1l!#uB%!#D35_O4eS?m!#D3,aQ;9!#D3/!#E_=AQ1!5?U%!#EN0!#LP-f8!#LG-!#D;$g03ZRS?n!$5Z7!%EW1O2S?oQ1pQ=T!$ZM+2S?pQ=Tf6fO!$K{~!$K{i!$K1,!$IlD!#;lD!$HjD!$GkD!$FzD!#7yO!#^t]!#;I$hQ8HO3S?q!#7nG?qQ6JQ!$I@'!&GSq!#7aW=nQ=pQ=sQ=tQ!$D1&Q1a!zw$vf6O2S?!&P/%?rQ=xO!$Cm~!$Cm%Q!$B\~!$B\S?sp+06nQ?pQ?sO!$s6,!s%%!$8T=98O4S?t!#L,H=h!%CN/?q!#>Y,!y-K!xJ-!#c-&0Q=kO2S?u!s3%1pQ?u!#R=$!$vE&!wj/f0!%Qt+!%R0,!#4m'3S?v!tK$!#WE%g03[]S?w!tD&?oQ?of9Q?p!#L3&n!x|%Q?oO2S?x!#5J~!#5JPQ!{s5!$Z,2!#~T&94O3S?yQ8:!#K93S?z!#}\=?1!$Yd-!$Ya7!$>a+8CO4O4S?{!$YT_8!$YT-L!$V7$?|!#Hm'}!#o+\8VO7S?~!#o/]ZO7S@0!sg+!u>G!%,y$!uD%^Q?|O3S@1Q8^!$E6/!&Vem!#6%;JQ!&g8&2f3O2S@2O3S@3!&Vr%!#mb'p!#G&$1cf5f6O2O2S@4!#mk-!#5xW!$@c+!&V92!$R=>P!$R?-O;S@!%,0-!#6R~!#6REO8O=Q?iQ?kO6!#afMQO2S@6!#DB$!#CA?!sW'`!$hdAaO4eS@7!$Bg08!$Bg0eQ;7Q<ZQ5]!%F,~!%F,KZO2S@8O3S@!&RF&S@:!soA@9!%F,a!tB$;O2S@<Q1hQ@;!#i,D@=!#i,-]!#?#$5]!#i&EcO2S@>!#i&6@>!#i&<e!x8$?!w~-fQ;6!#i&6]!#i&1@=!#i&Oc!#i&Xf!tn$@!z$15!z$1iQ;4!$ox%=T!%i0,@A!$oa~!$oa~!$oa$!#Jd~!#Jd~!#Jd~!~=1=h!&k9$@B!~2+C!~2BBQ6JQ!$iCu!s+$!#Jgkf6!{4$v!{4/DO2S@EQ1hQ@DQ!$g^~!$g^+!#Jo~!#JoT@!$RJ&!~-+@A!#5w$@A!$fMEgO2S@G!#5w7G!#5w<iO4eS@H!#3u,jQ;3!$fM:@AfBQ>1Q>5Q>8Q@F!#5yOg!#5yXj!tp$I!tp-lQ;2!$XR/!'O++!$~`$!s0'f>!#[?%!sB-!#Lr'!&$=&!%5b;!sH%!%z:8!sv+<!%5d%!s8/!%D%^!&_l-?!%AQF!&_W$!&_M&!%d{1!&_J-@O1p+073O!%@xY<XQ5Z!%a5Ek!#B;Al!x>$J!#;901!#;90pQ;0Q<ZQ5a!#B;~!#B;K`O2S@KO3S@!%pO'@M!#7/AL!#B;a!tB$NO2S@O!~a$N!#B;EP!#B;-a!#B;%a!#B;EnO2S@Q!#3B7Q!#3B<p!x8$R!w~-qQ:~!#B;6a!#B;2P!#3@On!#3@Xq!tn$!%2{-sQ:}Q!#e}9!#ek$@A!#ek-@TQ@Af5!#ek~!#ek~!#ek~!#ek~!#eky@B!#ek$@U!#ekG@U!#ek~!#ekr@Df6O2S@V!#>q%V!#ek~!#ek~!#ek_@W!#ek$@TQ@W!#ekD!#e[J@B!#e[/@U!#e[gQ?u!#G#-X!#ea'@X!#ea<Q!#e@0Q!#e;0Q<4Q@TQ!#e$~!#e$e!#dL,!#c^D!#b{D!#b\D!#b=Kv!#b=2@1Q6KO3!#b:~!#b:9!#a|0Q8y!#a}$Q@4!yK,!#azjQ!#a<~!#a<W!#>[E@!'<l,!#a-Hr!#EqAsO4eS@Y!#Eq/:|!#Eq0uQ:{!#KC/!'pG%Q1rf!$D[&1rQ!~E,r!&Gao!%pk'KO3S@ZQ8IQ@Z!#4:G!ta-pf0!#4#-[Q@[!#3q&f0!+L~,!#Lf4r!#L_+r!#LX'!z~,!uM3!%3yx!'7B%!%Uz'@\!#IKF!'7/'S@]!$9A\T!%571!#?y[!w|+S@^!#9sAZQ6JQ!'6&,O!%t}Y!#>m%!'5t%0O2S@_!#K9$7<O2S@`O!%5]&3O2S@a!#?F-f2!yH/bO2S@cQ1hQ@b!&7#8!#4,0!'5T7fdp!%tI4!#QFP`!#QFEt!~SBu!~S$d!~A-!&m6'f!+Vz&!#M=%wO2!s1'yO2O3S@e!su4zO4eg03\:S@f!sw%O2S@gO6!s$eg03\[S@h!t>/!&oj%zQ;LO3O4S@ieQ@ig03]bS@j!sB$!tn'@Q;sO3S@k!s[&:!'#>%Q!&pY+!&rj'!&q>&!&qs'!&rH+!sJ+!&sH&!&ss'!&tH+!sJ+!&uJ&!&uw+!sA+!&vw&!&wO'!&wz+!&xO&!&xz'!s\,!&z,&!&zZ'!&{~'!sJ,!&|k&!&}@'!&~-+@!sS4!'#U&!'$&'!'%=&!&t2,!&s7,!s$cS@lO3S@mf0O4Q!x9+@Q;sQ@mO4S@neQ@ng03_0S@o!z=$!,Jr%7CQ6eO2S@p!/#,67CQ6gO2S@qQ6hO3S@r!sG6iO2S@sQ6jO3S@t!sG6lO2S@uQ6mO3S@v!sG6nO2S@wQ6oO3S@x!sG6qO2S@yQ6rO3S@z!sG6sO2S@{Q6tO3S@|!sG6vO2S@}Q6wO3S@~!sG6yO2SA0!,}b,SA1!sM6{O2SA!,u\$SA!vM670O2SA4Q7!sh$5!sG63O2SA6Q74O3SA7!sG66O2SA8Q77O3SA9!sG68O2SA:Q79O3SA;!sG52^O2SA<Q2gO3SA=!sG6jO2SA>Q2oO3SA?!u]6_O2SA@Q6bO3SAA!sh6wO2SABQ6dO3SAC!sG5!/3^%QQ1RO!uh$DQ1T!&\[,!v=$E!s^<X!s^+F!s^$Y!s^0G!s^<Z!s^+H!s^$[!s^0IQ65O2SAJO2SAKO2SALO2SAMO2SANO2SAOO2SAPO2SAQO2SARO2SASO2SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[O2SA\O2p+02AQ@oQ@rQA\p+02=!s4$tQA[p+029!s4$vQAZp+025!s4$xQAYp+021!s4$zQAX!4pR$@oQ@|QAW!4tS$@oQ@~QAVp+01eQ@oQA1QAUp+01a!s4$3QATp+01]!s4$5QASp+01Y!s4$7QARp+01U!s4$9QAQp+01Q!s4$;QAPp+01P!s4$=QAOp+01L!s4$?QANp+01H!s4$AQAMp+01D!s4$CQALp+01C!s4$EQA!wR$;!s4$GQAJp+07:!s4$IQ65p+079Q1R!%00$!s$G!xT,@pQ1TQ!&mA'C!&mAV@!&mA:8Q!&mA-@!&mY4!&mA0@!&mA1@!&mA1@!&mARA]Q:VO2O!+mg,=Q@q!uh&A]!'/a,hO1O2SA^!sT4s!sT,:b!sD4u!sr7!'=}$A_!sT4w!sT7J!sT%`!sT4y!sT7u!sT%a!sT4{!sT7f!sT%!u-5}!uL-B!sD3A0!sr-v!sD42!sD-x!sD44!t$-X!sD46!sD-m!sD48!u:7!'=7$Ac!sT4:!sr-=!sD4<!sD-C!sD4>!t8-y!sD4@!tV0:7!u@$SAd!sO4B!u#1y!sO&e!sO4D!t\-O!sD4F!sD-w!sD4H!sD-!tz'6!,#$/!s$ASAfeQAfeg03_KQA]!#9^%tQ6X!&'T$`SSAgO2SAhQ!/UM$Ag!$mr':VO4Q2tQ!sB/3|QA^!s=55GQ:b!s=56kQA_!sT6UQA`!sT6pQAa!s=6RQA!t&7uQ:B!s=6xQ9v!s=6zQ9x!s=6~Q:X!s=572Q:m!s=65QAc!s=51dQ:=!s=52!z<$!s=5iQ9y!tX6^QAd!sT6vQAe!tA6QQ:O!s=6XQ:w!s=6ZQ:!tA$yQA!3MG$!s$JSAiO3SAjeSAkQAjQ@oQ1\Q3RQ1!+aM$1!+6%R!s%~Q12Q7;O1!s$?SAl!sGA!s$ESAmO1SAnO2SAo!#T3$1!#T%&2UO2SApQ1hQ2UQ!sJ%qO2SA!#IW$\Q3{!vX$!4tZ,VO1SAsO2SAtO2SA!#m>$!&x15MQAlO1SAvO2SAwO2SA!#IH$\Q7EQ1h!#<l+!tD%yO2SAz!tk/f9O2SA{Q1hf9Q1{O2SA|O2SA}!u80!#=D$!$sk$A~!tR$!s8'!'`e$B0O2SB!#I:$!%T9+!sv$B2O2SB3!sv1rO2SB!%e{$r!#Wa$B5O2SB6!sM1!$u2,B!&yd$U!uq-11Q!7PT%B8O2SB9O2SB:!sh1Y!sh-;!sh$!s8'Q!vS$B!tJ$=!s[1[!s[-!w8%[!s[1?O2SB@!#F_$BAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2Q@oQ3RQAo!$-'&PQ!'@x1PO!%ms/!%pLx;NQ=4O7SBK!#jwI!'g`,!yd$B!$&$'BM!%q/H!#]^&\f1Q=!wy$N!$-r$An!$-p0!#\`'3R!v2:O4Q@oQArQBJ!s/$pQAq!vFy!v3AS!$wE0;NO7SBO!vpI!&M\%!+&'&!vbRQ1]Q45!%th&SBP!#`w+1!&VX$BQ!vt;P!&Ur&5T!z%~!z%/!#f\E!&QY'O7SBR!vaI<vQ6JQ!zH+!zEU1]f0!5M{&BSQ1hQBQ!zM=!w9$!vZ$O2SBT!vd;!z[&uQBI!~K${QAt!~K3}!%2;'+055!wL~!wLR!'Lx%|!'ry'!#jI,!~~Ms!se,!wYZ|O2O2!~|&s!{-;{!vc>!wK&xQBHQ@oQ<>QA!++t$!%0G5A!%1/$<!%1//BUO!%0T+BUO3SBVeQBV!sf6BO1f=O3SBW!sY+:QBWO3SBXeQBX!%1/2C!%1/'!3OD$BY!s^+>QBYO3SBZeQBZ!$3h~!$3hA!#zp8!&?>:!&$i'>uO3Q8<O!&Nt>!+;cC!',q\!%VEA8K!{I,5~!{I7!#sRS!%-S^Y!%-Sd<OQ8Q!$4P+!tXZ<QQ=fO7SB[!~JVv!+#++B\!$5wo!%TN5!z^B<SQ1\f7Q1]f4!xP%2Q1\Q=m!%,-&=o!%,-,6!%#A$8q!sB%<Wf>O2SB]!',l$Av!$69q!&N281!%+B&X!%+B/Q5{p!$fM+!%+I'S!sS/b!s0&fDp+02cp+05Ip+05ep!'-'&PO@!#5j,!$+D~!$+DF!#78$zQBGQ@oQ7EQAy!#;]%=~Q!&5|6L!#;^9!xn3!#4E194Q>2!#4/<!&[FD!&Z-D!&Y2D!&Xk,BM!{wX!$>XB=PQ=QQ=R!+4<$An!zm:!z[7!'Y\5!&UL@Sp+02Np+054O9!wZ/!xC&}QBF!s/${QA|!wn/!wh'!#@T1!'cCC!#63;f!&9VG!#A::_Q9;O7SB!$FY,fO!&9@USB_!wU1\Q1uf2O2Q>4!#S`%2O2SB`!$&3@!wM%SBa!'^$%hf;Q1{!7j+%f;f=!w8%6!{l;!v|s!'fbC!+8M-{!#8G,b!wYE!w:-Bb!w:Yc!w:2f2!+93%!+Iz$>4Q1hf2!v`%!w>Hd!'b@'1af;!w>A!{P%B1QBE!{P$~QB0!#IL1!#Xg'C!#Xg%!s5,p+076!#I]~!#I],9D!wT-9D!#HQT9FO2Q9I!#Lr:!#[X'CO1!uZB!vS&3QBDQ@oQ=oQB!$Ha&B_Q!{^-:!{^-:f<!{^<QBcQ!w}'?I!sV?!tI&6QBC!s/$4QB5!|JF!$:O[@\!&FxR@^O!&FCe@_!#3~&@c!{\G!&@Q%=!$722g!#3rX!vN\;ZQ!$<uF!&JHJ!$;j%!+N&'!vxef2Q@`!#3]&Q@bQ7<!#3^H!w$&:!w$G!zd&:QBB!s/$7QB9!#]_~!#]_:b!#]_4!#;i/!#]2S1^!&Rt?!#Fx-C!#Fx&!s5+p+07;!#Xc~!#XcV1`!#Xc_B8!#Xcb!8;3&hf1!st$!vt<^!#V\-!vt@!z=&=QBA!s/$;QB<!#:s5Y!wm+mO2!s5,p+07!#]R~!#]RN6JQ!'Z4'!we-B\!w3ISBe!w60hf0!8;6'hf1!#Ot0!w6+SBf!#;Y+Y!w9-!v@>!w9&@Q65!s/$>QB?!w96[!w91[!sw-4!w97QBeQ!t\/[!t\-!sc>O4!$2E=!#o}-g03a[SBg!$25%D!$25VA!$25:9Q!$25-A!$2M4!$250A!$251A!$251A!$25RBhQ9uO2SBi!x^$QBiQAn!#V<&!#rw'BgQBhQ9~O2SBj!sO&j!sO=:0O2SBk!sO&k!#dD$!sO81O2SB!,;}%Bl!#YI$!sO8GO2SBm!sO&m!tI>JO2SBn!sO&n!+jC'!sO5KO2SBo!sO&oQ!8DW,!sO2LO2SBp!sO&p!sx>MO2SBq!sO&q!+_`-!sO2NO2SB!%Oh%Br!#5v$!sO8vO2SBs!sO&s!v=>xO2SB!,C-%Bt!sO'!$/@<SBueQBueg03b_QB!zk$6X!%sY$O2SBvQ6[!%sg%9uQAnO4SBwQ2tQ!s@0~!s@&x!s@3:0QAsO4SBy!s@41QAvO4SBz!s@4G!st&{!s@4JQ1{O4SB|!s@4KQ1tO4SB}!s@4L!sZ&~!s@4MQ7<O4SC0!s@4NQB8O4SC1!s@4v!u+%C2!s@4x!s@&3Q2yQBvO1SC4!}1;SC5O2SC6eSC7QC6!#4m$eQ65eg03ch!#3g%E!#3gVB!#3g::Q!#3g-B!#4#4!#3g0B!#3g1B!#3g1B!#3gQQC4O2SC8eSC9QC8Q@og03e1SC:!$Oe%D!ul&F!ulWC!ul;;!ul0C!v+5!ul1C!ul2C!ul2C!#6URC;Q6[g03f9SC<Q2rQ:5Q!+WJ$:8O3SC=Q2{O4SC>O4SC?Q1\Q!v/-!sc$Q!s^&:!sP&@O4SCA!sP?9!sP&BO4SCC!sP??!sP&DO4SCE!sP?D!sP&FO4SCG!sP?S!sP&HO4SCI!sP?[!sP&JO4SCK!sP?^!sP&LO4SCM!sP?d!sP&NO4SCO!sP?h!sP&PO4SCQ!sP?o!sP&RO4SCS!sP?!+ZL$l!+ZL$CTQ6!tU$UO4SCV!s^D5!0yd-1Q2P!$5p'CWO3SCX!su&YO4SCZ!suD4y!su019!su,[O3SC\!su&]O4SC^!$1@$C_O2SC`O2SCaO2SCbO2SCcO2SCdO2SCeO2SCfO2SCgO2SChO2SCiO2SCj!$1J$!#:$$6cO!#mu%Q2n!%/u$=<!&'t7C!#yk$>!#yk/CkO!#y8+CkO3SCleSCmQCl!si6DO1f?O3SCn!s\+<QCnO3SCoeSCpQCo!#yq2E!#yq'EO1O2SCq!sa+@QCqO3SCreSCsQCr!$x}~!$x}H!#J^2!%^G4!s+%98!&&U-!s2/SCt!s51u!+%tC3!&[`'SCv!#KvCF!#SrT!&LJ-=_Q;jO3SCw!#whI!t$F!+$>/!8e'&O3SCx!t24fO8SCy!&WwDB!':ZZ=`Q;`!t@-??O8O8SCz!#ot[!#xI2!#L\$cf2!'yQ$2Q7SQ!#k=&SC{!s/%Q>4Q1\Q<Vf6O2SC|!s],3!%:;%!#Zv-SC}!#[#9!&xZ2!%^u12nfBp+05Kp+05gO8!#N#,!#vz~!#vzEQ>=!,j6'C~!&w/+2e!&w/$D0O1SD!+ss&2mQ!&PM$2eQ2n!&v|$!sd'D2!&sN,D3Q>D!sA,4Q7[!#Hc+D!#SC$QD!,jj$!w&'SD5Q>H!s[,6Q1h!tV&2SD!$e;$!s7$!sf%]QD2!&s_0D8Q>L!sf,9QD!$q[&2n!&s^-D:Q>O!sN,;!sN,D2Q2m!sN,<!s_$!s=$1nQ>RQ>TQ>UQ>VQ>WQ>XQ>YQ>ZQ>[Q!&t-0Q>`Q>af=Q6;Q>]Q!&t&$!u`%Q7[eSD=O1SD>Q!$FP,!tX%?O2SD@!#e25!#5O+!&oe0>u!&9Y,!s/$?y!&q'%O3!&lg5!$0f'?yQ>xO3SDAO!&o$-!#{Y&SDB!#6ZC;Vf5!#6Z,5!sI1B!sC2!&:Z,!s@0!&l485!s64!,7A%5!t]7A!t:;!tF1O4SDC!#7^Y!&kE_?8!&k5'1PO2SDD!%2O,SDE!#6AY!#9BF!s2$5_O2SDF!#w:&DG!'Y\$DH!tGD!v':!&oCUCx!&o82DI!vqICw!vq3Cx!%BK$DJQDFO3SD!&>~'8!#;l_DD!&iIO!$8zY!&hA$!'pF+DL!#g[K!uz%!%PJ&:8O2!&<I%!&cW&SDMO8O8SDN!$6$c!%9:?!&bk'!&b,,5!'z%$!#6<+OQC|QD0Q!&cI'DP!#6e%1cf4Q2lO!sd'2!%,,$DQf6O2SD!'-_'!t3&5!&bB$1\f:Q1]Q?D!$H#%!#Gu$f5!#Gt+SDS!#=F/DT!s5/!#=R?!+=A5f0!$\j$f;!#7F%U!&_e+!&_`-ap+05bO<SD!#<s$!#dp%!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!sJ-!&^t%!s+$!,Xn$s!s+$!1>y$u!sz-v!#e]%!#@?%Q;rQC;Q9yO2SD!&Xy&!#K7%DW!vA,O2eg03g?SDXQC;QC=O2eQ2rp-0g03hDSDY!#MF%C>O3g03haSDZ!#Mg,g03ieSD[!sL-SD\O4Q!sv%D\O2!,6L,101eQC?eQ@oQCAQCjQ@oQ7qQ!+3h$!wy%]!#m1a;!$RuPd!#pzV;Q!#DH+1!&C8%!ye4G!$Yc/RO3SD!xs%!#oih!$YGJ!+8i$!~r-_!uaPB!-/e$cf1!&Ea$!wk%`!ud9R!ud0a!ud/!z]9vO2SDb!&Fr/QDb!t8/cO2e!yc&::!z[+Q!zV,@O3Q!zQ0Q!zL,@O3SDd!zL,d!zL6A!zL%CQCi!#TM,a!t]+6`!#TM,!#Sh$!#S8$!#R[/!#RU$!#Ra$!#R[~!#R[D!#QC~!#QC'<[O3SDe!#;a2!#P2/!#N{w5!&cu$!#No'!#NAZ6`!#NA~!#NAb!-8e&DfQ!#N''5!#;e+Q6`!'F%%!sN'g!#<X-hQ>D!sA,i!#N'0g!#N'%g!#N'1jQ>H!s[,kQ!#Mx/g!#Mx%g!#Mx1lQ>L!s[,m!#MP+6`!#Mx/nQ>O!sN,o!#Mx,gQ5!u0-p!s_$!s=$!#MxTQD>Q!#ME:!$I04!&;i188O3SDq!s='9!'>l$DrO!$V`4SDs!#L|F!#\X9!s20!#\R4Cu!#K`$t!$%8YDG!$EP$Du!#IDY!#HVJDeQ8IQ!#H:M!$'9:`Q!#Fq/DMO8SDvO!'TKk1\QB`!#E#$wQ!#EJ-3Q51!#EJ-2!%X4$SDx!#EG+\f6!#;E%3!+Ap$!#EA/3!#8h+!{$'y!#E2E!#D~/DUf;!#Dp%!#Dn$5bO8SD!%cq-!#Di~!#Di<:7O2SD{!#Di1{!#Di/!#=/&9!#=/6B!#=/=BO3SD|!#=/+|!#=/5C!#=/$EQCh!#=/+5Q!#jV+U!+D5$=<O2!#B&b!#DbPx!#DbV!$pH+cQBQ!+F&%!#A}8!$pF+V!$5Lo!$oUKw!#Da/!u]Q!-@r$!uZ$!we+!u]8!$o?,V!$334!zN5=O2SD!+I[&!zN'}!t3,!zN-?!zN7D!zN>DO3SD~!zN,~!zN6E!zN%GQCg!zN,1cQ2f!'2^$E0!zY,f!#DbF!#p?~!#p?P!#Db~!#Db+cO3SE1!#Db~!#Db8!#J|%!#Dbc2ff7!#k}~!#k}a!-O;%E2!#Db+2d!#Db+2f!#kg%!sN'!#Z<-E4Q>D!sA,5!#Db/E3!#Db$E3!#Db0E6Q>H!s[,7!#Db/!s[%]QE3!#Db0E!#k\$!s['!#k\-f!#Db-E!#k\$!sN'!#k\,E3Q2d!sN,<!s_$!s=$!#Dbp!#Cm,!#BmD!#BN~!|[$E1!#BN:!#Acn!#AY-<|Q!#AA,!#@hNQ!#@M~!#@MJCO2SE=!#@M0E=!#@M7D!#8}6F!#8}=FO3SE>!#8}'E>!#8}5G!#8}$IQCf!#8}0_Q!'7:-BYO2SE?!{M&@!t~2@!#9>~!#9>2PQ!'8{7S!$+9'SO!+?q$EA!t}$!~}'A!-Xb-!uU2!sl+UO!+-L,O2SEBO2SEC!#3X/!z%&!$~~t6!#un288!'0R:SED!#OD7>~!&d,7?2f3Q!'ay$SEE!#<4~!tY$!s8$4sO2SEF!&dS,^O3SEGO3SEH!#<M?!tN:!&dC[!u/C6JQE!#so&!%$QG!+?&a!vJ&L!#qiI!%#n,?!,-I,SEI!#p:_!%#<Z!#@A'5Q4NO2SEJ!#@D-!+Mu-7!+Mu+8kf;!',F$B]!sh,6!$-,5!s+5SEK!#7u?!%#BS[!$_H%SELQ3W!+Nf%!$|X',!->00[!~p+[O1!#3>;!sL0O2SEMO2SENQ2eO2!#Bm$Lp!,-|%5hp+07R!#4X$!%#w~!%#w>c!s+$!#C&9!#86%!#C#+!ui8D!ui+D!#6o&O!#CN,_QEO!#8}%P!#CY$!s6&!#CV+Q>D!s;'!#CP/5w!t@0CqO2SEQ!ss&R!#Cl%R!#7:/Q>HQ!sI&!#Cf/!sq2!u3+F!u3+F!wv%SO2SET!t2&U!#DC%U!#DC/Q>LQ!sI&!#D=,!y#:G!t/+G!t/%VO2SEW!#:0%!#Do'Q>OQ!s<'!sz+!u';H!sz+H!w8'X!sa%EX!sw+2_Q!s<'!sq>I!sq+I!sq'Y!s[+!#EtX!$Bo4S!t@$fN!$CZ/EZO!$BA&JQEZO3SE[eSE\QE[!si6TO1fOO3SE]!s\+LQE]O3SE^eSE_QE^!s\&EB!sH+PQEBO3SE`eSEaQE`!#?h&!#?\-!#?VFX!+oQ'Eb!,GE+5!$ZC%1a!#V30000SEc!,GH/5r!-r03Ed!,GK/!#Vu1@SEe!#??:!#77<!'I94v!$5x6!#?9&DrO3SEf!#?>9g!#g\8A!+W$8!s+/D!+Wi-!$4@/3!sO0=Y!sO07!$4]1Eh!#@-B!$,F@KQ8IQEG!#y?&Ei!#>tYDG!&|9$Ej!#MJ~1nQEH!#hrh!'p;B!#Bg$EFQ!+jV3!$H7a!#Ch%KQ!-lU%Q=!$3T&SEk!#Og+!$1\$ElO!&OWv!|'>!~s%3Q4NO3SEm!#?u%8O2SEn!#k1/8Q1cf5!-fs%EoQ1cQDQf9O2SEp!#k3-;!#Lf$f8!%@{$!'kd$Q1]Q!+Tu'!+T=$EqQ!$1Q1Er!#@s7!#@dH!&P;/f0!%bs$fL!#?J$L!#83,!%@n'!,]F&f!#8<'fO1fMf@fCfRfvp+07\O>SE!#Qj$=i2x7__sat3!&cY$xi2y!s7&!#d#$yi2z!s7&!#RQ$zi2{!s7&!&9l${i2|!s7&!$}o$|i2}!s7&!'j^$}i2~!s7&!#]1$~i30!s7&9pB2130i31!s7%40!s7$1i32!s7&1!s7$2i33!s7&!tx$33i34!s7&!tx$34i35!s7&!tx$35i36!s7&!tx$!tm&!#A85!s+$!#U^~!#U^7RO2SEt!#S^1t!#U^7S!#U^6H!#U^=HO3SEu!#U^+u!#U^5I!#U^$KQ!#o6$!#;1%T!tZ+5S!#gR~!#gR~!#gRt?:!#gD~!#gD84!,:j$!#gDc5Sf1!$,$~!$,$a!/3Z%Ev!$,$,R!#Jt+5S!+L''!sN%w!#gD-xQ!+K~$!sA%y!#gD0!-gt%Ew!#JV/SEzQ!+Kn$!s[%{!#gD0w!#J#%w!#gD1|Q!+K^$!s[%}!#I1,!+HZ/E~Q!+KY$!sN$F0!#gD,w!+KY-F1!s_$!s=$!#gD~!#gD~!#gDF!+8_$!#gD~!#gD21cf3!++0$!#gK~!#gK~C;!'xn$F2!#8k0F2!#8k7[!#8k6J!#8k=JO3SF3!#8k'F3!#8k5K!#8k$MQCd!&Z0%E?!v|$!,>E&1cQEO!'aN%!+,'%012?!#9@+E?!#:t+?!sO,!zs/!#CF2!$4{5<!%d6=!$4?&!$iGB4!,lf%O!,Q3D!/2OZ=OQ!,k?F!+wv_V!$SFJ!#:Q$!'hV+!%b,^!%Y:B1nQ9A!#a6+1O2f6O2Q9B!{;'^f5!#aJ&!y,$@4!#a3?!#G><!%Yi21]!$q~+!%a-%Z!&Xp+!s@,!$rT'!#`}'+056p+05Np+07<p+07=!,0S0!#@|~pQ7rQEbQEcQEdQ!#UR<!'wt]!#Ua-;O!%m`=!,+^a!#S~$!,+P'!{A[ZQ=J!sd\;_!%lrG!$qT<!+CIF!#R1,!#;3@f!$3e1O!&{1~!&{1@!#Ra&=!05I$f8!#72$f!8Pa%f!3-J$!#R#&!}b$8OQ?FO2f:!s8%A{f<O2QEq!#7l%!,sg$cf6f!8cG%d!$5[2!~3U!'qiD!%l;$7E!%l;6W!~F&\!~F+\!%eJ-Fflp+05Mp+05ip+07R!/&v~!/&v?!#kC$!,s%%!s+$!%lH2!#;m%aO2Q?jQE?!0G'&!#>W2QO2SF4!#Es%!#>W&4!#<w-!#>W'^!#>W6L!#>W=LO3SF5!#>W+5!#>W5M!#>W$OQCc!#~|25]!#Ft%!#rC$SF7!tp,6!#PZ~!#PZJP!tq'!u,&5]!#~_-F6!#~,2!$9^~!$9^U@8O3SF8!#Q@~!#Q@85Z!#Q@hF6f3!#uo'h!#Q@~!#Q@?!#u`?!{'+9!#QF,]!#QF+F6!#QF%!sN':!#QF,F;Q>D!sA,<!#QF/F:!#QF$F:!#QF0F=Q>H!s[,>!#QF/!s[%]QF:!#QF0F?Q>L!s[,@!#Pv+F6!#QF-FAQ>O!sN,B!sN-:Q5]!sN,C!s_$!s=$!#QF~!#QF~!#QFFF8!#QF~!#QF;5Z!#QF~!#QF~!#QF%cO2SFD!#QF1D!#QF7d!#9m6N!#9m=NO3SFE!#9m+E!#9m5O!#9m$QQCb!$9k5E?!&|I,FF!{S&G!t}2G!$9j~!$9j7EA!tf/H!#9r-FH!$9S4EC!sU,!#3&/!#:/&!$96c!$8R,!$7{~!$7{$E!'02%FI!#:Q?!$4C~!$4CEQEJ!$$<,!#;+,!$3Ji!$38ZEN!x{2!$2s~!$2sw!}?&!$2s/EO!{x/JQ!$2\-FJ!}o&K!#<Q$!s6&!$2\0!s;&!$2\5EQ!t%/!#u{$SFM!#<c%M!|_0Q>HQ!sI&!$2[5E!'lR-F!$79$SFO!#<x%O!$2A3!sI&!$2A2EW!sm/P!~\&!$2#/!s<'!$2#1EX!s`/!$4S%FQ!$1h-!s<'!sZ,Y!yF2Q!#=^[!$0i$!$09$!$/u^!#X5E!#Qy>!$,o,!$+PD!$'{D!$'\~!#?B$I!#?B:!$%8~!$%88EmQ!$$y0QEo!y6-!$$l,!$$/lQ!$#<&!s+$x!s+$y!s+$!#@O${!s+$|!s+$}!s+$~pB213!#~1%!s+$!#}s%!s+$!#}]%p!#}R~!#}RYgO2SFR!#?F1R!#AE7h!#AE6P!#AE=PO3SFS!#AE+S!#AE5Q!#AE$SQCa!#T43!05'%FT!#T4%U!tp,T!#}h~!#}hPP!tw'!#7j&a!#T:/T!#A12!#T4~!#T4PKO3SFV!#T4~!#T49`!#T4iTf2!#T4~!#T4g!{''W!#T4,a!#>l+FT!#T4%!sN'X!#T4-YQ>D!sA,Z!#T40X!#>O%X!#>O/SF[Q>H!s[,\!#T40X!#>:%X!#T41]Q>L!s[,^!#Sd,T!#T4/_Q>O!sN,`!sN-XQ5!sN-a!s_$!s=$!#T4p!s%%!%Qe,!%OID!%N/D!%M0[!#<@KV!#T\;!%I0~1nQ!%Hd%!%HX/5`O2Q!%HD,!%G\`Q!%G+~!%G+I:nO2SFb!#:f1b!#:f7o!#:f6R!#:f=RO3SFc!#:f+c!#:f5S!#:f$VQC`Q!'$T$7RQD!/n>+!%ot$2SFdQ!3bn%3jBSFe!t@+6|!'Q2$6NO3SFfO!'~8_!-B4g!/,W+FgQD_!%#LDQ1nQ!-A>32lO2SFhO2SFiQD!0LY-!-A'/RO2SF!xP%!#zZ&@oQFdQFf!v#&!u|3!$%K%!v%+!uH@;jQ8QQ<!+4:&!u>;QFd!/<80g03kBSFk!wm+!/%5%!%L-jFg!%'AHSFl!t=&;QQFi!}Y4GSFmQ!%KC~!%KC;!#?5$;k!%WJ%29O2SFnO3SFo!%,yUSFp!u$&!%K\&QFh!s{$!$V,2!un+qQ!%KM0!yE&66g03lQSFr!,#z'4k!~y&!'96%!tz%s!+~:+FrQ2WQ1]g03lk!,$Y6!-z@$<J!,$Ye8QQFn!zMDs!zM'SFt!+~I&SFuQ1!+F:%Q2mg03mMSFvQ1<f0O2SF!$>+%FwQ1cQ2mQ<!s<$!'wg$+06Lf1!$\[5E!$]F$@!$]F/FyO!%yD+FyO3SFzeSF{QFz!si6FO1fAO3SF|!s\+>QF|O3SF}eSF~QF}!$]F&V!sH+BQEVO3SG0eSG1QG0g03n7SG!#65'mQ!uP%4O2SG3O2SG4Q1hQG3QFxO2SG!4$A%!s<+!ui%29O!&7=$G6Q<CQG4QG5!sJ3!/#w-9O1SG7O2SG8O2Q<DQG4O1!/,B=<EQG3QG3!uF&!tg%9QFxQG8!/&n9cQ!/&nDc!sS&!s|%!/&n/c!/&n8SG:!uf$m!sZ&2m!/&q$G7Q<K!/%l$f3O4QG6!$Km~!$Km;!uv,!|=3!$^S-Ct!$_G1!s2+SG;!#LwC!#:~U;kQ8!-d9L^Q6JQFo!#4v&!$0qZ?eQ9;!sd/!u/V!+8a%!u/O!+8E,O8SG<!#O6U!#E'/!}M$;m!+|&$hf1Q1cQ;!}$%SG!%s\$!$;N%]!+\v$!&mk$;f!#K4,G>!#OW@!'lP,!~\%IO2p,1S!+[u$NO6SG!02v~!02v?i373Hx!#[0$!$Zt$!$/#02i382HxpB0138!~7%O8!&Lq2Q!%^C$2lO2SG@O2QDc!#4v$!#DM&Q!#DH,1TQG@O1g03n^SGAQ1pQ58!-{E%!#D_%!#F^%!#F>/CTO4!#Ff4U!#Ff=UO3SGB!#Ff'GB!#Ff5V!#Ff$ZQC_!#Ff&!;Y>%p,1SQCW!#H>'!uc&51!s;$SGC!uP852O1SGD!#Fz,GE!#Fz~!sH$6!#@aF!%q,'!u5%F!%q01!#G5N=!$dd&1!v?/!{j/Q!#Fz4GCQGE!#Fzf<[Q8QQGF!#?SBGC!#Fz0Q!#Fu,!0rH%!#Fuj=6!#D=IG!%kV,=;!#D,5GH!#Fu~!#FuB<\QFnO3SGI!#FjVGJ!#Fj2=:!#Fj?GK!#Fj2!#D9-52Q!#D&052!#D&$GL!#D&-!#CE$!#Bm$G1QG0Q!#BL'52!#@Y%M!#A`%GLO2SGN!#BB%M!#Av+52!#BB,OQ<CQGMQGN!sJ3!#B2$P!#B2%MO!#B2GG9QGLQGP!#B#_G:Q52Q5!&Ae&52!#AN9O!#AN~!#ANU!#A#x<\!#>vSGI!#A#4!#>|i<^!#>|/<^!#>|%QO2O2Q!#>[BQG!0J2~!0J2C!#>38!#>,G51O2SGR!#Q;%!s9$!#;v1!#;k9GRO1Q!#>8$CW!%p/$!#>8?X!#>86Y!#>8=YO3SG!#q`+G!#q`6Z!#>8$^!&h<%1\Q7~!#>8-[!#>824y!s;$SGT!uK56f!#>0-UO!#^+~!#^+H!,^a+GV!#>]P!uZ$W!#>]]!#^l,4yO2SGXO2SGY!#>r+[!#>rKTQGU!#>rf?9Q8QQGW!#>rCT!#>r=R!#>roGV!#<EJZ!#>r+GY!#<56[!#>r~!#>rB?Q!#>r%\!#>rW]!#>r2GX!#>r@^!#>r?R!#>r2R!#>r%_!#>rJR!#>r%`!#>r&_O2SGa!#5#%`!#>N,R!#>r,bQ<CQG`QGa!sJ3!#>r$c!#>r%`O!#>rK_QGc!#>rcRQ5!4Ls&5R!#>r9b!#>r~!#>r~!#>rO?Q!#>rT\!#>r{?S!#>r/?S!#>r%d!#>r~!#>r~!#>rI!#8_$e!#>r/!#<X0!#<M61TQGe!#>r+[!%%y$!#>r?\!#>r6]!#>r=]O3SGf!#>r+f!#>r5^e!+1qAg03o>!t-/!&v6$!t1$O2SGgQC>Q2tQGgQC@!s/'B!s/'D!s/'F!s/'H!s/'J!s/'L!s/'N!s/'P!s/'R!s/'U!s/'Y!s/']Q2yQGg!'z&@SGhO4SGieSGjQGiQ9QQ6XQ6XQAgQ1nO2SGkQ2MO2SGlQGlQ6XQ!s7$p-0f0!sM+p-0f1g040GSGm!0S4%6[Q1=Q2MQ!+n8'!&r2$L!&r2VI!&r2:AQ!&r2-!sM+f@Q!&r27I!&r21I!&r21I!&r2Qf!0hr%O1f!/nv$391si3:1kn200112`00012113913:!s:&3!s:&2`12b!|I$3SGnQ6[!vy%Q6[!vt%!&r{$O4!+Z$+SGo!xK$l!sS7vQ2lO4Q4kO4SGp!sN&!s/+!sW5:7!t+4q!sS==Q4~O4Q4oO4SGr!tT?51!tT+s!sv=C!tK4t!uQ@c!tK+u!s{=R!s{4v!uH?5P!s{+w!sN=W!s{4x!sS=QQ1a!sS1y!uM?4y!vJ+z!s{=c!tP4{!sS=g!sS4|!wt@Z!tP+}!s{=n!s{4~!uz@!#v~%!sX/H0!tU@`!tU'H1!sN&GzQ2yQGlO1SH2O3SH3O3SH4O3SH5O3SH6O3SH7O3SH8O3SH9O3SH:O3SH;O3SH<O3SH=O3SH>O3SH?O3SH@O3SHAO3SHBO3SHCO3SHDO3SHEg041LSHF!#4j%1c!-[8&2eO2SH!$\j$SHHQ1cQ1pQ2_Q1pQ3V!$O>,HI!sR&JQHGO!+Z{-HKQ6c!#|w'2W!v2+1SHLg042WSH!/x[&HLO2SHN!#Llf!#}5$6K!#LlB!$#2,!u&+!#L~0SHO!-^d&!uY%P!$=]'!s;$!$=^'!uo$!4v?%!sP%Q!$=_,HR!-^d&!sB%S!$=`/H!-#u%HQ!$=`0HT!-^l&!s\%U!$=a/!s\%]QHQ!$=a0HV!-^l&!s\%W!$=:+HG!$=b-HX!-^l&!sO%Y!sO-Qp!-^l-HZ!sa$n!t:$nQC~QD3QD4QD5QD6QD8QD9QD:QD;Q!&j`2=Q!y3+[!$A7+HI!vW-J!$A7$!sN+\!vV/]Q>D!sA,^!vU1\!vU&\!vU2_Q>H!s[,`!vT1\!vT&\!vT2aQ>L!s[,b!v&-J!vS0cQ>O!sN,d!sN-\QHI!sN,e!s_$!s=$!$A7ZfEQD=O1SHf!uk+!-@<$hf@!ui&SHgfM!sL&h!sL,H!sL%H!sL+i!$B'>!s%/2!-^m9>gO3!%0e&!&nB,9!-b9%!-[z6s!sM,!&n4$!&n6'SHj!t73!-`l+!0~;396O3SHk!%x],!t:5t!sm3!-`T'DqQ>n!#@Q,!&o`2O3SHl!$$e7!s+/!%<0&9!s<'@Q1nf9O2SHmf9!%`T-!s4/!0&W'!s+&A!sC09!%aP0X!sC2!%aP/!&pE9!si18D!si=!%>J3!sa2!uF$8O2SHn!ts3!0+0%O4SHo!#Q_C!s=9!-YEK!s+$2\O2SHpQ!-]-:2Q!&i~$!s3$1kO2SHq!&po-Hr!$'iY=f!tmHDO2SHsQ6JQ!'&#'SHtO7SH!$xC~!tO$!,#4,Hp!-0d$!,#9$!&p?4LO3QHsO3SH!+7~+SHw!v9Z!#eXE!&t&%eO2SHx!#VtGHx!vc0O7SHy!v`~!v`$!vZ+j!vU9^O3QHxO3SHz!#`h+!vR|?6!yW+{Q!-X:0!uux!|d/DJQ?6O3SH|!u_L!t&Aq!&vL9!#]SV>Q!&/y+^!-ZT$H}!#]aH!xP%}!|#&!sl'?>!su'!|R%L!-ed$6KO3!#3B+7SH~!$T=$SI0!%@Dni3;4__x8pB013;i3<4__x9!s4$!sl%!%l:F!s%$!&w0'4!#Az%5Ef9!/T[$!#?c'I1!&v:$D?O2SI2!$UT,pQ1cf6!&X7$!$jc+!#Bk&f5O2SI3f!%2$-I4Q1\Q!+NW&!#?6%I5!%mS1!&x&06O2SI6f;O2SI7!$Vd'1\Q?If?O!t^,f:!sZ,7O2SI8f<!$u{,!sJ%;Q!&x[%!#p^%8!#KW$I9Q!-Z,$]Q1cQ?J!uE1I9!#Ku$f:!07|$!$FS'2O!%#r1!u]':!s;5!s+2!#bx6!$m_93;!s+$<!#cD$!s+$Hf0Q1hf!1n,$!#C,%=O2SI;f7f=fDfKf6p,1Sf>fEfLf<f4fCf3fJf2fQp+032OCSI<!#Kb,!$Y_/i3=3H!1VL$3=i3>3H!1UW$3>i3?2r!$nK$?i3@2q!s2%@i3A3H!1UF$3Ai3B3H!1Ue$3Bi3C3H!1V+$3C!sk'D3H!1Vc$3Di3E2r!$oK$Ei3F2q!s2%Fi3G3H!1WB$3Gi3H3H!1Wa$3Hi3I3H!1X$$3I!tr'J2H!%oZ$!#fM$!$[lr:Q!#_uCG!#_uVD!#_u:<Q!#_u-!sM+!'SA+!#_u0D!#_u1D!#_u1D!'S%RI=!0\&8O2SI>eQ!s&'9QQGlQGnQGpQHDQ!#UN&!uu$3U!$X-%<0g0444SI?!$KR&0O2SI!$ei%QF!5?~%SIA!#~6H!%Qi9!0bvA!$V@$!$F?'SIB!,WaI;nQ1]QG=Q;dO2SIC!~P$!0bh<!y?>I=!&z`$ID!0>n-O2SIEeQ!s&&SIF!vt1CQ!s80qQHB!w-+QHHQHKQ6!0~A+HLQHMQHNQHOQHPQHRQHSQHTQHUQHVQHWQHXQHYQ!#T21DfQDhQDiQDjQDkQDlQDmQDnQDoQ!&pr1H[QH]QH^QH_QH`QHaQHbQHcQHdQ!#Q[fQHfQHgQHhQ!#PsR!#Ok'!#O6+!/0I-!#Ot0HkQ>k!#O'/!#O%/IG!z6+!#KkD!#J>D!#I?D!#GoD!#FI~!#FI0<[!#FI$!#F06!#@Up!#@M$!#@EVI1QI2QI4Q!#>y351O2Q!#>e,!#<x~!#<x$Q!#<6<pB213!s>$3>!s+$?!s+$@!s+$A!s+$Bp!#;_,!s+$D!s+$E!s+$F!s+$G!s+$Hp!#;7,p!#;1~!#;1=I=!0@L8O2SIHeQ!s&'!#4]+rQHA!#4]+48Q45!05R%=1g045PSII!#8d%=1O2SIJ!#f1l!/1/'!#f1F5E!#f+3IK!#:-^!to@<s!#Jj+!0=5'4~O2O3SIL!#K`MILQ?4!#K`$<t!#K?'!#:vG1]Q<y!#FW%0!+e1$IM!tS$SIN!#G2'IN!v9$Q<z!#Fj%!#;@%2sp!#;AQ:=O2SIO!02i-O2SIPeQ!s&'!yM,sQH@!#?43!$PE$<0QI?QI@Q!#>m`!0QiB!$NC$!#>m,Q!vuJ<_Q1]QGQ!#>m%R!#>mYID!$By%!#>b'SeQ!s&'!vG,tQH?!#>M2E0!#>MaE2QE4QE5QE6QE7QE8QE9QE:QE;Q!&j]1!#>M~!#>MY!#=S~!#=S~!#=Shc!#=S~!#=S~cf8Q2c!#=S~!#=S~!#=S~!#=SoC!#=S9TeQ!s&'!#3c+uQH>!#O:4d!#=T$QI?QIJQ!#;k`!0BBB!#;h%d!#;''!0BMV]Q1cQ<f!#:f$!12jE!#79=!01Q,O2SIUeQ!s&'!vT,vQH=Q!$%80!#U4,eO2SIV!#\d%WQ!$%=/!%Py,SI!%<7$SIYQIV!$%=/IZQ1cQEP!sj$!#88,g046lSI[!#8=%>=!tD3\!#{z+!&\v/eQ2e!t3%!0@\-!sZ%]!#`K-^Q>D!sG3_!#|4/I!-F7%I]!#|40I`Q>H!sa3a!#|:/!sa%]QI]!#|:0IbQ>L!sa3c!#{p+IV!#|@-IdQ>O!sT3e!sT-!-9;+!sZ,f!sk$!sC$1nQ>=Q!&`87!2#X/!#c?$!'FS$!&euAL!s^+L!s^'h!w>,2_QIh!vK&Q5w!s3,!#5\'>D!s;'!&er>!t=+M!t=+M!t='i!u~&!+=s%Ij!wc0Q>HQ!sI&!&f0GN!t/+N!t/'k!t/&l!x1&l!%Zj3!sI&!&f,DO!t++O!t+'!'p8$!%[%1!s<'!&f&CP!sw+P!sw'n!sa%In!sw+2_Q!s<'!sq>Q!sq+Q!sq'o!s[+>=Q!}j+p!y%,IX!|r-Y!xR&!sN'q!|l/r!xX$!sA's!|f1!+?_%Iq!x%0SIt!x+$!s['u!|`1q!wU&q!|`2v!wX$!s['w!|+-Y!|Z0x!w/$!sN'y!sN-qQI!&i_'SIz!s_$!s=$!#Cpg!%2+4d!wM$f_!%2o/I{O!%1o&[QI{O3SI|eSI}QI|!si6eO1f`O3SI~!s\+]QI~O3SJ0eSJ1QJ!2f<3!&ZL/O2SJ2!sa+aQJ2O3SJ3eSJ4QJ3!&iPZ!%`M>!#A~A!s%%2!/2R9!#^&'!$0/'HkQ!&h:&O!/2Z9!/l4&!$0<'!$/$4!0Aj->kO3SJ5!#gj,!#_13J6!$/48!2Z#7!$+q3:O2f;!$+n,;!$-FG!'wL0Hm!si=!&j-1Hn!sQ07!t`6;!t`AO4SJ7!#K;B!#A$?99!#|B+=H!-h^$J!&,s&SJ9!#JhC!#BG8!/W{9=O6QHtO7SJ:!#Ki~1!$,C0!$-x%CO2SJ;!0Ul3N!~;$J<!$,d,!$,K-J=!#N,~!#N,MJ;QJ8O3SJ>!#N0:!wiQH{!wl;>O6!$'R~G!uD&8IQ!$'Dj!v@%99!&nG'J<!$'O3!s}V!&MY%H!srJ!%:sW!+gX$!$H|'!wY:?!wY0!$'n&O8O8SJ?!#Snzi3K5__x10!s5$Ki3L!s5$1!s5$L!#T4/B!&EbF!s%/JQ!'{1$cf4!'|6$SJ@Q1\f<QDUO2SJA!$'~2:!/9/$!$%_03f=!#@a,J!&P}'af<O2SJCQ1hf<!#@Q%SJD!#UV/<Q1cf9!&qh%JE!sv$6f>O2SJF!$'}-I;fA!$'}->!sP$8f?!$'s-]!sx&!2[H+!$BH$JC!ta'^f<O2f!4&H,cf:!#NU$JGQ1cf;!s3&HO!#d9&JH!ud1!sN$Q1pf<!&Hj$!$+EB!s+/SJI!sGA!#X&\3K!s+$L!#X6-!s+$!&TM-85O!+n[&hfZ!#FC%!wo$LO2fLfSf!,3y+!&IQ,!&&8%8!3$f'85O1fMfTf[f>fCfRfBfYfAf`p+07kp+07lp+07mOHSJJ!#Sm,!%tti!%thF!#Zb~!#Zb~!#Zb<R!#Zb8JKeQ!s&'!#W4+wQH<!#q73Q!#Za&I!#Zad!#oNE<x!#o8M<x!#o8dIMQ5PO2SJL!}s,L!#o-dIO!/ey-O2SJMeQ!s&'!w9,xQH;!#kZ25T!#kZbvQExQEyQEzQE{QE|QE}QE~QF0Q!&ns1!#kZ~!#kZ~!#kZ~!#kZ~!#kZB?9!#kZ~!#kZ~cf8!&qi$!#kZ~!#kZ~!#kZ~!#kZlW!#7v9NeQ!s&'!#3c+yQH!-Mc&EOQ1n!t'8f0!sr1!xu$!#xv,!#=p+gQEO!#gj08ISJO!#4M%!#Y<4D!#Z#$?!#Z#/JP!#Xf';QJPO3SJQeSJRQJQ!%f[8f@O3SJS!s\+=QJSO3SJTeSJUQJT!%ep&!sH,AQE!sH$VeSJWQJV!,[I~!,[IA!|P9!-h3~!-h3~!-h3c!0m&B@BQ8Q!/&W~!/&Wf=wQ1]!/&=~!/&=0!&KF'!0jf-V!0jf3[O1!&KP,!}k'!%bV$L!&K2'Qp!&K7,SJ!%2Z$!#6;$!'2g~!'2gEO:Q!&Jz%!&j^&OO1O6!#5fBQO2SJY!#i&$!#5i1ZeQ!s&'!#5i+zQH9!$2K4R!$2Km!0$6B!%At$!$2K+J[!#F0I?TQ1]QGd!$2K$J\!#z8\!%6R$!$2K&J]eQ!s&&SJ^!vJ-{QH8!#Er2F7!#EraF9QF;QF<QF=QF>QF?QF@QFAQFBQ!&cG1!#Er~!#Er~!#Er~!#Er~!#ErB@8!$H{~!$H{~cf8!&f=$!#Er~!#Er~!#Er~!#Erlc!#Er9_eQ!s&'!#3c+|QH7!#3c+IWQ!$-%$FK!$-%2Q!$,|'I\QI^QI_QI`QIaQIbQIcQIdQIeQ!$&u7Ig!#_j,2!$&[2Ih!$/N,J`Q!$&D-J`!#bV%Q5w!s3,!$&D-!s;&!$&D5Ii!s~/!&D^%JbO2Q1hQJb!#}&/Q>HQ!sI&!$&,5Ik!sp/c!sp&!04v%Jd!$%n3!sI&!$%n2Im!sm/e!#`N%!$%W/!s<'!$%W1I!6z'-Jf!sJ%Jf!$%@-!s<'!sZ,o!w;31nQIpQIrQIsQItQIuQIvQIwQIxQIyQ!#~Os!#}j$!#}:$!#|]~!#|]D!#zn,!#x7D!#wTD!#vuD!#uE~!#uEP>!#w5+!#8|5!#o\|!s+$Kp!#oJdJ@QJAQJBQ!#n70QJE!{E-!#n&,!#ki~!#ki:Q!#jE~!#jE~!#jE~!#jEXg!#:Y9geQ!s&'!#:Y+}QH6!#Jb4]!#Jbm!/akB!|t%@9QFn!$F%X@!$\~$cQ@;!%eZ$!$F%`!/KY,O2SJheQ!s&'!vT,~QH5!#Jl3U!#JlbWQFYQFZQF[QF\QF]QF^QF_QF`Q!&Z#1!#Jl~!#JlY!%<l,!#Jl~!#Jl~!#Jl]K!#Jl~!#Jl~cf8!&\6$!#Jl~!#Jl~!#Jl~!#Jlln!#799ieQ!s&'!#3c'H0QH4!#i%8FJ!#3i-!#h|'!#h?$!#gg$!#gK~!#gK~!#gK~!#gK~!#gKA!/j|B!#;C%B!%;,'!#gV~!#gVe@E!#<Z&D!#Dj,!/jz~!/jz,!#fa~!#faU!~R;J!$\},!~O3jeQ!s&'!~O,1QH3!#Bb4a!#BbnM!zEHL!#Bb\O!y-'N!#Bbg`!#Bb/keQ!s&'!#it/2QJ^Q@f!s8%O2!/;6D!s$%g049eSJl!#ZN&=Q!%f-%oQHEO3SJmO3SJneSJoQJnQ6;Q6?!%fE$JpQJmO2SJqQ1JQJpg04:kSJrQ1}g04<2SJs!x^$!s%p:xO1SJtO1!s$USJuQ6NQ2tQ2rQ2{!s/myQ2r!%:q6SJvQ2tQ1?QAgO1Q;tQAg!2n4,Jw!sD5:2!$SW$!s<'!sJ86!sJFH!sJFY!sJF`!sJ?!sX8k!s|Fr!sJ1!s<&t!$UM$!s<&O!-v3CSJxg04=ESJyQ2GQAiQC5!4s=%2!%A6NE!%A6:=!sM's!sM0!%AN+!%A60E!%A61E!%A61E!%A6DO2QGhO5SJzO7Q!}1%{dQJ{g04>QSJ|p,2fxQ1}QJsQJuQJvQJx!uo&Ghp+07I!uqQF!uq;>!uq0F!v15!uq1F!uq2F!uq2F!uqESJ}Q9V!%D&$Q!<fm&7GQ2Ig04?\SJ~Q9wQ9LO1SK0Q2!|[%^!#D/$!s4%:V!s/'=!sF,4j!sF+9^Q4k!s4+A^!s=-m!sk,b!s=-o!sT,!s=&g04@eg04Amg04C5Q8}Q:`Q:kO3SK1!{?%:tO2SK2!s_&K!t#+`!s/'w!s/'y!s/'t!tB'!3JN%!tB&_!sF'C!sF'!sX'Ad!tt,9!uX,Aa!sX'B!s8'!tD'9x!s/'v!sJ'X!s/'m!s/'O!s\'c!t,-t!x&%AgO!/HocSK3Q2tg04D=SK4g04ECSK!,nR&4kQK2!/&$$K4Q!s=/:`!s=251Q4k!3@S+!sB0!3Mi$:P!/&[$K4!u+,SK6QJ!w1$BvQ!-$:'!-$%'!-#p'!-#_'!-#N'!-#='!-#+'!,~s'!,~b'!,~Q'!,~@'C3Q!,~I13!$5I$2QAmO1O1SK7!u3%!sJ0!#LC%!sB8B!s=84j!s=9k!s=9l!s=9m!s=9n!s=9o!s=86Q!s=89_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9!wd99!wd99!wd99!wd99!wd99!wd99p!s=9q!s=9r!s=9s!s=9t!s=%!--Y<!s$cSK8Q2tQC<QC=!s/&::!s/'9!s/'?!s/'D!s/'S!s/'[!s/'^!s/'d!s/'h!s/'o!t1'T!s/'X!s/'\Q2yQC<!#3V&SK9!tv;!td$!&>2$C<O2SK!,|q&!t0%::!v]%!s=0h!s=9d!s=9^!s=9[!s=9S!s=9D!s=9?!s=99!s=&yQK;!#Fl7K<QK9!up&GlQAgO2SK=Q6[!s4%QH1Q:t!t#&!s=/0Q:r!s=5G~!#8-1!sB/}Q:k!s=6|!sY>{!sB>y!#9X+!s=/x!sY>wQ:Y!s=6v!sY>uQ:H!s=6t!sY>rQ:6!s=6q!sY>pQ:2!s=6o!sY/yQK=!#H,EK>O9SK?Q@!#QR';Q6Xg04FISK@Q6?!/`C$2SKAQ6[Q!s9,Q!s[$O4SK!+e\%KAg04GRSKC!#F:+6N!#F=%!#I44J}!#G-&KDQ!/aR&8QKBO3dQ6Og04HSSKEQ16f0O1Q16f1O!/]:'6f2O1!3sg$!#fW%Fv!4CW$!s/%!$K4$KF!#f_%!sI+!-SU$!s/$0O2!sc&6f3O1!4+o$!sV%SKGQKF!sB&4O1!t$$!sB&g04I!6/d&3f0n20!&J[&12!s-%0i3M2b!&M=$Mi3N2b!$k=$NpB012bSKHQ!uM4KGpB113M!s+$NpB1!sO$If0Q1<Q2HQ1TQ2GO1SKJ!'/W&G!$L_&!'#Q$Q2H!uO$Q1<QKJO2O3d!'66%vSKK!?Tz&f2Q;|QJpQJm!s+$!#Ug&!%g~$J!%g~VG!#J{:?Q!#J{-G!#K;4!#J{0G!#J{1G!#J{1GO!%g~QKLf0O3i3O1l!wE$OSKMf1QJr!z\6KDO7f0O6ONQ!3xa'1\g04IUSKNQKLg04JZSKOQK?O1SKP!z7%\Q2qQ!&Q{$!?Tn$4K^SKQg04LfQAig04MnO2SKRQK!,Ca$2{O3SKS!x#$=Q!>3>$O2SKT!/`h%!8e`%SKU!#as,4!tY%O1SKV!&Q%%HQKLQK?O4!3zK:!8i,%7!8i,$SKW!3zN'!/VF&!uJ$P5SKX!uJ&YO2O1g04Q7SKZQKL!se$g04R>SK[!sJ&\O!65\$O!3vs%!{8$6O!4|1,1\QKN!yf&K!yfWH!yf;@!yf0H!y~5!yf1H!yf2H!yf2H!yfT]Q!xf0!x5+!x++!=3%%SK^!x+2Q!x#+IQK]!x#@!=6I%7!=6I$SK_!x#5]Q!wr%QKZQK]!s|&!w`9Q!4$oN!5{}%7!5{}$SK`!4$r,9M!3~j%SKa!&[6%!3~mP!5{m'7!5{mB7!5{mm7O!|n%b!#7d&!wY%!vA%!s$%SKc!vL&!5RO1!{21M!{2WJ!{2;B!{20!sM+!&X%+!{21J!{22J!{22J!{2Td!{2=KbO3SKe!{%<KQKd!{%5!yD-!zg+d!zg/d!sb&!zg3!w+0N!w+WK!w+;C!w+0K!wD5!w+1K!w+2K!w+2K!w+TfQKPf1!w+5!z]+!8n:%SKg!w5<LQKf!#38?!8qZ%7!8qZ$SKh!}m-!wO&f!wO/f!s|&!wO1!#30OQ!tA&O!tA&iQ!~tZP!~t+N!~tCR!~tnS!~t%j!~t?k!~t8!zh+P!zhWM!zh;E!zh0!sM+fD!zh9M!zh2M!zh2M!zhTlQKPf3!zh51Kf6f1O2QKjO3SKm!ze<O!v6&Q!v6WN!v6;F!v60N!vN5!v61N!v62N!v62N!v6Tn!#5@5i!|o+!/pf&Kn!|o/n!v-%!|o3!vx57!&ry$!zQ$!8qt%SKo!w%<P!w%&R!w%WO!w%;G!w%0O!wA5!w%1O!w%2O!w%2O!w%Tp!#54?!8w`%7!8w`$SKq!wC+5!wC'p!wC/p!sS%!wC0!#52OU!t?&S!t?&r!#52ZT!#52'R!#52BV!#52mW!y_%!#5/<s!#5/7!zY29!zY-!71t%SKt!zY<S!zY&U!zYWR!zY;J!zY0!sM+fI!zY9R!zY2R!zY2R!zYTu!~\6r!z?+!/{`&Ku!z?/u!v-%!z?1!vJ/T!vJ&V!vJWS!vJ;K!vJ0S!vb5!vJ1S!vJ2S!vJ2S!vJTv!}}@!8{5%7!8{5$SKw!vd+9!vd'v!vd/v!sS%!vd-!}{PY!t=&W!t=&x!}{[X!}{+V!}{CZ!}{n[!}{Cy!#@+8!yz'V!yz&X!yzWU!yz;M!yz0!sM+fL!yz9U!yz2U!yz2U!yzTz!}F6x!y`+!0,4&!uq%Y!uqWV!uq;N!uq0V!v15!uq1V!uq2V!uq2V!uqT{!|+/{p!{B$!|+0!{o9!8~I%7!8~I$SK|!vL+=Q1T!$&G%}g04SASK~Q!s%'!sY%6|g04TCSL0Q4kQ!%c2'W!%#\'!61M$2O3QGDQ!sL&aO2SL1O3Q6f!s9%fO!sH$!s5'!4[E/O!vo&WO1O3fNO!4[E$O2O3SL!8KW$O4SL3!':K'!xh0!uB2!xh+Z!xhWW!xh;O!xh0W!y$5!xh1W!xh2W!xh2W!xhSL4QK0!xh'L4!w`%K6O3SL5!xkB!6;b%7!6;b$SL6!vO+>QK}Q!x^2YQ6|Q!xY2X!xY+X!xY0!xN0P!xN=P!vU&X!xN$O!xN0!6lk$!5YE&ef0O1QL3QKHQ!#in&9MQK!'v9&9L!#if19M!#if+}!#if/!#@T&L!sM$LQ!@Rn%<!sj$dO3QK}O3Q;|Q1=QK}Q1=!v^;]!v^&[!tx$!v[+@f0!vZ3[!vZ6Z!vZ+Z!vZ=R!vZ=R!vZ&Z!vZ$Q!vZ-!vW&i3P1bpB013PSL8!#`3%O6!uD;!7@]%7!7@]$SL9!uG+?!w0$!uH1Z!uH6Y!uH+Y!uH=Q!uH=Q!uH&Y!uH$P!x|0:!x|'!zH$!#=<Q\!wJ$!vK%<SL;g04U@p!2'`\!xk$!t#,QEMQ2mf0!$JnG!$JT?;kQ8I!+3#+!$JGE!{X$;mQ;!-k4$!$J::CSL<!vTS]!xY&\!xY,EM!x+$!4{9$[!s5%<SL=g04V]!vob^!t=&]!yp6\!yp+!2S>$L!3\L$L?!tY&\QL>O2SL@Q1aQ52f0Q=0OCSLA!ujS^QK~QL?!zu+91Q!s{$!u^%Bg04X>SLC!uab_!|V,^!ud6]!ud+]!ud%D!|Y/SLE!5#]+]QLD!$}F$2SLFfUQ5R!zFg?QQ8I!'[A+!zFK?SQ?S!zF?SLGOCSLH!w]S!vO$LE!#3L+U!zF%0QLF!s2$<SLIQ!w^d`!#59/_!wa6^!wa+^!wa%J!#5<8V!z^%K!5+R/^QLJ!ws&fVO2SLL!#5U/V!#5U%^O1O3fU!#5U%SLM!xC%!vY%N!vYS!uJ$LK!#6p+LM!vZ+L!s3%<SLO!yc%!6=FD7`O8SLPg04YXSLQ!w7T!>5w+Q!>Xa'p+07aQ2m!w33`!w3+!4];$LRO2SLS!{G+FlQFm!-aa/oO!-C{0;|Q2MQ4kQ2!=l3%Q2m!454'SLT!'[c%012bSL!'aW&FpQFq!-_z/!s}31]QFx!sb$SLVeQ3eQ1@QLSO2SLWg04[1SLX!w1$!u#$YO6!tW/g04\ASLZ!>kiF!v>%O8SL[!u0-!0zH$bg04]JSL\Q6[!}9$nQ3LQ1!sd&O2O4SL]Q2tQ6Y!sH+p,!6'Z&!s>1!$j2-!sC6A!sC?!5vT/!sC3!5vU/!sC3!5vV/!sC3!5tG+hO4Q2yQ6Y!#G90SL^O3SL_!+<y$g04^YSL`!uX&QL^!s>%!#5bG;l!#58D;n!#5,<!3zP'mO2SLaeQLae!tGHIB!tGEIC!tG@QFxQ<bO2SLbeQLbeO7O5QLZQ!yH%<0O3eQLWQ!zD$!$yp7!tm3!'^t[=!+7/2!sdP?e!/460!$e4@HQ8QQ!4:I'O!,&v[SLc!$kx3\Q9Hf3O2Q>7Q1]f2Q@!$kQ4!$k96!$jy%SL!/oc%6!+6i%3jQ3hp+02kp+05S!3,P0OESLe!@fKB!#:/%aQ6|QLSO3O8SLfQ!#6|i!t'&b!#;45a!#7#'a!#IG&SLgQ52QL1!#7+'GGQGH!#7+-60!#7+C52!#7+,h!#7+/!4'r&GJQGK!#7+-!s}41]QGL!#7+%j!#7+'!sy$kQ!#7#$!#AN$l!#7#0!|+&!tR,!#6N%QL\QL]QL_!++O$Q!#3S/!s9%!~2G<]!~2E<_!~2><ae!s&$!#3GGQ!#3GER!#3G@GL!#3G%meQLm!#3G-!+/O$3eQLkQ!vd$!ta%LcQ!{J<lp+05T!{J5n!{JFQLg!#B$&O8SLo!{Hn!{K&c!{K6b!{K+b!#Ql2SLpQ5R!#CY%ZO2SLq!{],ZQG[!{]01!{]ER!{]-r!{]0s!s}']QG^!{]01!{]6_!{]&t!{]+qO2SLu!{]%!ty%v!{\9R!{\2SLw!{_-R!{_5R!{_K?R!zJE?T!zJ>?Ve!s&$!t;GJ[!t;EJ\!{_B_!{_&xeQLx!{_0R!{_%SLyQLuQ!vj$!{bEmp+05U!{b5z!{bHpQ6fQLq!{b%{!{bq!{e&d!{e6c!{e+c!#ZS<[!#8I$|!{t+!#L#/[!#L#%cO1O3fZ!#L#'}O2SL~!|@>2!|@;!{u>!sZ3!{j-~O2SM0!#8I%!tL$M1!{k/LwQLyQM0Q!s=$!x>Enp+05V!x>4M2!x>H|!v]$~!x>$M3g04_gSM4!#tRLi!#_v%g!#_v$M5!#tRZh!#tR'f!#tRBj!#tRmk!#tRAM6!#tR2fJQM4!v6D!7hC%7!7hC$SM7!#c-'K!$Du+!vGX!7h0'7!7h0B7!7h0K!A$&,K!0x0-1KfK!7g@8fK!7aj,!vx0~!vx&!7haASM8!vx'!#f42e!~_6d!~_+dO1O2SM9!~b9\!#f7<\!~_&d!~_$[!~_'M:O2O3SM;Q@o!x<;!6g-%7!6g-$SM<!x<+JQ9MQM;!x=]f!sd$K!tg'<SM!+1T$!#X2@QM;O8SM>!xf9!6gE'SM?Q2VQ!A-K&!w/3k!w/6j!w/+j!w/%@O2SMAO3SMB!#?X'MC!w8,bO2SMDO3SME!w>9b!w>&j!w>$a!w>+FO2SMGO3!A0/6!zl;SMH!zo3JO3SMI!zZ0J!1:m$MJ!1:m$MK!sD3jO2SML!1:j$MM!z~01KfL!$2U,!6j<5SMNO2SMOO2SMPO2SMQO2SMRO2SMSO2SMTf:Q@oQM=QMSg04`A!x~U9!5eM0dQM9!#dn&MUf\O2QM:O2SMV!yP,f!6Ge&M:Q!#cq%C!sn3ef`!#`h&]O2SMW!wn0]!wn&e!wn$\!#o?'Q90QMW!$a`$!}g$!'DE$!t+4df_!t+'\O2SMX!ts&!0b3&CQMYQMYO3SMZeQMZeQ8~QMXf\f[O3fZ!5Xh%CQMV!t$&MU!&br3M9O3SM[O2SM\!se$\QM[!&c@5QM!4up,O3O3O2O3e!t/,!}#,3eO?!wu$>QMRf0!s1$HQMQ!|e,!|R'g04aWSM]Q1}QME!zt%Q5RQMGQ!s;&C!s;-D!s;'B!s;'2QL1!s;%!}2$!s=&2mQMAf!1Wf4tQ6>Q=U!#E4&!,t],!0MlD!#W<@!52\&<uO!2k\1!#XbX;_!0EG1!0R$R!#W~+]QBQf0O2Q@aQ!0QjB!+gM+f7!,d~$]!1To0SM!0ZH2!%F55!&eh196Q?b!&e-%SM_!sE&M_!wM,O!3K\G!2M+-!2M8B!s+0A!sa;SM`!s5/O!4pb`<!46G$_!xhJ!3?kP;`!%DdFEF!3DV$MaQ!3?yH<!0<kA!so&!3B;}!+P%G?d!2s:$Mb!uNJ!3C:B!so&!3BIe?e!,~d0!y9G7!#cD,!%P`[!,],6B!3@$C]Q<Rf2!3=Q'5Q1]Q?gQ!,7L&!/<j%?g!3=z28!s=$C!sO-9!s8&!3=e-8i!0kI,4f5O2SMc!+M^0!#?u6!%Q;:!,^45!s+$i!0Uz%LQ?MQ!5>5%!#@I%Q2Wf6O1f7!,E_$Up+05Y!#4w$=!#PL/!tr%5Q2Wf4!#Bs$d!tw$eSM!#W-&!#sl369O3SMf!#Qp9!#sL;!s]%g!#Qs0!#sD'MAO2SMh!#Qs%!#DI$i!#Z`1!2v$'6Q2Wf!6_,$Mj!,$&$1]QLT!2V6$!xn$b!#;=2!#7;:!487,!&vA1!+#u'!5}~$!&uj6Mk!#7Y1!-;3,M`!3%`0SMl!#6We!-uk'SMm!}bC!#=CEEF!#=C4SMn!#54Y!#4rE!tE+!#4x$o!s-$Q!-vy/!slGL!3+$'M!,%w+SMp!#4mY!tAAP!t60!4J9$Mq!t9+!v'W!x;%!uC,jO3SMr!uxNMr!%Xh'!x#+!#6Ic!#5}73O2SM!44h$pf4Q2T!16N%Mt!2;i+8hQ45!/L3$!#67%8h!#T9$!&Hb$mf7O2SMv!sX&Mc!}|&lO2SM!-O7%1cQMwQ29!3$}&!#6&X!#CB+p,1S!#5^,f3p+034!#5[$9SMx!#4n0!tf%d!#3S'Fx!-7#$eQMhQMiO6O=QM^Q!#5l'GGQGHQ!#5\;!#q|/Q!#5L2j!#mh+!#564Mj!+s\$1]QLh!#5$D!#41,!#3gD!#3:D!~ZE!|sE!|&q<[O3SMy!|&Oy!|&~!|&&MsQMtQMuQ!{;45!|'$z!{;,z!{;dQ!zl;!y?'GL!zl'!yn&!zl3ZQG[!zl2SM{!#h?:!zo4teSM|!#=@&DO2SM}!#py%bO2SM~!{/<!+tC%Lr!{//SN0!{2~!{2~!{2d?9O3SN1!{2NN1!{2~!{2D4yO2SN2!{2+N2!{2~!yB&G_!{2&SN3QM}QM~!{5-!zr2!zS,GO2SN4!#Dm&FO2SN5!zT/N0QN3QN4QN5O6O=i3Q3Ha!zN$3Qi3R3Ha!%>C$Ri3S3Hc!'&v$Si3T2v!s2%Ti3U2w!s2%Ui3V2a!s2%VQ@oQMIQMPQ!1zj,fJ!1zg$N6!1zg3fJ!1zd$N7!1zd$N8!sD3iO2SN9!1za$N:!sD3lO2SN;!1z^$N<!sD3nO2SN=!1z[$N>!sD3qO2SN?!1zX$N@!sD3sO2SNA!1zU$NB!sD3vO2SNC!1zR$ND!sD3!y?$E!1zO-NF!sJ3{O2SNG!1zL$NH!sD270O2SNI!1zI$NJ!sD33O2SNK!1zF$NL!sD36O2SNM!1zC$NN!sA08O2SNO!1z=$NPO2SNQO2SNRO2SNSO2SNTO2SNUO2SNVO2SNWO2SNXO2SNYO2SNZO2SN[O2Q!$Wv$!#f9$g!:$8$1=!t8%f0!xS$!x}$Pp+02eQN6fBQ6eQ6;!%?c$Q6eQ2z!#P1$O6Q@oQN8QN[!s|3g!s|2h!s|/aQN7fBQ6g!s|-g!s|3:QNZ!s|3i!s|2j!s|/]QN9fBQ6i!s|-i!s|3<QNY!s|3l!s|2m!s|/YQN;fBQ6l!s|-l!s|3>QNX!s|3n!s|2o!s|/UQN=fBQ6n!s|-n!s|3@QNW!s|3q!s|2r!s|/QQN?fBQ6q!s|-q!s|3BQNV!s|3s!s|2t!s|/MQNAfBQ6s!s|-s!s|3DQNU!s|3v!s|2w!s|/IQNCfBQ6v!s|-v!s|3FQNT!s|3y!s|1!}^,!t&,EQNEfBQ6y!t&-y!t&3HQNS!t&3{!u$2|!s|/AQNGfBQ6{!s|-{!s|3JQNR!s|270!s|17!tz0=QNIfBQ70!s|,70!s|3LQNQ!s|33!s|24!s|/9QNKfBQ73!s|-3!s|3NQNP!s|36!s|27!s|/5QNMfBQ76!s|-6!s|/!ss28!ss29!ss/4QNOfBQ!1TS$!ss&8!ss-O!+ug9O4QM!/#6$MKQMO!tB22^!tB12g!tB/0QMJfBQ2^!tB,2^!v52MMQMN!s|3j!s|2!~'/1lQMLfBQ2j!s|-j!s|/2qQ2|fDf1g04bef1Q2zQ2zQ6Of0O5O2i3W2Hr!sv$WpB012!ud0SN\!s/%i3X4HAF!&Ml$Xi3Y4HAF!&Mt$Y!s:%!s2/i3Z4HDI!sT%Zi3[4HDI!sT%[!s:%!s2/i3\3Hms!s3$!&0`$vi3]4__rc!s:$]!tl$\i3^4Hinv!s4$^!,^o$n211100001012!s/$0!$q;$vi3_3Hf!uO%_!sSE`2HR!sR$`!sRC!s+$6!sL'0!sL-127000i3a1e!u-$ai3b5Hacc!uQ%bi3c4Hac!uK%ci3d4Hso!&@g$di3e3Hfb!s3$ei3f3Hv!s3%fi3g5Hpin!sk%gi3h4Hs!5R|$3hi3i4Hs!5SB$3ii3j3Hbf!u>$j!'%%$8Q9PO1Q!2Pu+!2Bh&!2?}+!2?k&!2?}+!6@f4!2@[&!2@m+!2A#'!6>~3!6>]+!2Ao'U!sJ4!6<I'!2B_'!2Bq'!2C''!6;64!2Ca&!6:?5!2D?&!2DQ+!69,4!2E/&!2EA+!67k3!67R-6NQ9|Q:wQ:yO4SN]Q!672+N^O3SN_O3SN`O3SNaO3SNbO3SNcO3SNdO3SNeO3SNfO3SNgO3SNhO3SNiO3SNjO3SNkO3SNlO3SNmO3SNnO3SNoO3SNpO3SNqO3SNrO3SNsO3SNtO3SNuO3SNvO3SNwO3SNxO3SNyO3SNzO3SN{O3SN|O3SN}O3SN~Q!5xB1N}!2V[03QN|Q!5X%1N{Q!5N+1NzQ!5LN1Ny!5LN2NxQ!5B81NwQ!58c1NvQ!55$1NuQ!53J1Nt!53J2NsQ!4|_1NrQ!4fO1NqQ!4W-1Np!4W-2No!4W-H>:Q>;Q!4VZ,Q>>Q>CQ>EQ>GQ>IQ>KQ>MQ>NQ>PQ!4S32!&SWQ>bQ!4OaQQ>|!s/'!4H_'r!s/'y!s/3!#kG+!'bP'p!'cP+!'bB&!#ky8!'c3'!3ny,!sX1!4I?;!452f!s+$iQ?KQ!4,}0!s+$!&Ou,!&Nms!2Ug$?OeQ!4's2NnQ!4#51NmQ!3}W1NlQ!3`\1NkQ!3By1Nj!3By2NiQ!3>31NhQ!3<U1Ng!3<U2NfQ!3/p1NeQ!3-81NdQ!3%21Nc!3%22NbQ!2|D1NaQ!2zf1N`Q!2c/1N_!2c/2N^Q!2W~-!#6&+f0Q38Q@eO1!2We2N]O4eQ!2WUhQ!2WP9N~O3O4SO0eQO0Q!2WK$!2W;'N]Q@lO3SO1!2S$5O1O4SO2eQO2Q!23C$!1,Z$!1&u$!,8_$!&D4$!&Cy&!%k92!&B:p6NQ!&B:<O3QJxQ!&;n+O4dQO4Q!&;i3!sN%!&;i0!&9`;Q!&9[%NO1SO5QK3Q!&39$K8QK:Q!%{g$K>O9SO6QO1!$B1%6;Q!%v?3!sF$O4SO7O!%v?%Q!%v:1!tf%!%uv/O7!%uv$Q!%r48!%oJ6!sl'!%oJ6QKNQKLQKOQO6O1SO8!%o@7QKQQKRQO!18o$2{O3SO9Q!%nd3Q!%n_0O6!%=C2!%nE6QKX!tJ&:!%;#'!%n;$QK[!s@&;!%n6IK]Q!u80O9Q!%kSB!ts5!%k97!tk-!%k9%!tc:!%E~D!%jw0O!%jw&O<O4Q!%h[BKd!uW5!%f%A!uW5!%f%7!uW-!%f%%!uW4!tR'fQO8!%c],O9Q!%cFB!tR5!%c+7!tR-!%c+%!tR2!v{FiQ!vg%!%`N;KlQO8!%^&,O9Q!%]n?Kn!u56!%[J7!u5-!%[J%!u53!t@,!%[,>Kp!t@6!%XG7!t@-!%XG%!t@0!vMFr!vM&!%Ul;O9Q!%UO?Ku!t{6!%S'7!t{-!%S'%!t{1!%S'0Kv!s~6!%PE7!s~-!%PE%!s~-!uyFx!uy&!%MjCKz!ta6!%KF4K{!ta/!%Hz%!ta0!sf/!%H`2NO1SO=Q!%F}+O>!%F}JL4QO5!tG$!%DI8!%D//O=Q!%Ba7O>!%Ba/OQO=Q!%Ba%NO!%Ba1O!%Ba'O=O!%Ba<NQ!%Ba+N!%Ba$O=!%Ba'O=Q!%@L$O!%@L3!%@20OQ!%>d1L;QL<QL=QLAQLBQLHQLIQLNQ!%/T&LPQLeQLfQLnQLoQLzQL{QM2QM3Q!$`wCM5!y+%!$^DO!$^&0O!$^&+!$[8,!$Yd4!$YJ0O!$YJ,MTf:Q!#\W&pB!#\;2!s24!#\'/!s24!#\0%!s2$!#\$%p!#[xGp!#[qGp!#[kg!tl$a!s+$!#[,$!#[[$d!s+$!#\+$f!s+$g!s+$h!s+$ip!#Zw'n10213P12401021113a1112!sr%!#zh$!%\9P!@J5%7!@J5;!7+C1!8'7^7!@J5'7<!$chB!@J5m7!@J5Sei3k4Eh!-7u%ki3l2!#__%li3m2!#_]%mi3n3Hw!s?%ni3o3Hw!s@%oi3p4!7Q=&3pi3q4C1!/l$%qi3r4C16!s4%r!s:'s4C1!65?$3si3t4C1!/kl%ti3u3C9!+}N$ui3v4C17!'4G$vi3w3_H!#|h$wi3x3SSW!s3$x!z@7!zf/i3y3_H!#|q$y!sSEz2_H!sR$z!sR?!#f?${2B!tm%{i3|2Cw!s2$|!sd%i3}2Lw!s2$}!spC!uL%!tp%!s+$|!tvC!sF+0!}S=!u8,1!u8<~3Wh!#eL$~i403AM7pB0140i413AM6!s3$1!t;Ci423AM5!sS$2!sSE33AM4!sS$3!sSE43AM3!sS$4!x&D453AM!{@$45!sSE63AM!yf$46!sSE73AM!s3$47!y,D483Q1!tU%8i493Q2!s`%9!wU?!t5%:3Q19!sS$:!sSE;3Q18!sS$;!sSE<2Q!ta%<i4=3Q3!ta%=!wGE>3Q2!t4%>!t4E?3Q2!yX%?!sSE@3Q2!yx%@!sSEA3Q2!yx%A!wtEB3Q2!yx%B!sSEC3Q2!yx%C!sSED3Q2!vf%D!u&EE3Q2!yx%E!sSEF3Q1!vY%F!sSEG2Q!sR%G!u%EH2Q!vW%H!sREI2Q!u#%I!sRC!sF?!{l%J3A01pB214Ji4K3Wao!s3$Ki4L4Wlbs!s4$Li4M3Ww!s3%Mi4N3US8!s3$Ni4O3L5!y7%Oi4P3L6!xB%P!v>EQ3L7!wm%Q!sSER3L8!{u%R!sSES3L8!{u%S!sSET4L18!u'%T!sTEU4L15!u+%U!sTEV4L16!u,%V!sTEW4L16!u-%W!sTEX4L17!w@%X!sTEY4L14!u\%Y!sTEZ3L!}R&Z!sSE[4L2!s4%4[!sTE\4L19!v_%\!sTE]3L1!uZ%]!|#E^2L!v\%^!sRE_4L10!uY%!#}+D4`3L3!u&%!#H@Ci4a3L4!v,%a!sSEb3L4!u'%b!sSEc4L1!#:F%c!sTEd4L1!#;%%d!sTEe4L20!tX%e!sTEf4L1!#9h%f!sTEg4L13!x5%g!sTEh3L9!sS%h!x6?!#4o$i2G!uY%ii4j2G!#5o$j!s^+0!s^83i4k3_H!s_%ki4l3SST!s3$l!yPEm3SPB!sS$m!sSCpB013w!sLHy!sLHz!tmEn3SSS!tm$n!sSEo3RTC!sS$o!w1C!#O+N2!;n{%2!;n{;2!;n{'2!;n{b2!;n{'2!;n{B2!;n{m2!;n{Se!z,'p2A!{F%p!zf?!wh%q2A!#>W$q!sRC!z'20!z'~!z'+r2A!}$%r!sREs2A!s2$4s!z%p!9]:%2!9]:;2!9]:'2!9]:Z!@y>'!9]:'2!9]:'!@y>:!9]:m2!9]:Sei4t3HHIpB214ti4u3Hfl!s3$ui4v3HKF!s3$vi4w3HIN!w]$wi4x4HOU!#5_$x!zYEy5Hstrm!sU$!#TbD4z3H!#66%!yoF{3HHD!sS${!sSE|3HPV!sS$!#TACi4}2HW!sR$}!sRE~2H!#6I$~!sRD503HsppB0150!{FCi512HC!sR$1i524HGR!vd$52i532MF!s2$3!tAE43_H6!sS$!#S}D553_H5!sS$!#S}D563_H4!sS$!#S}C!y>D573_H3!ss$7!sSC!w3$k!syE82Zs!sx$8!sxG!#<q~!#<q0!#[n&57i592MP!s2$9!w6E:2M!z#$5:!tRG!v@-1!ul~!ulL!u:%;3Hsc!u;$!#X8?!{g%<4El!77S$5<i5=3Eh!s3%!#X:D5>3Ew!sS%>!sS=i5?3HS!z4%?i5@3HRZ!s3$@!t/EA2HB!sR$!#Wk'10!u>;B3Hwb!sS$Bi5C3Hse!s3$Ci5D3Hsn!s3$Di5E3Hsh!s3$Ei5F3Hh!~N%Fi5G4Hs31!s4$Gi5H3Hs2!s3$Hi5I3Hs!tc$5Ii5J3Hml!s3$Ji5K3P1!}U%Ki5L3P1!u_%Li5M3P29!s3$Mi5N3HRG!s3$Ni5O4HSPL!s4$Oi5P3HA!#3n$Pi5Q3HDI!s3$Qi5R1T!s1$!CHc$ai5S2m!tn%Si5T4reg!wC%To").
Qed.

End Walk.
End FXG.
