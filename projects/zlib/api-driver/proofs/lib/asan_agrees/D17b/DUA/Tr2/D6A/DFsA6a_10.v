(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 6d8acf33ea8f59b54b1e6e25433b2b2c *)
               
(* pc-inflate            (ASan deflate side, footprint form;          , the fast lz arm): deflate_fast on the dsl ASan
   image, the literal arm in three runs (       's lesson (1)): f + 0x834 -> f + 0x904, _tr_tally_lit's three sym_buf
   bytes (0, 0, c = window[strstart]); f + 0x904 -> f + 0x92c, dyn_ltree[c].Freq++; f + 0x92c -> the loop's flush
   (f + 0x970, sym_next == sym_end) or the loop head (f + 0x150), lookahead-- and strstart++. DeflFast6u_M.flit_st's
   stores; DSlA6a_10's shapes. Kit: DFsA6a_1's (                    ). *)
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
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DFsA6a_10 () := KReplay.lz_vm "#%\FI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DFsA6a_1=DFAST_FRAME6a!t%p:!t%'6a!vB25Logic3and00C9!tAT2E17BitsLib2BR!u&g6Segs6a8s6a_segs!{B>Z!zuI1!xerFdC56Stdlib6ZArith6BinInt1Z3mulC!{ir>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9t;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8]hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Buh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LeB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#V|;:comparison!t2>7!sL%eK!#Wk@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[=<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c8-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#yZ?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!zrg!#|9%03FXG4Walk=!z$%!#jg$S!xE`=!#\p$!zz'!#o/UStoreOk<!tb&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#5?g!~6&A6a4AF!$$Qq4SPLL!sxp6IREGSL!#:,r;!#xD$start!t&xym_next!#yL9x00I!zIU4LibA5ExecF7mstepsF00!zFV8PropExec4mkstK!$4%C1!#YE7!#Z,$!#\@g!$+}%7s6a_rom!~iz5slitF!~a`4cell!w8`getr!tQY9!#z`$Tac6reg!#`u4!#TM22!#?_Y!$2H%6BR!#bo]!#dR&;d!#t/k:dsl_arrays!}hf9TreeM!s0$tree_len!toc9dsl_pendA!sob8d!#IU&!#CNo5dsh_K!szq9dsh_flush!#::q6dka_hiC;!s|a7!#N@%:HIGHMEM_LO!twr!#nI%s_amem!t}k8amem_rng!#<:gRtCellsA9rt_c!s0$!tvdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#Bl2rwin!x^h!vn%E1<shbase!xb%!#Uc75proj1!x/k9!t>&ok!x5j6uar_on!#K,VLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje1!#Ur@7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#6S$!{Mk7A_SHGOT!svpVAR!#6FkSHB!$%J<div!w#g7TrApi6a6ubt_S8!#@8qUBT_!#c%=modulo!#V|^Slow6_1_free6wf_wsz!suolbs!suk5wf_ao!#si59SatDivModCZ_mod!$%1%!$&H&!sWBdiv!sW2!#TdoH!#Td$!szo9amem_bndS!s}g4DS6a=ds6a!#U^+!s}k;!s}$!$R}%!s{k<!tz%ym_buf!uxs!#WT%!}$<9mod_small!$;Kl5wrap8!#RjYBitsModel:!sl$_mod'K!#zQ96Forall02I!#UQX!#S~$8sideco!$_%\!sn+c_denot!#U\b3mkE!$S4;3app!#VecNoVa!$O_Z!sm,2F0!uadF0'K!x'i5!snY!$UU,4expr0:!snj3!snj2!snj1!w-j1K!#iN?5Instr;branch_!sX$2!tHj3!sn`6!#T}$!$@xi!#Bp$Sym6sh0_rd!#aq^3rdnC!xSc2ed!$LWC1!#nQ:?!s<26BvBase=!#pp%e_to_Z!~Jc=symex_read_le!$5qA9and_morph!sOB6eq_iff!$%f8!$7E$fl!sjCmkapp2!sLB3in!$8b68ZifyInst7Inj_Z_Z!$8CD!#7i[!#t^&!w^%!vh$atC3!#P0$7tactics<f_equal_help!$F-<add_0_r!$2IM3!#C|psh_apartS!#=uB1!#=,_9scs!#=-h=!t^%_o!$>2$!stb7pins_okI!#8,h0!#3Hdv!uJd8vb_go!#?Ae8f!soj7rg!so$I!#91f!$Od=div_mo!#R8<=mod_pos_boun!sMBneg!sM25!#3p$PreOmega1Z;div_0_r_!#IR-!sL5mod!sL'!$:qJ!$LK>3Pol!#y&-!$Zm53!$-=E7!~-`7flat_ok!#GH<snd!t0`6sok!t/@fst!#<8J>Riscv!sE+8store_ok!{>c>!#<;$!su'!$#t2!$KG%e!$J]E!#<xB7!$LV%!~1d!}@&!~1W!$%V,6acc_in!ska<rng_acc_litZ!$#{y4FRsd!t&z3FRs!u,}w!u,~w!u,}p!u,~!#C6Y7!{d%F7accs!~T\!sl'8run_accs!#Bfo5dfsCA!~<c;entry!%=>$!u\a<symexF!$\w$!#OX_9sym!%>x%1!#>>`s!uT$!#r/W!sl5!tZa!uK-!#]E`3run!%B-=N00!#t%@5bv_eq!#=a`reg!{}]!vu+_reg!#DWdchanged!sndsr_pi!$39Z!uJ&5sr_i!#@Sainv!vyc4s_pc!sh`9mem!#N;^!v-+_log!#WdRZ_to_le_!$Hd$!{3@4BvWf!#uAp>DI_st!#kH+!$|Prse!t'-!u0p8!u0%pb!u&s?set!${`/!%6`pse!w+t>ds!u#0!w-f!$27,9AF!$PB]!%@K%D!%A5$_!{T1!||Y!#\M$;!$XB,!so`A!$Y3-later!$|m9x!%#fr7DI_eqst!#aM8!#^_%2!uS`@cell!$m1-!$eI;tra!#8^a6s!%>~]!#::+:!$J=$_sub".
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

(*             (C5 relabel): r2's image-shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals);
   lia cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
(*            's                 (    , proof only; applied here by            ): keep only the Z-arithmetic facts
   before a whole-context Z.div_mod_to_equations (           's Ltac profile: 72 percent of InitBlk6a's run-320 sentence
   was that tactic generalizing every division in the context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
  shadow_num;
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

(*             speed (C5             ,    ): the computed frame-offset branch before the two lia same-cell branches (each frame store paid two failing full-context lia before it) *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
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
  ltac2:(KReplay.run1z (kr_t_DFsA6a_10 ()) [] "#'`6p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007gS1Af4f3f2O<g009?S1Bg009ZS1Cg00:[S1Dg00;oS1E!uR5<MS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=2S1M!vP:Q1@O6S1N!vu1g00>CS1Og00>`S1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@?S1S!wiFQ1@Q1Af5f4g00APS1Tf3!xR$BjS1U!s2&DBS1V!s2&EZS1Wf3O1O?!t8%G2S1XQ!y;$GLS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HfS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JCS1[g00J_S1\!u,&AO2S1]f3O2Q!sB$K<S1^!u<$KYS1_g00L9S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00LYS1af8g00M[S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00N_!uEC5flushp,2ra!uR-p,2HHO<g00P6!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QOS1cQ1Df@g00RRS1dp,1pO!#5}$!#4k$SZS1eg00T9S1f!s8$TXS1g!vA$Tf?O1!ua$UjS1h!s:/O7!w&$!t'+W<S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XBS1l!t#'jQ!se,V!se1V!se-g00YHS1m!sj'ZSS1n!sj%!vm&1SQ1W!sX$6!sV%[YS1o!sV$!sH$!sD'4!sD%\bS1p!sA23!sA%^>S1q!x#MAf@!sg'<g00_SS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`eS1sf[O1Q1B!sn%!s3&g00b<S1tg00cCS1u!tyBWfZO1O8f\f[O!#Lw%dUS1vf[Q!#\}'@O2S1wQ1@O3Q19g00eYS1xQ1XQ1;!u4%f0O1g00f2S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fTS1}g00gbS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i;S21!s`+O2O1S22g00jVS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l3S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lQ!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00mlS2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nIS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00neS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1102S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/18S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012=S2{!$AW3!$G;<!#9F4!#9C14O1S2|!#996S2}O6!uM1Q1R!tz&g!tz&e!tz%dO3S2~p+01f!$BuN2}!$J+62Q2RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r5$!#Bc$Y!sH+!$>[8!sE+!$>^5!sB+!$>a0S35O2g012X!#?vS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0142S36!#AB2f!vH$2S37O1S38!#;+&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014WS3@Q1jQ2NO2S3AQ!#?B%jO2S3!#E>'NO2!s?&2OO2!#^M$S3C!s/'D!tF'!s\$Eg015?S3Fg015[S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016?S3Jg016Yg017?!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017`S3Mg018@S3NO1Q1>Q3NO1g018lS3O!sK%9JS3PQ1=f!xZ$Q!t8$9hS3RQ1=O1O4S3Sg01:FS3T!s8$g01:dS3Ug01;HS3V!s;'<3S3Wg01<RS3XQ3Xg01=2S3Yg01=RS3ZQ!sQ&Q3WQ!sG$Q!sB$>6S3[!tX%>aS3\!s1%?DS3]!u>$3O2S3^g01?gS3_Q1=Q3!tw$`O3S3ag01@JS3bQ!sT&!#E$%2S3cO4g01A1S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AQ!ss,YO2S3hg01B3f0f2Q!wo$BeS3ig01CES3jO2Q1XQ!s6%ef0f!w~$jO3dg01DQ!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E5&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7n$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E0S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Ns$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<J%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$89$Q2~!$H6D!#8A&!$H9+!s8+!$?_,!sq$!$@B8!sg4!s8,O7S3u!sj1!$9q8!sj4V!sj0v!sj$m!sj'!$4h5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q3,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01ESS42!#>D]Q1fQ1kg01FjS43g01GUS44!s<%O2Q3Bg01GmS45g01HRS46Q1=Q44Q1_Q2Ug01I1S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01ISS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$Ve&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[D$2|O1S4DO2S4EQ45Q!w;1Q47!vz&49Q4CQ4D!w'&!sX%F!w'~!w'+4<Q!vs+!tE%G!vsC4E!vsQO@g01J:S4Hg01KAS4Ig01K!#7g$=O2S4JQ1fg01L=Q2}!{[%2sp!{`1O6S4Kg01MPS4L!s`%Q29Q29O4S4MO4S4NQ4IQ4JQ1kQ4KQ4MO4!|d$N0S4OQ1Dp!#J-$!#6%Fg!#6%3!s8$p!#H//UQ!#G}4g!#G}%4PO1S4Q!#GR+!s7%RO2S4S!#H$/fO2S4TO1S4U!sT-T!sl%V!|e~!uw'O2S4WQ3bQ4W!xeC1[!vT,!sc'!xwCS4X!xz/S4YQ4QQ4SQ4UQ!uV=p-0Q!#?I6PQ1=f!u%$Z!#?<Ag01O?S4[!#?XSQ4:!{v$^!v+&g01OcS4\!sX7f3O6S4]!#G#J4:Q3b!t$,S4^!#@+Bi2>4__p!#EO$>!v4&1B!#M?$f0!#EA+29!v5%_!#?s3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#iZ&7O1S4`O2S4aQ!#O:'4`!#O:+JQ1j!s7$S4b!#OE'4c!s/'d!#N`%!#O0$4`!#O0+!#O&%4e!#O&/!sk,!#O&%4fQ3LQ4cf4Q3KO1S4g!y],1!#Nn%PGS4hQ3Ng01PgS4ig01QSS4j!sD%R<S4k!sR$kO2S4lQ!s?$Q!s:&!$h?%2S4m!s9'!}q$nO3S4oO3S4pg01ReS4qO2!zw'O3S4r!#GG2!s+%mf2!}k'O4f!}w+O4S4s!#GWB!{<:!zb:5O6S4t!~pB!#H/%g01SQS4u!uo$<!#H2&4O2S4vO3S4wO3Q3bg01T4S4x!sL&11Q2M!uc%y!{A&O7S4z!{{,!#InTQ3cg01TWS4{Q4w!#4G&!#PuH!#JK&!u=&WQ3cO3O3S4|Q3bQ!u,,8O3S4}!}C+~O8!#JKH!#JC$!}I1!s%%Bf3!#JQ&!#n`$f!#yg$!#mj%5!#ws%f!$6:%f3O2S51O!s['!s=%!#6X$f!$sF$!{N0!#K+7!~C,V!#]++!#:l-21!#:l$!~_'PfqO6!~a%i2?!#P\$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PP&!|%/!|5:!|2Z!yPAe!#Pg,5O2S52!z8'!|j:4O6S53!zX/!{QW\Q1=Q52Q3`!|m$!#8p+!s}+4^!z[P>S54!zX-!#76$}f1!#W0$!#WA%2!#[0$55!#9:,2!z+B>S56f0Q2P!#W['mfUp+01bO!#WG$!#9LGS57!yFB4aQ4dQ4eQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$2|O2S58Q3bQ!#5i,!y;aoQ3bQ58!#5aP!s[$!#5:'!#57VS59!#5:6f!#5'&Q3s!#4l&!#4}$:!#4bKS5;!$'K%}!ye$O2S5<!#Y%4oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5=!z;B1=!s%34hQ3NQ4i!#>Q/4?O2S5>!s:1>O2S5?!s:'lQ4mO3S5@O3S5AO3S5BQ4qO2!sw3!sl3=O2S5CQ4nO3S5DO3Q!#?;15EO3!#6@8PQ1=f4O2S5Ff2!s5&5O2S5G!#6=$!sL%!{m%f3!s\06O2S5Hf6!|4/S5IO4S5J!#H;DU>S5K!{=V!#=C$!#g@$!|J%SO2S5LQ3eO3S5M!s-$!#G]05N!#>?P!#@V'GO2S5OO3S5PO3S5Q!|`$M!#@A+5R!#@AaQ4{Q5P!}Y4U!v6\pQ4vO3S5S!ty$L!ux+T!#9gfL!#9g+!#dj'5U!t$+!x=W!#BA$!su+!sSA!uL%!xF-V!#4Q$S5W!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i4,!s%'g01UbS5X!#4s$Q1\f5!#j5$5Y!#l%$0!#fr'!#CZ&4O2O2Q5Y!#CZ$Z!#CZ1!||$[!#CZ'4!s7%\f7O2S5]!#<j%8!#<j%^!sD%_Q!tO'f4!#D2-5O2O2f6!tP+6!sl%`!~@%a!#6e3!#6qBA!s+$B!s+$C!#hm'!#Dc'!#he%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cpc4=!#`:&fQ4=!#Px'!$;x%!$:W$5bO2S5c!#__9fQ29Q48Q4=Q5b!#__%!sX%d!#__~!#__':!#__+!tE%e!|F+!#Yx95c!#cTW4=Q!#bt&5b!#`s$5f!v39!v&%5d!#bl%!#ba~!#ba+5eQ4;Q!#bVD5f!#bVRQ4HQ!#aO'4=!#aO+Q!#aJ-!#oZ<g!#oZ3!#a@5Q!#LlF!#e{c3bQ!#ieD1[!u;$j!#`#D!vH/S5g!#_|]!#_rC!#Gs;^Q!#^{/!#^ND!#Ej&h!#^I+!#L#$!#^I&!#^?6S5if0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V<S5!s1'e!sT$jO2S5kQ4mO3Q4nO3!#D+5l!wA,!#[rDz!#@be4v!#K=P!#B_4!#Yx$5m!#KV/S5n!#Yjc!#YJ+f3!#Y?,51!#Y3MS5of0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q57Q!#KKd!#JR'!yV$Q5kQ5?O3Q5@!yI,5EO3S5p!yD+!#I>CQ!#G$hO!xN+q!suC!#FHD!#Eha!z1%!#Eh+!#E;+r!z:VA!#E'$!#D{:Q!#D<+f5O3Q5]Q!#Cb05[!#CV%!#CCbS5s!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5t!#C4B>Q1Q!$#r&!sX$u!#C4~!#C46!tE%v!#@=Ct!#C4X>!#C4'1Q!#C4%w!#C49!v&$5u!#C4~!#C44v!#C4Iw!#C4`>!#C49!$2|<g!$2|3!#C45MQ!#@|HQ5hQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$Lz+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Gf4!#o0;5I!wsE!#;79!#^?T52O3!#[1$!#^-,!#>%f2!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5xO2S5y!#;%B@Q5x!#W7&!sX$z!#W7~!#W77!tE${!#82Cy!#;%X@!#W7+x!#;%%|!#;%9!v&$5z!#;%~!#;%4{!#;%I|!#;%`@!$9`/WN!#;'+!$F=9g!$\w$!#:l+I!$Fq$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l]!#5}I!$DU%gO2O3S5}!#;0;!yH@}!#vi1!#WoF!#Wl'f1!#h2'2gO2S5~!#v]&!$P=%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tK/g01X_S60O2S61!tO$eQ57!#Yl$!zH$!s7$!$RH%!s7$Q3<O2S6!t|%e!#<@M!#R?'5A!#u|8?Q!#uc5O3S63!#A[B!#<}$F!#<}-S64O4S65f1Q!$VcF!#u3h3!vf$6!#u3$67!#u34!y{G67!#=Yi!tm%cQ3pO3S68!t&$6!#=g2!#sg\66!#sg+c!#>f3!#TzV}!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$69!s-&:!#s0&5~Q69!}r'5:f4!$0@'5!$`l$3O2!#Uj+3!~8$!sK'5\!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#9W$!t^%62!%$H,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6;O2S6<!#AgBBQ6;!#Ag%!sX%=!#Ag~!#Ag6!tE%>!#>pB6<!#AgXB!#Ag'6;!#Ag$6?!#Ag9!v&$6=!#Ag~!#Ag36>!#AgH6?!#Ag`B!#Ag/YgQ1}Q20Q1}!$at%!$w]$i!$w]%!#Ad&O3!%-L-!$Tg6f0O2S6@!#V:$!s3%AO7i2E1!$rc$Eg01ZE!%>g'!#B3&1S6B!tK+!tH%!t7=6@Q6AO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$CO7!#Xd+i!s^A6Cp!$x/'f0!$Vv5h!$Vv%6DO1S6EQ!$VH'6D!s>%F!$Vs/gO2S6GO1S6H!sQ-G!sQ%IQ!$Ta0Q6EQ6FQ6HQ6I!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY53!#;cAo!|9$!#E754~!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$mt/!#DzT!xiH4Q!$DC2nfVp+01c!$DCN!xnYQ59Q5;f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Gf5!#Fj-J!$F2F!#\]Zo!#\G:5W!#[QZ!v+3!#BX-4!#BP%K!$6_'S6LQ1[Q3rQ6K!{f-3f4O2S6Mf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6N!sZ+^f5f6O2S6O!#ByR!#qf$!$wl6lO2O1S6Pp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6B!#9H$o!#;T+!%43&f!#;T$eO3S6Q!t>$!#:h,4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6RO2S6S!#C`BAQ6R!#C`&!sX$T!#C`~!#C`7!tE$U!#@iCS!#C`XA!#C`+R!#C`%V!#C`9!v&$6T!#C`~!#C`4U!#C`IV!#C``A!#rL8!%KN+!#@f24R!v>$I!$/d$Za!%}T$1[A!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2CQ4p!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6J!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!%1[,5O1O2O3S6WO3S6XQ!$YQm!$qM%!$Q4$LO2S6Y!t#&S6Z!#Z@h6YO3Q4{Q6!$vb&S6[!#De/!#q'a>!z#61Bf5!#;H%0Q6M!$hU'!#Ih$!&em$X!y,$MQ6O!$6:$6N!$636!$-RH>f0Q2kQ27Q!%ux'!#x6%1Q!%_33!s>%!%b\$!}G+<f]faO9!}K-!#xU~!#xU-!}Q8!$Z'%@O2S6\Q5B!}\'!sM26\!#c]8!}zD!$Ym$7O2f8!}L-4!~%H!sh/8!sh2!s2/!#D~,8Q5H!~=I!#DvY!}L%!#z?M!|lE!|4-!$Uk$!#z9`i2H4__x!#Tq$Hi2I4__x8!s4$!y+=5XQ!#Eu$!|W$5`O2!#E|,29!$TM$!%k&%f3!&iM$^f8f9O2!|c&O!&ib&5^!$8K$!#F8&5!#F8-6O2O2!&j4,7!xG$5!#F2;!$8~O!s+$H!s+$If0!}[21mO1O1!#bf1!%iu3m!}h66fYf]p!#c/+=!}r-!#Fp=Q1pQ!#FA43!#FA-zQ3{Q2{Q1sQ2~O!&:l+!s4$S6!%fi$!&2\>!%<h$!%<,+8!%<t$O3S6^!sc$vQ2~Q3lQ2}O3S6_!&0'1!#\x9f1O4!&0@5S6`O2S6aO2S6bO2g01\[g01]m!sb$Q2~fxg01_@p!#Ze&g!#@R'dg01`K!t2&!tS$BQ1[!t;$g01aTS6cQ18!#M<$d!#E>%dQ62!yD$nf1!#TRG!#5<=5C!$K\,!$K6,!#qs44o!#qs7e!#5?1!#qI$!#4T-m!#qn0f!s5/O!$wpw!$q2$!#n$I3cQ4;!#=B%58Q66O3S6g!#?Bh6gQ!$ww7!#?4WaQ!$ra7!v?;g!umM3fQ3eO3!uj+S6h!#p}e!{0$f!$TG$2Uf1Q5:!#TL$iQ1[Q6Mf1O2S6jQ1[Q55!#UB$k!$U%%69f4!s\%4Q6!s\&l!#pdN!#T^/m!#[O%1nQ!|\%8!&v6%!#T]$!~@$c!#pt/!#LmB2i2J2Hx!uk$J!s+$0!#O1G!#^k5lfTp+01a!$|0O6m!t=B!#^nU1n!vE'ofW!v1%!$vh`6nO8O5Q2{Q6]Q6bg01b>!#7l%4hQ4JQ!%Bg&p!%h|$!tY-d!#YX$oO4Q3MQ4JO1S6pO3S6qp!#6P%p+01Xftg01cXQ!s=&p!#6X3df!sB'O2Q6mQ6ng01f2!t?%6oQ6p!s1+!%WcI!$-]>!|}@^!#~g1!|g?!v5$[f0f0O2!{J%!%[3%O1!wX-!#QiB!%Z,L!#j[>!#aqD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#VD$g@S6r!ys6fQ3<O4Q6pO3f0O2g01hHQ2}!#^Y-!%JO3p,2HL!#<NB!#N62!#;T3!s+0!#So%4Q6f!#IT@!sO,4!#J10!#I3[!%4~W!$-r$1O2S6s!#<?Y6s!#Ts+30!#Ts&t!#9`'g01ia!sr7O5!#<ibt!#<ir6s!sr3!w3:6h!#XZ:6O6!$-HZ!s+$!#U?35XQ6ig01jES6uO2Q6jQ6k!s<$lf7!#TxS>f0Q5X!#EY%,1Sf7!#<s$7!&2V%g01jbS6vO!#t<$!sQ'!$xn+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&0:&!sH-d!sj2n!sH361!sj2!#L&'!sk,l!sI$6uO2!s$/Q!#lN%f7!#>i$6p!#lHQQ!#493!#K5%4!#4P2,1SQ6v!s>4!&5A/!sC5i!sC?!$Xs&2_!sC5!&3z-!s`5!&3\&60!s`6!&2t-!#6N$!s$1f1O2eQ6rg01kf!%Z'>!sO$O:!#Aw-O8Q2{Q6^Q6aQ19Q1xQ6r!#OGIgO1O8Q6dO2O1g01m!$[9+ip+01j!#O++f1frf1f0O2O6!#CD/6^e!tM$_Q6`g01n!s~%!wx%!%~D1flO6!#P=$g01ob!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4ep+01[!s3$!&'vN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b`$hi2i3Ha!sy%ii2j3HS!%{z$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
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
        (*             speed (C5             ,    ): a frame store (its address mentions sp) tries the frame lemma
           first; any other store the GDo lemma first; the 11-15 first alternative stays as the last fallback *)
        first [ lazymatch a with context [sp] => idtac end; pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
              | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(*             speed (C5             ,    ): af_fwd_rec in two sentences. wlen counts a memory's stores, peel drops the k
   outer ones, af_fwd_from continues from the AF fact of an inner memory (the same step as af_fwd_rec's, guarded) *)
(* Datatypes.S / Datatypes.O: the Section variable S : Z shadows the nat constructor *)
Local Ltac wlen M := lazymatch M with wbytes ?M1 _ _ => let n := wlen M1 in constr:(Datatypes.S n) | _ => constr:(Datatypes.O) end.
Local Ltac peel M k := lazymatch k with Datatypes.O => constr:(M) | Datatypes.S ?k' => lazymatch M with wbytes ?M1 _ _ => peel M1 k' end end.
Local Ltac af_fwd_from M :=
  lazymatch goal with
  | _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac
  | _ =>
      lazymatch M with
      | wbytes ?M1 (zw ?a) ?bs =>
          af_fwd_from M1;
          lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
            let H2 := fresh "HAF" in
            first [ lazymatch a with context [sp] => idtac end;
                    pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
                  | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
                  | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
            clear H1
          end
      end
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

(* the tally's first six stores (DeflFast6u_M.flit_st's X1 .. X6) *)
Definition slitF (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))).

(* IREGSL as pins: S = var 32, SP = var 33 *)
Definition LPINSL : list (Z * expr) :=
  [(1, EAdd (EVar 32%nat) (ELit 128)); (5, EAdd (EVar 32%nat) (ELit 80)); (7, EAdd (EVar 32%nat) (ELit 144));
   (17, EAdd (EVar 32%nat) (ELit 5888)); (24, EAdd (EVar 32%nat) (ELit 180)); (22, EAdd (EVar 32%nat) (ELit 5900));
   (9, EAdd (EVar 32%nat) (ELit 152)); (23, EAdd (EVar 32%nat) (ELit 96)); (26, EVar 32%nat);
   (25, EAdd (EVar 32%nat) (ELit 172)); (27, ELit 2147450880); (28, EAdd (EVar 32%nat) (ELit 140));
   (30, EAdd (EVar 32%nat) (ELit 88)); (2, EVar 33%nat);
   (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3); (19, EShr (EAdd (EVar 32%nat) (ELit 172)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 160)) 3)].

(* vars: 35 W, 36 strstart, 37 PB, 38 lit_bufsize, 40 sym_next, 41 c = window[strstart]. Fresh addresses only: the
   sym_next reloads are served by the stores, the sym_buf reloads by the first read *)
Definition LITARDL : list (option expr) :=
  [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
   RVal (EVar 41%nat); RVal (ELit 0); RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EVar 40%nat);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].

(** * f + 0x834 -> f + 0x904: the tally's three sym_buf bytes *)
Lemma litA_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> IREGSL regs ->
  0 <= ds_strstart X < 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * ds_lit_bufsize X ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x834)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_fast + 0x904)) : word) M s6a_rom)
    /\ DI m1 M (slitF X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ IREGSL R /\ getr R 11 = zw (arr_get (ds_window X) (ds_strstart X))
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_DFsA6a_10 ()) [] "#H8Kp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4p'5g020jg000SS10g00<MS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&!sX$@O1S1AO1S1BpB1!t<$CQ1Cg002]S1Dg005;S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1Fg007gS1Gf2f1f0O<g021VS1H!s]:Q1FQ1Gf2O8g022jS1I!sO%5flush!sI$f3O4g024<S1J!sC%2spf6O3g009?S1Kg00JCS1Lg00l3S1Mg025PS1Nf4O1O2g00nIS1OQ!s7%g00>CS1Pg00;oS1Q!vh/Rg00GLS!t1$dsO1O2S1TO2O2Q1LQ!s~$6lS1Uf5O1!s:$g00K<S1VQ1Uf6O1Q1QQ11!st+WO2Q1PQ1Wg00>`S1Xf6O1O2!t`$4=S1YQ1K!t#%f0O2S1ZQ1Of0Q!t@'!sB&g00UjS1[Q1Yg00APS1\f9O1f1O3S1]O2Q1OQ1]Q!u?&2Q!xi%^O1S1_O1S1`O2O2!xJ%i201jpB1120f7Q!xDH!we&:f9f8O<Q!w2$9ZS1ag00:[S1b!tG-!s%+1!s+1!s//!s5+2!vH/cO1S1dO1S1eO1!s$,S1f!s,%g!s</!s9%h!tG:1Q!sT7i!tu=!s/%f!sZ3!s^%jg00=2S1k!v==O6S1l!vb1!xd$X!yZ&!tH$!}Y$mO2S1nf:f9O;!vh%@?S1o!wLM;f:Q!xl%g00BjS1p!s2&DBS1q!s2&EZS1rf9O1O?!t3%G2S1sQ1YQ1Sf9O1Q!{D,3!y{$s!yp%HfS1t!sG%t!sG-!s`%X!s?%!uJ'O3O2!{/%28HS1uQ1>!s%$uQ1C!s%$Kg028bS1vQ1bp,3RNGg029jS1wp,2fxf?g02:kS1xQ1<!wa-!y@51!s;=!vr$yO1S1zO1S1{!wz'|!x97!sA%}g02;NS1~O3S20f=g02;jS21O5Q!th'1Q!tc9!yw/!s2+!t9=22Q!t4%3f0Q21O5S24O4!w6$!},N>f0g02==S25f<O1!}7$Q!#6IB0O8S26!sP$Yg01HRS27!s1$2>ZS28Q1bf@!#7C%5!#4r$J_S29!si&!|552Q14O1S2:O1S2;O1S2<O1S2=O1S2>!uc%?O2S2@f3O2S2AQ1LQ1Vf4g00KYS2Bf3O1O2!t,$O2S2CQ!tR%6f5f4f3O5!#4J$!#9t%2D!#4Y&11vpB1121i221w!s1$2i231a!s1$!zy%!#8],1O3S2E!{7'=g02?\S2F!x>&5!#7A&!u@$GO1!wd&HO2S2Ig00M[S2JQ1[!{T$\f<O1Q1N!w:$3!{n%6Q15O1S2KQ1sg01BeS2Lg02@]S2Mf0g01PGS2NQ2K!t>,2:!t6&Q!s?%2HQ!sH21dO1S2O!sK/!t|0cO1S2P!sl&g017`S2QQ2K!te$!s$$S2R!}=$AdS2SO3S2T!uv%Q2Ff3f1O2S2UQ2FfAf1O2O3!v{'41r!ve$4!}~%!s$%i251MpB0125O2i261R!s3$6O2f0Q1aQ1bQ1hQ1iQ1jQ!#5I4nf<f;O;!wH$!#5&M>f=!w7+p!s,%q!s,%r!wE$?!#4R'Q1S!s?%!#4n5Q1t!sB%!#4i6<!#4i6!tvS?f>Q1\f=!tv%!s,$q!s,%rf=!tv4=!tv>=!tv;=!tv5Q!#6Z6Q!#6U,!#4f'CQ20fAQ21O5Q!#3qVBf0Q25f@!#3l&!#3H&Q27!s+$!}j$D!#3>'!}^'!}Y%!}T%!}O,!}?-Q2IQ!|h/@!|h%@!|h+2KQ!zs,!zj$E!zj/!ze5!z`'!z[/!x7NAf@Q1\f?!x7%!s,$q!s,%rf?!x74@!x7>@!x7;@!x77!s{-A!s{>A!s{;A!s{3!y2MGQ20fE!y2]F!y2%D!y2@H!y2eD!y2%D!y2>I!y2U!w<'C!w<>D!w<;D!w<5!s]-E!s];E!s]1!wqMKQ20fI!wq]J!wq%H!wq@L!wqeH!wq%H!wq>M!wq[tfG!vv;H!vv1g02BD!#:6CJfIf=!#L'%2CIS2V!sY/f!#?'%1pfIO8!sK%DTS2WQ1b!sB%fI!wN$g02E^S2XfIO1!s5%G5S2Y!sM'p!sM+0b<S2Z!tY+fJ!z'$g00dUS2[!sz%g02H>S2\!zF%2[fJg00neS2]p,1pO1Q1nO3!#Tc$eYS2^!uy$B!sw&0O1g00f2S2_Q1AO1S2`O3O1S2aQ!sP'fLf1O1Q!s?%!#>4&71x!wN$7!wN/!{9%!v22K!v2+J!v2$Q!v,%!s=$fJ!zU%2XfJ!v$$Q!u{%K!sV&!sC%!uv-K!u[+!sf$Q!ul-KQ!ug3Q!u;/M!u;4!u65!|jMPQ20fN!|j]O!|j%M!|j@Q!|jeM!|j%M!|j>R!#Ca$b!|mP!xR2M!xR+L!xR/N!xR$M!xR+M!xR/N!sV$M!xR5N!xA+N!xR3N!xRAP!xRH!tl'O!tl$N!tl+N!tl/O!tl$N!tl5O!t[+O!tl3O!tlAQ!tlD!z>MTQ20fR!z>]S!z>%Q!z>@U!z>eQ!z>%Q!z>>V!#8&S!x,%Q!x,$P!x,+Q!x,/R!x,$Q!x,5R!wt+R!x,3R!x,AT!x,F!tW$R!tW/!{|%R!tW5S!tF+S!tW3S!tWAU!tWB!y\MXQ20fV!y\]W!y\%U!y\@Y!y\eU!y\%U!y\>Z!y\UXfT!wp/V!wp$U!wp5V!w_+V!wp3V!wpAX!wpD!tK'W!tK$V!tK5W!t:+W!tK3W!tKAY!tK@!y;M\Q20fZ!y;][!y;%Y!y;@]!y;eY!y;%Y!y;>^!y;U!wd$Y!wd$X!wd5Z!wS+Z!wd3Z!wdA\!wdB!t61[!s}+[!t63[!t6A]!t6>!xrM`Q20f^!xr]_!xr%]!xr@a!xre]!xr%]!xr>b!xrU!wO-]!w>+^!wO3^!wOA`!wO@!sh$_!sy3_!syAa!sy<!xHMdQ20fb!xH]c!xH%a!xH@e!xHea!xH%a!xH>f!xHU[fa!w:3b!w:Ad!w:>!sf$c!sfAe!sf:!wxMhQ20ff!wx]g!wx%e!wx@i!wxee!wx%e!wx>j!wxWe!w#Ah!w#:fV!#`iOhfgQ1\ffO1Q1p!s,%q!s,%rff!#ug+QOS2cQ1bfhg00RRS2d!ti'QQ13O1g00SZS2eg00T9S2f!s8$TXS2g!vD&g!#~=$[!s5/O7!vy$!s~+W<S2h!s~'RQ2e!s%$!#zn$2iQ!sr&p!sr1p!sr9XBS2j!sr-!se+q!se1q!se-g00YHS2k!sj'ZSS2l!sj%!v[&1SQ1r!sX$6!sV%[YS2m!sV$!sH$!sD'4!sD%\bS2n!sA23!sA%^>S2!wmNifh!sg'<g00_SS2!sK%!vk&!u~&!uF&!sQ'5!y|/!}0MmQ20fk!}0]l!}0%j!}0@n!}0ej!}0%j!}0>o!}0U!yY$jQ!{H3!zJ'!y^'\fi!{91i!zE3kQ!{40!{#-j!{#1j!s`6!zz:!s`0q!s`0k!s`&!zp7j!zp&Q!zk%k!zP+j!zk&Q2n!s<2!wC%!zaNlfk!sb'<Q!z\-!wl$!u[$!u$&!sL'!z\2!us'l!vU<k!vU1k!vU3l!vU<!s`0q!s`0k!s`&!vU7k!vU1l!v?+k!vU-!s<1!vUTmfl!sb'!vU0k!vU%!s,$!u$$!sL'5!~1WqQ20fo!~1]p!~1%n!~1@r!~1en!~1%n!~1>s!~1Zn!yn<m!yn1m!yn3o!yn<n!yn1n!yn3o!yn9n!yn1o!yX+n!yn-!s<1!ynTpfo!sb'!yn0!w$$p!s,%!u$$!sL'5!}C7p!uq<o!uq1o!uq3p!uq9o!uq1p!u[+o!uq-!s<1!uqTqf!sb+!uq0o!uq%!s,$!u$$!sL'5!|_UuQ20fs!|_]t!|_%r!|_@v!|_er!|_%r!|_>w!|_Zr!y2<q!y21q!y23s!y29r!y21s!xt+r!y2-!s<1!y2Ttfs!sb'!y20!vF$p!s,%q!s,%!sL%5!{{0!u5$t!u59s!u51t!tw+s!u5-!s<1!u5Tuft!sb'!u50s!u5%!s,$q!s,%!sL%5!{?SyQ20fw!{?]x!{?%v!{?@z!{?ev!{?%v!{?>{!{?U!xN$v!xN9u!xN1w!x8+v!xN-!s<1!xNTxfw!sb'!xN0!ud$p!s,%q!s,%!sL%5!z[-!te$x!tO+w!te-!s<1!teTyfx!sb'!te0w!te%!s,$q!s,%!sL%5!z3Q}Q20f{!z3]|!z3%z!z3@~!z3ez!z3%z!z3=p+01@!z6U!x%$z!wk+y!x%-{!s<+z!x%W|f{!sb'!x%0!uA$p!s,%q!s,%!sL%5!yf+nf|!tJ+{!tJW}f|!sb'!tJ0{!tJ%!s,$q!s,%!sL%5!yKNp+01BQ20!w8$!yQ\p+01A!yT%~!yT?p+01C!yWe~!yW%~!yWAD!yWUnf~!wr+}!wrV!u~$!vi%1r!v%&!wx-!u-$p!s,%q!s,%!sL%5!yB&!t8QB!t=$Q1r!t@$!t;2!s:&Q1p!s0+q!s0+!sX+5!y?PF!y?&D!y?`E!y?$!xy$!yBCG!yBd!t5&Q1N!t?'!yH>H!yHU!wxQD!tS$!wF&B!ut&g00`eS2!wd$DO1Q1K!sz&!s6+Q2Zg00cCS2r!t1@!t#&CO1O8!w0$!si%!vA%[!x$&!$S6&FO2S2sQ1F!#dD3p+01F!#sx@!y~1D!y~+D!y~+D!y~+D!y~TJ!y~&H!y~`I!y~+G!y~CK!y~hG!y~+G!y~AL!y~Q!sN%f0Q!y:%F!y:2G!y:'Q!y5IF!y5'H!sd%!y5-GQ!y$=I!#yzB!t`,H!t`RG!t`'I!sd%!t`-H!t`>J!#u{>!z`1H!z`+H!z`+H!z`+H!z`TN!z`&L!z``M!z`+K!z`CO!z`hK!z`+K!z`AP!z`Y!xq,J!xqRJ!xq'L!tl%!xq-K!xq>M!#{nB!tNKK!tN'!u4$L!tN/L!tN>N!#x/<!z?1L!z?+L!z?+L!z?+L!z?TR!z?&P!z?`Q!z?+O!z?CS!z?hO!z?+O!z?AT!#5yZ!x_KM!x_'O!x6$!x_/O!x_>Q!#}hA!wZ&!sf<R!#}h:!yE1P!yE+P!yE+P!yE+P!yETV!yE&T!yE`U!yE+S!yECW!yEhS!yE+S!yEAX!yE[!ww$R!ww>U!wwIS!ww+S!ww+S!ww+SO1O5g00lQ!w6C!$~|'ra!wC/,2HH!w7%1!$|L$F!sD$O2Q1L!s0$g00mlS2tQ1R!$kJ&!s%/3!#~=$uO1S2vO1S2wO1S2xO1S2yO2S2zO2S2{O2S2|!t3-Mp,1SO2S2}!$p%$p,1S!$pw3!${z02GO1S2~O1S30!$sb331O2S32Q!t=$33O2S34!t='OQ1M!#x}'!uN$Q1V!#y6,TO2S35!sa&6O2S37!tx/!#nU'!sa,h!sa-!s^$O2S38!s[1j!s[3!#eb'P!vh$!$Zi'2S39!sm-:!sm1!$,9%O2S3;!sp'!$,M,2S3<!u0&=O2S3>!sd1l!tS3!s7&!w13!x,$3?O1S3@O1S3A!vs%B!tf-C!t$/g0102S3D!yv$!t--!s8+!t;$Bg00L9S3E!$|<$i;S3FQ1r!uo'!uK$GO1S3Hg00jVS3I!sD/S3JO2S3KO2S3L!tU+M!tR/18S3N!tR-O!tR$!s8'!#if$g00gbS3O!t%1PO2S3QO2S3R!t%+SO2S3!x{$UO2S3VO2S3WO2S3XO2S3YO2S3Z!#73%|Q3Z!#5|O[!#5|%Y!#5|_Z!#5|'X!#5|B\!#5|gX!#5|'X!#5|@]!#R>T!vb%KQ34Q3Y!vkP_!vk&]!vk`^!vk+\!vkC`!vkh\!vk+\!vkAa!vkT!vb&KQ37Q3X!vkPc!vk&a!vk`b!vk+`!vkCd!vkh`!vk+`!vkAe!vkU!vb%KQ38Q3W!vkPg!vk&e!vk`f!vk+d!vkCh!vkhd!vk+d!vkAi!vkU!vb%KQ3:Q3V!vkPk!vk&i!vk`j!vk+h!vkCl!vkhh!vk+h!vkAm!vkU!vb%KQ3>Q3U!vkPo!vk&m!vk`n!vk+l!vkB20!vkhl!vk+l!vk@21!vkU!vb%KQ3CQ3T!vkO23!vk%21!vk_22!vk'20!vkC4!vkg20!vk'!t?$!vk>5!vkU!vb%KQ3MQ3S!vkP7!vk&5!vk`6!vk+4!vkC8!vkh4!vk+4!vkA9!vkUMQ3Sg02IFp!#O:cLQ1MQ1G!#Hp%GQ1FO!%E;$JZ!t'i!sN'O2S3[Q1L!s6'Q1Q!%>Y$3\O2S3]!tC$L2!tC]A!tC'g02MHS3^Q2s!#Q\+Q!#QW-!#P4$_O1S3`O2S3aO2S3b!tP$N[!tPU!#QM4!#QJ${O1S3c!#Q@2d!t~,S3e!%%L$P7S3f!#p/'3dO2S3g!s-&h!|E$fp,1Sg01jbS3iO2S3j!s=%!#Q^2k!s='!#Q:-S3l!s='!#Pt&39O2S3m!s='!#PA0n!s='!#Ou%g01X_S3oO2S3pQ3f!#O-,!#N>$qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3x!sz$hQ3w!~\P?!~\&=!~\W!w2%+02>!~\+!%IIE!s\$f0O8S3y!#3$8@!#3$g<!#3$'<!#3$@A!#3$T!w-%KQ3jQ3v!w7PC!w7&A!w7`B!w7+!%@l'!vk;D!vkh@!vk+@!vkA!%@xT!vb&KQ3kQ3u!vkPG!vk&E!vk`F!vk+D!vkCH!vkhD!vk+D!vkA!%>YT!vb&KQ3lQ3t!vkPK!vk&I!vk`J!vk+H!vkCL!vkhH!vk+H!vkA!%=ST!vb&KQ3mQ3s!vkPO!vk&M!vk`N!vk+L!vkCP!vkhL!vk+L!vkAQ!vkU!vb%KQ3nQ3r!vkPS!vk&Q!vk`R!vk+P!vkCT!vkhP!vk+P!vkAU!vkU!vb%KQ3pQ3q!vkPW!vk&U!vk`V!vk+T!vkCX!vkhT!vk+T!vkAY!vkUpQ3q!y~%!#@DA!up$!%Gx&QHS3z!vp$O!%Gc%R_S3{!ul&!%05$3i!v|%!s=,!#E#/!sB4h!sB>!#E1,!sB4!#E6,!sB4!#n2&3o!xX&Y!s%$L!#E<+f1O2S3|!#m[$f2!s5%}Q3LO2S3~!#qx$f2O2S40g02SlS41!t,&\f4f3O4!w3%S42!w<+000i284len'!wJ$8i292P!s2%9!vL%U8S43!tu,!$9t&GO2S44Q29!w9%O2S45!u/$g02VHS46!w9,!uA-N!uA/47!s:$}Q3RO2S48Q!tg1!t_%!tY/WdS49!we5!zU$!s?+!$x|0!s?,!#H{/3!#uF%3QO2S4:!sK&X!#o|,3Q!z['!zU/!s$1!~/P\!~/&Z!~/`[!~/+Y!~/C]!~/hY!~/+Y!~/A!%6+T!}M%!t/$!{q-Z!}H9Z!}H>Z!}H>Z!}H>Z!}H>Z!}H;3|Q3~Q40Q!|l+_!|l1;!{'>Q!|Y+ZQ44Q!|A&Q!|<%Z!|</47Q48Q!ssB9!v853!s?0!{s9Z!{s3!{h+[!{hT!vQ-[!x$9[!x$>[!x$>[!x$>[!x$>[!x$M`!x$1<!x$H[!x$5[!x$6<!x$E[!x$;[!x$;[!x$<\!x$P!#4hO`!#4h%^!#4h__!#4h']!#4hBa!#4hg]!#4h']!#4h@!%=zT!z&+]!{Y9^!{Y>^!{Y>^!{Y>^!{Y>^!{YMc!{Y1=!{YH^!{Y5^!{Y6=!{YE^!{Y;^!{Y;^!{Y<_!{YR!vO-_!wg>_!wg>_!wg>_!wg>_!wgMd!wg1>!wgH_!wg5_!wg6>!wgE_!wg;_!wg;_!wg<`!wgN!#4@Od!#4@%b!#4@_c!#4@'a!#4@Be!#4@ga!#4@'a!#4@@f!#4@\a!{@>b!{@>b!{@>b!{@>b!{@Mg!{@1?!{@Hb!{@5b!{@6?!{@Eb!{@;b!{@;b!{@<c!{@P!vM-c!wI>c!wI>c!wI>c!wIMh!wI1@!wIHc!wI5c!wI6@!wIEc!wI;c!wI;c!wI<d!wIL!#3aOh!#3a%f!#3a_g!#3a'e!#3aBi!#3age!#3a'e!#3a@j!#3a\e!zz>f!zz>f!zz>f!zzMk!zz1A!zzHf!zz5f!zz6A!zzEf!zz;f!zz;f!zz<g!zzN!vK-g!w'>g!w'>g!w'Ml!w'1B!w'Hg!w'5g!w'6B!w'Eg!w';g!w';g!w'<h!w'J!~}Pl!~}&j!~}`k!~}+i!~}Cm!~}hi!~}+i!~}An!~}]i!z\>j!z\>j!z\Mo!z\1C!z\Hj!z\5j!z\6C!z\Ej!z\;j!z\;j!z\<k!z\L!vI-k!ve>k!veL30!ve1D!veHk!ve5k!ve6D!veEk!ve;k!ve;k!ve<l!veH!~AO30!~A&n!~A`o!~A+m!~AB31!~Ahm!~A+m!~A@32!~A]m!z>>n!z>M3!z>1E!z>Hn!z>5n!z>6E!z>En!z>;n!z>;n!z><o!z>J!vG-o!vGM4!vG1F!vGHo!vG5o!vG6F!vGEo!vG;o!vG;o!vG;30!vGF!}]P4!}]%32!}]_33!}]'31!}]C5!}]g31!}]'!t?$!}]>6!}]\31!yxM7!yx1G!yxG32!yx432!yx6G!yxD32!yx:32!yx:32!yx<3!yxFg02Y!x>'3g02ZRg02Zm!s8'!}`$g02\?!s83]M!s\-^RQ2Ng02_hS4Hg02`lg02b0Q1<g02bVO2O1Q2QQ4!$4X$4!sh%cc!sw%1g02e<!s2&!td%fIO3!uZ%2!tk/fTS4I!%qv&!s%/iO1S4JO1S4KO1S4LO1S4MO1S4NO1S4Og02gdS4PO5!sv-Q4PQ!sA$i4S4Q!%?W'!sF'4Q4IQ4OQ!s\14!s\%Q4Q!$zMP39!}S&7!}S`8!}S+6!}SC:!}Sh6!}S+6!}SA;!}ST!tx+6!w087!w0-!w@%!&yE5!v2$!vh%!s_+9Q1VQ2@!$MU0dO1S4RO1S4SO1S4TO1S4UO2S4VQ4O!$PY'5!soE1!&|[$4W!$N9'2S4XQ4O!$yC62vO1S4YO1S4ZO1O1S4[O2S4\!t7>^O1S4]O2S4^!s{-3BO2S4_!toG2Q2PO1S4`!t?%a!tr'b!tr12>O1S4cO2S4d!s}:!tC%e!uR81Q!t/%!t+'f!sj:!ug%g!v>:12!$|L$4h!t{%i!s,%jO2S4k!uc=4S!tC%l!s}44T!sh%mO2S4n!sh=2<!sh%o!tg;1Q12Q!$Sj12S4p!wH>:O1S4qO2S4r!s|$!%$A4!s%12x!t+0!s$&S4sO1S4t!ut>a!tZ%u!vs=!$U~%2Q!%$@$S4v!t11wO2S4x!uB>!{I$yO2S4z!uB&2uO1S4{!sZ>9O1S4|O2S4}!sZ$W!y%;!wc$~!u4%g02j@S50!yx8h!u$+51O2S52!$Yc&WO2S53O2S54!uq4!s%C4sO1!s$=S55!s,%6O2S57!}#G!'$u+2S58!uM%Q!uH,!~'$59Q!t~%:Q!t$%;!xN>RO1S5<O2S5=!y_H!s%5!uZA!s$%S5>!#3UH1yO1S5?!sZ%@!s,%AO2S5BQ4OQ59!xU;jO2S5C!zc-!s\%D!#6dH2:O1S5E!t~+2S5F!#48:!#72'S5GO2S5H!ta;cO2S5I!sm14iO1S5JO2S5K!tiGz!t;,LO2S5M!#6V1=O1S5NO2S5O!xR>v!uI%P!}z>2!sL$S5Q!wz/RO2S5S!t#:!u<%T!vE:!vk,S5UO2S5V!sm;!u4$W!x$/!u`$X!uF=!y-$2S5Y!s[-4!t3$Z!vr>;O1S5[O2S5\!ya$2!#>>-!sO-3A!t+%]!uP:11Q!vD1^O2S5_!&+70!s$G!#CXO>!#CX%<!#CX_=!#CX';!#CXB?!#CXg;!#CX';!#CX@@!#CX\;Q!#B6><Q!#Ag$!#A>3<Q!#A'$!#@w3<Q!#@M$!#@93<Q!#@-$!#?f3<Q!#?[$!#?,3<Q!#>u$!#>\3<Q!#>L$!#=z3<Q!#=g$!#=&3<Q!#<r$!#<83<Q!#;}$!#;u3<Q!#;b9<Q!#;W$!#9h3<Q!#9I$!#9#3<Q!#8l$!#7l3<Q!#7?9<Q!#74$!#7$3<Q!#6Y$!#663<Q!#6'$!#5o3<Q!#5M$!#593<Q!#5%$!#4Q3<Q!#4F$!#3{3<Q!#3p$!#3d3<Q!#3T$!#3H3<Q!#356<Q!~}%!~UY!t,-=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\;=!z\8=!z\\!#:1O!%te%3@!#:1_A!#:1'?!#:1BC!#:1g?!#:1'?!#:1@D!#:1\?!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~5;@!~58@!~5^!t'-A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA;A!zA8A!zAZ!#9NO!&$t%3D!#9N_!&$t'3C!#9NB!&$tg3!&$t'3!&$t@3H!#9N\C!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r;D!}r8D!}r\!t%-E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~;E!y~8E!y~X!#8pO!&3f%3H!#8p_!&3f'3G!#8pB!&3fg3!&3f'3!&3f@3L!#8p\G!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W;H!}W8H!}WZ!t#-I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc;I!yc8I!ycV!#8:O!&=@%3L!#8:_!&=@'3K!#8:B!&=@g3!&=@'3!&=@@3P!#8:\K!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<;L!}<8L!}<X!s}-M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH;M!yH8M!yHT!#7\O!&F]%3P!#7\_!&F]'3O!#7\B!&F]g3!&F]'3!&F]@3T!#7\\O!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y;P!|y8P!|yV!s{-Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,;Q!y,8Q!y,R!#6~O!&P>%3T!#6~_!&P>'3S!#6~B!&P>g3!&P>'3!&P>@3X!#6~\S!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^;T!|^8T!|^T!sy-U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj;U!xj8U!xjP!#6HOZ!#6H%X!#6H_Y!#6H'W!#6HB[!#6HgW!#6H'W!#6H@\!#6H\W!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C;X!|C8X!|CR!sw-Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO;Y!xO8Y!xON!#5jO^!#5j%\!#5j_]!#5j'[!#5jB_!#5jg[!#5j'[!#5j@`!#5j\[!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$;\!|$8\!|$P!su-]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x4;]!x48]!x4L!#54Ob!#54%`!#54_a!#54'_!#54Bc!#54g_!#54'_!#54@d!#54\_!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e;`!{e8`!{eN!ss-a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq;a!wq8a!wqJ!#4VOf!#4V%d!#4V_e!#4V'c!#4VBg!#4Vgc!#4V'c!#4V@h!#4V\c!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J;d!{J8d!{JL!sq-e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV;e!wV8e!wVH!#3xOj!#3x%h!#3x_i!#3x'g!#3xBk!#3xgg!#3x'g!#3x@l!#3x\g!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/;h!{/8h!{/J!so-i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;;i!w;8i!w;F!#3BOn!#3B%l!#3B_m!#3B'k!#3BBo!#3Bgk!#3B'k!#3B?40!#3B\k!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl;l!zl8l!zlH!sm-m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx;m!vx8m!vxD!~dO42!~d%40!~d_41!~d+o!~dB43!~dho!~d+o!~dA4!~d]o!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ:40!zQ740!zQF!sk-1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v];1!v]81!v]B!~-P6!~-&4!~-`5!~-'43!~-C7!~-g43!~-'!t?$!~->8!~-\43!z6;4!z6;4!z6;4!z6;4!z6;4!z6;4!z6;4!z6;4!z6;4!z6;4!z684!z6D!si-5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB;5!vB85!vB@!}PP:!}P&8!}P`9!}P+7!}PC;!}Ph7!}P+7!}PA<!}P]7!ys;8!ys;8!ys;8!ys;8!ys;8!ys;8!ys;8!ys;8!ys;8!ys88!ysB!sg-9!v#;9!v#;9!v#;9!v#;9!v#;9!v#;9!v#;9!v#;9!v#89!v#>!|rP!%^S%4!%^S_4!%^S'4!%^SB4!%^Sg4!%^S'4!%^S@4!%^S\4;!yX;!%Yv:4!%Yv:4!%Yv:4!%Yv:4!%Yv:4!%Yv:4!%Yv:4!%Yv74!%Yv>!se0!%T~:4!%T~:4!%T~:4!%T~:4!%T~:4!%T~:4!%T~:4!%T~74!%T~<!|<P!%T^%4!%T^_4!%T^'4!%T^B4!%T^g4!%T^'4!%T^@4!%T^\4?!y=;!%P-:4!%P-:4!%P-:4!%P-:4!%P-:4!%P-:4!%P-74!%P-<!sc0!%K6:4!%K6:4!%K6:4!%K6:4!%K6:4!%K6:4!%K674!%K6:!{^P!%Jn%4!%Jn_4!%Jn'4!%JnB4!%Jng4!%Jn'4!%Jn@4!%Jn\4C!xz;!%F>:4!%F>:4!%F>:4!%F>:4!%F>:4!%F>74!%F>:!sa0!%AF:4!%AF:4!%AF:4!%AF:4!%AF:4!%AF74!%AF8!{$P!%@~%4!%@~_4!%@~'4!%@~B4!%@~g4!%@~'4!%@~@4!%@~\4G!x_;!%<N:4!%<N:4!%<N:4!%<N:4!%<N74!%<N8!s_0!%7V:4!%7V:4!%7V:4!%7V:4!%7V74!%7V6!zJP!%76%4!%76_4!%76'4!%76B4!%76g4!%76'4!%76@4!%76\4K!xD;!%2^:4!%2^:4!%2^:4!%2^74!%2^6!s]0!%,f:4!%,f:4!%,f:4!%,f74!%,f4!ylP!%,F%4!%,F_4!%,F'4!%,FB4!%,Fg4!%,F'4!%,F@4!%,F\4O!x%;!%$n:4!%$n:4!%$n74!%$n4!s[0!${v:4!${v:4!${v74!${v2!y6P!${V%4!${V_4!${V'4!${VB4!${Vg4!${V'4!${V@4!${V\4S!wf;!$v~:4!$v~74!$v~2!sY0!$r-:4!$r-74!$r-0!xXP!$qf%4!$qf_4!$qf'4!$qfB4!$qfg4!$qf'4!$qf@4!$qf\4W!wK;!$m674!$m60!sW0!$h>74!$h>-!wzP!$gv%4!$gv_4!$gv'4!$gvB4!$gvg4!$gv'4!$gv@4!$gv\4[!w08!$cF-g02j]!v;'g02l0!vTC!+&Z3!va%!+,I$O!--3%g02mDS5`p,1SQ4yO2S5aQ1MO3g02md!sp&3HWF!y1%1L!&E{&_O1S5bO1S5c!-3|,2S5d!sK$!s8'Q!&R%75b!&FV+e!s,%fO1S5gO2S5hO2g02o3!tK;3O!-02-2S5iQ1O!-QF,!&SV$4|O2S5jO2O2g030B!st8MQ3JO2Q1OQ3J!s^'qO2S5kO2S5lO2g01ESS5m!w2^Q2f!,R,&g01FjS5ng01GUS5o!sA-!tT%1M!uX'O2S5pg01GmS5q!{>&5oQ2BQ1Og01I1S5rQ2f!+T%$6?S5!-3H$MO2S5t!,SE'!vM'!sD&!t%,uO<g0142S5vQ3GO1S5w!v/'HO2S5xg031P!y'-yQ!+[d%M!s7&z!s4&5aO2S5{!{[+000S5|g014WS5}!&X$+!'hH%Q1RO2S60!+5c&W!uo+53O2S61!si&62!s/'3!sQ'!s_$4g015?S65g015[S66!t0%f1O3pB0000i2:2Ha!|r$:S67Q64Q65!tz'!t1$8!}W-:S69Q!tu%2yO2S6:Q!tj+2y!tj+2zO!t^+!'_R%S6<!t&&!tR%2y!tR,!tL'=!tL0!sk,!tI'>!tI&!z2$6?!tI,4q!v5,k!tI,!'Ar%S6A!tI04q!tI5B!uo1k!tI3C!tI&3`O2S6D!tI,3`!tI+3a!tI,!&|_%S6F!tI03`!tI5G!tI0!sk,!tI'H!ul'|O2S6I!ul-|!ul,j!tI,J!s/'K!ul1|!tI5L!ul1j!tI3Mg032AS6NQ52!x|&O!sS'2O2Q68!s4'4!sa-!tK$PQ6NQ!&^1&6Q!sN'9!s\0:!s\3Rf3Q5sg016YS6Sg017?S6TQ!{5&O2Q60eS6UO1S6VQ6Jf6Q!s3%WQ6Ef9!s3&XQ6@f<!s3&YQ6;f?!s3&ZQ62Q2Qg018@S6[O1g004[S6\Q!s3%19hS6]Q1Y!s3$:FS6^!s3'=RS6_g01;HS6`!s;'<3S6ag01<RS6bQ6bg01=2S6cg01>6S6d!-Yh$?gS6e!#3u'6fg01ISS6gQ!s<&!#3m'6hO4g01A1S6iO7g01AQQ!t;&Q6cO2S6jg01B3f0f2Q5sQ2Lg01CES6kO2S6lQ1!s9'ef0f!vL$kO3dg01DQ!tM%f1O3O4S6mi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=Q5pf0i2>7__arith!s<$>i2?8__sat220!s8$?i2@!s8&18!s8$@i2A!s8'6!s8$Ai2B!s8'4!s8$Bi2C!s8'2!s8$Ci2D!s8&09!s8$Di2E!sJ'!t:%Ei2F!s8'1!s8$F!sb'G!s>'3!s8$G!t4'H!s>'5!s8$H!t^'I!s>'7!s8$I!u0'J!s>'!tR%J!uZ'K!ul'!tF%Ki2L4cstr!s4$LO4Q5nQ5o!,ej+eQ4OO1S6n!}e&!#=&&Q!&e,$6oO2S6pQ!#:V3Q5r!#:84uQ6nQ6o!#:A%!sb%qO<Q5wQ5xQ5yQ5|Q5~Q63Q67Q69Q6:Q6<Q6=Q6>Q6?Q6AQ6BQ6CQ6DQ6FQ6GQ6HQ6IQ6KQ6LQ6MQ6OQ6PQ6QQ6RQ!|r$Q!|k$Q!|d$Q!|]$Q!|V'!|D$Q!|L&Q!|G&Q!|B&Q6_!z{,aQ!|-$Q6cQ!{|$Q6hQ!{g+!u;%rO4Q6iO7Q6jQ6m!vj$;!s+$<!s+$=Q6pf!xi%>!wO%!wm%!x3%!xQ%!s+$C!s+$D!s+$E!s+$F!s>-G!sP-H!sb-I!st-J!t--K!s+$LO4O@g01J:S6sg01KAS6tg01K]S6u!|i$YO2S6vQ2fg01L=Q3d!#A+$2sp!#A10O6S6wg01MPS6x!s`%Q1MQ1MO4S6yO4S6zQ6tQ6v!xh+6wQ!s?%{O2p+04]!-cm-p+04dO3Q1Kg0332S6|!sA0e!'%v$!#HF%F!s9$!-b0+5?O1S6}!-d%$6~O2Q2JQ50Q5Z!#7\$70O1S71!sj@1zO1S7!-iS%73!sj,V!sj&4O1S75!#Ge%!sg62;O1S76!sg&7!sg+4d!sg&8O1S79!-^=Qp+04!'Vr%4!'Vr_4!'Vr'4!'VrB4!'Vrg4!'Vr'4!'Vr@4!'VrT!y42g!xH5h!xH-3O!-j4%7:!w\&9O1S7;!s\=3\!sW&<!sW&OO1S7=!sW=4{!sW&>!sW&DO1S7?!tf@4WO1S7@!s_&A!s_&SO1S7B!s_=5<!sW&C!sW&2O1S7D!t8AhO1S7E!s_&F!s_&_O1S7G!s_=6o!sW&H!sW&XO1S7I!t8@2~O1S7J!s_&K!s_&ZO1S7L!tqA`O1S7M!s_&N!s_$p,!,+E$!xJ?eO1S7!-m~$S7P!t>&VO1S7Q!s_A1Q2PO1O1S7R!sd&S!sd&6O1S7T!sd@3@O1S7U!s_&V!s_&HO1S7W!u]AYO1S7X!s_&Y!s_&KO1S7Z!#3a1!s\+!tn'[!sT%2!tJ$\!-l]&!s$5!tM3iQ6~O2Q!#5V6iQ73O2Q!#5,3iQ77O2Q!#4\W!'XQ%4!'XQ_4!'XQ'4!'XQB4!'XQg4!'XQ'4!'XQ@4!'XQQ!sN%!-a:%!v~'jQ7:O2Q!#416kQ7<O2Q!#3s6kQ7>O2Q!#3]6kQ7AO2Q!#3?6kQ7CO2Q!#3%6kQ!~k$!~c7kQ!~U$!~M7kQ!~7$!~/7kQ!}qBkQ!}[$!}S7kQ!}8$!}07kQ!|r$!|j7kQ!|T$!|L4kQ!|>$!|6Ol!w@=l!w@=l!w@=l!w@=l!w@=l!w@=l!w@=l!w@Cl!w@=l!w@=l!w@=l!w@:l!w@C!so3m!#4N<m!#4N9m!#4N\5!'Z^%4!'Z^_4!'Z^'4!'Z^B5!'Z^g4!'Z^'4!'Z^@52!#4Nen!{q=o!{q=o!{q=o!{q=o!{q=o!{q=o!{q=o!{qCo!{q=o!{q=o!{q=o!{q:o!{qR50!v{<50!v{<50!v{<50!v{<50!v{<50!v{<50!v{B50!v{<50!v{<50!v{<50!v{950!v{A!sm31!#3l;51!#3l851!#3l]!'\m%5!'\m_5!'\m'51!#3lB!'\mg5!'\m'!t?$!#3l=6!#3ld52!{T=3!{T=3!{T=3!{T=3!{T=3!{T=3!{TC3!{T=3!{T=3!{T=3!{T:3!{TQ4!v^=4!v^=4!v^=4!v^=4!v^=4!v^C4!v^=4!v^=4!v^=4!v^:4!v^?!sk35!#32<5!#3295!#32]8!#32%6!#32_7!#32'5!#32B9!#32g5!#32'5!#32@:!#32e6!{7=7!{7=7!{7=7!{7=7!{7=7!{7C7!{7=7!{7=7!{7=7!{7:7!{7O8!vA=8!vA=8!vA=8!vA=8!vAC8!vA=8!vA=8!vA=8!vA:8!vA=!si39!~P=9!~P:9!~P^<!~P&:!~P`;!~P+9!~PC=!~Ph9!~P+9!~PA>!~Pf:!zr=;!zr=;!zr=;!zr=;!zrC;!zr=;!zr=;!zr=;!zr:;!zrM<!u|=<!u|=<!u|=<!u|C<!u|=<!u|=<!u|=<!u|:<!u|;!sg3=!}n==!}n:=!}n^@!}n&>!}n`?!}n+=!}nCA!}nh=!}n+=!}nAB!}nf>!zU=?!zU=?!zU=?!zUC?!zU=?!zU=?!zU=?!zU:?!zUK@!u_=@!u_=@!u_C@!u_=@!u_=@!u_=@!u_:@!u_9!se3A!}4=A!}4:A!}4^D!}4&B!}4`C!}4+A!}4CE!}4hA!}4+A!}4AF!}4fB!z8=C!z8=C!z8CC!z8=C!z8=C!z8=C!z8:C!z8ID!uB=D!uBCD!uB=D!uB=D!uB=D!uB:D!uB7!sc3E!|R=E!|R:E!|R^H!|R&F!|R`G!|R+E!|RCI!|RhE!|R+E!|RAJ!|RfF!ys=G!ysCG!ys=G!ys=G!ys=G!ys:G!ysGH!t}CH!t}=H!t}=H!t}=H!t}:H!t}5!sa3I!{p=I!{p:I!{p^L!{p&J!{p`K!{p+I!{pCM!{phI!{p+I!{pAN!{pfJ!yVCK!yV=K!yV=K!yV=K!yV:K!yVEL!tZ=L!tZ=L!tZ=L!tZ:L!tZ3!s_3M!{0=M!{0:M!{0^P!{0&N!{0`O!{0+M!{0CQ!{0hM!{0+M!{0AR!{0fN!y3=O!y3=O!y3=O!y3:O!y3CP!t==P!t==P!t=:P!t=1!s]3Q!zH=Q!zH:Q!zH^T!zH&R!zH`S!zH+Q!zHCU!zHhQ!zH+Q!zHAV!zHfR!xn=S!xn=S!xn:S!xnAT!sx=T!sx:T!sx/!s[3U!yf=U!yf:U!yf^X!yf&V!yf`W!yf+U!yfCY!yfhU!yf+U!yfAZ!yffV!xQ=W!xQ:W!xQ?X!s[:X!s[,!sY3Y!y+=Y!y+:Y!y+^!,Qa%5!,Qa_5!,Qa'5!,QaB5!,Qag5!,Qa'5!,Qa@5^!y+fZ!x4:[!x4=\!x4=\!x4:\!x43!s]1]!sx=]!sx:]!sx/!y+P!,I}%5!,I}_5!,I}'5!,I}B5!,I}g5!,I}'5!,I}@5!,I}T!vv/_!wQ=`!wQ:`!wQ1!s[1a!s[:a!s[,!x+P!,Ai%5!,Ai_5!,Ai'5!,AiB5!,Aig5!,Ai'5!,Ai@5f!x+`c!w4:d!w4,!wC%!vNRd!t'$!w>$!vL%!0Ec2!0TM;3dO6S7]!t61Q1n!s|,!0F0N!t_+e!uL%!v{%cO!-^2%!s0%q!s0+r!s0&!0?90!sE+!0:%8!sE+!05U5!sB+!0FK4!{&Ni!{&&g!{&`h!{&+f!{&Cj!{&hf!{&+f!{&Ak!{&U!ye1!yF:fp+05e!yFXh!w6%!u?-p!s0+q!s0+r!uS'!yF4f!yFAf!yF>fO!0Lk_!u9+i!u>$!u9&g!u9+g!u9+g!u9+g!u97g!u9Ag!u9>gO!0M-\p+05m!{W&k!{W`l!{W+j!{WCn!{Whj!{W+j!{WA!/b6T!xjRk!tS$!te&i!xj+i!xj+i!xj+i!xj'2c!v'&!,4V-!/cD9!uZ'2!uv3!/XI/!ss&!/Y-8!si4p!si>!/P88!si4q!si3k!si,!,#@%!vQ&1S!uu&!/cb0!sR$!sI$!sE-!z:$2n!sB8!y+%!wcQl!t`%!sk,!/:]1!y^%!v,'!uL,!sX-!%g/3!}o/k!}oAk!}o>k!}oa61!}o&o!}o_60!}o+n!}oB62!}ohn!}o+n!}o@63!#MXY!{2+m!|jIl!|j4l!|#6n!|j?m!|j4m!si9!|j=m!|j4m!|j6n!|j<m!|j4n!|N/m!|j1!sB4!|jWo!t`%!sk,!|j3m!|j+m!|j+m!|j+m!|jCn!|jAn!|j>n!|j5p!%gv$!to0o!to+o!to+o!to+o!/%x$!tD'!yJ-60!wt%!#a5,Y!y#/!sF'!u37!xc-!sM't!sM2g00fTS7^Q!-uB$!sO&1Q3P!u|0VQ2BQ3EQ1YQ!-w4$!sO'O2O1S7_Q!-w+$!s<'S7`O2!-,o%!%L/&!s9$1LQ3HQ7_!wR1!#48M!&IW%6!&IW_6!&IW'63!#48B!&IWg6!&IW'!t?$!#48=8!#O^W!yH12!yHB3!yHI3!yH9Q!yC/3!yCK3!yC,a!yC,!s<$S7b!yC5b!yC,a!uw/g01ZES7c!uj34!t{%Y!#5Y'66!#79;f0!wb05!#5S$i2M1z!vv$Mf7Q1Tf1O6!st,5!#8/<1T!su04!#6J%3eQ!-X,Y6!$Nm%6!$Nm_6!$Nm'6!$NmB6!$Nmg6!$Nm'6!$Nm@6>!{KT!-Wa\6!$Gj%6!$Gj_6!$Gj'6!$GjB6!$Gjg6!$Gj'6!$Gj@6B!vkU!-Wa[6!$AI%6!$AI_6!$AI'6!$AIB6!$AIg6!$AI'6!$AI@6F!vkU!-Wa[6!$;b%6!$;b_6!$;b'6!$;bB6!$;bg6!$;b'6!$;b@6J!vkU!-Wa[6!$6]%6!$6]_6!$6]'6!$6]B6!$6]g6!$6]'6!$6]@6N!vkU!-Wa[6!$2@%6!$2@_6!$2@'6!$2@B6!$2@g6!$2@'6!$2@@6R!vkU!-Wa[6!$-c%6!$-c_6!$-c'6!$-cB6!$-cg6!$-c'6!$-c@6!0hQT!vb$g034F!,X~-fA!#D0-!s?'O2S7dQ1LQ35Q3a!sw$+06Q!-XBE6T!0p\$3z!v3$O!-Mn/6Up,!-@956U!-36<6U!,~o<6U!,s4<6U!,h5<6U!,]rK6Z!,]r/7e!w7+!w='!,]r56U!,]r3!v$'1!,]r,!ssB9!v853!s?0!,]r76U!,]r:6V!-VX}6!&&P%6!&&P_6!&&P'6!&&PB6!&&Pg6!&&P'6!&&P@6!&&PT!{h%W!{h2X!{h9X!{h>X!{h>X!{h>X!{h>X!{hM]!{h1f!{hHX!{h5X!{h6f!{hEX!{h;X!{h;X!{h<Y!-VX]6Y!x$9Y!x$>Y!x$>Y!x$>Y!x$>Y!x$M^!x$1g!x$HY!x$5Y!x$6g!x$EY!x$;Y!x$;Y!x$<Z!-VX{6!&3>%6!&3>_6!&3>'6!&3>B6!&3>g6!&3>'6!&3>@6!&3>T!z&+!-_386\!{Y>\!{Y>\!{Y>\!{Y>\!{YMa!{Y1h!{YH\!{Y5\!{Y6h!{YE\!{Y;\!{Y;\!{Y<]!-VX[6]!wg>]!wg>]!wg>]!wg>]!wgMb!wg1i!wgH]!wg5]!wg6i!wgE]!wg;]!wg;]!wg<^!-VXy6!'sB%6!'sB_6!'sB'6!'sBB6!'sBg6!'sB'6!'sB@6d!#4@\!-^r=6`!{@>`!{@>`!{@>`!{@Me!{@1j!{@H`!{@5`!{@6j!{@E`!{@;`!{@;`!{@<a!{@Ng035]!s[$!zP++06`p+06CO!&ED+6aQ5VQ4K!y8&`!/tz$374p+06b!sa/ap+06D!sa/bQ5ZQ4O!#QT+5g038Ip+06c!s`/!sS$E!s`/cQ5SQ4OQ1!/pY-X!sR$O1O2!so$9_p+06d!so/cp+06F!so/dQ5_!u4$U!sF$O1O!|h$\!uE&dO1!&,i%6N!%}b+k!&9p&d!&7m-78O2!x=/S7lQ6N!&#%+m!&8=&V!s\0!&9%27n!&-w/!&/1$!&-}/!&-q-!&/1-N!&%%+o!t:'ZO2S7p!t=-0!t=3q!&/^@f7!&9'$7rQ6@f:!s3&sQ6Ef=!s3&tQ6;fA!s3&uQ62!{J&!&0$1g018lS7v!&8\$9JS7wQ1Yf2O2S7xf!&0G'O4S7yQ!&9h+:dS7z!&0Q6g01O?S7{!&0m8!&1+?fg01@JS7|g01?DS7}!u$$!vX$~!&16%S80!skA7~Q6gg01SQS81!s|$!&:e$RO2S82Q!sz&!1|3%2S83O3S84!t++5O7S86Q2_Q6bO1Q86O8!&2Q:i2N4__x1pB012Ni2O4__x!#6D$O!w1&1KQ!1{n'PQ1!1Lv$8!04W'!xj$!s:%8Q1Of!/z`%!wB$89O!s,$:!#43,N!s+$!st$!&NP+Np+07;O1p+076O!&9K$>i2P9__sat59!&:f%Pi2Q!s9+!&8i$Qi2R!s9'!&:h%Ri2S!s9+!&9g$Si2T!s9+!sr%Ti2U!s9+!sr%Ui2V!s9+!&;n$Vi2W!s9+!tf%W!se'X!s?+!&;4$Xi2Y!s9+!&<y$Y!tL'Z!s?+!&=L$Z!tx'[!uF+!&6x$[!uL'\!s?+!tX%\i2]!s9+!tX%]!s+$Pi2^!s?+!tX%^i2_!s9+!tX%_!s+$L!wz-!#<v/!/lQ'6dO1O3S8;O2Q1OQ8;Q!2$]$g01YgS8<Q1YQ5`!sb0!&0]'6e!sb%=!&Qo&yO2S8>!#~,$1sQ1Y!#}g1!$K#'6f!s`%?O3!z:$Mg03;6S8@Q8=Q8>!#5~%7kQ7lQ7mQ!#4vC!&IE%yO2Q60Q5z!&I:%8>!#4P&S8!-^x%!&I70!&MH3!&I4/!se,!{&$:!#6,;7oQ!#5RBQ7rQ6@Q7sQ6EQ7tQ8Af@!#5=$8BQ6;fD!s3&C!#5J%!&>I2!#57$!},$D!&>N'!#4{8Q!#4v9!#44G!#4%&`O2!#3f'EO7!#3c'!t&_g01T4S8FQ1YQ82Q1@O3!t2&O7!#4a<!#4Y$!#4H2`O2S8G!{E%!#47&8>!#DI$!#4&+!z>17!'6`'7?!z>%HfJO!|}%>!|D-!|v%Q!}i%!s+$S!s+$T!s+$U!s+$V!s+$W!s>-X!s+$Y!sV-Z!sh-[!sz-\!s+$!~+&!s+$^!s+$_i2`!}}+!#4w$`i2a!s9+!#3Q$a!s+$LO3g03;YS8IQ8=O1S8Jg03<i!s3$O6!}5%Q8JQ8=!sP$>4S8Kg03>US8Lg03?]S8!-DY%6gg03@cS8!}P$ig03AgS8O!zD$NQ1!#]j$!wH%2@!s9'!/fT%!s=&!#E+&!wn&!~A'!sE']!sE1X!sE11M!s/'U!s?18?Q2Q!#=_$3!s$5g03BDS8P!s0$CKS8Qg03DNS8RO4S8SO3S8Tg03ERS8Ug03FZS8Vg03GbS8Wg03HjS8XQ!-F35!s%U6nO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8!t<$oO1S8pg03J2S8qQ4U!#>X$r!&^&$8sQ56!tl$fO1Q8qQ1MO1O4S8tQ2NQ!xo$K:Q2Sg03LB!sF'!sN/u!sN%Q8UQ8VQ8WQ8pQ8qQ5!t5&v!t5&w!t5:x!se-pQ4UQ4OQ!w4/!u5%yO1S8zO1S8{O1S8|O4S8}!s`'!tP/pQ5UQ4K!si&!sT%~O1S90O4S91!tz4|Q90O2S92!tu%93!tu994!t;7!ue/R!ue$95!sn&6!sn:7!sn692!{?$!sS'!z%4!u7%8O1S99O1O1S9:O1S9;O1S9<O4S9=!tb:^!tb%>!tb&?!tb:@!v^1R!wI$WQ8XQ98!t_%!tF$2S9AO4S9B!w>:^!w>&!tl%CO4S9D!yZ+M4S9Eg03N<S9F!tt&9AQ9CO2S9G!to&HQ56!&@w%!-=\%9IO3S9JQ9F!y4'wO3S9KO2S9L!v`-H!uQ:M!tz39EQ9KQ9FQ9GQ!&fQ$3S9NO2S9O!sH-!tp+G!ss$!&[j%1S9PO!y?'QQ56Q!tm%RQ!t_%S!sh-RQ!s|%T!ts-Q!ts:U!ts7!tQ2RO1S9VO2S9W!tO&X!tO,Y!tO&Z!sf-Y!tO&[!tO-X!tO:\!tO-QQ8LO1O3S9]O3S9^O3S9_O3S9`O3S9aO3S9bO3S9cO3S9dO3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sO3S9tO3S9uO3S9vg03OBS9w!#9o&!#gb$1Q5Zp+04:!#C~S!#Bom6;Q7uQ62p-0Q!#B^5!#BT]g01OcS9x!sE7f3O6S9yO7S9z!#O#+0!#ADBi2b4__p!#O,$bS9{!u+&1KQ1Zf!~4$|Q88!#NE3bS9}f0Q33p,!$R}$R!#N;&!#?s,!#A/~!#A/9!s+$LS9~!xp~!xpL!&_maf!#Gl+31O2S:0!&_mB!&oR%1O2!&_u/!wT~!wTH:1!wT7!&vO$QQ4ZO1S:2O2S:3!&pO+:2O!&t`'tQ1R!s7$S:!#]/'S:!2D{%S:6!#NI/:2!&pZ3:!&v90:4!#NL0S:8!y2wp-0!s%%!|^$!#NG5vQ1Y!s+&!y/&f2!s<'xf2!#\j+O4S:9!#\{/::!#3KAg01U>S:;!#3gN!#3_94O6S:<!zj@g01E0S:=!u1$~Q:0O3S:>Q7|!z}&56O2S:?!#Nb'!tPR5O6S:@!|<A!t=%!#Oy+0Q!+aK$S:A!#P%+!#Q4,!#6yO!}^A!&s0'2!s%O!-UIQ5!2X|/!s$WS:BO2S:CQ7|g01>aS:D!wv$}!z[$:O2S:E!#3u&dO2S:F!#S\'S:G!wb;6O6S:H!vx-!wlR4Z!wl%I!wl'8!#:QB!#bB$!#:O$i2c4__p!#bV$ci2d4__p!#[P$d!}62g01UbS:JQ1Kf!0[]%f0!#6W%K!z`$O2Q1Kf3Q1LQ:K!$?0%!#^5':BQ29f2!v9$O2S:Lf5O!sm'2!sm$!#3^0!#c<1!#;{$!s+$c!s+$df0Q3bQ1LQ3^p,1SO2Q2}p,!&nS$Sp+04kp+053O!#Tm$!#7o$!#7Q~B212`!s+$!#Un%S:M!#<3~!#<3K!#AzA!}hV7~Q7|Q!#4]'!{Z%4UO2S:NO3S:O!{]+P!{5BOQ6gQ:>!#5/+!#\iGLf0!z<%!tB%QO2S:RQ1OQ:QQ:K!#\i%12Nf0!y0$!#h2$!#=a~!#=aKO:Q1uQ6\!2?q$:SQ:SQ!#};%?Q:SO1S:Tg03PWS:U!#Hi%hQ2JQ1Vg03QWS:VQ!#[c$jQ!#[^dg!#[^@g!#[^:!s?-!#gy,!+Y%'6!1jL$!#[w=Q8PO3Q8QQ8RO4S:WQ8sO2!#3I$!$fr'O4g03R[S:XQ:Sf0O2S:YO!$ru%g03S=S:Zf0O1Q:VQ:W!#N,'2O3S:[O2i2e2bs!yM$eO2eQ!#_I+Q8SQ8tO4eQ8KQ8LQ8TQ8uQ9uQ5t!#`:%:V!sJ$!sx'S:\Q:\O3!sk4uO4eS:]!sn-xQ9tQ!#Mk5V!#Mk$9~Q:1Q!~u~!~u~!~u[5!}Y$^O3S:_!~u+`!~uB_!~ua!tB%aO2S:b!~u$a!~u~!~um!~m/:TQ!~`3!{P'w!|:6Q!|'$:[!$0V%!{Y7x!{Y1}Q9sg03T:S:!$q7&g!$'@1!s/+f4Q!#t-$!$-3+!#s]%!sI,0!#sG&!{C~!{Ck!{+Bg01TWS:dQ!#~v'!z>AS:e!v/+f0!v$%1!s>$ff0!$/-+!z-~!z-SQ5!$3G,!-y&%PQ4yQ2B!'76$:gO2S:hO2S:iO2Q8@!sU,:iQ5nQ1KQ7dQ1!yC-:iO2S:j!#Cw$!sB2!t1/4yO2S:kO2S:lO2S:mO2g03UHS:nQ7dQ:j!s+$mg03V1S:oQ7dQ7dQ5sp-0Q7dO2O3Q5q!w6$YQ1O!w9$!wM$7!s4%!#8m$VWS:pQ1Of1f0O2O1i2f1y!sM$f!sS%S:q!{N5!'9/%!wx+2Q:iQ:lg03W5S:r!tC'!s%-2t!tO0!s18!sJ$Q1Y!t+%g03W[S:s!ty+X>S:tQ2t!ty&4O2i2g1m!sc$gi2h1n!s1$hS:u!vc$R!'N@&RO2S:vQ:hQ:kQ!tl81P!tlE!sJ$!tl+Q!tg'Q:tQ1P!tb,!t]%!tX'w!x7%!sZ&!x@%xQ:gQ4yg03XbS:y!$?\%!vE&BQ2B!v=;7!w='Bf0O1!t9&7S:!+|}$yQ:xO<OBOBS:{O<O6!#3f}!#YI$!zZ%|!#YA,k!#YA':l!#Y6+}!s/'~!#Y60k!#Y63;0!#Y60l!#Y61;1!#512:}Q6WQ6JQ7sQ6@Q7tQ6EQ8BQ6;Q8C!#dJ$!#Xj/!w,&NQ6[g01PgS;2g01QSS;3!#Ny$R<S;4!ws$LO2S;5Q!s?$Q!s:%2iO2S;6!s:1!#9Q%2S;7!s9'fO2S;8O3S;9O3S;:O3g01ReS;;O!#`:'O3!#Z?2xf1!#ZD13!sA'wQ1Yf4O2S;<f4!#Z=,;=O4O4S;>!#fiY:H!#?GA!#@2&!$7K$!$7@+!14f%2S;?O3S;@O3S;AQ7|Q!#XT,S;B!#XUwfQ6g!#9i+S;C!#V1:7O6S;D!#Z'yfQ7|!#Wz&GO2S;E!t_+F!t_;8O6S;GO7S;H!tb}8!#YC';I!sVA83Q6gQ;@!sV+JO7S;K!$/`g!#Yr,<O3S;L!$/^,!s$%!#YsFi2i4__x!#Ah$ii2j4__x4!s4$j!s+$b!s+$c!s+$d!~K91Kf4!#Y}'89O2!#Yh%S;!15a$O!$=t%f6!$>,-5O2S;Nf8O2S;O!s=,!}:$PQ1Of4!$>D%5!sr%Q!sc%!sB'!#=_$5[O2S;R!$1Z/!s+5!#ZZ0i!s+$j!#Zf83Q36Q7dp,1S!$?C3@!#E_-]p+05Qp+05U!$?_$!w%%!$2R@!#Ag$!#B9~!#B9+!#[H/O4O3O6O8!#ISMpO2S;!/2:$O1Q4O!#IQ&!#QP%!#RQ/|O2O3!#Ih=}!#RC3rQ!#Qe-91Q9qQ!#Iu-!$Nr,!$=x/f5!#Iw%!sB-!#Ix&!#UJ'!#Iy~!#IyU:eQ:ff0!y\&=!#HO~!#HOX!$6[,!#HP1KO1S;TO2S;UO2S;V!#HP$!sV,;V!#HQ%!$D=%!$Bg'2S;W!~X$!sQ-O2S;X!}|&!sC2!tF/1mO2S;YO2S;ZO2S;[O2Q:nQ;WQ;X!s+$[Q:o!s/$W!#H[%;W!#H[A:q!yb7!#F=&!u',Q;VQ;ZQ!#H/^!#GB':vQ;UQ;Y!#G7_!#F^':xQ;TQ1mQ!#FNM:z!|S$m!u^'!vv$\O<S;]OBOBS;^!#FDu!#F8$!x,%_!#F8+;Y!#F8';Z!#F8';`!s/'a!#F8/;Y!#F84b!#F8/!sk,!#F8&c!'^_D;`!#FD@!vu-NQ6[Q;2Q!#F4&V<S;!#uv%VeS;!$SR+;f!#Ej%4KO2S;gO3Q;9O3Q!#E`@!#xy8wQ1Yf3O2S;hf3!#E[-iO4!#y'/;j!#EeZ@!#@?C!#x9+g!$H~'O7S;k!#B/|:!#C`+lQ:HO7S;m!t<C!$WC,!#A|i0Q1:O1!$J^,S;n!#B#L!s+$i!s+$!#Ai&!#A`2!#t@$f1!vx%2S;o!#A,+!xd$p!#AK$q!s=,!sM$rQ1Of!3VS$R!sO%sO2S;t!#6I%pQ1Of3Q5k!#A<;!#A66!#A0%!#A&$5!#A#;p+02S!#@t,!$JN$!#@t~!#@t~!#@t,;SQ5!#@i%K!#@i=90!#@i@91!#@i/94Q9p!#k>,!#c-,TQ1!1Zq-!#;p-uf7!$:E~!$:E~!$:E>;CQ9y!#P',!$9zD!|M%S;v!$9r,O!3^h&;wf1O2!$9y8;xf0Q3!%Zd+p+05N!$9~~!$9~R!xN~!xNO!$42,!#;$/Q;d!s+$fQ;6O3Q;8!#:`<!$3wC!$0I]5cO2Q7|!#ie,:<!#V\[;lQ:@O7S;y!$-PH!#XE$!#Y~+~!#8Y+!$-HO!#8L6KQ1LQ5cf0O2f!$,`%;rf4!#AJ'89!$,GH!#7U%h!#7U0p+02P!$BY$!$f$$!{Y~!{Y`:3Q:6Q:7Q!$<Vx!#NFA8CQ:5!$<t=y!#B3Z<!#`rJ4O3S;z!#`T1!z\I!s]&!$5s+!zON!zF-!$5G,87!#ZH'!s:&1!#Z\$!$AL1!zE0f0Q7d!#>g,!#X^+O!$oz$!#>Y-!z?~!z?F!#>Y/!#xZ~!#xZN!z9:!#hn+;hO4S;{!zIC!#a{D!$%WN83O3S;|!#HT'}!zJB|Q6gQ;!$B,,!#GIM!u|,8!1sO$Lf1!z;$!#Fk$~O2S<0Q1OQ;~!zR%;sO2S<1!$kN2!#FP-!$xX5=!z[-p+078O4S<!$k^-!$&G~!$&Gq93!$&GW94!#_]3o!#_]07Q9n!$2D6S!$2D~!$2D~!$2DeRO2S<3O3S<!%%D'<5!soA<4!$2Da!tB$6O2S<7Q1OQ<6!$2D~!$2D~!$2D596!z{Y7!z{4m!z{1=Q9l!#g3%;!+7E$!ta=iQ2!2A#%!tP1!#OX/!$>B-!1jA'6hO1O3S<8!#Ol-!s-$Mg03YG!#OP8!%$/0O2S<9Q29Q;u!$'Y,S<:Q;uQ8?fa!#:<~!#:<d!#:+~!#[L-D!x9$|Q7~O3S<;!#Iy&!}1A;!#v`/!#:%bQ1M!wn$~f!wg$<!#Ho$<<Q;s!#9v>Q!#9P~!#9PRS<=p+06^Q<:Q<=O2!ys~!ysS!#HA=!#?WB:d!#7P+<;!#NY'!x[G!xU'!#i|$Vf0!xK%>!#6{$29Q<>f!%DT$3!xI/!#qh-!}m-!t-$!xW~!xWMg03ZR!uS&<9Q<9!#oA,<:!#ld&Y!zs%Q<9!xy~!xy~!xy27~!xy$DQ!#Mo'83Q7~O3Q83!y+\!xu%1V!$8t$S<?!%OP'!x|/!#`K07=!x|~!x|VO8O=Q1VQ;uQ1MO2g03ZoS<@Q;!2s;%!#=FK2O2!sh$!#;tA!sT&<!#dNA=!#dN0@Q9k!#EH6_!#EH~!#EH~!#EHe^O2S<AO3S<B!#EH'C!#;=AB!#EHa!tB$DO2S<EQ1OQ<D!#EH~!#EH~!#EH6?!#EHX@!zi1BQ9j!$,j/!%TA9!#Cg%FQ<Ff3!#Eg%<FQ!#9h,!sX3g!sX%G!$Py~!$PyX!#=:c!#VC'!#=/S<>Q<>!#<p4X!#<p']!#<p~!#<pXQ5`Q<FQ!$Ph&!s1$!$/7/<FO2S<H!|q$!sN%S<I!#f~$!s<,lO2S<J!$-d$<HQ<I!s+$JQ:o!s/$H!$-d%<H!$-dD!zD$!#>8%<F!$O]&Q!$K6~!y{$:|Q:~Q;0Q!$IwW!uG'!#KG'!$It$3[PS<K!#n_&5!#nh0!$&`$mO2S<L!$&`&JO2S<MO3S<N!sM&<LQ;8!$f%%!#oR2!sh%WO2S<O!sL$S<P!sH0<O!t#'MO2S<QO3S<R!sj62OO2S<SQ!$+'$!sE$!tO06O3S<T!$gY';;O2O2!#q72!t$,!$L+'7Q<PO3O3S<U!#qE3!$Kc>!s+%;<!$+r/<Vf5!$,>/5O2S<Wf5!sJ/XO4S<YO4!#j#Y!$&PB!$Ks1!$Kp%yO2S<Z!$|'&!x@$[O3S<\O3!$xq22x!#T;$]!#;n'^O7S<_!#s$ZFQ;DO7S<`!sgC!uM@83Q:dQ<Z!tc+a!su`!vD&!v;%4O2S<b!v;'!zk$cO3S<d!v9$!ve$<c!#f>$<e!#6y&!tL_!#T:$<b!uC+f!#U1e!#h%+<g!#h%G!$KS4!$0TSji2k4__x5!s4$k!s+$b!#3s51!%Tp$!#o{%1Pf3!zC&hO!2_S%<iO2S<jQ1KQ;Nf6O2S<k!#JV%3f5O3S<l!sf&!%Hc%<m!4`P$f!x+$nO2S<!%i$%!sd%p!#8o+1Vf5!s;%!,$k%<qQ!$KVC!$K\Bk!s+$b!%<D'!&gY+!$uN$7!4EA%!$KZ&]!$%k+E!$1b&6gp+079p+07:!$Kb~!$Kb~!$Kb4;SQ5R!$KWD9A!#LDAB!#b{3i!#b{0DQ9h!#Dk/!%q=,f!wN'6fO1f2!$KW&!sB,!#Dh'!$zC&!$KW~!$KW^U!$KW~!$KW^!vj+!$K9'!s8-!$K90U!#I:,rQ1O!sc2S<s!#C6%!sC3ZO2S<t!#C=%rQ<s!s+$tQ:o!s/$r!#C=&r!$J{E!y-5!#Z]&!tm,!$J{%!$HDw;_Q;aQ;bQ!$G,p!$3-:<OQ;5O3S<u!s=3<M!#Az';6!#Bt%v!#Am'!$G7A!#A/%h!%A$-f4Q;=!$F}1<w!$edy!#=K%8O2S<x!$DL39!$DL,S<yO7S<z!$4J\!#@H${!#>'_!t~&7O2S<|Q:dQ<x!tn+}!#@Sf~Q<c!#CM%!#@:&<|O3S<!$gC'=0!$HxC!sH,!$Gw&!#>MV!#>?%B!$H%7!$bc&Of2Q!,F]$S=1Q1KQ;Pf6O2S=2!#>/'4O3S=!,Au$Vf3!#>/$=4Q<nO2S=5Q;P!#>f$Q1Of5!$G{>!#=aH!$7^0i!#=d2!#=Z'!#=n'p+02R!#=[~!#=[~!#=[L^!$HIEC!#=[AD!#[60LQ9gg03\<S=6Q1VQ<F!#8k/=7Q5ZQ4x!&3]-!#cE$ifI!$HM~!$HMQ!#6{>6!#6m0LQ;7O3S=8Q<PO3S=9O3S=:Q;;O2S=;!#QX3NQ<vO3S=<!#QB3S==!#777;<!#71/!$v<4<XO4O4S=!$uuC!#Nah!#KM'=?!#54e;?!#54'!#N:'S=@!#N=e;!%R?&S=A!$7Nk;!s~$3S=!#h4'=!#h4A=!#h4$!#Td0<|Q<[!xc%D!#Nd3!#7;W!#NZ?;Pf5O2S=E!#7#%2!#7#$F!#7#%4!#7#%G!#N0%3!#7b$HQ;N!#ih%4Q1V!sP$!sn%I!#7v$JO2S=KQ1OQ=J!sn&Pf7!#O`$=LO2S=M!$rs[!#N=C=!#7a'=!#N=1Rp+06dp+076p+077O:S=N!va$!$#A~!$#AL=!$vh&!#5['=7O2S=P!vh$7Q3<O2O2efY!#qw~!#qwi:P!#pCD:R!xX%!#ow~!#owXQ1L!yr$5ZO2eS=Q!w7~!w7k!#D_H!%SJ%wO2S=RO3S=SQ7|!#uA+!#u?E!#Zi%4wO2Q:K!#u&~!#u&`Q1LQ4x!1,}&3iO2S=T!x<$UO<Q:J!u@%!%NC%9HO2S=VQ9IO2!s<,8pO2S=W!%UU$=X!$NH&Q=W!v`&Y!s4$V!%]+%!#A;5L!#A;0MQ9f!$b^/!#@{+Q=7p+03j!z$~!z$M9{Q!%s=$=!#6>/B!%sB~!%sBS=Z!#DF~!#DFZ!#T@8S!#T%-<TQ=9!#=z$[!#T#Gx!#Sm+!#T3'!%:e-=\!#mkD!$qjD!#3G?<bQ!%Ko/!#Cfd<|Q<cO3S=]!#Qw0b!#Tt+=^!#k3f!#Em+!#o0+!s^C!$bI'7~!#Bn$!#Bi%!#R|`!#Rs3Q;pf4O2S=`!#R_'1O3Q!#RG%!,n:$Pf4!#Ao%a!#AhY!#Ab0!#AX&!#Ab-!$c/'!#AY4!&MH$!~P~!~POb!$c<~!$c<8!%;[5!$HP3!$~-C!%x-P!%vAC!%E+13!#JQ'cQ7|Q!%wfE!#_PB!so&!%w8e:GQ!%Dq/!tEG!%siW!$}s0B!%@^9!%s]$3!#t?-1!|l$O2S=d!%sd,4Q1LQ=d!%sd83!%sd%!%A%$!%sa%<h!%saF!$}u/!s+$!%sg-!$0U,Q3;!&kA$!,~c,!#<y+4[!%s{$!$~/-!#\@~!#\@3S=eQ=O!$8FOH!$8FXM!#rk3e!#rk0OQ9d!#rD%=7!xS'LQ4xf0!#C8'1VQ<G!#rP+O2S=f!#R:%gQ5ZO!&m7&MQ!-%na!&<D%4L!,n?14LO!,n7/3\O2S=h!,n/K4LQ3\!#nt%!sb%i!,n/'!#DZ~!#DZD!#5d2!&5RP!,nA,!uM%j!#KPAQ=hf!&5J~!&5JQ!,sp'4LQ!,sc&3\!,p]$=k!xM9!x:%=i!,sL%!,sA,!x8~!x8~!x8$=j!x8$!,sHC=k!x,~!x,VS=lO@Q6sQ6{!,rS%4L!,rN'=m!$TD~!$TD-!#pB6!#Jn7!$;9$NO2S=n!#h>3!$;%,M!$<I'S=o!#K+%!#x{9=nO3S=p!s`-!#Km&!#yF+7!$;g&S=q!$;3C!#hl+!s1%<Wf6!&;+-!%`7A6O2S=r!sY1!#LOD!#BB9!#B$@!&4U$!$W?+!#BUD83!#BU%:E!#BU%Q!%/9-!%^lx:CQ!$eY+EQ!&7X,Q;G!tA\80!%_O:9O6S=s!#OMa;?Q:d!%D++!sr`!#P31;?!uw,!s}B!#O[,!y8W!#^^%=!xo0!#lW$t!#|[$=u!yTN=u!#o;'!&4+'!$<4-!#lRZi2l4__x6!s4$l!#G1/!#3_:!#A\$:Kf1!%,8,=aO2!$eD$!#Fo/6!#Fo&7O!%54&9O!#}K&5f7O!#Gx&7!-@l%PQ1W!}~%v!t+&Mf8O2S=w!#_`'f6!#az$!#mV$7f8O2f9O2S=x!#_N+x!su&!sS$U!#HX$!#~,C!#mWHl!#HW-!%aR%b!#H@2!#S'$9!#mg'9!#HT-,1SfBp+052p+05Np!',w%72p+073O!#:~$!#Hi~!#Hi+Li2m2A!-8F$m!vX$7!-:G$=yQ<@Q=7O1S=zO6!wC&!#c>$!#d$%GO2S={!sU&|!wB,{!#GF%}Q=X!#cb7O!#cb0SQ9cQ!#}r$=7!&^k'2S=~!#}p~!#}px!#|_,!#|'f!#{VD!#zvD!#zIm=BQ6hO3S>!&Vf&S>!#CcA>0Q6gQ!#z0~!#z0$=EQ=FQ!#yV3=J!yf->2O2S>3Q1OQ>2Q!#y?dQ!#xQ~!#xQS>4!#xQ3~!#Jt$=~!#xN&S>5fYQ=QQ!#o07QO2S>6Q9IO2S>7Q!#nu&!~R%>6!&TR$>8!~18S!~11TQ9b!#S`5!2%M&Q=f!w^,!'7b$>9!tG$!#T$&=g!tC$9!#p/'!#Sk%=6Q=~!sz$!#33$WO2S>:!#ou/!s2-fIQ>5!#32~!#32\!#Gy$=;!#G4+S>;!#aO+!&#>Z;F!%^g$><!#3?o=C!#i5^S>=!uu3=`!xT$!%wr$Wf!xQ$S>>Q;PQ1Lf3!#=r%3f4O2S>?f5O2S>@O2!#i6RS>A!#i9,!$'kE!#i3&!#^]-!#z,~!#z,F=PeS>B!$:%~!$:%l<TQ;9O3S>C!#OR1S>D!#;`~!#;`@!#H-FB!#s[$>EQ7|!#:O,!#:K~!#5i%>@!#F''3Q1Pf6!#ql$>FO2S>G!{[T!$4Uh!#qu~!#quRQ1LQ>:Q3<O2eS>HO<Q=yQ!#El,>7Q!#EV&=}Q!#:@9T!#:@0UQ9a!$&/;~!$&/$=ZQ=bQ=eQ>4!#h~OQ!#h~XU!#h~3`!#h~0ZQ9_!#GO,RO2S>I!#GJ~!#GJ~!#GJ~!#GJ~!#GJE82O3S>J!#GJ'K!#GJAJ!#GJ~!#GJG!ya$LO2S>MQ1OQ>L!#GE~!#GE~!#GE<N!#GE2>I!#GE$>I!#GE+O!#GE=XO2S>P!#GE%Q!#GE2P!#GE%R!#4'7Z!#4'0[Q9^!#GEBR!#G@'S!#G@6S!#G@5>IQ=7Q!#G5@OfIQ>BQ!#6D6Q!#6D/!u?9[!u?1\Q9]!#6D:>I!#6D2N!#6DOX!#6DX\!#6D2!'3X%Q:]g03]SS>T!sB%O2O6!s$Wg03^4S>U!tD/!'4m%tQ9vO3O4S>VeQ>Vg03_;!s?$!tq'hQ:WO3Q!'6m2!'5V&!'6''!'6H'!sJ,!'7K&!'7x'!'8=+O!sS4!'9m&!':B'!';P&!sJ-!'<5&!'<m'!'=]+!sJ+!'>l3!'?n'!'@Y+!'<t'!'AF'x!sA4t!wL'O3!s$WS>Wf0O4Q!w;+hQ:WQ>WO4S>XeQ>Xg012=S>!$po$!,#O%6kQ7:O2S>Z!-PB66!-PB$S>[Q7=O3S>\!sG6>O2S>]Q7?O3S>^!sG6AO2S>_Q7BO3S>`!sG6CO2S>aQ7DO3S>b!sG6FO2S>cQ7GO3S>d!sG6HO2S>eQ7IO3S>f!sG6KO2S>gQ7LO3S>h!sG6NO2S>i!,R/,S>j!sM6PO2S>kQ7QO3S>l!sG6SO2S>mQ7TO3S>n!sG6VO2S>oQ7WO3S>p!sG6YO2S>qQ7ZO3S>r!sG6[O2S>sQ7\O3S>t!sG56~O2S>uQ7!u<$v!sh63O2S>wQ75O3S>x!sG67O2S>yQ79O3S>zQ65O2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2p+021Q>YQ>\Q?:!4EM$>YQ>^Q?9!4IH$>YQ>`Q?8p+01e!s4$bQ?7p+01a!s4$dQ?6p+01]!s4$fQ?5p+01Y!s4$hQ?4p+01U!s4$jQ?3p+01Q!s4$lQ?2p+01M!s4$nQ?1p+01I!s4$pQ?0p+01E!s4$rQ>~p+01A!s4$tQ>}p+01@!s4$vQ>|f{!s1$xQ>{fw!s1$zQ65fvQ1~!#vO$!s$?!w8,>ZQ2JQ!&wv'k!&wvehO!&wv?!sE,!&wv1!s?,<8Q!&w]K?;!'L9+4]O!xy$<O2O1!#3S->[!u\&!sT/5N!sT%=!sT4]!sT7!2WC$?>!sT4_!sT,95!sD4a!sr71!sr%?!sT4c!sr-!t85e!sr7L!sr%@!sT4g!sT-r!sD4i!sD-p!sD4k!sD-v!sD4m!sD-qQ56O1S?A!sL4o!t|7G!t|%B!sT4q!sT7J!sT%C!sT4s!sT-XQ8yO1S?D!sL4u!sL-s!sD4w!sD-w!sD4y!sD-!'S4,4cO1O!'OD%?E!s\&6!/mL1!s$7S?FeQ?Feg03`IQ?;!||%2NQ6u!&kG$aQS?GO2S?HQ!-ym$?G!$80'?<O4Q2NQ!sB/3\Q?=!s=54{Q?>!s=57@Q95!s=55<Q??!sT6EQ9!sk66oQ?@!sT6JQ8r!s=6MQ8p!s=6OQ8v!s=6RQ?A!s=6UQ?B!s=6XQ?C!s=51RQ?D!u-6}Q8s!sk62Q8w!s=66Q?EO4Q2QQ?!3$W$!s$BS?IO3S?JeQ?JQ>YQ1KQ2}Q1!6?^$!'>OS!s%~!s%&5fO1S?KO1O1S?L!'>h=?M!sC=!s$IS?NO1S?OO2S?PO!$#\$!%kq'@O2S?QQ1OQ2@Q!sJ%RO2S?!#K=$KQ3[!vc$!4Nn,cO1S?TO2S?UO2S?V!sO&!&x51!sq%!}X$X!t@0!#:>$i!#3[$!%2'$!s8'Q1QQ?MO1S?ZO2S?[O2S?\!tV';!t,$]!t,0]O2S?^!t,1X!t,-_!t,$X!t,/KO1S?`O2S?aO2S?b!sc1U!sc-cQ!%4\'!sc'LO1S?dO2S?eO2S?f!sc1!%ta,!-rM'!ss$3S?gO2S?hQ1OQ?g!'oN$?iO2S?j!#B5$?kO2S?lO2S?mO2S?nO2S?oO2S?pO2S?qO2Q>YQ2}Q?P!$b[~!$b[T!'Vr'U!&Cr~!&Cr~!&Cr}Q1!&IBm9y!$;nF!%O?+?rO7S?s!#lHH!'xt-!|i%t!sn+u!&JRH!#_,&Kf1Q!'I+$2zO2S?vO2S?w!'wr$?OO!%xP4bf0Q2}!y^~!y^]O4Q>YQ?SQ?q!s/$QQ?R!yr~!yr~!yrA!yoAF!$At/!&P`0!s`@!&#|-!$u-'2?O2S?xO3S?y!#sA'!ywPQ1LQ3df0O2!$;^'MQ29f1!t&&z!y{;{!'O:$+05Y!#4\~!#4\~!#4\~!#4\~!#4\2!#lv$!#4\'!yhK?yQ6gQ!#4K'!#4HVf0!51C%Q1OQ?z!#4B<!y|$!yH$!7%|%!yO~!yOY!#4M%VQ?pQ>YQ3[Q?U!#>]~!#>]T]!$_q'+05:!}'~!}'~!}'~!}'~!}'=!$`M'!}'K!#>[/T!&nQ+!}3Y3\!}3&f1!st$!}283[!yO~!yOa!}'&XQ?oQ>YQ7dQ?W!}'~!}'M;vQ!&e[6Q!&e[~!&e[~!&e[~!&e['1!$6Y6;gQ;:!%Y#<!$>qD!'=lD!$'3D!&CX,?uO!%T_v;MQ=!&to/!&u6$4O2S?{O2S?!/in$f3!#;j0!$>OI!s+$!$Td%!'75KUp+07;!$5h~!$5hR!~M&\Q?n!s/$YQ?[!#<R~!#<RS!#Y7&!%Wk$TO2!&y1/7;!~]~!~]~!~]~!~]$!{r0!&q@:!%7v$!'+z=!%,+D!'';D!%7[D!$KG:DQ85!#=ZWZ!#=Z,O!%'Gt;oQ;qQ1Kf7Q!'%Y$Of3!tC$!#3IK!%&Z2!#ap,7@!%&X$!'%iN!#3U~!#3UX^Q?mQ>YQ3;Q?]!#I%~!#I%T!%D=0E!#>|~!#>|~!#>|~!#>|1!$NZ5uQ=[!%q$Ix!&2_/?}f1Q!&2_];DQ<^O7S?~!#3~C!'SfC!#3W?!%D[$!&1%+@!%nDC!%CpD!$rf,!#A%&!$B{cB!$po=Kf5Q<iO2S@!%nh$Nf7O2S@!$pC&4f5O3Q1LQ!%^Z'!'R#$@3!%n\'!#AO;!$CFO!#Aa-3;p!%n`C!}X1p!%ni6!vA%!#5I~!#5IRbQ?l!s/$_Q?a!$MF~!$MFW!}w+<U!}lJ3Q!'C[2!#>JCy!}$`!$|N17~O3S@!&p0&!|iN80!#>4Y!|P0KQ;rf3O2S@!'IG$Vf2!$yN-1O2O2Q;pQ;p!#>4L!$aw2!&5{/!#=f'!{H&!+6J-!#:6~!#:6~!#:6}!#:02M!#FG6S@6!{E9!{K,!#:9+@7!{ZV!%Lm<<y!ztE!%Wwa!&c0$!&&p'!#GPU`!#GPh!#9u2Kf3!#^?$!&%`$Q;q!#9i%2f3O3!#GW%`!#GWTf!&$sA!&$i1!$kB~!$kBR!#8t%fQ?k!s/$cQ?ep!,0W$!#[y~!#[yk!#AK$OQ;gO3S@8!s=46!#PY%!#DD<!&5jD!&4[D!&4<D!&3\D!&2n,!|7Md!|72!#]Cs=1Q=2Q=3Q=5!'mU$?d!$^sY!&2/gO:!uD$!|I~!|ITjQ65!s/$hQ?i!#]9~!#]9W!+|_,@!#TZ-O3S@9Q1`O2Q@9fK!#s%~!#s%~!#s%~!#s%q!,'@/8E!#q}T!,&@$Of1!w}$!}$4b!#ZO'@9!xD~!xD[O4!$Sd7!$<y-g03bYS@:!$SV%l!$SVei!$SV@i!$SV:!s?,?g!$SVL@;Q8oO2S@!'/e%@<Q?OO2!$CB1@:Q@;Q8yO2S@=!sO&=!sO>zO2S@>!sO&>!#xY$!sO8{O2S@?!sO&?!sx>~O2S@@!sO&@!#bw$!sO798O2S@A!sO&A!sx=99O2S@B!sO&B!#CG$!sO8:O2S@C!sO&C!#:_$!sO8;O2S@D!sO&D!,:g%!$P<7S@EeQ@Eeg03c]Q@!&=U$u!%[c$O2S@FQ6x!%[q%8oQ?OO4S@GQ2NQ!s@0y!s@&H!s@4zQ?TO4S@I!s@4{!sZ&J!s@4~Q?ZO4S@K!s@398!sZ&L!s@49Q?`O4S@M!s@4:Q?dO4S@N!s@4;Q1!sZ$OQ2QQ@FO1S@P!zd5S@QO2S@ReQ@RQ1~Q65eQ65eg03df!|{&m!|{fj!|{Aj!|{;!s?-!$HZ,!-Zn'6!-UA$!}<KQ@PO2S@SeQ@SQ>Yg03eoS@T!$jv%l!uf&n!uffk!ufAk!uf;k!uf8!1~r'6k!ufPS@UQ6xg03g7S@VQ2LQ9FQ!,3:$9IO3S@WQ2SO4S@XO4S@YQ1KQ!v+-!sc$Q!s^,w!s^,Z!s^&[O4S@\!s^?K!sP&]O4S@^!t0A!,1v$!t0%_!s^&!{%$a!s^B6!s^,b!s^&cO4S@d!s^B2Q1!0om+3S@e!sc&fO4S@g!scB?!tC,h!s^&iO4S@j!s^?J!sP&kO4S@l!sP?N!sP&mO4S@n!sP?R!sP&oO4S@p!sP?Y!sP&qO4S@r!x]B!,2s$wO3S@sQ6!u#$tO4S@u!v6BG!vs2v!sc&wO4S@x!scE!0SF&RO3S@y!sc&zO4S@{!scER!,2s$@|!s^&}O4S@~!$T@$A0O2SA1O2SA2O2SA3O2SA4O2SA!sD$6O2SA7O2SA8O2SA9O2SA:O2SA;O2SA<!$T^$!#uM%VQ70!%%&$A=O!%Tj&70!&:#$;R!'>S~!'>SL!#Nn+!#F&2!%g,01Q:9O4SA!%G]D!#[7U!$JO%!&N'$EQ:NO3SA?!#dQI!t$F!&b'/!6VV&O3SA@!t2380O8SAAO8!tDC!%J<=<!$M>Q!&+a&:?O3SA!&Pr'ACO8SAD!#T@M!#fi-!zA&f1!%`'%SAEQ68Q;r!#In$SA!4pX%Q!#g-%!sS$!%+}%!#J:%SAG!#TE9!#fp,70f:p+05WO!,V|$!#JJ~!#JJKg03h=SAH!,c>'AI!6^\&YQ53Q1MO3SAJO1SAK!s<'ZQ1VQ1PQ53Q70O2Q5`!sd,L!,n<+SAMg03h^SA!,dD+AOQ61!#EW+A!&#6%AL!sE$!vm,Pg03iESAQ!s`,RQ1O!t`&2SA!$eS$!s7$!sk%LQAL!'DA$!sk+Tg03ilSAU!sk,VQAJ!u=&70!uS$!sS'Wg03jRSAX!sS,Y!sS,ALQ5Z!sS,Z!sd$!s=$1YQAH!xN$4yO2SA[!v],4y!v]&\O1!s9%!#Z$$V!+>C%50!s^-]O2Q5a!v\/^QAN!sG-!$f$$!1'K%A`Q1KQ5{!uy$a!s:$!un,aQAQ!s_-bQ1O!tZ&!#Iu$!s4$5a!vT%!12S$!sd-cQAU!sd-dQA\!u{']!vP0eQAX!sO-f!sO,5ap,1S!sP,g!sa$Y!t:$Yf5Q5sQ6SQ!0|<$!u1%QA`eO1SA!%,I$!,WS%!sA%SAif=!sY0!yA%Q61eSAjO1SAkQ1KQ=wQ1Of8!x&&lO2SAm!#9,%!#8y-!#8sF!+=v$5[O2SAn!+=v+5[!zl%1MQ;R!vO,o!s/'p!+=v/5[!+=v3Aq!+=v0R!#VZ/:SAr!#:8-!#oVE3!$w:$k8SAs!s1&aSAt!s1%lBSAu!%bN&Av!'82$Aw!#f6&7!'8n/!x2%x!&ud$AyO3SAzO!#fI4SA{!#p]=!%{O2!s6,;hO4O4!#p{-!%|+5@7O4SA|O4SA}!$`5v!+Yd-3@O2SA!&s$'B0!+&f$B1!#:lC!s=8g03l`SB2!tcUA@Q:dQ6f!#h&&6SB3!#;ZHA?!'\_+!#{z$A@!#{z$B4QA!s-$5!$Q?+!#=;X!+`iH;EQ:0!&hs%!$j|'B6!#=sJ!&Z519IO2!ss%!'6a'SB7O8SB!#tOm@5QAJg01jESB9!}w&B:!#4n%1Vf3Q4UO2!#;/'f2O2SB;f4O2SB<!#50&Q1Kf6!#F+$f3!,5l$!$^w&!s:&!#F?'!t1'!5d14!#uA>2}Q1OfG!#5&$B>fGp,1SfHf>fMp+05^O8SB!0~\$>i2n6__sat!$=a$ni2o7!s6$!,p?%oi2p!s7&!&]5$pi2q!s7&!'Kt$qi2r!s7&!#cS$ri2s!s7&!+%n$si2t!s7&!#@Q$ti2u!s7&!+1K$ui2v!s7&!$$L$vi2w!s7&!#w1$wi2x!s7&!tx%xi2y!s7%!112%y!s+$Li2z2H!s8%zi2{2H!tA%{i2|2r!s>%|i2}2q!s2%}i2~2H!t2%~i302H!tO$30i312H!tl$3!uo%{i322H!uH$3!up%4i331q!s7$3i342H!uv$34i352H!sI$35i362H!sg$3!ua%zi371H!s7$7!#e3%!#L;&:VQ@UQ8sO2SB@!&Gu'LQ1VQB@!y&,O2eg03mDSBAQ@UQ@WO2eQ2Lp-0g03nISBB!#NK%@XO3g03nfSBC!#Nl,g03ojSBD!sL-SBEO4Q!sv%BEO2n010!s#$20101eQ@YeQ>YQ@\QA<!#N>04!#N>$BF!#N>+4!#N>4mQ7n!#ND%!#N>~!#N>Q!#N%~!#N%+^O3SBG!#Lu2!#Lp/!#KJe5U!#AF$!#K;&!#JxG4fE!#Jx~!#JxWQAH!-0G'BHQ!#J]+V!#J],4!#J]%!sN'I!#G#,BJQA!-12+BK!#JX/B!%Y#%BI!#JX0BLQAQ!s[,MQ!#JH-!s[%LQBI!#Fr0BNQAU!s[,O!#JC,4!#Fq-BPQAX!sN,Q!sN,BIQ5V!sN,R!s_$!s=$1YQA[QA^QA_QAaQAbQAcQAdQAeQAfQ!#GA0QAhQAiQAkQ!#F9[AnQApQAqQ!#Dz@!#E$-!'We5g!s/&A!#In$vQ<MO3SBSQ;6!#dE%!#E]'Ay!sR4QO3SBT!s=&BS!s{'6!#EG%Ax!'+A$BUO3O3SBVO!'Vp-!#E@'BW!$6w>!#Di/5Q;hO4!'V:'!s=-<O4!s?$!#EM4!sQ3!s63<W!sa&?}O4O4SBX!#3jY!#DCV6!#Hb+BY!#DN3Z!#B5H;E!#DN2B!'<<'1Q3?O1!#BF$!s8$4RO2SB!&fb-SB\!#DcYB0!'>7$B]!#GsXQ!#G$JBGQ:dQ!#FdM!stA[!w00!#]mZGQ!#Fx/B7O8O8SB^!$Nh~YQA\Q!#FF+_!$;r&!#Vj'f5O2f3!#6[-`Q=2Q!#Fp-4Q5!#Fp/3!&`h$SBa!#Fm+!s|$5Q1MO3Q1Kf:!#Ff%5!#Fz55!#>{+SBb!#Ft-SBc!#G'1!$4>Bk!#G=4B>fAfGf@!#G7%F!#G9%2]!#G>$<SBd!vw$!#;Q$n!s+$o!s+$!&>^$q!s+$!1LW$s!s+$!1P/$u!s+$v!s+$w!s+$x!s+$!#Ek%!s+$z!s+${!s+$|!s+$}!s+$~pB2130p!#EA,p!#E;,!s2$!#E0%!s+$5p!#D|,p!#Dw=wO2SBe!#Dw1e!#Dw/!#Cz%@Z!#Dr'Q!#Dm+[O3Q!#Dh/Q!#Dc+[O3SBf!#Dc+f!#Dc5\!#Dc$^QA;Q>YQ7pQ!'#<$!xK%g!$2d~!$2d~!}f$!,sF,!#D<F!&Ku'!$2rN9|QAE!{N4b!%Cd/WO3SB!1W5%!s+$!$8%~!$8%~!$8%8!#?~9!xO66WQAo!xO$!'q?<!xUU!%C,J!&RH$!#Vw,i!xXP?!1jk$Vf1!&O=$!|0%j!xj8!%Bp+ZO3SBk!s{$>!wJ-]!wt-!x-%!xF%!xp~!xp-!'Li1!#4F6pO2SBl!#pE%!#4F&l!up/m!#4I+9K!#4I6]!#4I=]O3SBn!#4I+n!#4I5^!#4I$aQA:!#R-/!%zZ$!+nI1kO1O2SBo!#I6%p!#6P1p!#yf~!#yf+N!th57:!th%q!th$!#LQ&q!1h0/!uG67<O!&EJ&!$I`0!|e/f4Q6UO1Q6Jf8!-Fk$BrQ6@f;!s3&sQ6Ef>!s3&tQ6;fB!s3&!$xZ91!%+<7!#hb'7O!'^HO!#H@&4Q;<O4!'NI?4Q=\!#HZ$v!#UF~!tj$!#GM$dO2SBw!'ti$Bx!#UQ?!#DTP!tWC6gQBw!t>'!,sw/!t6:!%/TD!#F-:I!&dk0AC!$QUgB!,AA=!#X;&!/a[$!#X:,1!+ua&4O2!,sw$KQ;P!&_U'P!&_U$!se'4!#|q/!#E%Q!$|-3!%+R&C!%+R&!,@u$!%86',1S!sH-!}D8C!}D+f8p+05Tp+05Xp+07>!']o/^!#6|,!#76$!#7H$!#7`$!#7~~!#7~+LQAHQ!#5`%!#Z:+!#614l!#4G$y!#ZR+50QBy!#6@%z!#Z]$!s6&!#J}+QAN!s;'!#ZT/5`!t16m!t1%{!sz&!1xY%B|!#5-/QAQQ!sI&!#Zq/!sx8n!sx%}!sx&~!#[<%~!#[</QAUQ!sI&!#Zf+!#9,7o!su$C0!#7C%!#[V'QAXQ!s<'!sh,!t_670!sh%1!sR%C1!sh+50Q!s<'!sb;1!yl+Q!#\:~!#\:R!#\=;!#8d4!#[I-!#yL$!#8oV!#ZA24!#ZA&!#9%0;hO!$k9C!#W?~!#W?$x!#W?Q!#VK<!#v8EBwQ;@!&p]%!+vq5!tAQ=sQ;J!#Wf3!#Wai!#8d>YQ=E!#W7/5f!{Z$VQB;f6!#3b,1Kf8!#Vc'?{!+x/,Kf:Q!,Rb$!sD$4!#v}2!#8rQk!#8x8!#9v$!}R$I!}R$7dQB>fG!}o-!%6/1IO1!#w[$ffp+07D!%#b/!#WB~!#WB~!#WB$93O2SC2!#Gp0C2!#WB7_!#Iw6`!#Iw=`O3SC3!#Iw'C3!#Iw5a!#Iw$dQA9!#Iw25S!#8O$C!#u2%C!-42'QC4!#Ibu6N!tA'!#;5&S!#I8-C!'@d1!#X=GBrQ6@QBsQ6EQBtQ6;QB!#ub~!#ubI<3O3SC6!#ub~Vf1!+4u$!#ubQC4f;p+05X!#ub/!#BQ:!#SQ~!#SQ2!#uh$!zR'7!#uh,S!#B<+C!#uh&!sN'8!#f3,C9QA!yz+SC:!#B:/C8!#Ao$C8!#Ao/SC;QAQ!s[,<!#Au/!s[%LQC8!#uh0C=QAU!s[,>!#@n+C!#uh/C?QAX!sN,@!sN-8Q5!$=Y+CA!s_$!s=$!#uh~!#uh\!$:7,!$94D!$85Z!#?#KC6!#?#:!$4sq!$4b05RO2Q!$4N,!$3uNQ!$3P&!s+$!#:t~!#:t~!#:t%6O2SCB!#:t1B!#:t7b!#:t6c!#:t=cO3SCC!#:t+C!#:t5d!#:t$gQA8!&YR%Bo!wl$!+I?+QBy!&yn,!tc%!xU$M!#;N+Bo!u4+Bo!sT2!%+d~!%+dP!zR1!%6-3!,z06;iO4SCDO!%I;[CQ:@!#GJD!&ypD!#YL=!'ZO-<gO!%U^v1KQ;wf3!%56%KQ;p!#X{$!xk$>?!#Fv9!}{>!#Fd+!#X^&B!#X^/!#XU,BO!,93/5!#o+$p+07=!&p~~!&p~S!#o-~!#o-^!#Lr5!{b-!%ix~!%ix+!#Q,<!#Oj/!$I9F|!'5d$CE!#pN/!#b$~!%j}+f8Q?!'<b+>?!#5@1!{kL!#aQ9!#OW,EO!%^Y%!%k69E!{{-fbp+05Zp+07@!%4{/!#r<~!#r<[!#8p$MO2Q<@QB!8~>'!#;_22O2SCF!#D[%!#;_&F!#:#3!#;d'e!#;d6f!#;d=fO3SCG!#;d+G!#;d5g!#;d$jQA7!#OZ3_!#Ea%H!#OZ%I!tu,H!#OZy_!#OZ/_O2SCJ!#O],H!#O]~!#O]~!#O]4AO3SCK!#O]~Vf1!+}O$CLO2SCM!#OcQH!#Oc~!#Ocd!z['N!#Oc,_!#Oc,H!#Oc%!sN'O!#Oc-PQA!z'+SCQ!#Oc0O!#Oc%O!#Oc1RQAQ!s[,S!#Oc0O!#Oc%O!#Oc1TQAU!s[,U!#O;,H!#Oc/VQAX!sN,W!sN-OQ5_!sN,X!s_$!s=$!$FM~!$FMb!$D`,!$C4D!$@lD!#h4~!#P3$K!#P3;!$>l~1YQ!$><7^O2Q!$>',!$=<`Q!$<n~!$<n~!$<n59?O2SCY!#P\1Y!#P\7h!#;v6i!#;v=iO3SCZ!#;v+Z!#;v5j!#;v$lQA6!$/K5!,124!9Gn%U!$/Z+C[!~C&\!u<2\!$/Z|N!tk878!tk,!s2%SC]!#<o-C]!$/]4!sl5:!sl-!$0K$C^!#69/!{+&!#==Zp!#uuC!+g>'!%Wq+6Q=8!#uu7SC_!#Rt1?}!+9}-!#ur&;<!$Q0'O4SC`!#>R~Q1!+}]02vO2SCaQ<bO3!'fR$Cb!$/X~!$/X17|QCa!t>'!-MFF!%wDD!%vMO!$/^+SCc!#6x|!}r+1Vf4f2!&Sg$SCd!#jE-<kQ;OQ!%vB%!#B5&5!$/TASCe!#7JR!%vM%!&$],,!+:{'CO!%Z}&!$/U+!}<5C!}<-!s2$SCf!}<$!%-h$H!$/g'<!#VV$!#v6-!#C\~!#C\O!#5r%!$/l/!#6R4l!#6R,!$/{$CgQ!$/{-Cg!#6a%h!#D3$!s6&!$/{0!s;&!$/{5!t@5m!t@-!$02$Ci!t1&j!#D\%j!#5I/QAQQ!sI&!$025!t/5n!t/-!$0A$Ck!t/&l!#E0%l!$0A3!sI&!$0A2!t+5o!t+-!$0P%m!#86%!$0P0m!sw3!t}9!$0S$!z'&!$0_%n!sa%Cn!$0_/!s<&!sq>1!sq-!s2$SCo!s[+!#F^~!#F^_!$0q55!$eS2;gO3SC!+$T6!$10&!#:;5q!$15E2!s626Q=rO4SCrO4!+$2-!#:t'<Vf6!sY4!#:y+s!#fwYB0Q;GO7SCt!#Hk~1YQCb!$1yh=s!#_eFCaQ!,>J&!&`@6!tA:!&2pO!$2#&SCu!#Jya!'|HH<k!#K#-Q1Vf6f4!$bd$SCvQ!$26$7O2SCw!$29-9!#Ep$f6Q1Pf5!+E+%!$b9's!'|Y$6!&3<$<mQ=vO2Q!$b>0!#;V&x!s;2!#;\B!'{R3;!$25%!#3B,!%oi/I!#;j'!$2?'p!'{J%70p+07BO=SC!#L$$!#Lv~!#Lv~!#Lv/HO2SCz!#J`1z!#Lv69J!#Lv6k!#Lv=kO3SC{!#Lv+{!#Lv5l!#Lv$nQA!-]x&C!%Z4$!#vT,Cg!&03$!#vO8C[O2SC!8-a%!sd$!sR'SC}!#vP~!#vPPQ!#8B=@8Q=!&Y14SC~!#n:M!#4Z980!'q#$D!#3^C!']`E!']>N!#J;E!+x`+D1O!$QXeSD!#OM7KQ1Zf4O2SD3Q=2!'\O&!yR$=JO!$Pz_SD4!#H@&!#H7$Up!#wF&X!s0'!&?]-G!#w7';p+07<O:SD!%'f~!%'fQSD6!#wB~!#wBb!xE1!$Kc6>C!|T5D7!$$L<!#TQ,!#@}+!,+M'D8!$hQC!&JOe!,S}D!'s0J>!#x70SD9O8!#bS~YQ@1Q@2Q<lQ!,P7%!'f+$W!$Hpk!&IT:!|u$E!|u+E!|u2J!#x4&6lp!$ZI$SD!#x<~!#x<iC[Q1MO2SD;Q<@QC[O1SD<!#xB8GO2SD=!sU&>O2SD?!wG&D=!#;G,D@!#=V,N!#=V6m!#=V=mO3SDA!#=V'DA!#=V5n!#=V$pQA4!#cN5C[!+4N,DB!#Q@$DC!#?U0DC!#c7~1VQC]!tT/D!#O|%!tx$DD!#bx4C^!+1s1!#b^|!#az,!#aP~!#aP$Cb!$+>$DE!#a:?!#^i~!#^i'Cd!w&,!#^f-!#^0~!#^0$C!+7A,SDF!xO$!#]q~!#]qr!|T&!#]q/Cg!uJ/GQ!#]Z-D!%P9%D!#zg%!s6&!#]Z0!s;&!#]Z5Ci!t%/!%B8$SD!3jF%DJ!|-0QAQQ!sI&!#]C5Ck!sp/K!sp&!%f#%DL!#]+3!sI&!#]+2Cm!sm/!%a0$!#\m1!s<'!#\m1Cn!s`/N!sJ%DN!#\V-!s<'!sZ,o!~j2Q!#\<~!#\<e!#[?,!#Z/D!#Yh~dQ1YQDE!#Yh:!#WX~!#WX<Cv!x=-!#WK,!#VW`Q!#Ug~!#Ug~!#Ug6QO2SDO!#=81O!#Ug7R!#?76o!#?7=oO3SDP!#?7+P!#?75p!#?7$rQA3!#?79RO2SDQ!#3F%R!tx2R!#?2?!#>N%k!sk&!$`h/DS!#>I5n!sP&T!t=&U!#>J1!#VK~!#VKJ!#?-~!#?-982O3SDV!#?-~!#?-LR!#?%~!#?%:!y+$W!y+$fD!#>|C!#U-~!#U-D!#>|-!|F%!#>|3!uE$XQ!#>w/X!{Z&Y!#>w%!s6%!#>w1!s;%!#>w9!s|$!%|%%D!%v$%D!#wA$!#>r/!sI%!#>r2!}U&SD\!#>b%\!#>b4S!#>$2!#>b'!tJ$!$,\&!#>]0]!s[3`Q!~?&QDT!sP+DUQ!#>E/R!#>@~!#>@~!#>@~!#>@DV!#>@~!#>@XR!#>;~!#>;~!#>;~Q@U!+>B$D^!#<A1^!#>;7Y!#>;6q!#>;=qO3SD_!#>;+_!#>;5r!#>;$uQA!&=a$KQCJQBgO!&,{$L!&@}%2SD`Q!3~M%40GSDa!t@+7G!,j{$6kO3SDb!#VOs!#cViQ1!&]4m80Q?r!#yP-!$6l[!-NG+DcQB!%R1E!|c$KQ1ZQ?v!wk%CMQB!4080!,Wh%p+05ZO!0`pF!#_l~!#_l?Q>YQD`QDb!#s<~!#s<J!y64!#ho%!y;+!x>@<AQ7|Q=R!#C$&!x4:QD`!,3;~!,3;Rg041GSDd!~,+!-3E$!#wj~!#wjLQ!%\:bD!#G7HbSDe!t=&9|QCM!#:53bSDfQ!%[^~!%[^~!%[^~!%[^~!%[^5!#L|$<BQ<[O3SDg!$jD1!xYIh!tu&!%[l&QCLQ1m!#pO2!xi-iQ!%[]~!%[]dQ5ng042VSDj!,Hr+K!#?4%!#Yr$!+f~$D!,CK,DjQ2BQ1Lg0430SDl!,Hw7KQ1mQ;\!,Hl~!,Hl~!,Hl17|Q<[!#7EC!,CZ~!,CZSSDmO4Q1=!#Bk&_g01aTSDnQ1<f0O2SDo!#OJ%oQ1VQ5_Q;TO2SDpO2!1b0$<f1g043RSD!/TZ&5_Q!se%1O2SDrO2SDs!sh$rQDpO2SD!/T\%!s<+!s~%!$8Q$O2SDuQ:nQDsQDt!sJ4!-?T,mO1SDvO2SDwO2Q:pQDsO1!-@&@DrQDr!,O~%!tg%xQDpQDw!/bw9VQ!/bwDV!sS&!0'04<?!0'&3DyQ5_!s%$!#Q[$_O2Q;TQDvQ;]OBO<O6f0O4QDu!{u~!{uM!u@%!{{3!/DJ[!#@k@BQ!,E3L!/yB$Dg!$Ax5!tIV!'r'$!/zh+Dz!tLG!-no,!#RPH!yk'!|2$<D!+&P$Of1Q1VQ<D!#6>%{!#Nc$KQ1L!/>D$!-=^$1Vf1Q31!|/%!#R24f0!}$&IO2SD|p,1SfGO!'#Q~!'#QQi383Hx!#R;$8O2i392HxpB0139!|V%O8!'#a2Q!%m{$5^O2SD}O2QBm!#3=%!#P6%Q!#P1,2JQD}O1g01ZaSD~Q29Q4w!-<H%!#PH%!#RG%!#R#/@sO4!#RO4t!#RO=tO3SE0!#RO'E0!#RO5u!#RO$xQA1!$@M3!$@P&DG!#T&%!uf-!#tv'E1!uX3mQ2Jf0O1Q!uR%!#<b'MO2O1SE2!uZ-!vn$M!#Sp&|!t;$B!t;-!t'5!v]$C[O!+i&-6kO3SE3!#Sr~!#Sr^p!$8GD5Q=<!$8G'!$fQ1R!$B96O3SE4!#5<'!$86D!-f%D!$AtD!$86O!sH;!+xVCD!$8rB0!$8r0E5O!-c2]!s+$!+wx<<jQ<k!$8m%!-at0Q<qf7O2SE!,m?'QE6!{}/7!$Id'1!$9::!#m:I!'R~,!$97[p+07?O;SE!/lv~!/lvcQ>YQE1QE3!#H/~!#H/~!#H/,fQ7|Q6h!#H/BE1!#H/~!#H/RQ!#XI,C[!#Ls'!$G|~!$G|t!$GV,!$G#~!$G#YE5!$FRlSE9!$FUG>!$FMjSE:Q!$E_~!$E_dQ5nQ!#UO,!#>c&!#UT0!#7L+;!#UY4Q!#UT8!s95!#U^~!#U^~!#U^4!#4UE;!#U^~!#U^SE<O4SE=!#Ua+CgQ!#UR0CgQ2B!xm+1SE>!#KV%!2Y5$Q!#UW'Ci!#Sd$E?!#Tk+CiQE>O2SE@O2SEA!#Eb%!sG'DIO2O2SEBQ:nQE?QEAQ!sc2!#Sy-!z&&1SECO2SED!#UU$E?!#UUHDxQE@QED!#UJ_DyQCiQCi!#Tw%CiO2QE>QEC!09KQ!{i7SEE!#Ub,E!,Lt~!,Lt^1YQ!#GV,!$Y2-Crf2!&7M$!%Zp4!$ry$SEF!#VCv!%-l/~!%-o&uO2SEG!&Wi'1cO2SEHO3SEI!#VrS!t&%EI!$ML$EJ!#W$5!uEm!#A#$!&8/'SEK!,toG!sz@EGQ:d!-_{+!sr`!v'&H!-p#4EG!-E-+EL!t3`!u{%EH!su+M!#L]Cz!x8M!-=n';?!#la$EN!1^4/!s$%SEO!$-Tg!|S8!#Lp%VQ1Vf0!$v9'EP!#[g/EP!#<Q-Q!#T{&<!%a?%sQ1Yf6f4O!,sa&6!'y9-!1m3%LQ1M!&;k&1L!/0z$Q1Of6!%3>$=L!#\M1!s+2SER!#@jKl!#M}5!#Ms&!#M}-!#N9%D|!#N$'fG!#M}7<SE!#:}$!#;s~!#;sKp!#]^%p!#]X4D;Q!$`-'KQ!$_h/!x-,T!#Z-DD>O1Q!#Zw/!#]S3v!#]S6w!#]S=wO3SEU!#]S+U!#]S5x!#]S${QA0!#\2%!#TM$DB!yY%DQ!#]O1!#D/&RO2SEV!uB9B!#\J5W!#\J~!#\Jq!#[^~!#[^~!#[^A!#6vE!,uL+EX!#\3AJ!#{r0!#\0~!#\08E7!#[~/!zO$Y!#[ykQ!#[-~!#[-iVQEW!#MW~!#MW~!#MW282!#MWCV!#[-~!#[-^D!#M='!#I2~!#I2M!|T3!%+tO!%+U~!%+U7EXO!%+$fEZ!up6!%'v4>2O!%'v`E[Q!%'7~!%'7R!#b6~!#b6~!#b6~!#b6X!#LkE>0!#Op%\Q!%{V4!#bnh]!%&EJ>2!#E:-^!#b~k_!#b~~!#b~f!#]L-DG!#]L1DGQ!#]?;DI!#]?%`!#\Z+DI!#]?%aO2SEb!#Hs%!sG1!w,+!#]L$cQ:nQE`QEb!sO3!#]7$d!#]7%`!#]7LaQEd!#]7bDIQDI!$4\&I!#]7'!#\L0c!#\L~!#\Lk!#[uxEJ!#[FZJ!~T$!#[C4!#U~~!#U~$EQ!#Un0Q!zK1Q!#TSTQ!#S`~!#S`m1!$2:,ET!#Ia'D=!#Ia%e!#S[-!#Q?8ET!$/i+R!vW-!$2B?y!#Sm6z!#Sm=zO3SE!'/Q+E!'/Q6{!#Sm$~!+>h%!#Sm+QO2QC}!#Se+!5iT%Eg!#S`8Q!#S`5h!#S`~!#S`~!#S`~!#S`~!#S`X!-%b'EiQD9!#S6~!#S6:Y!#S6/!%Rl-!#S3~!#S3~!#S3NgQEh!#S3~!#S3~!#S3+82Q7|Q<c!#S3Cg!#S3~!#S3_Q!#S3~!#S3~!#S3~!#S3Li!#S3hj!#S3HL!#S3bk!#S3~!#S3~!#S3~!#S3~!#S3~!#S3Q!#G]$SEl!#S3{m!#S3KL!#S3-n!#S3ko!#S3~!#S3sX!#S32X!#S3=Z!#S3%p!#RA,Z!#S3%qO2SEr!#HK%!sG1!#S31sQ:nQEpQEr!sO3!#S3$t!#S3%p!#S3LqQEt!#S3cZQDZ!#S3&Z!#S39s!#S3~!#S3~!#S3e!$-x'82O3SEu!#SAZu!#SA~!#SA?!$%}%RO2SEv!#SL0v!#SL~!#SL~!#SL`eO2QD@!}l&!#Pp8Ee!#S9+W!%AN$!#S4?|!#S46}!#S4=}O3SEw!#S4+w!#S45~e!-6FCg0449!t0/!+[9$!t3$O2SExQ@XQ2NQExQ@[!s/']!s/'`!s/'c!s/'f!s/'i!s/'k!s/'m!s/'o!s/'q!s/'t!s/'w!s/'z!s/'}Q2QQExO!-%8ASEyO4SEzeQEzQ8KQ6uQ6uQ?GQ1YO2SE{Q27O2SE|QE|Q6uQ!s7$p-0f0!sM+p-0f1g045BSE}!32x%6xQ1=Q27Q!-JL'8Np+074!+XBd71!+XB?!sE-!+XB0!s?/!+nQ,!5Uo'71!+XBOf1!/&&%1f!1v,$3:1si3;1kn200112f00012113:13;!s:&3!s:&2f12h!|5$3SE~Q6x!vv%Q6x!vq%!+Y3$O4!#Ya+SF0!xG$|!sS7w!sS41!sS=pQ4UO4Q4OO4SF2!sN?5!sN$KO4SF3!sN<93!tK44!sS=6!sS45!sS=2Q1M!sS16!sS=?!t$47!uR@R!uz+8!sN@^!uz+9!sN&!s/+!tT6H!tT4:!sS=G!uV4;!t13!tk+!tC?Q!tC4<!tC@!#9p%!sX0=!tHXX!tH4>!tH@R!sS1?Q2QQE|O1SF@O3SFAO3SFBO3SFCO3SFDO3SFEO3SFFO3SFGO3SFHO3SFIO3SFJO3SFKO3SFLO3SFMO3SFNO3SFOO3SFPO3SFQO3SFRO3SFSO3SFTO3SFUO3SFVg046GSFW!3@W&V!+K;&53O2SF!uN$2SF!'PH$9Q50Q29Q3!#uF-F!%Oy%F[QFXO!s@0\QA=!#Va'E>g047RSF]!#Cs%E>O2SF^QE<!+M7&!sn%_!%R-'!$?g$!%Q|&!t+$!6W5%!sP%`!&eT,Fa!+L|&!sB%b!%Q|/F!6L%%F`!%Qf/SFc!+Ly&!s\%d!%Qm/!s\%LQF`!&eV0Fe!+Lq&!s\%f!%Q4+FX!&eW-Fg!+Lq&!sO%h!sO-!u?$!sP,i!sa$Y!t:$YQAIQAMQAOQAPQARQATQAVQAWQAYQ!+Pj3Q!wH+j!%U`+F!+T2,F[!%UJ$!sN+k!vV/lQAN!sA,m!vU1!2&I%Fk!vU2nQAQ!s[,o!vT1k!vT&k!vT2pQAU!s[,q!v&-[!vS0rQAX!sN,s!sN-kQF!+Sk+Ft!s_$!s=$!%TtZfEQAjO1SFu!uk+f!+w3$f@!ui&SFvfM!sL&w!sL,H!sL%H!sL+x!#Ki%!#K]-!#KWF!#KQ,!%RU;!s%+!+1G1!&J4+4Q1YQ6nO2SFyO3!&J\2;g!sQ-!/Kj'!+1Z5!sn%8YO2SFz!sc,!+19$!+1;'SF{Q!$w\2!/N/$OO2SF|!s:&!/N8'<Q!s/&CpQAy!tM,!$wl2F}!$W<7!s+6wQ1Yf8O2SF~f9!&1d,!s2;2!&La79Q<W!sO$!s=3=r!#FZ$f1!tQB9O2SG0!tE;SG1f9!$YF$!+RP2!tB5!sw%7O2SG2!#H&&SG3!#P`C!s=9!+2bJ!$Y`%PO2SG4!+2m>19O!+2m/`O2SG5!+2m-G6!#]KB!#R\9!/Mt9;O6SG7!u5G1:O2SG8Q6gQ!+hU'SG9O7SG:!tbD!v^:!%^PI!1'J-G4!+RD$6hO3!+T$5;?O3QG8O3SG;!vT-!'9xZ!#u@E!xK&wO2SG=!#V/GG=!vc0O7SG>!v`~!v`$!vZ+N!vU883O3QG=O3SG!/qh'8!vR~!vR$4YO2SG!yb,A!zc;<O6SGBO7SGC!vF~!v@'!v;'B4QG@O3SGD!v0L!t&A5!+:x9!veVABQ!%sc'83!+q@$GE!z<H!xy&E!|P%!sl+AB!s/&!/Zx%?!15A$6hO3!1tW-GF!#iD$SGG!#}hgli3<4__x7pB013<i3=4__x8!s4$=i3>4__x9!s4$>!#^A%B!%i2?!s%+!+<m'!0C\$PQ4yf9!'ug$!#@k'GH!'ct$AlO2SGI!%il+!17I$6!+<?$!#H:'!#Cs'f5O2SGJf:!sr/!#\h+!#:O$LQ1Of!6h~%GMO2SGN!&~j/8!+]r16O2SGOf;O2SGP!%k0'!sz+:O2SGQf?O!'#X+f:!sd,7O2f<!'f]-!sG$;Q!+>c%!#aW$f8!#K0$GRQ1Vf!/G0$SGS!$%^'GS!uc1!sN$Q29f:f8!v#/O!$d89SGT!s;5!s+2!#bOG3<!s+$=!s+$>pB!%yo/1OfU!vu&U!v;&GO2SGVfAfGfNfU!+?v'OfV!+?z$f=fTf<f[p+02lOCSG!#bv$!#cT$!%m[%i3?!+^?%!+\N$?i3@!s7&!+\k$@i3A!s7&!%m@$Ai3B!s7&!%mK$Bi3C!s7&!%mV$Ci3D!s7&!+^:$Di3E!s7&!+^W$Ei3F!s7&8!s7$F!#cj+!%o3&i3G3H!+aw$3Gi3H3H!+a/$3Hi3I2r!tl%Ii3J2q!s2%Ji3K3H!+`y$3Ki3L3H!+a?$3Li3M3H!+a]$3M!sk'N3H!+b:$3Ni3O2r!uw%Oi3P2q!s2%Pi3Q3H!+bp$3Qi3R3H!+c6$3Ri3S3H!+cT$3S!tr'T2H9!s2$!#fy$!%q@r:Q!#a2B6o!,:Nel!#a2?!sE-!,:N1l!#a266!<<m'6l!#a2OSGX!2l[8O2SGYeQ!s&'8KQE|QE~QF1QFUQ!#Vm'FYQF\QBF!#U{,QF]Q!#Uk$F_QFaQFbQFcQFdQFeQFfQFgQFhQ!#S41BHQBJQBKQBLQBMQBNQBOQBPQBQQ!+Y`1FjQFlQFmQFnQFoQFpQFqQFrQFsQ!#P]fQFuQFvQFwQ!#Ou~!#Ou2!#NL'!#O~'Fy!#N85!#O_&!+Z9>Fz!#PK'!sj+!#O6'AwQ!+Z1$O!#Os-!#O$/GZ!#O$'!#L%D!#JOD!#I5D!#GeD!#F?~!#F?1^!#F?$!#E~6!#?zj!#?r$!#?j$!#?bVGHQGIQGKQ!#>135UO2Q!#=u,!#;w~!#;w$Q!#;26pB213?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!#:25!s>$G!s+$!+q4$I!s+$J!s+$K!s+$!#wN$M!sJ-N!s+$O!s+$P!s+$Q!s+$R!s+$S!sz-!#9,~!#9,9GX!2s,8O2SG[eQ!s&'!#6d+2QFT!#6d'p,!3IB&Q4OQ:gg048nSG!05=&:gO2SG]!$n<~!$n<~!$n<2BYO!$B/A1!${B+4y!3Ca~!3CaUG^!wN~!wNM1!%vh@!#O|8!32<C!#O&$OQBY!#OD%!1ThQ:R!#J'%:Q!3mi$!1T\~!1T\g!~2BpO2SG_!2[d-O2SG`eQ!s&'!~0,3QFS!~05VQ4KQ;TQ!~'+;TO2SGaQDm!y^~!y^~!y^$`!y^H_Q<[!y^Zb!y^'a!%}4$!y^~!y^~1VQG_!2HN-O2SGbeQ!s&'!yS,4QFRQ!#x20!#Jt+!#Qe$cQ56!#S`$!#x4+5!#wr,G!4/>%GeQGc!#Vx2B!'+a$!#x90:I!#I>%AH!t;1!#tS+!+;V+!#tY&!t&$!3$\-!tC%f!&K-0!su1!#t_-Gf!#t_$Gf!#t_/QAQ!tR3!#t_,!s[%LQGf!&Jq3!s[2!#t7&Gc!&Jd1!sN;!;ZR+!#B6+c!s@&1YQAHQ!+IF4!vu%5!&NW2!sL24!w]%!'E90G!'E%&Q5`!s3,!vY/G!'E6;!t-25!t-%h!wH&i!vv&i!vv4!sI&!+N3C76!sx%!'Ei$SG!#xt%Gk!w;4!sI&!&O-2!su27!su%l!sR%!wU1!s<'!&fr1!sh2!'V[$G!'E5%Gm!sh+50Q!s<'!sb;9O!&g&/HQ!|/&!wy,Gd!{=-e!wY&!|T'n!w\2d!w\5G!0LU%Gn!w95d!w95!sU%LQGn!vn5d!v+2Ge!vN3!sH4nQGd!zq,e!s:&!#Rv~!#Rvt!#RF'!#R%4!#z9'!#{]+5O3!'G%4!%sE1!#ST&!,//4!+Qy/yO3SGo!sq2!#S++!#{'=G1!0n0-!'Gz3!#y+26Q!#xz&!'G}+W!#ybEF!$Br'!#TRC!#v?~!#v?2!,MP%?O2SGp!0eM&2Q<bO3SGq!#vX,!#v?,!#UU~!#UUNpQ<|!#UU<!tk;!#s;~!te&:dQ!#s,M!#Br9=_!t6A<|Q6gQGq!#Bg+!#XG'F!#XG+!#XK~!#XKF1Kf9QAl!#nf,!#p]%!3;>$Rf!&X8%!#pd44O2SGr!#pd-!#Y729!%Sg$VQGJf;!+W3/QGQf>!#p&-;!sM$O!#o{0KQ!#qM&!tY%:!#o0$!#p/+7!#oz%sQGRO!#o}'R!#o}1sQ!#o}$!t]&!#o}B!s+>!#otdGUQGV!#o^$!#<,,!+/w1XO1!#ou%!#os07SO!7Q1$!#[d~!#[d~!#[d~!#[d2!2LJ7O2SGteQ!s&'!#J,+5QFQ!#kJ2C5!#kJaC7QC9QC:QC;QC<QC=QC>QC?QC@Q!+OB1!#kJ~!#kJ~!#kJ9!$9k,!#ii~!#ii~!#ii\<3!#ii~!#ii~Vf8!+R+$!#ii~!#ii~!#ii~!#ii~!#iiK!2RR7O2SGueQ!s&'!#5'+6QFP!+Rh&yQ1Y!t'8f0!sr1!yY$MSGv!#5e+!#:G+TQBy!#Wy0;e!#5m%!#_B~!#_BM!s%%!#_H2!2Pxf!2cCB!+I<%!2cCh<!+Gi$VQ;~!#\`-wQ!2c6SCO!2c60>!2jn/!#`V~!#`VH!+Z3%!+Gk&yO1O6!{lC2O!2Dx4O2SGxeQ!s&'!{l,7QFO!#=q3I!#=qbNQCPQCQQCRQCSQCTQCUQCVQCWQ!+=P1!#=q~!#=q~!#=q9!$$\~!$$\~!$$\g<A!#=q~!#=q~Vf8!+?S$!#=q~!#=q~!#=q~!#=q~!#=qL?!#=q9yeQ!s&'!#5'+8QFN!#uR4S!$$\$QG\QG]Q!#|#~!#|#~Q6cQ!2p$B!}I%<4!#|#[<7!#<O%<6!#|#~!#|#~!#|#%G_!24%-O2SGzeQ!s&&SG{!yK-9QFM!yK5_!#{w+!#{l~!#{l~!#{l%!2X'B!&yx$!y@+SG|!yCKEQ1LQD{!y;$SG}!y>~!y>~_!1{d-O2SG~eQ!s&&SH0!y>1LQ!s80:QFK!#{t3]!#z--H1!#_r$H!#{w1<!#F=,H3!sR&4QH!$Sq/SH5Q1VQCh!#{z5=@SH6!#{},!tD1!,+@,!+,I+!#si&!t3$5`!sZ3!,+L-H9QAN!sG3!,+R0H!,+R%H!,+R1H;QAQ!sa3!,+X0!sa%LQH!,+X1H=QAU!sa3!,+^,H1!$qs-H?QAX!sT3!,+d,H8!sC+!sZ,A!sk$!sC$!#|C'!+=&4!#dS%U!s2+SH!'d+5!s^54!s^-!#|d$HCQ!#|d-HC!vK&Q5`!s3,!#x--!s;&!+BtF!#|g$!t=&!#|s$H!'m{$SHE!wc&E!wc0QAQQ!sI&!+BtF!#|v$!t/&!#}&$H!'i/$SH!=[F%HG!#y:3!sI&!#}&2!t+57!t+-!#}9$H!$u:$!#yi1!s<'!#}9-!+TV&C]!#|y-!+Tl'!+BM<9!tC-!4is$HI!s[+AHQ!}C+J!xZ,H3!|K-!,5k%!sN+K!|E/L!x1$!sA'M!|?1K!wZ&K!wZ0SHN!w]$!s['O!|91!'/$%HK!|92P!w1$!s['!-+,,H!,5k/HR!v`$!sN'S!sN-KQH3!sN,T!s_$!s=$!#N2~!#N2n!#}T5z!#}];!-+3'<NQ!#|_+!#}T9!1Ga+!2[l&!+YX'!#~D%t!s+$u!-\F,2!1H{-!22X'=8!-Ka/5<O2!1I='!#~4;SHU!$z<O:O2f:!#~J,!s2;!#~b24!s62:!#~+'!$z+7G!t4=!$#-&=r!,Rz3:QG0!$y['HV!%K=YGBQG9O7SHW!#R3~!$#K74WO2SHX!&O&&!1JC$SHY!$#K8SHZ!#TG~!#TGM!s+%HXQEGO3QEHO3SH[!$#\Q!wT;!$tS;=O6!&WNE!uUaHX!$$8Q!st@!&WS%!3iI'H!+qCC!&VkD!&V>,!$$c-SH]!#XYxi3U5__x10!s5$U!#XhP1Y!$r^$GMO2SH^!$%#28Q=LO!$$x1Gr!$$G-SH_!$$J$Q1Of:!#:{%SH`!+N22:f8!1K7$SHa!sl$Jf<O2SHb!$$i-!$o1$;O2SHc!$rF0<!sZ$Of=!$r?3:f;!&W;':!%{R$Hd!&W>%!$ao$Hc!t&&GS!sK%!#Hc$eO!$%T&He!uX2SQ!$%T$;!,lW$!$%TNSHf!sG>!#\&Y3U!#\0-!$%i2!#@r,!+O}/XO!&X[&!$%s;?p+07Qp+07ROESHg!zF$!#]0~!#]0~!#]0~!#]03H!#]08HheQ!s&'!#P9+;QFJ!'6h&gQ!#sM/!x'+nQCg!#OL0>\SHi!#sP~!#sPP!#3P5!1,K~!1,K{!2HWB!'3s$!1+h'SHj!%n@i!v^6!1+k0=KQ!&~7$!2G6~C!~~+CO!'3F0Xp+06jp!'yC+:SH!'UL-!#un~!#unKCg!#un'Cg!#unFGO2SHl!#uq6HmeQ!s&'!#[//I!#[/08QFHQ!#ak2G!sJ1<QFF!~4,H2Q!#Z\$DH!#Z\2Q!#ZW'H7QH9QH:QH;QH<QH=QH>QH?QH@Q!#WP7HB!#:D,5!#W62HC!#\%-nQ!#Vw/!$OA&Q5`!s3,!#Vw/!+ni%!#Vw4HD!s~/!-3x%Hp!#R+%p!#R+/QAQQ!sI&!#V`5H!,B|,SH!-3$$SHr!#RA%r!#VI4!-3K%!#VI1HH!sm/s!sJ%!#V21s!s`3`Q!+Gh&DD!#V2-!+G~'!#V2&HI!w'31YQHJQHLQHMQHNQHOQHPQHQQHRQHSQ!#SA~!#SA}!#Pr,!#NTD!#N5D!#Le~!#LeOH[!#NU+!#LW5!#HQzp!#HHXH^QH_Q!#GR1Ha!z@-!#GE,!#E-~!#E-$Q!#D-~!#D-~!#D-~!#D-:Q!#D-9teQ!s&'!#8l+=QFE!#Cz8DG!#8j/!#Cu~!#Cu~!#Cu~!#Cua!1j'B!&_?$!#Cu,u!#Cu~!#Cu->3Q1LQE^!1IMf!#C/~!#C/U!|K;Hl!#ST,!|H2veQ!s&'!#BH/D!#Bl3C!#Bl3B!sJ1>QFA!#Bl6Y!#BlpR!#Bg:RO2SHw!#Bb0w!#Bb-w!#Bb6w!#Bb>!sy$x!#Ak%!9=,%Hy!#B]4x!#B]>!sk$z!sk&{!#BX%{!#BX4z!#BX;!sh$|!#BS7|!#BS41!+cM$!s[$!-@0%H}!#B^-!s<'!#B^/R!#BY~!#BY~!#BY~!#BY~!#BYj82!#BY~!#BY~!#BY+R!#BT~!#BT~!#BT~!#BT~!#BTOX!#BT9~eQ!s&'!#8T+?QF@!#BT9X!#BT~!#BT~!#BT~!#BTo!1e5A!&N`$!#BT+I0!#BT~!#BT/MQ1LQEn!#BT~!#BT~!#BTYR!|C4I1eQ!s&'>T!|C%!1_eRg04@7SI2!tF&G!&A8$|QF0QFVO3SI3O3SI4eQI4Q5sQ6\!&2\$I5QI3O2Q1sQI5g04A=SI6Q1bg04BDSI7!tv$!s%v9;O1SI8!1@N<!s$ASI9Q!1I;$2LQ2S!s/dQQ2!1_d5SI:Q2NQ1?Q?GO1Q:XQ?G!5IM,I;!sD/!s41!sR&|!$-S$!s<190!s<1!snE9<!sX?!sJ&A!t:8C!t:MI;Q2Q!s4'!&F;>SI<g04CWSI=Q1}Q?IQ@Q!78[%2!%c$]mO!%c$?!sE,!%c$1!s?-!%c$,!9$k'6m!%c$BO2QEyO5O7Q!|4%>dQI>g04Dcp,2fxQ1bQI7QI9QI:QI<!uf&Eyp+071!uh`n!uhAn!uh;n!uh8!7Ly'6n!uhCSI?Q8P!%ek$Q1}!6V@%oQ21g04EnQ8qQ22O1SI!uC$?GQ8X!#=;$!s4%?<!s/'D!sF,4J!sF+8XQ4K!sT,=!s=-M!s=,>!s=-O!s=,!tA'9W!s/'!t<'!6-\&!s4&WQ9C!s:$W!}E%A!sv,8]!tZ/8^!s40_!s4+95!s='s!s/'w!tU'E!sX-d!sX,!u'+r!sO'?!s8'v!s/'p!sA'!t`'?B!ss-l!ua,C!s=-!xB$Q!}2%3!s$aSIBQ2Ng04G7SICg04H=SID!/v<%2!#BM%9!1X$%ICQID!6+O+IA!s=/!/wT,!s^'!6#~'!sc6!wY%9VO2!sk3M!sfOP!sf%QQIC!v'1SIEQI8Q!0/-$!01='!01+'!00s'!00b'!00Q'!00@'!00/'!0/v'@OQ!00#12!,1Z$2Q?N!#9c$F!t|%!sJ0!uE&!sB8i!s=84J!s=9K!s=9L!s=9M!s=9N!s=9O!s=86n!s=88Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9!y>98j!s=9k!s=9l!s=9m!s=9!xh&!0876!s$c!t:$VQ@W!s/'Z!s/&9K!s8'_!s/'b!s/'e!s/'h!sS'J!s/'N!s/'R!s/'Y!sS's!s/'v!s/'y!s/'|Q2QQ@V!#3?+SIG!t~=!&an$@VO2SIHQ!0,B$!t8%9N!v\%!s=3K!s=6R!sT9R!sT9K!sT9J!sT&QQI!1d'1QIG!tz&E|Q?GO2SIIQ6x!s4%QF>!#6R1!sB/<!sB>:!sB>9Q9C!s=68Q9A!s=67!sp>6!#9`+!s=/5!sY>4!sB>3Q90!s=62Q8|!s=61!sp>0!sB/QQII!#<g?9SIJQ>!#Wi&5sQ6ug04ICSIKQ6\!2'C$2SILQ6xQ!s9,Q!s[$O4SIM!#M{%Lg04JL!#E%+6k!#E+%!#Gr4I?!#Eo%SINQ!2+O&8QIMO3dQ6lg04KMSIOQ16!4Y>$6f1O!#i$$sQ16f2O1f1f0O!3`t&Dnf3f2O2!s/%1O2O3SIP!#_D%!sI+!1Se$!s/$0O2!sc&6f3O1f!61N%1000SIQQIP!sB&4O1!t$$!sB&g04K!;Ls&3f0n20!&lR&12!s-%0i3V2b!&nq$Vi3W2b1!s2$WpB012hSIRQ!uM4IQpB113V!s+$WpB1!sO$Sf0Q1<Q20Q2JQ1}O1SIT!3ra&}!w8%!uM$!sK%!uO$Q1<QITO2O3d!%+Z$37!AR=&!3yK$I5QI3!s+$!#SS&!&j_$2!&0SeoO!#Ig?!sE,!#Ig1!s?-!#Ig,!;81'6oO!&0SOIUf0O3i3X1!#fF$Xf1QI6!zS7NO7f0O6ON!6z1,Kg04LOSIVQIUg04MTQIJO1SIW!z'%KQ2!zA$2LQ!ASt$4NXg04O`Q?Ig04PhO2QIWO2O2Q2SO3SIX!wm$=Q2F!z<%SIY!2,f$7!;:95!tM%QkSIZ!&ra$70QIUQIJO4!6{g97!;=W%7!;=W%!s@&f!yJ$:!u;&Ro!u;&[O2O1g04T1SI\QIU!s_$g04U8!sG&]O3!sn$O!6y|%!zr$6O!6}J-KQI!&q+&3!&q+e0!yK@!sE-!&q+10!yK77!?Hz'70!yKR^Q!xQ0!w~+!wu+5!wu8Q!wp+1QI^!wp@!?Lm%71!wp:^Q!wf%QI\QI^!sy&!wW9Q!7%yM75!tF&!so%SI_!7%|Y74!7%|&72!7%|A76!7%|f72!x<+2O1O3SI`!xC%!7&#577!|k%a!wh1!vS%!vY-!7n91!{615!{6f2!{6A2!{6;!s?,I`!zuNb!zu=!v&3!zl03QIb!zl5I_!zU5b!zU/!sb'!zU3!ve06!vef3!veA3!ve;3!~u83O!%sT-!~uOcQIWf1!v~5!z6+8!~uB4QIc!~u@!7x_%74!~u11!wF'c!wF/c!sy&!wF1!~mP!>+9%7!>+9$SId!~m[!>+<'7!>+<B7!>+<g7!>+<'!t?$3SIe!~m=;!~m%f!~mP!{$+8!{$f5!{$A5!{$;5!{$8!9Ob'75!{$PQIW!1'G$!z}2Ff6f1O2Q!v@3!zz07!v,&9!v,f6!v,A6!v,;!s?,Ie!}nNg!#535d!|k+4!|k'g!|k/g!uj%!|k4!vY47!vY$!z#%<!~^B8!vb&:!vbf7!vbA7!vb;7!yi8!;C`'77!#5kQh!#5#?!;Fg%78!#5#05!w:'h!w:/h!sP%!w:0!#4}O=!t<&;!#4}%i!#4}Z<!#4}':!#4}B>!#4}g:!wF+:!#4}$j!#4}<?!y|5!#4zA!zq29!zq->!zqB;!zq&=!zqf:!zqA:!zq;!s?,Ij!zXNk!~U6i!zA+8!zA'k!zA/k!uj%!zA2!v--<!v-&>!v-f;!v-A;!v-;;!}y8!;Dg'7;!}yRl!}y@!;Gn%7<!}y19!v^'l!v^/l!sP%!v^-!}wPA!t:&?!}w&m!}w[@!}w+>!}wCB!}wh>!wD+>!}w%n!}w=C!}wT!z=+>!z=&@!z=f=!z=A=!z=;=!z=8!81Y'7=!#?{Q!}[4m!y{+<!y{&!uk%A!ukf>!ukA>!uk;!s?,In!|iNo!|'/op!{A$!|'0!{n9!;H\%7!;H\$SIp!v0+=Q2J!$$@%qg00LYSIrQ!s%1!s_%7Gg04V;SIsQ4KQ1V!u>&?O1!$~[/3!$6n%!%>z7?O!%>z+!s2$SIt!$N8$1QIs!#xh'1MO2SIuO3Q7GQ!t>7R!t90It!$SW/!s_?W!s_4R!tK38!4td$!vn%SIv!']Y+!yi/!v_2!yi+B!yif?!yiA?!yi;!s?,8H!yiNwQI@!yi+w!x[%IE!yiD!?ns%7!?ns$SIx!v0+>QIqQ!y\8A!w^6@!yW3SIy!yZ?@!yZ-!><I$Iz!yH&{!xl=@!yM+SI|!xo,z!yP/SI}!se@!yS$SI~!se0!yV$SJ0!yY/@9O2SJ1!va+!#7?$ef0O1QIvQ!8H-$I{!x$$!v{9!8>H%7B!#;j0?!vx<B!u'6A!}Q6!tR%!u[9A!|i5!wH8A!wH-!2gH$J2!}8GA!}85J2!}86!#8T-!8?B'!t8$3!}Q-!}L$Mf0QIzQ<@QIz!/;+$!}[/!zQB!y}$Iz!u#/|O3Q!xt/~O3QJ0Q!x:-QIRQ!#pK'3QIq!#pC%22!#pC23!#pC+qO!#pC-!#=U%1x!sM$2Q1~g04W8!s4%O2dO3QIqO!50h$=QIq!sS$!y>9!;P|%7D!y>1Af0!y=9D!w]6C!#7h6Cf!x6=C!y>2DF!sRB!xb-DW!xZ=!;Q:'7C!xZ2i3Y1bpB013Yf1Q23f0!xY2!v1-E!v1&C!v11@!wt$!v27C!u,6BO!#:t;!{s2B!{s-!s2$SJ3!v,=B!|q5J3!|JGB!|J63!|JBB!vn+B!vn2!3}ibf!3}d,f!3}_+M!3zO$J4!3}Z9fQ1MQ5t!3x<'!,+w~!,+w~!,+w/fQ6gQ!3}:DJ4!&n{~!&n{RO4Q!3x3'zQ=mO2!{p%!#M+QF!}#$p!/u]$g04W[SJ5!yp^p+07!t#-!{e,E!}F/SJ6Q5_f0!%mg~!%mgi!&NG@BQ:d!,wa+!%mHEs!s]$DQ<!%17$!%m@~!%m@[SJ7O!y_TG!#72%F!#5Q+J6O2O3g04Y8SJ8!x~%!s:$<g04ZUSJ9!z#bH!tB&G!#6m5F!z-1:O2O3SJ;Q!tW%FQJ:O2SJ<!#8a8F!#8a,!s2$SJ=!sP$!sD'!sB1>Q1MQ1M!{6~!{6R!s%%!&:I=!{<@=BQ!5]Q-=t!5WKO!s+$!&9l,1!$nV&<>f2O2SJ?Q1Vf0Q;~O2!{j'!s+$!&9_,!v{$]!wU+]O!5Gr,!,^m~!,^mQ!$k1~!$k1Z!4o}9!%bi&2!4S:&;hO4SJ@!&@KC!1z/f!4mr+JA!su`!zR%83!,4x'!2+='SJ!/eVC;I!$l]B!5>$HEN!&+~'!$lZ_!$lT3!4RO'1f3O3SJCQ!3hD%!%%~&=I!#C,$=IQ>FO!$leZ!%M+=!}%0p+062p+07Dp+07Vp+07W!/ma~!/maT!%'#'M!1c+&1!s9-8>O2SJDQJDO3eSJEOG!#:rRHQIrQJ;Q2JQJ=!#IP%g04[lSJFQJ<g04]LSJGQ1Yg04^^SJHQJ<O1QJ>Q8I!$GE%O2O<Q!#B1cI!#L[+H!#;35G!#;30I!#L^?G!#:{,G!#Kz,SJJQJF!#;g%GQJIO2SJKQ!uV$QJHQJKO1!#;K+G!yK+!sv%!ug-SJL!ti2RO2SJM!#Cy$!#?CV!uu$JJ!#?A,M!uY$J8QJL!s3%<Q!#?5cJ!#Pc/I!w-6H!w-1N!w-@H!w--!s2$SJO!#P,<H!vF+P!#@9$Q!uT$!wV'HQJNO2SJR!wV-R!wV/H!wV+!t:&S!wY/QJPO2SJTQ1VQJO!u:/U!s9$!'ZN,SJV!#@]~!#@]~!#@]8>0!#@]/!s/%=t!'bp0!#@h_J!/u9-1Vf0QGw!#@kA_!y=+_!#@k~!#@k~!#@k~!#@kD!#@If!#?tD!#?<f!#V{B7|QC!'k8HCE!#?f~Q=`Q!#?Z41VQ=!%[T,SJ!;ZG%JW!#?jy!|$0p+064p!#VM&!s<$Y!#?j~!#?jS!#?=VJQIrQJQQ2JQJU!#8`&JFQJT!#8',TO1QJV!#?-rK!#di2J!#:%5I!#;+0X!#;+?I!#;+,!s2$SJY!#;+<I!#;+'Z!#d6-Y!#do3SJ[!#;C$!#;I+IQJXO2SJ\!vD-\!#;I-!/I7/O2SJ]!#;I0ZO2SJ^!sd-^!sd%J!/,:,!#@V0_!u02WO2SJ`!#@V\!wE$J[!#@V,`!#@V'_!s3%!#@VeL!#jA5K!wS6J!xV1a!xV@J!xV-!3WG$Jb!xV=J!xV+c!xV/b!#jGFJ!w0+d!#A@$e!xu+!x{,JQJaO2SJf!x=-f!x{/J!x{+!t|&g!x{1cO2SJh!sd-h!x{&g!x{9QJdO2SJi!u>'!uS$j!sX'!s4$k!#l&/!tO$N!tO'3SJlQJl!#B2~!#B2~!#B23J!#B2882!#B2nR!#B,&!&nl%!#q,%!#B5=a!zn+a!#B5~!#B5~!#B5~!#B5~!#B5~!#B5Y!zU%;|!+dz$Jm!#BCGJm!#BC~!#BC?RO2SJ!'Jg%Jn!#B>y!|10p+066p+07Hp+07Zp+07[!#[&~!#[&\Jl!#[&3Jl!#[&%oQJoO3e!#BhTLQIrQJeQ2JQJj!#|u0Jl!#=0$FQJi!#8t,iO1QJkQ8IQJl!#Bu&p+07I!96/E7LO8g04`=SJp!#=yS!A0@+Q!ARR'p+07MQ5_!#<02L!#=o0qO2SJr!#9q~!#9qMDeQDf!1@y-68!#7E~!#7ES8<Q27Q4KQ2!&l5&5_!7X+'SJs!+z`%012hSJt!vqr!-tQjDhQDi!1?:-6!34D0_!u{-!w1/!v_%!w1~!w1-!+{u01LQDp!vz$SJueQ3EQ1AQJrO2SJvg04aVSJwQ4KQ!{3%xO6!wo/g04bfSJy!Al9F!|H%O8SJz!xH-3!x@'{g04coSJ|Q6x!#7X%2sQ29!sg%O2O4SJ}Q2NQ6v!sH+p,!9&Y%SJ~!sA2!'4O-O4SK0!sF4!8u^-SK1!sF4!8ub-SK2!sF4!#Ht'n!%0u$!sC0!8ug/!sC2!8sX,H!%1<$6!BBu$3SK!s'$4O3SK5O3SK6O3SK7O3SK8!-aP$g01f2SK9!up&QK7!s>%!$'V~!$'Vi<C!$'+D<E!#<K$!5Y9~!5Y9a_O2SK:eQK:e!w;~!w;kG|!w;EG}!w;~!w;cQDpQ=TO2SK;eQK;eO7O5QJyQ!#3K$;TO3eSK<QJvQJx!6EL~!#IZV!w^3!-fW[;I!2BA0;}!#G;MbSK!4dX-KQ88f2O2Q<!#FM:bSK>f0Q5lQ3JQ3Hp+034!'>_~!'>_SE!Ch/B!#Yq%MQ7GQJrO3O8Q!#D#i!t$&N!#Y45MO!$SS2K?!#Zp8M!#Zp,!s2$SK@QIu!#DV~!#DVN2Q!/v_7d!u6+dO!&N70ip+069p+07]p+07^!2sx~!2sxR!#@<%!#J{&!#E2'!w_8N!w_-!4<\$KA!#EY'!#EV,!#ES~!#ES]E9QE:!/qt?g!ua+g!x22lp+06<!uo$p+07`!6+0~!6+0d!x3&K@!+z|$K!-kF$!#F<&IuO2SKCQJw!$c]0KD!#F<'!x~-!#9C$!xW,!#Eh%QJ|QJ}QK8!t4%!s5$~QK7!s5,K0QK6!s5-1QK5!s5-2QK4!s5&K9!#D]-QK3!s>&!~M~!~ML>=Q!4t~4!~J<!~E0!4t~~!4t~R!4_k-K@O2SKEeQKEe!#a+~!#a+Z1YQ!4tg~!4tgBHj!&$v~!4t/-!#XX'KFQ!4s{v!zeBK!zj$!4s{~!4s{VKBQ3<O2SKGeQKGeO7O5!s$'!#4:&@QE>O3eQKCQKD!#FT~!#FTLQK=Q!#DE35!#DE~!#DEwQK?Q2JQK@!#u\%!#DHo!#DK%O!#DK5NO!$c[5KA!#|b&KH!#b'5!sZ$RO2SKIO2SKJ!#a~~!#a~_:!#a~~!#a~\!#a[~!#a[q=!#a[~!#a[e!#aP+KJO2SKKQ!#aK$!zX%L!#aK-J{QK<QKKQ!s=$!#4h~!#4h^6!#4h~!#4hyHQ7GQKJ!#4ct!#4f%P!#4f5OO!$qCJO!#MR,!s2$SKM!$,A<OO!$qC+SKNQ1VQK!/6`-KO!#Ro~!#RoPEZQE[!#Ro5f!ur+f!#Mc1kp+06;p+07_p+07`!#Ro~!#Rop!xF5P!xF-!s2$SK!-dY-KQ!#S#~!#S#r]QE_!#S#?i!un+i!xB2np+06>!u|$p+07b!#S#~!#S#lO!#S#%R!#S#%!#E$&!#Rd:Q!#Rd<O!#Rd0O!#Rd0O!#Rd0O!#Rd0O!#Rd9O!#Rd~!#RdM!#L=2!5LdO!5LEq>1!$-tq!5L0,KF!#NCS!3hy3!#5M;!#5H/!#Ur~!#Ur_OO2SKSeQKS!#Ur~!#Ur~!#Ur~Hu!#Ur~!#Ur&K!1Ko-!#Uov!zbBM!zg$!#Uo~!#UoWR!#Uo%TeQKT!#Uo7O!#Uo~!#Uom7!#H,~!#H,yNQ2JQKO!#Uoy!#H5+Q!#G55P!#Uu7P!#Gf<PO!%:'0KQ!#VI'U!#VI5!sU$WO2SKVO2SKW!#VI~!#VI_<!#VI~!#VI~!#VI~!#VIO?!#VI~!#VIp!zO$X!#VI&!zX$Y!#VI5XQ!s=$!#5B~!#5B^8!#5B~!#5ByUQ7GQKW!#5=z!#5@%R!#4g5Q!#VOKQ!#Q/,!s2$SKZ!#5g<QO!%Hl3KZ!$]KFQO!%Hl+SK[!s_'RO2SK\Q!%Hm9!:[I'!th$3SK]O2SK^!#WW~!#WWNjQEk!#WW5h!vz+h!#R;1mp+06=p+07ap+07b!#WW~!#WW~!z4$!yN-!9hN$K_!x>&`!#WR~!#WRrmQEo!#WR?k!ui+k!#Fc10p+06@!uw$p+07d!#WR~!#WRl\!#WR%a!$'S/K^O2SKb!$'S-!||%c!#Wm=`!#Wm<\!#Wm0\!#Wm0\!#Wm0\!#Wm0\!#Wm9\!#Wm~!#Wm~!#Wm~K!#Wm|!$#E%!~2$d!#Wxd!#5n;!#5i/!#Wx~!#Wx_\O2SKeeQKe!#Wx~!#Wx~!#Wx~I0!#Wx~!#Wx'd!#Wx~!zbEO!zg$!#Wx~!#WxWa!#Wx%feQKf!#Wx7\!#Wx&bQKc!#I\~!#I\a9!#I\~!#I\y[Q2JQK\O1QK^O3O8g04e>SKg!&0RL!BUs%7!BUs_7!BUs'7!BUsB7!BUsg7!BUs'7!BUs%SKhO!&0O9!BUvOfPQKg!vTD!>#j%7T!%o,0QQ!E;1'!veX!>#{'7S!veC!>#{J!E8m-!<6O1fQQ2HO2SKi!v|3!>$:'!tV$3SKjO1SKk!w#3FfS!&>Z,!>$FG!#PR1!#PU%S!#Nt5R!#PU-SKl!#^F'_!#OP<R!#P1%SKm!#P4-_!#P4FR!#P4%SKn!t9+`O!%qu;R!vA+R!vA%o!#Pm$pQ>!%~v;U!yL&S!yL1PQ23QKp!yM]T!sd$5!t['<SK!-h?$!$uL@QKpO8SKr!yv9V!yv'SKsQ2AQ!E@A&!x/9Y!vo6X!x/1tO2SKuO3SKv!#Ug;X!#O?,!s2$SKw!#c|'x!t2;!x_$yO2SKzO3SK{!xe'w!tM/|!sn+}!sn;!xk$~O2SL0O3SL1!sn-RO2SL!%ws=!CHE'!u,$3SL3O2SL4O3!ECf6!}e;SL5!}h3PO3SL6!}k0P!}k%L7!z`$oO1SL8O3SL9!}R1b!}L&W!}L5SL:O2SL;O2SL<O2SL=O2SL>O2f?Q>YQKqQL>g04eX!zCU!%7p,!%7v+RQKlO2SL?!$}B+L?O!%7v,R!#A:'!#T|$L@!%7D/KmO2SLA!sd-A!sd%L!$J_-LB!s[1nO2SLC!s[-C!s[,!x=$DQ8I!v_&EO4O2SLF!|S,f7g04fnQ1DQ7^Q1D!uP3!uC-!u8'!u+/SLGO2SLH!u2&I!sS&LGQ!tu/SLJ!tx+KQL!%Z-&LJQLDQLEO4!s708IQLEO1SLLO4Q5sQ1DQLKO!7qf&K!2Vs$sQ7!%A<'!s+/!tt$S!w;/S!w;+S!v^%M!tg,!vF$!$6k,!u%/N!sC'!vc$Of0O4SLP!tx'NQLOQ8If0!wM$!7s+&!tq;!sU%KjO4QLP!sT+5!sH/!uq$Ko!xB$LEf\O6!s,&O!']m$DQLF!w]-I!x_-HO1!w50O2SLQ!w5$!sK-QO1!w4$LO4O2O3SLReQLRe!t&,!#6V+3eO!|/%rQL=f0Q>YQL5QL!9eW$7!uX$!#6%%g04gLSLSQ1bQL1!~b%QL2QL4Q!s;%K}!s;&5_QL0!s;'{!s;&K|QIu!s;'x!sP,Kz!s;'v!sP'w!sP+p+07Y!sR-uf!/?i&5vf5O1Q!%4=$2B!E`G$SLT!#PS~!#PSG!#N3/!,U82MQ<v!1[<4L!+UQ2A|f1Q!2\MF!%n;@!+R5$EQ?xO!6u60!#Q>B!,jY:G!2]LR!4t8[B!'g97LQ?z!6<j$KQ:Lf4O2Q=2!4t/O!s+$!6m@,!#:2&MfI!$lA'E!#Y&~!#Y&Li3Z5cst!3s2$3!se%LSLV!{g1!{Xn!/3k|!{G-!3A2D!%u$B7|!+Th+!{/[!3~UA;EQ!3-KgEK!7A-M!uQ&!2]Qm!'p`5L!&$d%!5/A$1Lf3!3-<&@2Q1LQ>?!/4`<!#by=!|e/!6yf$3gO2!|m+Q2BfOO1fPfK!$q''H!#[</!#lL~!#lLU!|}'!#^e$f5Q2B!Esy$SLW!#lU$SLX!}?|!$,lj!5=1~!5=1Q!#4n+Y!$,u5!#4z~!#4z_!$-#5H!$-#~!$-#b!zv+JueSLZ!#t:&uO2SL[!$-0&tO2SL\!%?x0!7'W-!#B++]!0rh$1LQJs!,cD$pB012hSL^!{c~!{c8!'~]>!+rp2!,q=-8O3!+rO9!+s6'=n!3UL8!3C]G7QG2O4!0E-<!+p2,!+pI'!,p$F!#8yE!0B_+L!/]WC!#DWEBw!#DW4SL!#o<C!7<`W=!tE0:FO3SLa!s-$Q!7}1/Lb!soG;?!4<n'La!#=Jb!t>AC!t30SLcQ!7;hF!+]%:!+pa;:O6SLd!t#E!+nwq!x:W!zJ%!wO+<AO3SLe!%]PG!s[%Le!-6%'!7Aw,!#A5$!s$,!#u^]!+3E,!+33GLQ<>f6O2SLfQ1LQ29f7Q2?!2RI%Lg!6aW+29f8!:SD$Lh!s-$f4O2SLi!#6H%4!-d4$LhO!'/]%!7<8'9!:Pg&Ljf:O!0GX&<!%[r&f9f:!+oC'9!0GX-:!sq$GQ!#7U+8f9O2SLk!+oI%^O2SL!2Ll%1VQLlQ1mO2f8O!%`#@!s+;!#xHB!+5A,!#Mr42!7<40!$1i'!$1}'p,1SQ2BfGO1fHfCfDp+03;p!<Z`%!$2$-p+07eO!>Cg$!#<g$!#@>~!#@>,!w/&LW!#;P'Dp!5OK$eSLmQL[QL\O6O=QLVQ!#D@~!#D@X!%?y880!wU'!s0$!#}'-5p+06Ep+07ip+07jO:SL!1U}$!#Dr~!#DrQ!%@&OY!#kD,!s2$SLo!%^]+Lp!$;X4!#Ec~!#Ec`!%@7C83!xH+3!xH28p+06!%jS+lO;SL!1[5$!#N?~!#N?iQKw!$;k$Lr!$l?B!}f&]QL!3>z%Lp!#F8-!#F5~!#F5R!#F87=o!#F,9!5DW'FyO3Q=q!,8R6Ls!#F0E4!#F0&!,71+!&SA85QF~!,7N08!#FB0SLt!#FEB!#EpD!#E8[!#DJKHY!#DJ3SLu!#C:YLcQLdO7SLv!#E6v!%xU$G!5ZR'G!tz$w!#IT_!8V4$!,4[+Lx!suadQ7|Q!8Us+L!5]JC!8n],!#E7b!#E=+|O3!-<h$Lz!#EBNz!/m@$L{!#EE~!#EE'!+Qd$!+QXILfQ!#E3$!#Do$=M!#Dh%SL|Q1KQLjf;O2SL}Q1KQHcf=O2SL~!#D_%8f:O3SM0Q1LQ!,4u'!;Rt$M1QHc!#5m&k!#;k$f:f;!/%,$SM2!#D['M!,VE-M3!#Dc~!#Dc&!+R~$!#k];!$ObI!#Dr/fW!#Do<BSM!$:m-!#Dr~!#Dr7Kw!#:2%r!#Dr%!#:f&!#Do'!#^]1!#Za+zO2SM5!#Za&yO2SM6!#Za-L^QLmQM5QM6!#Ef~!#Ef_EZQE[Q!#E#~!#E#sL!2;Z,SM7!#Dh+M8!#Dh~!#Dhs]QE_Q!#Cw~!#Cwr|!#Cw$M9!#CwKM!0e=%M8!#Cw~!#Cwa!#C$,!#As~!#As+!#@wD!#@XD!#?gD!#?:D!#>e~!#>e,L{!#>LN{!/Bi'!#>I~!#>IZL|QL}QL~QM0Q!#=\1M3!#=L+!'6K,!#=I~!#=I8Q!#<?~!#<?E!3Y,%M9!#<?RL0O2SM:!#<?&~O2SM;!#<?5:QM;!#<?~!#<?`jQEk!#<?~!#<?xRO2SM<!#<:,=!#<:~!#<:smQEo!#<:~!#<:rL2!#<:%>!$mx/L4O2SM?!$mx-L3O2SM@!#<U@<!}%&=!#<U~!#<U~!#<U~!#<U~!#<U~!#<UQ!#ST'82O3SMA!#<cMMA!#<c~!#<c~!#S%%RO2SMB!#<n+B!#<n~!#<n~!#<neL!#V<%M>!#<n&M?QM@O6O=i3[3Ha!~}$3[i3\3Ha!+HG$\i3]2Hc!s2$]i3^2v!,hQ$^i3_2w!s2%_i3`2a!s2%`Q>YQL6QL;!0bp&!$UL+7:O2SMCQ7;O3SMD!sD3<O2SME!7O{$MF!sD3>O2SMG!7Ox$MH!sD3AO2SMI!7Ou$MJ!sD3CO2SMK!7Or$ML!sD3FO2SMM!7Oo$MN!sD3HO2SMO!7Ol$MP!sD3KO2SMQ!7Oi$MR!sD3NO2SMS!7Of-MT!sJ3PO2SMU!7Oc$MV!sD3SO2SMW!7O`$MX!sD3VO2SMY!7O]$MZ!sD3YO2SM[!7OZ$M\!sA0[O2SM]!7OT$M^O2SM_O2SM`O2SMaO2SMbO2SMcO2SMdO2SMeO2SMfO2SMgO2SMhO2SMiO2SM!;0b%!t&-6~O2SMk!7P7$Ml!tc33O2SMm!7P4$Mn!sA07O2SMo!7P-$MpO2SM!74V%MDQMjQ!'\\$!$[Y$U!?#x$1=!sg%f0!yj$!z?$Yp+02[QMCfHQ7:Q5!+K4%Q7:Q2!%69$2O6!s|$FQMi!s|3<!s|2=!s|/WQMEfHQ7<!s|-<!s|3HQMh!s|3>!s|2?!s|/SQMGfHQ7>!s|->!s|3JQMg!s|3A!s|2B!s|/OQMIfHQ7A!s|-A!s|3LQMf!s|3C!s|2D!s|/KQMKfHQ7C!s|-C!s|3NQMe!s|3F!s|2G!s|/GQMMfHQ7F!s|-F!s|3PQMd!s|3H!s|2I!s|/CQMOfHQ7H!s|-H!s|3RQMc!s|3K!s|2L!s|/?QMQfHQ7K!s|-K!s|3TQMb!s|3N!s|1!~r,!t&,;QMSfHQ7N!t&-N!t&3VQMa!t&3P!u$2Q!s|/7QMUfHQ7P!s|-P!s|3XQM`!s|3S!s|2T!s|/3QMWfHQ7S!s|-S!s|3ZQM_!s|3V!s|2W!s|-1oQMYfHQ7V!s|-V!s|3\QM^!s|3Y!s|2Z!s|/kQM[fHQ7Y!s|-Y!s|/!ss2[!ss2\!ss/jQM]fHQ7[!ss-[!ss-O4!s$;!u3$lQMq!t>26~!t>2!y'/1fQMkfHQ6~!t>,6~!v13nQMp!u<33!s|25!s|/bQMmfHQ73!u<-3!v1>7!ss29!ss/aQMofHQ77!ss-7!v14QL6eQ>YQL9QL:g04hZQ1=Q!$ls$!'z='U!'z=eRO!'z=?!sE,!'z=1!s?,Ko!'z=Kg04i8QIBQ2H!uc$1QL8fLQ2HO!9V/$=QL8!vo$L9!vr&Kk!vh/Kh!vh'!sU&KkO2QKif0O6i3a1!,DB$a!$p$$fJf1g04j<f1Q2RQ2RQ6lf0O5O2i3b2Hr!so$!#Gf$!z<4i3c4HAF!$\N$ci3d4HAF!/nM$d!s:%!s2;i3e4HDI!s`%ei3f4HDI!s`%f!s:%!s2;i3g3A!<FG$3gi3h3Hms!s3$h!s+$!/pz$hi3i4__r!tB%i!u:$hi3j4Hinv!s4$j!:1|$n211100001012!s/$0!#EJ$7i3k3Hf!uu%k!sSEl2HR!s2$l!sRC!vi$6!sL'0!sL-127000i3m1!uh%mi3n5Hacc!uW%ni3o4Hac!uK%oi3p4Hsok!s4$pi3q3Hfb!s3$qi3r3Hv!s3%ri3s5Hpin!sk%si3t4Hsc!w2%ti3u4Hsc!wN%ui3v3E!t-&vi3w3Hw!s@%wi3x5C590!s5%xi3y5C588!/u=$yi3z3C9!/u0$zi3{4C17!/tQ${i3|3_H!#In$|i3}3SSW!s3$}!ux7!vr1~3_H!s3%~!sSD402_HpB0140!sR?2!sR$12B!tm$41i423AM!wZ$42i433AM6!s3$3!sl+0!t@;43AM5!sS$4!sSE53AM4!sS$5!sSE63AM!}x$46!uoE73AM2!sS$7!sSE83AM!wS$48!sSE93AM!s3$49!vrE:2Cw!vr$:!wL%i4;2Lw!s2$;!sdC!t?$|!s+$~!sX$:!tkC!vbCp!xx01!u+<<3Q2!uY%<i4=3Q19!s3$=!}{Ci4>3Q18!sS$>!sSE?2Q!wi%?i4@3Q3!tA%@!xxEA3Q2!t4%A!t4EB3Q2!up%B!sSEC3Q2!{Q%C!sSED3Q2!{Q%D!yMEE3Q2!{Q%E!sSEF3Q2!{Q%F!sSEG3Q2!vf%G!u&EH3Q2!{Q%H!sSEI3Q1!vY%I!sSEJ2Q!sR%J!u%EK2Q!vW%K!sREL2Q!u#%L!sRC!sF?!{?%M3A!<[s$4Mi4N3Wao!s3$Ni4O4Wlbs!s4$Oi4P3Ww!s3%Pi4Q3US8!s3$Qi4R3L5!y7%Ri4S3L6!xB%S!v>ET3L7!wm%T!sSEU3L8!{u%U!sSEV3L8!{u%V!sSEW4L18!u'%W!sTEX4L15!u+%X!sTEY4L16!u,%Y!sTEZ4L16!u-%Z!sTE[4L17!w@%[!sTE\4L14!u\%\!sTE]3L!}R&]!sSE^4L2!s4%4^!sTE_4L19!v_%_!sTE`3L1!uZ%`!|#Ea2L!v\%a!sREb4L10!uY%b!tUEc3L3!u&%c!sSEd3L4!v,%d!sSEe3L4!u'%e!sSEf4L1!#9~%f!sTEg4L11!u+%g!sTEh4L20!tX%h!sTEi4L1!#9h%i!sTEj4L13!x5%!#GwD4k3L9!sS%k!x6?!#4o$l2G!uY%li4m2G!#5o$m!s^+!#;x52123i4n3_H!s_%ni4o3SST!s3$o!yPEp3SPB!sS$p!sSC!s+$|!sLH~!sLG!#F3@!tm%q3SSS!sS$q!sSEr3RTC!sS$r!w1C!+[bN2!=FH%2!=FH_2!=FH'2!=FHB2!=FHg2!=FH'2!=FH@2!=FHQe!z#'s2A!{@%s!z`?!wb%t2A!#>Q$t!sRC!y}20!y}~!y}+u2A!|z%u!sREv2A!s2$4v!y{p!+mX%2;!y{W!%|Q$+02!+mU'2!+mU'!ERh:!+mUg2!+mU'!t?$!y{>!+mRQei4w3HHIpB214wi4x3Hfl!s3$xi4y3HKF!s3$yi4z3HIN!wW$zi4{4HOU!#5S${!zSE|5Hstrm!sU$!#5/Ci4}3H!#6&%!#TvD4~3HHD!sS$!#TvD503HPVpB015!zkE512HW!sR$1!sRE22HS!sR$2!sRE33Hsp!sS$3!{@Ci542HC!sR$4i554HGR!vd$55i562MF!s2$!#TuD573_H6!sS$!#TuD583_H5!sS$!#TuD593_H4!sS$9!sSC!y>D5:3_H3!ss$:!sSCpB014n!syE;2Zs!sx$;!sxG!#<e~!#<e0!#W@&5:i5<2MP!s2$<!w6E=2M!z#%=!tRHn!uFH!#?S~!#?S45>3Hsc!u;$!#X+?!{g%?4El!<>{$5?i5@3Eh!s3%!#X-D5A3Ew!sS%A!sS=i5B3HS!z4%Bi5C3HRZ!s3$C!t/ED2HB!sR$!#W_'10!u>;E3Hwb!sS$Ei5F4Hsn!tB%Fi5G4Hsn!s{$5Gi5H3Hs!s3%Hi5I3HRG!s3$Ii5J4HSPL!s4$Ji5K3HA!~_%Ki5L3HDI!s3$Li5M1X!s1$!Guj$gi5N2m1!s8$Ni5O4reg!v4%Oo").
Qed.

(* the literal's count read: a stride-4 tree entry, by its cell fact (the hook reads strides 1 and 2 only) *)
Local Ltac fq_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(** * f + 0x904 -> f + 0x92c: dyn_ltree[c].Freq++ (c in a1) *)
Lemma litB_blkL : forall regs m1 m Y c,
  DI m1 m Y -> AF m -> SPLL m ->
  getr regs 11 = zw c -> getr regs 2 = zw SP -> getr regs 27 = zw 2147450880 ->
  0 <= c < 256 -> 0 <= arr_get (ds_dyn_ltree_fc Y) c < 65536 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x904)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_fast + 0x92c)) : word) M s6a_rom)
    /\ DI m1 M (set_dyn_ltree_fc Y (arr_set (ds_dyn_ltree_fc Y) c (wrap16 (arr_get (ds_dyn_ltree_fc Y) c + 1))))
    /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c HDI HAF HSPL P11 P2 P27 Hc Hfq.
  open_m HDI HAF HSPL.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & Har & _). pose proof Har as (Cfc & _).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (Cfc c ltac:(lia)) as CFq.
  run_gen [(11, EVar 35%nat); (2, EVar 33%nat); (27, ELit 2147450880)] 20%nat [false]
    [RVal (EAdd (EVar 32%nat) (ELit 212)); RVal (ELit 0); RVal (EVar 36%nat)]
    [(35%nat, 256); (36%nat, 65536)] [c; arr_get (ds_dyn_ltree_fc Y) c].
  all: try solve [spill_rd | region_sep | bcond_close | fq_rd CFq].
  change (2 ^ 2) with 4 in *.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [DeflSlow6_1_free.KFc TL c (arr_get (ds_dyn_ltree_fc Y) c + 1)];
    af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; st_close idtac |];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc0 Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc0 | fr_weak Hfr]
  end.
Qed.

(* the literal arm's last run: lookahead--, strstart++, in the code's store order *)
Definition litC_st (Y : deflate_state) : deflate_state :=
  set_strstart (set_lookahead Y (ds_lookahead Y - 1)) (ds_strstart Y + 1).

Definition litC_pcL (Y : deflate_state) : word :=
  if ds_sym_next Y =? ds_sym_end Y then ((waddr! (AddrA.f_deflate_fast + 0x970)) : word)
  else ((waddr! (AddrA.f_deflate_fast + 0x14c)) : word).

(* vars: 35 sym_next, 36 sym_end, 37 lookahead, 38 strstart; &sym_end (SP + 104), lookahead's shadow address
   (SP + 192) *)
Definition LCRDSL : list (option expr) :=
  [RVal (EAdd (EVar 32%nat) (ELit 5904)); RVal (ELit 0); RVal (EVar 35%nat);
   RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 36%nat);
   RVal (EVar 37%nat); RVal (EVar 38%nat)].

Local Ltac litc_fin HDI HAF :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KLookahead; KStrstart]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold litC_st; st_close idtac |];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc0 Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc0 |];
    split; [unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

(** * f + 0x92c -> the loop's flush (f + 0x970) or the loop head (f + 0x150) *)
Lemma litC_blkL : forall regs m1 m Y,
  DI m1 m Y -> AF m -> SPLL m -> IREGSL regs ->
  0 <= ds_sym_next Y < 2 ^ 31 -> 0 <= ds_sym_end Y < 2 ^ 31 -> 1 <= ds_lookahead Y < 2 ^ 31 ->
  0 <= ds_strstart Y < 2 ^ 31 - 1 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x92c)) : word) m s6a_rom)
           (mkst R (litC_pcL Y) M s6a_rom)
    /\ DI m1 M (litC_st Y) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ IREGSL R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y HDI HAF HSPL HRG Hsn Hse Hlk Hst.
  open_m HDI HAF HSPL.
  pose proof HRG as ((Q1 & Q5 & Q7 & Q17 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q30 & Q2) & Q18 & Q19 & Q20).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6a_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6a_strstart _ _ _ _ Hsc) as C172.
  unfold cell in C5900, C5904, C180, C172.
  unfold litC_pcL. destruct (Z.eqb_spec (ds_sym_next Y) (ds_sym_end Y)) as [Hbf|Hbf].
  - run_gen LPINSL 40%nat [false; false; false] LCRDSL
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)]
      [ds_sym_next Y; ds_sym_end Y; ds_lookahead Y; ds_strstart Y].
    all: try solve [spill_rd | region_sep | bcond_close].
    litc_fin HDI HAF.
  - run_gen LPINSL 40%nat [false; false; true] LCRDSL
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)]
      [ds_sym_next Y; ds_sym_end Y; ds_lookahead Y; ds_strstart Y].
    all: try solve [spill_rd | region_sep | bcond_close].
    litc_fin HDI HAF.
Qed.

End Walk.
End FXG.
