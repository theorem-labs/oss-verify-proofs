(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 8dae7e549dfba4d28dcc9b2d9dd7682a *)
               
(*                       (ASan deflate side, footprint form;           item 3, the huff lz arm): deflate_huff on the
   dsl ASan image, the loop body (match_length := 0, then _tr_tally_lit(s, window[strstart])) in three runs, as       's
   DRlA6a_7 splits rle's literal tally: litA_blkH f + 0x160 -> f + 0x230 (match_length := 0; c = window[strstart];
   sym_buf's three bytes 0, 0, c; c left in a1); litB_blkH f + 0x230 -> f + 0x254 (dyn_ltree[c].Freq++); litC_blkH
   f + 0x254 -> the loop head f + 0x130 or the loop's flush f + 0x290 (lookahead--, strstart++; bflush = sym_next ==
   sym_end; a0 keeps the new strstart, which the loop's flush reads from it). Kit: DHuA6a_1's
   (                          ). *)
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
Ltac2 kr_t_DHuA6a_3 () := KReplay.lz_vm "#%XYI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DHuA6a_1<DHUF_FRAME6a!t$p9!t$&6a!v@25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!{@>Z!zsI1!xcrFdC56Stdlib6ZArith6BinInt1Z3mulC!{gr>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9r;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8\hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Bth!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LcB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#Vz;:comparison!t2>7!sL%eK!#Wi@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[;<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c6-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#yX?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!vHe!#|8&33FXG4Walk=!z#%!#jf$S!xD`=!#\o$!zy'!#o-UStoreOk<!tb&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#5>g!~5&A6a4AF!$$Oq4SPLL!v8V8PropExec4getrK!$/pC1!#U67!#Uv$1!#5}@4BvWf!#:{r?ds_dyn_ltree_fc!#yB9x00I!z@U4LibA5ExecF7mstepsF00!w'`mks!#f\g!$+4%7s6a_rom!}xy8litB_stH!}s`4cel!#8qY9!#y0$Tac6reg!#_E4!#Ru22!#>/Y!$0p%6BR!#a?]!#bz&;d!#rWk:dsl_arrays!|Ff9TreeM!s0$!|;$len!toc9dsl_pendA!sob8d!#G}&!#Avo5dsh_K!szq9dsh_flush!#8cq6dka_hiC;!s|a7!#Lh%:HIGHMEM_LO!twr!#lq%s_amem!t}k8amem_rng!#;]gRtCellsA9rt_c!s0$!tvdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#A=2rwin!x^h!vn%E1<shbase!xb%!#T375proj1!x/k9!t>&ok!x5j6uar_on!#IUVLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#ECA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#6S$!{Mk7A_SHGOT!svpVAR!#6FkSHB!$#r<div!w#g7TrApi6a6ubt_S8!#@8qUBT_!#aQ=modulo!#UL^Slow6_1_free6wf_wsz!suolbs!suk5wf_ao!#r959SatDivModCZ_div!$#Y%!$$p&!sWBmod!sW2!#QB~_dl!t-{d!#RJ%!t-~!u6x=ds_bl_!u4z!t+/!u2u;!t+%coun!#kgs!$R~%p!$:6sds_depthK!#yH96Forall02I!#U7X!#TM$8sideco!$]x\!sn+c_denot!#V'b3mkE!$R';3app!#W4cNoVa!$NVZ!sm,2F0!uadF0'K!x'i5!snY!$TL,4expr0:!snj3!snj2!snj9!snj1!wvj1K!#i6?5Instr;branch_!sX$2!#@Ag!#BQ$Sym6sh0_rd!$$YM3!#dj^3rdnC!wIc2ed!$K4C1!#m/:?!s<26BvBase=!#oN%e_to_ZC3!#K]$7tactics<f_equal_hel!#4#Y!#dw%<cell_read_at!#DX;9mod_small!#8DB1!#7T_9scs!#7Uh=!t^%_o!$7P$!stb7pins_okI!}di0!z1ev!uJd8vb_go!#9he8f!soj7rg!so$!#>w_6!#a~$!#UeW!sl51!$Ip<div_mo!#Mt<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!$4}J!$FW>3Pol!#wE-!$Ty53!$$IE7!~t`7flat_ok!#B]<snd!t0`6sok!t/@fst!#7gJ>Riscv!sE+8store_ok!|+c>symex_!su'!#z22!$ES%e!$DiEe!$EwA7!$Fb%!sMB9and_morph!sOB6eq!su%!$:;6!$Gr$fl!sjCmkapp2!sLB3in!$I768ZifyInst7Inj_Z_Z!$HpD!#IGe8!#4}%!#5nV!#~c,6acc_in!ska<rng_acc_litZ!#}ox4FRsd!t%y3FR!$;}Z!wT%F7accs!};\!sl'8run_accs!$04o5dhuCA!z+c;entry!%6/$!u\a<symexF!$Uj$!#<4_9sym!%7i%1!#LWi<!#>[`s!vD$!#>[b!sl&1I!v;j!#X1`3run!%;g=N00!#o<@5bv_eq!#=8`reg!|m]!vu+_reg!#Dtdchanged!sndsr_pi!$-LZ!uJ&5sr_i!#@&ainv!vyc4s_pc!sh`9mem!#NX^!v-+_log!#RjRZ_to_le_!%1fh6szwr!$Ath!$av,DI_st_fcK!#fFrtree_id!%/Rg!$6l+4toff!sxp5tsiz!#9qV!#qe78sxaddm16!#k:sset!#mDm!%2J-se!#l4t!txt6wrap16!$0Cq9AF!$Lw]!%=#%D!%=i$_!~Mf!#]t%;!$Tv,!so`A!$Ug-later!$yI9x!$|Br7DI_eqs!ypt@set!$Kk/!v>`@cell!$jP-!#<lb:!$H&$_sub".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_1.
Import DHuA6a_1.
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
Local Abbreviation SP := (sp - 288).
Local Abbreviation K := DHUF_FRAME6a.
Local Abbreviation FR := DHUF_FR6a.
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
Lemma FRf : rng RNG (sp - 5008) 5008.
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

(*           (C5              relabel, by            's          ): r2's image-shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals);
   lia cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
(*            's                 (    , proof only; applied here by           with            's           ): keep only the Z-arithmetic facts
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
    symexF s6a_segs dhuCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

(*           speed (C5             ,    ;            's              edit, by its               /              ): the computed frame-offset branch before the two lia same-cell branches (each frame store paid two failing full-context lia before it) *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 288, HB1 : sp - 288 + 288 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DHUF_FRAME6a in H.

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
  ltac2:(KReplay.run1z (kr_t_DHuA6a_3 ()) [] "#'`8p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007fS1Af4f3f2O<g009=S1Bg009XS1Cg00:YS1Dg00;mS1E!uR5<KS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=0S1M!vP:Q1@O6S1N!vu1g00>AS1Og00>^S1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@=S1S!wiFQ1@Q1Af5f4g00ANS1Tf3!xR$BhS1U!s2&D@S1V!s2&EXS1Wf3O1O?!t8%G0S1XQ!y;$GJS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HdS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JAS1[g00J]S1\!u,&AO2S1]f3O2Q!sB$K:S1^!u<$KWS1_g00L7S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00LWS1af8g00MYS1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00N]!uEC5flushp,2ra!uR-p,2HHO<g00P4!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QMS1cQ1Df@g00RPS1dp,1pO!#5}$!#4k$SXS1eg00T7S1f!s8$TVS1g!vA$Tf?O1!ua$UhS1h!s:/O7!w&$!t'+W:S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9X@S1l!t#'jQ!se,V!se1V!se-g00YFS1m!sj'ZQS1n!sj%!vm&1SQ1W!sX$6!sV%[WS1o!sV$!sH$!sD'4!sD%\`S1p!sA23!sA%^<S1q!x#MAf@!sg'<g00_QS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`cS1sf[O1Q1B!sn%!s3&g00b:S1tg00cAS1u!tyBWfZO1O8f\f[O!#Lw%dSS1vf[Q!#\}'@O2S1wQ1@O3Q19g00eWS1xQ1XQ1;!u4%f0O1g00f0S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fRS1}g00g`S1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i9S21!s`+O2O1S22g00jTS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l1S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lO!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00mjS2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nGS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00ncS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1100S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/16S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012;S2{!$AW3!$G;<!#9F7!#9C-4O1S2|!#996S2}O6!uM1Q1R!tz&g!tz&e!tz%dO3S2~p+01f!$BuN2}!$J+5!t\1S30!tA&h!tA531Q2~Q1T!tG%1Q1U!s0+V!s0+W!s0&O?S3!#DS-Y!sH+!$>P8!sE+!$>S5!sB+!$>V0S33O2g012V!#?kS2}Q30p,2HH!v}$!t/$!ud$!ub$p+01`g0140S34!#A72f!vH$2S35O1S36!#:y&_Q35!s>%7Q!s[&:!v^%2S38O1S39!sQ-!s7$:O2S3;Q34Q2!sr$<!sG&26O2S3=g014US3>Q1jQ2NO2S3?Q!#?7%jO2S3@!sU'NO2!s?&2OO2!#^B$S3A!s/'!#<l'!s\$Cg015=S3Dg015YS3E!t,%f1O3pB0000i212HapB0121S3FQ3CQ3D!t9'!t-+pB1!sF$Gf1g016=S3Hg016Wg017=!t<'O2Q3@eS3IO1S3JQ3A!x=$=g017^S3Kg018>S3LO1Q1>Q3LO1g018jS3M!sK%9HS3NQ1=f!xZ$O!t8$9fS3PQ1=O1O4S3Qg01:DS3R!s8$g01:bS3Sg01;FS3T!s;'<1S3Ug01<PS3VQ3Vg01=0S3Wg01=PS3XQ!sQ&Q3UQ!sG$Q!sB$>4S3Y!tX%>_S3Z!s1%?BS3[!u>$3O2S3\g01?eS3]Q1=Q30O2S3^O3S3_g01@HS3`Q!sT&!#Du%2S3aO4g01@oS3bO7Q1yQ3VO1Q!tU9Q!tP$Q!tK$Q3\Q!t6%2}O2S3cO3S3dQ3`Q3aO4Q3bO7S3eO8g01AO!ss,WO2S3fg01B1f0f2Q!wo$BcS3gg01CCS3hO2Q1XQ!s6%cf0f!w~$hO3dg01DO!t?$9f1O3O4S3ii224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E&&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7c$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$!}U$!#w/&!wI%j!~@&eQ36Q37Q39Q3;Q3<Q3=Q3?Q3BQ3FQ3GQ!{c-!x7$KQ!{\/Q!{W$Q3Of1Q!{W%!yq$kO4Q!{@&Q3S!y49!yK>g01DnS3l!yP'aO3S3mQ!zP,F!zP+n!yU+o!zN,oO8Q3fQ3i!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Nh$0f!t/$p!yj$!s9%1f2O2!uX%q!xH5!s+$=f0!#<?%_!#6G+kO2O1S3r!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q32Q33Q2{!$8-$Q2~!$H'D!#8A&!$H-+!s8+!$?T,!sq$!$@78!sg4!s8,O7S3s!sj1!$9f8!sj4V!sj0t!sj$m!sj'!$4]5!sU'6S3u!sS$o!sS%!sJ$!sF-4S3v!sF$p!sC63S3w!sC$q!#?TI30Q!#>r%!sj+<S3x!#q$,!s=&!#?1A5S3yO2S3zO2S3{O2S3|O2S3!}9$~O2g01EQS40!#>D]Q1fQ1kg01FhS41g01GSS42!s<%O2Q3@g01GkS43g01HPS44Q1=Q42Q1_Q2Ug01HoS45Q1fQ29Q3HQ1=Q29O2S46!x4$j!s:&1jO2S47O<!#35G!#3+3!#;>$!~r,!#9$?]!tS,8g01IQS49!s<&!tU%:!~S&!~C;Q3@f0!|oN4Q41!v1$k!$VZ&!s%2kO1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4A!#@X$!#[9$2|O1S4BO2S4CQ43Q!w;1Q45!vz&47Q4AQ4B!w'&!sX%D!w'~!w'+4:Q!vs+!tE%E!vsC4C!vsQO@g01J8S4Fg01K?S4Gg01K!#7g$=O2S4HQ1fg01L;Q2}!{[%2sp!{`1O6S4Ig01MNS4J!s`%Q29Q29O4S4KO4S4LQ4GQ4HQ1kQ4IQ4KO4!|d$MnS4MQ1Dp!#J-$!#6%Fg!#6%3!s8$p!#H//UQ!#G}4g!#G}%4NO1S4O!#GR+!s7%PO2S4Q!#H$/fO2S4RO1S4S!sT-R!sl%T!|e~!uw'O2S4UQ3`Q4U!xeC1[!vT,!sc'!xwCS4V!xz/S4WQ4OQ4QQ4SQ!uV=p-0Q!#?I6NQ1=f!u%$X!#?<Ag01O=S4Y!#?XSQ48!{v$\!v+&g01OaS4Z!sX7f3O6S4[!#G#J48Q3`!t$,S4\!#@+Bi2>4__p!#EO$>!v4&1B!#M?$f!#EA,29!v5%]!#?s3>f0Q2X!{^+fMO3!wxA!wu/!wrC>!#iO&7O1S4^O2S4_Q!#O:'4^!#O:+JQ1j!s7$S4`!#OE'4a!s/'b!#N`%!#O0$4^!#O0+!#O&%4c!#O&/!sk,!#O&%4dQ3JQ4af4Q3IO1S4e!y],1!#Nn%PES4fQ3Lg01PeS4gg01QQS4h!sD%R:S4i!sR$kO2S4jQ!s?$Q!s:&!$h4%2S4k!s9'!}q$lO3S4mO3S4ng01RcS4oO2!zw'O3S4p!#GG2!s+%kf2!}k'O4f!}w+O4S4q!#GWB!{<:!zb:5O6S4r!~pB!#H/%g01SOS4s!uo$:!#H2&4O2S4tO3S4uO3Q3`g01T2S4v!sL&11Q2M!uc%w!{A&O7S4x!{{,!#InTQ3ag01TUS4yQ4u!#4G&!#PuH!#JK&!u=&UQ3aO3O3S4zQ3`Q!u,,8O3S4{!}C+|O8!#JKH!#JC$!}I1!s%%Bf3!#JQ&!#nU$f!#y\$!#m_%4}!#[S$f!$6/%f3O2S4~O!s['!s=%!#6X$f!$s;$!{N0!#K+7!~C,V!#]++!#:l-21!#:l$!~_'PfqO6!~a%i2?!#P\$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OJ!}D0!{{;!#PP&!|%/!|5:!|2Z!yPAc!#Pg,5O2S50!z8'!|j:4O6S51!zX/!{QWZQ1=Q50Q3^!|m$!#8p+!s}+4\!z[P>S52!zX-!#^z$}f1!#W0$!#WA%2!#[0$53!#9:,2!z+B>S54f0Q2P!#W['mfUp+01bO!#WG$!#9LGS55!yFB4_Q4bQ4cQ!#7}&Q!#7v3!y[6Of!#6c33!yT-!s2-!yV\!#6GC!yS$2|O2S56Q3`Q!#5i,!y;amQ3`Q56!#5aP!s[$!#5:'!#57VS57!#5:6f!#5'&Q3q!#4l&f3O2S58!#4bKS59!$'@%}!ye$O2S5:!#Y%4oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5;!z;B1=!s%34fQ3LQ4g!#>Q/4=O2S5<!s:1<O2S5=!s:'jQ4kO3S5>O3S5?O3S5@Q4oO2!sw3!sl3;O2S5AQ4lO3S5BO3Q!#?;15CO3!#6@8NQ1=f4O2S5Df2!s5&5O2S5E!#6=$!sL%!{m%f3!s\06O2S5Ff6!|4/S5GO4S5H!#H;DU<S5I!{=V!#=C$!#g@$!|J%SO2S5JQ3cO3S5K!s-$!#G]05L!#>?P!#@V'GO2S5MO3S5NO3S5O!|`$K!#@A+5P!#@AaQ4yQ5N!}Y4S!v6\nQ4tO3S5Q!ty$J!ux+R!#9gfJ!#9g+!#dj'5S!t$+!x=W!#BA$!su+!sSA!uL%!xF-T!#4Q$S5U!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%CQ!~:4g01U`S5!$4@'\f5!#j5$5W!#l%$0!#fr'!#CZ&4O2O2Q5WO2O2S5X!#CZ1!||$Y!#CZ'4!s7%Zf7O2S5[!#<j%8!#<j%\!sD%]Q!tO'f4!#D2-5O2O2f6!tP+6!sl%^!~@%_!#6e3!#6qBA!s+$B!s+$C!#hm'!#Dc'!#he%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3sQ3~Q!#cpc4;!#`:&fQ4;!#Px'!$;m%!$:L$5`O2S5a!#__9fQ29Q46Q4;Q5`!#__%!sX%b!#__~!#__'8!#__+!tE%c!|F+!#Yx95a!#cTW4;Q!#bt&5`!#`s$5d!v39!v&%5b!#bl%!#ba~!#ba+5cQ49Q!#bVD5d!#bVRQ4FQ!#aO'4;!#aO+Q!#aJ-!#oZ<g!#oZ3!#a@5Q!#LlF!#e{c3`Q!#ieD1[!u;$j!#`#D!vH/S5e!#_|]!#_rC!#Gs;\Q!#^{/!#^ND!#Ej&f!#^I+!#L#$!#^I&!#^?6S5gf0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V:S5!s1'c!sT$jO2S5iQ4kO3Q4lO3!#D+5j!wA,!#[rDx!#@be4t!#K=P!#B_4!#Yx$5k!#KV/S5l!#Yjc!#YJ+f3!#Y?,4~!#Y3MS5mf0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q55Q!#KKd!#JR'!yV$Q5iQ5=O3Q5>!yI,5CO3S5n!yD+!#I>CQ!#G$hM!xN+o!suC!#FHD!#Eha!z1%!#Eh+!#E;+p!z:VA!#E'$!#D{:Q!#D<+f5O3Q5[Q!#Cb05Y!#CV%!#CCbS5q!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$tQ3}!#CAe<!#CA,<!#CA+QO2S5r!#C4B<Q1Q!$#r&!sX$s!#C4~!#C46!tE%t!#@=Cr!#C4X<!#C4'1Q!#C4%u!#C49!v&$5s!#C4~!#C44t!#C4Iu!#C4`<!#C49!$2|<g!$2|3!#C45MQ!#@|HQ5fQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3k!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$Lz+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Ef4!#o0;5G!wsE!#;79!#^?T50O3!#[1$!#^-,!#>%f0!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_uQ3|!#:ye>!#:y,>!#W</GO1S5vO2S5w!#;%B>Q5v!#W7&!sX$x!#W7~!#W77!tE$y!#82Cw!#;%X>!#W7+v!#;%%z!#;%9!v&$5x!#;%~!#;%4y!#;%Iz!#;%`>!$9`/WL!#;'+!$F=9g!$\w$!#:l+I!$Fq$!s\DO6!#;;Q!st,f=!#;;O2fe!#;?_!#V]l[!#5}I!$DU%gO2O3S5{!#;0;!yH@{!#vi1!#WoF!#Wl'f1!#h2'2gO2S5|!#v]&!$P=%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$t@/g01X]S5}O2S5~!tO$eQ55!#Yl$!zH$!s7$;!s\%!s7$Q3:O2S60!sS&!#<@L!#R?'5?!#u|8=Q!#uc5O3S61!#A[B!#<}$D!#<}-S62O4S63f1Q!$VcF!#u3h12Q2RO1S64O2S65!#u;$66!#u;4!z'G66!#=ai!tu%aQ3nO3S67!t&$5!#=o2!#so\65!#so+a!#>n3!#U&V{!sr1!sS@!uF%!vw+!#UT$!#@0TQ!#C|/!#s5,3!#s5$68!s-&9!#s8&5|Q68!}z'58f4!$0H'5!$`t$3O2!#Ur+3!~@$!sK'5Z!$7f$!#UsL!#Ai&!#A_'!~m'6!#AK,7!~w-!#7g<!tb%5!$pi%!t^$60!%$E,O2eO>!sR$!#Ao$vQ3{!#Aoe@!#Ao,@!#Ao/5O1S6:O2S6;!#AoB@Q6:!#Ao%!sX%<!#Ao~!#Ao6!tE%=!#>xB6;!#AoX@!#Ao'6:!#Ao$6>!#Ao9!v&$6<!#Ao~!#Ao36=!#AoH6>!#Ao`@!#Ao/YeQ1}Q20Q1}!$a|%!$we$i!$we%!#Al&O3!%-I-!$To6f0O2S6?!#VB$!s3%@O7i2E1!$rk$Eg01ZC!%>d'!#B;&1S6A!tK+!tH%!t7=6?Q6@O7!sv%p+01EQ20f[O6!se,h!se>2q!#X0%2!tm$BO7!#Xl+i!s^A6Bp!$x7'f0!$V~5h!$V~%6CO1S6!$MC&1_Q6C!s>%E!$V{/gO2S6FO1S6G!sQ-F!sQ%HQ!$Ti0Q6DQ6EQ6GQ6H!#EUDr!u@,f9!#EVO!t5A!#YkC!{e4Q!#EUY5!$<KD49!#E?74|!$C2N!$C/-f!~x$3p!#Dl2!$,&,2!$J64!#9G0>f0Q2pQ2q!wH-<!$m|/!#E&T!xiH2Q!$DK2nfVp+01c!$DKN!xnYQ57Q59f0Q!$?$520!$?$&1fYp+01e!#\Ya!tpA!#\P1!#F[9!$=6$!#\>,!$=185Ef5!#Fr-I!$F:F!#\eZm!#\O:5U!#[YZ!v+3!#BX-4!#BP%J!$6g'S6KQ1[Q3pQ6J!{f-3f4O2S6Lf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6M!sZ+^f5f6O2S6N!#ByR!#qn$!$wt6lO2O1S6Op+01m!}$17p+0!#:c$bO8!z+-!#]b=i2F2Z!w$%FQ6A!#9H$o!#;T+!%4;&f!#;T$eO3S6!&%;'!#7u$1O4e!sg$!#C`$wQ3z!#C`e?!#C`,?!#C`-2KO1S6QO2S6R!#C`B?Q6!#rT&!sX%S!#C`~!#C`7!tE$T!#@iCR!#C`X?!#C`+!#rT%6U!#C`9!v&$6S!#C`~!#C`4T!#C`IU!#C``?!#rT8!%KK+!#@f24P!v>$G!$/l$Z_!%}Q$1[?!#@b-Q29O4i2G1ipB012Gp!#_'/AQ!$mmH!#@,+m!t_,!#@,Q!#rrd!s%%!#Xk2AQ4n!#Xk3!#n[=!#9='!#8n,!s20!#9U7!s+$6I!s[3!#9r/5Q3kO4!$Xs^!$^k87O6!#`_J!s/%!#Yi$6O2!%1c,5O1O2O3S6VO3S6WQ!$YYm!$qU%!$Q<$LO2S6X!t#&S6Y!#Z@h6XO3Q4yQ6V!t$+Z!#De/!#q3a>!z#61Bf5!#;H%0Q6L!$h]'!#Ih$!&ej$X!y,$LQ6N!$6B$6M!$6;6!$-ZH>f0Q2kQ27Q!%uu'!#x>%1Q!%_03!s>%!%bY$!}G+<f]faO9!}K-!#x]~!#x]-!}Q8!$Z3%>O2S6[Q5@!}\'!sM26[!#ce8!}zD!$Yu$7O2f8!}L-4!~%H!sh/8!sh2!s2/!#D~,8Q5F!~=I!#DvY!}L%!#zGM!|lE!|4-!$Us$!#zA`i2H4__x!#Tq$Hi2I4__x8!s4$IQ!y+;5VQ!#Eu$!|W$5^O2!#E|,29!$TU$!%k#%f3!&iJ$^f8f9O2!|c&N!&i_&5\!$8S$!#F8&5!#F8-6O2O2!&j1,7!xG$5!#F2;!$9-O!s+$H!s+$If0!}[21mO1O1!#bf1!%ir3m!}h66fYf]p!#c/+=!}r-!#Fp=Q1pQ!#FA43!#FA-xQ3yQ2{Q1sQ2~O!&:i+!s4$S6\Q1!&5;A!%<p$!%<5+8!%<|$O3S6!%gK$vQ2~Q3jQ2}O3S6^!&0$1!#\x9f1O4!&0=5S6_O2S6`O2S6aO2g01\Yg01]k!sb$Q2~fxg01_>p!#Ze&g!#@R'dg01`I!t2&!tS$BQ1[!t;$g01aRS6bQ18!#M<$c!#E>%cQ60!yD$nf1!#TRG!#5<=5A!$Kd,!$K>,!#q{44m!#q{7d!#5?1!#qQ$!#4T-k!#qv0e!s5/O!$wxw!$q:$!#n$I3aQ49!#=B%56Q65O3S6f!#?Bh6fQ!$x#7!#?4W_Q!$ri7!v?;e!umM3dQ3cO3!uj+S6g!#p}e!{0$f!$TO$2Uf1Q58!#TL$hQ1[Q6Lf1O2S6iQ1[Q5!#UB%j!$U1%6!#q-$2Uf4Q69!s\%k!#pdN!#T^/m!#[O%1nQ!|\%8!&v3%!#T]$!~@$c!#pt/!#LmB2i2J2Hx!uk$J!s+$0!#O1G!#^k5lfTp+01a!$|8O6l!t=B!#^nU1n!vE'ofW!v1%!$vp`6mO8O5Q2{Q6\Q6ag01b<!#7l%4fQ4HQ!%Bo&p!%hy$!tY-d!#YX$nO4Q3KQ4HO1S6oO3S6!vQ$gQ!%g#$Xftg01cVQ!s=&p!#6X3dd!sB'O2Q6lQ6mg01!%Y7$eQ6nQ6o!s1+!%WkI!$-e>!|}@\!#~g1!|g?!v5$[f0f0O2!{J%!%[;%O1!wX-!#QiB!%Z5L!#j[>!#aqD3m!uKH!#34$!~z'[Q3pQ3p!uV'!}z%f0!#?g&O2!u_MO7O9!#VD$g>S6q!ys6fQ3:O4Q6oO3f0O2g01hFQ2}!#^Y-!%JW3p,2HL!#<NB!#N62!#;T3!s+0!#So%4Q6e!#IT@!sO,2!#J10!#I3[!%5-W!$-z&64!#ry$r!#<DY6r!#Tx+!sr%O3S6s!#9e'g01i_!sr7O5!#<nbs!#<nr6r!sr3!w8:6g!#X_:6O6!$-MZ!s+$!#UD35VQ6hg01jCS6tO2Q6iQ6j!s<$kf7!#T}S>f0Q5V!#E^%,1Sf7!#<x$7!&2X%g01j`S6uO!#tA$!sQ'!$x{+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&0<&!sH-d!sj2n!sH35~!sj2!#L/'!sk,l!sI$6tO2!s$/Q!#lS%f7!#>n$6p!#lMQQ!#4>3!#K:%4!#4U2,1SQ6u!s>4!&5C/!sC5i!sC?!$Y$&2_!sC5!&3|-!s`5!&3^&5!tw5!&2v0!#6S$!s$1f1O2eQ6qg01kd!%Z8>!sO$O:!#A|-O8Q2{Q6]Q6`Q19Q1xQ6q!#OLIgO1O8Q6cO2O1g01m0p!#gS&ip+01j!#O1+f1frf1f0O2O6!#CI/6]e!tM$^Q6_g01n!%Zb$!wx%!%~Q1flO6!#PB$g01o_!t:,!t50m!t5&5!uZ04!#Y~&xefj!s4'!s:'2ep+01[!s3$!&'xN31!#AL%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#Y\$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%bm$hi2i3Ha!sy%ii2j3HS!%|/$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 288, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DHUF_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L32 & L8 & L24 & L152 & L144 & L160 & L16 & L136 & L176 & L168 & L120 & L112
                      & L104 & L96 & L88 & L80 & L72 & L64 & L56);
  unfold cell in L40, L48, L32, L8, L24, L152, L144, L160, L16, L136, L176, L168, L120, L112, L104, L96, L88, L80, L72, L64, L56;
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


Local Abbreviation FRMSL := (DHuA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DHuA6a_1.SPLL S flush sp).
Local Abbreviation SPLLT := (DHuA6a_1.SPLLT S flush sp).
Local Abbreviation HREGSL := (DHuA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DHuA6a_1.fp_towerL S p zp).
Local Abbreviation FRETH := (DHuA6a_1.FRETH S sp).
Local Abbreviation FREGSH := (DHuA6a_1.FREGSH S sp).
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DHuA6a_1.FRMSL in F;
  destruct F as (F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DHuA6a_1.SPLL in K;
  destruct K as (K32 & K40 & K24 & K0 & K16 & K152 & K144 & K160 & K8 & K136 & K176 & K168 & K120 & K112
                 & K104 & K96 & K88 & K80 & K72 & K64 & K56 & K48).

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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 288) by lia; assert (HB1 : sp - 288 + 288 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DHuA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DHuA6a_1.SPLL; repeat split; frame_cells|];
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

(* the loop-head registers (HREGSL) as pins: S = var 32, SP = var 33 *)
Definition LPINSH : list (Z * expr) :=
  [(8, EAdd (EVar 32%nat) (ELit 212)); (9, EAdd (EShr (EAdd (EVar 32%nat) (ELit 96)) 3) (ELit 2147450880));
   (22, ELit 2147450880); (19, EAdd (EVar 32%nat) (ELit 160));
   (18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (21, EAdd (EVar 32%nat) (ELit 172));
   (23, EAdd (EVar 32%nat) (ELit 152)); (20, EAdd (EVar 32%nat) (ELit 96)); (24, EAdd (EVar 32%nat) (ELit 5888));
   (25, EAdd (EVar 32%nat) (ELit 180)); (26, EAdd (EVar 32%nat) (ELit 5900)); (27, EVar 32%nat);
   (28, EAdd (EVar 32%nat) (ELit 5904)); (15, EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880));
   (2, EVar 33%nat)].

(* the frame cells across a run's stores outside the frame *)
Local Ltac keep_cells :=
  intros a0 w0 v0 Hkc Ha1 Ha2;
  repeat (apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  exact Hkc.

(** * f + 0x160 -> f + 0x230: match_length := 0; c = window[strstart], sym_buf's three bytes 0, 0, c, sym_next += 3 *)
Definition litAH (X : deflate_state) : deflate_state :=
  let X0 := set_match_length X 0 in
  let sn := ds_sym_next X0 in
  let lb := ds_lit_bufsize X0 in
  let c := arr_get (ds_window X0) (ds_strstart X0) in
  let X1 := set_sym_next X0 (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X0) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))).

(* the reads in the code's order; vars: 35 window, 36 strstart, 37 c, 38 PB, 39 lit_bufsize, 40 sym_next *)
Definition LARDH : list (option expr) :=
  [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0);
   RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5888)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 37%nat);
   RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5900)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 40%nat);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].

Lemma litA_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs ->
  0 <= ds_strstart X < 2 * ws -> (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * ds_lit_bufsize X ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x15c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x22c)) : word) M s6a_rom)
    /\ DI m1 M (litAH X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 288 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ (getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4)
    /\ getr R 11 = zw (arr_get (ds_window X) (ds_strstart X)).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hs Hwb Hsn0 Hsn3.
  open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q15 & Q2).
  pose proof HDI as (_ & (Cw & _) & _). pose proof HC as (Lw & _). rewrite Lw in Cw.
  pose proof HAF as (_ & _ & SSW & _).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (amem_bndS _ _ AM2) as B2.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (ds6a_sym_buf _ _ _ _ Hsc) as C5888. pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900.
  unfold cell in C172, C96, C5888, C5900.
  pose proof (Hwb (ds_strstart X) ltac:(lia)) as Vc.
  run_gen LPINSH 90%nat [false; false; false; false; false; false; false; false; false] LARDH
    [(35%nat, 2 ^ 63); (36%nat, 65536); (37%nat, 256); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 18)]
    [W; ds_strstart X; arr_get (ds_window X) (ds_strstart X); PB; ds_lit_bufsize X; ds_sym_next X].
  all: try solve [spill_rd | region_sep | bcond_close].
  apartF 0%nat 5%nat A05.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M
      [KMatchLength;
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0;
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) 0;
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (arr_get (ds_window X) (ds_strstart X)))];
    af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold litAH; st_close idtac |];
    split; [the_AF|];
    split; [keep_cells|];
    split; [unfold DHuA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
    split; [split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity]|];
    reg1 HR Hfr
  end.
Qed.

(** * f + 0x230 -> f + 0x254: dyn_ltree[c].Freq++ (c in a1) *)
Definition litB_stH (Y : deflate_state) (c : Z) : deflate_state :=
  set_dyn_ltree_fc Y (arr_set (ds_dyn_ltree_fc Y) c (wrap16 (arr_get (ds_dyn_ltree_fc Y) c + 1))).

Lemma litB_blkH : forall regs m1 m Y c,
  DI m1 m Y -> AF m -> SPLL m ->
  getr regs 11 = zw c -> getr regs 8 = zw (S + 212) -> getr regs 2 = zw SP -> getr regs 22 = zw 2147450880 ->
  0 <= c < 256 -> 0 <= arr_get (ds_dyn_ltree_fc Y) c < 65536 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x22c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x250)) : word) M s6a_rom)
    /\ DI m1 M (litB_stH Y c) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 288 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_3 ()) [] "#5GTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g020gg000SS10g00<KS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8!sd%@O1S1ApB1!t9$BQ1Bg002]S1Cg004=S1Dg005;S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1Fg007fS1Gf3f2f1O<g021SS1H!s]:Q1FQ1Gf3O8g022gS1I!sO%5flush!sI$f4O4g00G0S1J!uC$249S1Kf7g025:S1LQ!vM$;mS1MQ11Q!v`%NO1S1Og025]S1Pg0269S1QQ15Q1OO2dO3O2g00MYS1Rf3O1O3Q!t+$Q1Kf8Q!sz$Q1M!vI$S1SQ1PQ!sc&S!sc&Q1Rg00K:S1Tp,1S!sS$!wb%1!s+1!wq&UO1S1VO1S1WO1S1XO1!s>%YO2S1ZO1S1[!tR/9!tR-!x^,\!tW-\!tW0J]S1]!vp&M!yE41Q!yA%^!tD'_O1S1`!s2%aO2S1bO1S1c!tP/:!tP1!vn$dO1S1e!tS-e!tS,!tF7!s%A1!s%O!ux&fO1S1g!s2%h!uD%!s$1S1i!s=7!sE,j!s,%kO1S1lO3g009=S1mg00JAS1ng00l1S1of7!y7$nGS1pf7!uS-;!sf%qO1S1rO2O2Q1mQ1nQ1og00UhS1sQ1Dg026\S1tf9O1f8O3S1uO2Q1pQ1u!vF@!s|$v!t{,w!s,%xO1S1yO1S1zO2O2f8Q!}JH!|k&<f;f:O<Q!u[$9XS1{g00:YS1|!yB:!s+/!s//!s5+!{3$}O1S1~!v{020!s,%!w=522!t::1Q!sT73!th=!s/$!t7%!s^54g00=0S25!v0=O6S26!vU1g00>AS27g00>^S28!sV$O1!tR$7O1S29O2S2:f<f;O;!ve%@=S2;!wIM=f<g00ANS2<f;O1g00BhS2=!s2&D@S2>!s2&EXS2?f;O1O?!yo$J!yd$0GJS2@f;O1Q2@!tm&O3!sG/HdS2A!sG%A!sG-JQ1DQ28!s?%!uO'O3O2O2O2g028<S2BQ1>Q1>Q2BQ1!s%%mg028VS2CQ1|p,3RNGg029^S2Dp,2fxfA!~z$<!wk41!wk0!s861Q1^O1S2EO1S2F!w|'G!x/,H!xB5IQ1PO3S2Jf?g02:_S2KO5Q!tY'1!tY4!{#1!sx7L!sx&Mf0Q2KO5S2NO4!vk$!|dN@f0g02<2S2Of>f=O2!|p$Q!#;0B0O8S2P!sP$Dg01HPS2Q!#37$=QS2RQ1|fBf2f1f0O5Q1nQ1bf3O2S2S!s3$Tf4g00KWS2Tf3O1O2!t%$O2S2UQ!sc%6f5f4f3O5!#=n$!#=t%2V!s/%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S2WQ1Jg01BcS2Xg02>SS2Yf0g01PES2ZQ2W!#8n04O1S2[O1!vy$Q!sG0O!w5&\g017^S2]Q2W!zC$3S2^!zD$?ZS2_O3S2`!#9v+3f1O2S2aQ1KfCf1O2O3!u:'31r!t|$!{,&O2i241MpB0124O2i251R!s3$5O2f0Q1{Q1|Q22Q23Q24Q!~[3Q2:!x-$;Q1mQ!~2O@f?Q2<f>O1Q2=!s,%>!s,%?f>!}v0Q2@!s?%!}q6Q2A!sB%!}l7>!}l7!tvSAf@Q2<f?!tv%!s,$>!s,%?f?!tv4?!tv>?!tv;?!tv5Q!#3]6Q!#3X,!}x+EQ2JfC!}?$Q!}?WDf0Q2OfBfA!}:'!|n'Q!|i$!|#&F!|d+!{s'!{n%!{i%!{d&2WQ!zB+!z9%G!z9/!z41!z/'!z&-!w^OCfBQ2<fA!w^%!s,$>!s,%?fA!w^4B!w^>B!w^;B!w^6!s{/C!s{>C!s{;C!s{3!xYMIQ2JfG!xY]H!xY%FfE!xY@J!xYYK!xYP!vc+E!vc>F!vc;F!vc4!s]/G!s];G!s]1!w@MMQ2JfK!w@]L!w@%JfI!w@@N!w@YO!w@WAfI!vE;J!vE1g02@:S2b!#8VCLfKf=!#GP%2A?S2c!sY/fL!sR'fKO8!sK%BJS2dQ1|!sB%fK!vx$g02CTS2efKO1!s5%DkS2f!sM'p!sM+0b:S2g!tY+fL!yU$g00dSS2h!sz%g02F4S2i!yp%2hfLg00ncS2jp,1pO1Q2:O3!#U;$eWS2k!u|$A!sw&0O1g00f0S2lQ1@O1S2mO3O1S2nQ!sP'fNf1O1Q!s?%!#<P&61x!wM$6!wM'O!#9q+!v21M!v2+L!v2$Q!v,%!s=$fL!z#%2efL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|<MRQ2JfP!|<]Q!|<%OfN!|<@S!|<YT!#:1P!wv1O!wv+N!wv/P!wv$O!wv+O!wv/P!sV$O!wv5P!we+P!wv3P!wvAR!wvG!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!ybMVQ2JfT!yb]U!yb%SfR!yb@W!ybYX!ybQ!wT$S!wT$R!wT+S!wT/T!wT$S!wT5T!wC+T!wT3T!wTAV!wTE!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!y'MZQ2JfX!y']Y!y'%WfV!y'@[!y'Y\!y'QefV!w?/X!w?$W!w?5X!w-+X!w?3X!w?AZ!w?C!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!xbM^Q2Jf\!xb]]!xb%[fZ!xb@_!xbY`!xbQ!w3$[!w3$Z!w35\!vz+\!w33\!w3A^!w3A!t62]!s}+]!t63]!t6A_!t6>!xAMbQ2Jf`!xA]a!xA%_f^!xA@c!xAYd!xAQ!vv-_!ve+`!vv3`!vvAb!vv?!sh%a!sy3a!syAc!sy<!woMfQ2Jfd!wo]e!wo%cfb!wo@g!woYh!woQhfc!va3d!vaAf!va=!sf%e!sfAg!sf:!wGMjQ2Jfh!wG]i!wG%gff!wG@k!wGYl!wGSg!vNAj!vN:fV!#[hOjfiQ2<fhO1Q2=!s,%>!s,%?fh!#[h%g00QMS2oQ1|fjg00RPS2p!ti&1MQ13O1g00SXS2qg00T7S2r!s8$TVS2s!vW$<fiO1O2Q1!s50O7!w'$!s~+W:S2t!s~'\Q2q!s%$r!#jo$uQ!sr&=!sr1=!sr9X@S2v!sr-!se+>!se1>!se-g00YFS2w!sj'ZQS2x!sj%!v[&1SQ2?!sX$6!sV%[WS2y!sV$!sH$!sD'4!sD%\`S2z!sA23!sA%^<S2{!wmMkfj!sg'<g00_QS2|!sK$!vk&!u~&!uF&!sQ'5!yx'!#9iPoQ2Jfm!|W]n!|W%lfk!|W@p!|WYq!|WQ!y$$lQ!zo3!yq'!y,'<fk!z`1k!yl3mQ!z[0!zN-l!zN1l!s`6!zI:!s`0>!s`0w!s`&!z?7l!z?&Q!z:%m!yw+l!z:&Q2z!s<2!#7l$!z0Nnfm!sb'<Q!z'-l!z'%!s,$!u$$!sL'!z'1!us+n!vU<m!vU1m!vU3n!vU<!s`0>!s`0w!s`&!vU7m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}XWsQ2Jfq!}X]r!}X%pfo!}X@t!}XYu!}XVp!y=<o!y=1o!y=3q!y=<p!y=1p!y=3q!y=9p!y=1q!y#+p!y=-!s<1!y=Trfq!sb'!y=0p!y=%!s,$!u$$!sL'5!|j7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|-UwQ2Jfu!|-]v!|-%tfs!|-@x!|-Yy!|-Vt!xY<s!xY1s!xY3u!xY9t!xY1u!xC+t!xY-!s<1!xYTvfu!sb'!xY0t!xY%!s,$>!s,%!sL%5!{J0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$>!s,%!sL%5!zfS{Q2Jfy!zf]z!zf%xfw!zf@|!zfY}!zfQ!wu$x!wu9w!wu1y!w_+x!wu-!s<1!wuTzfy!sb'!wu0x!wu%!s,$>!s,%!sL%5!z&-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$>!s,%!sL%5!yZPp+01@Q2Jf}!y]]~!y]%|f{!y]?p+01A!y`Xp+01B!ycQ!wV$|!w@+{!wV-}!s<+|!wVW~f}!sb'!wV0|!wV%!s,$>!s,%!sL%5!y;+zf~!tJ+}!tJV!wr$f~!se'!tM0}!tM%!s,$>!s,%!sL%5!x{RDQ2J!w7$!x~\p+01C!y%$!xa$!u+$!y/CE!y/\F!y/Qz!tb%!wM&!tj%!wPYC!vD&!sk$A!wV2!s:&Q2=!s0+>!s0+!sX+5!y/&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!y%PH!y%&F!y%`G!y%+E!u<$!y%CI!y%\J!y%Q!wDQF!u8$!vj&D!wD$1mg00`cS2}!sG$O1Q1m!sz&!s6+Q2gg00cAS2~!t1@!t#&EO1O8!vT$!si%!#dt%!wL%!$XU'FO2S30Q!sF%!#`n/!w}$!#rtA!yJ0F!yJ+F!yJ+F!yJ+F!yJTL!yJ&J!yJ`K!yJ+I!uH$!yJCM!yJ\N!yJM!sJ%f0Q!x^%H!x^2I!x^'Q!xYIH!xY'!vN$I!xY/IQ!xL=K!#t5B!t`,J!t`RI!t`'!|\%!t`/J!t`>L!#t_?!z+0J!z++J!z++J!z++J!z+TP!z+&N!z+`O!z++!vU$L!z+CQ!z+\R!z+U!x=,L!x=RL!x='N!uQ$!x=/M!x=>O!#u~B!tNKM!tN'!vy$N!tN/N!tN>P!#vS=!yc0N!yc+N!yc+N!yc+N!ycTT!yc&R!yc`S!yc+Q!uD$!ycCU!yc\V!#4iV!x'KO!x''!u<&!x'-Q!x'>S!#wuA!v~%!sf=T!#wu;!xi0R!xi+R!xi+R!xi+R!xiTX!xi&V!xi`W!xi+U!uB$!xiCY!xi\Z!xiW!wC$T!wC>W!wCIU!wC+U!wC+U!wC+UO1O5g00lO!vZC!$u_'ra!vg/,2HH!vV%1!$n<$F!sD$O2Q1n!s0$g00mjS31Q1\Q1MQ1hO1S32O2S33O2S34O2S35!sf-op,1SO2S36!$bG$p,!$u'/!$e161NO1S37O1S3!$yH$39!$e>/3:O2S3;Q!t@%<O2S3=!t@'pQ1o!#s>'!u+$Q1T!#sO+27Q1\!$S\,2S3>O2!sp$O2S3?!u//!#iS'!sm,!#id&!s[0@!s[1v!s[3v!tJ1A!tJ-A!sm-B!sm1j!sm3!$#>,!s[,C!s[1x!s[3!s7&!w74fO1S3DO1S3EO1S3F!vv%G!t$-H!t$/g0100S3I!yW$!t--!s8+!t;$Tg00L7S3J!$mP$i9Q2?!uc'!ue$KO1S3Lg00jT!sA/S3MO2S3NO2S3O!tO+P!tL/16S3Q!tL-p!tL$!s8'!#e-$g00g`!tA3RO2S3S!s{+TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[!#6+$35Q3[!#4uO]!#4u%[!#4u_\!#4u'Zp+01Y!#4uB^!#4u[_!#NoO!v-%1mQ3=Q3Z!v7Pa!v7&_!v7``!v7+^!w4$!v7Cb!v7\c!v7Q!v-$1mQ3?Q3Y!v7Pe!v7&c!v7`d!v7+b!w4$!v7Cf!v7\g!v7Q!v-$1mQ3@Q3X!v7Pi!v7&g!v7`h!v7+f!w4$!v7Cj!v7\k!v7Q!v-$1mQ3BQ3W!v7Pm!v7&k!v7`l!v7+j!w4$!v7Cn!v7\o!v7Q!v-$1mQ3CQ3V!v7O21!v7&o!v7_20!v7+n!w4$!v7B22!v7[23!v7Q!v-$1mQ3HQ3U!v7P5!v7%23!v7`4!v7'22!w4$!v7C6!v7\7!v7Q!v-$1mQ3PQ3T!v7P9!v7&7!v7`8!v7+6!w4$!v7C:!v7\;!v7QPQ3Tg02G<p!#J#cnQ1oQ1G!#C|%GQ1FO!%1[$HP!t'i!sN'O2S3\Q1n!s6'Q1M!%+/$3]O2S3!%'Z$Ih!tC]A!tC'g02K>S3_Q30!#LI+Q!#LD+1Q!#KF$`O1S3aO2S3bO2S3c!tP$LQ!tPU!#HN02GO1S3d!#F{$e!s,%f!tr,S3g!$r=$MmS3h!#hH'3fO2S3i!s-&j!{]$hp,1Sg01j`S3kO2S3l!s=%!#La+3>O2S3m!s='!#L1-S3n!s='!#Kk&3AO2S3o!s='!#K;-S3p!s='!#Ju%g01X]S3qO2S3rQ3h!#J-,!#ID$sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3z!sz$jQ3y!}tPA!}t&?!}tW!w2%+02@!}t+>p+02!%6'E!sa$f0O8S3{!~@9B!~@\C!~@Q!vR$1mQ3lQ3x!v[PE!v[&C!v[`D!v[+B!wX$!v['!v7;F!v7\!%/RP!v-%1mQ3mQ3w!v7PI!v7&G!v7`H!v7+F!w4$!v7CJ!v7\!%,0P!v-%1mQ3nQ3v!v7PM!v7&K!v7`L!v7+!ss$I!v7CN!v7\!%+#P!v-%1mQ3oQ3u!v7PQ!v7&O!v7`P!v7+N!w4$!v7CR!v7\S!v7Q!v-$1mQ3pQ3t!v7PU!v7&S!v7`T!v7+R!w4$!v7CV!v7\W!v7Q!v-$1mQ3rQ3s!v7PY!v7&W!v7`X!v7+V!w4$!v7CZ!v7\[!v7QrQ3s!x$$!#<3B!u<$!%4]&O>S3!tv$YO!%4H%PUS3}!u3&!$vX$3k!vH%!s=,!#@s/!sB4t!sB>!#@},!sB4!#A&,!sB4!#d~&3q!w|&D!s%$n!#A0+f1O2S3~!#dO$f2!s5$40Q3OO2S41!#ho$f2O2S42g02QbS43!t,&^f4f3O4!w/%S44!w8+000i274len'!wF$7i282P!s2%!v^&RnS45!tu+!$-%'GO2S46Q1]!w9%O2S47!u/$g02T>S48!w9,!uA-Q!uA/49Q1nQ40Q3SO2S4:Q!tg1!t_%!tY/UZS4;!we53Q1mQ!s?+!$i[0!s?,!#Do/3!#l=%3RO2S4<!sK&Z!#fv,3R!zW'!zQ'!s$5!}SP^!}S&\!}S`]!}S+[!u$$!}SC_!}S\!$|LP!|q%[!x^%!{=+\!|l9\!|l>\!|l>\!|l>\!|l>\!|l;3~Q41Q42Q!|8+a!|81=!zO>Q!{}+\Q46Q!{e&Q!{`%\!{`/49Q4:Q!ssB;!v853!s?0!{?9\!{?3!{4+]!{4S!vQ/]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1>!x$H]!x$5]!x$6>!x$E]!x$;]!x$;]!x$<^!x$P!#44Ob!#44%`!#44_a!#44'_!t~$!#44Bc!#44[!%+?P!yN+_!z}9`!z}>`!z}>`!z}>`!z}>`!z}Me!z}1?!z}H`!z}5`!z}6?!z}E`!z};`!z};`!z}<a!z}Q!vO/a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1@!wgHa!wg5a!wg6@!wgEa!wg;a!wg;a!wg<b!wgN!#3dOf!#3d%d!#3d_e!#3d'c!t|$!#3dBg!#3d[h!#3dXc!zd>d!zd>d!zd>d!zd>d!zdMi!zd1A!zdHd!zd5d!zd6A!zdEd!zd;d!zd;d!zd<e!zdO!vM/e!wI>e!wI>e!wI>e!wIMj!wI1B!wIHe!wI5e!wI6B!wIEe!wI;e!wI;e!wI<f!wIL!#3,Oj!#3,%h!#3,_i!#3,'g!tz$!#3,Bk!#3,[l!#3,Xg!zF>h!zF>h!zF>h!zFMm!zF1C!zFHh!zF5h!zF6C!zFEh!zF;h!zF;h!zF<i!zFM!vK/i!w'>i!w'>i!w'Mn!w'1D!w'Hi!w'5i!w'6D!w'Ei!w';i!w';i!w'<j!w'J!~IPn!~I&l!~I`m!~I+k!tx$!~ICo!~I[30!~IYk!z$>l!z$>l!z$L31!z$1E!z$Hl!z$5l!z$6E!z$El!z$;l!z$;l!z$<m!z$K!vI/m!ve>m!veM2!ve1F!veHm!ve5m!ve6F!veEm!ve;m!ve;m!ve<n!veH!}eO32!}e%30!}e_31!}e+o!tv$!}eB33!}e\4!}eYo!yb=30!ybM5!yb1G!ybG30!yb430!yb6G!ybD30!yb:30!yb:30!yb;31!ybI!vG/1!vGM6!vG1H!vGH1!vG51!vG6H!vGE1!vG;1!vG;1!vG<2!vGF!}%P6!}%&4!}%`5!}%'33!tt$!}%C7!}%\8!}%X33!yDM9!yD1I!yDH4!yD54!yD6I!yDE4!yD;4!yD;4!yD<5!yDFg02Vn!#3X&g02XHg02Xc!s8'!}+$g02Z5!s83[C!s\-\HQ2Zg02]^S4Jg02^bg02_fQ1<g02`LO2O1Q2]Q4JO1O3!vD$g02aY!sw%1g02c2!s2&!td%fIO3!uZ%!yJ+5g02dJS4K!%^I&!s%/uO1S4LO1S4MO1S4NO1S4OO1S4PO1S4Qg02eZS4RO5!sv-Q4RQ!sA$fjS4S!%-|'!sF'6Q4KQ4QQ!s\16!s\%Q4SO!$l:O3;!|w&9!|w`:!|w+!yz$7!|wC<!|w\=!|wP!t?+8!vT89!vT-!wB%!&am5!uV$!v4%!s_+;Q1TQ1b!$DU+2[O1S4TO1S4UO1O2S4VQ4Q!$GN'5!sdA1}O1S4WO1S4X!sd%YQ4Q!$FW%!s%Q!&]K?!s$%S4Z!t_>:O1S4[O2S4\!tR'fO1S4]!sZ;SO2S4^!t~-!&_H$4_!t3=4W!u\%`!wC$]!v=D2Q2E!u4,aO2S4b!t?$Tg02h6S4c!$ng34UO1S4!$I$$4eO2S4f!$JM%4_O2S4gO2S4hQ1kO2S4i!tP>`!ty%j!t>%Q!t96!s%2!$oj%4kO1S4l!w?-2S4mQ!tG%n!tG&o!tG:!u$%p!tB>!x\$!t,3q!t,&r!t,&s!uN>9O1S4tO2S4u!wLL11!&i?$4v!tD/w!tu$k!sfG!wV&x!sa'y!uX%!vn81Q4k!uU-!sV$z!tsI!}D%{O1S4|!sc,}!vmAd!t7/~!vh%50!vh%51!tGGgO1S52O1S53!sn&54!~d$1S!se:3GO2S55!u|-!{D$56!t=DW!tz+57!uN@4{!uN-58!uN&9!uN&:!t7@4XO1O1S5;O2S5<!tt-!s8%=!~@>x!t>%>!tj,5=!tJ&?!tJ&@!se>d!se%A!zY$~!ts>_!sO%B!sO$q!sO>;O1S5CO2S5D!sR$f!#8W-!sO-3F!sx%E!u0$Z!%jP0!s$=!#<cO@!#<c%>!#<c_?!#<c'=p+03<!#<cB!%O}[3B!#<cX=Q!#;L>>Q!#;+$!#:+3>Q!#9q$!#4A3>Q!#9^$!#9Q3>Q!#9A9>Q!#8w$!#803>Q!#7x$!#7$3>Q!#6u$!#6:3>Q!#6#9>Q!#5X9>Q!#56$!#4d3>Q!#4:$!#3\3>Q!#37:>Q!#3+$!~x4>Q!~^%!~$4>Q!}h%!}\4>Q!}L%!}64>Q!|~:>Q!|n:>Q!|[7>Q!|KT!s{/?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-<?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-8?!y-R!#6QO!%YG%3B!#6Q_!%YG'3Ap+03@!#6QB!%YG[3F!#6QXA!|';B!|';B!|';B!|';B!|';B!|';B!|';B!|';B!|';B!|';B!|';B!|'<B!|';B!|';B!|';B!|';B!|';B!|';B!|'8B!|'S!sy/C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk<C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk8C!xkP!#5nO!%b4%3F!#5n_!%b4'3Ep+03D!#5nB!%b4[3J!#5nXE!{h;F!{h;F!{h;F!{h;F!{h;F!{h;F!{h;F!{h;F!{h;F!{h;F!{h<F!{h;F!{h;F!{h;F!{h;F!{h;F!{h;F!{h8F!{hQ!sw/G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP<G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP8G!xPN!#58O!%iz%3J!#58_!%iz'3Ip+03H!#58B!%iz[3N!#58XI!{M;J!{M;J!{M;J!{M;J!{M;J!{M;J!{M;J!{M;J!{M;J!{M<J!{M;J!{M;J!{M;J!{M;J!{M;J!{M;J!{M8J!{MO!su/K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x5<K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x58K!x5L!#4ZO!%pP%3N!#4Z_!%pP'3Mp+03L!#4ZB!%pP[3R!#4ZXM!{2;N!{2;N!{2;N!{2;N!{2;N!{2;N!{2;N!{2;N!{2<N!{2;N!{2;N!{2;N!{2;N!{2;N!{2;N!{28N!{2M!ss/O!wr;O!wr;O!wr;O!wr;O!wr;O!wr;O!wr;O!wr<O!wr;O!wr;O!wr;O!wr;O!wr;O!wr;O!wr8O!wrJ!#3|O!%vi%3R!#3|_!%vi'3Qp+03P!#3|B!%vi[3V!#3|XQ!zo;R!zo;R!zo;R!zo;R!zo;R!zo;R!zo;R!zo<R!zo;R!zo;R!zo;R!zo;R!zo;R!zo;R!zo8R!zoK!sq/S!wW;S!wW;S!wW;S!wW;S!wW;S!wW;S!wW<S!wW;S!wW;S!wW;S!wW;S!wW;S!wW;S!wW8S!wWH!#3FO!%}F%3V!#3F_!%}F'3Up+03T!#3FB!%}F[3Z!#3FXU!zT;V!zT;V!zT;V!zT;V!zT;V!zT;V!zT<V!zT;V!zT;V!zT;V!zT;V!zT;V!zT;V!zT8V!zTI!so/W!w<;W!w<;W!w<;W!w<;W!w<;W!w<<W!w<;W!w<;W!w<;W!w<;W!w<;W!w<;W!w<8W!w<F!~hP\!~h&Z!~h`[!~h+Yp+03X!~hC]!~h\^!~hYY!z9;Z!z9;Z!z9;Z!z9;Z!z9;Z!z9<Z!z9;Z!z9;Z!z9;Z!z9;Z!z9;Z!z9;Z!z98Z!z9G!sm/[!vy;[!vy;[!vy;[!vy;[!vy<[!vy;[!vy;[!vy;[!vy;[!vy;[!vy;[!vy8[!vyD!~2P`!~2&^!~2`_!~2+]p+03\!~2Ca!~2\b!~2Y]!yv;^!yv;^!yv;^!yv;^!yv<^!yv;^!yv;^!yv;^!yv;^!yv;^!yv;^!yv8^!yvE!sk/_!v^;_!v^;_!v^;_!v^<_!v^;_!v^;_!v^;_!v^;_!v^;_!v^;_!v^8_!v^B!}TPd!}T&b!}T`c!}T+ap+03`!}TCe!}T\f!}TYa!y[;b!y[;b!y[;b!y[<b!y[;b!y[;b!y[;b!y[;b!y[;b!y[;b!y[8b!y[C!si/c!vC;c!vC;c!vC<c!vC;c!vC;c!vC;c!vC;c!vC;c!vC;c!vC8c!vC@!|vPh!|v&f!|v`g!|v+ep+03d!|vCi!|v\j!|vYe!y@;f!y@;f!y@<f!y@;f!y@;f!y@;f!y@;f!y@;f!y@;f!y@8f!y@A!sg/g!v$;g!v$<g!v$;g!v$;g!v$;g!v$;g!v$;g!v$;g!v$8g!v$>!|@Pl!|@&j!|@`k!|@+ip+03h!|@Cm!|@\n!|@Yi!x};j!x}<j!x};j!x};j!x};j!x};j!x};j!x};j!x}8j!x}?!se/k!ue<k!ue;k!ue;k!ue;k!ue;k!ue;k!ue;k!ue8k!ue<!{bO40!{b&n!{b`o!{b+mp+03l!{bB41!{b[42!{bYm!xb<n!xb;n!xb;n!xb;n!xb;n!xb;n!xb;n!xb8n!xb=!sc/o!uI;o!uI;o!uI;o!uI;o!uI;o!uI;o!uI8o!uI:!{'P4!{'%42!{'_43!{''41!|$$!{'C5!{'\6!{'X41!xF:42!xF:42!xF:42!xF:42!xF:42!xF:42!xF742!xF;!sa/3!u-;3!u-;3!u-;3!u-;3!u-;3!u-83!u-8!zLP8!zL&6!zL`7!zL+5p+044!zLC9!zL\:!zLY5!x';6!x';6!x';6!x';6!x';6!x'86!x'9!s_/7!tk;7!tk;7!tk;7!tk;7!tk87!tk6!ynP<!yn&:!yn`;!yn+9p+048!ynC=!yn\>!ynY9!wh;:!wh;:!wh;:!wh;:!wh8:!wh7!s]/;!tP;;!tP;;!tP;;!tP8;!tP4!y8P!$|<%4!$|<_4!$|<'4=p+04!$|<B4!$|<[4!$|<X4=!wM;!$w^:4!$w^:4!$w^74!$w^4!s[0!$re:4!$re:4!$re74!$re2!xZP!$rE%4!$rE_4!$rE'4Ap+04!$rEB4!$rE[4!$rEX4A!w2;!$ml:4!$ml74!$ml2!sY0!$hs:4!$hs74!$hs0!w|P!$hS%4!$hS_4!$hS'4Ep+04!$hSB4!$hS[4!$hSX4E!vo;!$cz74!$cz0!sW0!$_%74!$_%-!wFP!$^a%4!$^a_4!$^a'4I!xC$!wFC!$^a[4!$^aX4I!vT8!$Z0-g02hS!u_'g02if!uxC!&fX3!v,%!&iG$O!+[1%g02k:S5Fp,1S!%FO$5GQ1oO3g02kZ!sp&3HWF!xU%1nQ1MQ1vO!+`>-2Q1n!s5,!sG$xO1O!%R%$li!sk;3O!+\P-2Q1p!s5,!%F/&tO2S5H!sq&n8!sq8oQ3M!se%3M!s^'[O2S5IO2S5JO2g01EQ!vL^Q2r!+&m&g01FhS5Kg01GSS5L!sA-!tQ%1o!uR'O2S5Mg01GkS5N!yw&5LQ2TQ1pg01HoS5OQ2r!'2S$6=S5PQ1DQ1oO2S5Q!++,'!vG'!sD&!t%,RO<g0140S5SQ3KO1S5T!v+'LO2S5Ug02oFS5VQ!%A0'W!sG&58!wy%1o!s?&X!s?'9O2!zx+000S5YQ5VQ4f!sN&Z!s\'fO2Q!s\+4h!s\3[g0307!yi-\Q!';Z%o!s7$!t='GO2S5]!sb1^g014US5_!%Kw'5`!vw'\O2S5a!tE'_!w8+!tl%b!si'c!s/'d!tB'!s_$eg015=S5fg015YS5g!t0%f1O3pB0000i292Ha!}U$9S5hQ5eQ5fQ5X!~'-9S5iQ!tj%32O2S5jQ!t_+32!t_+33!v1'S5k!s/'l!sw'!tG$32!tG,!tA'm!sH&!sv&3!vv-!sF$n!tI&!{E%o!tI,4[!tI+5I!tI,p!s/'q!tI04[!tI5r!tI0!sk,!tI's!ul'aO2S5t!ul-a!ul,b!tI,u!s/'v!ul1a!tI5w!ul1b!tI3x!zB$!%OG%5y!ui'q!zB0r!zB3z!s\$!%Q+%5{!sN'm!s\0n!s\3|Q5V!%H}+}!v,'=!s\/5?!s\3~!w^'tO2S60!w^-t!w^,H!v;+61!s/'2!w^1t!v;463!w^1H!v;264!u]$!%Nr%65!tF'~!u#00!u#266f2Q5Pg016WS67g017=S68Q!|9&O2Q5aeS69O1S6:Q61f8Q!s3%;Q5uf;!s3&<Q5pf>!s3&=Q5kfA!s3&>Q5cQ2]g018>S6?O1g004[S6@Q!s3%19fS6AQ1D!s3$:DS6B!s3'=PS6Cg01;FS6D!s;'<1S6Eg01<PS6FQ6Fg01=0S6Gg01>4S6H!,+6$?eS6I!#6B'6Jg01IQS6KQ!s<&!#6:'6LO4g01@oS6MO7g01AOQ!t;&Q6GO2S6Ng01B1f0!vE$Q2Xg01CCS6OO2S6PQ1J!s9&cf0f2O2Q6OO3dg01DO!tM%f1O3O4S6Qi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q5Mf0i2=7__arith!s<$=i2>8__sat190!s8$>i2?!s8&88!s8$?i2@!s8'6!s8$@i2A!s8'4!s8$Ai2B!s8&79!s8$Bi2C!s8'7!s8$Ci2D!s8'!t$%D!sP'E!st'!tR%Ei2F!s8'1!s8$Fi2G!s8'2!s8$Gi2H!s8'3!s8$H!tX'I!s>'5!s8$I!u&'J!s>'!t^%J!uT'K!s>'!u0%K!s+$>i2L!v8'!tR%Li2M!s8'!tR%Mi2N!s8'!tR%Ni2O4cstr!s4$OO4Q5KQ5L!+Ag+qQ4QO1S6R!}r&!#<p%1M!,67$6SO2S6TQ!#=k3Q5O!#=M4RQ6RQ6S!#=V%6SO2O<Q5TQ5UQ5WQ5YQ5ZQ5[Q5\Q5^Q5`Q5dQ5hQ5iQ5jQ5lQ5mQ5nQ5oQ5qQ5rQ5sQ5tQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q62Q63Q64Q65Q66Q!}w$Q!}p$Q!}i$Q!}b$Q!}['!}I$Q!}Q&Q!}L&Q!}G&Q6C!|$,EQ!}3$Q6GQ!}%$Q6LQ!|l+!uP$4Q6MO7Q6NQ6Q!v|$:!s+$;!s+$<Q6Tf!yS%=!x,%!xK%!xi%!s+$A!s+$B!s+$C!s+$D!s8-E!s+$F!s+$G!s+$H!s\-I!sn-J!t$-!yA&!s+$L!s+$M!s+$N!s+$OO4O@g01J8g01K?S6Ug01K[S6V!~$$DO2S6WQ2rg01L;Q3f!#Dh$2sp!#Dm0O6S6Xg01MNS6Y!s`%Q1oQ1oO4S6ZO4Q6UQ6W!y4+6XQ6ZO4O2Q3gQ!',,Y4V!#M0%T!#M0_U!#M0'Sp+04R!#M0BW!#M0[!+p5P!'+a\4Z!v7&X!v7`Y!v7+W!w4$!v7C[!v7\!+mAP!'+a\4!&mH%4!&mH_4!&mH'4[!w4$!v7C!&mH[4!&mHQ!'+a[4!&cK%4!&cK_4!&cK'4_!w4$!v7C!&cK[4!&cKQ!'+a[4!&Yv%4!&Yv_4!&Yv'4c!w4$!v7C!&Yv[4!&YvQ!'+a[4!&Q$%4!&Q$_4!&Q$'4g!w4$!v7C!&Q$[4!&Q$Q!'+a[4!&Hn%4!&Hn_4!&Hn'4k!w4$!v7C!&Hn[5!&HnQ!v-%!,:d1!,X8;3fO6S6[!uk1Q2:!uY$!vD$p+04^!uR%!,3'0!sI%!s~'+04l!,31,!sC,!s?$!w$$2e!s3%1!s3$f!sL-p!sL/gQ!t^++04m!&1H%h!sx+!+ox,!s:$!&4Q2!'r&24o!++U?!s$'!uW9n!uW/m!uW2n!uW'm!uW/m!uW2n!se,!uW7n!uC/n!uW6n!uWC!y8$!uWC!|1O53!|1%51!|1_52!|1'50!wM$!|1B54!|1\5!#iIP!xT350!xT/o!xT151!xT&50!xT-50!xT1!sL$p!sL/!xT051!x@-!sx%!xT151!xTD3!xTG!u//2!u/'1!u//1!u/22!u/'1!u/82!ts/2!u/62!u/D4!u/D!z[P7!z[&5!z[`6!z[+!xp$3!z[C8!z[\9!z[Q!x+'4!x+'3!x+/4!x+25!x+'4!x+85!wp/5!x+65!x+D7!x+Df1!u+,6!u+'5!t^&o!s?&7Q1ZQ29Q2!,oA$!,mG0!&3y,1O1S6\!+_3%1t!sz$O1!+h>/!su&!&/t/1Q!,v''6]O2S6^!t;&!sr'g030hS6_!swG3e!#_k$`!u#052!t,%a!sw+2HS6b!tpM3!&43&2S6c!tm'!st,3hS6d!stK!v[-11Q!&5_'1S6e!t3,f!u6,2FO1S6g!t;+5HS6h!u1M!s|/i!u1'!st,6fS6j!u1N!s%$!++v/2S6kQ!+e,$4t!s~+8DS6l!s~S!t+&`!t+-!t0&mQ29Q4M!y&/9`S6n!t0/!w8J!s5%4T!t32!t7&!#v`'!#YF+!tA,;8S6p!tA-!#7f-!#5aQ!$<m%5!$<m_5!$<m'59p+05!$<mB5!$<m[5!$<mQ!wQ'9!#3B+!~y28!y-6:Q!~[4Q!~V%9!sT9`!}B2Q!~3%!sT:!}p3Q!}k%!sT:f!|;2Q!}+%!sT:!|i3Q!|d%!sT:!|?3Q!|:%!sT:!{c3Q!{^%9!{^3:Q!z}>Q!zx%9!zx7f1!sA$!#ga~!#gaQ1D!#gd2g019HS6qQ1Df!}`$rQ!#r7+:bS6s!#gs6g01O=S6t!#h78!#hN?Jg01@HS6ug01?BS6v!zz$3O2S6w!#h[%S6x!skBw!#i;+1rO2S6y!sa+zO7Q2lQ6FO1Q!to;!t,N6\!#jB'O7O8!#jF:i2P4__x1!}c$PS6{!ti$!$-j%f0O2S6|Q1pf0!t~&}!$/1,!w>%~Q1pf1!t>%!#x~-PS70f0p+05Qp+0!#}{$!#kU~!#kUU2!#5`+!&E0$ZQ27Q29!|#%2O2Q2u!#4S/:O!|$%O3O5g03<QS71g03=2S72g03>:S7!&a>%5<g03?@S74p+05>g03@DS75!{/$ZQ1D!#CG$Z!t%$b!s9'!'wD%!s4%!#8[$!sH%!tQ-;!tQ%:O3Q2]!xw$O3!s$'g03@aS76!s0$AhS77g03BkS78O4S79O3S7:g03CoS7;g03E7g03F?S7<Q7<g03GGS7=!&^]6!s%U6RO1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7!t7$SO1S7TO1S7Ug03HOQ!u>/!s?%VO1S7WO1S7XO1S7Y!$#c%S7Zg03IWS7[Q1YO1S7\O2S7]!$2+$7^Q1k!sm$rO1Q7[Q1oO1O4S7_Q2ZQ!xb$J_Q2_g03Kg!sF'!sN/`!sN%Q7;Q7ZQ1YQ2u!tj&!tU%aO1S7bO4S7cQ2]Q72O1O3S7dO3S7eg03LY!ye'!yG$3:!ze$!#@\$27!y:%!'|L%!u-$f!zt$1YO2S7gp+02M!#7k~!#7kPp-0!#7n5Q!#7_+Q!#7Z8!#5d<g01OaS7h!sE7f3O6S7i!#6S-x!#5]<!#5U$i2Q4__p!#5c$QS7j!u%&1mQ6|f1O2Q6~!#58-!s+$QS7kf0Q3<!#MF%3fO!#~:$!#5@~!#5@Q!#~C~!#~C~!#~C3J!#;#+3:O2S7l!#~FB!$8<%:O2!#~N~!#~NX!w]7_!~'$MQ53O1S7mO2!$7G+!s4$!uF&!~R$7mO2S7!$8f1!$7L/7m!$7L2!$7I/!sb0!sC$!y+{p-0!s%%!|^$!#CT68jS7oQ1DQ!s+%!y-&f2!s6'qQ1Df2O2S7pf2!sE'O4O4f!y[+O4!#3QAg01U<S7q!#3mN!#3e94O6S7r!zm@g01DnS7!#H<$wQ7lO3S7tQ6u!#D0&kO2S7u!#C+'!tPR5O6S7v!|?A!t=$g01T2S7w!tV$!tH%\O2S7xQ10!#Sd$3S7y!#D[+!#61,!#77P!}q@!$:v'2!s%O1!s%Rw!#Tu5!s$PS7zO2S7{!vV%>_S7|!u5$v!zt$[O2S7}!#40&fO2S7~O3!#I:&80!wr;6O6S81!vx/!w|DQ!ww%!wl%53!&{@%!wi$8!#:gDR4__x!#T1$!-@j$Qi2S4__p!s:%Si2T4__p3!s4$T!}T2g01U`S82Q1mf!+\A%f0!#6o$83!zu$O!sB$3Q1nQ83Q3b!#X@%!#J8$7zQ1]f2!v>$O2S84f5!$M]%Tf2!sm&5Q!#4f2!#<A,R!#<G$!s+$S!s+$!tN$cQ1nQ3_p,1SO2Q36!$52&Sp+03?p+03GO!$<y$!#82$!#7l~B!$=3$U!$=E&!$@E$Ui2V!s8'!$>k$V!s+$!#<oU_!#C['86Q5aQ5e!#8I%7f!vV'S87!s/'8!#8D/1\!$Hj38!#8G1f!#8G0S8:!#>2t87Q6>Q5kfD!$H9$8;!#D4+!#Lv$6?g03MnS8<g01R:S8=!s?$rO2S8>g01PeS8?g01QQS8@Q1DQ8>Q!sJ%4LO2S8AO3g01RcS8B!z%%C!s|%Q8?Q!sW$g01V:S8!{;&VcS8E!t0$9O2S8F!sr&!#IV%O2S8GO3S8HQ8>O3S8IQ8BO2!#:I&O3O3!#@D'!#:H%p!#9r-S8J!#FH[Q7rO7S8K!#6xwJQ6u!#4o%1!-aR%2S8L!#4d'M!sfA8!$Ap$!#WP'8NO7S8O!#WSC!#WPBuQ!#;a$!#;g&g01SOS8P!tB&!#5U-!u,'1O3S8QO3S8RO3S8S!#9L&YO2S8TO3S8U!tt+V!uLBUQ6KQ7t!#Xr,!#6TB!#6L-!{,,!#J;$!z<$W!#Xi+!s6$XQ1pf2!#Y0$8!tr$Z!sH%f2!#O-$f2Q27f3!}E$S8[O2S8\!uD&]O2S8^Q1pQ8]Q85!#YS/!#6+7!#KJ$+05U!#5i&ip+05MO!#47$=!#4g,!#F{~!#F{JU!s+$!#5u%O:Q2BQ6@!-?Z$8_Q8_!vG$JQ1?Q8_O1S8`g03NZS8a!#i1&Q1RQ1Tg03OZS8bQ!#Y_$?Q!#YZR;!#YZ5<!#YZ$;O3S8c!#Y]4Q76O3Q77Q78O4S8dQ7^O2!#;]$!#e>'O4g03P^S8eQ8_f0O2S8f!$i=+3Q@S8gf0O1Q8bQ8d!#V1'2O3O2i2W2bs!y~$WO2eQ!#\B+Q79Q7_O4eQ71Q72Q7:Q7`Q7dQ5Q!t%%Q8b!sJ$!su'S8hQ8hO3!sk4`!sk1!#V|'g03R=!v$$!w#%R!#^V2:!#6g$iQ7g!$ff&!+'a%Q1RO2!#gZ~!#gZT!#Vm5!#7K-!#Bb?!#4J/Q8TO3Q!#4J$!#3z$!#99$jQ8LO3O3S8kg01TUS8l!s`4!#5#&8j!yS$!#4V$m!#QnA!#3x-!u@&!xO%!#3>$0Q1YO2!w\%f1!wY%n!sB+27f1!to$!#[R&8oO3!#38-!#en$R!#B$$!t?$!#em~!#emR8!#ss%1RQ8iO1Q1RQ7gO1O3g01ZC!zX'!zU1;!uz%pO1Q1=Q2BQ!#3K-8`Q!#3>'?f1Q2uO4Q!}F,Q!}A&!~a/>!~a%=O3S8qO3!#t|%WO2i2X1b!s3$Xg03RZ!#4='8pQ2uQ8cQ8cf1g01YeS8r!t+$c!x+-!t1-=!t1%<O3S8sf0O3i2Y1z!t%$Y!|i&8cO2Q5FQ8c!#UH%27Q1SQ2T!'EI$8t!ul%uO2g03Sd!tL$u!#qm~!#qmc!#`}^!#pjMz!#oc'S8v!#pgj!#?x/9!#NO-7!#>yBQ!#>g&!#pZ%zO2S8w!#MH$!#pP&!$y1$!#=u-f0!yG0T!yG%SO3S8xp+05J!}s~!}s[3O6O8!}W'!#hw-;Q!#hl,O1f0O6i2Z1!tB%Z!}i?!~N'!#;q%Z!sj+!~#;!sO&b!#<=$!#<7;cO4eg03TGS8y!#;O$O2O6O6O6g03ThS8z!sU/!#l7%_Q7eO3O4S8{eQ8{g03Uo!s?$3!~h,d!-o8$72Q7c!s/'!#lx'_!#lW+!#90$|f0O4Q!t;+=Q8dQ8|O4S8}eQ8}g012;S8~!#5k&Kp+05@Q2\O2S90Q1R!#3K$!$?=%!sK1!-p_%SQ1PO3O2S91Q1[O3S92!sR<\!sR+3Q1cO3S94!sR<e!sR+5Q1lO3S96Q5fO2S97O2S98O2p+058Q8~Q92Q98p+057!s4$4Q9!y'$6!s4$6Q5fp+055Q1PO4!s$%!tC,!u[$Q!#Ci'@!#CiS<!sH&8s!#CRB99Q7!yp$!vk/91!tN&99Q7<Q7UQ7!wB$:!sO43!sO-=Q7VO1S9;!sL45!sL-[Q1kO1S9<!sL&5!|1$O2O2S9=eQ9=eg03W=Q99!xd&ZQ6V!#Dq$XES9>O2S9?Q!$fE$9>Q1OQ7YO4Q2ZQ!s=0SQ9:!s=6\Q9;!s=6eQ9<O4Q2]Q9?!vJ,S9@O3S9AeQ9AQ8~Q1mQ36Q1p!$6w<!s%~!s%Dy!#`vB!s$aS9BO1S9CO2S9D!#^7%!+w8'bO2S9EQ1pQ1bQ!sJ%FO2S9G!sM&3\!vU$!+vJ,UO1S9HO2S9IO2S9J!sv/!~r$O2S9KQ!$Cf$=!#P_$9LO2S9M!tI08qO2S9NQ1pQ8q!#9\$9OO2S9P!}N&QO2S9RO2S9SO2Q8~Q36Q9D!#>p~!#>pQ7jQ!#vM1i!#vM~!#vM~!#vM~!#vM&!#|Br7i!#hhR1hO1O3S9T!#BN&9U!#i]J!#C8-!|5%V!#iX'!#M-E!#Yz'mf1!#hW&3O2S9WO2!#B0$9C!#B-0!#Xw+6!yt~!ytcO4Q8~Q9GQ9S!s/$EQ9F!$'L~!$'L~!$'LE!z,@~Q6uQ!$;f'Q!$'V0!#c{D!#qr%w!#J5&aO2S9XO3S9Y!z$PS9Z!$+9+1nQ3ff0O2f!,MG&oQ1]f1!t,&[!z27S9\f0Q34!#nq$+03m!#5+~!#5+~!#5+~!#5+~!#5+>!#h\$!#4q'O7S9]!y}I9YQ6KQ!#4f_f0!,Q|&9^Q1pQ9[!#4f<!z9$!yZ$O2S9_!yd~!ydd!#4t%JQ9RQ8~Q3\Q9I!#?N~!#?NZ^!%L|'+03N!}L~!}L~!}L~!}L~!}LI!$&I%]!$KT,!#?DUH!se,!}YZ]!#Wb$pf1!st$!#?=8\!yc~!ycg!}K&MQ9Q!s/$KQ9L!}K~!}K[!#LV$UQ1r!#V@$Up+05M!}R~!}R~!}R~!}R~7iQ!$VO0z!|FU!$UB$pf1!x6%!#:n9!#R?$U!xW~!xWf!|F&PQ5f!s/$NQ9O!|F~!|F]!#gV/V!#gV$UO3S9`Q1zO2Q9`p+05L!|Y~!|Y~!|Y~!|Y~7iQ!#nA/8v!|YU!#mA$!|Y$z!|Y?Q9`!xS~!xSdO4!#f_,!#fa%!,rj'3YMS9a!#fc%A!#fcS=!#fc&q!#fcCbQ7TO2S9c!$L}$9cQ9C!$?e'!#_1&9aQ9bQ7VO2S9d!sO&d!sO>WO2S9e!sO&e!#?X$!sO8XO2S9f!sO&fQ!/lB,!sO2aO2S9g!sO&g!#u&$2!#gH,O2S9heQ9heg03ZQQ9b!#gE%2QQ1DO2S9iQ6Y!$qi%7TQ9CO4S9jQ2ZQ!s@0V!s@&k!s@4WQ9HO4S9l!s@4XQ1rO4S9m!s@4aQ1zO4S9nQ2]Q9iO1S9o!wP,S9pO2S9qeQ9qQ1PQ5feQ5feg03[Z!xi&B!xiT>Q!$194?!#5R$>!$cm6!x}0Q9oO2S9reQ9rQ8~g03\cS9s!#qC%A!tc&C!tcT?!tc6@!tc%?!tcDS9tQ6Yg03]kS9uQ2Xg03_1S9vQ!$b0$!%%n%!/sa$9wO3S9xQ2_O4S9yO4S9zQ1mQ!u;-!su$Q!sp$Q9v!$b%%6]O3S9{!s^&|O4S9}!s^?{Q6OO4S9~O4S:0!#gw$:1!#gm$!#XT%!+3c%!#xG0?!#xG%S:!$,d%:3!%f@$:4!$J&'nQ1TQ:4Q9wO2!$$y%5CO2S:5!$2q8!#8c-!#8u$!#8i,86Q88Q89Q!$Ek[5V!u<4R!#z]-S:6!u9$!un&:6!%k//!uy5T!sc17!sc$!$=#0!#:9$f3Q69O1Q61f9!s0%5uf<!s0&pf?!s0%87fB!s:&kfF!s0&c!$Xn/!zj%!$FH,Q8A!s/'!$F3$uO2S:8Q8H!z<$!$F$0!$E~6!$YM03!$YM/3O2S:9f3!$YM-S::O!$YFB!s=<!#`iE!$5|-!$Er$NO2S:;Q8R!$5|&:<!#ao&!$G=B!t>F!#ij-1!$D}+:=!t24xO8O8!$HX|:;!#k1&:>Q7v!$Ye[8MQ!$VQL!w;/6wQ7uO3S:?!#SZ'!$F{Ji2[4__x!$V5$[!#@w%B012S!z|3!#3X'!$Fd&1!$+n/!|~$8X!|P0!#</&!zM%@f4O2S:AQ1mQ:@f6!}d+1Tf!$W'&!$G81!$G>6[!#B@$!s+$S!#QR'[Q1rO2!#tT+5[!~U7[!u%/!~R$f8p+03op+05SO!%n3$!#B~$U!#Aj,K!#B6,!#BH$!#Bl$!$H#~!$H#3i2\!$W0&!%ps$\!s+$Og03`7S:BQ!#7l%!%=x&DQ4gQ1oO3S:CO1S:!$?V/!v2-@!#5a0EQ1TQ27Q4gQ4cQ:E!#8h%F!$:V$!s6&!%2H+g03`XS:G!s@'Q5b!#An+5F!t<4A!t<1H!t,&I!#B4$:I!#7//g03a?S:JQ!sN&Q1p!uK&2S:K!t6$!s7$!t66B!t61L!t6&M!z3%:M!sk$!t6/fS:NQ!sN&Q:C!va'!yZ5C!t$1O!th&o!v0-bLS:PQ!sA'!ss+!tu6D!ss1Q!sX&Q!ss'!wJ$!s<&!sh9E!{94Q1DQ:B!sI$1SO2S:R!y%,1S!y%&SO1!s9%!sN%T!$?o%4c!s^-TO2Q5G!xZ,S:UQ:G!sG-V!$]X%!s4%WQ1mQ5]Q1pQ5G!s:$!v~'S:XQ:J!s_-Y!s_$!tZ$!#H8$!s4$5!,{@%!&7j$!sd-ZQ:N!sd-[Q:S!uF&:T!w@-S:\Q:P!sO-]!sO,5!u-$!sP,^!sa$D!t:$Df5Q5PQ67Q!&#l%!u1$Q:WeO1S:_Q!$=~-!sA$S:`f=!sY0!zt%Q5beS:aO1S:!{l,f8O2S:cQ1pf!&4y$O2S:d!#Az&!#SS9!#AhG_!#Bt+e!$s[+5CO!$s[&:!-LG'S:f!s/'g!$b8/5C!$b83:h!$b8/!sk,pB1!sF$i!#By-!$rf2!#@y8!$`q$MO2S:j!$`W&3c2S:k!s1&[!s-%d<!$]e&:lQ8AO3S:m!sj&:8!ss'HQ8!t3$!$a1$!xY%nQ8>O3O3S:!#LK%!#AwK!$tR64!#A}%4O2O4S:pf4!#B#+f4!sS&:9!s=/S:qO4!#B>E!$`~b~O2S:r!#@q&!#>n0!#CYNg03dZS:!#B]U:=Q8lQ6J!#?R&6S:t!#@BH:<Q!$SU'!$SL$:=Q6wO3S:uQ:r!$ov,!#AxY!$qc9!tr$!$vWB!td$:;Q7lO3!#yt1!t\q8O6S:wQ8N!$sDK!#Ck&!#pJ%wO2!tq%!#G%+<O3S:x!#D+/!$d'M[i2]4__x4!s4$]!#D4/B!$sU5!s%&:AQ:Cg01jCS:y!#3e&z!#?M-f4Q8[!#::&!#?>&f2O2f5!#9M+Q1mf7!#Q$$f4!$sT$:{!#|q%Q1mf9Q1pf4!$;j$:|O!$t#&!#QR%!#4M/!#DjH]!#Dp-!s+$T!#iq-_O2!$A?$f!#?t$fI!#E&&_fJf@fOp+043p+05WO!vp%=i2^6__sat!&2?$^i2_7!#C2$!%,y$_i2`!s7&!&2I$`i2a!s7&!$OX$ai2b!s7&!#a\$bi2c!s7&!$t9$ci2d!s7&!$g#$di2e!s7&!#D?$ei2f!s7&!$v4$fi2g!s7&!#FY$gi2h!s7&!tx%hi2i!s7%2!tx%ii2j!s7&!tx%ji2k!s7&!tx%k!s+$Oi2l2H!sZ%li2m2H!tc%mi2n2r!s>%ni2o2q!s2%oi2p2H!tT%pi2q2H!tq%qi2r2H!u6%r!sh's2H!uj%s!s+$3i2t1q!s1$ti2u2H!v@%ui2v2H!tc%vi2w2H!u$%w!tc%!s+$!/hi%!#L&'8bQ9tQ7^O2S:}!#X;1}!yg,O2eg03e>S:~Q9tQ9xO2eQ2Xp-0g03fCS;0!#Yz&yO3g03f`S;1!#ZC,g03gdS;2!sL-S;3O4Q!sv%;3O2n010!s#$20101eQ9zeQ8~Q9}Q:1!#Z_+:3O2S;4!tq'2Q6]!tq&S;5!#kiS!#Y~d!$xkEQ!$xd&!#35+!#>L1:8Q8I!#=83S;6!$fR7!#6q8!$vX[8MQ7vO7S;!#SnO!$t5+;!#6YP!#SS6!$s]$8Xf4O2S;9!xY&8]O2S;:!#4n?!#RT2Z!#RT'+05Z!#4U%3np+05RO!|c%!$s,~!$s,cS;;!{'~!{'/:eQ:gQ:hQ!#F<0!{7/f5!%$d$;<Q:f!{>$uQ6=!{D$>Q87!{>$kfG!sK&=!%%1/!zzP!$c:<9UO7S;>!#?VZrQ8NO7S;?!#?>N!$|c'6!z?$@!#?A$!#?3'S;A!$|7_Q9WO2S;B!%2}$8YO2S;C!#4~%8\!#4~-D!{aA!#=9-]!$$+$]!{X&4!#|E%5S;!zq%!#Za-!{a;!{=%!{a~!{a@\i2x!#Zm&!#;P$x!s+$O!#:O8ZO2S;F!#U|$;!-OG&TQ;F!v_,O2S;He!#9X%9{!#:P'Q!#:K+|O3Q!#:F/Q!#:A+|O3S;I!#:A+I!#:A5}eQ8~Q:0!$&T%1mQ;4Q;!&jb%1n!#o&%2S;JQ!&Pt%3hAS;K!t@+1RQ:3!$fe&6OO3S;L!$yYU!~a|Q!~Z@Q!~S$!#:r9!#R5%!#QQ&FQ:8O3!%3>$;M!#;3'!#lp4!#;O4!#Qc,!#3RD!#33D!%1OD;8Q;A!%/VL!#5I&BQ!%-|$;:Q;D!#HS3!}t+!$z9$!}a3!#Cf$!}^~!}^k!s+$!}R&Q8~Q;JQ;!$<Q~!$<QR!%SE_8TQ6uQ;@!#VM&!%S::;J!%S2~!%S2Xg03iA!#3`':3Q2uQ!#?5~!#?5R!#3RF!#?#Y!~SE!#>AQUQ7xO3S;N!#>9/!#>6Z;BQ!#=y+]!%F2$;O!#TX6!#=y1Q!#=U~!#=Up!s+$!~u'5Kg03jPS;P!%gA'2u!#=;%!&_f&!u{$Q!&_^+;PQ2TQ1ng03jj!s]+1!&_`+2uQ1\!%6P&!sd$R!&_c~!&_c~!&_c8uQ7x!#4#CQ!#4#~!#4#XS;SO4Q1!/48$nQ:Eg01aRS;TQ1<f0O2S;U!#kH$;UQ1TQ:EQ!%1M$O2p+04Of1g03kL!sd'HQ!s_%1O2S;VO2S;W!sb$V!sb$H!sb$S;XO2S;Y!#BG$!sG2!%nu$O2S;Zg03l3Q;WQ;Y!sL4Df!#lN$6Q1\O1S;[O2S;\O2g03l\!sZ$WQ5Pp-0Q;WO2Q1J!s1%Q;WO3eO3Q5N!~<&1p!ss0p!s=%g03mBQ1pf1f0O2O1i2y1y!sJ$!s+%6Q;VQ;V!{6&;VO2Q;XQ;\g03m`!t$'!s%/T!t40!s19T!sS&!s{$g03nF!t[+niQ1T!t[&4O2i2z1m!s]$zi2{1n!s1${Q:HQ:H!tb&:H!um$!s1%Q:HO3eQ8tQ;[g03oM!}l&!s%%2T!}r$!tc82Q!sv&2Tf0O1O2!s>'!~,$;RO<OBO<O6f0O4Q;Z!#Zb~!#Zbe!uj-!#Fn4I!#FU:!#rL$NO2S;]Q!#F|,!%S>@:9!#pMx!%B]7!#p\%!$2V%2S;^Q8QO!%Bm';_Q6uQ!%Rq'!#A|ALQ6K!t/&;_Q7x!%8V,!$3<Zx!$2g^!#]gE;^!#U6'`!sVA;^!%UD/!%<&E!tL@w!vwU!%TA0!#o>N!#@$21!&-I'!%G?+2!$&a/;a!$rc$pf1Q1TQ;a!#6^'Q1mQ6~f4!#RL+o!#`O$bQ!#nT$mQ1nf3!sG%pf4!$4E$3:!#8I%!#n[J!%Te+]!#8h%MO2p,1SfK!#MU,!%c\-!#`j~!#`j]i2|3Hx!#=T$|O2i2}2Hx!wW$}!#5i$O8!$PB&;H!s+$!#V4%Q!#V/0;GO1g01Z_Q1]Q6]!%>$%!#V>%O2O2e!#Wz19{O4!#XJ4~!#XJ=~O3S;c!#XJ+c!#XJ4:0e!$RI'g0402!sp/!$Nd$!ss$O2S;dQ9yQ2ZQ;dQ9|!s/'~Q2]Q;d!$J@&S;eO4S;feQ;fQ71Q6V!si$>Q1DO2S;gQ2QO2S;hQ;hQ6VQ!s7$p-0f0!sM+p-0f1g041;S;i!&D-%6YQ1=Q2Q!%AV+!$L\$I!$L\SE!$L\5F!$L\$E!$L\Cf1O2!#>E$f!#<l%~1si301kn200112y00012112~130!s:&2!s:'y12{!y8$2S;jQ6Y!us%Q6Y!un%!$MH$O4!%YO+S;k!w+$h!sS7ZQ1YO4Q2uO4S;l!sN&;l!wT$hO1S;mO3S;nO3S;og042@S;p!vl&1T!$4~&4gO2S;qQ1kO!%`7$]Q4cQ1]Q3;!#I%&O2S;r!sO&sQ;qO2!s@,Q1TQ:F!sd%!#J?'T!u7+1S;tg043K!#AT&t!%Y,~!%Y,S!#I_e6L!#I_B!#MA-!vU'!&&~~!&&~Y!$;^%!$<T$D!$;H34g!xh%!'Jp%!x|%u!$$y,!$;E%4!$@x2;!1Hl%;u!$81%!sV'J!t>-!$@@,!sV%nQ;u!$;1/!$;-&!$>v0;q!$;',!$;$&!sI2u!$:}-!sX$D!t'$DQ:BQ!$>r2G!$>r4!$DM;H!#<M0vQ!$DM-;v!$;@'F!s3,!vL-!s;'!$DEBI!t41w!wA&x!vt&x!vt3Q!sI&Q!$D5AJ!s~1y!s~&z!wD&z!wD3Q!sI&!$D0?K!s{1{!sX%!wi0Q!s<'!$D'>L!sn1|!sX%;|!$D'-!s<'!sh9M!$D'9Q!#4y%!xE,;r!{I-s!ww&!#5F&}!wz2r!wz5;!$sB$Q;}!wQ5r!wQ5!sU%nQ;}!w$5r!v82;s!vZ3!sH4}Q;r!{C,!#Hw$}!ua$RQ:UQ:VQ:XQ:YQ:ZQ:[Q:\Q:]Q!$Ci0Q:_Q:`Q:bQ:dfEQ:!-\f&nQ1of@!uR$f@!uQ&fM!sF2H!sF%!$KK$!#8&+!#OH]!$Aw3Q!#F_+!s%7!#N`77>O2!s706R!s724QO2S;~!#OZ&k!s+$l!sC'OO2S<0O3Q!$Aj&!#Ov1<!s^97?O2O3!t61PO2S<1!s:&<0Q:m!sv'?!#pf28>!sc27@!u++<0!tA3;]!sT+!#qY48AO3S<2!s7&:nQ8G!#@`+!uE+!#Qp@!$D+7!s61:!$D<%8O2O4O4!&9x'!sL96O2O4f:!sD::!sj%O4!$EV1!sN,!s615!s^&9!tJ&3!tJ@7!tJ&!$a+,O!$a%Z!$DIV!%Bt%SO2S<3!$DT1!$0}I!#U-$VO2S<4!$D\2<3!sF&52!$A9$!sS%WO2S<5!$Dl{<O6!u&H1Q3DO1O2S<6Q6KQ!$bf'!$HpZQ!$G}J!%G;$!vG%<4!$F?%LO3!$H;5;^O3Q<6!vJe!#WIE!v5%3EO2S<7!#V-G<7!vW~!vW7s!vW0!#\H/7O2S<8!#\C-!vm68LO3Q<7!vm~!vm311Q1V!y|%9!vr'!zv:=O6!v`~!v`%!}Z/:uQ<9!v%O!t#@5!#3E/!vu}<8!zYI8!#_+1S<:!#_/_:?!$l-+8L!$l-$<;!tZH!zo&;!~C%!sl+:?!{7'!~n$;^Q6w!~h&!%u//!s$3!#_uQ]i314__x5pB0131i324__x6!s4$2i334__x7!s4$3i344__x8!s4$4i354__x9!s4$5i365__x10!s5$6!#`x%B!$n87!s%7:SQ!$Q'&!#DT$f5!#F`%1Sf:O2f6!$Pp0;Q1pf9!#CH&!$Q]+]Q1Tf7Q3:O!#UG1!$Qb$5O2f;!sp0!#DB%!sV$pf:!sx5TQ1Tf9Q27f8!#Hm/!sz+6O2f<!sz7;O2S<<f@!su-f;!s^,7O2f=!s^/!sG$<Q1o!%nM$<<Q1pf;Q!1s\0Tf!-2R%<=Q1Tf:!s3&>O!$9;&<>!uo1!sN$Q1]f;f9!v3/O!#d7<!s+G!$T8;31!s+$2!s+$3!s+$4!s+$5!s+$6!#e,$!s+$!$Fx$fW!#LY%!vS$IO2fCfIfPfWfBp!$TX%nfJfQfXfHf@fOf?fVf>f]p!039%5fO!$$6-!'c/$i!s+$j!s+$ki37!$RR%3pB2137i38!s7&4!s7$8i39!s7&5!s7$9i3:!s7&6!s7$:i3;!s7&7!s7$;i3<!s7&8!s7$<i3=!s7&9!s7$=i3>!s7%30!s7$!#Wn$O!s+$!$R-$mi3?3H!$VT$3?i3@3H!$Ud$3@i3A2r2!s2$Ai3B2q!s2%Bi3C3H!$UV$3Ci3D3H!$Ut$3Di3E3H!$V:$3E!sk'F3H!$Vo$3Fi3G2r1!s2$Gi3H2q!s2%Hi3I3H!$WM$3Ii3J3H!$Wk$3Ji3K3H!$X1$3K!tr'L2H!uV%!#Z/$n!s+$o!s+$!'go$!$U1$!$UT%!s+$!$UN%!s+$!'h+$u!s+$v!s+$!$U70:Q!#dmCD!#dmS@!#dm5A!#dm$@!%2KD<?!&>@8O2S<@eQ!s&'71Q;hQ;jQ;lQ;nQ!#c>&!to$3:Q:EQ2uQ8tg044f!&2^&tO2Q;S!#yl~!#yll!#PU%C!#P^,>!#Ow,>!$AY%!#Na1S<A!$A8O!$U`D!$A8D!&J:B!$5o$!&J:e8W!$Ak%8^Q1nQ;O!&I@P[!#56%!%$?&!&I@~!&I@l!}V><?!&1u3O2S<BeQ!s&&S<C!|61mQ<CQ8y!s8%!&1U+46@S<D!t6&<?!#m>&kQ;oO3S<EO3S<FeQ<FQ5PQ6@!#mR$<GQ<EO2Q1JQ<Gg047FS<HQ1|g048MS<IQ7HQ6OQ2ZQ2XQ2_Q2]Q2X!zb%JQ2ZQ1?Q9>O1Q8eQ9>!&H2+!sA6b!{H%!s<&!#3@$S<Kg049`S<LQ2IQ9@Q9pQ3J!#4WPA!#4W5B!#4W$A!#4W6O2Q;eO5O7Q!v2%MdQ<Mg04:lp,2fxQ1|Q!un%<JQ<K!tc&;ep+05F!teNB!te6C!te%B!te7S<NQ76!#6?$Q!/lL&5DQ2Kg04<7Q7[Q2LO1S<!wT$9>Q7=!#q=%!s4+!#qC&!s9&9;!sB,4L!sP/4M!s40N!s40O!s40P!su,:!s=,6R!sK,]!s/'<g04=@Q4t!x[%7[!#Ao'1O2S<P!se,7@!t2/7A!s40B!s40C!s40D!s40E!s40F!s40G!s40H!s40I!uJ,<!s=-K!sK0!vO07!vO07!vO07!vO07P!s40Q!s40R!s40SO1Q2]!{u%3!s$aQ2Zg04>HS<Qg04?N!'&8+<P!&4e$<Q!}l%RQ2qQ7a!tW&iQ!%MS'!%MB'!%M1'!%Lx'9n!s/&!%M%'2r!&55%9BO1O1S<S!&62%!sJ/!#xu%!sB8u!s=84L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=86R!s=87>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9!xQ97!xQ97!xQ97!xQ97!xQ97!xQ97!xQ:S!s=%!%U9-!s$c!t2$uQ9x!s/'{!s/-]Q9u!}R%T!sR%]!$0Y%9uO2O1Q<TQ!$0l$;hQ9>O2S<UQ6Y!s4%Q;lQ7b!u;%!s=0k!'60+!~\$U!#3j%9S<VQ8!'MC&5PQ6Vg04@TS<WQ6@!&HR$2S<XQ6YQ!s9,Q!s[$O4S<Y!#>j%Xg04A]!#;r+6O!#;u%!#=`4<N!#<`%S<ZQ!&I^&8Q<YO3dQ6Pg04B^S<[Q16!&Vp$6f!-}l&JQ16f2O1f1f0!&L>';Tf3f2O2!s/%1O2O3S<\!#Uf-Q;!/o3%!s/%0O2!sc&6f3O1f!+BV%1000S<]Q<\!sB&4O1!t$$!sB&g04C!-qb&3f!$1Y$!$5f$12!s-%0i3M2b2pB013Mi3N2b1!s2$NpB012{S<^Q!uM4<!#UF$M!s+$NpB1!sO$_f0Q1<Q2JQ1RQ2IO1S<`!$Gj&IO!$Hb&;T!sK%!uO$Q1<Q<`O2O3d!$b$%Z!2?^&f2Q8rQ<GQ<E!s+$!#DB&!#Op$G!#OpSCQ!#@X4D!#@X$C!#OpEaf0O3i3O1l!v<$Of1Q<H!yP7ZO7f0O6ON!'U<+1mg04C`S<bQ<ag04DeQ<VO1S<c!y$%mQ2WQ!$;y$!2AP$4Eig04G1Q9@g04H9O2Q<c!#Mt$_O3S<d!vj$=Q1K!y9%S<e!&O$%I!'T+4!tM%I<S<!'b/&EQ<aQ<VO4!'Vr:G!#C>%E!'Vr%!s@%f!&Nm&!u;$J@!u;&gO2O1g04KBS<hQ<a!s_$g04LI!sG&iO!0FI$O4!#\h&!'UU$!v?/Q<!#U:&H!xHTD!xH6E!xH%D!xHFjQ!wN0!v{+!vr+J!vr8Q!vm+FQ<j!vm@!+_d%5F!vm:jQ!vc%Q<hQ<j!sy&!vT9!'\%OJ!tF&H!so$S<k!'\+ZI!'\+'!s5$F!'\+BK!'\+[L!{5%l!w51!#c:+!'\/3!yT2J!yTTF!yT6G!yT%F!yTFm!yT=!u<3!yK0HQ<m!yK5<k!y45m!y4/m!sb&!y43!u{0K!u{TG!u{6H!u{%G!u{FnQ<cf1!u{5!xE+M!|QBIQ<n!|Q@K!{1&I!|Q1!&Z_&<n!vC/n!sy&!vC1!|IPN!t>&L!|I&o!|I[M!|I+!#3R$!|ICO!|I\P!|I%p!|IL!yF+M!yFTI!yF6J!yF%I!yFDQ<cf3!yC51Kf6f1O2Q!u93!y@0L!u&&N!u&TJ!u&6K!u&%J!{JFq!}d6o!zG+4!zG'q!zG/q!u$%!zG3!uo57!$WS$!x6$Q!|:BM!ux&O!uxTK!ux6L!ux%K!uxFr!}X@O!|@&M!}X1!&dB&<r!v7/r!sP%!v70!}VPR!t<&!2B9$S<s!}V[Q!}V+!s'$N!}VCS!}V\!2BKQ!y719!y7-S!y7BP!y7&R!y7TN!y76O!y7%N!y7Ft!|16s!xx+8!xx't!xx/!t2$P!xx2!uD/Q!uD&S!uDTO!uD6P!uD%O!uDFu!{U@S!z?&Q!{U19!u['u!u[/u!sP%!u[-!{SP!+S&%5!+S&$S<v!{S[!+S,'5Sp+05!+S,B5!+S,[5!+S,P!x[+S!x[&U!x[TQ!x[6R!x[%Q!#:0E!zv4v!xA+<Q!&tS-V!thTR!th6S!th%R!zEFw!y_/w!xu%!y_0!yJ9W!yJ&U!yJ&x!uF+=Q1R!#kK%yg00LWS<z!sP%!&}r5S!$-x-O1g04MLS<{Q2uQ1Tg04NIS<|Q4tQ8x!$,91!to'S<}!$vR+!w$/!t`2!w$+W!w$T!sH'8x!vlD~Q<O!vl+~!um%<R!vlD!-</%5V!~L1>Q<yQ!v\%VQ1RQ:7O1Q!v<'Q!v7%!xe/U!xe%T!2`5$!vK6!|>%ef0O1Q<}Q<^Q!#YL'MQ<y!#YD&L!#YD2M!#YD+y!#YD/!#98&L!sM$L!3&O&<!sj$dO3Q<yO3Q8rQ1=Q<y!}y$!ux9!+\}%5X!ux1@f0!uw&X!yU7V!yU1!v:?W!v:%V!v:>012Xf1Q2Mf0O6!tw;!0T\%5W!tw1?!v`$!tx$W!tx7U!txA9`!td:!$f^~!$f^Q9ZQ!&h[14FO!&J-~!&J-X9E!vR~!%<~[!$-t1!&JCT!&h#J!$By$9YQ9X!%Sh1!&J\O9^!$=L%9[Q1aO!%iv1!$,N&Qf0Q!&gt+4J!x}0!%<@~!%<@\O!uN&1b!uN-!}l%!#@{P[p+05Z!~q$O<g04O!,5S^p+05\!s|,!#3E3Y!'G|/=0g04PhS=1!sB%!#5G7Z!#5G$YO3S=2!#3d-S=3Q1TQ=!s904f0!|E~!|Ed!uM$!'Mj\8mQ8lQ8k!$Le'!%Q4K!#;M$8oQ8nO3!{`-!%P}$64p!'L82!{\~!{\a!u?$=0!yq,g04RBQ=1!$3Q$!'L>&Y!#9u$e!x|~!x|e6{Q!+7J%64p+05l!wI~!wIn!$N>%!w,&!%jz%Yg04ST!wN&O2eQ!'N{$5FQ=4!'6H$=5!zH,!$qS%!~F-[!~F%ZO3!$Mu-zO2f0O!&Ae$!'O;&=5!$qF$=3!sF$g04Tg!~e0O6!t4,=4Q5H!sV+5H!y'$OH!#5|R\!#AK%[Q1RQ=0!#A0'=3O2O3g04V8S=6!#5K$=1g04WTS=7Q1Dg04XfS=8!sA'!#7L$Yg04Z>S=9Q=4O1O4O3O<p!#DL$!0msC5\O8g04[!1Wp]A!1Ot+p+05]!#7N3[!#7N0:!#Eh>\!sk%[!#Eh0S=;O2S=<!#76~!#76d!$Y1/!%vOq!%v0Q!']g&!%v,VS==!%v02!%u~'!$YV$!'jF%!xD0>!$GnB!s+$SS=?!%v?&66!%v?,6!'8R&4Jp+05nO6S=!#3_$!#4m~!#4md8rQ2QQ2uQ2Q!#Az&!{d2\!vF1A!%Kb'!#Dl%012{!#Hk~!#Hki1!%^e~!%^eFm!%^e$=B!%^e]S=C!%^h8=>!%[,$=D!%^hES=E!%uf,66O2S=F!{&7!$P0F!#Io~!#IoL=:!%X:$=G!uv$eQ3JQ1@Q=<O2S=Hg04\hS=IQ2uQ!#70$JO6!{a/g04^8S=K!1q/F!#8x$O8S=LQ!{t,!#='${g04_AQ!,:g'30Q1]!sa%O2!$9b$6W!sE+!|s$3k!s>4!0]i1!sC3t!sC?!0Fy/!sC3!0<W/!sC3!02q/!sC2!00b,LO4Q2]Q6W!#^o-O3S=MO3!wM%g01f0!uR&Q=M!s;%!#;>~!#;>o<A!#;>~!#;><w!#;>c!#;;7f2Q!#:yJQ!#:O~!#:Ok1!,$Y$=:O2S=NeQ=Ne!yr~!yr~!yre!%,`:v!&IUM!#:,$!$b{+!&9Ugf4Q8YO2Q1nQ=DQ85!z>If0Q=F!#B+:!tQ$!#:$~!#:$g=G!#Ar&3kO2O2S=OeQ=OeO7O5Q=KQ=L!#:H%3eQ=HQ=JO6!#Aq~!#Aql!#ZB>!z[P8MQ7rO!#5kO!%eS+LO3S=P!#d$N!&8e7~f2!z[$f1!%lU$!#yX%!zZ9f0Q5JQ3MQ3Lp+01Z!&,S/!zI~!zI_OE!3fGB!#To%]Q1RQ=:O1Q=<O3O8g04`PS=Q!$#ML!,Iv%5!,Iv_5!,Iv'5_p+05!,IvB5!,Iv[5!,IvKfFQ=Q!uuD!1zS%5_!#s?0GQ!3kd'!v-X!1zd'5^!wm$!v-C!1zdS1KfI!$2<,!1zjC!yF&^!yF$A!#w;@]!#XQ$\O3S=R!#uX2S=SQ8~!vm;!-z4%5^!vm1FQ2MQ=S!vn]_!sd$!vo$]!tj%2S=TO<S=U!st$!#\U@Q=SO8S=V!wB9!-zr'S=WQ2SQ!3o2&!vQ&d!#y/6b!#SZ0X!voAc!vo%b!#\B2!sb$ZO3!3pB6!xt;S=[!xw3H!xw-!-|U5S=!vL$]O2S=^O2f6Q8~Q=UQ=^g04`j!wNU!#aP$]Q=1Q=7Q1DQ!#aF$]!#aF'\Q=9Q1TQ=R!yR-1S=_O4O3S=`Q=T!,mt$1Cg04b@!sd&7!zA5Q!sZ$2S=aO!$%3$CQ=aQ=aO3e!s5'`!s54TO3eO?!u\$VQ=]f0!s1$[Q=\!xl,!xY'g04c!+,/&d!wN%Q=XQ=Zf!%TW'Sf5O1!#\m%2Tf5!x&%b!#F,~!#F,i1!%&d'!'2T3:8!&oY%!&Y>2=c!%RB7!'2G27p!'2=0f1Q!'2?G!#Y^?!%KP$}!#{k'!'lX+!#GoX80!%|6^:>!&p/1x!%ywYB!'/799[f0O2Q1mQ84!%yP&;bf6O2Q:@!~j:!'-J>3<Q3c!}y%2spfQfMp+046p+04R!',t/!#A+~!#A+Wi3P5cst!&fx$3P!s;$O!}61!}#~!}#p1DQ!|Q::!+n#/!'<134Q!&xRI!#Ot?PQ!'8a-!|F[!#IMA:;Q6uQ7!&+C6!t6P!#m_E!%Qn%}O2S=d!uL':v!#R|KP!#f'3!%KyT!}}@!':9$Tf0f1O2S=e!#Ka$mf5Q1nf!+iB&!#y['f5O2f7O!&t4&!&+^$!&t3;!~M7]!~S5!+jB$3i!&+X$!#=H$2TfPO1fQfL!~b-!&ql$!#Lh~!#Lha!~Y+!v=%5Q2Tf4!#<^$f!#g>%!~s~!~smQ==Q!#sn,>!#sn->!#Xh&R!#l&$!#Xh~!#Xhg!w[+!#sqDc!#G=0g!#sq'S=h!#st5!x3~!x3hCQ!#pw0>O2!x07!#pt~!#ptg!|e1Q=X!#pz%i!#pz0ZO2S=jQ!#pu%!x0$k!#pu0Q8!#4h&6!#G1'Q=!%ST%=hf6!#Q#'!xR~!xRK!%[O8!#G71!%s}-;M!#G7,!sM1!%u\'!%sj'<2!%s6'!&EvC!#Gn5!'82&5O2O4!#>V1!&FIG!#;<D!#;v+!#=4B!#HcD=d!#HcT!,/>:!#|YD!tB+7~O3S=l!s-$Q!&EN-!slG;^!'6L'=l!#@9~Q7{!t30!#@-1!t6P;`Q:w!sdE!%ge,!w,W!y7%!%o#-;^!%u|&8!+h$/=m!w8N=!$%Y$!y<0!%gZ0!#BYV31!#B_BDQ1nQ=e!#MZ$nQ1]f5Q1a!+<@%!#4a&Q1]f6!,03$=n!s-$!sV':{Q=n!#C,,!,,G$7!,,G%f8!#CF-6O2!%f;$mQ!'G|&!%d_%!#5q+!#Cg$TQ1Tf8Q27f9!#;\0o!#D,&Q=!-JR$!#65&!#D05!#DBM!%d7$!#Ou4!$O+$68!#==$TfJO1fKfFfGp+01[p+040p+04Lp+060O!#:d$!s+%!#?P~!#?PA!#9G$fQ=X!#9R%if!'5o$Q=jQ=kO6O=i3Q3Ha2!y8$Qi3R3Ha!%9:$Ri3S3Hkc!s3$Si3T2v!%m=$Ti3U2w!s2%Ui3V2a!s2%V!#_7$f@f1g04dof1Q2^Q2^Q6Pf0O5O2i3W2Hr!sR$W!zD$3!'tb&O4O4i3X4HAF!%c>$Xi3Y4HAF!#R$$Yi3Z4HDI!sB%Zi3[4HDI!sB%[i3\3HB!sA%\i3]3HB!s@%]i3^3Hms!s3$^!v1$Zi3_4__rc!s:$_!tY$^i3`4Hinv!s4$`!&]E$n211100001012!s/$0!$dv$Zi3a3Hf!u<%a!sSEb2H!}@$3b!sRC!s+$5!sL'0!sL-126000i3c1e!u-$ci3d5Hacc!uQ%di3e4Hac!uK%ei3f4Hsok!s4$fi3g3Hfb!s3$gi3h3Hv!s3%hi3i5Hpin!sk%ii3j4Hsc!vf%ji3k4Hsc!vg%ki3l3CFl!s3$li3m2_H!uJ$mi3n3Cf!y9%n!u17!uW'!wB%o3_H!yB%oi3p3Ha!ve%p!s`?!v9'3m!v_?!t-%q3AM!%uL$qi3r3AM!%ug$r!t-+0!wm;s3AM!%vJ$s!sSEt3AM4!sS$t!sSEu3AM3!sS$u!u]Ci3v3AM!}A%v!sSEw3AM!}a%w!sSEx3AM!wA%x!wnEy3A0!xw%yi3z3Wao!s3$zi3{4Wlb!yH%{i3|3Ww!s3%|i3}3US!%oG$}i3~3L5!wC%~i403L6!vN$40!|?D413L7!uy$41!sSE23L8!s3$42!sSE33L88!sS$3!sSE43L9!u7$44!sSE54L10!uX%5!sTE64L11!uY%6!sTE74L12!uZ%7!xUD484L16!u[%8!t&E94L17!u\%9!sTE:4L!%~b%4:!sTE;3L1!sS%;!u,E<4L16!u[%<!t%E=4L14!w5%=!sTE>4L15!w5%>!sTE?3L2!t%%?!u,E@2L!w2%@!sREA3L3!tT%A!tTEB3L4!t$%B!sSEC3L4!vZ%C!tU?!~9$4D2G!tT%Di4E2G1!s2$E!s^+0!s^82i4F3_H!s_%Fi4G3SST!s3$G!uoEH3SPB!sS$H!sSEI3_H!tb%I!sSCpB013o!sLHm!tGEJ3SSS!tG$J!sSEK3RTC!sS$K!w8C!%,BN2!0+O%2!0+O_2!0+O'2Yp+02!0+OB2!0+O[2!0+OMe!yR'L2A!~u%L!z3?!w-%M2A5!sR$M!sRC!yI20!yI~!yI+N2A!zi%N!sREO2A!}Y%O!yGp?!yG&=!yGW!2pd'>!yG+<p+02;!yG'!2pd:@!yG\A!yGNi4P3HHIpB214Pi4Q3Hfl!s3$Qi4R3HKF!s3$Ri4S3HIN!v{$Si4T4HOU!#4J$T!ywEU5Hstrm!sU$U!x4EV3H!#4y%V!sSEW3HHD!sS$W!sSEX3HPV!sS$X!sSEY2HW!sR$Y!sREZ2H!#5,$Z!sRE[3Hsp!sS$[!zdCi4\2H!#5Y$\i4]4HGR!vd%]i4^2MF!s2$^!tAE_3_H!~m%_!sSE`3_H!~n%`!sSEa3_H!#=_$a!sSC!y>Eb3_H3!ss$b!sSC!sL$F!syEc2Zs!sR$c!sxH!#;U~!#;U/2!t@'bi4d2MP!s2$d!w6Ee2M!z#%e!tRG!v@-1!ul~!ulL!u:%f3Hsc!tG$f!sS'!#P{;4g4El!,O6$4gi4h3Eh!s3%h!xjEi3Ew!sS%i!sS=i4j3HS!z4%ji4k3HR!v3%k!t/El2H!#4V$l!u>+0!u>;m3Hfq!sS$mi4n2H!uw%ni4o3P1!#E[$oi4p2P!#D,$pi4q2P!s>%qi4r3P1!#;L$ri4s4HSPL!s4$si4t3HA!~g%ti4u3HDI!s3$ui4v1!t3%vi4w1Y!s1$w!u1$zi4x2m!sv%xi4y4reg!vG%yo").
Qed.

(** * f + 0x254 -> the loop head or the loop's flush: lookahead--, strstart++ (the code's store order); bflush =
    sym_next == sym_end *)
Definition litC_stH (Z0 : deflate_state) : deflate_state :=
  set_strstart (set_lookahead Z0 (ds_lookahead Z0 - 1)) (ds_strstart Z0 + 1).
Definition bf_pcH (Z0 : deflate_state) : word :=
  if ds_sym_next Z0 =? ds_sym_end Z0 then ((waddr! (AddrA.f_deflate_huff + 0x28c)) : word)
  else ((waddr! (AddrA.f_deflate_huff + 0x12c)) : word).

Local Ltac lc_fin HDI HAF Z0 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KLookahead; KStrstart]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold litC_stH; st_close idtac|];
    split; [the_AF|];
    split; [keep_cells|];
    split; [unfold DHuA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
    split; [split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity] | reg1 HR Hfr]
  end.

(* the reads: sym_end's shadow byte, sym_next (35), lookahead's shadow byte, sym_end (36), lookahead (37), strstart
   (38) *)
Definition LCRDH : list (option expr) :=
  [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)].

Lemma litC_blkH : forall regs m1 m Z0,
  DI m1 m Z0 -> AF m -> SPLL m -> HREGSL regs ->
  0 <= ds_strstart Z0 -> 1 <= ds_lookahead Z0 <= 2 * ws -> ds_strstart Z0 + ds_lookahead Z0 <= 2 * ws ->
  0 <= ds_sym_next Z0 < 2 ^ 31 -> 0 <= ds_sym_end Z0 < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x250)) : word) m s6a_rom)
           (mkst R (bf_pcH Z0) M s6a_rom)
    /\ DI m1 M (litC_stH Z0) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 288 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ (getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4) /\ getr R 10 = zw (ds_strstart Z0 + 1).
Proof.
  intros regs m1 m Z0 HDI HAF HSPL HRG Hs0 Hlk Hsl Hsn Hse.
  open_m HDI HAF HSPL.
  pose proof HRG as (Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q15 & Q2).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6a_sym_end _ _ _ _ Hsc) as C5904.
  unfold cell in C172, C180, C5900, C5904.
  unfold bf_pcH. destruct (Z.eqb_spec (ds_sym_next Z0) (ds_sym_end Z0)) as [Ebf|Ebf].
  - run_gen LPINSH 30%nat [false; false; false] LCRDH
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 65537); (38%nat, 65537)]
      [ds_sym_next Z0; ds_sym_end Z0; ds_lookahead Z0; ds_strstart Z0].
    all: try solve [spill_rd | region_sep | bcond_close].
    lc_fin HDI HAF Z0.
  - run_gen LPINSH 30%nat [false; false; true] LCRDH
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 65537); (38%nat, 65537)]
      [ds_sym_next Z0; ds_sym_end Z0; ds_lookahead Z0; ds_strstart Z0].
    all: try solve [spill_rd | region_sep | bcond_close].
    lc_fin HDI HAF Z0.
Qed.

End Walk.
End FXG.
