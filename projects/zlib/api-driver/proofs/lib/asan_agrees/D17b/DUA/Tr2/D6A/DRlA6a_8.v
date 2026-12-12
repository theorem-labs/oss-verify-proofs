(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 3817d801dd5156927723eeaf54deeace *)
               
(*                   (ASan deflate side, footprint form;           item 3, the rle lz arm): deflate_rle on the dsl
   ASan image, the loop's FLUSH_BLOCK(s, 0) up to flush_pending's _tr_flush_bits call, as        's DSlA6a_11:
   fb_blkR f + 0x680 -> _tr_flush_block(s, buf, len, 0) (ret f + 0x6e0; DeflSlow6_6_free.fb_bufp / fb_len);
   fbr_blkR f + 0x6e0 -> block_start := strstart, strm = s->strm, its state -> _tr_flush_bits (ret f + 0x734).
   Kit: DRlA6a_1's (                      ). *)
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
Ltac2 kr_t_DRlA6a_8 () := KReplay.lz_vm "#%MjC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DRlA6a_1<DRLE_FRAME6a!t$p9!t$&!s}i:!ux&A6a4AF!tyr4SPLL!sxp6HREGSL!z<25Logic2eq00C8!z4UPropExec4getrK!{bD!|w>1Z!|p/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3div!sC=add!sC=pow!w<83and00!s^<2le!vM@1C!#3,q;ds_strstart!td>!sB=3opp!tcs>ds_block_!tf%!xRX7BitsLib2BR!|bg6Segs6a8s6a_segs!#6NqF!yb>mul!w$wlit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrmI!#3,>0!wFx_!yA$!t$r<ds_hash!t'$!#:G9x00I!~bU4LibA5ExecF7mstepsF!#;7amkst!#3Rm7s6a_rom!#56U3D6S@DeflSlow6_6_free7fb_bufp!svk6fb_len!#F:;4bool00!#7EX9!#<q$Tac6reg_inK!t5<list!#>g3!sF31K!tuA2!#9<`6BR_ou!#:%Y8DSLayout;dsl_scalars!sqb:dsl_arrays!}If9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#DW7notK!#PDB2!v2`5cell!xUc8p!#=/%!t{<3na!}u?!sE$!#FVf6ZIface7arr_len!sxrge!~[c6p!#?O$!sldhea!{/[Z!#47&z!#47k6p_strm!t_b9zsl_inpu!#<Og<DeflBlkApi6a:zsl_outA!#T]h!#Ff+6RZmisc!s{q3CST!uyt5rod!uts3GDo!#Kz<sub!t=q<region_facts!z'b6zp_ou!#R2<6of_natC!#6};length!#G1r:cs_out_!#KTu<cs_avail!#@S]!v\'5zp_in!tps8cs!~^m!yM,5dsh_K!szq9dsh_flush!#b1q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}C&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#C#^!{J'8z!#Co&!#eefRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#I\75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#niA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#Qc_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#nu<6modulo!#=cY!#bk,1!#bk$wf_wsz!suolbs!suk5wf_ao!v~q8apart_ijC4!w%&9micromega;ZifyClasses;rew_iff_rev!#9[2Peano2lt!siB5mkrelI!#ZA?!#zS34Znat5Nat2Z6inj_lt!#}b72eq01!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!zk;>pow_po!tX'!#nF7!$#{$!#}R<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!y~$!$3$=!#j=$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#oXA1!sxA=!sx0C!xo<4fin!#bMY:FillWinMem5apar!#YH,5Lists7ListDef3nth!xe=prod!#smW!#7Q'!#^F%_free:zr_!#Qu%K!tAA1!#7vf4DS6a@ds6a!$-Q/!t$k;!t$$!$%Q%!s{k=!s{$!$25'!#;jc!w?%8bs!#`L$!#49?2!#3sE8!sJF5!~:E6!sIE7!~]I3!spE!#qaY!$9`,6szwrap!#o>l6wrap32!xNlle!#eu$!tpr64!tpk=!ug%_range'!#T?76eq_in!#FT<4land!s`88!s`%_r!sb=ones!sD<9land_!sI$!#M>^<cell_read_at!$-l^3rdn!#ywC1!$N3:?!s<26BvBase=bytes_le_to_Z!v&<8ltb_spec!#8c;8BoolSpec!#A}=3ltbK!#9h96Forall02I!w3Y!}M%8sidecond!$/+Z!sn+c_deno!#kaY!$/r+3mkE!#nu;3app!t/c6NoVa!#~sZ!sm,2F!$2Uc3F0'K!x'i5K!#7Bb4expr0:!snj3!snj2!snj1!w-j1K!$ZA?5Instr;branch_!sX$2!sXT!vZk<!#T{g!#Zn$Sym6sh0_rd!#@GE3!#AU?3!shF!#@fE!#@?E4!$B'8or!#5BZ!$S;-e!v$7!#R::2!#BcC5Psatz!uo8!sO82!tLN!#OhI1!#4~b=symex!#=P$le!#>e<mod_small!#ZrA9and_morph!sOB6eq_if!$9<88!#\F$f!t;C6mkapp2!sLB3in!#]c68ZifyInst7Inj_Z_Z!#]DDapp!#=pB1!#=$_9scs!#=%h=!t^%_of_rev!#^a73and!yWe7pins_okI!#5Wh!~Dfvv!uJc8vb_go!#?We8f!soj7rg!so$!#Df_6!#W#$!#t%W!sl51!#b#<div_mo!#L=<=mod_pos_boun!sMBneg!sM25!}u%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#7XJ4!#:O=3Pol!$gMA3!t6K5!sOK7!#<wE7!#<TD5!#<T75False!#Jsa7flat_ok!#J-<s!#`gZ!z?'sok!t/@fst!#<XM3!~Cd!}R&!~CW!$[4,6acc_in!ska<rng_acc_litZC>!sqU!#|@3!$qK%83FXG4Walk4FRsd!t%y3FR!#6$Y7!wT%F7accs_ok!sla8run_acc!$+lh!$u,&5drlCA!z+c;entry!${f$!u\a<symexF!#lD%!}H_9sym!$}H%1!#Lwi4!#;0`s!vD$!$eWW!uM8!#5j`3run!$ip=N00!$1?@;bv_unsigned!sPA5bv_eq!#7g`reg!|Q]!wG+_reg!#A,dchang!$^?Z!sn-sr_pi!$aSZ!uJ&5sr_i!#:Yainv!vyc4s_pc!sh`9mem!#K+^!v-+_log!$&\9x01!#h~;tra!wQb6s!$]q]!y,,:!$l2$_sub!#[8S1!#;I{f!#6Ai;C3!#31$7tactics<f_equal_hel!%%4s?set!#ybw9!#xe&!$`;g!#;~$!#mUQZ_to_le_byt!#pY=7add_0_r!#c=i3!#?co9sh_apartS!usK>!{`$!sE+8store!#4k[!}',>!#\`$!su'!#KP2!$8J%e!$7`Ee!#ZPA7!$9Y%!wx<6to_nat!#GN{z!#GN|z!#Tr`!#AV%1!#wQU7CatExec6w!{u%!$>|oADI_s!#3Ns!$S5,9AF_!u/&!uq]D!$dx$_!~v1!wWY!#|-$;sub_frang!sobA!so-_later!su`@!su/her!%62q7DI_eqs!${k`@cell_write_other".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_1.
Import DRlA6a_1.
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
Local Abbreviation SP := (sp - 256).
Local Abbreviation K := DRLE_FRAME6a.
Local Abbreviation FR := DRLE_FR6a.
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
Lemma FRf : rng RNG (sp - 4992) 4992.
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

(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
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
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_acc_a := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sxF_acc_b := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sok_a := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac sxF_sok_b := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sxF_sc_b := symex_cbn; symex_auto.
Local Ltac rg_tail := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => side_closer end.
Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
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
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DRLE_FRAME6a in H.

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
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 256, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DRLE_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L32 & L40 & L24 & L8 & L16 & L160 & L128 & L152 & L136 & L144 & L104 & L96 & L88
                      & L80 & L72 & L64 & L56 & L48);
  unfold cell in L112, L32, L40, L24, L8, L16, L160, L128, L152, L136, L144, L104, L96, L88, L80, L72, L64, L56, L48;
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


Local Abbreviation FRMSL := (DRlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DRlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DRlA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DRlA6a_1.fp_towerL S p zp).
Local Abbreviation FRETR := (DRlA6a_1.FRETR S sp).
Local Abbreviation FREGSR := (DRlA6a_1.FREGSR S sp).
Local Abbreviation TREGSR := (DRlA6a_1.TREGSR S sp).
Local Abbreviation SREGSR := (DRlA6a_1.SREGSR S sp).
Local Abbreviation LREGSR := (DRlA6a_1.LREGSR S p sp).
Local Ltac k34 Hfr := unfold DRlA6a_1.K34;
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity].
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DRlA6a_1.FRMSL in F;
  destruct F as (F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184 & F176 & F168);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DRlA6a_1.SPLL in K;
  destruct K as (K112 & K32 & K40 & K24 & K8 & K16 & K160 & K128 & K152 & K136 & K144 & K104 & K96 & K88
                 & K80 & K72 & K64 & K56 & K48).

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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DRLE_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DRlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DRlA6a_1.SPLL; repeat split; frame_cells|];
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

(* the loop-head registers (HREGSL) and s2 = the window field's shadow address without the base, as pins *)
Definition BPINSR : list (Z * expr) :=
  [(8, ELit 259); (21, EAdd (EVar 32%nat) (ELit 180)); (19, ELit 3);
   (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (24, EAdd (EVar 32%nat) (ELit 96));
   (9, EAdd (EVar 32%nat) (ELit 160)); (27, EVar 32%nat); (23, EAdd (EVar 32%nat) (ELit 172));
   (25, EAdd (EVar 32%nat) (ELit 152)); (22, EAdd (EVar 32%nat) (ELit 5900)); (26, EAdd (EVar 32%nat) (ELit 212));
   (7, ELit 2147450880); (28, EAdd (EVar 32%nat) (ELit 5888)); (29, EAdd (EVar 32%nat) (ELit 5904));
   (30, EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); (2, EVar 33%nat);
   (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3)].

(** * f + 0x680: FLUSH_BLOCK_ONLY's arguments, to the _tr_flush_block call (ret f + 0x6e0) *)
Lemma fb_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs -> getr regs 18 = zw ((S + 96) / 2 ^ 3) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0x680)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
    /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_rle + 0x6e0)) : word)
    /\ getr R 8 = zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_8 ()) [] "#9lcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg0089S1Ef2f1f0O<g009PS1F!s]:Q1DQ1Ef2O8g00:dS1G!sO%5flush!sI$f3O4g00<6S1H!sC%2spf6O3g00=JS1I!uM%=dS1Jf7g00>eS1KQ!vW$?HS1L!vE$1Q!vA%MO1S1NO1S1Og00?fS1Pg00@BS1QQ15Q1OO2dO3O2g00@eS1Rg00AiS1Sg00BFS1Tp,1SQ!sz&!s%/1!wP+UO1S1VO1S1WO1S1X!s<%YO2S1Zg00BcS1[!sh'!sY&\!s6$!si,]O2S1^O2S1_O1S1`!ub$C@S1ag00C[S1bg00D7S1cg00DUS1df5O1!u'$F1S1eQ!s7%Q1[Q!t&,!s%+!t3&fO1S1gO1S1hO1S1iO2S1jO2O2Q1aQ!t0$FMS1k!sk-2Q!sQ%lO1S1mO2S1nO1S1og00FjS1pf6O1O2Q1eQ!s2%Q1nO2O2f6Q!yYH!xz&9f8f7O<Q!uc$HIS1qg00IJS1r!w>:!s+/!s//!s%%!wP$sO1!s$,S1t!s,%u!s</!s9%v!t2:1Q!sT7w!t`=!s/%t!sZ3!s^%xg00J^!u}=O6S1y!vJ1g00KoS1zg00LLS1{!sV$O1!tO$!{?$|O2S1}f9f8O;!vZ%MkS1~!w>M:f9g00O<S20f8O1g00PVS21!s2&QnS22!s2&SFS23f8O1O?!yB$Ig00T^S24g00U<S25f8O1Q25!tr&O3!sL%Q!sG$VVS26!sG%6!sG-IQ24Q1{!s?$!uT+O3O2O2!{>$X3S27Q1>!s%$ag00XMS28Q1rp,3RNGg00YUS29p,2fxf=Q1KQ1<!wd-!y=5!s2;MO1S2:!wn$2;!ww&2<!x67O1S2=Q1PO3S2>f;g00ZVS2?O5Q!tV'0!tV4!y621!th1!s/24O1S2@O1S2AO1S2B!tS9!t[,C!t[&Df;Q2?O5O4!w?&1=Q1J!t\&5!t\'!t+$EO1!s[&FO2Q1Rp,1SO1O3S2G!sb;2@!sZ+HO2S2IQ1Rg00[iS2Jp,1pf:O2!xc-!tJ5V!sf+KO2S2L!sf%]9S2Mf!w?$!sb>1Q1UO1S2N!sj+O!u-$Q1c!u,%P!sa<3!sY+QO2!y7=1!wq0!xh=R!ss&SO3S2T!tD<8O1S2U!sR&V!tz&TQ1SQ!#9B5!z6%!t-%WO2S2XQ1^O2S2Y!#3o6!s%A1!s%ChO1S2Z!uS9[!s=7!sE,\!s,%]O2S2^O1S2_O3S2`Q16Q15O1S2!~s&^HS2bg00^hS2cf0g00_oS2dQ2aQ2QQ!s/&V!s/'F!s/'H!s/'K!s/'O!s/&!vv&O!vn&eg00`OS2fQ2aO1S2gO3!s$/S2hO2g00`oS2iO3S2j!wj,2f1O2S2kQ1Jf?f1O2O3!#A5$i201rpB1120!#4'$!s$'i211RpB0121O2f0Q1qQ1rQ1vQ1wQ1xQ!#7W2Q1}f;f:O;!y1$!#7-M=f<Q20f;O1Q21!s,%2!s,%3f;!#6r+Q24Q25!s?%!#6h5Q26!sB%!#6c6;!#6c6!tvS>f=Q20f<!tv%!s,$2!s,%3f<!tv4<!tv><!tv;<!tv5Q!#8T,Q!#8O,!#6r'AQ2>f?Q!#7-12D!s:&!#5j$!#54-2IQ1RQ!#4j%>!#4j22L!sD$Mf>!{c$!s@$!#3k$!~S%2`!z_$!yp'!yg%C!yg/!yb7!y]/!w9N@f?Q20f>!w9%!s,$2!s,%3!tn$!w91?!w9>?!w9;?!w96!s{/@!s{>@!s{;@!s{3!x4DEQ2>fC!x46C!x4GB!x4<B!x4NG!x4O!v>'B!v>>C!v>;C!v>4!s]/D!s];D!s]1!vsDIQ2>fG!vs6G!vsGF!vs<F!vsNK!vsU6fF!ux;G!ux1g00aO!#7<CIfHf=!#K#&bTS2l!sY/fI!sR'fHO8!sK%c_S2mQ1r!sB%fH!vH$g00diS2nfHO1!s5%f@S2o!sM'p!sM,gIS2p!tY+fI!vI$g00hPS2q!sz%g00iTS2r!vd&qfIg00j\S2sp,1pO1Q1}O3!#RG$kiS2t!vr$A!sw&0O1g00lBS2uQ1@O1S2vO3O1S2wQ!sP'!w>$1Q!s?%!#;/&21x!wH$!wF0!z;%!v22J!v2+I!v2$Q!v,%!s=$fI!yO&nfI!v$$Q!u{%!yL%!sC'!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{lDNQ2>fL!{l6L!{lGK!{l<K!{lNP!{lN!wQ2L!wQ+K!wQ/M!wQ$L!wQ+L!wQ/M!sV$L!wQ5M!w@+M!wQ3M!wQAO!wQG!tl+N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!y=DRQ2>fP!y=6P!y=GO!y=<O!y=NT!y=O!w/$P!w/$O!w/+P!w//Q!ti$P!w/5Q!vv+Q!w/3Q!w/AS!w/E!tW%Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!x^DVQ2>fT!x^6T!x^GS!x^<S!x^NX!x^OnfS!vr/U!tV$T!vr5U!va+U!vr3U!vrAW!vrC!tK+V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!x=DZQ2>fX!x=6X!x=GW!x=<W!x=N\!x=O!vf$X!tL&!vf4Y!vU+Y!vf3Y!vfA[!vfA!t62Z!s}+Z!t63Z!t6A\!t6>!wtD^Q2>f\!wt6\!wtG[!wt<[!wtN`!wtO!vQ-\!v@+]!vQ3]!vQA_!vQ?!sh%^!sy3^!syA`!sy<!wJDbQ2>f`!wJ6`!wJG_!wJ<_!wJNd!wJOqf`!v<3a!v<Ac!v<=!sf%b!sfAd!sf:!vzDfQ2>fd!vz6d!vzGc!vz<c!vzNh!vzQd!v%Ag!v%:fV!#WxOgffQ20feO1Q21!s,%2!s,%3fe!#Wx%g00ldS2xQ1rfgg00mgS2y!ti'!#fW$g00noS2zg00oNS2{!s8$omS2|Q24Q20ff!#uu$11?S2}!s:/O7!vO$!t''12QS2~!t''\Q2z!s%${O1O1S30Q!sw&1!sc%Q!sr&1!sr93WS31!sr,!se,2!se12!se-g014]S32!sj'5hS33!sj%!v`&1SQ23!sX$6!sV%6nS34!sV$!sH$!sD'4!sD%87S35!sA23!sA%9SS36!wrMhfg!sg'<g01:hS37!sK$!vk&!u~&!uF&!sQ'5!yy/!|7DkQ2>fi!|76i!|7Gh!|7<h!|7Nm!|7O!x[$iQ!zO3!yL'!x`'0!tP$!x`+!s5&!yG/jQ!z6/!z%/i!z%1i!s`5!y|;!s`02!s`/!yw%jQ!yr8i!yr&Q!ym%j!yR+i!ym&Q35!s<2!vx$!ycOkfj!sb'<Q!y^-i!y^%!s,$!u$$!sL'!y^1!us+k!vU<j!vU1j!vU3k!vU<!s`02!s`/!vU%k!vU9j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!}3NoQ2>fm!}36m!}3Gl!}3<l!}3Nq!}3Tm!xp<l!xp1l!xp3n!xp<m!xp1m!xp3n!xp9m!xp1n!xZ+m!xp-!s<1!xpTofn!sb'!xp0m!xp%!s,$!u$$!sL'5!|E7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{aLsQ2>fq!{a6q!{aGp!{a<p!{aNu!{aTq!x4<p!x41p!x43r!x49q!x41r!wv+q!x4-!s<1!x4Tsfr!sb'!x40q!x4%!s,$2!s,%!sL%5!z}/!u5%s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$2!s,%!sL%5!zAJwQ2>fu!zA6u!zAGt!zA<t!zANy!zAN!wP%u!wP9t!wP1v!w:+u!wP-!s<1!wPTwfv!sb'!wP0u!wP%!s,$2!s,%!sL%5!y]-!te$w!tO+v!te-!s<1!teT!x8$!sb%!te0v!te%!s,$2!s,%!sL%5!y5H{Q2>fy!y56y!y5Gx!y5<x!y5N}!y5O!w$$y!vj+x!w$-z!s<+y!w$W{fz!sb'!w$0y!w$%!s,$2!s,%!sL%5!xe+5f{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$2!s,%!sL%5!xJEp+01@Q2>f}!xM6}!xMG|!xM<|!xMMp+01B!xPO5f}!vk+|!vkV!un$f~Q23f}!vn3}!vn%!s,$2!s,%!sL%5!x8&!t5QA!w&&3f~!t83~!t8%!s,$2!s,%!sL%5!w~GDQ2>!vW$!x%5!s=,!x+A!tn$!x/;!sC%!x2PF!x2O!veQC!uJ&3!te'!$%|$1<:S38!sG$O1Q1a!sz&!s6+Q2pg01=QS39!t1@!t#&BO1O!st$!va$C!up&q!s3$g01>cS3:!s\'O2S3;Q1DO!#]82p+01E!#ir@!xs,!ty'21!s0+2!s0+3!s0&!y#IH!y#&F!y#9F!y#JE!y#?E!y#QJ!y#K!sH%f0Q!x;%E!x;2F!x;'Q!x6IE!x6'G!sd%!x6-FQ!w|=H!#npB!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#ko>!y\1G!y\+G!y\+G!y\+G!y\KL!y\&J!y\9J!y\JI!y\?I!y\QN!y\S!wm,I!wmRI!wm'K!uc$!wm/J!wm>L!#p^B!tNKJ!tN'L!tS$!tN/K!tN>M!#mu<!y;1K!y;+K!y;+K!y;+K!y;KP!y;&N!y;9N!y;JM!y;?M!y;QR!#3qS!w[LL!w['N!tf%!w[-N!w[>P!#rRAp+01O!sf>Q!#rR:!xA1O!xA+O!xA+O!xA+O!xAKT!xA&R!xA9R!xAJQ!xA?Q!xAQV!xAU!vs$Q!vs>T!vsIR!vs+R!vs+R!vs+RO1O5g01?@!#@RB!$l|'ra!#@_-,2HHO<!vC$aQ1bQ1D!sD$O2Q1b!sN&!$i2&2ZO1S3<O2S3=O2S3>O2S3?!sa-cp,1SO2S3@!s5$!$lV8!$a|02@O1S3AO1S3!$`%3S3CO2S3DQ!t=%EO2S3F!t='eQ1c!#n0'O2S3G!tB%!#nD,zQ1\!$Jf,2S3HO2!ss&IO2S3J!u2/!#dp'!uq$!sp$!#e%&!s^+O2S3K!s[0!#\j&!s[+!#\{+!tM%6!tM-L!sm-M!tJ1s!tJ3!#yn,!s[,N!tJ13!tJ3!s7&!w:4fO1S3OO1S3PO1S3!{c$S3R!t$-S!t$/g01@[S3T!yU$!t-/!s8'Q1Tg01AaS3Ug01BAS3VQ24g01BaQ23!uh'!uj$WO1S3Xg01D<!sA/S3YO2S3ZO2S3[!tT+\!tQ/EYS3]!tQ-e!tQ$!s8'!#`u$g01F^!tA3^O2S3_!s{+`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3g!#Mf%?Q3g!#4PFY!#4P%W!#4P8W!#4PIV!#4P>V!#4PP[!#L_N!u^$1aQ3FQ3f!ugG]!ug&[!ug9[!ugJZ!ug?Z!ugQ_!ugO!u^$1aQ3JQ3e!ugGa!ug&_!ug9_!ugJ^!ug?^!ugQc!ugO!u^$1aQ3KQ3d!ugGe!ug&c!ug9c!ugJb!ug?b!ugQg!ugO!u^$1aQ3MQ3c!ugGi!ug&g!ug9g!ugJf!ug?f!ugQk!ugO!u^$1aQ3NQ3b!ugGm!ug&k!ug9k!ugJj!ug?j!ugQo!ugO!u^$1aQ3SQ3a!ugF21!ug&o!ug9o!ugJn!ug?n!ugP23!ugO!u^$1aQ3\Q3`!ugG5!ug%23!ug8!s=&!ugD22!ug>22!ugQ7!ugO\Q3`g01H7!#FJdbQ1cQ1E!#@I%EQ1DO2O2g01IK!t'i!sN'O2S3hQ1b!s6'Q1L!$~U$3iO2S3j!tC$Jc!tC]A!tC'g01L9S3kQ3;!#Hl611Q!#Gn$lO1S3mO2S3nO2S3o!tP$ML!tPU!${t62;O1S3pO!#Hu/q!ty0g01NhS3rQ!#c#&3qO2S3s!s-&t!{9$rp,1Sg01P9S3uO2S3v!s=%!#I5+3HO2S3w!s='!#HZ-S3x!s=&!#H<'3LO2S3y!sT'!#Gd-S3z!sT'!#GF%g01Q=S3{O2S3|!s?$!#FW'!#Eh$!s\$~O2S40O2S41O2S42O2S43O2S44!#D\%tQ44!}MG=!}M&;!}M9;!}MJ:!}M?:!}MQ?!}MO!u^$1aQ3vQ43!ugGA!ug&?!ug9?!ugJ>!ug?>!ugQ!$yDN!u^%1aQ3wQ4!#tgF2E!ug&C!ug9C!ugJB!ug?B!ugQ!$vwN!u^%1aQ3xQ41!ugGI!ug&G!ug9G!ugJF!ug?F!ugQ!$ukN!u^%1aQ3yQ40!ugGM!ug&K!ug9K!ugJJ!ug?J!ugQO!ugO!u^$1aQ3zQ3~!ugGQ!ug&O!ug9O!ugJN!ug?N!ugQS!ugO!u^$1aQ3|Q3}!ugGU!ug&S!ug9S!ugJR!ug?R!ugQW!ugO|Q3}!t2$Q!%OO<!#=@$+02U!$}+%1RES45p+02VO!$|o$1S\S46Q1r!s;$p,1SQ3u!um%!s=,!#=</!sB4~!sB=!#=F-!s^4!#=K,!s^4!#]p&3{!wI&4Q24Q1b!#=Q+f1O2S47!#]A$!%9Q%48Q3[O2S49!#ag$f2O2S4:g01TiS4;!t,&[f4f3O4!w,%S4<!w6+000i234len'!wD$3i242P!s2%4!vL%V5S4=!tu,!#}%&EO2S4>Q3:!w9%O2S4?O!sY&WES4@!w9,!uA-]!uA0AQ1bQ48Q3_O2S4BQ!tg1!t_%!tY/XaS4C!we5!z+$!s?+!$\}0!s?,!#A8/3!#e5%3^O2S4D!sK&W!#_c,3^!zU'!zO1!s$/!}'GZ!}'&X!}'9X!}'JW!}'?W!}'Q!$n/N!|I%X!x6%!zm+Y!|D9Y!|D>Y!|D>Y!|D>Y!|D>Y!|D;47Q49Q4:Q!{h+^!{h1E!z#>Q!{U+YQ4>Q!{=&Q!{8%Y!{8/4AQ4BQ!ssBC!v853!s?0!zo9Y!zo3!zd+Z!zdS!vQ/Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$1F!x$HZ!x$5Z!x$6F!x$EZ!x$;Z!x$;Z!x$<[!x$P!#3dF^!#3d%\!#3d8\!#3dI[!#3d>[!#3dP!$uwN!x~+\!zU9]!zU>]!zU>]!zU>]!zU>]!zUMb!zU1G!zUH]!zU5]!zU6G!zUE]!zU;]!zU;]!zU<^!zUQ!vO/^!wg>^!wg>^!wg>^!wg>^!wgMc!wg1H!wgH^!wg5^!wg6H!wgE^!wg;^!wg;^!wg<_!wgN!#3<Fb!#3<%`!#3<8`!#3<I_!#3<>_!#3<Pd!#3<V`!z<>a!z<>a!z<>a!z<>a!z<Mf!z<1I!z<Ha!z<5a!z<6I!z<Ea!z<;a!z<;a!z<<b!z<O!vM/b!wI>b!wI>b!wI>b!wIMg!wI1J!wIHb!wI5b!wI6J!wIEb!wI;b!wI;b!wI<c!wIL!~]Gf!~]&d!~]9d!~]Jc!~]?c!~]Qh!~]Wd!yv>e!yv>e!yv>e!yvMj!yv1K!yvHe!yv5e!yv6K!yvEe!yv;e!yv;e!yv<f!yvM!vK/f!w'>f!w'>f!w'Mk!w'1L!w'Hf!w'5f!w'6L!w'Ef!w';f!w';f!w'<g!w'J!}yGj!}y&h!}y9h!}yJg!}y?g!}yQl!}yWh!yX>i!yX>i!yXMn!yX1M!yXHi!yX5i!yX6M!yXEi!yX;i!yX;i!yX<j!yXK!vI/j!ve>j!veMo!ve1N!veHj!ve5j!ve6N!veEj!ve;j!ve;j!ve<k!veH!}=Gn!}=&l!}=9l!}=Jk!}=?k!}=P30!}=Wl!y:>m!y:L32!y:1O!y:Hm!y:5m!y:6O!y:Em!y:;m!y:;m!y:<n!y:I!vG/n!vGM3!vG1P!vGHn!vG5n!vG6P!vGEn!vG;n!vG;n!vG<o!vGF!|YF32!|Y%30!|Y8!s=&!|YEo!|Y?o!|YQ4!|YV30!xtM6!xt1Q!xtG31!xt431!xt6Q!xtD31!xt:31!xt:31!xt;32!xtFg01Z5!#30&g01[Og01[j!s8'!|\$g01]<!s83^J!s\-_OQ2dg01`eS4Rg01aig01bmQ1<g01cSO2O1Q2fQ4RO1O3!vD$g01d`!sw%1g01f9!s2&!td%fIO3!uZ$g01gQS4S!t:-hSS4T!%N[&!s%-30O1S4UO1S4VO1S4WO1S4XO1S4YO1S4Zg01icS4[O5Q!sv,Q4[Q!sA$k3S4\!$z?&!sF+3Q4TQ4ZQ!s\13!s\%Q4\O!$aOF37!|T&5!|T95!|TI34!|T>34!|TQ9!|TO!un'5!v+86!v+-!v<%!&NG5!u}$!|,&!s_'8Q1T!#zY+!$=L';O1S4]O1S4^O1S4_O2S4`!&;10NO1S4a!uh$1O2S4bQ4Z!$@g'5!t35!sf&:O1S4cO2S4dQ4Z!$?c%!s%P!&:{@!s$%S4e!tR>!u7%EO1S4fO1S4gO1S4hO2S4i!tb$!$b[51Q!$@G/2S4j!t/>9O1S4kO2S4l!u['!t7$m!sZ;!v/$n!sR$]!sJ:2UO2S4o!xT$m!uSC12Q1N!v#%p!u#'q!uR%!&@I6!ux%r!sW%sO2S4t!&@G$4uQ2]O2S4v!t@:3RO2S4wQ4ZQ2]!tdG1!&WZ&4x!vj,y!w=;!s%-!$fb$S4zO1S4{!xY/|O2S4}!tKG!u]$~O1S50!tI&51!tI>1Q4z!xc-1S52O2S53!t9=4]!s|%4!w2=11Q2A!sx,5O2S56!w4%57!w4%58!t0;YO2S59!u%8!|&%EO1S5!&E\+5;O2S5<!v:@2BO1S5=!u/%>!x8$X!uX>r!sO%?!~M$1S!sP>!$j{$5@!v&,5<!u_&A!u_&B!th>;O1S5CO2S5D!{[$t!sR=3Q!t9%E!v8=!yI05FO2S5G!tK>X!sw%H!sw:!#5O'1S5IO2S5J!#74-!so/WO1S5KO2S5LQ4ZQ56!%Y?0!s$9!#:oF<!#:o%:!#:o8:!#:oI9!#:o>9!uZ$!#:oK>!#:oV:Q!#91>;Q!#8v$!#7v3;Q!#7S$!#7-3;Q!#6s$!#5{3;Q!#6`9;Q!#6U9;Q!#63$!#5T3;Q!#5I9;Q!#4z$!#4=3;Q!#3p$!#3C3;Q!#33$!~R4;Q!~G%!}t4;Q!}\:;Q!}L;;Q!}<%!|~4;Q!|k:;Q!|[%!|34;Q!{{%!{X1;Q!{EP!sw/<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP;<!xP<<!xP;<!xP;<!xP;<!xP8<!xPN!#4mF@!#4m%>!#4m8>!#4mI=!#4m>=!#4mPB!#4mV>!z};?!z};?!z};?!z};?!z};?!z};?!z};?!z};?!z};?!z};?!z};?!z};?!z}<?!z};?!z};?!z};?!z}8?!z}O!su/@!x5;@!x5;@!x5;@!x5;@!x5;@!x5;@!x5;@!x5;@!x5;@!x5;@!x5;@!x5<@!x5;@!x5;@!x5;@!x58@!x5L!#42F!%PJ%3!%PJ83!%PJI3!%PJ>3!%PJP3F!#42VB!zb;C!zb;C!zb;C!zb;C!zb;C!zb;C!zb;C!zb;C!zb;C!zb;C!zb;C!zb<C!zb;C!zb;C!zb;C!zb8C!zbM!ss/D!wr;D!wr;D!wr;D!wr;D!wr;D!wr;D!wr;D!wr;D!wr;D!wr;D!wr<D!wr;D!wr;D!wr;D!wr8D!wrJ!#3TF!%Vw%3!%Vw83!%VwI3!%Vw>3!%VwP3J!#3TVF!zG;G!zG;G!zG;G!zG;G!zG;G!zG;G!zG;G!zG;G!zG;G!zG;G!zG<G!zG;G!zG;G!zG;G!zG8G!zGK!sq/H!wW;H!wW;H!wW;H!wW;H!wW;H!wW;H!wW;H!wW;H!wW;H!wW<H!wW;H!wW;H!wW;H!wW8H!wWH!~vG!%\9%3!%\983!%\9I3!%\9>3!%\9P3N!~vWJ!z+;K!z+;K!z+;K!z+;K!z+;K!z+;K!z+;K!z+;K!z+;K!z+<K!z+;K!z+;K!z+;K!z+8K!z+I!so/L!w<;L!w<;L!w<;L!w<;L!w<;L!w<;L!w<;L!w<;L!w<<L!w<;L!w<;L!w<;L!w<8L!w<F!~@G!%a>%3!%a>83!%a>I3!%a>>3!%a>P3R!~@WN!yi;O!yi;O!yi;O!yi;O!yi;O!yi;O!yi;O!yi;O!yi<O!yi;O!yi;O!yi;O!yi8O!yiG!sm/P!vy;P!vy;P!vy;P!vy;P!vy;P!vy;P!vy;P!vy<P!vy;P!vy;P!vy;P!vy8P!vyD!}bG!%f_%3!%f_83!%f_I3!%f_>3!%f_P3V!}bWR!yN;S!yN;S!yN;S!yN;S!yN;S!yN;S!yN;S!yN<S!yN;S!yN;S!yN;S!yN8S!yNE!sk/T!v^;T!v^;T!v^;T!v^;T!v^;T!v^;T!v^<T!v^;T!v^;T!v^;T!v^8T!v^B!}+GX!}+&V!}+9V!}+JU!}+?U!}+QZ!}+WV!y3;W!y3;W!y3;W!y3;W!y3;W!y3;W!y3<W!y3;W!y3;W!y3;W!y38W!y3C!si/X!vC;X!vC;X!vC;X!vC;X!vC;X!vC<X!vC;X!vC;X!vC;X!vC8X!vC@!|NG\!|N&Z!|N9Z!|NJY!|N?Y!|NQ^!|NWZ!xp;[!xp;[!xp;[!xp;[!xp;[!xp<[!xp;[!xp;[!xp;[!xp8[!xpA!sg/\!v$;\!v$;\!v$;\!v$;\!v$<\!v$;\!v$;\!v$;\!v$8\!v$>!{pG`!{p&^!{p9^!{pJ]!{p?]!{pQb!{pW^!xU;_!xU;_!xU;_!xU;_!xU<_!xU;_!xU;_!xU;_!xU8_!xU?!se/`!ue;`!ue;`!ue;`!ue<`!ue;`!ue;`!ue;`!ue8`!ue<!{:Gd!{:&b!{:9b!{:Ja!{:?a!{:Qf!{:Wb!x:;c!x:;c!x:;c!x:<c!x:;c!x:;c!x:;c!x:8c!x:=!sc/d!uJ;d!uJ;d!uJ<d!uJ;d!uJ;d!uJ;d!uJ8d!uJ:!z\Gh!z\&f!z\9f!z\Je!z\?e!z\Qj!z\Wf!ww;g!ww;g!ww<g!ww;g!ww;g!ww;g!ww8g!ww;!sa/h!u/;h!u/<h!u/;h!u/;h!u/;h!u/8h!u/8!y~Gl!y~&j!y~9j!y~Ji!y~?i!y~Qn!y~Wj!w\;k!w\<k!w\;k!w\;k!w\;k!w\8k!w\9!s_/l!tl<l!tl;l!tl;l!tl;l!tl8l!tl6!yHF40!yH&n!yH9n!yHJm!yH?m!yHP42!yHWn!wA<o!wA;o!wA;o!wA;o!wA8o!wA7!s]-40!tP:40!tP:40!tP:40!tP740!tP4!xiG4!xi%42!xi8!s=&!xiD41!xi>41!xiQ6!xiV42!v};3!v};3!v};3!v}83!v}5!s[/4!t5;4!t5;4!t584!t52!x2G8!x2&6!x296!x2J5!x2?5!x2Q:!x2W6!vb;7!vb;7!vb87!vb3!sY/8!sr;8!sr88!sr0!wTG!$aF%4!$aF84!$aFI4!$aF>4!$aFP4!$aFV4:!vG;!$\h74!$\h0!sW0!$Wo74!$Wo-!vvG!$WO%4!$WO84!$WOI4!$WO>4!$WOP4!$WOV4>!v+8!$Rv-g01l?p!%xM%g01mRp!&7^R!&75'HO<O!'x6%g01nfS5!'n_%UO2S5NQ1cO3g01oF!sp&3HWF!x,%1b!$k0%4^O1S5OO1S5P!&YA-Q1b!s5,!$s585!'kk$1O1S5!&Vo$5R!$l?$SO2g020U!tE;3O!'z/-!&UP$!+BJ+[Q1\Q4kO2S5TO2!sq$1d!sq8cQ3Y!se%3Y!s^'cO2S5U!s^&32!v{^Q2{!'Kg&g024IS5Vg0254S5W!sA-!u5&c!uO'O2S5Xg025LS5Yg0261S5ZQ24Q5WQ3UQ1eg026PS5[Q2{Q1cg0272S5\Q24!$z?$5]!'M+'!vI'!sD&!t-,^O<g027LQ3WO1S5_!v''XO2S5`g0281S5a!$rg+b!sG&5<!xG%1c!s?&c!s?'AO2!{O+000S5dQ5aQ!$z?&5e!sN&4tO2Q!s\+4u!s\3fg028bS5g!zE-hQ!&ad%c!s7$!t@'NO2S5i!se1jg029SS5kQ1\Q1]O2S5l!v|'\O2S5m!u4']!w=,!to$n!si'o!s/'p!sQ'!s_$qg02:;S5rg02:WS5s!t0%f1O3pB0000i252Ha!~1$5S5tQ5qQ5rQ5c!~]-5S5uQ!tj%3<O2S5vQ!t_+3<!t_+3=!v4'S5w!s/'x!sw'!tG$3<!tG,!tA'y!sH&!sv&=!vy-!sF$z!tI&!{G%{!tI,!s7%|!tL&5!w:$}!tF'~!s/&60!tO04c!tO461!tO0!sn$6!tR163!uu'mO2S64!uu-m!uu,n!uu+65!s/'6!uu1m!tL57!uu1n!uu268!tI&1!tI$9!tI,1!tI,1!tI-:!s/';!tI01!tI6<!tI01!tI4=Q5aQ1Z!z$%6>!sN'ZO2S6?!{t,1_!{t26@!wy'kO2S6A!wy-k!u&+5T!u&,B!s/'C!ws1k!u&5D!ws1T!u&3E!vM'iO2S6F!vM-i!vM,j!tI,!%qi%S6H!vM1i!tI5I!vM1j!tI3JQ5aQ!%&K&6K!tq'6!#3@-57!vJ3Lf2Q5\g02;;S6Mg02;aS6NQ!}w&O2Q5meS6OO1S6PQ6Gf5Q!s3%QQ6Bf9!s3&RQ6:f<!s3&SQ65f?!s3&TQ5~fB!s3&UQ5wfE!s3&VQ5oQ2fg02<BS6WO1g02<nS6XQ!s3&=NS6YQ24!s3%lS6Z!s3'>JS6[g02>nS6\!s;'?YS6]g02@8S6^Q6^g02@XS6_g02A8S6`Q24g02AcS6a!#8B'6bg02BFS6cQ!s<&!#8:'6dO4g02BmS6eO7g02CMQ!t;&Q6_O2S6fg02Cof0!v_$Q2bg02DaS6gO2S6hQ1I!s9%EAf0f2O2Q6gO3dg02Em!tM%f1O3O4S6ii264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5Xf0i297__arith!s<$9i2:8__sat176!s8$:i2;!s8'4!s8$;i2<!s8'2!s8$<i2=!s8'0!s8$=i2>!s8&68!s8$>i2?!s8'5!s8$?i2@!s8'3!s8$@i2A!s8'1!s8$Ai2B!s8'!t:%B!sP'C!s>'!td%C!sz'D!s>'!u6%Di2E!s8'7!s8$E!t^'F!s>'9!s8$F!u0'G!uB'!tR%G!uZ'H!s>'!t|%H!s+$;i2I!s>'!uN%I!s+$:i2J!s>'!tF%Ji2K!s8'!v2%Ki2L!s8'!tR%Li2M4cstr!s4$MO4Q5VQ5W!'e>+zQ4ZO1S6j!~d&!#Bk&L!+Z1$6kO2S6lQ5YQ!#@C0Q5[!#?}4^Q6jQ6k!#@-%6kO2O<Q5_Q5`Q5bQ5dQ5eQ5fQ5hQ5jQ5lQ5pQ5tQ5uQ5vQ5xQ5yQ5zQ5{Q60Q61Q63Q64Q66Q67Q68Q69Q6;Q6<Q6=Q6>Q6@Q6AQ6CQ6DQ6EQ6FQ6HQ6IQ6JQ6KQ6LQ!~u$Q!~n$Q!~g$Q!~`$Q!~Y$Q!~R$Q!~K'!~9$Q!~A&Q!~<&Q!~7&Q6[!|p,]Q!}{$Q6_Q!}q$Q6dQ!}\+!uh$4Q6eO7Q6fQ6i!w<$!yN%!wz%8Q6lf!{9%!wg%:!xc%!y%%!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s8-C!sJ-D!s+$E!sb-F!st-G!t--!y}&!s+$!yq&!s+$J!s+$K!s+$L!s+$MO4O@g02FLg02GSS6mg02GoS6n!%NZ$O2S6oQ2{g02HOQ3q!#Gu$2sp!#Gz0O6S6pg02IbS6q!%O<%1cQ1cO4S6rO4Q6mQ6o!yd+6pQ6rO4O2!#Om$!+n<,p+04G!#O3-!#NV$HQ!+[$'!%Em'!+ay&6sO1S6t!s[7!+[s'5:O1S6u!+X'$6v!sq%56O1S6w!s_@2!s_$x!s_&y!tR&]O1S6z!s_@4fO1S6{!s_&|!t@&BO1S6}!s_=5K!sW&~!t8&ZO1S70!sW=6k!sW%71!sW%4tO1S72!ti@11!%JB$73O1S74!sg&5O!+c+-!se>3AO1S76!s]&7!uP&<O1S78!tFAsO1S79!s_&:!s_%2XO1S7;!wKA!t@$<!s_&=!t@&GO1S7>!wKAaO1S7?!s_&@!s_&JO1S7A!s_=4m!sW&B!tq&]O1S7C!v3APO1S7D!s_&E!wS&}O1S7F!wSC3O!{-$7G!sd&H!tv&!we$I!uWA~O1S7J!s_&K!s_&8O1S7L!#U|$!s\5\!sT&M!ts&`O1S7N!+]B&!s$9!#ZmFJ!#Zm%H!#Zm8H!#ZmIG!#Zm>G!#ZmPL!#ZmM!vJ/J!#3u$!#3[6KQ6vO2Q!#3=6KQ6yO2Q!~w7KQ!~a$!~Y7KQ!~K$!~C7KQ!~5$!~,7KQ!}gBKQ!}Q$!}I7KQ!}3$!}'7KQ!|m$!|e7KQ!|O$!|G7KQ!|9$!|17KQ!{s$!{k7KQ!{P$!{H7KQ!{2$!{&4KQ!zt$!zlD!su2L!wz=L!wz=L!wz=L!wz=L!wz=L!wzCL!wz=L!wz=L!wz=L!wz=L!wz=L!wz=L!wz=L!wz:L!wzG!#3fFN!#3f%L!#3f8L!#3fIK!#3f>K!#3fPP!#3fYN!zO=O!zO=O!zO=O!zO=O!zO=O!zOCO!zO=O!zO=O!zO=O!zO=O!zO=O!zO=O!zO=O!zO:O!zOH!ss2P!w]=P!w]=P!w]=P!w]=P!w]CP!w]=P!w]=P!w]=P!w]=P!w]=P!w]=P!w]=P!w]:P!w]E!#3+FR!#3+%P!#3+8P!#3+IO!#3+>O!#3+PT!#3+YR!z2=S!z2=S!z2=S!z2=S!z2CS!z2=S!z2=S!z2=S!z2=S!z2=S!z2=S!z2=S!z2:S!z2F!sq2T!w@=T!w@=T!w@=T!w@CT!w@=T!w@=T!w@=T!w@=T!w@=T!w@=T!w@=T!w@:T!w@C!~JGV!~J&T!~J9T!~JJS!~J?S!~JQX!~JZV!ym=W!ym=W!ym=W!ymCW!ym=W!ym=W!ym=W!ym=W!ym=W!ym=W!ym=W!ym:W!ymD!so2X!v{=X!v{=X!v{CX!v{=X!v{=X!v{=X!v{=X!v{=X!v{=X!v{=X!v{:X!v{A!}hG!&xh%4!&xh84!&xhI4!&xh>4!&xhP4\!}hZZ!yP=[!yP=[!yPC[!yP=[!yP=[!yP=[!yP=[!yP=[!yP=[!yP=[!yP:[!yPB!sm2\!v^=\!v^C\!v^=\!v^=\!v^=\!v^=\!v^=\!v^=\!v^=\!v^:\!v^?!}-G!&v2%4!&v284!&v2I4!&v2>4!&v2P4`!}-Z^!y3=_!y3C_!y3=_!y3=_!y3=_!y3=_!y3=_!y3=_!y3=_!y3:_!y3@!sk2`!vAC`!vA=`!vA=`!vA=`!vA=`!vA=`!vA=`!vA=`!vA:`!vA=!|LG!&sB%4!&sB84!&sBI4!&sB>4!&sBP4d!|LZb!xnCc!xn=c!xn=c!xn=c!xn=c!xn=c!xn=c!xn=c!xn:c!xn>!si2d!uv=d!uv=d!uv=d!uv=d!uv=d!uv=d!uv=d!uv:d!uv;!{dG!&pI%4!&pI84!&pII4!&pI>4!&pIP4h!{dZf!xK=g!xK=g!xK=g!xK=g!xK=g!xK=g!xK=g!xK:g!xK<!sg2h!uY=h!uY=h!uY=h!uY=h!uY=h!uY=h!uY:h!uY9!z|G!&mL%4!&mL84!&mLI4!&mL>4!&mLP4l!z|Zj!x-=k!x-=k!x-=k!x-=k!x-=k!x-=k!x-:k!x-:!se2l!u<=l!u<=l!u<=l!u<=l!u<=l!u<:l!u<7!zBG!&jQ%4!&jQ84!&jQI4!&jQ>4!&jQP50!zBZn!wi=o!wi=o!wi=o!wi=o!wi=o!wi:o!wi8!sc150!tw<50!tw<50!tw<50!tw<50!tw950!tw5!y`F5!&gX%5!&gX85!&gXI4!&gX>4!&gXP54!y`Y52!wL=3!wL=3!wL=3!wL=3!wL:3!wL6!sa24!tZ=4!tZ=4!tZ=4!tZ:4!tZ3!x~G6!x~&4!x~94!x~I53!x~>53!x~Q8!x~Z6!w/=7!w/=7!w/=7!w/:7!w/4!s_28!t==8!t==8!t=:8!t=1!xDG:!xD&8!xD98!xDJ7!xD?7!xDQ<!xDZ:!vj=;!vj=;!vj:;!vj2!s]2<!sx=<!sx:<!sx/!wbG>!wb&<!wb9<!wbJ;!wb?;!wbQ@!wbZ>!vM=?!vM:?!vM0!s[2@!s[:@!s[,!w$GB!w$&@!w$9@!w$J?!w$??!w$QD!w$ZB!v0:C!v0,g02JB!sR$p!$sp&+05Ap+04e!$x],5BQ2XQ4ZQ!sF&!+TO$2K\!su$!sa/Bp+04f!sa/CQ1ZQ4!'_{+!s`$M1!uO$!s`/Cp+04g!s`/DQ5<Q4VQ1d!sF$!sa&NH!tT&DO1!$ZY6!$ZG-!$Z_-!$Zq$!$ZY~!$ZY&fCQ6OO1Q5ofF!s0&wQ24!$Zd2g02OYS7OQ24f1O2S7PQ!$f#+P7S7Q!$Zs6g02P[S7R!$[78!$[N=g02Q?S7S!s1&bS7TQ24!$f<&\O2S7UQ10Q1lO1O3S7VO2g02RES7Wg02RlS7X!sP$3O2S7Y!$\3'!$\h>7YQ6cQ7V!sS&O7Q2uQ6^O1Q!u6VQ!u1$Q!u+%!ty%2Z!ty%ZO2Q7WQ!tdQZ!td+O8!$^J:i2N4__x1!|o$N!uu$!$}]$of0O2Q1ef0!-Eb%!s?'kQ3=!'v'$Q1ef1!+T_%!}q-Nf0!z~&`O!{k$YO!$fe$9!$]z,I!$^L,!$_T~!$_TR!#6s&!yY$SOS7[Q5CQ5M!}H-!%$b$5CO2S7!yk$]O2!sE,!#5h'24Q5MQ7]Q5U!y~$TWS7^!sN-!sP'bQ1cQ!sj%eQ7]Q7\!#5K&!so,!tT2EO1!sM$S7_!tI+E!tI5_!tI$Q!tD+E!tD4_!tD&_!tD+!#97F!$VG%5!$VG85!$VGI5!$VG>5!$VGP5!$VGQ!vq5G!vq&!vn+G!vn4!sR+H!wE+`!w$2H!w$4`!w$&`!w$,!sz8I!sz+a!sz2I!sz4a!sz&a!u$'!wzF!$N[%5!$N[85!$N[I5!$N[>5!$N[P5P!wzT!vO/K!vO&!vL2K!vL3!sW+L!w$+b!v^&b!v^&g02Uh!#<r%MO1!sV&M!%2e$!#?<$RQ3:!sH-!s{+M!yM+O1Q1Rg02W9S7c!sT1!sv-!tl%g02XJ!s=&NO!';q%!xK&^!s>/S7d!tz&dQ!%5V'Y`!v&3O!uQ+e!%+R$7fQ24!#4u'Z<S7g!sT,P!sT+hQ4eO2f0O3i2O1z!w6$Og02ZZS7i!|3$!sn,f0Q5MQ7h!tV%3!sR%!$sl%7fO2Q7gQ7eg02[8Q4cO1!ty$[VQ7eQ4c!#@T6!#@H4!$t/W5!uP-^!uP+j!y,%!vr&jO2Q6!%4S'!vW-`!sW+k!v~&!zL+000Q5g!sN&_!z''!%&>%!s;'!t1,!sk$l!z23a!t-+m!t%3k!#9;+n!%+8+5CO!%+8&!s^%!%5Q&7p!s/'q!%+;/5C!%+;37r!sH&7l!|j-5S7s!#CyLf8!%&h$7tQ7pf>!s3&uQ6:fA!s3&vQ65fD!s3&wQ5~fG!s3&xQ5wfK!s3&y!$x+dbQ7W!#CL%4cO2S7z!$x/B5|!$x/&i2P!$||%8!$~8$P!#>3,!$xG4!#?5$!#?k~!#?k?i2Q!t|'!u6%Q!s+$Pi2R!s>'!#B%$Ri2S!s8'!%$H$S!s+$MO3O6!#3K+!$nw%{f3O6!#;>&g!}I$eO2Q7{O3g02\9!#KT%Q!#Lq/P!#5>-P!#A-'1zQ2UQ3U!%$B$7|O2S7}O2S7~O2S80f>!~r&80O2O8Q27Q6X!-<I$81Q81!#90&?Q81O1S82g02]CS83!tR&RQ7;Q4ZO4g02^CS84Q81f0O2S85!#OJ$2!s@$eS86f0!tp/Q!#70&3O2i2T2bs!{u$TO2g02_b!sL-1c!s:$`DS87!|z$!s@0!~A0Q!#4v%`hS88!sO2O3Q!s:+R!sc'2bQ!s{/S!s{7SO1!#=JH!+t^%5!+t^85!+t^AbQ24f2!tE$!+|M,!y1+!+tW$2n010!s#$20000!#=r6!#:l-V!#:l'V!#:l+!#>-J!+uBL1!v`,T!ww,aES89g02afS8:g02bnS8!'Qm%5Vg02d4S8<p+05Xg02e8S8=Q24Q2dQ24p,1S!s0%Q4`!s9'!+a0%!s=%!y^+U!#7Y&8>!sA&!uq%U!'O&$24O1O3S8?!-Xx&g02eUS8@!s0$f\S8Ag02g_S8BO4S8CO3S8Dg02hcS8Eg02ikS8Fg02k3S8Gg02l;S8H!'O55!s%V6jO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`g02mCS8aQ2WO1O2S8b!%I_$8cQ2!%Lh+8a!-bI$4S8dQ2dQ!x3$nKS8eQ2ig02oS!sI'!sQ/f!sQ%Q8EQ8`Q2WQ4ZQ!vP/!tQ%gO1S8hO1S8iO1S8jO4S8k!s`'eQ6gg030ES8lg0317Q5CQ8jO2S8m!t9/n!t9-FQ8GQ8`Q8aQ5;!uK%o!uK&p!uK:q!se'!u%15;Q4V!u%&!tl%rO1S8sO4S8tQ2fQ8:!yi%uO3S8vO3S8wO3S8xO3S8yO3S8zg032?S8{!{S'!{5$3CQ2Xp+02j!#B<~!#B<,d!|$+|!#E<$8}!#5-%8|!#B?:f!sZ+~!#B?5S9!#BB,e!sQ'91!#6,/eO1O2Q!#B:4g!sV+2O2S93!t#14Q7nQ7qQ7rQ!#A-NQ7tQ7pQ7uQ6:Q7vQ65Q7wQ5~Q7xQ5wQ7yQ5op-0Q!#^&4Q!#]s+Q!#]n8!#[YW!#A3$!#[>'S95g033TS96!s[7f3O6S97O7S98!#\x'95!#[E<!#[=$i2U4__p!#[K$US99!uY&!#K\&f0O2S9:f1O2S9;!s:&!s3$<!#[>-!s+$US9=f0Q3Ep,1Sp+04LO!#@/$9i2V!#@A%9!s8%Vi2W!s8'!#@}$Wi2X!#@e&!%AE$Xi2Y!s8'!u0%Yi2Z!s8'!%Cm$Z!#As$!s+$!#\L-!#BQGS9!#C>$!#BH%!s+$R!s+$!#B0$Zi2[!t='!%CR$[!s+$Yi2\!s>'!vk%\!s+$Xi2]!s>'!#^/$]!s+$Wi2^!uc'!#E`$^i2_!s8'!#C\$_!s+$Vi2`!s>'!uW%`i2a!s8'!tR%a!s+$MS9?!~[~8}Q90Q91Q!|\~!#J:d!%C@'3CO2S9@!#J:B!%Wx%CO2!%CK/V!wl%!x2%!s+$Y!s+$!ysb!#J]$!ys<!s+$!yg&!s+$!y[&!s+$!yO&!s+$^!s+$!y7&!s+$`!s+$!xw+B!xw7!%V,$LQ50O1S9!v>$D!#P{+9!#P{+!#IR$!sH%E!#7K2F!#Q$/9!#Q$49G!%V=/!sh0!sF$H!#:/n!#9A%S9I!#9u&~O2S9J!#9x8h!#8u'K!#9x7L!#9x+g!#U<6g!#9u9i!s~+MO2S9!'~m%S9!'xb%!|?Mp-0!s%%Q!%G}$!#pR3348S9PQ24Q!s+%!|/&f2!s6&!#pn$2O2S9Qf2!sE'O4O4S9Rf!|_+O4!#:>Ag034V!#:WN!#9z94O6S9S!#q`A35:S9!#oO$YQ9@O3S9U!#U=+2]O2S9!#pd,!tPQ5O6S9W!#3@@!t=%!#pz-3lO!'qU$!#pB%!#r&,!#=fm!%[Q'2!s%O1!s%Q!%qq$!s$_S9XO2Q7Wg035]S9Y!vE$X!wb$EO2!#6p&qO2S9Z!vS+!wV;6O6S9[!vo-!w`R50!w`/8!#@]Db4__x!#P^$b!#@c$i2c4__p!s:%ci2d4__p!#cL$d!}82g036@Q1af!,Lo%f0!#9Q%\!zV$O2Q1af3Q1bQ9\Q3nO!#lD+bQ9XQ3:f2!v8$O2f5!#3S%Tf2!sj$Q!#6[2!#Ao,b!#Au$!s+$c!s+$df0Q3oQ1bQ3kp,1SO2Q3@!%TK&Sp+03bp+03jO!ut%!#:f$!#:6I!#9R$!#:6}i2e!#@A&!wi%ei2f!s8'!u#%!%bt$MS9^!#@S~!#@S~!#@S+!#J-@!#~JVYQ7WQ!#5y'!#5n%WO2S9_O3S9`!#J0'a!|]B`Q6cQ9U!#6K+!|K@Q!#In&f0!{b%!tB%bO2S9cQ1eQ9bQ9\!#<6%12Nf0!$c0$!sj$!#B%~9d!s/$!#B%~B212MO:Q27Q!#c3-82Q!#b~'WQ1RQ1Tg036ZS9eQ!#\`$YQ!#\[XV!#?''f!#\[/V!#\[/9!/6['Q8@O3Q8AQ8BO4S9hQ8cO2!#4D$!-MN'O4Q!#dZ+Q!#dU%9eQ9h!#WS'2O3S9i!#_W%TO2eQ!#_/+Q8CQ8dO4eQ89Q8:Q8DQ8fQ8yQ5]!sy&9e!sJ$!sr'S9jQ9jO3!sk4fO4eS9k!sn-kQ8xf4!v}F!t~'`O2S9l!zA$O1Q4Z!uR?j!#fz$!uJ<k!uJ1nQ8w!#3}~!#3}~!#3}&!#Df0!s%%dQ6Wg037^S9mg038JS9n!#:s$93S9o!zT$VO2S9pQ!s?$Q!s:%30O2S9q!s4&2{O2S9rO3S9sO3g039\S9tO2!#5;&O3!#5='!#Ej01!#Ez9!s<13!#F2%4O2S9uO4f!sA+O4S9v!#F9$w!#YEB!#6=@!$71$!/Sz%2S9xQ6cQ6b!#@8&!#Cav!#ZI$!tG$73!%m\'S9yQ9[O7S9z!tDC!#8_Ag03:HS9{Q9x!t&+|!u@~!u@$2@O2S9}!t?+~!#Ck:7O6S:0O7S:1!#CnH!$9\$!wY+O8!s$%!#:=@!#CZ$i2g4__x!#CF$gi2h4__x4!s4$h!#Cv$!#Cn$!|/61ef!#qJ&!#]t&4O2S:2f5O2S:!#3b%f2f3O3S:!#^B,!sE$5f8O2S:6Q1ef!%}~$!#CT1!#C`<g!s+$h!#Cl-f0Q3EQ1e!#8_'66!#8_&:7!#QA$:7p,1S!sD/[Q5CQ:7O2fQfYf^!#_I$:S:!#^n$!#<p}!s+$!#<m~B212MQ1e!#9X&mO2Q9j!#7q5n!#7q0qQ8vQ!#j<45<!#j<$9?Q9BQ!#E;~!#E;~!#E;~!#E;85;O2S:9O3S::!~U':;!soA::!#E;`!tB%<O2S:=Q1eQ:<!#E;~!#E;<:!#g3A!s+$!#E;~!#E;-!#@h&p!#Cj;!#CK?q!#CK3uQ!#Bm/!#t+'g03:oS:?!se+!$Pd-UO1!s0,fAQ!$8$$!#{[,!$8/%!#F9+f0!$8-&S:@!}+~!}+~!}+L!|mC9{!$N3-!{z?S:A!vj+f0!vb%1!s>$Bf0!v{%66O1!{k~!{k+!$4P$!#89~!#89$5M!yz/!$2}1VO1S:DO2S:EO2S:FO2S:Gg03<=S:H!s^-:FQ5V!#=='!s?,O2S:IQ1e!sQ0O2S:JO2S:KQ1aQ!sF3!tQ/1|O2S:LO2S:MO2S:NO2S:Og03<`S:PQ:IQ:J!s+$Ng03=IS:Q!s4$IQ5\p-0Q:IO2O3Q5Y!#?]'!xE$!xY$2!s4%!#Hd$=oQ1ef1f0O2O1i2i1y!sJ$i!sP%S:R!}=7!&Od&!ub,Q:FQ:Mg03>MS:SQ!#J1/!tO%[!tO/!s19!sJ$Q24!t,%g03?3S:T!ty+?VS:UQ1[!t|&4O2i2j1m!sc$ji2k1n!s1$kS:V!vf$\!tu'\O2S:WQ:EQ:LQ!tl9z!tlFz!tl/Q!tg'Q:UQ1z!tb,!t]%!tX'XQ2UQ2U!sZ&2UO2S:YQ:DQ1|g03@:S:Z!&:t%!s%%3!z;$!tO95Z!sm&3Uf0O1!t9&2S:[Q4VQ1|!ue'|O2O<OBOBO<O6S:\!#5Y~!#5Y,!#rL$:LO2!#rA+!s4$!#rA$:M!#F'&S:]!#nc%!#r6-:L!#r62!#r3/!se,!#r3$!#6p^f;!$Cc$:^Q:]Q7vQ6:Q7wQ65Q7xQ5~fJ!sE&_Q5wfN!s3&`!#A9E!#LqO95!#KfF!#hV-1h!#hV,S:a!$`=D!t2V:!#nD08!#B$G9:!$_Q%jO2S:b!#LL$9<!#L\$!#uM1!$_H%dp+069O1p+063O!$_H-a!#7],!#9R4!#8_$!#JbeS:c!s/$!#9Rve!s+$!#h/%O4O3O6!$D{$!#BQClQ!$rZ$Q4V!#\\>s!#\\AtO4eg03@_S:!$7r$DO2O6!s$/g03A@S:e!s]/!$8F%dQ8zO3O4S:feQ:fg03BGS:g!sB$!t5'WQ9hO3!sX't!$923!$9D'!$:4'k!sJ4d!$95+O3O3S:h!/qv':if0O4Q!tm+WQ9hQ:iO4S:jeQ:jg03CUS:kQ!$pE-ZQ2VO2S:l!&5p65ZQ6vO2S:mQ6wO3S:n!sG6yO2S:oQ6zO3S:p!sG6|O2S:qQ6}O3S:r!sG6~O2S:sQ70O3S:t!sG571O2S:uQ72O3S:v!sG65O2S:w!/}$-:x!sM67O2S:yQ78O3S:z!sG6:O2S:{Q7;O3S:|!sG6=O2S:}Q7>O3S:~!sG6@O2S;0Q7AO3S;1!sG6BO2S;!%&r$S;!w767EO2S;4Q7FO3S;5!sG6HO2S;6Q7IO3S;7!sG6KO2S;8Q7LO3S;9!sG6MO2S;:Q7NO3S;;!sG52eO2S;<Q1`O3S;=Q5rO2S;>O2S;?O2S;!u[$AO2S;!uD$CO2S;DO2S;!u2$FO2S;GO2S;!tx$IO2S;JO2S;!tf$LO2p+01@Q:kQ:nQ;Lf{!s1$pQ;Kfw!s1$rQ;Jfs!s1$tQ;Ifo!s1$vQ;Hfk!s1$xQ;Gfg!s1$zQ;Ffc!s1$|Q;Ef_!s1$~Q;Df[Q:kQ;1Q;CfW!s1$3Q;BfS!s1$5Q;AfO!s1$7Q;@fK!s1$9Q;?fG!s1$;Q;>fF!s1$=Q5!|^$RQ1PO4!s$CS;M!vo,:lQ1RQ!#n2'Z!#n2YW!#\Q&;N!#n2/W!#n2/;O!#n28;PQ8aQ6sO1S;!'kP3:m!tp&;P!$F},5O1O2S;!,p13:o!sT-a!&MK$;!%wR3:q!sz1pQ8a!&H@$;TO2S;!'bw3:s!tS61Y!tS%!-Gb3:u!sT64!-N8$;!%nE3!~u$!sT'`!sD4y!sD-!%<q3:{!sD-!-A#3:}!vY7F!tV%X!sT3;0!sT7I!sT%!'\Y3;2!sT,;T!sD44!ux7|!sr%!-HI3;6!tH72!sT%!%ge3;8!sT1FQ;R!&q^$!x'%\!sW4:!sW-HQ8gO1S;!'V03;<!sL-FQ;V!$Mp$;!-G^&5r!$Uo0!s$7S;_eQ;_eg03D0S;`Q;P!#4^%dQ6!#p@%E8S;aO2S;bQ!&W\$;aQ2UQ;QO!},$!s=/6uQ;R!s=6xQ;S!s=6{Q;U!s=55KQ;V!sT6kQ;W!s=574Q8`!s=66Q8o!s=69Q8b!s=6<Q;X!s=6?Q;Y!s=54mQ;T!sT6DQ;Z!s=6GQ;[!s=6JQ;\!s=51\Q;]!s=6OQ;^O4Q2fQ;bO!#@8%!s$?S;cO3S;deQ;dQ:kQ1aQ3@Q1ep!+tQ>!s%~!s%C5R!$6JC;e!sIC!s$CS;fO1S;gO2S;hO2S;i!|\$!#Y'&4`O2S;jQ1eQ4`Q!sM%kO2S;l!sM&3h!v`$!-@;,UO1S;mO2S;nO2S;o!sv0!#9c'X!#9c'pO2S;qQ1eQ;!,$=&;f!ti%rO2S;sO2S;t!sl0!#:6$!+r-$;u!#ZI+XO1Q1LQ;eO1S;vO2S;wO2S;x!#?A%yO2S;zO2S;{O2Q:kQ3@Q;h!$X3~gQ9!$y>$S;|Q93!$Dw/9M!$De6;}!$De+!$E8';~!$Dh/h!$Dh9j!sV'<0O2S<1!t#0<2!#d9}99Q!$TK1O!$TK&!#NF,!#bmr<!t1%!#bm~!#bm%!y8|;|Q;}Q;~Q!we~!$\Fs97!$BFG!%84+S<4!#~8OaQ24!#3s$<5!#YK&<6!#~@GU!$\P'f1!$B$&!-f7$<7!#XC$;g!#XA0!#|f$f0Q3@!z{~!z{5!#},$!#sW~!#sW$4Q:kQ;lQ;{!s/$jQ;k!{7~!{7~!{7}!{4AZ!%@o09!{7$9!{7I!$/W$!$LT%!#|6&4_O2O3S<!#|3&!{?RQ1bQ3qf0O!-:3$<!$df%Q3:f1!t&$S<<!{I;>!&v&'S!{J~!{J+!%$<$!#7G~!#7G~!#7G~!#7G~!#7GC!$'d$!#7G/>!{6I<:Q6cQ!#7<'!#79Vf0!#78'?Q1eQ<<!#79<!{P$!zq$O2S<@!z{~!z{6!$e8~!$e8,!#7G%oQ;zQ:kQ3hQ;n!{7~!{7~!{7,!#D?+j!'Lc'+044!w}~!w}+!%5h$!#3z~!#3z~!#3z~!#3z~!#3zI!$`m%i!$FC'!$`JJ!#DH/m!se,!#4/YiO2O!%U}%;m!#;s:h!zz~!zz9!$0-~!$0-,!#3y%tQ;y!s/$qQ;s!#3y~!#3y~!#3y3!$Ft-9!#Rp'D!s-&EQ<Df\!x:~!x:+!%BN$!#46~!#46~!#46~!#46~!#46F!$&7/<O3S<G!#Pt'H!#4?Wr!#4?^ef0!z[$!#4?'r!#AD<1cQ<DO2!{'~!{'1!sA%!#4?~!#4?-xQ5r!s/$uQ;w!#4?~!#4?~!#4?6!$/z'Q1jO2!$012!x6~!x6'!s5%!#4;~!#4;~!#4;~!#4;~Q97Q!$7s/!#3XLv!#3X]!$7M$ef1!sm$!#3Q=!zF+!zR~!zR=!s/%!#3b~!#3b&!$&0-!#m_-g03F@S<L!$%o%[!$%oP;pQ!$%]-X!$%]/<M!#s}&!$%]0<NQ8_O2S<O!$Av$<OQ;gO!$}~&!#oG&<LQ<NQ8gO2S<P!sO&P!sO>hO2S<Q!sO&Q!#GG$!sO8iO2S<R!sO&R!#:W$!sO8rO2S<S!sO&S!zN%2!#|-/S<TeQ<Teg03GDS<UQ<NQ!#{i$5!|:$2S<VQ6q!$G'%8_Q;gO4S<WQ2dQ!s@0g!s@&X!s@4hQ;mO4S<Y!s@4iQ;rO4S<Z!s@4rQ;vO4S<[Q2fQ<VO1S<\!#xR,<]O2S<^eQ<^Q1PQ5reQ5reS<_g03HMS<`!xz&\!$/kYY!#EH'a!y40Y!y41b!y48Q<!s`$ceQ<cQ:kg03IVS<d!$;p%[!ti&]!tiZZ!ti+e!ti0Z!ti1f!zw:gQ6qg03J^S<hQ2bg03KdS<iQ!%SR$!'U4%!12d$<jO3S<kQ2iO4S<lO4S<mQ1aQ!uA-!su$Q!sp$Q<i!%SH%!#xL$5=!sk%nO3S<o!sk&pO4S<q!skBpQ2]Q!tK%r!s^&sO4S<t!#xO$<u!#xE$!{O%2^O2S<v!s4$TQ2YQ<jO2!v?&w!#xc~g!#xI&S<xQ9N!%>\8k!ws+y!#xu6<z!#xu+!#xE+{!#xu/j!#xu9l!sV+|!$Nw'<!'wj&<~!#<LM5aQ!1:,%!vr'XO2S=0!'q1+2Y!u/1f3!&0d$6Gf6!s0&BQ6RQ7pQ6TQ6:Q6UQ65Q6VQ5~fH!&18&fL!&1L&!$q-3!#=@1!$xc-!$xi2!$xy83O2S=!%?{$=2f3!$x~+!$yi3!sh'9Q!sM/O4S=3O!%@QB!$w?W!#mS%T!tC$}Q9_O3S=4!#nF&!$xA^!$w-%!$P+-!1Ok&O3S=5!t2395O8S=6O8!$xc~Q24Q3P!'i[+9W!$|=[9~Q!%=mL!w,/7YQ9VO3S=7!#Ox&=!$y4M!s+$g!#Bo%B!$xv6!}V&Tf1!%,R$2S=9!|<+f!s6$!+#2&=;!s/%!#=1'!zi%<f4O2S==Q1aQ=<f6!}2+1Tf3!%>F%!}$/!#D,3!$y'-!$x};<!#3&&=>!$x}$=>!#9`$Yf9f_p+04RO!$xf-`!#Bh,!#Bz$!#C4$!#CF$!#Cj$!#Cv$!#D9$!$U&MS=!%u$$!#DQ|!$U&$Mg03LjS=@!#5&&S=A!/p/%24Q1^Q1cO3S=BO1S=C!s<&2XQ1TQ1zQ1^Q2YO2Q5M!sd,D!%mk+S=Eg03MKS=F!sF,GQ5n!#BV+=D!#BK$=D!sE$!#7@'=Hg03N2S=I!s`,JQ1e!t`&2S=!/lp$!s7$!sk%b!sk$c!sk/Lg03NYS=!tm-NQ=B!u='Y!uS$!sS'Og03O?S=P!sS,Q!sS,=DQ2X!sS,RQ2Y!s='4Q=@!#9[%!&#G'=S!vc,7\!vc&TO1S=U!vy'!sW$bO1!vj&7\Q!%$#&!s<$!#Xj%!#:^'!s:'S=V!w$/WQ=F!sH4XQ7o!w&,!si+c!sG+!+=$%=Y!t5&!st'ZQ=I!sS4[Q1e!u;&2S=!/m4$!s7$8|!w>%8|!w>2]Q=!tB'!%ht'=^Q=T!ur'!u_'!%h3&!wO0_Q=P!sF2S=`!sd,8~!sD&fO1!s\,a!s|,!%i\'=bQ24Q92!wj%f0!#?f$=c!wb,5U!wb&dO1!s9%f!wW'5UQ1S!$`}'Q5M!s2+!tC,eQ=F!s=&S=fQ5}!w</f!$:c%=g!w4&g!#@b/S=hQ=I!sK+iQ1e!t]&!#Ka$!s4$5Mf3!sG&j!{K&j!w32kQ=!sK,lQ=d!w'+f4!s<$!v{0mQ=P!s>&S=n!sT,5Mf5!s<$f5!sS,oQ1S!s=&S=p!sM&6!s6&q!vt%p!+?+'=r!vv,2!vv's!vv'!$D^$T!$rm&S!s^-tO2Q5N!vv/uQ=F!sG-v!~G$!+@&$S=wQ1aQ5!vN%N!s:$!v',xQ=I!s_-yQ1e!tZ&!vs'2U!t:$Q1bQ!+HL$!sd-zQ=!+Hk,={Q=s!~]'t!vd0|Q=P!sO-}!sO,5Np,1S!sP,~Q=t!s>%Q24f5Q5\Q6MQ!+64$!u1%Q=weO1S>0Q!$hG,!sA%S>1f=!sY0!zK'}!sY$!%63,8!yz$f8!sH&S>3fE!s`0!#3V%7o!s`$!%6G,@!s`%@!sH&S>5fM!s`0!#7?$Q5neS>6O1S>7!sc,H!sc%H!sK&S>8!#Jb&!#JV-!#JPQ!#HYE!#G83dQ6WQ9m!%A{/4UO2S>9Q!%BP&OeS>:!s1%PN!s-&o!%?x&>;Q9qO3S><!sj0!%+P&2S>=g03QMS>>!sa%R6S>?!{R%O2S>@Q9rO3S>A!#PU%!%B~0S>B!#H|7!#H4+=2O4f1Q=3O4S>C!%tj}X!v9$~O2S>D!#Cu&>EQ9WO7S>F!#EQC!s=8g03R_S>G!tcU=5Q9{!%?\,6S>H!#F?H=4Q9{!#F?$g03SCS>!}`%5Q7YO3S>JQ>DO3S>K!#b0+!#G}Y[!$;1A!#Kq'@O3!$3%/S>L!%_LK!%8C0<jO2!ss%!#q\+>MO8S>N!#HemaQ=:f3O2S>OQ=Bg03SfS>!-`k%S>Q!#9?&Tf3Q2WO2!#C|'f2O2f4O2S>R!#5@&Q1af6!~s$Tf3!%_C$!$4^$!s:+!#Vg'!t-'S!s/%!s++!#HyA@Q1ef[!#Bx$>Tf[p,1Sf\fBfap+04bO8S>U!u|$9i2l7__sat3!#fN$li2m!s7&!%wg$mi2n!s7&!%wf$ni2o!s7&!vn%oi2p!s7&!vy%pi2q!s7&!#Ix$qi2r!s7&!#J'$ri2s!s7%4!%tw$si2t!s7&!%3'$ti2u!s7&!$xn$ui2v!s7&!tx%vi2w!s7&!tx%wi2x!s7&!tx%xi2y!s7&!tx%yi2z!s7&!tx%zi2{!s7&!tx%{!s+$Mi2|2H!th%|i2}2H!sw%}i2~3H1!s?%~i303H1!s@$30i312r!tx$31i322q!s2%2i333H1!t'$33i343H1!tI$34i353H1!tg$3!sk+63H1!uD$36i372r!v'$37i382q!s2%8i393H1!uz$39i3:3H1!t:%:i3;3H1!sM%;!tr'<2H!w:$3<i3=2r!u2$3=i3>2q!s2%>i3?2H!tp%?i3@2H!to%@i3A2H!tn%!$:G$}i3B2H!tm%!$5Z$0i3C1q!s7$Ci3D2H!te%Di3E2H!td%Ei3F2H!tc%!$%#$|i3G1H!s7$GS>VO!#<N+!%>w%<gQ8cO2S>W!%i+'bQ1TQ>W!|#,O2eg03TCS>XQ<gQ<kO2eQ2bp-0g03UHS>Y!#a+&lO3S>Zg03UeS>[!#aP,g03ViS>\!sO0]O4Q!sy%>]!&>a/101eQ<meQ:kQ<qQ<uQ:kQ=!#p6$!-Ni$<n!#aT&>!%I#~<xQ<zQ<{Q!#_oO!#u=~!#u=-!&13,!#YIF`!#tqV9;Q=9!#5a3U!$[d/QO3S>!#T}$!#tQ}!s+$!#{z~!#{z~!yc~!ycj!$ZsJ!#>O2n!#>O3!yvP<!/ej&1!~2,!z,9@!z,-!su$!#{U~>!y'%!#{U~!#{U'!#774`O2S>a!#br%!#77&a!v?,O2e!#67%<o!#72'Q!#7,+pO3Q!#6}/Q!#6x+pO3S>b!#6x+b!#6x5q!#6x$t!$1w%!#V7%BO2S>!#dK$TQ5A!#qX,>d!|E~!|E~!|E5!#o&:!%i/,RO4S>e!#mx~!#mx%:9O3S>f!#ll2!#lg]9~Q9S!sq/8O8S>g!#I-MU!vG,1!#j[+5;!#V/$!#jB&>O!sD,2!#i|/S>h!#G~9!#9I+Q5AfO!~G%!#D9$!~G~S>!ul%!#9N~!#9N$=@!+vR'>jQ!#i&'5<!#i&+5A!#e/$!sN+k!#\j,>lQ=F!sA,m!#h}/>!+m'%>k!#h}0>nQ=I!s[,oQ!#hm-!s[%b!s[$!#\]->pQ=!tS-q!#h;+5A!#\\->rQ=P!sN,s!sN,>kQ5<!sN,tQ5A!s=&24Q=SQ=WQ=XQ=ZQ=[Q=]Q=^Q=_Q=`Q=aQ!#dI/cQ=eQ=fQ=hQ=iQ=kQ=lQ=mQ=nQ=oQ!#a/$!#`}%rQ=uQ=vQ=xQ=yQ=zQ={Q=|Q=}Q!#^$0Q>0Q>1Q>2Q>3Q>4Q>5Q>7Q!#[d~!#[d?!#[j+g03WFS>u!#[o0WO2S>v!s:'!%w1&>:!s+$;Q>9O3S>wQ9q!#Z{&!#\W&>A!sR3!sx&XO2S>xO3!sE'w!t''qQ>>!s8$@Q>=O3S>yO3O3S>z!#[|'!%w~=!#~#<5Q=1O4f5!#}`,5!sI4!s64uO4S>{O4!#~6,!s+5!#~p$5O2S>|!t/2!s2;!#~q'!s=-O4!#~n[!#\GV!&0p%UO2S>}!#\R3~!#BcI}!#\R'Q!#\M$>}!%zj,9O1O2S?0O3!s;'WO2S?!&:{-!#98Y>EQ:0!#~GE!vN:!#_%I>fQ9{Q!#^`M!st@?1!w,0!#<&Z!%zm88O6S?2Q!#_7/>M!%zC&!#^PShi3H4__x5pB013H!#^d>!s%%=sQ!#^X'?!%z4'!#o7'f5O2f3!#9=+Q1aQ:2f6O2Q!#_--!%r+$!#_-+3O!sJ$!s\,!s}$5Q1cO3Q1af:!#I'%5!#_855!#_82!s+>!#_A6hpB1!uq$!#_M2>TfGf[fF!#_G%L!#_I%2=!#_N$!&uV$!#>j$l!s+$m!s+$n!s+$o!s+$!+z,$q!s+$!+u>$s!s+$!+z6$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#]K%!s+$|!s+$}!s+$~pB213!#[+$!#Yw$!#Z1$!#ZC$!#Zf$5!sJ-!#[2$!#[D$!#[V$!#\$$:!s+$;!sz-!uN$3=!s+$>!s+$?!s+$@!s+$!#[t%!s2$!#[n%!s2$C!s+$D!s+$E!s+$!#[W%!s2$GS?4!#KA8pO2S?5!#[R0?5!#[R/!#KA&r!#KA6sO3S?6!#KD;!sE$7!#KD'?7!#KD5te!$IY'g03X2S?8!ss/!$El$!sv$O2S?9Q<lQ2dQ?9Q<p!s/'sQ2fQ?9O1O3S?:O3O3S?;O4S?<eQ?<Q89Q6nQ6nQ;aQ24O2S?=Q5ZO2S?>Q?>Q6nQ!s7$p-0f0!sM+p-0f1g03Y;S??!&vD%6qQ1=Q5ZQ!%w/'!$C[$c!$C[P7k!$CI/`!$CI/?@!$CI7f1O2!%l|$f!%k&$3I1si3J1kn200112i00012113I13Ji3K1a!s?%3K!s?&2i12kpB013KS?AQ6q!ul%Q6q!ug%!$D:$O!#sr+4S?B!w$$>!sS7`Q2WO4Q4ZO4S?C!sN=p!s{4D!s{?5;O4Q4VO4S?E!xD$>O1S?FO3S?GO3S?HO3S?Ig03Z@S?J!w^&1T!#}`&1^O2S?K!&UA$?LQ1TQ3:Q1SQ3:Q3DQ!,/S+?M!sR&NQ?KO2!s@/OQ2^!&q@'3U!u1+1S?Pg03[KS?Q!%lC%?PO2S?R!$EG~gQ<!$+_%?SQ<1!$EG/<|!$'Q/!#8f&T!$E5+!$E`'?U!~Z'!s>'!$E57m!sV+V!s|3W!$_T}!#T42!#C4%!%|>H6dQ7WQ6d!#>/&!#<q9!ua$!,-C,!x\$!&f'~!&f'%?!sq%!#Q%~B212MS?Y!$/-&!{@%Z!#Q,'!$-s,1^!{V%!,N}%!sP%[!#Q/,?\!$-s&!sB%]!#Q0/?[!#Q0$?[!#Q00?^!$-p&!s\%_!#Q1/!s\%b!s\$!#Q1-?`!$-h&!s\%a!#Pb+?K!#Q2-?b!$-h&!sO%c!sO-[!$-h/?dQ?K!s>%Q24Q=AQ=EQ=GQ=HQ=JQ=LQ=NQ=OQ=QQ!$;C4!~r+e!#T_+?M!vW-N!#T_$!sN+f!vV/gQ=F!sA,h!vU1f!vU&f!vU2iQ=I!s[,j!vT1f!vT&f!vT2kQ=!tS-l!v&-N!vS0mQ=P!sN,n!sN-fQ?M!sN,oQ?N!s=&!$>D,60!~j+pQ!$>-061!$>-6!s<$7!$>-0!s:+S?q!vK/r!$>-'!sH-s!$>-762!sG+t!vd&t!t5&!st'u!$>-'!sS-vQ!$={-!st+3!sG+w!v}&w!v}2x!$>5'!sS-y!$>5464O!$>54?z!$>5'!sF+S?{!sd,!tW+5!sd+!s5'!sk,|!t3,!sM'S?}Q24Q:7Q!#Xy~!#Xy4fUQ>6O1S?~!$6,+!$c\$fP!{3&S@0f]!sL%@!'JS+fX!sL%X!sL+2!#Ym~!#YmC!#Yy2Q!#Yt'!#Y'16jO2S@3!#Y'+!#Z0,!#Z&+=!#C,'!#Y|4!sn%8IO2S@4!sc-z!$6S,O2S@5!$8?9ZO2S@6!s:1YO2!t5'x!u-4pO3S@7Q!$7\&!$7^3O3S@8!#ZcC!#Y^-6O2f9!#YC,!s2;2!sh<8!sh4>|!sc1!#[5E7!tU@!sV59!sV24!t<0!$[@0@9!#[NZ!#ZUI!&RI%NO2S@:!#Z`?NO1!#vV$!$:t$aO2S@;!#Z],S@<!#Wnp;O6!u2G4xO2S@=Q6cQ!$\F'O7S@>!#[X~24!%MJ%!vM%@:!$:0$6dO3!vc3=5Q9xO3Q@=!vK0?!vKZ!#qeE?0!#E='!#\s?0!vR4@!vR~!vR$!vL+_!vG8!z+&!33k%2S@AO3Q?0O3S@B!#a^b!vWF!tM&:O2S@C!vb'!z\:<O6!#bS~`!vG'!vB+JQ@C!#d\M!t#A;!#b^9!vYV=7!#xq+@A!$cd$@D!z@H!s[&D!|F%!sl+=7!#yh&!|q%xQ7Y!|k&!&8n/O8O8S@E!#c`\!#cX$i3L4__x6!s4$Li3M4__x7!s4$Mi3N4__x!sh$3Ni3O4__x9!s4$O!#d8D!s%/!#d8'4!#d8+9!&{o$!#B2'@F!#cP%ef8!#?x'G!#dE+3:Q1Tf6!#ch$!#P-'!#dR+5O2f:!sv/H!#@x+9!#@x$9!s~+I!#eE/8!$EM16O2f;O2S@J!#e~-!sq%:O2f?!#f,,f:!s^,7O2f<!#e}3;!#e}&!#`M$f8!#XK$@KQ1Tf9!s3&L!#`l'@L!uT1!sN$Q3:f:!$T'$!sB'!s$%!t8%!s+/S@M!s;5!s+2!#ffA3L!s+$M!s+$!sP$3O!#f~11ef!#zz$!v5&]O2fIf]fdfkfHp,1Sf^feflfNfDfcfCfjfBfqp+02NOCS@N!zY$!#gB~!#gBEi3P3H!#eu%Pi3Q3H2!#g8$Qi3R2r!#gJ$Ri3S2q!s2%Si3T3H2!#gE$Ti3U3H!|s%3Ui3V3H!}-%3V!sk'W3H2!s`%Wi3X2r!#hJ$Xi3Y2q!s2%Yi3Z3H2!s3%Zi3[3H2!#hv$[i3\3H2!#i1$\!tr']3H1!#hf$]!s+$!#iP~!#iPj@OO:Q!#exC^!%&UY[!#N<&@P!#f2/[!#f2/@Q!#f27S@R!&|98O2S@SeQ!s&'89Q?>Q?AQ?CQ?HQ!#c]&!tu$3C!'d,%7|g03\fS@T!'oE&|O2S@U!#bZ}?SQ?TQ?UQ!#a2~!#a2f>}!#a2M2U!#a,~!#a,'@!s}%!$EX~!$EX~!xn~!xn3!&n>V!'3eC!#@r$`Q>}!#A4%!&m[Q9!$@H&9b!-+z$!&mO~!&mO;@!sw%!$E-~!$E-$!#6A?@R!$E:$@X!'/Z-O2S@YeQ!s&'!#4s+DQ?G!#4s'Q?LQ?OQ5B!#p`'?PQ?QQ?RQ?YQ?ZQ?\Q?]Q?^Q?_Q?`Q?aQ?bQ?cQ!#fG1>jQ>lQ>mQ>nQ>oQ>pQ>qQ>rQ>sQ!$9#1?eQ?gQ?hQ?iQ?jQ?kQ?lQ?mQ?nQ!#cp1?pQ?rQ?sQ?uQ?vQ?xQ?yQ?zQ?{Q?|Q!#_V~!#_V=Q?~Q@0Q@1Q!#^n~!#^nV!#]E'!#^w'@3!#]%2@7!#^X'!$9T>@4!#_D'!sj+!#^/'><Q!$9D$!#^l/!#]c-!#3/'!#ZaD!#Y/D!#WsD!#VND!#U3~!#U30:9!#U3$!#Tb6!#Nmd!#Ne$!#N]$!#NU$!#NMV@FQ@GQ@HQ!#Lv35;O2Q!#Le,!#Jj~!#Jj$Q!#J'~!#J'L!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sJ-W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sz-!#H}~!#H}qZ!#9bDp!#GY9[eQ!s&'!#9d+EQ?F!#GY3!'#P$:DQ!#GT':DO2S@\!#GT~!#GT~!#GTn!'[3%|O2S@]!$%kN|!#G_~!#G_+!#@:$!#G_~!#G_~!#G_~!#G_e!'61B!#9_$::Q@]!#G_X:=!#G_%:<!yH$!#G_~!#G_=!xe%!#G_~!#G_B@X!&rR-O2S@`eQ!s&':d!#4n$!&qu+g03^@S@a!ss&@R!$;+%?BQ?IO3S@bO3S@ceQ@cQ5\Q6X!$:y$@dQ@bO2Q1IQ@dg03_FS@eQ1rg03`MS@fQ8]Q6gQ2dQ2bQ2i!s/&!s80fQ2!&XQ'S@!s@$1?Q;aO1Q84Q;a!'S[,@h!sD6jO2S@i!s?/!sM8sO2S@jQ2f!s?'O1S@k!#Cl&S@lg03a`S@mQ2=Q;cQ<]Q3V!{K$!#ZRQ\!#ZR'n!#ZR/\!#ZR0o!#E9'2Q?;O5O7Q!w&%pdQ@pg03blS@qp,2fxQ1rQ!vi%@gQ@l!tl&?;p+05`!tnT]!tn+r!tn0]!tn1s!v9,tQ8@!#\C$Q!1l/&5^Q2?g03d7S@uQ8aQ2CO1S@vQ2d!w4$H!-A|%!s4%aQ2RO1S@w!s7&;]!sN,4UO1S@x!s7-VO1S@y!s7-WO1S@z!s7-XO1S@{!ss'T!s@'GQ8c!&eZ$@|!sC'W!sC'`!t[,1c!ti'g03e@S@}Q8s!y_$!sJ7Q8HQ8MO1S@~!s7-NO1SA0!s7-OO1SA!sY/PO1SA!sx';^!s/'S!s/'U!s/'R!s/'X!sd'o!s8'V!s8'b!s8'Y!s8'!uF';Z!s/'[!s/'\!tT-^!xD%!{W$3!s$;SA!sA<!s$1SA4Q2fg03fHSA5!#AW$8rO1SA6Q!%j'$!%k&'!%jq'!%j`'!%jO'<[Q!%jX12{Q;r!&dU$!s=0!#Tb%!sB730!s=84U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=86j!s=88I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9!w{98!w{98!w{98!w{98!w{98!w{98[!s=9\!s=9]!s=9^!s=%!%r[-!s$YSA7!s3,!t5$hQ<k!s/'o!s/'rQ2fQ<hO1O3SA8!sR%f!$Vv%<hO2O1SA9!sJ'Q!$W9$?>Q;aO2SA:Q6q!s4%Q?EQ8s!uF%!s=0D!#<r'4SA;!sE4CQ8j!s\6B!s\,Q2fQA!'0a%SA<!uF$9SA=Q:i!#?W%5\Q6ng03gNSA>Q6X!'18$2SA?Q6qQ!s9,Q!s[$O4SA@!#?]$A?g03hWSAA!#;m+6g!#;p%!#=d4@t!#<^%SABQ!'2G&8QA@O3dQ6hg03iXSACQ1!'5/$16f!+b$&IQ16f2O1f1f0O!+S<'3j6SADf3f2O2Q!s/$!'m`$AE!#{l-QAD!1kM$!s/%0O2!sh%16f3O1!sA$!#}o&AFQAE!sB&4O1!t$$!sB&g03j`!4?o%3f0n20!$\{&12!s-%0i3^2b2pB013^i3_2b1!s2$_pB012kSAGQ!uR4AFpB113^!s+$_pB1!sO$Hf0Q1<Q2>Q1RQ2=O1SAI!'D^&=!w@%!uM$!sK%!uO$Q1<QAIO2O3dO!#UP$GSAJf6f5f4f3f2Q7iQ@dQ@b!s+$!#E@&!#uw$a!$\qQjQ!#@I-^!#@I/AK!|@+!#ue/ALf0O3i3`1l!v3$`f1Q@e!yL6ABO7f0O6ON!+VO-g03kDSAMQALg03lISANQA!v7$O!y#%aQ2!y=$2bQ!4,4$3mMSAPg03nUQ;cg03o]O2SAQQAO!#b1$iO3SAR!x[$!+U%,!2Es%SA!%Hi+120!tP$40`SAT!$b>%_QALQA=O4!+X9:!2HG%5!2H0$SAU!+X<,!'#Q$ALg041dSAV!uA&WO2O1g042fSAXQAL!se$g043mSAY!sJ&ZO!2;D&!$''&!+V`$!+Yt/AM!xH&b!#{AY!+gD&SA[!xZ0_!xZ1\!xZ:]Q!w]0!w+5!,b&%SA^!w+2Q!w#+`QA]!w#@!,dQ%5!,d:$SA_!w#5]Q!vr%QAXQA]!s|&!v`9!+]TFc!t@&a!+]T8!s=%O4SA`Q!+]W7!49M%Aa!s?-!+]#3`O!+]#&`O!+]#Se!+]#<SAb!yH1f0!yD3d!~fRm!y20a!y21c!y2:d!y2C!/Vl%SAe!y2<bQAd!y2@!/Y;%5!/X|$SAf!y25d!y2/d!s|&!y23!v=0e!v=Q=V!v=0b!v=1!+%w9AhQAOf1!v=51J!#:|$!vC&!2Pa%SAi!vC<cQAh!vC@!2S0%5!2Rq$SAj!vC+1!vC'h!vC/h!s|&!vC1!|GGg!t8&e!|G9e!|G+k!|G,!|4Ad!|4+d!|4Ui!|4?l!|44!xo+g!xoQ8|!xo0d!xo1m!xo8QAOf3!xl86!xl-!/XA%SAn!xl<f!u&&h!#8PY!%s}'Ao!u<0e!u<1p!{,:q!z8@!/\4%5!/[u$SAr!y%+!'>8&Aq!z8/q!sS%!z83!vC57!vC-!2W'%SAs!vC<g!vC&i!xGR~!v10f!v11t!v1:u!v1@!2Zd%5!2ZM$SAv!v1+5!v1'u!v1/u!sS%!v10!}AGk!t6&i!}A9!3_@&SAw!}AKh!}A+h!}AUmf1O2SAx!}D;y!}D4!x`29!#IO$xO3SAz!xW<j!xW&l!xWQ9M!xW0i!xW1{!xW:|!xW@!/]p%5!/]Y$SA}!wJ+!'Ep&A|!xW/|!sS%!xW1!uR/k!uR&m!uRQ<0!uR0j!uR1~!uR9B0!uR@!2`$%5!2_i$SB1!uR+9!uR&B0!uR-B0!sS%!uR-!{%Go!t4&m!{%9!3]6&SB2!{%Kl!{%+l!{%T61!#9D=B3!#9D4!w~'m!w~&o!w~R!#9L0l!w~0B4!#9L9!w{=6!/^w%5!/^`$SB!vp,!'LB&!tv$60!tvQ?!#A50m!tv16!yv:7!y5/7!te%!y50!u:9!2dP%5!2d9$SB8!u:+=Q1R!#j>$B9!sH,O4SB:!'pT&SB;!s~0!sd3!ux+1!#<:Yn!#<:&B<!v20n!v21=!v2:>Q@v!v2+!u]'fQA5!zd$!v7A!,l+%6!,l+1>Q!v+$!s=&O4SB?!z~%ef0O1QB:QAGQ!#W,'DQB9!#V}&C!#V}2D!#V}'B9!#V}0B@!#7M&K!sP$CQ1PQ1Q!s2%O2dO3QB9O3SBAQ7iQ1=QB9!|g$!u@9!/`s%6!/`\$SBB!uC+@f0!s?,O4i3a1bpB013af1Q2Df0O6SBC!s~;3!s~&1!v@1?!#3T$!s=&O4SBDg0450SBE!#4OB6!2i5%6!2i58!s=&O4SBF!#4OI62!#4O&62!#4OT!2i1=SBG!#4O-f@Q:k!{r1!w,-!u5&!w-'SBH!u%,1Jf@Q2FO2SBI!'hv-BJ!sJ3HO2SBK!#Rm,BL!sI3KO2SBM!uz31!uz+1!uz,SBN!sd3OO2SBO!t//P!sI3QO2SBQQ2SO3SBR!sD3VO2SBSQ2_O3SBT!vr01JfB!#E9+6!/fd5SBUO2SB!sj$WO2SBXO2SBYO2SBZO2f0Q:kQBJQBZg045JSB[!{_$I!#3n/4!#6hQq!#3\-!vF$!#3\,!#ZB9B]g045hSB^QA4!x$$O!y{$!x%&f<Q2FO1SB_Q5\!up$!xB'2SB`O6QBJ!}k&!s?'!s2$IQ1=f0!xo-!}>%QB`Q1JfA!t6$!}F%ai3b1ApB213b!v2$LQBYQ!v,&K!#>l&]Q!tn&H!tn+!xD$f<Q2HO1SBb!tm+!$$5&BcO6QBL!tl+!#yC$!tk0!y/&!tj%SBdQBc!tm&!z[$ef0O6!th-NQBX!th'M!th4K!th,!zi0?qO2O1SBff<Q2KO1SBg!tz&BfO2SBh!,?f$!s{%BfO3SBi!u',!~X0?t!t0%!u:0!|%/3!|%+3!|%,!#5Y%T!uQ&K!w@'j!uQ-PQBW!uQ'O!uQ4O!w;5OO1SBkQ!w'%P!w'2!vh/O!t='l!t=-RQBV!t='Q!t=4Q!t=,2RO1SBmf<Q2QO1SBn!vY'mO2SBo!vY,QQBmO3SBp!#99&m!vE/2S!z@+!#:n,BmQ2S!#:n&R!#:n1Bm!#:n'2S!#:n/!uO&Q!uO'q!uO-TQBU!uO'S!uO4V!uO&2_f<Q2VO1SBr!uG&2_O2SBsO6QBT!u9&2_!u90_!|S,s!tQ&V!tQ't!tQ&2aQ2jf:f1g046lSBuf1!~q$!4p$U!4o\/Q2hQ6hf0O5O2i3c2Hr!tY$cpB0120O!'ry1i3d3Hms!tb$d!vR%i3e4__rc!s4$e!sc$di3f4Hinv!s4$f!+5<$n211100001012!#pe%!sF$Gi3g3Hf!tF%g!sSEh2HR!s2$h!sRC!#;8%!sL&0!sL-122000i3i1e!u-$ii3j5Hacc!uQ%ji3k4Hac!uK%ki3l4Hsok!s4$li3m3Hfb!s3$mi3n3Hv!s3%ni3o5Hpin!sk%oi3p4Hsc!$HE$pi3q4Hsc!$G,$qi3r4Hneg!tw$r!#s5$!%Gf,TO1O2!+Fs&!+'j,<p+05X!#WqQ!,CY&!,G5'!,CN+!#9%3vO3SBwQ!,@:&!+'=,!,??,2iQ8lQ!,?,/Bx!sE'EQ;^!,>j8ByQ!,>j71YQ4ZQ8sO4SBz!sm-]Q4c!s@$aQ4eO1SB{O4SB|Q!+,B2!,@x$487Q!,B$4B}!t90!,?}'A6O1SB~O4SC0!#zE'3SC!s'$2O3SC3O3SC4O3SC5O3SC6O3SC7O3SC8O3SC9O3SC:Q!,@+~!,@+:!+<+$!,?$1f@O3SC;Q7lQ9!2@a%SC<Q9!+P$~!+P$,SC=!uh~!uh%C;QC<Q!,3b~!,3b/C>!uH69DQ9FQ9GQ!,2;m9IQ!,1F4fBO3!%SF+9K!$|Y&Q!+{J~!+{J$!s+$!+:%/SC?!xL~!xL0!+v,~!+v,RQ!+v$Z!+un'!#6p'!+uc+!#6p2C@!+ueNC@Q!+ue-CAO!+=c8Bv!+ue/BwQ8fQC9!+ue/Bv!$I0,CBQCBO3eSCC!sn3fO4eSCD!sq-kQC8!+uhKC@!$m4$CE!+uhDC@!+uh@Bv!+uh/BwQBxQC7!z[~!z[/!&2M~!$da3!%I/1!%}C'<!&Y7$CF!%HS3!%HN+!+t3`!&2V%x!%9W3!sr9!+s#D!+rMD!+q3,95!$hq^!$hS=9<Q:3Q:4Q:6Q:!%sR>!$gx;!$gZ'!+nt~!+nt~!+nt4bQCB!~j'mO2!|}5Bx!|}1yQC6!#A+51Z!#A+$C=QC>Q!#8}~!#8}/!$^{~!$^{U!%L`@!+nt61YO2SCGO3SCH!|~&SCI!soACH!+nt`!tB%JO2SCKQ1eQCJ!$_j~!$_j;!s+$!#>#~!#>#PC@Q;^!#<v;!#<W>By!#<W35Q!#;v-BzQC4Q!+ng,!-A/0!s/+fB!+ne%!s@,!+nd&!sI+!+nc'!|p~!|p~!|p-:AQ:Bf0!-D-+!z0~!z0~!z04Q5M!,t#,~O2Q:H!s7/!+lf/!us+2SCLQ1e!s`1SC!-<I%!sB2!+l`-2UO2SCNO2SCOO2SCPO2Q:PQCLQCM!s+$PQ:Q!s/$L!+lS%CLO!+lS@:R!zZ5!#_2&!t~+Q7~QCOQ!+k|^!+k7':WQ7}QCN!+k+_!+jS':YQ7|!s/$!+jCL:[!}H$UQ:Y!+i{$SCQO<O6!|t~!|tS!+jG$!xX%R!+jJ+CNO!w{$1cQCO!%m{'C!$Ka%SCT!+jM/CN!,]]3CU!+jP/!sk,pB1!sF$V!~?,CS!~?$GQ7tQ6BQ:^!~E$!+j$2Q:_Q5wQ:`!#FY'!#F\A!&Cq%?!x\$\O2SCWQ9pO3Q9s!#Fd=PQ2!,<q49Qf4Q!,<;%CX!&c9Cz!%]#waQ24Q5PO2!%]/,4O2SC!+1^':0O7SCZ!%^My6c!,pJ,C!&w>G7Y!%`X%7UQCYO3!&wI2C\!'Af^?2!%]?D95Q<HO7!#ItgB!,X/5!s%&!'@k$1bQ5Pf2!&?>$SC]Q1aQ4!&?,&2Q1zQ1\f!-`\$3=O2SC^!#7/$:5!%Z'$aQ:2Q1ef4!%xx/!#JmX!s+$d!'A]$5SQ<EQ<D!#Vb$!0Q''!#>='\p+01ip+04K!+>J$!#;9$9!#9w,_!#:I,!#<%-!#;9$!#<%~!#<%b!+oe[CEQ1Y!#VYEs!#VY@Bz!#LZ0|QC3!#C=-!20G&Q4ep+02H!#C4%4eQ!#C-'4e!#C$~!#C$~!#C$5!%2j`a!v-%O2SC_Q9{QC_!%2jC!va&Q4eO3!%2h~!%2h$!s+$!#D=~!#D='4e!#D7'!s1$!#D1/!vA%`Q1e!sN'SCa!#C}%!s<'!#Ca$b!#Ca%`QC!sB$CbQ:Q!s/$`!#Ca&`!#CaD!v~$!#CU%!-@_$~QCOQ!#@~~!#@~WCRQCTQCUQ!#?g`!{+D!%sy\!{8-!#T^?_Q6c!&t>,!{g>!xa-!#9N$!{l0!#8-~!#8-~!#8-c!#TM%]O2Q!/BO$!#86@B{!#86A|!#T_0qQC2!,M`=!#]j~!#]j5!,H[~!,H[WC@!,H[>!#nA?q!#<?0}QC1Q!#mw3B}!sL0!#|~+Q!,HjY!,HM~!,HM%!wq&!,Da~!,Da-:GQ!,D+5:KQ:OQ!,<X~!,<X%!ud&!,4g~!,4gYCE!,4gDC@QB~!~pAC0O4eQ!,4b$Bw!,4b2!s$'!,2v+!s[$!,3U'C:O3O4SCceQCcQ!,4`3C@!,4`'C0!s/&!$,m+!$-D&!$-V'!$/%+!$/L&!$/^'BxQ!,4[+!s$'SCd!,4c2C@QCdO4SCeeQCeQ!,&ml!,&['!#[]'!,&P+!#zw3fQ!,&J=CfQ!,&:=CfQ!,&2=CfQ!,%w=CfQ!,%g=CfQ!,%W=Cf!,%W>Cf!,%W>Cf!,%W>CfQ!,%G=CfQ!,%7=Cf!,%7>CfQ!,%#=CfQ!,$o=CfQ!,$\=CfQ!,$T=CfQ!,$IPCgeQCgeQ;`QCf!z;%;cO3SCheQChQ:kQ!+x-$!+we$!+wB$!+vZ'!#d01;gO2SCiO2SCjQ;yO2SCkO2SClO2SCm!+v?~!+v?+!+8C$!+ug1fCO3SCnQ9OQ!+r`~!+r`~!+r`3!uE&!+m&~!+m&6CmQ!+m&~!+m&/!uY&!+g9~!+g9~!+g92!uE&!+a[~!+a[6ClQ!+a[~!+a[/!uY&!+_7~!+_7~!+_72!uE&!+YZ~!+YZ6CkQ!+YZ~!+YZ/!uY&!+Vy~!+Vy~!+Vy2!uE&!#SY$!wx~!wx/Cj!+^T%CLQCi!uY~!uY/!'OC~!'OCX!#ZQ9C[Q97!+2w1!'NzM1!4p8%!+z[&Q!-`66f0Q3I!#?n'p+04KO!'N~~B!#c0~!#c02!ye~!ye~!ye-!#ydMCWQ>9!#yYA!#y7f!#x3[?2Q!#vs`!&Wc99!&Wc/<6!#voli3s4__p4pB013s!wU<==QC]Q1af8Q!#vU,:O!#vO%!+|^/!#vM[pB113s!#vS$3G!#vVT!'6}-!~2~!~2~!~2$!+cB~!+cB;!#;`%!ue%!#>#~!#>#~!#>#3!w~%!wx~!wx+!,^b0!#R_%!#s3$!+[Uc!#SH'!+[J+!#ZW3o!+[L$Cp!$2x$Cp!+Z{9Co!+[L$Cq!sO&q!sO>hO2SCr!sO&r!+[L9Co!+[L$Cs!sO&sQ!+[L8Co!+[L$C!&|a%Ct!tI=A6O2SCu!sO&u!+[u6O2SCveQCveQ<UQC!%eN$!%oRH!%g;+r!+[q$Cw!s@3A6!+[=$Cx!%gX1SCyO2SCzeQCzQ<_Q!+[#Z!+Zm'!xL,b!xL:!+Zd$C{eQC{Q:kQ!+Z_b!+ZM'!tI,f!yo<|Q<lO4SC}Q!+Xy0C|Q!+Yf11YQ<nO3SC~!+Xy$D0O4SD1!s^A!$mN$<jO3SD2!s^&3O4SD4!s^B!$m?$hO3SD5!s^&6O4SD7!s^5<sO4SD8!+ZR$D9O2SD:O2SD;!#\b$<vQ!+Z>~!'gd%!+YT1fEO3SD<!$fm+<y!$=_'D=Q!+Ki~!+Ki-Q!'}#6C|!'}#$D>!'HS0D>!'HS3C|!'|z-Q>Z!'HE-C|Q!'|O&!s1%!'H73C}eQ:kQD1QD;Q:kQ6?Q!'|;~!'|;%D<QD=!#M9~!#M9Y!'|;P!$V;'!'|;R!xY'f1!$6@$2SD?!#MK4Q!'|=~!'|=~!'|=~!'|=7!ye%!'wU~!'wU@C|!$k3$D@!x>&!}e'@!'wU3C|QC~!'S:5D0!'wU0C|!'S7+D0O3SDA!}~+DA!}~5D1!}~%4QD:Q!'wU'1TQ1_!&s3$DB!te+1_!#3L+!~I~!~I~!~I5!~L5!'wE~!'wE'CGO3SDC!$k{2!'wE/!'vZZD?!'vK,!'v0E1_fB!'v0~!'v0,!s+$!#3>~!#3>$=@!1c}'DD!'HL+1!3a_$zQ1^Q1_!'E-%!sN'E!%C~+SDFQ=F!sA,!+`+0DE!#FZ$DE!'HL0DHQ=I!s[,I!'HL/!s[%b!s[$!'DM-DJQ=!tS-K!'G|+1_Q!'D7,DLQ=P!sN,M!sN,DEQ1Z!sN,N!}o$!s=$2!'v,~!'v,~!'v,w!+Pz,!+PXD!+OYZ!&`PKDC!'nc:!+L:n>O!&_X/3Q1YO2Q!+Kf,!+K5NQ!+Jh&!s+$!'jC~!'jC~!'jC~!'jC/!#>+7;!}t$O!#Hk1O!#Hk6D2!#>+63!#>+=3O3SDP!#>++P!#>+54!#>+$7QD9!#>++4d!tZ%4i!#=q~!#=q~!#=q7!#I<S!,kPQTQ!,cL$7zO3SDQ!#IJV!,k7'1TQ<<!$GU$2!#IH4!,k50U!#oi~!#oi~!#oi~!#oi1!z#~!z#g!,jAI!yy+!$Z=%hO!+Fm`?!#3x%<<!sr$!~L$!z+8!,j>,!z+~!z+~!z+6!#778]O2SDR!}0&!#77&R!v=,!#77,5!#7766!#77=6O3SDS!#77+S!#7757!#77$8!#mI%>cQ!+FN~!+FN%!#RV%!yL%!~E~!~E&!'~m6C|!'~m$DT!#;S1T!#]@7!'~m,!'~_0C|Q!'~Q&!s1%!w%58e!,I+0!'~P,C|Q!'~3%!'~E&D0!s/'3!s/'6Q!'~D$O3O3SDUO4SDVeQDV!&s}&!'~2?Q!'~,{!#g%'!'}z+!#g%1f!'}|1!'}r6!'}m=DWQ!'}I'!'}&=;^!'}&2DXQ!'}&=1Y!'~#&DY!s{=]Q4c!sN+ZQ?HO3SD[O3SD\O3SD]O3SD^!'2v2!'|X,!'2v'!|Z}!&r6$!'{c1fFO3SD_Q<}Q!'wQ~!'wQ/D`Q!'F6w!'E|'!z%+!'Eq+!#n+2Da!'Es;DbeQ!s&'!|A%DWQ?CQD]!'Es;Q@TQ!'Ec~!'Ec%!wn%!'B:~!'B:-SDc!uH~!uH0!t^%!#<A~!#<A$!z2@Da!#cd%d!'>#1DeeQ!s&'!y#+DXQD\!~/3D!'>#5D`!'>#MDDQDFQDGQDHQDIQDJQDKQDLQDMQ!#Xy1!'>#~!'>#~!'>#~!'>#a!'s',!'<I~!'<I~!'<I\CG!'<I~!'<I~Tf8!#[o$!'<I~!'<I~!'<I~!'<I~!'<I~!'<IR!#8%C!%MU7O2SDfeQ!s&'!#8'+YQD[!#>+3!%M/$!#>+'!#;e~!#;e/!%VF~!%VFU!%UXB!#3Y$CH!'V|[C!2QB$TQCJ!'V|~!'V|@!s+$!#?x~!#?xBDd!%9,-O2SDgeQ!s&'!zh,Z!'dc-Q3sQ3q!%8Y%7|g048i!zi~!zi~!zii!zfAYQ!%E1$9ZO3SDhQ7WQ!#dE'!{IGDQ!{I,!s7%hQ!/vx,!%^9KQ3:f0!/w_$DiQ!'t>$0Q4_!%,g%SDj!#Vm+j!{x%1TQDi!/u$%!|$/2sp!|%~!|%~!|%P!#7x%!%1$1O2SDkeQ!s&'!#Ny+!'_yJD`Q!'N_BDa!'N_;DleQ!s&'!tJ,!'N_C!'NT~!'NT%!#M{%!w6%!#jD~!#jD~!uE4!tO%!#7H~!#7HE!'Fb0DmeQ!s&'!'Fb$DW!%'u2!'$I+Da!#]C&BQD^O3SDnO3SDoeQDoQ5\Q@dQDnO!'F[%!'#Q+2!0M<&A6O1SDpO1O1SDq!'Ff5!s/56gQ!'Fo/O3SDrQ!'F:;!'FV>@jQ!'Fd3B{!'@R$!'G0>B~O2Q!'Fx+!tT's!'0;+Cy!'FyP!'Fg'!#[=+!'F\+3O2QDUO5O7Q!v}%tdQDtQ!'FY0DqQDrQDs!tL&DUp!'FYN!'FG'!tN,s!uQ/u!'F>9Q@uQ!'F19!'F%4!'Ey'!'Eq'!'Ei'!'Ea4!'EV>GQ8sg04:CQ4c!&$]$!'DS&@}QB~!'E^<!'EV'!'EN'!'EF'!'E>'8GQ;^Q;TO2Q!'CZKDvQ!&[R%QDpQ!$RyL!$Rh'CxQ!':F-!':H4C~!s/&D2!s/'5Q!':G$!sU$!':;0!':01B~!'9R'!'9r4DZQB{!'9r4DY!':g7DX!':1,!'9}%!s$%9SDwQCd!~w&5\Q!'9n3!sF$O4SDx!~p%A?Q!'9i'!~[%!{$%!|T5Du!{i&SDyQ!'9i+Dx!'9i$Q!'5z5Dn!'5zm!{|+!'5o+!#ec3z!%W>&!'5l0!uO/Dy!'5l6QAMQDzQANQDwO1SD{!'5b7QAPQAQQD{!{T%iO3SD|Q!'573!&iP+_QDzQDw!&bt1!'4p5DzQAV!tJ&}O2!&ci$Dz!sj%AY!s@&~!'4a~!'4O'!w/,\!w/;E0Q!vA0D|Q!'4/?E0!u|6!'3m4E0Q!ut,E0!sb%!ul:!uj1!'3-:!0iT6`O!&^u&3Q!'2%|!vd,c!vd<1!vd5!'1a>E1!vd6!'1G4E1!vd/1!sb%!vd4!u[0!'1GZ!u[,!&=P;E2QD{!'1>,D|Q!'0y?E2!u[6!'0_4E2!u[/2!sb%!u[2!y91k!y9Nd!y9/!'/-u!vV,m!vV:QD{!'-},D|Q!'-`t!'-N'!t\,p!x4<3!w\6!'-'4E3!w\/3!tk%!w\3!uI,!',f|!uI,t!uI<4!uI6!',C4E4!uI/4!tk%!uI0!y}1w!y}Nh!y}/!''g7D|Q!''S}!vD,{!vD<5!vD6!''04E5!vD/5!tk%!vD11!''0m!u/,~!u/<6!u/5!'&e5E6!u//6!tk%!u/-!xK0!'%~-!xKDl!xK-!'%4~!tH+!'%%+!#3R3!v#4!'$ir!tS,6!wW<7!w0/!'$`%!w0/!'#cy!'#Q'!tr,=!tr<8!'#H,E8p!'#H8!&~a3B@QBAQBCQBDQ!&{\-!&zu-!yFC62!yF%SE9!yI%!&z-5!&y^$!&y@-!&y6%!sv71!z>,SE:QBYO2SE;!&vx,E;Q!&vso!v~,!#Df<<QB^QDv!&ve4QB_Q!&vM&BapB!&mg&!u0$!&ud2!sm,!&ud-!u{-5MQ?q!-5w&1SE=Q!&uv'E=O2!&pD+KQE=O3!&qt,!sk2t!-/%&E>!&v:4!w<73!w<,pB013ag04;KQ24!t/'RQE>QE!'+t&1=!#y_%1R!$PO~!0}B-6AO!'0S%E?!-79%bQ1cQE?!0}?96C!sW+@!,4X5!$7p'6B!sN$f]!&_z-E@!sT'!&Uo~!&Uo4!z}$!%;V$CF!&5s@9Q!&5n'>{!-Pq+!&67/5!+v5$!,Q8R!%:T9y!,NNG!#mP?@AQ!0Ic-!$'dC!%xM[@!/@q&!&4M0!&6'H@A!+ok-7YQ9x!0f&/!$+5^!$'u@!&Wk'!$`T+f4O2!s/%5!'-&/!$'SM2!-Nl;S!|2+A!$[S$EAp,1S!~w,SO1!#3Z$EA!}+%!#3B&fvfwp+04iO!#p1$!#q#~!#q#~!#q#+8Q!'+hG!#7l+!'+h&BfQBgQBhO6QBiQ!'&~C!sg,!'&~1Q!'&w,!'&UC!sl,!'&U&BmQBnQBoO6QBpQ!'$mC!sg,!'$m+QBrQ!'$[&!'$'4Q!'#~$h!'#<-!{?$!'#69!sf$!'#/%!s+$!'##%!s+$f!&}vF!&~pD!s+$!&~jc!tl$!~,$3!x+%!&~L%!s+$m!s+$n!s+$o!s+$p!s+$qi3t4Hpos!t2$tf0O1n200213a!t,%2!t6$!s'$i3u2b!t5%u!s+$!7'~F5!6fH%5!6fH85!6fHI5!6fH>5!6fHP5!6fHKei3v5RD15!$5N$vi3w3Hw!~&$3wi3x5Hw3!$7z$3xi3y4Hle!w%%yi3z4Hbsu!vu$zi3{4Hw3!z#%{!x17!xW/i3|3Hsx!s3$|!sS?213Ki3}4C!3TK%3}i3~3C!0r7$3~i404C!u2&40i412Q!tP$41i423Q3!t=$42!z6+0!t]:433Q29!sS$3!'-{C443Q!#99$44!sSE52Q7!sR$5!sRE63Q2!sS%6!sSE73Q26!sS$7!sSE83Q25!sS$8!sSE93Q24!sS$9!sSE:3Q23!sS$:!xdD4;3Q2!wg%;!sSE<3Q21!sS$<!sSE=3Q2!x\%=!u&E>3Q1!x\%>!t$E?2Q!sR%?!t#E@2Q!y/%@!{;BGi4A3A01!zw$Ai4B3Wao!s3$Bi4C4Wlbs!s4$Ci4D3Ww!s3%Di4E3US8!s3$Ei4F3L4!t=%Fi4G3L5!x}%G!tvEH3L6!xP%H!sSEI3L7!w{%I!sSEJ3L8!wN%J!sSEK3L8!u7%K!wNEL3L9!uW%L!t$EM4L10!uX%M!sTEN4L14!sT%N!sTEO4L13!tX%O!sTEP4L15!v]%P!sTEQ4L!#Eu%4Q!sTER4L16!w4%R!sTES3L1!u,%S!w4ET2L!tU%T!sREU3L!#36%U!sSEV3L4!u%%V!u%EW3L!#9I$4W!sSEX4L11!sT%X!tV?!}5%Y2G!sR%Yi4Z2G!#3o$Z!s^+0!s^8Ki4[3_H!s_%[i4\3SST!s3$\!upE]3SPB!sS$]!sSE^3_H!tb%^!sSE_3_H!vr%_!sSE`2_H!sR$`!sREa3SSS!sS$a!sSEb3RTC!sS$b!wEC!#B4E2!4sE%2!4sE82!4sEI2U!#B4=2!4sEP2!4sEKe!y7'c2A!}%%c!yp?!v^%d2A!#=9$d!sRC!y-2!sL?!y#D!xyKe2A!zN%e!sREf2A!zM%f!xwg;!xw&9!xw99!xwJ8!xw?8!xwQ=!#H,L4g3HHIpB214gi4h3Hfl!s3$hi4i3HKF!s3$ii4j3HIN!vS$ji4k4HOU!#3_$k!yOEl5Hstrm!sU$l!wdEm3H!#46%m!sSEn3HHD!sS$n!sSEo3HPV!sS$o!sSEp2HW!sR$p!sREq2H!#45$q!sREr3Hsp!sS$r!z<Ci4s2H!#4a$si4t4HGR!vd%ti4u2MF!s2$u!tAEv3_H!~E%v!sSEw3_H!~F%w!sSEx3_H!#<I$x!sSC!y>Ey3_H!#Hy$y!sSC!sL$[!syEz2Zs!sR$z!sxH!#:jC!sL$!#4be2!sL'yi4{2MP!s2$!#QMD4|2M!z#%|!tRH[!sLH!ul~!ul1!u:%}3Hsc!sS$}!sS'1!{g<~4El!1yg$4~i503Eh!s3$50!xjD513Ew!sS%1!sS=i523HS!z4$52i533HRZ!s3$3!t/E42HB!sR$!#Sm+!#Bu8Gi553H!u=%55i564Hstr!s4$6i573P18!s3$7i583HR!vh$58i594HSPL!s4$9i5:3HA!~Q$5:i5;3HDI!s3$;i5<1X!s1$<pB012ji5=2m1!s8$=i5>4reg!tI%>o").
Qed.

(** * f + 0x6e0 (_tr_flush_block's return): block_start := strstart; strm = s->strm, strm->state (= S); to the inline
    flush_pending's _tr_flush_bits call (ret f + 0x734) *)
Lemma fbr_blkR : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 2 = zw SP -> getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880)
  -> getr regs 20 = zw ((S + 172) / 2 ^ 3 + 2147450880) -> getr regs 27 = zw S -> getr regs 23 = zw (S + 172) ->
  0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0x6e0)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_bits) : word) M s6a_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 256 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ getr R 10 = zw S /\ getr R 26 = zw S /\ getr R 9 = zw strm /\ getr R 8 = zw 2147450880
    /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880)
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_rle + 0x734)) : word)
    /\ (forall r : reg, reg_in r [1; 8; 9; 10; 11; 12; 19; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_8 ()) [] "#8P&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Eg0089S1Ff2f1f0O<g009PS1G!s]:Q1EQ1Ff2O8g00:dS1H!sO%5flush!sI$f3O4g00=JS1I!u;%=dS1Jf6g00>eS1KQ!vE$?HS1L!v3/Mg00?fS1Ng00@BS1OQ15Q1MO2dO3O2g00@eS1Pg01>cS1Q!t\&L!vx'!v]$RO1S1SO1S1TO2S1UO1S1VO3Q!tW$Q1Jf7Q!tM$!s^$!wF$WQ1NQ!t9&W!t9&Q1Pg00BFS1Xg00AiS1YQ1Xp,1S!t>-2Q11!s%$!x:$ZO1S1[O1!s$%S1\O2S1]g00BcS1^Q1M!s`$1!ub+_O2S1`O2S1a!sz1!s%G1!s%O!t?&bO1S1cO1S1dO1S1e!ty'!s$/S1f!s=7!sE,g!s,%hO2S1iO1S1j!vz/8!vz-!tw%!{y$kO1S1lO1S1m!w2-m!w2,Q1XQ!w$7!u6%k!tO/nO2S1oQ!vX%pQ!tX%qO1S1r!tX/9!tX-!sl%2!v&/sO1S1tO1S1uO1S1v!te-v!te,p,1SO1!s}/:!s}4!uW$wO1S1xO1S1y!sp-y!uW/oO1S1zO3g00C@S1{g00C[S1|g00D7S1}g00DUS1~f8O1!{Q$F1S20Q!s7%Q!yW,dO1S21O2S22O2O2f8Q!~JH!}k&;f:f9O<Q!tN$HIS23g00IJS24!zB71!s+11!z942Q!vh$25O1S26!y@027!s,%8O!yZ329!t::1Q!sT7:!th=!s/$!t7%!s^5;g00J^!v,=O6S2<!vR1g00KoS2=g00LLS2>!sV$O1!tO$7O1S2?O2S2@f;f:O;!vb%MkS2A!wFM<f;g00O<S2Bf:O1g00PVS2C!s2&QnS2D!s2&SFS2Ef:O1O?Q1{Q1Ig00T^S2Fg00U<S2Gf:O1Q2G!tr&O3!sL%Q!sG$VVS2H!sG%H!sG-IQ2FQ2>!s?%!uT'O3O!y`$g00X3S2IQ1>Q1>Q2IQ1B!s%${g00XMS2JQ24p,3RNGg00YUS2Kp,2fxf@!{z$<!}m1!yH/!~&/!y]/[!wo%L!w|/M!x97NQ1NO3S2Of>g00ZVS2PO5Q!tN'1!tN71!t?71!tc4wO1S2Q!t4%R!tI5!tS/S!tS&Tf0Q2PO5S2UO4!w;$!}6N?f0g04;hS2Vf=Q1~f=O1O2!}G$Q!#<_B0O8S2WQ1{!xR$261S2X!s1$1gQS2YQ24fA!#=Y%5Q1|Q1Uf3O2S2Z!s3$Xf4g01AaS2[f3O1O2!t%$O2S2\Q!sc%6f5f4f3O5!#?=$!#?C%2]!s/%i201vpB1120i211w!s1$1i221a!s1$2!z>&!#5~$1!#5~,kO1!vY&^!#6T/S2_!sZ<2Q1tO1S2`!sb+a!sb2b!sb<ZO1S2c!s]&d!#=b%15hS2ep,1p!x<%fO3S2g!sj9W!sb&h!#7a%hO1S2iO3S2j!tC<[!tw+k!#:p,!#:m$`O2S2l!#:I$2mO1S2nO3S2o!ss<3!ss+pO2!{D42!|f3!|C9q!si&rO3S2sQ16Q15O1S2t!#3R$^HS2ug00^hS2vf0g00_oS2wQ2tQ2pQ!s/&h!s/'d!s/'^!s/&!t{,w!t{&!s?325!s?12k!s/'ag00`OS2xQ2tO1O3!s$1S2yO2g00`oS2zO3S2!vC-3f1O2S2|Q1JfBf1O2O3!z\'31r!zF$!#4|%!s$1i241MpB0124O2i251R!s3$5O2f0Q23Q24Q29Q2:Q2;Q!#8c2Q2@f=f<O;!}0$!#8:M?f>Q2Bf=O1Q2C!s,%D!s,%E!~U$?!#7X'Q2G!s?%!#7t5Q2H!sB%!#7o6=!#7o6!tvS@f?Q2Bf>!tv%!s,$D!s,%Ef>!tv4>!tv>>!tv;>!tv5Q!#9`6Q!#9[,!#8-'DQ2OfBQ!#8B$!#6rUCf0Q2VfAQ1~fA!#6m+!#6I&Q2X!s+$YQ24fE!#6?'!#5N&!#5I$!#5D$!#5?+!#4i$!#43$!#3M$!~z%!~3%2s!{N$!zw'!zn%F!zz%}!zq'!zl=!zg'!zb/!x>NBfAQ2Bf@!x>%!s,$D!s,%Ef@!x>4A!x>>A!x>;A!x>6!s{/B!s{>B!s{;B!s{3!y9MHQ2OfF!y9]G!y9%EQ1~fE!y9BI!y9}J!#5%-!y6P!w@+D!w@>E!w@;E!w@4!s]/F!s];F!s]1!wuMLQ2OfJ!wu]K!wu%IQ1~fI!wuBM!wu}N!wucHfH!vz;I!vz1g00aO!#:ECKfJf=!#OD&bTS2~!sY/fK!sR'fJO8!sK%c_S30Q24!sB%fJ!wR$g00diS31fJO1!s5%f@S32!sM'p!sM,gIS33!tY+fK!z/$g00hPS3!sz&g00iTS35!zJ%34fKg00j\S36!#Bk$Q2@O3!#[j$kiS37!w$$A!sw&0O1g00lBS38Q1@O1S39O3O1S3:Q!sP'fMf1O1Q!s?%!#>K&61x!wV$6!wP1!x8$!v21L!v2+K!v2$Q!v,%!s=$fK!zY%31fK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!|nMQQ2OfO!|n]P!|n%NQ1~fN!|nBR!|n}S!|n\!xS2N!xS+M!xS/O!xS$N!xS+N!xS/O!sV$N!xS5O!xB+O!xS3O!xSAQ!xSG!tl+P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!z?MUQ2OfS!z?]T!z?%RQ1~fR!z?BV!z?}W!z?\!x1%R!x1$Q!x1+R!x1/!zO%R!x15S!wx+S!x13S!x1AU!x1E!tW%S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!y`MYQ2OfW!y`]X!y`%VQ1~fV!y`BZ!y`}[!y`]1fU!wt/W!wt$V!wt5W!wc+W!wt3W!wtAY!wtC!tK+X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!y?M]Q2Of[!y?]\!y?%ZQ1~fZ!y?B^!y?}_!y?]!wh$Z!wh$Y!wh5[!wW+[!wh3[!whA]!whA!t62\!s}+\!t63\!t6A^!t6>!xvMaQ2Of_!xv]`!xv%^Q1~f^!xvBb!xv}c!xv]!wS-^!wB+_!wS3_!wSAa!wS?!sh%`!sy3`!syAb!sy<!xLMeQ2Ofc!xL]d!xL%bQ1~fb!xLBf!xL}g!xL]4fb!w>3c!w>Ae!w>=!sf%d!sfAf!sf:!w|MiQ2Ofg!w|]h!w|%fQ1~ff!w|Bj!w|}k!w|_f!w'Ai!w':fV!#a2OifhQ2BfgO1Q2C!s,%D!s,%Efg!#a2%g00ldS3;Q24fig00mgS3<!ti&!#n<%g00noS3=g00oNS3>!s8$omS3?!w/$Bfh!$$3$11?S3@!s:/O7!yk$!t''12QS3A!t''MQ3=!s%$>O1O1S3BQ!sw&C!sc%Q!sr&C!sr93WS3C!sr-!se+D!se1D!se-g014]S3D!sj$Q!#r`&!v[&1SQ2E!sS$6!sQ%6nS3E!sQ$!sH$!sD'4!sD%87S3F!sA23!sA%9SS3G!wmMjfi!sg'<g01:hS3!#[K$!vf&!uy&!uA&!sQ'5!y|/!}4MnQ2Ofl!}4]m!}4%kQ1~fk!}4Bo!}4}p!}4]!yX$kQ!{L3!zI'!y]'Bfj!y]/!s5&!zD/lQ!{30!z~-k!z~1k!s`6!zy:!s`0D!s`0!zt$l!zt9k!zt&Q!zo%l!zT+k!zo&Q3F!s<2!#8~$!zeNmfl!sb'<Q!z`-k!z`%!s,$!u$$!sL'!z`1!us+m!vU<l!vU1l!vU3m!vU<!s`0D!s`0!vU$m!vU9l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'!vU-!~5MrQ2Ofp!~5]q!~5%oQ1~fo!~5Bs!~5}t!~5bo!yr<n!yr1n!yr3p!yr<o!yr1o!yr3p!yr9o!yr1p!y\+o!yr-!s<1!yrTqf!sb+!yr0o!yr%!s,$!u$$!sL'!yr/!uq+q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0p!uq%!s,$!u$$!sL'5!|cUvQ2Oft!|c]u!|c%sQ1~fs!|cBw!|c}x!|cbs!y6<r!y61r!y63t!y69s!y61t!xx+s!y6-!s<1!y6Tuft!sb'!y60s!y6%!s,$D!s,%!sL%5!|#0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$D!s,%!sL%5!{CSzQ2Ofx!{C]y!{C%wQ1~fw!{CB{!{C}|!{C]!xR$w!xR9v!xR1x!x<+w!xR-!s<1!xRTyfx!sb'!xR0w!xR%!s,$D!s,%!sL%5!z_-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$D!s,%!sL%5!z7Q~Q2Of|!z7]}!z7%{Q1~f{!z7Ap+01@!z:|p+01A!z=]!x0${!wr+z!x0-|!s<+{!x0W}f|!sb'!x00{!x0%!s,$D!s,%!sL%5!ym+Ff}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$D!s,%!sL%5!yRNp+01CQ2O!w@$!yX\p+01B!y[$!y6$Q1~!s-$!yaED!ya~01E!ya]!uI$@!x#+~!x#V!v3$!vv&E!v-'!x0/!s:&Q2C!s0+D!s0+!sX+5!y^&!tGQ!sy$B!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!y[PG!y[&E!y[`F!y[+D!y[&D!y[EH!y[~01I!y[]!wyQ!w?$D!wG&C!wy$1{g01<:S3I!sG$O1Q1{!sz&!s6+Q33g01=QS3J!t1@!t#&DO1O8!w1$!si%!#i[%!x%%!$kz'EO2S3KQ!sF%!#dx/!xZ$!#t`@!z#1E!z#+E!z#+E!z#+E!z#TK!z#&I!z#`J!z#+H!z#&H!z#EL!z#~01M!z#Y!sV%f0Q!y;%G!y;2H!y;'Q!y6IG!y6'!st$H!y6/HQ!y%=J!#zcB!t`,I!t`RH!t`'!}E%!t`/I!t`>K!#v`>!za1I!za+I!za+I!za+I!zaTO!za&M!za`N!za+L!za&L!zaEP!za~01Q!zaa!xr,K!xrRK!xr'!sd$L!xr/L!xr>N!#|TB!tNKL!tN'N!tS$!tN/M!tN>O!#xi<!z@1M!z@+M!z@+M!z@+M!z@TS!z@&Q!z@`R!z@+P!z@&P!z@ET!z@~01U!#5{b!x`KN!x`'P!x7$!x`/P!x`>R!#~KA!w[%!sf=S!#~K:!yF1Q!yF+Q!yF+Q!yF+Q!yFTW!yF&U!yF`V!yF+T!yF&T!yFEX!yF~01Y!yFc!tr$S!wx>V!wxIT!wx+T!wx+T!wx+TO1O5g01?@!w7C!%1<'ra!wD/,2HH!w-%1{Q1|Q1E!sD$O2Q1|!sN&!%$1'eO1S3LO2S3MO2S3NO2S3O!sa-}p,1SO2S3P!$tH$p,!%/}2!%#b1xO1S3Q!$oI33RO2S3SQ!t5%TO2S3U!t5&20Q1}!#y#'!tt$Q1X!#y8+2=Q1M!$^g,2S3VO2!sp$O2S3W!t|/!#n_'!sm,!#np&!s[0X!s[1C!s[3C!tJ1H!tJ-Y!sm-Z!sm16!sm3!$,\,!s[,[!s[0!$u?'2S3\!s^&!s:'!w/4bO1S3]O1S3^O1S3_!vy%`O2S3a!vy&bO2S3c!t1/g01@[S3d!yP$!tl/!s8'!tA$[g01BAS3e!$zE$BaQ2E!ul'!tk$fO1S3gg01D<!sA/S3hO2S3iO2S3j!uZ+k!tL/EYS3l!tL,20!tL$!s8'!#if$g01F^!tA3mO2S3n!s{+oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3v!#6Z%OQ3v!#5KO\!#5K%Z!#5K_[!#5K'Y!#5K%Y!#5KD]!#5K~1^!#Qi\!vc$1{Q3UQ3u!vlP`!vl&^!vl`_!vl+]!vl&]!vlEa!vl~01b!vl]!vc$1{Q3WQ3t!vlPd!vl&b!vl`c!vl+a!vl&a!vlEe!vl~01f!vl]!vc$1{Q3XQ3s!vlPh!vl&f!vl`g!vl+e!vl&e!vlEi!vl~01j!vl]!vc$1{Q3ZQ3r!vlPl!vl&j!vl`k!vl+i!vl&i!vlEm!vl~01n!vl]!vc$1{Q3[Q3q!vlO20!vl&n!vl`o!vl+m!vl&m!vlD21!vl~022!vl]!vc$1{Q3cQ3p!vlP4!vl%22!vl_23!vl'21!vl%21!vlE5!vl~026!vl]!vc$1{Q3kQ3o!vlP8!vl&6!vl`7!vl+5!vl&5!vlE9!vl~02:!vl]kQ3og01H7p!#Nhc|Q1}Q1F!#Hl%FQ1EO2O2g01IK!t'i!sN'O2S3wQ1|!s6'Q1L!%R8$3xO2S3y!tC$Jc!tC]A!tC'g01L9S3zQ3K!#Q271!#P<%{O1S3|O2S3}O2S3~!tP$ML!tPU!%YP62LO1S40!#QC/41!ty,S42!#pi$NhS43!#o\'41O2S44!s-&5Q1{Q43p,1Sg01P9S46O2S47!s=%!#Qa+3VO2S48!s='!#Q1-S49!s='!#Pk&3YO2S4:!s='!#P;-S4;!s=&!#Or&g01Q=S4<O2S4=!sV$!#N}'3iO2S4>O2S4?O2S4!sf$AO2S4BO2S4CO2S4DO2S4E!sz$5Q4D!~XP@!~X&>!~XW!w2%+02?!~X+=!~X&!%L~G!sf$f0O8S4FQ!~|8A!~|~02B!~|\!w/%1{Q47Q4C!w8PD!w8&B!w8`C!w8+A!w8&!%AI,!vl;E!vl~02F!vl]!vc$1{Q48Q4B!vlPH!vl&F!vl`G!vl+E!vl&E!vlEI!vl~02!%?&\!vc%1{Q49Q4A!vlPL!vl&J!vl`K!vl+I!vl&I!vlEM!vl~02!%=y\!vc%1{Q4:Q4@!vlPP!vl&N!vl`O!vl+M!vl&M!vlEQ!vl~02R!vl]!vc$1{Q4;Q4?!vlPT!vl&R!vl`S!vl+Q!vl&Q!vlEU!vl~02V!vl]!vc$1{Q4=Q4>!vlPX!vl&V!vl`W!vl+U!vl&U!vlEY!vl~02Z!vl]=Q4>!z$%!#@AA!uq$!%HI%1RES4G!vq$O!%H4$1S\S4H!uc&!#pc$46!v}%!s=,!#E-/!sB4A!sB>!#E8,!sB4!#E=,!sB3!#n6'4<!sB%2FQ2FQ1|!#EC+f1O2S4I!#mY$f2!s5%JQ3jO2S4K!#r&$f2O2S4Lg01TiS4M!t,&]f4f3O4!w;%S4N!wD+000i274len'!wR$7i282P!s2%!v^&V5S4O!tu+!$9P'FO2S4PQ1Q!w9%O2S4!%<o$g01WES4R!w9,!uA-l!uA0SQ1|Q4JQ3nO2S4TQ!tg1!t_%!tY/XaS4U!we53!vi$U!w&5!s?1!#I&-3!#uP&mO2S4V!sK&Y!#p$-m!zc'!z]7!s$%!~0P]!~0&[!~0`\!~0+Z!~0&Z!~0E^!~0~02!%6I\!}N%Z!y;%!{r+[!}I9[!}I>[!}I>[!}I>[!}I>[!}I;4IQ4KQ4LQ!|m+`!|m1W!{+>Q!|Z+[Q4PQ!|B&Q!|=%[!|=/4SQ4TQ!ssBU!v853!s?0!{t9[!{t3!{i+\!{iS!vQ/\!x$9\!x$>\!x$>\!x$>\!x$>\!x$Ma!x$1X!x$H\!x$5\!x$6X!x$E\!x$;\!x$;\!x$<]!x$P!#4iOa!#4i%_!#4i_`!#4i'^!#4i%^!#4iDb!#4i~2!%><\!z'+^!{Z9_!{Z>_!{Z>_!{Z>_!{Z>_!{ZMd!{Z1Y!{ZH_!{Z5_!{Z6Y!{ZE_!{Z;_!{Z;_!{Z<`!{ZQ!vO/`!wg>`!wg>`!wg>`!wg>`!wgMe!wg1Z!wgH`!wg5`!wg6Z!wgE`!wg;`!wg;`!wg<a!wgN!#4AOe!#4A%c!#4A_d!#4A'b!#4A%b!#4ADf!#4A~2g!#4Adb!{A>c!{A>c!{A>c!{A>c!{AMh!{A1[!{AHc!{A5c!{A6[!{AEc!{A;c!{A;c!{A<d!{AO!vM/d!wI>d!wI>d!wI>d!wIMi!wI1\!wIHd!wI5d!wI6\!wIEd!wI;d!wI;d!wI<e!wIL!#3bOi!#3b%g!#3b_h!#3b'f!#3b%f!#3bDj!#3b~2k!#3bdf!z{>g!z{>g!z{>g!z{Ml!z{1]!z{Hg!z{5g!z{6]!z{Eg!z{;g!z{;g!z{<h!z{M!vK/h!w'>h!w'>h!w'Mm!w'1^!w'Hh!w'5h!w'6^!w'Eh!w';h!w';h!w'<i!w'J!~~Pm!~~&k!~~`l!~~+j!~~&j!~~En!~~~02o!~~ej!z]>k!z]>k!z]L30!z]1_!z]Hk!z]5k!z]6_!z]Ek!z];k!z];k!z]<l!z]K!vI/l!ve>l!veM1!ve1`!veHl!ve5l!ve6`!veEl!ve;l!ve;l!ve<m!veH!~BO31!~B&o!~B_30!~B+n!~B&n!~BD32!~B~033!~Ben!z?>o!z?M4!z?1a!z?Ho!z?5o!z?6a!z?Eo!z?;o!z?;o!z?;30!z?I!vG-30!vGM5!vG1b!vGG30!vG430!vG6b!vGD30!vG:30!vG:30!vG<1!vGF!}^P5!}^%33!}^`4!}^'32!}^%32!}^E6!}^~037!}^d32!yyM8!yy1c!yyH3!yy53!yy6c!yyE3!yy;3!yy;3!yy<4!yyFg01Z5!#45&g01[Og01[j!s8'!}a$g01]<!s83^J!s\-_OQ2wg01`eS4dg01aig01bmQ1<g01cSO2O1Q2xQ4dO1O3!vD$g01d`!sw%1g01f9!s2&!td%fIO3!uZ%!yz+4g01hSS4e!%r0&!s%/BO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kg01icS4lO5!sv-Q4lQ!sA$k3S4m!%?;&!sF+5Q4eQ4kQ!s\15!s\%Q4mO!$z,O3:!}T&8!}T`9!}T+7!}T&7!}TE;!}T~03<!}T\!to+7!w188!w1-!wA%!''=5!v3$!~/&!s_':Q1XQ1U!$M_+2`!$MJ%2S4nQ4k!$PR'5!s^<:O1S4oO2S4pQ4k!$ON&!s%P!'#}?!s$%S4q!tR>2Q1lO1S4r!u0%s!tW$!''X7!$P#/2S4t!s|>9O1S4uO2S4v!uP'bO1S4w!sZ;}O2S4x!sR$_!sJ;WO2S4y!wt$w!uHA!s%+Z!uy'z!u+'{!uW%!'&564rO1S4|!sW%!t_$~!&nc$50!&nc$51!tE:3!sL$2!t%$h!tiG1!'02$53!vo-54!wB;!s%-!$~m$S55O1S5!'#@-2S57!tHGc!sf%!'5F$59O2S5:!tF>1Q55!t4-!t6$;!t6>R!sI%<!w+=11Q2Q!su/=!w'&>!w'&?!u=F2!uv$@O1S5A!sn'B!tB$o!sd=2!tk&C!sO$]!sO=!xr$2S5D!}}$1S!sP>z!sP%E!sy$!|v?;O1S5FO2S5G!{$$~!sR=3_O1S5HO2S5I!wa8!~Y$!xl3J!sw=!vB$2S5K!st:!#4i'!sL$L!#5v-!sl/@!sF%MQ4kQ5=!%{[0!s$9!#:[O?!#:[%=!#:[_>!#:['<!#:[%<O!#:[C!%_@~03A!#:[d<Q!#9J>=Q!#97$!#873=Q!#7w$!#7R3=Q!#7?$!#6G3=Q!#7+9=Q!#6y9=Q!#6R$!#5s3=Q!#5h9=Q!#5A$!#4_3=Q!#4:$!#3h3=Q!#3X$!~z4=Q!~U:=Q!~E:=Q!~5;=Q!}}:=Q!}j:=Q!}W%!}24=Q!|z%!|Z1=Q!|JP!sw/>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP;>!xP<>!xP;>!xP;>!xP;>!xP8>!xPN!#5rO!%gQ%3A!#5r_!%gQ'3!%gQ%3@!#5rD!%gQ~03E!#5rd@!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&;A!|&<A!|&;A!|&;A!|&;A!|&8A!|&O!su/B!x5;B!x5;B!x5;B!x5;B!x5;B!x5;B!x5;B!x5;B!x5;B!x5;B!x5;B!x5<B!x5;B!x5;B!x5;B!x58B!x5L!#57O!%o,%3E!#57_!%o,'3!%o,%3D!#57D!%o,~03I!#57dD!{g;E!{g;E!{g;E!{g;E!{g;E!{g;E!{g;E!{g;E!{g;E!{g;E!{g;E!{g<E!{g;E!{g;E!{g;E!{g8E!{gM!ss/F!wr;F!wr;F!wr;F!wr;F!wr;F!wr;F!wr;F!wr;F!wr;F!wr;F!wr<F!wr;F!wr;F!wr;F!wr8F!wrJ!#4YO!%u_%3I!#4Y_!%u_'3!%u_%3H!#4YD!%u_~03M!#4YdH!{L;I!{L;I!{L;I!{L;I!{L;I!{L;I!{L;I!{L;I!{L;I!{L;I!{L<I!{L;I!{L;I!{L;I!{L8I!{LK!sq/J!wW;J!wW;J!wW;J!wW;J!wW;J!wW;J!wW;J!wW;J!wW;J!wW<J!wW;J!wW;J!wW;J!wW8J!wWH!#3{O!%zy%3M!#3{_!%zy'3!%zy%3L!#3{D!%zy~03Q!#3{dL!{1;M!{1;M!{1;M!{1;M!{1;M!{1;M!{1;M!{1;M!{1;M!{1<M!{1;M!{1;M!{1;M!{18M!{1I!so/N!w<;N!w<;N!w<;N!w<;N!w<;N!w<;N!w<;N!w<;N!w<<N!w<;N!w<;N!w<;N!w<8N!w<F!#3EO!&#~%3Q!#3E_!&#~'3!&#~%3P!#3ED!&#~~03U!#3EdP!zn;Q!zn;Q!zn;Q!zn;Q!zn;Q!zn;Q!zn;Q!zn;Q!zn<Q!zn;Q!zn;Q!zn;Q!zn8Q!znG!sm/R!vy;R!vy;R!vy;R!vy;R!vy;R!vy;R!vy;R!vy<R!vy;R!vy;R!vy;R!vy8R!vyD!~gP!&,G%3U!~g`!&,G'3!&,G%3T!~gE!&,G~03Y!~geT!zS;U!zS;U!zS;U!zS;U!zS;U!zS;U!zS;U!zS<U!zS;U!zS;U!zS;U!zS8U!zSE!sk/V!v^;V!v^;V!v^;V!v^;V!v^;V!v^;V!v^<V!v^;V!v^;V!v^;V!v^8V!v^B!~1P[!~1&Y!~1`Z!~1+X!~1&X!~1E\!~1~03]!~1eX!z8;Y!z8;Y!z8;Y!z8;Y!z8;Y!z8;Y!z8<Y!z8;Y!z8;Y!z8;Y!z88Y!z8C!si/Z!vC;Z!vC;Z!vC;Z!vC;Z!vC;Z!vC<Z!vC;Z!vC;Z!vC;Z!vC8Z!vC@!}SP_!}S&]!}S`^!}S+\!}S&\!}SE`!}S~03a!}Se\!yu;]!yu;]!yu;]!yu;]!yu;]!yu<]!yu;]!yu;]!yu;]!yu8]!yuA!sg/^!v$;^!v$;^!v$;^!v$;^!v$<^!v$;^!v$;^!v$;^!v$8^!v$>!|uPc!|u&a!|u`b!|u+`!|u&`!|uEd!|u~03e!|ue`!yZ;a!yZ;a!yZ;a!yZ;a!yZ<a!yZ;a!yZ;a!yZ;a!yZ8a!yZ?!se/b!ue;b!ue;b!ue;b!ue<b!ue;b!ue;b!ue;b!ue8b!ue<!|?Pg!|?&e!|?`f!|?+d!|?&d!|?Eh!|?~03i!|?ed!y?;e!y?;e!y?;e!y?<e!y?;e!y?;e!y?;e!y?8e!y?=!sc/f!uJ;f!uJ;f!uJ<f!uJ;f!uJ;f!uJ;f!uJ8f!uJ:!{aPk!{a&i!{a`j!{a+h!{a&h!{aEl!{a~03m!{aeh!x|;i!x|;i!x|<i!x|;i!x|;i!x|;i!x|8i!x|;!sa/j!u/;j!u/<j!u/;j!u/;j!u/;j!u/8j!u/8!{'Po!{'&m!{'`n!{'+l!{'&l!{'D40!{'~041!{'el!xa;m!xa<m!xa;m!xa;m!xa;m!xa8m!xa9!s_/n!tl<n!tl;n!tl;n!tl;n!tl8n!tl6!zMO43!zM%41!zM_42!zM'40!zM%40!zME4!zM~045!zMd40!xF;41!xF:41!xF:41!xF:41!xF741!xF7!s]/2!tP;2!tP;2!tP;2!tP82!tP4!ynP7!yn&5!yn`6!yn+4!yn&4!ynE8!yn~049!yne4!x&;5!x&;5!x&;5!x&85!x&5!s[/6!t5;6!t5;6!t586!t52!y7P;!y7&9!y7`:!y7+8!y7&8!y7E<!y7~04=!y7e8!wg;9!wg;9!wg89!wg3!sY/:!sr;:!sr8:!sr0!xYP!$r>%4!$r>_4!$r>'4!$r>%4!$r>D4!$r>~04!$r>d4<!wL;!$m`74!$m`0!sW0!$hg74!$hg-!w{P!$hG%4!$hG_4!$hG'4!$hG%4!$hGD4!$hG~04!$hGd4@!w18!$cn-g01l?!v<'g01mR!vUC!&Y_3!vb%!&\N$O!+]_%g01nfS5Np,1S!%/=$5OQ1}O3g01oF!sp&3HWF!y2%1|!$~+&SO1S5PO!+cQ-2Q1|!s5,!%,N85P!$~^&S5!%,V%!+PL$2g020U!t?;3O!+_R-2Q20!s5,!&]1%4uO2S5S!sq&1d!sq8}Q3h!se%3h!s^'oO2S5TO2S5U!sa$32S5V!v{^Q3>!+%,&g024IS5Wg0254S5X!sA-!tT%1}!uU'O2S5Yg025LS5Z!z~&5XQ2[Q20g026PS5[Q3>Q1}g0272S5\Q2F!%4[$5]!+&E'!vJ'!sD&!t%,^O<g027LS5_Q3fO1S5`!v/'gO2S5ag0281S5bQ!,6x&5c!&cd&o!xH%1}!s?&d!s4'pO2!{[+000S5eQ5bQ!%4Y'f!sN&4~O2Q!s\+50!s\3gg028b!z@-hQ!'3~%}!s7$!s_'OO2S5i!sb1jg029SS5kQ1MQ1_O2S5l!vw'MO2S5m!so'_!w8,!tl$n!si'o!s/'p!sQ'!s_$qg02:;S5rg02:WS5s!t0%f1O3pB0000i292Ha!~+$9S5tQ5qQ5rQ5d!~f-9S5uQ!tj%3LO2S5vQ!t_+3L!t_+3M!v1'S5w!s/'x!sw'!tG$3L!tG,!tA'y!sH&!sv&M!vv-!sF$z!tI&!{H%{!tI,4o!tI+5T!tI,|!s/'}!tI04o!tI5~!tI0!sk,!tI&60!ul'|O2S61!ul-|!ul,}!tI+6!s/+3!ul1|!tI464!ul1}!tI35!ul'uO2S66!ul-u!ul,S!tI,7!s/'8!ul1u!tI59!ul1S!tI3:!tI&21O2S6;!tI,2!~M,22!tI,<!s/'=!tI021!tI5>!tI0!sk,!tI'?Q5bQ!%:^&6@!tq'=!}00>!}026AQ5bQ1]!s\&B!{f']O2S6C!s_,1a!s_3Df3Q5\g02;;S6Eg02;aS6FQ!|K&O2Q5meS6GO1S6HQ6<f6Q!s3%IQ67f9!s3&JQ62f<!s3&KQ5|f?!s3&LQ5wfB!s3&MQ5oQ2xg02<BS6NO1g02<nS6OQ!s3&=NS6PQ2F!s3%lS6Q!s3'>JS6Rg02>nS6S!s;'?YS6Tg02@8S6UQ6Ug02@XS6Vg02A8S6W!,6z$AcS6X!#6a'6Yg02BFS6ZQ!s<&!#6Y'6[O4g02BmS6\O7g02CMQ!t;&Q6VO2S6]g02Cof0f2Q5\Q2ug02DaS6^O2S6_Q1I!s9%EAf0f2O2Q6^O3dg02Em!tM%f1O3O4S6`i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q5Yf0i2=7__arith!s<$=i2>8__sat174!s8$>i2?!s8'2!s8$?i2@!s8'0!s8$@i2A!s8&68!s8$Ai2B!s8'6!s8$Bi2C!s8'!t$%Ci2D!s8'1!s8$Di2E!s8'!t:%Ei2F!s8'3!s8$F!sb'G!s>'5!s8$G!t4'H!s>'7!s8$H!t^'I!s>'9!s8$I!u0'J!uB'!tR%J!uZ'K!s>'!tF%K!s+$>i2L!s>'!tF%Li2M!s8'!u`%Mi2N!s8'!tR%Ni2O4cstr!s4$OO4Q5WQ5X!+@L+=Q4kO1S6a!~f&!#@a&cO2S6bQ!#>03Q5[!#=j4^Q6aQ2c!#=s%!sb%cO<Q5`Q5aQ5cQ5eQ5fQ5gQ5hQ5jQ5lQ5pQ5tQ5uQ5vQ5xQ5yQ5zQ5{Q5}Q5~Q60Q61Q63Q64Q65Q66Q68Q69Q6:Q6;Q6=Q6>Q6?Q6@Q6AQ6BQ6DQ!~,$Q!}~$Q!}w$Q!}p$Q!}i$Q!}b'!}P$Q!}X&Q!}S&Q!}N&Q6R!|/,TQ!}:$Q6VQ!}0$Q6[Q!|s+!uY%dO4Q6\O7Q6]Q6`!w$$:!s+$;!s+$<Q6bf!ze%=!x1%!xO%!xm%!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s>-G!sP-H!sb-I!st-J!t--!yK&!s+$L!s+$M!s+$N!s+$OO4O@g02FLS6eg02GSS6fg02GoS6g!uW$FO2S6hQ3>g02HOQ41!#EB$2sp!#EG0O6S6ig02IbS6j!s`%Q1}Q1}O4S6kO4Q6fQ6h!yI+6iQ6kO4S6lO2Q42Q!&y9Y4M!#Nq%K!#Nq_L!#Nq'J!#Nq%J!#NqDN!#Nq~4O!#Nq[!&xm\4Q!vl&O!vl`P!vl+N!vl&N!vlER!vl~04!+~D\!&xm\4U!vl&S!vl`T!vl+R!vl&R!vlEV!vl~04!+zq\!&xm\4Y!vl&W!vl`X!vl+V!vl&V!vlEZ!vl~04!+w}\!&xm\4!&f/%4!&f/_4!&f/'4!&f/%4!&f/D4!&f/~04!&f/]!&xm[4!&\2%4!&\2_4!&\2'4!&\2%4!&\2D4!&\2~04!&\2]!&xm[4!&R]%4!&R]_4!&R]'4!&R]%4!&R]D4!&R]~04!&R]]=Q4>g02M1!uQ$!us++04cp+04E!#ek-dQ1oQ4g!ul&c!'k|$4=H!vz$!sa/dp+04F!sa/e!%cx'}O2S6mQ4!&:Z+!sl$>[!vH'!s>+!wH&1S!'m=$4eO1p+03^O7!vv-Q!'gd-5HO2S6n!$#N'g02Y`Q2FQ6!#P_$IQ1?Q6O!,BL$6oO1S6pg02]CS6q!sw&hQ1Pf0O1Q4kO4g02^CS6rQ6og04?dS6s!u/02O2S6tO3i2P1z!vt$Pf1p,1Sg04@aS6u!tU$1O6Q1IQ6pQ!t4+g!,`|'!t6$Q6tO3g02aES6vg02afS6wg02bnS6x!tg'g02d4S6yp+04jg02e8S6z!y{$wQ2F!vF%w!u]$U!s9'!'Fn%!s=&!w|$gO1!s6&!vT+2xQ2FO1O3S6{!,]>&g02eUS6|!s0$f\S6}g02g_S6~O4S70O3S71g02hcS72g02ikS73g02k3S74g02l;S75!%}T6!s%U6aO1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7Mg02mCS7NQ1nO1O2S7O!#e=$7PQ1!#K7+7NQ1}O1O4S7QQ2wQ!x#$nKQ2zg02oS!sF'!sN/R!sN%Q72Q73Q74Q7M!sE$\!#m`$!t2$S!t2:T!sb-!w$$!t{%UO1S7VQ3`Q4k!sU$hO1S7WO4S7X!sX'!tE/MQ1nQ4gQ!wl+!sh%YO1S7ZO1S7[O4S7\!uG'4ABS7]g03KdS7^!u+$!#hB%7_Q1!'Mh$1Q!,|-%7`O3S7aQ7^!sL$!#lV$2!%rW$1S7bO3S7cO2S7d!t_-_!uf:e!u4:}!u_$!ux%!u#$fO1S7gO4S7h!sP']Q!tz&4Q7gQ7NQ5H!w$-iQ1hQ!tz%jQ!t_%k!t2-i!t_:l!t_4!t5%gQ5HQ5FO3S7m!su&n!su-!sE$4kQ7MO4S7!#V$$w!}'$7pO3S7qO3S7rO3S7sO3S7tO3S7uO3S7vO3S7wO3S7xO3S7yO3S7zO3S7{O3S7|O3S7}g032?S7~!#31&!~k$3RQ1op+02:!#Xu~!#XuVp-0Q2F!#X{2g02OYS80Q!'GZ$S8!#Y,'g02P7S82!#Y26g02P[S83!#YN8!#Ye?Yg02RES84g02RlS85Q2FQ13O2S86!#Yo%S87g033TS88!sp7f3O6S89O7S8:Q38Q6UO1Q87O8!#ZO:i2Q4__x1pB012Qi2R4__p!s4%RS8;!v7&!#wX&f0O2S8<!v+%=!s:&!s3$>!#>%,Q!s+$RS8?f0Q3Tp,1Sp+03TO!#`k$=i2S!#`A%8!#`S$Si2T!s8'!#c5$Ti2U!s8'!#b{$Ui2V!s8'!#\P$Vi2W!#a1&!#d7$W!#[<,!#[T@Wi2X!sb'!#c%$X!sz'Y!t4'!#c%$Y!tL'Z!s>'!u<%Z!tv'[!s>'!#c%$[!s+$Si2\!s>'!#bu$\i2]!s8'!t|%]i2^!s8'!tR%^!s+$OS8@!#a~~!#a~~!#a~9Y!#a~+3RO2S8A!#a~B!#tE%RO2!#b-/S!w<%!wZ%!s+$V!s+$!xhN!s+$X!sb-Y!st-Z!t--!x8&!s+$\!s+$]!s+$!wl+B!wl7!#{C$LQ58O1S8CO2S8D!#t'+8C!#{@+^Q1M!s7$S8E!#r218F!#t3/8C!#t338G!#t3/!sh0!sF$H!yG}p-0!s%%Q2F!#657348S8I!xh$!y=%f1Q!s6%!s+&0Q2Ff2O2S8Jf2!sK'O4S8K!s5/O4S8L!yx+!#6l:34VS8M!z<8!#7'9!#6994O6S8N!{0@g035:S8O!u;$6Q8AO3S8PQ84!#t8&hO2S8Q!{C&O7!tPR5O6S8R!|ZA!t=$g02QbS8S!w%$!tH%MO2S8TQ10Q3{O1O3S8U!tU+O7!#8Z+2!vHO!~4A!#v{'2!s%O!&?qQ5!+:#3!s$SS8VO2S8W!vV$35]S8!u/$!#<L%ZO2S8Y!uC&41O2S8ZO3!#<\'[!wr;6O6S8!sI$]!v{+!x#EQ!wz%!wo%58!wo%^!wo'8!#=><!#=6&_4__x!#S6$_!#=<$i2`4__p!s:%`i2a4__p3!s4$a!}`2g036@S8_Q1{f!+99%f0!#78%`!z{$O2Q1{f3Q1|Q8`Q3}!#TU$!#>>%8VQ1Qf2!vD$O2S8af5O2S8b!sp&2!sp$Q!#4{2!#>Q,_!#>W$!s+$`!s+$af0Q3~Q1|Q3zp,1SO2Q3P!#q&&Sp+02lp+034O!#<3$!#8S$!#8/~B212^i2b!#=/%9!#9s$bi2c!s8'!#>U$c!s+$OS8c!#=A~!#=AX!#783Q!#F8+!~HX86!zy$!#5M&!~W&nO2S8dO3S8e!|=+f!soBeQ6ZQ8P!#5w+!{U@Q!#EQ&f0!zi%!tB%gO2S8hQ20Q8gQ8`!#\7$112Qf0!#Wi$!sj$!#>o~!#>oWO:Q2IQ6oQ6o!uL$!#Yw0i!-9|$g036ZS8iQ!#YM$kQ!#YHUhO1Q!#Y/+Q6|O3Q6}Q6~O4S8jQ7PO2!~K%!,Bq'O4Q6rQ6o!#IV$k!$E#+2^eS8lf0O1Q8iQ8j!#Q-'2O3S8mO2i2d2bs!wu$dO2eQ!#[d+Q70Q7QO4eQ6vQ6wQ71Q7RQ7|Q5]!t+%Q8i!sJ$!sx'S8nQ8nO3!sk4RO4eS8o!sn-TQ7{Q!#Pl5]!#Pl$8@Q8BQ!}Q~!}Q~!}Qh\O2S8pO3S8q!}Q+r!soBq!}Qb!tB$sO2S8t!}Q$s!}Q~!}Q~!}Q=!{h'S!|M7!|C$8m!#iA%!{q7T!{q1XQ7zg03:oS8u!sN+!%El&Q1hp+01@g02ZZS8v!w4$h!s+$!|H$1hf0O!#=z$P!#P9~!#P9~!#P988Qg03:HS8wQ!#Gn'!#P3;!v''Q1hO3!#P6~!#P6^Q5N!tq$^Q1MQ2=Q1WQ2[!$99$8xO2S8yO2S8zO2g03<=S8{Q1hQ8zQ5W!#Ym'!#Jv%|Q20!sC%O2S8}!#Bv$!s<+!t//1WO2S8~O2S90O2S91!t+%`S92Q8|Q8}Q8|Q91g03=IS93!s:$|Q5\p-0Q8|O2O3Q5ZQ!#OD%0Q2Ff!#Q-$6!s4%!#Dy$=oS94Q20f1f0O2O1i2e1y!sM$e!sS%S95!wc%!$Qy&hO2Q8zQ90g03>MS96!t1'!s%-1^!t=0!s18!sJ$Q2F!s~%g03?3S97!tg+?VS98Q1^!tg&4O2i2f1m!sc$fi2g1n!s1$gS99Q1MQ1M!tn'MO2S9:Q8yQ8~Q!tl82=!tlE!sJ$!tl+Q!tg'Q98Q2=!tb,!t]%!tX';!w}%!tX'WO2S9<Q8xQ1Wg03@:S9=!#wh&!s%%[!s%$!tO9X!$?=&[f0O1!t9&6S9>Q4kQ1WQ9<O<S9?OBOBS9@O<O6!#3K~>Q6?!#Xf%!zQ%A!#X^,~!#X^'9!$VJ'S9B!s/'C!#XV0~!#XV39D!#XV/90!#XV19E!#4n29BQ6IQ6<Q6JQ67Q6KQ62Q6LQ5|Q6MQ5wfE!$Kr$9F!#4{F!#ffXQ84!#55-!#5g@Q6Z!#PE,<O3S9G!#=<C!~y65FO2S9HO2!#_:1]!#4n,!#60~!#60Jb!s+$!#Mw%O4O3O6O8!#=6MVO2Q3`O2!#zi&!#FN+Q!#FI0WO2O3!#=H=X!#F;3yQ!#E]/\Q7xQ!#=U,!$#s-gO1!s0,f3Q!#=[%!#{9+!#=b'!#I&&!#=i~!#=ib!#F6?!#EwCwQ!#n~'!#E+@S9I!v7+f0!v/%1!s>$Jf!%+j%5@O1!#Du~!#Du^Q5N!xl/!#>01gO1S9KO2S9LO2S9MO2Q8{!sV-9M!#>20!s?'O2S9N!~$$!sQ-O2S9O!#>@$!sC3!tF0?O2S9PO2S9QO2S9RO2Q92Q9NQ9O!s+$RQ93!s/$N!#>=%9N!#>=A95!{H7!#:W&!u',Q9MQ9QQ!#={^!#=6'9:Q9LQ9P!#='_!#<R'9<Q9KQ2?Q!#<BM9>Q4gQ2?!#<H&?O2O<OBOB!#<+o!#;l$9PO2!#;i+!s4$!#;i%Q!#;i+S!s/%!#;f/9P!#;f2!#;c0Q!#;c0!~}W9S!#;x4Q!#;q%!#R;@!#hGO8!#;\B6!#;\00Q1!'0m&6\O7S9T!#ij-!t2l:!t2-O7!#f+B!{P${Q8<Q20f0Q22O2S9U!#I,%>Q20f1Q5TO!$f~0Q!#5?'CO1p+05:O!#{G$!#=C~!#=C~!#=C@MO2S9VQ1n!#=F$g!#=F>[!#=FA\!#=F0dQ7w!#<e$!#^w$FQ8_!#hy$Q2lQ7`O2S9Wf0!$tB%!$=c$7bO2S9XQ2m!$?E'Pg04BJS9Yp!$>N$SQ9!+8<&!s,&fI!#\W~!#\W~!#\WT!$,^'9Z!|LH!#\>Uf0O2S9[!|C%!#\2~!#\2pS9\!u8%!y>'O2S9]Q2!u'$!yv'46O2S9^O2O2e!yM~!yMy9Z!x2E9[!wr~!wrlQ9]eS9_!#H6~!#H6~!#H67!#g%0!#4w$`O3S9a!}o$P!#HOG!}=$!#xf%7bO2!}6$!x@~!x@m1|Q9XQ9^O2eS9bO<Q6mQ!$Ku,!#8I'!#n3%_O2S9cQ7`O2!s<-MO2S9d!$O9$9e!#8h&Q9d!vn&f!s4$c!#{q%!#9y5d!#9y0eQ7v!#nf4p!#zy%!#ng,9\!#hQO_!#hQXe!#R/3u!#R/0hQ7t!#;y0!tb>jQ1Pf1!#Sl<!$Pc'!#=J,!#<@$!#S:,!#5l$!'fu,!s/'f0!#S9%!s@,!#S8&!sI,!#S7~!#S7_9IQ9Jf!'Z{+O1S9g!zh$!#Qk~!#Qk[!w&+8z!#QL$!s7-!#QK%3\Q20!sO1S9h!#FK$!sB2!#hB$i!#Py$3\Q9h!s+$iQ93Q3\Q3\!#Py%3\!#PyD!y-4!#N?&!$WX'!#gx$Q!#cN~!#cN,9AQ9CQ9DQ!#b7T!#M=~!#M=:!#8c03`O2S9jO3S9k!$3S21eO1O3S9l!#Cg'm!#MYj!#c5,S9n!#MLL!$3g'!u,$o!,F\$9p!#MW0!#cW$S9q!#MZ1!y7'p+03C!#MY~!#MYy!#:]0!#8iE9VQ1}!#c|EgO2S9r!#M_?h!#8v0kQ7s!#M_91YQ6n!%9%$9s!#Mj%t!#Mj&9X!tf$s!#tm$9u!#Mi+Q9YQ6n!st$9!+]J/!#Mh&5!$'A~!$'A~!$'Ab5HO2S9vO3S9w!}@+x!soA9w!|t$k!$'AZ!tB%yO2S9zQ20Q9yQ9o!#N5+Q!#:X~!#:X^S9!,R@&!yX+6n!#^k$6n!$je/4<!#C6%fIQ9_Q!#DNEiO2S9|!#DN$!#D8&!#D,%|!#D,<k!|G1lQ7r!#D,,!t^,3`Q6np+01f!{N~!{NY8;Q!$Yn$b!#6A/@!$Ys&!wY-!#@M~!#@MM!$X8~!$X8~!$X8<9j!$-xB!$X,%`!$X,~!$X,`!w^68DQ8FQ8GQ!$V[~!$V[AQ!$UhCQ!$UcQ!$UH@Q!#BH%!$U&ER!soH!$TDO!$PiI!t%&!$PVL!s+$!$PN%!s+$`!s+$!$P>2Q!$P9,9o!$P/29o!$P/+!$Ok-`!$Ok^!#J7-3\!%$w$!#4v,2X!$Ou~!$Ou9!s+$!#Cl/Q9{!#UFOi!#UFXl!#UF3q!#UF0nQ7p!#jA:!#N-'FO2S9}!#C[,6n!#CP,!%dMa!$t=%4i!%M<14i!%M401L!/n:$9~O2S:0!%M<K4iQ9~!$6H&!sb$1!%M<~!%M<~!%M<F!uY%2!#95B:0!#9,~!#9,^!%S5'4iQ!%S$&9~!%Od$:3!xe9!xR%:1!%Rq%!%Rf~!%Rf~!%Rf<:2!xP$!%R[C:!$FC~!$FC_O4O@Q6eQ6l!%QT%4i!%QO&O2!ws~!ws4!#>W,!#>Z5!$mz,!$n8&2!$n2/3O2S:4f3!$n2,:5O4f!x?+O4!#?EY!#ZfF!$h@$!0/f%2S:!$mX$!#w>/!#>#F:6!#?s+!$lFu8W!t`$!$jC-kO2S:7Q!$j8,Q8R!tL/!v2]!#S?'FO2O3S:8!uX0!siG:6Q9`!ve%!#Sz'!#A;Li2h4__x!#hW$h!#AI%!y{/!#<@&f1!$jH$:9!#<9'!+S/$!$j=03!$j=%f4O2!sb,2!uV$f3!#nQ&f3!#qU$!sA%HO2S::O2!#AjAh!#Ap$f0Q3~!$jB'!#>#'fCp+033O!%&1$!#AQ~!#AQ2Oi2i2A!%i/$i!#TFAgO2S:;!v+$!#TF1:;!v#$!#TF7n!#A?0!%3s'!$B[-!%A\'p,1Sf1!#AM01I!s3&!#n2~!#n2hp!#wL~!#wLb!&,3%!#m}%!s2&!#mx&P!$%c&8zO2S:<!#ms%!s=+90O2S:=!#mn%PQ:<!s+$=Q93Q3PQ3P!#mn&P!#mnC!xV'!#DH$!vQ$!#m_~!#m_~!#m_~!#m_+PQ84Q!#m3+:>O7S:?!#7g'!#lEQ8`!#l;$:@O2S:AQ!#l+2p!%7Y%W!$:Z~!$:Z~!$:Z@9r!#4Y$!#kq;9V!#kf?oO4eg03@_S:B!#5&$O2O6!s$?g03A@S:C!sm/!%Bi%QQ7}O3O4S:DeQ:Dg03BGQ6w!tB,iQ8j!0']$6wQ7o!s/'n!%C}3!%D7'!%Dd'h!sJ4!%F<'!%Fi'\!sJ4!%Hn'T!sA4Q!#7`&!0+u2!s$1S:Ef0O4Q!ug+iQ8jQ:EO4S:FeQ:Fg03CUS:GQ!%V6$!%V3$l!0-L&MQ1NO3O2S:HQ!0J+${!sO22hO2S:IQ1jO3S:J!sG5!sp&m!sp+KQ1rO3S:L!sR<v!sR+M!04i-:N!sX<y!sX+OQ1zO3S:PQ5rO2S:QO2S:RO2S:SO2p+04eQ:GQ:JQ:Sp+04d!s4$LQ:Rp+04c!s4$NQ:Qp+04b!s4$PQ5rp+04aQ1NO4!s$'!tX,:HQ1PQ!$y^'l!$y^ViO!$y^<:TQ7VO2!-jF&!tC&I!tC&:TQ74Q7SQ7WO2S:U!sO4K!sO1P!sO&!sx5M!sO-M!sD4O!sD-O!sD&5rO!%\-'S:WeQ:Weg03D0Q:T!y3&wQ6g!$gq$E8S:XO2S:YQ!%wR$:XQ1MQ7VO4Q2wQ!s=0WQ:U!s=6mQ:!sT7vQ7M!s=6yQ7OO4Q2xQ:Y!|4/S:ZO3S:[eQ:[Q:G!#<G0!%6BS!s%~!s%&5!0B=?O1O1S:\!sIC!s$CS:]O1S:^O2S:_!#HV%!$Y5'UO2S:`Q20Q1UQ!sJ%aO2S:b!sM&3w!v]$!{>&!#Yo$cO2S:d!sn1!{Q$j!#No$eQ!$Y`'j!#]>$:\O1S:fO2S:gO2S:h!t+'!$/y0!tN%iO2S:j!~A&kO2S:lO2S:mO2Q:GQ3PQ:_!#sV~!#sV`!%NF'W!#sQ~!#sQ~!#sQ~!#sQ6!%Ul8!#Ck]9Q!#C>$n!%>pI6!#b7+!z?%o!#D-'p!#R|G!#Rh&1{f1Q!#Cs$q!$1,$!sv%r!#Q`3Rf0Q3P!yA~!yAiO4Q:GQ:bQ:m!s/$`Q:a!yU~!yU~!yUM!yBAZ!#\u089O7S:s!z#I!$u#%XQ!#Zo-1TO2S:tO3S:u!#tG'!z2PQ1|Q41f0O!,hr$:v!#79&Qf1!t,&wO2!zA9N!#Xo$+03[!#4]~!#4]~!#4]~!#4]~!#4],!#4MB!#QJ-O7S:x!z-I:uQ6ZQ!#4|'!#4yT1|f0!-\B&:yQ20Q:wQ:^!yc:!zE$!yf$O2S:z!yp~!ypj!#54%dQ:lQ:GQ3wQ:c!#??~!#??`y!#yY'+03<!}d~!}d~!}d~!}d~!}dU!$Jf%xO2!#nA4!#?rE!#zx'!}i[xO2O2!$Io%~!#8J:w!yg~!ygm!}[&hQ:k!s/$eQ:g!}[~!}[a2!$tC,Q22O2!$tR2!}l~!}l~!}l~!}l~!}l1!${1/!#J-LfO!}B]9U!};':f!#;z<!#SC&5C!&$2$!yG~!yGm!}L&jQ5rQ:GQ3\Q:i!$Hr~!$HrnC!}<~!}<~!}<~!}<~!}<3mO7S:{!}?+!#SgV9pO2S:|Q!#S]:\!x\~!x\nO4!#hB4!#_4%g03F@S:}!#hD%m!#hDVjO!#hD=~Q7LO2S;0!$90$;0Q:^!$'%'!#`a&:}Q:~Q7UO2S;!&qC%;1!sO>YO2S;!#?^$Q;2Q9~!sO;ZO2S;3!sO&3!#6b$!sO8fO2S;4!sO&4!tI'!#hh/;5eQ;5eg03GDQ:~!#hc&XQ2FO2S;6Q6j!$;Q%7LQ:^O4S;7Q2wQ!s@0U!s@&8!s@4YQ9~O4S;9!s@4ZQ:fO4S;:!s@4f!st&;Q2xQ;6O1S;<!#hp,;=O2S;>eQ;>Q1NQ5reQ5reg03HM!x^&n!x^Wk!x^=Q;<O2S;?eQ;?Q:Gg03IVS;@!#s:%m!tD&o!tDWl!y|>;AQ6jg03J^S;BQ2uQ7^Q!&A9$7`O3S;CQ2zO4S;DO4S;EQ1{Q!tb-!sc$Q!s^,S!s^,F!s^&GO4S;H!s^BVQ3`Q59O3S;I!s^&JO4S;K!s^?c!sP&LO4S;M!sP?a!sP&NO4S;O!sP?j!sP&PO4S;Q!sP?m!sP&RO4S;S!uVBMQ1\Q4}O3S;TQ6!z6$UO4S;V!#j]$;WO2S;XO2S;!}U$!}1$[O2S;\!#jl$!#?g%q!$60&Q1p!$`\%H!$?X8!#:%-!#:;$!#:/~!#:/&fC!%V+$;]!#:6,!$@$KK!$?a0S;^!#:`C!s=9!#`mF!$;s$7Q8dO3S;_!#a`&!$?$A!t$GS!uS$!$t5$!1BS&O3S;`!t247O8S;aO8!$@Fv!t[%:7!#jB&;bQ8N!#H&J!vB/86Q8QO3S;c!sq+dO8S;e!$YMO!xz+!{0&Xf1!%@u$!''L+f2O2S;f!%II%;g!%II%1{Q;ff3O2S;h!sd,!$V@%!%Iw&;i!$YP:!#rK'Q1pfGp+03YO!&?B$=!#>1,!#?Q~!#?QKg03LjS;j!'9_';k!/Gs%2FQ1`Q1}O3S;lO1S;m!s<'oQ1XQ2=!sE$pO2Q5N!sd,n!&[{+S;og03MKS;p!sF,qQ5n!#=c+;!$n'%;!$uX$!vy,rg03N2S;s!s`,tQ20!t`&2S;uQ1!/F3$`!sk%1|!sk$}!sk/vg03NYS;w!sk,xQ;l!u='p!uS$!sS'yg03O?S;z!sS,{!sS,;nQ1o!sS,|Q1p!s=&2FQ;j!xZ%WO2S;}!v]-W!v]&~O1Q!$A6'!v['W!1:M'WO2S<0O2Q5O!v\-<1Q;p!sG-!&?\'!s4$3Q1{Q5iQ20Q5O!s:$!un+<4Q;s!s_-5!s_$!tZ$2!vT'W!t:$Q1|!sd$!vT/<6Q;w!sd-7Q;~!uF&<0!vP/<8Q;z!sO-9!sO,5Op,1S!sP,:Q<!}A$5OQ2Ff5Q5\Q6EQ!'4P%!u1$Q<3eO1S<;Q!%Nm,!sA%S<<f=!sY1!yA$Q5neS<=O1S<>!yh+f8O2S<?Q20f8!x4%<@O2S<A!#:N&!#MEQ!%Ue$5FO2S<B!%Uh+5F!%Uh+H!vY,C!s/'D!%Uk/5F!%jS3<E!%Un0H!#U[/9S<F!#;_:!$ka0!s%+wQ6Ng03WFS<Gg038JS<H!$0O$93S<!w\$4hO2S<JQ!s?$Q!s:&gO2S<KQ!sS'OeS<L!s1%PN!s-&o!$S4&<M!s\'fO2S<NO3S<O!s9&3BO2S<P!#Cs$g037^S<Q!s}+QMS<R!s1%R6!|%%O2S<S!sc'>O2S<TO3S<U!tm'L!s+$!t@+iO2S<VO3!sE'O!s/'PQ!t$$Q!ss,!'IH&S<WO3S<XO3O3S<Y!tg&9\S<Z!yV$!#>`%O3!#>b7!#>n65!$Wj%4O2S<[O4f5!#>x,<\f5!s\'J!s@/O4f1!s{F5O2S<]!s{3^!s{+!sV-!s6$:!sP2_!#P;%!#@MWg03R_S<`!#>2U!#zI$!x>$aQ8wQ6Y!#^T&6S<b!#t=I7Q8w!#>:$g03SCS<c!xB$a!$XM%26O2S<dO3!$X]&xO2S<e!%[P+!#@]}!t@%5@O2S<f!#?u&<g!&E+:!um$h!$[^E!s=9!wIW;`!w>4i!w>I;_!w>+Q!w9%;`Q86O3S<jQ<fO3S<k!w%L!t8@<e!tr0!wuZ!w::8O6S<l!#f9A!#HK'!$a#%!$NI+<m!#f~K!%OI1`O2!ss&!%<O&S<nO8!s$'!#F&Khi2j4__x4!s4$ji2k4__x5!s4$k!#FL%B012`!#8L8;~g03SfS<!'SC&<p!#<x$f2!#?T'f5!$^<$!#=+&!#;y+4O2f!|n$qQ;lQ!sj,r!#@U&Xf4Q1nO!sr+`f3!sY's!su,!t>$5Q1}O3Q1{f:!#PC$f5!&Jr$!#~i$!s:+!#PV'!#;<'!s+;!$_g6j!s+$k!#H;$!s+$`f0!$Bl$fI!#>5%tfCfIfBp,1SfJfHf@fOfzp+03`O<!wL$=i2l6__sat!&`I$li2m7!&J@$!$lq$mi2n!s7&!$[S$ni2o!s7&!$S[$oi2p!s7&!#b$$pi2q!s7&!&d4$qi2r!s7&!#Iw$ri2s!s7&!$a]$si2t!s7&!$|A$ti2u!s7&!&bD$ui2v!s7&!tx%vi2w!s7%2!tx%wi2x!s7&!tx%xi2y!s7&!tx%y!s+$Oi2z2H!sZ%zi2{2H!tc%{i2|2r!s>%|i2}2q!s2%}i2~2H!tT%~i302H!tq$30i312H!u6$3!t?%{i322H!uj$3!t@%3i331q!s7$3i342H!v@$34i352H!sI$35i362H!sg$3!v'%zi371H!s7$7!#c~%!#N;%Q8iQ;AQ7PO2S<u!%%?'|Q1XQ<u!yf,O2eg03TCS<vQ;AQ;CO2eQ2up-0g03UHS<w!#Xp%;DO3g03UeS<x!#Y9,g03ViS<y!sL-S<zO4Q!sv%<zO2n010!s#$20101eQ;EeQ:GQ;HQ;\!#Y-,i!#Y-+a!#Y-~!#Y-ZQ!#Y#A!#XX~!#XX+pO3S<{!#8d2!#WG/!#ULf\O2S<|O2S<}Q!#U<'!#ToGaf7!#To~!#TocQ;j!'[z'<~Q!#TT+]!#TT,a!#TT%!sN&=0!#Pv,=1Q;p!sA,2!#TO/=!#lu%=0!#TO0=3Q;s!s[,4Q!#T?-=!$qT%=0!#Pi0=5Q;w!s[,6!#T:,a!#Ph-=7Q;z!sN,8!sN,=0Q1]!sN,9Q1a!s=&2FQ;}Q<1Q<2Q<4Q<5Q<6Q<7Q<8Q<9Q!#Q80Q<;Q<<Q<>Q!#O~[<BQ<DQ<EQ!#NgMwQ6NQ!#M'&Q<N!#LX3PO3S=:!s='WQ<U!#jZ%<Z!#Ku-S=;!#KxK3Q:4O4S=<!$|_/==f3!#Kq+!s@0>!#d>1=?!#wxY<gQ8RO7S=@!#G0Z!#FBI<{Q8wQ!#E~M!#E2:\Q!#D7/<nO8S=A!#CNP!#C2>;hQ!#B2-3Q1\!#B2-!$zP%S=B!#C%,f6!#Ai%3!#A}53!#9M+S=!#Vz&=D!#AwE!#Ak/<tfI!#A]%@fO!#AY$8S=!'Z,$!#5F$l!s+$m!s+$n!s+$o!s+$!$yh$q!s+$!'_T$s!s+$!'cz$u!s+$v!s+$w!s+$x!s+$!#?s%!s+$z!s+${!s+$|!s+$}!s+$~pB2130p!#?I,p!#?C,!s2$!#?8%!s+$5p!#?+,p!#?#=SO2S=F!#?#0=F!#?#/!#>&%;F!#>z'Q!#>u+GO3Q!#>p/Q!#>k+GO3S=G!#>k'=G!#>k5H!#>k$KQ;[!#>k+5!tZ&5:!#>c;!$'t~!$'t{!$QuQ!#>T$uQ9jO3S=H!$5tV!$QY+XQ:w!&Dt$!$QWC]!$1m~!$1m~!$1mK!#:NE!y'?<C!$|2:!y1]x!#SyN:u!%3k&9!#Sy3!y6Qy!~R&:w!sr$!#eQ2!y6,!$Pu,`!y60!$|3~!$|3e!#5K6VO2S=I!{t&!#5K&I!uw,!#5K,I!#5K6J!#5K=JO3S=J!#5K+J!#5K5K!#5K$MQ;Z!%241!%$^&9X!#:f%KO!%LF&!$kW$=K!$kW~!$kWiYO3S=!xP%!#3J~!#3J~!#3J~!#3J{!$kMI!&0O$!#37Yq!#BL%1!%>-$!#36;!$k:+\O3S=!x:%!#38~!#38l!%>/0!#3F5MO2S=N!#O4%!#3F&N!v/,!#3F+7c!#3F6L!#3F=LO3S=O!#3F+O!#3F5M!#3F$OQ;Y!#Ak+2m!tZ%9W!#YPY!+:C%`O2Q3P!+0-+2l!#bu0!#3Vvf@!$3{$=PQ5wfD!s3&Q!#Z/x;b!#YOp8>!#Y:P2lfAp+03Z!#Y:/]!zg-!{u~!{uLO!$'N'`O2S=R!#YA'p!$';,`!y4$!%A{&!sP%S!#YC-T!$';'!sB$U!#YD0S!#YD%S!#YD1V!$'8'!s\$W!#YE0S!#YE%S!#YE1X!$'0'!s\$Y!#Xv+2l!#YF/Z!$'0'!sO$[!#YG,!&Ff$!sP+\Q2l!s>%Q!#YH~!#YHh!#XV,!#WMD!#W-~!#zb,!#W-6!#VCyf3Q!#V&,!#UNNQ!#U3~!#U3~!#U3B_O2S=]!#U31]!#U367a!#:F6N!#:F=NO3S=^!#:F+^!#:F5O!#:F$QQ;X!#:F+9u!#:F%t!#lp~!#lp+5b!&20&!tO&6nO2S=_!#;$+9s!#;$1!#:P,f4Q6GO1Q6<f7!s0&7f:!s0&2f=!s0%5|Q=PQ5wQ!#:R&!#cq0!$GbE3Q!#bJ%!s=4<!$-E\!$DPM!$+v$cO2S=`Q9vO3S=a!#nE?!#b+P!tWF=!$H''!%_p0!t6P;bQ8\O7S=!#=z,d!$#dR!#3w>!yH%::O2Q!$F]-!s=$f3O2S=cf!-pd$Q=cf6!z3+!#ch$hO2!#}z9!#buAT!$e1/,1SQ9s!-pt$F!#?1$!#z4$!#?14!#>5$!#>G$!#>Y$!#>k$!#?1~!#?16!&<D'=d!#qK+!&5'%=Q1`!};$Q5N!sN,e!#?--fQ;p!sA,g!#?,0e!#?,%e!#?,1hQ;s!s[,i!#?+0!%`9%=e!#?+1jQ;w!s[,k!#>Z+9s!#?'/lQ;z!sN,m!#?&,eQ6n!sN,nQ9s!s=&!#?%~!#?%s!#4S-==!#o|-!#4S5!s64J!$<+H!#?l~W!u0$a!#otk!#_}E=`Q9j!$5e1!#pQ1!#pN}5HO2Q!#p=;`!#p=+!#p'&!#41P\Q<tfI!%kd+!#p,'L!#4'/!#Au~!#Au~!#Au5iO2S=o!#Au1o!#Au7j!#Au6P!#Au=PO3S=p!#Au+p!#Au5Q!#Au$SQ;WQ:GQ=_Q1|Q9}!#oz~!#oz~!#oz8!'w=,!#>cE!%uf+!#]KN!'w@&!#]N$!%qK$!{]4R!$z^4E!#oo~!#oo~!#oo~!#oo~6VQ!$zQ,!#Pn@8!#cK]|!#5n%!&8[$!#cK=!${$0H!#o_~!#o_~!#o_&gO2S=q!{h&!#5$&q!u{,!#5$,m!#5$6R!#5$=RO3S=r!#5$+r!#5$5S!#5$$V!%-K%1{Q6CQ1|Q4~!tM&!u''\Q4}O2S=sQ1!+gh$4CaS=t!tH+1PQ1]O1S=u!+<L%^O3S=v!#5nm!|$|!{}Z!%u1+!$T&]!'^;'=w!$NXO!wS%x!#y`2!'2OG:AQ1{Q<}!}%+4}!z++!}'/!%vc+\O!%vc~!%vcoQ:GQ=sQ=v!#w<~!#w<W!yy3!#Hk%!y~+!xmApQ84Q=x!#T@&!xS:Q=s!&=6~!&=6^g04Da!#35+]Q4k!#Ai~!#Ai~!#Ai>=w!#;?HS=y!#AB+<}!#;34S=zQ!#}I~!#}I~!#}I~!#}I~!#}IM!#76%qQ<aO3S={!#A2US=|p!#}Z0Q<|!,3I$!#A68S=}Q!#}N~!#}NpQ5Wg04F0S=~!&Sz+k!#@t%!&Sz&WO2S>!&Sr,=~Q2[Q1|g04FJ!&St7!'aU'!#8/~!#8/~!#8/86[Q84Q<a!#8/B>!&S^~!&S^_S>1O4Q1=!#D`&]g03j6S>2Q1<f0O2S>!%@F%>3Q1XQ1]Q8xO2S>4O2!&,W$<f1g04Fl!sg+Q!sb%1O2S>5O2S>6!se$5Q>4O2S>7!#Et$!s<+!s{%!$|C$O2S>8Q92Q>6Q>7!sJ3!'Tr-WO1S>9O2S>:O2Q94Q>6O1!'+`@>!s%$!&[8$>5O2Q>4Q>:!'VF9X!'UPD!sJ$Q!'kU71X!'kU8!u`$]!'Wy&]O2Q8xQ>9Q9?!'UF$f0O4Q>8!|2~!|2Z!#q6>J!$TH/>;!$THY!#7^@qQ!&N|L:6Q6ZQ={!#ap4!tIX6!tIT!'Kc,!#c+H!z4'!|P$8sf1!%Y=&1XQ8s!#6n%<!#O?+f1f2!sI%2Q:9!#Y}7_f0!}?&KO2p,1SfI!#Y|~!#Y|^i383Hx!#bW$8O2i392HxpB0139!|y%O8!%P>2!$88%1\O2S>=!$8K-!#M+,Q1{Q!#RX&Q!#RS0>=O1g04GSQ1QQ4}!so$!&ZB$^!39}$e!#TN1;TO4!#Tv4U!#Tv=UO3S>>!#Tv'>>!#Tv5Ve!%Rp/!s$%g03X2!sz/!%OH$!s}$O2S>?Q;DQ2wQ>?Q;G!s/'J!s/'L!s/'N!s/'P!s/'R!s/'UQ2xQ>?!&Ac4S>@O4S>AeQ>AQ6vQ6gQ6gQ:!%Pj%>BQ2XO2S>CQ>CQ6gQ!s7$p-0f0!sM+p-0f1g03Y;S>D!+s^%6jQ1=Q2X!&ny+6yp+055!%N>U52O!%N>;f1O2!'~p$f!'}3$3:1si3;1kn200112e00012113:13;!s:&2!s:&2e12g!z,$2S>EQ6j!uT%Q6j!uO%!%O/$O4!&pv+S>!u1$>C!sS7S!sS4G!sS=VQ3`O4Q4kO4S>H!sN=MQ1nO4Q4gO4S>I!sN@\!sv+J!sN=_!ts4K!s{@}!s{+L!sN=i!s{4M!sS=gQ5H!s{+N!zU$CO1S>OO3S>PO3S>QO3S>RO3S>SO3S>TO3S>!|i$VO3S>Wg03Z@S>X!+za&mQ1XQ1QQ1YQ1QQ3S!,Gj,>Y!#y[$>Z!$;t$!s@-[Q1q!#F5'2!&s6'O1S>\g03[KS>!#=L&>\O2S>^!#FE~!#FE~!#FE>6[!#FEB!#Iz-!v\'!#FW~!#FW`_Q=RQ=TQ=UQ=VQ=WQ=XQ=YQ=ZQ=[Q!$?:2kQ;oQ;qQ;rQ;tQ;vQ;xQ;yQ;{Q!%G=3Q!y`+`!$&b+>Y!$&b+>Z!$&b$!sN+a!$&b,>bQ;p!sA,c!$&b/>!&u0%>a!$&b0>dQ;s!s[,e!$&b/!s[$1|!s[$!$&b->fQ;w!s[,g!$&:+>Z!$&b->hQ;z!sN,i!sN-aQ>Y!sN,jQ>Z!s=&!$&bZfEQ<=O1S>!1fD+f@!#@Y$@!ui&S>lfM!sL&m!sL,HO2S>nQ20fH!sO+o!$'YY!$'MI!s%6!$v+$G!%CU86aO2S>p!%CU+!%El'K!sQ-WO3S>q!$vB&!$vw'U!%F@/76O2S>r!sf-Y!$vt,O2S>s!t[3>p!sT'V!tm4KO3S>t!tJ$!tE;!sR'>r!u6+!sx,!tb$4kO2S>u!s:&=:Q!%E[$!tf0!#46&!#=3$!$/&5!$-a09!s624!%Dd%8O2O4O4!&vc+!s\3!sL$!vB$vO4f9!#KG+!%EmA9Q<]!sW$!sx99!tF&3!tF@7O2S>w!tF3O4S>x!$>_Y!%E$J!%Df%5O2S>y!%@s2!%E-'11Q3!1iE$3Q<d!%D},S>z!$1/Z!%@18;O6!u#G3^O2S>{Q6ZQ!%`J'S>|O7S>}!$4$~2F!&Dk&!vE$>y!%A]$6[O3!%DP6!v['!#>U&~O3Q>{O3S?0!va,?1!vaZ!#s_F!tP%uO2S?2!#Q#G?2!vs0O7S?3!vp~!vp$!vj+d!ve8:6O3S?4Q?2O3S?5!#e3+!vU~Q2FQ2`O2S?!'y>'?7!zs;<O6!%L7\!vCJ!}T0jQ?!v2$8!v&L!t&@<d!%K;9!v_V;c!$KC+:!%hm%?9!z9H!s[%?9!|]&!sl';c!#k+&!}0$>~Q86!}&&!+-a,S?:!$<s$S?;!%JxV!s+$j!s+$ki3<4__x6pB013<i3=4__x7!s4$=i3>4__x8!s4$>i3?4__x9!s4$?!sd$!%KH?!s%/!%KC'4!#Co&Wf9O2f5!#Cb,?<!%JB$<@O2S?=!$>W,QQ1Xf6!%/T$!#Ga'!#D`'f5O2S?>f:!sr/?!#A2+9!#AX$9!#A/&?@!$?Z/8!%L616O2S?Af;O2S?!$?n-!st&:O2f?O2!$ZP+:!sa,7O2f<!%Me-!sG$;!%Ln&!$#c%8!'_`$?CQ1Xf9!s3&D!#Y}'?D!uZ1!sN$Q1Qf:f8!uv/!s$%!#]Q'!s++S?E!s;5!s+2!$A\6!%MW,3<!s+$=!s+$>!s+$?!#qE$!s+$`f0Q20fW!#Fq$?!$P^%fIO2S?GfCfIfPfW!%M}'QfX!%N%%?fVf>f]p+01JOCS?!,f=$!#Lj$!$Al5i3@!%Kv%!$A/$@i3A!s7&!$A:$Ai3B!s7&!$AE$Bi3C!s7&!%KO$Ci3D!s7&!%Kl$Di3E!s7&8!s7$Ei3F!s7&9!s7$Fi3G!s7%!$Bl%!,h?$!$CD/i3H3H!%Ox$3Hi3I3H!%O0$3Ii3J2r!%L8$Ji3K2q!s2%Ki3L3H!%Nz$3Li3M3H!%O@$3Mi3N3H!%O^$3N!sk'O3H!%P;$3Oi3P2r!%L~$Pi3Q2q!s2%Qi3R3H!%Pq$3Ri3S3H!%Q7$3Si3T3H!%QU$3T!tr'U2H!uV%!#Oq$!$EQr:Q!#]GC0!&+_VmO!&+_<?I!+o[8O2S?JeQ!s&'6vQ>CQ>EQ>GQ>VQ!#X<->[Q1i!#Wa'>\Q>]Q>^Q!#RZO<~Q=1Q=2Q=3Q=4Q=5Q=6Q=7Q=8Q!%Eb1>`Q>bQ>cQ>dQ>eQ>fQ>gQ>hQ>iQ!#P'fQ>kQ>lQ>mQ!#O@~!#O@>!#Ml+!#M7&!#L^'!#Lr%jO2S?K!#N$2>t!%FU'!%FW3!#Lw,!#J>D!#HoD!#GXD!#ExD!#DR~!#DR1p!#DR$!#D66!#>8d!#>0$!#>$$!#=x$!#=pV?<Q?=Q??Q!#<E4\O2Q!#<1,!#:6~!#:6$Q!#9IBpB213@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!#8I5!s>$!%\|$I!s+$J!s+$K!s+$L!s+$M!s+$N!sJ-!sh$3P!s+$Q!s+$R!s+$S!s+$T!sz-!#7D~!#7D9?I!+uS8O2S?LeQ!s&'!#6E+HQ>U!#6E+44Q41!+u9%8xg048i!#fk%8xO2S?MQ>1!#}%~!#}%[!$5==!#{/V!#S0$6Q8ZO3S?NQ84Q!%F+'!~MG=HQ<a!#J%-?N!'NX-!'y5KQ1Qf0!,:Q$?O!#Dh%0Q1T!+dm%S?P!#E@+P!$68$1XQ?O!'LO%O2!}=%f0!&jy$!'F1~!'F1]!{9E!+gV1O2S?QeQ!s&'!{4,IQ>T!{4+p,!,W7&Q4gQ9Kg03\fS?R!$,|&K!$]J~!$]JX!#nzg!$0[$?O2S?S!#o,M2?!'u@~!'u@s!#3z~!#3zy!,<%C!#V'$eQ?S!#3B%!+TIQ8!&?r$XQ8g!x=$!,1U~!,1Ut!~bBMO2S?T!+\u-O2S?UeQ!s&'!~e,JQ>S!~e5]!#:t$Q?RQ!#:g~!#:g~!#:g5!,8CB!$Hh$!y`+S?V!ycKtQ1|Q><!y[$S?W!y^~!y^~!y^-?T!$4K%!#9:'XeQ!s&'!yS,KQ>R!#Pg22m!#Pga!#P=~!#P=+!#P7~!#P7&!%oK1!#Of'!%oT'P!#Oo&q!#Oo2S?Y!#Or+!#ui7!#se&2Q<^!#tm,<\f5Q!&:^$!$AIY<h!#mSA6!#mS1!#qB~!#qB1!#oQ%wO2S?Z!#qM6?4Q?6!&:i~!&:i'<!'uV'<l!uz~!uz%?Z!#m//!#wE/!#l8e!&Uq'!#<cF;c!#l&@:6!#l&7!#Tbd!#TJ@1{f5Q20f4!#ie%!#je24!'oV$?[!#h4,!&6q-!#i^&5O2S?\f8!#ia-6!#ia+4O2S?]f7!&8K4Xf4!#iJ%^Q?^!#K3+^!#iM1^!#Kc%5!%8y$!#iMB!#UzJ!#hr0O!u|$Q>nfH!4DX%IfPf?fNf>fUO!w9%!#:/$!%'[W!#VJ4!#V+;!#UT~!#UTa_!#UT9_eQ!s&'!#;2+LQ>Q!%f-0!t+7!-3a'!$T1%P!#B:2!s,$!#B;~!#B;~!#B;>!+v@C!#3%$6!#UD+!#I$Q9[!|u&!&Ws$!#I#~!#I#t!%b40!#BU>}!#BU/`eQ!s&'!zI,MQ>!yn,Q!+W^$!'Z:'!#tJ$a!{?$Q!$Em/a!$ES,?b!sO&cQ?a!#yT/9u!#CF,g04H3!#CH%;j!t31!$?l+!s=,!$?r&?!&5{%!td2d!#64,;p!su2!$?x-?d!$?x$?d!$?x/Q;s!tR3!$?x,!s[$1|!s[$!$?x,Q;w!s[3!$?P&?!&6%-Q;z!sN<!1gp+!#fT+a!s@'FQ=dQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ!%D12jQ!wA&!v],?b!vW-c!vW%!wf+e!vQ1!sc'!vK0!%G%%?e!vK4!t:+!vE/!%F{%?e!vE4!sU+!uo+c!v?2!sH5eQ?b!v3,c!s:&!#r'~!#r'uwQ6NQ?Y!#I%2!#qi4!$B;+O!#qrG!$>R<7!s64>w!$?d=7!$?%$7!$?ZC<[!sK/!s20!$?F87Q>v!t$3!#J[[!$5S99O6Q>|!#JI~!#JI953O2S?f!%Hh$!#JI&!$<G,!#uJ~!#uJM?fQ9v!#uJ<!wJQ!$9z<:!$9z~!$9z%?f!u<$!$9l5!$6{&!#wbn!#wVF1{f7Q20f6!#5u%!#J825!%M6$!#Ht0]f8!&Z~67!$5j$7!sq5Xf7!%NC$1XQ?>f9!sd1<?f<!#Jp-9!sM$A!$6z-!#Jf+6!#Jf%g!s|%!s3%h!#Jp+h!tz2g!#Jp%8!%\a$!#JpK!#yxY!#K0,?FQ?G!$4f$!%P&-QfX!$4g-O!-sX$!#z<~!#z<~!#z<~!#z<?i!#Kf9ieQ!s&'!#DC+NQ>O!#_r,!#@W&3`!+>I$!#zB$IN!#K9~!#K9~!#K97x!#6ZF9w!#K9'!+s[R9z!}%&9y!%0:%!+sO~!+sOj!yoEgO2!+7Y-O2S?jeQ!s&':B!yj%!+7+6g03^@S?k!t,&?!$l~&>FQ>WO3S?lO3S?meQ?mQ5\Q6O!$jy$?nQ?lO2Q1IQ?ng03_FS?oQ24g03`MS?pQ7JQ6!5<L$uQ2z!s/IxQ2u!+,'/?qQ2wQ1?Q:XO1Q6rQ:X!-&-,?r!sD/!s41!sR&WO2!s<6[!s<1!s`8g!sJFM!#DR$!s<&!$u^5?sg03a`S?tQ2NQ:ZQ;=Q3e!|&$!$>:NnO!$>:-O2Q>@O5O7Q!wb%udQ?ug03blp,2fxQ24Q!wF%?qQ?s!tD&>@p+052!tFQo!tF0S?vQ6|!$?[$Q2N!-ka$50Q2Pg03d7Q7NQ2SO1S?wQ2w!v>$5!$op%!s4%NQ2q!s4,V!sK,4f!s=,5Q!-cw&!s4&h!s40i!s40j!s4,W!s/'g!s/'M!tF,1}!sO65Q79!st/7:!s40;!s40<!s40=!s40!uY-4Q7_!z3+:XQ:!u\-7A!s\0B!s4,O!s=-D!sK0E!s4,M!s/45Q7H!sT0I!s40J!s40KO1Q2x!zf%3!s$aS?xQ2wg03fHS?yg04Jh!'G5&kQ7[!+8+$?yO1O3S?zQ3=Q7!xO&;6Q!'Ok'!'OZ'!'OI'!'O8';;Q!'OA13>Q1LQ12Q:]O1O1S?{!+9Q$!sJ0!#X2%!sB8B!s=84f!s=9g!s=9h!s=9i!s=9j!s=9k!s=86a!s=876!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9!x:97C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=%!'WQ-!s$c!t2$BQ;C!s/'F!s/'I!s/&7c!s/'a!s/'j!s/'m!sS'TQ2xQ;B!~#%|!t15!%2l$;BO2S?}Q!'R|$!sg%7c!u_%!s=0j!s=9a!s=&xQ?}!#4K&Q?|!t/&>CQ:XO2S?~Q6j!s4%Q>N!+E2'!s=0M!-ld+!sB4LQ7g!s=6K!sY>I!#4{%!s=2HQ7W!s=6G!sp>F!sB/xQ?~!#7'59S@0Q:E!#Be%5\Q6gg03gNS@!#Gg$wO1O2S@2Q6jQ!s9,Q!s[$O4S@3!#Bk$@2g03hW!#>C+6^!#>F%!#?j4?v!#?1%S@!tf$!t2$8Q@3O3dQ6_g03iXS@5Q16f0O1Q16f1O1Q1!+KD$6f2O1f1f0!+Ur'>2f3f2O2!s/%!-G%$@6!#Ri&!sI'2f1!sI%!%5z$3!ss&3O1!sA$!$c=&@7Q@6!sB&4O1!t$$!sB&g03j!0TS&3f0n20!%:n&12!s-%0i3V2b2pB013Vi3W2b1!s2$WpB012gS@8Q!uM4@7pB113V!s+$WpB1!sO$9f0Q1<Q2OQ1PQ2NO1S@:!,N`&N!w8%!uM$!sK%!uO$Q1<Q@:O2O3dO!#P9$7!5bj&f2Q8vQ?nQ?l!s+$!#HC&!$[]$3!%9~V0O!$[]<@;f0O3i3X1l!uu$Xf1Q?o!y16@4O7f0O6ON!/0l+1{g03kDS@<Q@;g03lIQ@0O1S@=!xa%{Q2t!uu$uQ!5_W$3mMg03nUQ:Zg03o]O2Q@=O2O2Q2zO3S@>Q!+Uz&!xr%S@?!+V-$5!0,C5!tM$40`S@!'_h%51Q@;Q@0O4!/2J95!00Z%5!00Z&!s@%f0!+S%%@;g041d!u;&AO2O1g042fS@BQ@;!s_$g043m!sG&CO!209$O4!#Yk&!/0P$!v?/Q@<!x%&4!x%W1!x%?DQ!w/0!v\+!vS+6!vS8Q!vN+2Q@D!vN@!3V9%52!vN:DQ!vD%Q@BQ@D!sy&!v59!/7:N56!tF&4!so$S@E!/7=Y55!/7=&53!vp&!#^c$!/7=>57!/7=~58!{?%F!w^1!#`G&!s$/!vW$!/7@0!yj26!yjW3!yj?G!yj=!u%3!ya04Q@G!ya5@E!yJ5G!yJ/G!sb&!yJ3!u\07!u\W4!u\?HQ@=f1!u\5!wk+9!|HB5Q@H!|H@!06\%55!|H11!u|'H!u|/H!sy&!u|1!|@P!22}%5!22}$S@I!|@[!23$'5!23$%5!23$D5!23$~05!%`/$@J!|@X!y\+9!y\W6!y\=Q@=f3!yY51Jf6f1O2Q!t~3!yV08!tc&:!tcW7!{A?K!}<6I!z>+4!z>'K!z>/K!ta%!z>3!uP57!uP$!w\%=!|1B9!uY&;!uYW8!uY?L!}0@!0:U%59!}015!up'L!up/L!sP%!up0!}-P>!t<&<!}-&M!}-[=!}-+;!uz&;!}-E?!}-~05@!xP5!}'J!yM29!yM-?!yMB!}e'>!yMW;!yM?N!|$6M!y6+8!y6'N!y6/N!ta%!y61!t}/=!t}&?!t}W<!t}?O!{L@!0=H%5=!{L19!u<'O!u</!sP&!u<-!{JPB!t:&@!{J&P!{J[A!{J+?!ux&?!{JEC!{J~05D!{J\!xq+?!xq&A!xqW>!#9W>!zm4P!xW+<Q!+zY,5B!tIW?!z<?Q!yV/Q!xl%!yV0!yA9!0?z%5!0?z$S@R!u#+=Q1P!#lj$@Sg04KnS@T!sP%=uQ!/SH$!te%!0?e$!t7'S@U!%u#+!v%/!t$2!v%+C!v%W@!v%?VQ?w!v%+!z|$AQ?z!v%D!3i3%5B!}X1>Q@SQ!uq%B!uq3A!uq0!zR%ef0O1Q@UQ@8Q!#Vi'TQ@!,7]%Q2S!#Va2T!#Va+S!#Va/!#77&K!sM$S!6HE&<!sj$dO3Q@SO3Q8vQ1=Q@S!|5$!uQ9F!uQ&D!uQ1@f0!uP&D!uP3C!uP0i3Y1bpB013Yf1Q2Tf0O6!t:;E!t:&C!t:1?!u{$!t;$C!t;3B!ve1!w0$!#4XQE!u<$!u0%<g04M0p!,[$\!vQ$!s|,!tt&DO1Q1]f0!$&t~!$&tu!$&Z@qQ8w!&Db+!$&ME!$?A$sQ8!$YK$!$NT~!$NThC!yaSF!ze&E!ze3D!ze'V!y,2O2O<!{?%!3_CD5FO8g04NP!z^T!4$7+!4JN+p+05GQ1]!tv0F!#g|$W!zi~!zi[=yQ=z!'>F-43O!&Yv~!&Yv^8vQ2XQ4kQ2X!$2~%1]!-sd'S@!'B\$!#hK&Y!&@O~!&@OhQ=|Q=}!'<e-46O!&X;~!&X;oQ1|Q>4!'Fp$@ZeQ3eQ1@Q@WO2S@[g04OiS@\!{j4]O6!x6/g04Q9S@^!4d-F!|o%O8S@_!xg-!,SN$gg04RBQ6!048&3KQ1Q!sa%O2!#s2$6h!sE+p,!3RD&!s>1!3EA1!sC3A!sC?!3,?/!sC3!2z@/!sC2!$>q'4<!s`6!2mn+gO!#sE$h!#u,0S@`O3!&<X$g04SQ!uR&Q@`!s;%!$?Y~!$?Yvr!#;9D8t!#;-~!#;-j!-Yz%!0L&$@aeQ@ae!wS~!wSw?V!wSE?W!wS~!wSoQ>4Q9^O2S@beQ@beO7O5Q@^Q!#3T$8xO3eQ@[Q@]!,ZU~!,ZU%!&W[Y!ws5!&Awx!+Qz%!,7,+!+QwK!-?41:6O3S@c!$W:+!$V{J!'{I-{Q8>f!&jY$f1!&GT$!#VP%1!$SJ6Rf0Q5UQ3hQ3gp+01K!#N{$!#G/~!#G/YE!6eTB!#Fv%GQ=uQ@WO3O8g0450S@d!#\iL!45|%5!45|_5!45|'5!45|%5!45|D5!45|~05!45|WfDQ@d!vRD!2@S%5I!#S80EQ!6kN'!vcX!2@d'5!2@d%5!2@dD5!2@dJ!#gQ'EQ2^O2S@e!6yB/!sG1aO2S@f!sG>dO2S@gQ2f!sA5hO2S@hQ2i!sA5kO2S@iQ2n!sA5pO2S@jQ2rO3!x=01JfG!#iR,!2BDO!|,&H!#O}2G!#O}$S@kQ:G!xR;J!xR&H!xR1DQ2TQ@k!xS]I!sd$!xT$G!t^/S@lO<S@!&4R$!#QK@Q@kO8S@n!y#9K!y#'S@oQ2ZQ!6pY&!v+&N!v+3M!tL%pO3!6py6!yi;S@q!x10D!yl&r!,b3-@s!sJ3!yo$t!sJ0u!sJ3!yr$v!yr$S@w!sD3!yu$x!yu$S@y!sD3!yx$z!yx$S@{!sD3!y{$|!y{$S@}!#3=0}!yx&L!yx5S@~O2SA0O2SA1O2SA2O2SA3O2SA4O2SA5O2SA6O2SA7O2f4Q:GQ@mQA7g04T_!y3U@lQ@l!0eP$1CQ@lO2O?!sz$nQA6f0!s1$qQA5!xj,!xW'g04V!388%5N!x<%Q1]Q@pf!%U='_f5O1!$z?%2[f5!xk$A8!#@Z~!#@ZS!$mH0!+2q:PQ<TO3!$x33SA9!%B6?3Q!-/q%!s=%=>!'A<-!$v^D!$u>FYQ:tO!-/W1!$s9X8[!'MNG!'M/,87O!'M/p:w!-+w${Q8af4O2Q<qQ=c!#3%9!'L]B~!{h%2spfOfKp+03_p+04;!'?S/!#Ba~!#BaKi3Z5cst!+Ig$3!sY%O!|S1!|Dh!&uT~!$vx2!|$B!%$o&:4f4!%$]7!sO'4!%$a+!sO-SA:!|Od@cQ!+us-!|D[!'INA:7!}R$!-QZ+!t6Z!#M:E?Z!uA'!+^-/!u{F!&y?,!$},[!$|s<!%<`%f1O2SA;!#MT${f5Q1|f3!-RN%Q1{Q?\f7O!$z~%f3!~]$9!+W7:!$zH<!~b0!-99$44!&gn$!#;F$2[fQO1fRfMp+03bp+04>O!+Tv$!#co~!#cog!~z+!vC%5Q2[f4!#<D$<!vK$e!#3<u!#lL|;!#lL~!#lL\!w++!#gB'!#l/+!#74~!#74j!#l95>!#l9~!#l9n!wB+!#l4,pO2SA=Q!#l/-!#Jf$A>!#l/0!-DK+6!#EF'!&zK$1|Q@Xf6!#Nm'g!|6~!|6>!%3h6!#EI1!&Yo-!#EI-!sM2V!sM-W!#Ep5O!%>}3J!'_\5!#<4k!#9q+!#:|A!#FQE?Z!#FQU!-MD\!tB'8ZO3SA?!s-$Q84Q>~!$%,'!slE>~!+o,'A?!#>%~!-PY%!t3+Q8\!#?9~!u{,!+vA0M!y?[!vM,pO3SA@!w&NA@!%UM+!-T]+!%>Ka!#@D?A;!-Pm'Qf4Q1T!,vu$!/'r,Qf5!&+]$AA!s-$!%_u$|Q?[QAAO!'QE+!-R#$6!-R#&7!s?+1}f6O2f9!-R8-5!%<q$Xf7!&~e$AB!#AM&QABQ1W!&Ny%!%=+D!#A\I!-RY/[fHO1fIfDf!5em$p+03Yp+045!%a$/!#<w~!#<w5!v9$A<!#7s'>4!uy%eQA=QA>O6O=i3[3Ha!$l0$[i3\3Ha!$l1$\i3]2Hc!s2$]i3^2v0!s2$^i3_2w!s2%_i3`2a!s2%`Q:GQ@sQA4g045JSACQ1=Q@r!$?>/J!$?>VGO!$?><ADg045hSAEQ?xQ2^O2O2O1!#]S'f@Q2^!/=A$1=!#]i+2SAFO6Q@s!$=>%!0mH'1=!#\Z$f0!#^>,!uU$YSAGQAFQ@ef0O6i3a1!%Af$a!um$uQA3Q!uh&t!uh&ADQ!td&a!td6aO1Q!tS%u!tS3!t7&ff0!-Y9$!t2&wQA2!t2'v!t24d!t2&2ff@Q2d!uj+2fO2SAHO6Q@w!t7&2f!u^/2f!uX'QAHQ@g!tD2yQA1!tD'x!tD4h!tD'if@Q2h!tD,iO2SAIO6Q@y!tD'i!tD0i!tD,IQ@h!tD2{QA0!tD'z!tD4k!tD'nf@Q2k!tD,nO2SAJO6Q@{!tD'n!tD0n!tD,JQ@i!tD2}Q@~!tD'|!tD4p!x4+Q2qO1SAKf@Q2p!tL+AKO2!0t=$!sf%AK!$D6'AK!tT0r!tT+!$Ee,AKQ2r!$Ee&q!$Ee1AK!$Ee'2r!$Ee0@j!u<-2tQ2{f>f1g046lf1Q2yQ2yQ6_f0O5O2i3b2Hr!tJ$bpB0123O4!s$9i3c4HAF!&T@$ci3d4HAF!#Y_$di3e4HDI!sB%ei3f4HDI!sB%fi3g3Hms!s3$g!tp%i3h4__r!#E~$h!tK$gi3i4Hinv!s4$i!'A2$n211100001012!s/$0!#3`$7i3j3Hf!u-%j!sSEk2HR!s2$k!sRC!uz$5!sL'0!sL-126000i3l1e!u-$li3m5Hacc!uQ%mi3n4Hac!uK%ni3o4Hsok!s4$oi3p3Hfb!s3$pi3q3Hv!s3%qi3r5Hpin!sk%ri3s4Hsc!vg%si3t4Hsc!vg%ti3u2C!s2%ui3v3C5!xR%v!s9'w4C!1M1%3wi3x3AM!&d0$xi3y3AM!&dK$y!uR+0!vL;z3AM5!s3$z!sSE{3AM4!s3${!sSE|3AM!{O%|!w%7!sS1}3AM!#9|$}!sSE~3AM!#:D$~!sSD403AM!s3$40!sS?!zi$413A0!wV$41i423Wao!s3$2i434Wlb!x#$43i443Ww!s3%4i453US8!s3$5i463L48!t=$6i473L5!wP$47!zvD483L6!v{$48!sSE93L7!vN$49!sSE:3L8!uy%:!sSE;3L8!u7%;!v{E<3L9!uW%<!t$E=4L10!uX%=!sTE>4L14!sT%>!sTE?4L13!tX%?!sTE@4L15!v]%@!sTEA4L12!v1%A!sTEB4L16!w4%B!sTEC3L1!u,%C!w4ED2L!tU%D!sREE3L2!v\%E!sSEF3L4!u%%F!u%EG3L3!vZ%G!sSEH4L11!sT%H!tV?!}5%I2G!sR%Ii4J2G!~B$4J!s^+!#3q52122i4K3_H!s_%Ki4L3SST!s3$L!upEM3SPB!sS$M!sSEN3_H!tb%N!sSEO3_H!vr%O!sSEP2_H!sR$P!sREQ3SSS!sS$Q!sSER3RTC!sS$R!wEC!$iEN2!2qK%2!2qK_2!2qK'2!2qK%2!2qKD2!2qK~02!2qKYe!z<'S2A!~-%S!zu?!wc%T2A5!sR$T!sRC!z32!sL?!z+D!y~KU2A!{S%U!sREV2A!{R%V!y|p!$xg%2<!y|W!5`v'!$xd'2!$xd%2!$xd,!5`v:!$xd~02!$xdYei4W3HHIpB214Wi4X3Hfl!s3$Xi4Y3HKF!s3$Yi4Z3HIN!wX$Zi4[4HOU!#5i$[!zTE\5Hstrm!sU$\!xiE]3H!#6@%]!sSE^3HHD!sS$^!sSE_3HPV!sS$_!sSE`2HW!sR$`!sREa2H!#6?$a!sREb3Hsp!sS$b!{ACi4c2H!#6k$ci4d4HGR!vd%di4e2MF!s2$e!tAEf3_H!#3J$f!sSEg3_H!#3K$g!sSEh3_H!#>S$h!sSC!y>Ei3_H3!ss$i!sSC!sL$K!syEj2Zs!sR$j!sxH!#<tC!sL$!#5ge2!sL'ii4k2MP!s2$k!w6El2M!z#%l!tRHK!sLH!ul~!ul1!u:%m3Hsc!sS$m!sS'1!{g<n4El!0pT$4ni4o3Eh!s3%o!xjEp3Ew!sS%p!sS=i4q3HS!z4%qi4r3HRZ!s3$r!t/Es2H!#4V$s!u>+0!u>;t4Hstr!sT$ti4u3P!#Gr%ui4v3P2!tO%vi4w3P2!t/$4wi4x2P!#Hm$xi4y2P!#Eg$yi4z4HSPL!s4$zi4{3HA!~i%{i4|3HDI!s3$|i4}1X!s1$}pB012fi4~2m!#<p$~i504reg!v>$50o").
Qed.

End Walk.
End FXG.
