(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 944268ccd6de48d448d036ff3e2720c9 *)
               
(*                       (ASan deflate side, footprint form;           item 3, the huff lz arm): deflate_huff on the
   dsl ASan image, the loop's FLUSH_BLOCK(s, 0) up to flush_pending's _tr_flush_bits call, as       's DRlA6a_8 and
          's DSlA6a_11: fb_blkH f + 0x290 -> _tr_flush_block(s, buf, len, 0) (ret f + 0x2e0; DeflSlow6_6_free.fb_bufp
   / fb_len; strstart comes in a0 from litC_blkH); fbr_blkH f + 0x2e0 -> block_start := strstart, strm = s->strm, its
   state, the state's shadow byte spilled to SP + 128 -> _tr_flush_bits (ret f + 0x330). Kit: DHuA6a_1's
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DHuA6a_4 () := KReplay.lz_vm "#%TiC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DHuA6a_1<DHUF_FRAME6a!t$p9!t$&!s}i:!ux&A6a4AF!tyr4SPLL!sxp6HREGSL!z<25Logic2eq00C8!z4UPropExec4getrK!{bD!|w>1Z!|p/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!}1r;ds_strstart!wA83and00C56Stdlib6ZArith6BinInt1Z2le!vR@1!s`>t!sB<3pow!sC=opp!u}s>ds_block_!v$$!wpY7BitsLib2BR!|$g6Segs6a8s6a_segs!#5lqFd!w$=mul!w$wlit_bufsize!uCrRZ!t~s9ds_windo!}%t7ds_prev!s~whead!s~wstrmI!~F?0!wFx_!yA$!t$r<ds_hash!t'$!#9e9x00I!~bU4LibA5ExecF7mstepsF!#:Uamkst!#3Rm7s6a_rom!#56U3D6S@DeflSlow6_6_free7fb_bufp!svk6fb_len!#4G<ad!#4d=div!#F:;4bool00!#8#X9!#<q$Tac6reg_inK!t5<list!#>g3!sF31K!tuA2!#9v`6BR_ou!#:cY8DSLayout;dsl_scalars!sqb:dsl_arrays!~'f9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#DR7notK!#PDB2!v2`5cell!xUc8p!#=i%!t{<3na!}u?!sE$1!{&f6ZIface7arr_len!sxrge!~[c6p!#@1$!sldhea!{/[Z!#47&z!#47k6p_strm!t_b9zsl_inpu!#=1g<DeflBlkApi6a:zsl_outA!#T]h!#GH+6RZmisc!s{q3CST!uyt5rod!uts3GDo!#>v<sub!t=q<region_facts!z'b6zp_ou!#S1<6of_natC!#6};length!#Gkr:cs_out_!#L6u<cs_avail!#@S]!v\'5zp_in!tps8cs!~^m!yM,5dsh_K!szq9dsh_flush!#b1q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}C&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#C#^!{J'8z!#Co&!#eefRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#I\75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#niA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#Qc_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#aq<6modulo!#=cY!#cM,1!#cM$wf_wsz!suolbs!suk5wf_ao!v~q8apart_ijI!#{i<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#9w2Peano2lt!siB5mkrelI!#Z]?!#zj34Znat5Nat2Z6inj_lt!#}~72eq01I!tN5:ZM!tY,!sw$!vl$!$/n=!#g'$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#lFA1!sxA=!sx0C!xo<4fin!#_;Y:FillWinMem5!}i$!|w,5Lists7ListDef3nth!xe=prod!#p[W!#4?'!#[4%_free:zr_!#Nc%K!tAA1!#4df4DS6a@ds6a!$'y/!t$k;!t$$!#~y%!#7Yc!v@%8bs!#\;$!#3:?2!~tF8!sJF5!};E6!sIE7!}^I3!spE!#mPY!$5O,6szwrap!#k,l6wrap32!xNlle!#ad$!tpr64!tpk=!ug%_range'C>!|;e!$=O&43FXG4Walk=zext32_smallH!#Q:76eq_in!#CO<4land!s`88!s`%_r!sb=ones!sD<9land_!sI$!#J9^<cell_read_at!$+I^3rdn!#vrC1!$K-:?!s<26BvBase=bytes_le_to_Z!v&<8ltb_spec!#8p;8BoolSpec!$>9=3ltbK!#9u96Forall02I!w3Y!~Y%8sidecond!$+#Z!sn+c_deno!#h\Y!$+m+3mkE!#kp;3app!t/c6NoVa!#{nZ!sm,2F!$/Pc3F0'K!x'i5K!#8Nb4expr0:!snj3!snj2!snj1!w-j1K!$W<?5Instr;branch_!sX$2!sXT!vZk<!#Qvg!#Wi$Sym6sh0_rd!#ASE3!#Ba?3!shF!#ArE!#AKE4!$?`8or!#5BZ!$P6-e!v$7!#RG:2!#CoC5Psatz!uo8!sO82!tLN!#OuI1!#9`B1!#8p_9scs!#8qh=!t^%_of_rev!#W073and!t~[!t7,7pins_okI!}Gi!z4fvv!uJc8vb_go!#;Ge8f!soj7rg!so$!#@V_6!#R|$!#llW!sl51!#^?=9is_nonneg!#V}59SatDivModCZ_div!sP&!sW'!#Cn:>pow_pos!sNC:pow!tKJmod!tKJ7div_mo!#JP<=mod!tl$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Gj;:comparison!#Gl=7!sL%e!#6ZJ4!#9Q=3Pol!$cJA3!t6K5!sOK7!#;yE7!#;VD5!#;V75False!#Iua7flat_ok!#I0<s!#_vZ!}Q'sok!t/@fs!#9Oc8!#48%!#5%V!$W?,6acc_in!ska<rng_acc_litZ!#VKx4FRs!#@TN3!tUy3FR!#9:Y7!x$%F7accs_ok!sla8run_acc!$$ih!$q&&5dhuCA!zXc;entry!$wc$!u\a<symexF!#kS%!}H_9sym!$yE%1!#Kyi4!#>B`s!vD$!$b6W!uM8!#5j`3run!$fO=N00!$,<@;bv_unsigned!sPA5bv_eq!#7g`reg!|Q]!wG+_reg!#D?dchang!$Z<Z!sn-sr_pi!$]PZ!uJ&5sr_i!#:Yainv!vyc4s_pc!sh`9mem!#N>^!v-+_log!#~=9x01!#h$;tra!wQb6s!$Yn]!y,,:!$h/$_sub!sqc=symex!#hz$le!#j7<mod!#ky$!#<0{f!#7$i;C3!#3p$7tactics<f_equal_hel!$~Rs?set!#yX/!v=x6SP128H!#z]k=ds6a!%'Y'!s}l9!s}'!$^{g!#>i$!#oBQZ_to_le_byt!#rF=7add_0_r!#e&i3!#BNo9sh_apartS!usK>Riscv!sE+8store!#7V[!~{,>!~{%!su'!#N;2!$6n%e!$6+Ee!$7:A7!$7}%!sMB9and_morph!#7K8!$8g$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$9eDapp!zI<6to_nat!#M6{zd!#7X{z!#]@`!#Fj%1!#{gU7CatExec6w!~F%!$@5oADI_s!#7{~!#7{%:!t6%topS!uy^D!$f9$_!#5O0!$VGp9AF_!w0&!x`Y!$%M$;sub_frang!sobA!so-_later!su`@!su/here!x^y>!vd+!xb%!zsp7DI_eqs!%#:`@!s7$_out!x]g>!st,refl!sr`:in!yPa<BuildTreeLibBcell_write_same_a!vVb!sv-other".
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

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 288, HB1 : sp - 288 + 288 <= 2 ^ 64 |- _ =>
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

Lemma zext32_smallH : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof. intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. Qed.

(* the loop-head registers (HREGSL) and a0 = strstart (var 35), as pins *)
Definition BPINSH : list (Z * expr) :=
  [(8, EAdd (EVar 32%nat) (ELit 212)); (9, EAdd (EShr (EAdd (EVar 32%nat) (ELit 96)) 3) (ELit 2147450880));
   (22, ELit 2147450880); (19, EAdd (EVar 32%nat) (ELit 160));
   (18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (21, EAdd (EVar 32%nat) (ELit 172));
   (23, EAdd (EVar 32%nat) (ELit 152)); (20, EAdd (EVar 32%nat) (ELit 96)); (24, EAdd (EVar 32%nat) (ELit 5888));
   (25, EAdd (EVar 32%nat) (ELit 180)); (26, EAdd (EVar 32%nat) (ELit 5900)); (27, EVar 32%nat);
   (28, EAdd (EVar 32%nat) (ELit 5904)); (15, EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880));
   (2, EVar 33%nat); (10, EVar 35%nat)].

(** * f + 0x290: FLUSH_BLOCK_ONLY's arguments, to the _tr_flush_block call (ret f + 0x2e0) *)
Lemma fb_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs -> getr regs 10 = zw (ds_strstart X) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x28c)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
    /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_huff + 0x2dc)) : word)
    /\ getr R 8 = zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_4 ()) [] "#685p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg0089S1Ef2f1f0O<g009PS1F!s]:Q1DQ1Ef2O8g00:dS1G!sO%5flush!sI$f3O4g00<6S1H!sC%2spf6O3g00=JS1I!uM%=dS1Jf7g00>eS1KQ!vW$?HS1L!vE$!vj$MO1S1Ng00?fS1Og00@BS1PQ15Q1NO2dO3O2g00@eS1Qg00AiS1Rf4O1O1!t;$CES1Sg00C`S1Tg00D<S1UQ1Rf5O1!s_$DZS1V!s7&g00E6S1WQ!tN&!wm&X!s6$1!s%-!s?&YO1S1ZO1S1[O1S1\O2S1]O2O2Q1SQ!t=$ESS1^Q1WQ!sk&2Q!sQ%_O1S1`O2S1aO1S1bg00F0S1cf6O1O2Q1VQ!s2%Q1aO2O2f6Q!x?H!w`&9f8f7O<Q!up$GOS1dg00HPS1e!tS'!s%/1!s+1!s//!s5+2!um/fO1S1gO1S1h!w-$!s$&S1i!s,%j!s</!s9%k!tG:1Q!sT7l!tu=!s/%i!sZ3!s^%mg00Id!v:=O6S1n!v_1g00K5S1og00KRS!s[$dsO1!tO$7O1O2S1qf9f8O;!vl%M1S1r!wPM:f9g00NBS1sf8!yw$O\S1t!s2&Q4S1u!s2&RLS1vf8O1O?!yT$Ig00SdS1wg00TBS1xf8O1Q1x!to&O3!sL%Q!sG$U\S1y!sG%y!sG-IQ1wQ1p!s?%!uQ'O3O2O2!{b$W9S1zQ1>!s%$Sg00WSS1{Q1ep,3RNGg00X[S1|p,2fxf=Q1KQ1<!wa41!x=12!yL4!s%%7O1S1}O1S1~!ww+20!s1,!x=522Q1OO3S23f;g00Y\S24O5Q!t^'0!t^7!tF5!s;2!s/+4O1S25O1S26O1S27!tM3!t[38!t[&9f;Q24O5O4!wG'=Q1J!t\&5Q1N!sN&:O2Q1Qp,1SO1O3S2;!sU9LQ25O1!sZ&<O2S2=Q1Qg00ZoS2>p,1pf:O2!x^/!sf31g!sf+?O2S2@!sf%\?S2Af:!u5$!sb=1Q!~+$2B!sj+C!u-$Q1U!u,%D!sa<3!sY+EO2!y2:!wO'!xL7F!sd&GO3S2H!t5<8O1S2I!sR&J!tk$g00]NS2Kg00]kS2LQ2Kp,1S!tL1!y|-MO2S2N!#7+,!#4y'2OO2S2PO2S2Q!u37!s%A1!s%C[O1S2R!uq3!tH%S!s=7!sE,T!s,%UO2S2VO1S2WO3S2XQ16Q1!zt$Y!#3%$^HS2Zg00^hS2[f0g00_oS2\Q2YQ2EQ!s/&J!s/':!s/'<!s/'?!s/'Cg00`OS2]Q2YO1O3!s$,S2^O2g00`oS2_O3S2`!wp,2f1O2S2aQ1Jf?f1O2O3!#?w$i201rpB1120!#3u$!s$'i211RpB0121O2f0Q1dQ1eQ1kQ1lQ1mQ!#7F2Q1qf;f:O!|M%!#6xM=f<Q1sf;O1Q1t!s,%u!s,%vf;!#6d+Q1wQ1x!s?%!#6Z5Q1y!sB%!#6U6;!#6U6!tvS>f=Q1sf<!tv%!s,$u!s,%vf<!tv4<!tv><!tv;<!tv5Q!#8F,Q!#8A,!#6\'AQ23f?Q!#6p129!s:&!#5T$!#5'-2=Q1QQ!#4a%>!#4a22@!sD$Af>!{G$!s@$!#3b$!~Y%2X!zC$!yp'!yg%C!yg/!yb7!y]/!w9N@f?Q1sf>!w9%!s,$u!s,%v!tn$!w91?!w9>?!w9;?!w97!s{-@!s{>@!s{;@!s{3!x4DEQ23fC!x46C!x4GB!x4<B!x4NG!x4O!v>'B!v>>C!v>;C!v>5!s]-D!s];D!s]1!vsDIQ23fG!vs6G!vsGF!vs<F!vsNK!vsUyfF!ux;G!ux1g00aO!#7<CIfHf=!#K'&bTS2b!sY/fI!sR'fHO8!sK%c_S2cQ1e!sB%fH!vH$g00diS2dfHO1!s5%f@S2e!sM'p!sM,gIS2f!tY+fI!vI$g00hPS2g!sz%g00iTS2h!vd&gfIg00j\S2ip,1pO1Q1qO3!#Q1$kiS2j!uy$A!sw&0O1g00lBS2kQ1@O1S2lO3O1S2mQ!sP'!w>$1Q!s?%!#;/&21x!wH$!wF0!z;%!v22J!v2+I!v2$Q!v,%!s=$fI!yO&dfI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{lDNQ23fL!{l6L!{lGK!{l<K!{lNP!{lN!wQ2L!wQ+K!wQ/M!wQ$L!wQ+L!wQ/M!sV$L!wQ5M!w@+M!wQ3M!wQAO!wQH!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!y=DRQ23fP!y=6P!y=GO!y=<O!y=NT!y=O!w/$P!w/$O!w/+P!w//Q!ti$P!w/5Q!vv+Q!w/3Q!w/AS!w/F!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!x^DVQ23fT!x^6T!x^GS!x^<S!x^NX!x^OdfS!vr/U!tV$T!vr5U!va+U!vr3U!vrAW!vrD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!x=DZQ23fX!x=6X!x=GW!x=<W!x=N\!x=O!vf$X!tL&!vf4Y!vU+Y!vf3Y!vfA[!vfB!t61Z!s}+Z!t63Z!t6A\!t6>!wtD^Q23f\!wt6\!wtG[!wt<[!wtN`!wtO!vQ-\!v@+]!vQ3]!vQA_!vQ@!sh$^!sy3^!syA`!sy<!wJDbQ23f`!wJ6`!wJG_!wJ<_!wJNd!wJOgf`!v<3a!v<Ac!v<>!sf$b!sfAd!sf:!vzDfQ23fd!vz6d!vzGc!vz<c!vzNh!vzQd!v%Ag!v%:fV!#WxOgffQ1sfeO1Q1t!s,%u!s,%vfe!#Wx%g00ldS2nQ1efgg00mgS2o!ti'!#fN$g00noS2pg00oNS2q!s8$omS2rQ1wQ1sff!#v3$11?S2s!s:/O7!vO$!t''12QS2t!t''XQ2p!s%$q!#c[$uQ!sw&t!sc%Q!sr&t!sr93WS2v!sr-!se+u!se1u!se-g014]S2w!sj'5hS2x!sj%!v`&1SQ1v!sX$6!sV%6nS2y!sV$!sH$!sD'4!sD%87S2z!sA23!sA%9SS2{!wrMhfg!sg'<g01:hS2|!sK$!vk&!u~&!uF&!sQ'5!yy/!|7DkQ23fi!|76i!|7Gh!|7<h!|7Nm!|7O!x[$iQ!zO3!yL'!x`'s!tP$!x`+!s5&!yG/jQ!z60!z%-i!z%1i!s`6!y|:!s`0u!s`0w!s`&!yr7i!yr&Q!ym%j!yR+i!ym&Q2z!s<2!vx%!ycNkfj!sb'<Q!y^-i!y^%!s,$!u$$!sL'!y^2!us'k!vU<j!vU1j!vU3k!vU<!s`0u!s`0w!s`&!vU7j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!}3NoQ23fm!}36m!}3Gl!}3<l!}3Nq!}3Tm!xp<l!xp1l!xp3n!xp<m!xp1m!xp3n!xp9m!xp1n!xZ+m!xp-!s<1!xpTofn!sb'!xp0m!xp%!s,$!u$$!sL'5!|E7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{aLsQ23fq!{a6q!{aGp!{a<p!{aNu!{aTq!x4<p!x41p!x43r!x49q!x41r!wv+q!x4-!s<1!x4Tsfr!sb'!x40q!x4%!s,$u!s,%!sL%5!z}0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$u!s,%!sL%5!zAJwQ23fu!zA6u!zAGt!zA<t!zANy!zAO!wP$u!wP9t!wP1v!w:+u!wP-!s<1!wPTwfv!sb'!wP0u!wP%!s,$u!s,%!sL%5!y]-!te$w!tO+v!te-!s<1!teTxfw!sb'!te0v!te%!s,$u!s,%!sL%5!y5H{Q23fy!y56y!y5Gx!y5<x!y5N}!y5O!w$$y!vj+x!w$-z!s<+y!w$W{fz!sb'!w$0y!w$%!s,$u!s,%!sL%5!xe+zf{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$u!s,%!sL%5!xJEp+01@Q23f}!xM6}!xMG|!xM<|!xMMp+01B!xPOzf}!vk+|!vkV!un$f~Q1vf}!vn3}!vn%!s,$u!s,%!sL%5!x8&!t5QA!w&%1vf~!t83~!t8%!s,$u!s,%!sL%5!w~GDQ23!vW$!x%5!s=,!x+A!tn$!x/;!sC%!x2PF!x2O!veQC!uJ%1v!te'!$%|$1<:S2}!sG$O1Q1S!sz&!s6+Q2fg01=QS2~!t1@!t#&BO1O8!v{$!si%!up%g!s3$g01>cS30!s\'O2S31Q1DO!#]82p+01E!#ir@!xs,!ty+t!s0+u!s0+v!s0&!y#IH!y#&F!y#9F!y#JE!y#?E!y#QJ!y#K!sH%f0Q!x;%E!x;2F!x;'Q!x6IE!x6'G!sd%!x6-FQ!w|=H!#npB!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#ko>!y\1G!y\+G!y\+G!y\+G!y\KL!y\&J!y\9J!y\JI!y\?I!y\QN!y\S!wm,I!wmRI!wm'K!uc$!wm/J!wm>L!#p^B!tNKJ!tN'L!tS$!tN/K!tN>M!#mu<!y;1K!y;+K!y;+K!y;+K!y;KP!y;&N!y;9N!y;JM!y;?M!y;QR!#3qT!w[KL!w['N!tf%!w[-N!w[>P!#rRAp+01O!sf>Q!#rR:!xA1O!xA+O!xA+O!xA+O!xAKT!xA&R!xA9R!xAJQ!xA?Q!xAQV!xAU!vs$Q!vs>T!vsIR!vs+R!vs+R!vs+RO1O5g01?@!#@RB!$kf'ra!#@_-,2HHO<!vC$SQ1TQ1D!sD$O2Q1T!sN&!$Y0&2RO1S32O2S33O2S34O2S35!sa-Up,1SO2S36Q1T!$Z67!$_m'!s+'25O1S37O1S38!wY$!s$-S39O2S3:Q!t=%;O2S3!tx+VQ1U!#n0'O2S3=!tB%!#nD,o!u-$!$Jf'2S3>O2!ss&?O2S3@!u2/!#dp'!uq$!sp$!#e%&!s^+O2S3A!s[1v!s[3v!tM1y!tM-B!sm-C!sm1i!sm3!#yn,!s[,D!s[1x!s[3!s7&!w:4YO1S3EO1S3FO1S3G!v|%H!t$-I!t$/g01@[S3J!yU$!t--!s8+Q2Kg01AaS3Kg01BAS3LQ1wg01BaQ1v!uh'!uj$MO1S3Ng01D<!sA/S3OO2S3PO2S3Q!tT+R!tQ/EYS3S!tQ-V!tQ$!s8'!#`u$g01F^!tA3TO2S3U!s{+VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]!#5_$35Q3]!#4PFY!#4P%W!#4P8W!#4PIV!#4P>V!#4PP[!#L_M!u^&SQ3<Q3\!ugG]!ug&[!ug9[!ugJZ!ug?Z!ugQ_!ugO!u^%SQ3@Q3[!ugGa!ug&_!ug9_!ugJ^!ug?^!ugQc!ugO!u^%SQ3AQ3Z!ugGe!ug&c!ug9c!ugJb!ug?b!ugQg!ugO!u^%SQ3CQ3Y!ugGi!ug&g!ug9g!ugJf!ug?f!ugQk!ugO!u^%SQ3DQ3X!ugGm!ug&k!ug9k!ugJj!ug?j!ugQo!ugO!u^%SQ3IQ3W!ugF21!ug&o!ug9o!ugJn!ug?n!ugP23!ugO!u^%SQ3RQ3V!ugG5!ug%23!ug8!s=&!ugD22!ug>22!ugQ7!ugORQ3Vg01H7!#FJdTQ1UQ1E!#@I$1EQ1DO2O2g01IK!t'i!sN'O2S3^Q1T!s6'Q1L!%#E$3_O2S3`!tC$Jc!tC]A!tC'g01L9S3aQ31!#Hl611Q!#Gn$bO1S3cO2S3dO2S3e!tP$ML!tPU!#Ds0!%'5+O1S3f!tl0g01NhS3gQ!#br&3fO2S3h!s-&i!{+$gp,!sP$P9S3jO2S3k!s=%!#I$+3>O2S3l!s='!#HM-S3m!s='!#H/&3BO2S3n!s='!#GW-S3o!s='!#G9%g01Q=S3pO2S3qQ3g!#FJ,!#E[$rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3x!#DO%iQ3x!}@G=!}@&;!}@9;!}@J:!}@?:!}@Q?!}@O!u^%SQ3kQ3w!ugGA!ug&?!ug9?!ugJ>!ug?>!ugQ!$y7N!u^&SQ3lQ3v!ugGE!ug&C!ug9C!ugJB!ug?B!ugQ!$vjN!u^&SQ3mQ3u!ugGI!ug&G!ug9G!ugJF!ug?F!ugQ!$u^N!u^&SQ3nQ3t!ugGM!ug&K!ug9K!ugJJ!ug?J!ugQO!ugO!u^%SQ3oQ3s!ugGQ!ug&O!ug9O!ugJN!ug?N!ugQS!ugO!u^%SQ3qQ3r!ugGU!ug&S!ug9S!ugJR!ug?R!ugQW!ugOqQ3r!t2$Q!%N+<!#=@$+02U!$|w%1RES3yp+02VO!$|b$1S\S3zQ1e!s;$p,1SQ3j!um%!s=,!#=</!sB4t!sB>!#=F,!sB4!#=K,!sB4!#]c&3p!sB%1w!s%$T!#=Q+f1O2S3{!#]4$!%9D%3|Q3QO2S3}!#aZ$f2O2S3~g01TiS40!t,&[f4f3O4!w,%S4!#eV+000i234len'!wD$3i242P!s2%4!vL%V5S42!tu+!#|t'EO2S43Q30!w9%O2S44O!sY&WES45!w9,!uA-S!uA/46!s:$|Q3UO2S47Q!tg1!t_%!tY/XaS48!we5!z+$!s?+!$\p0!s?,!#A8/3!#e$%3TO2S49!sK&W!#_V,3T!zU'!zO1!s$/!}'GZ!}'&X!}'9X!}'JW!}'?W!}'Q!$mzN!|I%X!x6%!zm+Y!|D9Y!|D>Y!|D>Y!|D>Y!|D>Y!|D;3{Q3}Q3~Q!{h+^!{h1:!z#>Q!{U+YQ43Q!{=&Q!{8%Y!{8/46Q47Q!ssB8!v853!s?0!zo9Y!zo3!zd+Z!zdT!vQ-Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$1;!x$HZ!x$5Z!x$6;!x$EZ!x$;Z!x$;Z!x$<[!x$P!#3dF^!#3d%\!#3d8\!#3dI[!#3d>[!#3dP!$ujN!x~+\!zU9]!zU>]!zU>]!zU>]!zU>]!zUMb!zU1<!zUH]!zU5]!zU6<!zUE]!zU;]!zU;]!zU<^!zUR!vO-^!wg>^!wg>^!wg>^!wg>^!wgMc!wg1=!wgH^!wg5^!wg6=!wgE^!wg;^!wg;^!wg<_!wgN!#3<Fb!#3<%`!#3<8`!#3<I_!#3<>_!#3<Pd!#3<V`!z<>a!z<>a!z<>a!z<>a!z<Mf!z<1>!z<Ha!z<5a!z<6>!z<Ea!z<;a!z<;a!z<<b!z<P!vM-b!wI>b!wI>b!wI>b!wIMg!wI1?!wIHb!wI5b!wI6?!wIEb!wI;b!wI;b!wI<c!wIL!~]Gf!~]&d!~]9d!~]Jc!~]?c!~]Qh!~]Wd!yv>e!yv>e!yv>e!yvMj!yv1@!yvHe!yv5e!yv6@!yvEe!yv;e!yv;e!yv<f!yvN!vK-f!w'>f!w'>f!w'Mk!w'1A!w'Hf!w'5f!w'6A!w'Ef!w';f!w';f!w'<g!w'J!}yGj!}y&h!}y9h!}yJg!}y?g!}yQl!}yWh!yX>i!yX>i!yXMn!yX1B!yXHi!yX5i!yX6B!yXEi!yX;i!yX;i!yX<j!yXL!vI-j!ve>j!veMo!ve1C!veHj!ve5j!ve6C!veEj!ve;j!ve;j!ve<k!veH!}=Gn!}=&l!}=9l!}=Jk!}=?k!}=P30!}=Wl!y:>m!y:L32!y:1D!y:Hm!y:5m!y:6D!y:Em!y:;m!y:;m!y:<n!y:J!vG-n!vGM3!vG1E!vGHn!vG5n!vG6E!vGEn!vG;n!vG;n!vG<o!vGF!|YF32!|Y%30!|Y8!s=&!|YEo!|Y?o!|YQ4!|YV30!xtM6!xt1F!xtG31!xt431!xt6F!xtD31!xt:31!xt:31!xt;32!xtFg01Z5!#30&g01[Og01[j!s8'!|\$g01]<!s83^J!s\-_OQ2\g01`eS4Gg01aig01bmQ1<g01cSO2O1Q2]Q4GO1O3!vD$g01d`!sw%1g01f9!s2&!td%fIO3!uZ$g01gQS4H!t:-hSS4I!%NN&!s%/uO1S4JO1S4KO1S4LO1S4MO1S4NO1S4Og01icS4PO5Q!sv,Q4PQ!sA$k3S4Q!$z2&!sF+3Q4IQ4OQ!s\13!s\%Q4QO!$aBF37!|T&5!|T95!|TI34!|T>34!|TQ9!|TN!un+5!v+86!v+-!v<%!&L|5!u}$!|,&!s_'8Q2K!#zY+!&9q4}O1S4RO1O1S4SO1S4!&8`$4UO2S4V!sX-!xS$WO1S4XO1O2S4YQ4O!$@j'5!tC5!sd0gO1S4ZO1S4[O1S4\O2S4]Q4O!&;n&!s%O!&:r@!s$%S4^!tb>:O1S4_O2S4`!tR'YO1S4a!sZ:2IO2S4bQ4OQ2O!s~=!uW%cO2S4d!ws$!sv<MO2S4e!sv$KQ!&?@54XO1S4f!u@%gO2S4hQ2PO2S4iQ2!wa$j!tU>T!wg%k!t-=!s%2!$e$$S4lO1S4m!vd/nO2S4o!tJ&p!tJ&q!tJ:!tx%r!tE>!x-$!t01sO2S4t!t0&u!t0&v!x'>9O1S4wO2S4x!w'@1!&I#18O1S4yO1S4z!tL&2S4{!t{$U!siC27O1S4|!s\'}!uY%!$i+94lO!zH0~O2S50!ttJMO1S5!se,2S52!vn@26!t7+53O2S54!vi%55!vi%56!tGGZ!sg%7!tB'8!~:$1S!sb:3HO2S59!tg$N!t-F2BO1S5:!uJ,;!uJ@!uv,S5<O2S5=!uJ&>!uJ&?!tB@4[!sa%@O2S5A!wq-!s8%B!|H>|!tm%C!tm,5B!tJ&D!tJ&E!se>f!se%FQ4OQ54!sO>S!sO%G!{#$t!uD>;O1S5!w4$!#8c$h!#8c-!sO-3GO1S5JO2S5K!z[81Q!wF+1S5LO2S5M!%[+0!s$=!#<mF<!#<m%:!#<m8:!#<mI9!#<m>9!u5$!#<mK>!#<mV:Q!#:w>;Q!#:T$!#9T3;Q!#9A$!#4<3;Q!#9-9;Q!#8s9;Q!#8h$!#813;Q!#7y$!#6~3;Q!#6s$!#653;Q!#5z9;Q!#5P9;Q!#53$!#4^3;Q!#47$!#3V3;Q!#34:;Q!#3%9;Q!~_%!}~4;Q!}f%!}Z4;Q!}J%!}44;Q!||:;Q!|l:;Q!|Y7;Q!|F%!{{O!s{-<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-<<!y-;<!y-;<!y-;<!y-;<!y-;<!y-;<!y-8<!y-R!#6%F@!#6%%>!#6%8>!#6%I=!#6%>=!#6%PB!#6%V>!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[<?!{[;?!{[;?!{[;?!{[;?!{[;?!{[;?!{[8?!{[T!sy-@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk<@!xk;@!xk;@!xk;@!xk;@!xk;@!xk;@!xk8@!xkP!#5FF!%Tc%3!%Tc83!%TcI3!%Tc>3!%TcP3F!#5FVB!{@;C!{@;C!{@;C!{@;C!{@;C!{@;C!{@;C!{@;C!{@;C!{@;C!{@<C!{@;C!{@;C!{@;C!{@;C!{@;C!{@;C!{@8C!{@R!sw-D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP<D!xP;D!xP;D!xP;D!xP;D!xP;D!xP;D!xP8D!xPN!#4hF!%\L%3!%\L83!%\LI3!%\L>3!%\LP3J!#4hVF!z};G!z};G!z};G!z};G!z};G!z};G!z};G!z};G!z};G!z}<G!z};G!z};G!z};G!z};G!z};G!z};G!z}8G!z}P!su-H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x5<H!x5;H!x5;H!x5;H!x5;H!x5;H!x5;H!x58H!x5L!#42F!%bz%3!%bz83!%bzI3!%bz>3!%bzP3N!#42VJ!zb;K!zb;K!zb;K!zb;K!zb;K!zb;K!zb;K!zb;K!zb<K!zb;K!zb;K!zb;K!zb;K!zb;K!zb;K!zb8K!zbN!ss-L!wr;L!wr;L!wr;L!wr;L!wr;L!wr;L!wr;L!wr<L!wr;L!wr;L!wr;L!wr;L!wr;L!wr;L!wr8L!wrJ!#3TF!%i;%3!%i;83!%i;I3!%i;>3!%i;P3R!#3TVN!zG;O!zG;O!zG;O!zG;O!zG;O!zG;O!zG;O!zG<O!zG;O!zG;O!zG;O!zG;O!zG;O!zG;O!zG8O!zGL!sq-P!wW;P!wW;P!wW;P!wW;P!wW;P!wW;P!wW<P!wW;P!wW;P!wW;P!wW;P!wW;P!wW;P!wW8P!wWH!~vG!%op%3!%op83!%opI3!%op>3!%opP3V!~vWR!z+;S!z+;S!z+;S!z+;S!z+;S!z+;S!z+<S!z+;S!z+;S!z+;S!z+;S!z+;S!z+;S!z+8S!z+J!so-T!w<;T!w<;T!w<;T!w<;T!w<;T!w<<T!w<;T!w<;T!w<;T!w<;T!w<;T!w<;T!w<8T!w<F!~@GX!~@&V!~@9V!~@JU!~@?U!~@QZ!~@WV!yi;W!yi;W!yi;W!yi;W!yi;W!yi<W!yi;W!yi;W!yi;W!yi;W!yi;W!yi;W!yi8W!yiH!sm-X!vy;X!vy;X!vy;X!vy;X!vy<X!vy;X!vy;X!vy;X!vy;X!vy;X!vy;X!vy8X!vyD!}bG\!}b&Z!}b9Z!}bJY!}b?Y!}bQ^!}bWZ!yN;[!yN;[!yN;[!yN;[!yN<[!yN;[!yN;[!yN;[!yN;[!yN;[!yN;[!yN8[!yNF!sk-\!v^;\!v^;\!v^;\!v^<\!v^;\!v^;\!v^;\!v^;\!v^;\!v^;\!v^8\!v^B!}+G`!}+&^!}+9^!}+J]!}+?]!}+Qb!}+W^!y3;_!y3;_!y3;_!y3<_!y3;_!y3;_!y3;_!y3;_!y3;_!y3;_!y38_!y3D!si-`!vC;`!vC;`!vC<`!vC;`!vC;`!vC;`!vC;`!vC;`!vC;`!vC8`!vC@!|NGd!|N&b!|N9b!|NJa!|N?a!|NQf!|NWb!xp;c!xp;c!xp<c!xp;c!xp;c!xp;c!xp;c!xp;c!xp;c!xp8c!xpB!sg-d!v$;d!v$<d!v$;d!v$;d!v$;d!v$;d!v$;d!v$;d!v$8d!v$>!{pGh!{p&f!{p9f!{pJe!{p?e!{pQj!{pWf!xU;g!xU<g!xU;g!xU;g!xU;g!xU;g!xU;g!xU;g!xU8g!xU@!se-h!ue<h!ue;h!ue;h!ue;h!ue;h!ue;h!ue;h!ue8h!ue<!{:Gl!{:&j!{:9j!{:Ji!{:?i!{:Qn!{:Wj!x:<k!x:;k!x:;k!x:;k!x:;k!x:;k!x:;k!x:8k!x:>!sc-l!uI;l!uI;l!uI;l!uI;l!uI;l!uI;l!uI8l!uI:!z[F40!z[&n!z[9n!z[Jm!z[?m!z[P42!z[Wn!wv;o!wv;o!wv;o!wv;o!wv;o!wv;o!wv8o!wv<!sa,40!u-:40!u-:40!u-:40!u-:40!u-:40!u-740!u-8!y|G4!y|%42!y|8!s=&!y|D41!y|>41!y|Q6!y|V42!w[;3!w[;3!w[;3!w[;3!w[;3!w[83!w[:!s_-4!tk;4!tk;4!tk;4!tk;4!tk84!tk6!yFG8!yF&6!yF96!yFJ5!yF?5!yFQ:!yFW6!w@;7!w@;7!w@;7!w@;7!w@87!w@8!s]-8!tP;8!tP;8!tP;8!tP88!tP4!xhG!$t|%4!$t|84!$t|I4!$t|>4!$t|P4!$t|V4:!v};!$pF:4!$pF:4!$pF74!$pF4!s[0!$kM:4!$kM:4!$kM74!$kM2!x2G!$k,%4!$k,84!$k,I4!$k,>4!$k,P4!$k,V4>!vb;!$fT:4!$fT74!$fT2!sY0!$a[:4!$a[74!$a[0!wTG!$a;%4!$a;84!$a;I4!$a;>4!$a;P4!$a;V4B!vG;!$\b74!$\b0!sW0!$Wi74!$Wi-!vvG!$WI%4!$WI84!$WII4!$WI>4!$WIP4!$WIV4F!v+8!$Rp-g01l?p!&?c%g01mRp!&VgR!&VK'HO<O!+??%g01nfS5!+3z%IO2S5OQ1UO3g01oF!sp&3HWF!x,%1T!%5P0;!v:$1S5PO1S5Q!&xT-!sR$!s5'Q!%<&75P!se%O1S5!%A{$5!%29%TO2g020U!tO;3O!+AB-!+ea$!s5'!&ZI%4wO2S5UO2!sq$1d!sq8UQ3O!se%3O!s^'_O2S5V!s^&32!w,^Q2q!'jz'1Og024IS5Wg024eS5Xg025PS5Y!sL-!u@&U!uZ'O2S5Zg025hS5[g026MS5\Q1wQ5YQ3KQ1Vg026lS5]Q2qQ1Ug027NS5^Q1wQ1UO2S5_!tN,!vT&!sD&!t-,`O<Q2]g027hS5aO1g028TS5bQ!s3&94S5cQ1w!s3%RS5d!s3':0S5eg02:TS5f!s;';?S5gg02;^S5hQ5hg02<>S5ig02<^S5j!z2$2=IS5k!tu,lg02=lS5mQ!s<&!tm,nO4g02>SS5oO7g02?3Q!t;&Q5iO2S5pg02?Uf0f2Q5^Q2Zg02@GS5qO2S5rQ1I!s9&gf0f2O2Q5qO3dg02A!%RV$Uf1O3O4S5si254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q5Zf0i287__arith!s<$8O4i297liafas!sO%9Q1OQ5WQ5XQ5Y!'px+pQ4OO1S5t!xa&!{:'L!%Jr$5uO2S5vQ5[Q!x_1Q5]!xA5`Q5tQ5u!xJ&5uO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q5e!vg,gQ!wr$Q5iQ!wh$Q5nQ!wS+!sv$4Q5oO7Q5pQ5s!v@%!v4%!v''vf0!ux'!um%O@g02B2g02C9S5wg02CUS5x!%Vk$O2S5yQ2qg02D5Q3f!|f%2sp!|k1O6S5zg02EHS5{!%WM%1UQ1UO4S5|O4Q5wQ5y!v-+5zQ5|O4O2!#8h$!+u&,p+04O!#8--!#7Q$PQ!+c2%Q5MO1S5}!sI7!+ck$5u!+cc$5~!sW&EO1S60!sW=1LQ26O1S6!+eV%62!s_%2UO1S63!s_@1~O1S64!s_&5!s_%4hO1S66!s_@4RO1S67!s_&8!ty&?O1S69!s_@51O1S6:!s_&;!s_&=O1S6<!s_@37O1S6=!s_&>!uZ&NO1S6?!tyAWO1S6@!s_&A!t@&BO1S6B!s_=4c!sW&!+iw%4oO1S6D!vlA!vW$E!s_&F!t8&4O1S6G!v3A:O1S6H!s_&I!t@&tO1S6J!t@A1Q!&b2$S6K!sd&LO!+n#-!vo?FO1S6M!s]&N!t|&0O1S6O!tCAZO1S6P!s_&Q!s_&!zA$R!#>+%!s\4X!sT&S!uR&VO1S6T!+dS&!s$7!#BsFR!#Bs%P!#Bs8P!#BsIO!#Bs>O!#BsP!+J{N!vH/R!#3$$!~x7SQ!~j$!~b7SQ!~L$!~D7SQ!~-$!}~7SQ!}h$!}`7SQ!}J$!}B7SQ!}+$!||7SQ!|f$!|^7SQ!|P$!|H7SQ!|2$!|&7SQ!{l$!{d7SQ!{IBSQ!{3$!{'7SQ!zm$!ze4SQ!zW$!zOC!ss1T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]=T!w]CT!w]=T!w]:T!w]E!#3+FV!#3+%T!#3+8T!#3+IS!#3+>S!#3+PX!#3+YV!z2=W!z2=W!z2=W!z2=W!z2=W!z2=W!z2=W!z2=W!z2=W!z2=W!z2CW!z2=W!z2:W!z2G!sq1X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@=X!w@CX!w@=X!w@:X!w@C!~JG!&hZ%4!&hZ84!&hZI4!&hZ>4!&hZP4\!~JZZ!ym=[!ym=[!ym=[!ym=[!ym=[!ym=[!ym=[!ym=[!ym=[!ymC[!ym=[!ym:[!ymE!so1\!v{=\!v{=\!v{=\!v{=\!v{=\!v{=\!v{=\!v{=\!v{C\!v{=\!v{:\!v{A!}hG!&f^%4!&f^84!&f^I4!&f^>4!&f^P4`!}hZ^!yP=_!yP=_!yP=_!yP=_!yP=_!yP=_!yP=_!yP=_!yPC_!yP=_!yP:_!yPC!sm1`!v^=`!v^=`!v^=`!v^=`!v^=`!v^=`!v^=`!v^C`!v^=`!v^:`!v^?!}-G!&dP%4!&dP84!&dPI4!&dP>4!&dPP4d!}-Zb!y3=c!y3=c!y3=c!y3=c!y3=c!y3=c!y3=c!y3Cc!y3=c!y3:c!y3A!sk1d!vA=d!vA=d!vA=d!vA=d!vA=d!vA=d!vACd!vA=d!vA:d!vA=!|LG!&b?%4!&b?84!&b?I4!&b?>4!&b?P4h!|LZf!xn=g!xn=g!xn=g!xn=g!xn=g!xn=g!xnCg!xn=g!xn:g!xn?!si1h!u|=h!u|=h!u|=h!u|=h!u|=h!u|Ch!u|=h!u|:h!u|;!{jG!&`0%4!&`084!&`0I4!&`0>4!&`0P4l!{jZj!xQ=k!xQ=k!xQ=k!xQ=k!xQ=k!xQCk!xQ=k!xQ:k!xQ=!sg1l!u_=l!u_=l!u_=l!u_=l!u_Cl!u_=l!u_:l!u_9!{0G!&]{%4!&]{84!&]{I4!&]{>4!&]{P50!{0Zn!x4=o!x4=o!x4=o!x4=o!x4Co!x4=o!x4:o!x4;!se050!uB<50!uB<50!uB<50!uBB50!uB<50!uB950!uB7!zNF5!&[p%5!&[p85!&[pI4!&[p>4!&[pP54!zNY52!wo=3!wo=3!wo=3!woC3!wo=3!wo:3!wo9!sc14!t}=4!t}=4!t}C4!t}=4!t}:4!t}5!ylG6!yl&4!yl94!ylI53!yl>53!ylQ8!ylZ6!wR=7!wR=7!wRC7!wR=7!wR:7!wR7!sa18!t`=8!t`C8!t`=8!t`:8!t`3!y2G:!y2&8!y298!y2J7!y2?7!y2Q<!y2Z:!w5=;!w5C;!w5=;!w5:;!w55!s_1<!tCC<!tC=<!tC:<!tC1!xPG>!xP&<!xP9<!xPJ;!xP?;!xPQ@!xPZ>!vpC?!vp=?!vp:?!vp3!s]1@!sx=@!sx:@!sx/!whGB!wh&@!wh9@!whJ?!wh??!whQD!whZB!vM=C!vM:C!vM1!s[1D!s[:D!s[,!w$GF!w$&D!w$9D!w$JC!w$?C!w$QH!w$ZF!v0:G!v0,g02Eh!sR$p!$Ot&+05Ep+04i!$Tk,5FQ2NQ4OQ1c!sF$!+Of$2GB!su$!sa/Fp+04j!sa/GQ5BQ4O!&ve'!s`$HW!sq&GO1!$Jr%1w!$I\2g02IhS6UQ1wf1O2S6VQ!$Nn+JFS6W!$Ik6g02JjS6X!$J/8!$JF=g02KNS6Y!s1%L1S6ZQ1w!$O'&XO2S6[Q10Q1_O1O3S6\O2g02LTS6]g02M;S6!$QD$3O2S6_!$K''!$K`>6_Q5mQ6\!sS&O7Q2kQ5hO1Q!u6VQ!u1$Q!u+%!ty%2R!ty%`O2Q6]Q!tdQ`!td+O8!$MB:i2:4__x1!z@$:!uu$!$W2$bf0O2Q1Vf0!->N%!s?'^Q33!'nx$Q1Vf1!+MG%!{B-:f0!y2&IO1p+05BO2!$NL$i2;;!$QD%_de!$R$$;!~g,wg02M^S6aQ5HQ5N!yw/WQ1XQ5HO2S6bO2S6cO2!sE,!}\,wQ5NQ6cQ5V!xI$NfS6d!sN-!sP'TQ1UQ!sj%VQ6cQ6b!}?'!so,!tT2HO1!sM$S6e!tI+H!tI5e!tI$Q!tD+H!tD4e!tD&e!tD+!#5'F!+#|%5!+#|85!+#|I5!+#|>5!+#|P5O!#5'Q!vq4J!vq&!vn+J!vn4!sR+K!wE+f!w$2K!w$4f!w$&f!w$-!sz7L!sz+g!sz2L!sz4g!sz&g!u$+!wzE!+&7%5!+&785!+&7I5!+&7>5!+&7P5S!wzT!vO/N!vO&!vL2N!vL3!sW+O!w$+h!v^&h!v^&g02P7Q1Rp+05PO1!sV&P!$bR$!#;0$QQ30!sH-!s{+P!yM+O1Q1Qg02QHS6i!sT1!sv-!tl%g02RY!s=&QO!'31&!xK%d!s>/S6j!tz&jQ!$eN'So!t&&R!#;4=Q!#:}+Q!#:x8!#8cW5l!#8H/S6k!#8KG!#9;,1[O!'2c$!sf%l!#:DD!t2V:!t2-!#9g>!#9_3Uf0O2S6m!#9b%]O2S6nO!#9e'U!#>x$o!#9c$!wX%!#9c2!wa$T!#9c$N!#9c&!#9T+!{/$2L!yY$!x7/!{,%!{7+!s?+!yD$US!{e3S!{4+p!sW$S6q!u=$!#:X%UoS6r!sT,T!sT+sQ4^O2f0O3i2<1z!uw$<g02VMS6t!v`$!sn,f0Q5NQ6s!u_%3!sR%!$dx%6qO2Q6rQ6pg02VkQ4_O1!z\$WIQ6pQ4_!zX&!$eA`!z+$!#Ai$4_!$eAD!|Q%4_O2S6u!$eL&!$eJ%3O6!|k,S!|k%vf4O6!#8^&r!u-$^O2Q6v!w;$Wl!#EJ%U!#F,/T!~^/T!#>N'1oQ2IQ3K!$i3$6wO2O2S6xO2S6yf>!vT'yO2O8Q1zQ5b!-0q$6zQ6z!#6M&?Q6zO1S6{g02Y6S6|!tO&VQ6?Q4OO4g02Z6S6}Q6z!zg%~!#H[%wg02ZXS70f0!tm/U!#4M&3O2i2=2bs!x3$=!wp$[U!sL-1U!s:$\7S71!-Yt$!s@/!vx&!s;+!sR%[S72!sO2O3Q!s:+V!sc'2ZQ!s{/W!s{7W!#6l$!#:gD!+fE%5!+fE85!+fEAZQ1wf2Q1UQ!+pu-!y-+!+f>$2n010!s#$20000!#;76!#81-Z!#81'Z!#81+!#;KJ!+g%L!v`-X!ww,]8S73g02]YS74g02^aS7!'CW%5Zg02_gS76p+05\g02`kS77Q1wQ2\Q1wp,1S!s0%Q4V!s9'!+UX%!s=%!uV%YO1!s6&!yn+Y!#3V&78Q2]!}u$!-ME+g02aHS79!s0$bOS7:g02cRS7;O4S7<O3S7=g02dVS7>g02e^S7?g02ffS7@g02gnS7A!'Cg6!s%U5tO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7Yg02i6S7ZQ2MO1O2S7[Q2OO2S7\Q2U!tl$qO1Q7Z!-Ve$4S7]Q2\Q!x0$j>S7^Q2_g02kF!sI'!sQ/_!sQ%Q7>Q7YQ2MQ4OQ!vP2!tT%`O1S7aO1S7bO1S7cO1S7dO4S7e!sh'^Q5qg02l8S7fg02ljQ5HQ7dO2S7g!tA/hQ2]Q74O1O3S7iO3S7jO3S7kg02n2S7!#6#&!+47%9Q2N!'QW$1OQ5Wp-0Q!#@/n6kg02oGS7m!sE7f3O6S7nO7S7o!#?@+k!#>BBi2>4__p!#Q1$>S7p!u+&1SQ6mf!x1$qQ6o!#>'-!s+$>S7rf0Q3;p,1Sp+041O3!#>1-S7s!#;Pi!$yk'39O2S7t!#;SC!+AC$9O2!#;P0S7u!w^+!s%%!u^$!#X~6okS7vQ1wQ!s+%!u$&f2!s6&!#YB$2O2S7wf2!sE'O4O4f!uU+O4S7x!xWBg030I!xpO!xh:4O6S7y!#Z4A30mS7z!u5$_Q7tO3S7{!#?L+2UO2S7|!#Y8+!tPQ5O6S7}!x9A!t=%!#F,-3b!#F,0!#G8,!#I0m!%+l'2!s%O!'LpQ5!-`{7!s$OS7~O2S80Q6]g031PS81!vH$!#^L$MO2!{l'fO2S82!#Ji+83!w\;6O6S84O7S85!vx+!wiR57!wi/8!#3TD?4__x!#=S$?!#3Z$i2@4__p!s:%@i2A4__p!#G{$A!}A2g0323Q1Sf!,-4%f0!~S%86!z_$O2Q1Sf3Q1TQ86Q3dO!#VV+TQ7~Q30f2!v>$O2S87f5O!sm'2!sm$!+k6+!uL$!#L1-!#520?!#58$!s+$@!s+$Af0Q3eQ1TQ3ap,1SO2Q36!%,t&Sp+03Mp+03UO7!#5Z/88!#Q^H!#c+V_Q6]Q!~/+!}|&MO2S89O3S8:!y5+;!soA8:Q5mQ7{!~Y,!#PBHf0!wg%!tB%<O2S8=Q1VQ8<Q86!v{&12:f0!#sA$!v6/O:S8>Q1zQ!#I{-6{Q!#In'[Q1QQ2Kg032MS8?Q!#CP$]Q!#CKUZ!#CK4Z!#CK&8@!#CK4Q79O3Q7:Q7;O4S8AQ7\O2!z<%!-$c'O4Q!#KG+Q!#KB%8?Q8A!#>z'2O3!#FA%=O2eQ!#Eq+Q7<Q7]O4eQ73Q74Q7=Q7_Q7jQ5_!sv&8?!sJ$!so'S8BQ8BO3!sk4_!sk1eQ7if4!vtF!tx'YO2!x'$O1Q4O!uI?d!uDBe!tW1!#Aj'!#A</!#<Y%\Q5ag033QS8Cg034=S8D!~W%4fS8E!x=$JO2S8FQ!s?$Q!s:%2uO2S8G!s4'qO2S8H!#HB$35OS8IO2!|o'O3!|q+!#=Z63!#=Z/3O2S8Jf3!#=Z-S8Kf1Q7wO4S8L!#C1B!}ZA!#7b$!-s{%2S8MQ5mQ5l!#@P&!#;4A!~^Bg036;S8NQ8M!~J+O!#<0Y83Q7}O7S8P!#8wH!#\i$!u@+O8!#8iD!#8a$i2B4__x!#8M$B!#8o$!y801Vf!#S+&IQ1wf1f2O3S8Q!#84/4!#84%f5O2S8RQ1Vf3!s[$!#7w1!#7}6B!#8'$f0Q3e!'eZ%!~t$[O1!#j:2[!#3/'SO2f2f@!#82%S8T!#4}-Q1V!}k'gO2Q8B!|26hO4eg036bS8U!|7%O2O6!s$%g037CS8V!sW/!#Kn%]Q7kO3O4S8WeQ8Wg038JS8X!sB$!t/'[Q8AO3!sX'h!s/'!#LZ'!#MM']!#L;+O3O3S8YO3S8Zf0O4Q!tL+[Q8AQ8ZO4S8[eQ8[g039XS8\!#g7&Jp+05^Q2!}[$]!%4t65^Q5~O2S8^Q60O3S8_!sG562O2S8`Q6!tV$a!sG6!xH$bQ66O3S8c!sG68O2S8dQ69O3S8e!sG6;O2S8fQ6<O3S8g!sG6>O2S8hQ6?O3S8i!sG6AO2S8jQ6BO3S8k!sG6CO2S8lQ6DO3S8m!sG6FO2S8nQ6GO3S8o!sG6IO2S8pQ6JO3S8q!sG6LO2S8r!$0P,S8s!sM6NO2S8tQ6OO3S8u!sG6QO2S8vQ6RO3S8w!sG6SO2S8xQ6TO3S8y!sG52:O2S8zQ1Q!#<H%!$qa%S8{Q5WO2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2f{Q8\Q8_Q9:fw!s1$aQ99fs!s1$cQ98fo!s1$eQ97fk!s1$gQ96fg!s1$iQ95fc!s1$kQ94f_!s1$mQ93f[!s1$oQ92fW!s1$qQ91fS!s1$sQ90fO!s1$uQ8~fK!s1$wQ8}fG!s1$yQ8|fF!s1${Q5Wp+05VQ1OO4!s$AS9!#_o,8]Q1QQ!#@['^!#@[V[!#@['8S!#@IB9<Q7@Q7YQ7ZQ5LO!wO$!%eP38^!tc&!sT&?!sZ-@!sZ%>!#Z_$9?Q7Z!%K0$9@O2S9!%an38`!sr,9@!sD4b!t81!t2$4g!t2%!,&$38d!tf=<!sZ%C!tf$!t8$S9D!sg4f!t[-!$2d38h!t,-!$z-38j!sb-!,-T38l!u?7n!tc%!%a'38n!sT65!#>M$9!,&-38p!t&7!,V@$9G!sT4r!sT-!&W@38t!sr7~!sr%H!sT4v!w739F!w#/!'-k38x!sW-AQ7`O1S9!$$h3!#36$!sL,bO1S9!-ra&5W!#fp0!s$5S9LeQ9Leg03:3S9MQ9<!#4;%\Q5x!#Df$;;S9NO2S9OQ!%U#$9NQ2IQ9=O4Q2\Q!s=/5uQ9A!s=561Q9@!s=64Q9B!s=67Q9D!s=6:Q9C!s=6=Q7[!s=6@Q9>!s=54cQ9E!sT6EQ9F!s=6HQ9G!s=6KQ7Y!s=6MQ9H!s=6PQ9I!s=51XQ9J!s=6NQ9KO4Q2]Q9OO!/8;/!s$7S9PO3S9QeQ9QQ8!,T4$6Q1!,$6$!#Z1S!s%~!s%&!#uv$!#ZD?9!#[/d9SO1S9TO2S9UO2S9V!|>$!$%?&4VO2S9WQ1VQ4VQ!sM%XO2S9Y!sM&3^!v`$!,EI,fO1S9ZO2S9[O2S9\!sv0!#90$\!~V%]Q1V!s8,Q1LQ9RO1S9^O2S9_O2S9`!sc0!#G1'\!#G1&9aO2S9bQ1VQ9a!x2&9!#yM$9cO2S9dO2S9e!#>Q$9fO2S9gO2S9hO2Q8\Q36Q9U!#Xc%7pQ!#gj14!#gj0!#jex7n!#^CG!$<f+S9i!#M+Ok!|;$!x#$j!#NX&9k!#M6G!#Lz'Sf1!#]}&3!#5`$l!#M1$9T!$&X0!#L<+6!vd:O4S9mQ8\Q9YQ9h!s/$WQ9X!v{y!#\Y@!$A517nO7S9n!v{I!$%J$!#dC%!#^/&4UO2O3S9o!#Q?'!w'PQ1TQ3ff0O!,3F$9p!{]&30f1!t&$S9q!w5;4!%g+'8!zt~!ztL!#aF$!zt0r!vwI9oQ5mQ!zi+!zfWf0!ze+s!~x$q!zf=!w9$!vZ$O2S9t!vd;O4S9u!zk$\Q9gQ8\Q3^Q9[!#3A2`!%v''+03Y!wO~!wOR!#kr%!$12+!#[5,!#3JLZ!se,!w\Z_O2O!$IY%9Z!{1;^!vc>O4S9v!wN$`Q9f!s/$]Q9_!wN2!#9L'^O1Q1]!$7-'^!$7u$X!w_~!w_/!$;\/!w,M^!w,^!$;+$!v~$^!{X=!#<v'^O1!v;BO4S9w!w-$eQ5W!s/$bQ9d!#zY-Q1!#zV6Q!#yfC!$>g=7y!#bnD!#aS,6kO8S9x!#a&H!vS&B012@!u70!$#J$!#qy%87f4O2S9y!vN%f2O2S9z!#qXF!#qR%V!#@<+^!#@<'{!s-$!#`v$9{f>p+03XO6!zL8!vxv!#}+A!$Ba3<O3S9!#|t&S9}!w[P!{WMc!{W-!x2df!$V_%!$Mj%9yQ1Vf2!t3$!x+N!|2$9{!wrBO4S9~!#Yp/!#F,-g03<CS:0!#YY%_!#YYV\!#YY'9a!#YYB:1Q7XO2S:!#6b$Q:2Q9TO!#z1&!#Gj&:0Q:1Q7`O2S:3!sO&3!sO>aO2S:4!sO&4!#8S$!sO8bO2S:5!sO&5!#4u$!sO8cO2S:6!sO&6!xm%2!#T,/S:7eQ:7eg03=GS:8Q:!u|$5x!&+Y$O2S:9Q5{!&+g%7XQ9TO4S::Q2\Q!s@0`!s@&;!s@4aQ9ZO4S:<!s@4bQ9^O4S:=!s@4cQ9cO4S:>Q2]Q:9O1S:?!#Pl,:@O2S:AeQ:A!}{%eQ5WeS:Bg03>PS:C!xw&`!xwW]!#y/4]!#3]&:D!y1BQ:?O2S:EeQ:EQ8\g03?YS:F!#k&%_!tf&a!tfW^!z_,{!z_DGQ5{g03@aS:HQ2Zg03AgS:IQ!$<=$!&#=%!+Uv$:JO3S:KQ2_O4S:LO4S:MQ1SQ!u+-!su$Q!sp$Q:I!$<3&gO3S:N!s^&OO4S:P!yr$Q8\!zE&2VO2S:QQ!-3p%QQ:J!$Nr%S:Rg03BmQ3MO1S:!zv'3NO2S:Tg03CRS:UQ!+JM&:V!#QN&=O!$G,&!s?%W!s?'>!#3|0S:XQ:UQ!+Ss&:Y!sN&4hO2Q!s\+4i!s\3Zg03DCS:[Q1X!#d/$:\!$8h%1!~Q$]!tM'!&=B%!tX+^!so1_!sN&!s\%`Q5Wg03DkS:a!t$%f1O3pB0000i2C2HapB012CS:bQ!sS$Q:W!#6=,CS:cg03EOS:d!$Rd+cO!$Rd$S:!$bm$S:f!~^'e!vE+!s?%g!vE'!$SK,eO!$SK,S:h!v%3iQ:dp!&Bi':jQ!-=9$1U!s7$!sw'!vA$k!s`1lQ!v^%32O2S:mQ!vS+!+d=$!$<V$3!t>3n!up'!v@$32!v@,!v:'o!sH&!ss&!sh/!sF$p!tF&4_O2S:qQ:]Q6u!t>&!vG%r!tA1s!tA04_!tA5t!tA0!sk%u!tD1vQ:!vw1i!vw1w!s]&x!wc'wO2Q:u!vj'!$X$0k!sb1y!$Y&2!u,$z!v~'cO2S:{!v~-c!v~,d!s\3|!v~1c!uc5}!v~1d!v~3~!tF&1`O2S;0!tF,1`!tF+1a!tF2;1!tF01`!tF4;2!tF0!sh0!sF$3!~%$!+\H%;4!sN&4t!~%0u!tF35!s\$!+^0%;!zz'4o!s\0p!s\37!x<$!+V%%;8!xg'BO2S;9!s_,5D!s_3:Q:d!#9%'61!#9%&;;!xm%;<!s`&;;!xm/!$]9,63!sZ+=!xe7;>Q:!$S~%62!sQ&!vQ'!s;'O2Q!~J0!s>$4!s~+?!sy1!x=&5HO2S;@!x=,5H!x=+!s^%!,3'/S;B!x@05H!x@5C!sH'g!x81D!}X'wO2S;E!tA,4w!tA+5!$'V1S;F!}]1w!t>5G!}]1U!yX3H!zx'\O2S;I!zx-\!zx,]!tF3J!zx1\!tF5K!zx1]!tF3L!yd$!+`W%;M!tn'4!zB/55!tF3NQ:UQ2N!s\$!sK&2NO2S;O!s\,2Q!s\1!$Kc2!#L?9!$5054!s<'wf4!$KZ1!sU?!s6,!$5i$4O2S;PO4S;QO4!sL+8J!s{1O4!#MhC!$5'U!#aZ$!$@c%^!uo$5O2S;RQ89O3S;S!$68f!$l9%!$jU-!0+E&O3S;T!t24kO8S;UO8!$Kdw!t[%!$8w&3EO1!$fm+84!$M%[!$J3<7O6S;V!$N&y!uD$;R!#R_&;W!tT;8O6!#[1J!y'0_Q7|O3S;X!t1+Y!$9s$!#ReMBi2D4__x4!s4$D!#Ry/B!$K\5!s%'!}f%Kf!$Am%!~Y$!#X0&S;Z!#72%!#N{&!|W%[!$KL$!$:Z,3!$Kh&;\f7O!$pp,5O2f9!#3/+Kf4!$Lc%!~}0!s+1!$:y6D!#TL-!s+$Af0Q3;!#Y[16<!#9E']!#9z$;]p!&R;&Q2Qf1f\p+046p+04RO;!#Tu$i2E8__sat17!$LY$Ei2F!s8'!#U;$Fi2G!s8'9!s8$Gi2H!s8&8!$Z1$Hi2I!s8'!$J9$Ii2J!s8'!$sB$Ji2K!s8'!#_H$Ki2L!s8'!&Ui$LS;^i2M!s;'!xf%Mi2N!s8'!xr%Ni2O!s8'!u,%Oi2P!s8'!u,%Pi2Q!s8'!u,%Qi2R!s8&9!u,%Ri2S!s8'!u,%Si2T!s8'!u,%Ti2U!s8'!u,%Ui2V!s8'!u,%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8%20!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8'!u&%`i2a4cstr!s4$ag03F@S;_!#:~&S;`!-ch&wQ2PQ1UO3S;aO1S;b!s<'NQ2KQ1oQ2PQ2QO2Q5N!sd,c!$l|+S;dg03FaS;e!sF,fQ:^!#Xg+;!#GG%;c!sE$!|2'S;gg03GHS;h!s`,iQ1V!t`&2S;j!sk$!s7$!sk%TQ;c!$qy$!sk+kg03GoS;l!sk,mQ;a!u='Q!uS$!sS'ng03HUS;o!sS,p!sS,;cQ2N!sS,q!sd$!s=$1wQ;_Q:h!#E,%r!v\,5V!v\&sO1S;t!s<'!#J|,fO!#J|-;u!vv&5VQ2LQ;u!#EL%Q5N!s3,!tR,vQ;e!s>'S;wQ:r!vv,!#FE%!t6'g!t61x!sZ&y!wC&!#LD0S;zQ;hQ!sL+{Q1V!uB&2S;|!w>&5V!t33h!t31}!se&~!wc&~!wc1<0Q;lQ!sL'<1Q;s!w^'LQ!#Nb%!wf/<2Q;o!s?'S<3!sV,!tU2j!tU0<4!s3%<4!sp,5Q2LQ!s?&S<6!sj&!#OB%S<7!xA&!sx+l!sx18!xP,6b!xP%<9O1S<:!s<&!s_+m!s_&S<;!xH&6b!tJ$;!sq$!xH%!s3+!to,<Q;e!s>'S<=Q;A!xH0!t-+n!t-+>!sR&?!x@%<?!sz&!sx'@Q;hQ!sL+AQ1V!u2&2S<B!x@&6b!t'0o!t'+C!s]&D!x8%<D!x82EQ;lQ!sL+FQ<9!x8,!su'60!su+G!#:D$!xJ/HQ;oQ!s?&S<I!sh,!t_-61!sh+J!sh%<J!sh,K!vv$!s?%S<L!sb32!x11M!xQ'!#ON0<NQ!x3,!#Ni'!x$/!#O#0O2Q;?!x#/OQ;e!#OK2<P!x-4!sG$5!sG+Q!w{&Q!w{2RQ;h!sS4SQ!ww3!sG$6!sG+T!wl&T!wl2UQ;l!sS4V!ws1!sD$7!#R&'!wh-WQ;o!sF2S<X!wo1!sD$8!sD+Y!s8,!sn,Z!t6,!sP,[!sh09!s>+\!wm%f0!xf&]Q!#6D&f1!#6%-!%49'Q5N!s2+!tB,^Q;e!s=&S<_!#5~1f!%3v$S<!#Y%%<`!sf&!sd'aQ;h!sK+bQ!#5W0f3!s?&!#9y%<!#9y1<dQ;l!sK+e!#5;-f!#4H%!w+/fQ;o!s>&S<g!#59-f5!s<$f5!sS,hQ2L!s=&S<i!sM&6!s6&j!vY%!#af+<k!#=m,I!#4e%lO1!s9%!sN%!#=k$IQ2L!s^-mO2Q5O!vn/nQ;e!sG-o!#T^%!s4%pQ1SQ:k!v@$O!s:$!v',qQ;h!s_-rQ1V!tZ&2!#=d&I!t:$Q1TQ!'#R$!sd-sQ;l!sd-tQ<l!uF&<m!vd0uQ;o!sO-v!sO,5!'R;$!sP+!sa%w!t:$wf5Q5^g03I;S<xg03IaS<y!uO'O2Q<peO1S<zQ1SQ!%;g&!sA%S<{f=Q5^Q<xQ!sY%!zM&:reS<|O1S<}!#J>+8!z#$f8!sK&S<~fE!sc0!#3a&AeS=0O1S=!%AU+f@!sc%@!sK&S=2fMQ!sL%3!sL,!#[v$fH!sL+4fUQ!tW$=5!sL,P!sL%P!tW'=6f]!tW0!#Bq$Q:^eS=7O1S=8!sc,X!sc%X!sK&S=9!#}V5!#pb$5aQ8C!$g,&!$g6%g03JBS=:!s1&k!s-%K!&}r'=;Q8GO3S=<!$gf0!'%B&S==g03KjS=>!sa%LSS=?!{C%O2S=@Q8HO3S=A!#qE%!$h$0S=B!#Yy1!#Y4&1!$h597w!s1+!sA,8J!$Ux'=C!%ED}!#VT$[O2S=D!$<b'}O7S=E!#UTC!s=8g03M<S=F!t`U;TQ8N!$gW,6S=G!#UUH;SQ8N!#UU$g03M`S=H!sw&6_O3S=IQ=DO3S=J!$1y+!#Y%Y4!tWA!#W$$;RQ7tO3!$<[1!uAI!$wT1:JO2!sp%!$+a'O8S=K!#WsP!#We/!#W\2SQ9zf3O2S=LQ;ag03NCS=M!#4u%=N!#7~&Kf3Q2MO2!#N^'f2O2f4O2S=O!#5L&Q1Sf!/1R%f3!$|>$!$>2$!s:+!#xd'!t-'P!s/%!s++!#WT6!$+t,6Q1Vf[!~w$f[p,1Sf\f2fap+04fO8S=Q!uy$!$+x%i2b2H!#R@$bi2c2H!vE%ci2d3H1!s?%di2e3H1!s@%ei2f3H2!s@%fi2g3H!vy&gi2h2r!#RD$hi2i2q!s2%ii2j3H!t?&ji2k3H2!#T8$ki2l3H!wZ&l!sk'm3H2!s`%mi2n2r!#SP$ni2o2q!s2%oi2p3H2!s3%pi2q3H2!#T0$qi2r3H2!#TO$r!tr's3H1!#U-$si2t2r!sR%ti2u2q!s2%ui2v3H1!tr%vi2w3H1!tr%wi2x3H1!tr%x!s+$ei2y3H1!tr%yi2z2r!t?%zi2{2q!s2%{i2|3H1!tr%|i2}3H1!t:%}i2~3H1!sM%~!s+$di302H!tq$30i312r!v~$31i322q!s2%2i332H!tp$33i342H!to$34i352H!tn$3!x''362H!tm$3!u-%0i371q!s7$7i382H!te$38i392H!td$39i3:2H!tc$3:!s[$bi3;1H!s7$;S=R!$3&%!#_<%Q8?Q:GQ7\O2S=S!%,,'TQ2KQ=S!{&,O2eg03N`S=TQ:GQ:KO2eQ2Zp-0g03OeS=U!$&#&LO3S=Vg03PBS=W!$&K,g03QFS=X!sO0YO4Q!sy%=Y!%GW/101eQ:MeQ8\Q:P!$>9%;OQ1TQ4!%Yg$S=Z!$Apa!%=p,!#96E!%+r'!$ALO7q!w2+f1!#dX%!~`4>!$UM/6O3S=[!sx$!$DPh!$T_J!#7714g!#775!uqN9l!#5b%1!sq$!#5b,!uq36!uq-!un/S=\!zm9YO2S=]!#hG&!zm&]!t5,O2e!ym&:N!zh+Q!zc,OO3Q!z[0Q!zV,OO3S=^!zV,^!zV6Pe!$<d%g03QcS=_!sq/!$8x$!st$O2S=`Q:LQ2\Q=`Q:OQ2]Q=`O1S=aO3O3S=bO4S=ceQ=cQ73Q5xQ5xQ9NQ1wO2S=dQ5!}O$eQ=eQ5xQ!s7$p-0f0!sM+p-0f1g03RlS=f!%RE%5{Q1=Q5\Q!%-_'!$6_$g!$6_Vd!$8G4d!#Pi&=g!$6qAf1O2f0O2O1f2O4O2i3<1yi3=1si3>1kn200113<00012113=13>i3?1ai3@1n!sD&?!sD'<13@pB013?S=hQ5{!v,%Q5{!v$%!$7l$O4!%3]+S=i!w?$e!sS7YQ2MO4Q4OO4S=j!w^$eO1S=kO3S=lg03T1S=m!vp&2K!#O4'PO2S=n!%Ch$=oQ2KQ30Q2LQ30Q3:Q!'G=+=p!sR&qQ=nO2!s@/rQ2V!%N{'3K!u#+1S=sg03U<S=t!%[0%=sO2S=!%H8%Q!%Ir`nQ6]Q5n!#Fy&!%Ig;!'N~,!u&'!%Iq1=v!#Rs'!uY$wQ!#iL&!#R`-P!uo%!'Qp&!sP$x!#R`,=y!#R`'!sB$z!#iJ/=x!#VH$=x!#iJ0={!#R]'!s\$|Q!#i;-!s\%TQ=x!#RU0=}!#RU'!s\$~!#hb+=n!#RU->0!#RU'PO2S>1!sO-x!#RU/>2!sa$w!t:$wQ;`Q;dQ;fQ;gQ;iQ;kQ;mQ;nQ;pQ!#i^4!y3'>3!vX+!s:$!vW+q!#c\$!sN+4!vV->5Q;e!sA,6!vU0>!$GQ%>4!vU1>7Q;h!s[,8!vT0!s[%TQ>4!vT1>9Q;l!s[,:!v&-q!vS0;Q;o!sN,<!sN,>4Q=p!sN,=!s_$!s=$!v#%!#b<-4O!#b<,!#Yw$>>Q!#l`665!sQ/S>?!#l`/>?!#V7&5N!s3,!tS,@Q;e!s>'S>A!#l`=66!t61B!sZ&C!w&&C!t&&!t$'DQ;hQ!sL+EQ!#lU<67!t$1F!sZ&G!wO&G!wO2HQ;lQ!sL+I!#lU/!s}/8!s}1J!s3%!wq/KQ;oQ!s?&S>L!#lo:69!sp1M!s3%>M!sp,N!w3$!s?%S>O!sj6:!x@6PQ!#m-06;!t71QQ!#lp36<!sI&S>R!#gn/>R!#>+%!xX$!s3'!tp,S!xX$!s>%S>T!#lp:6=!t-+!$8%%>V!xP&V!sz&!sx'W!xP$!sL'XQ!#le96>!sx+Y!sR&Z!xH&Z!xH2[!xH$!sL'\!#le8?!su+!$$'%!x@/^!x@$!s?%S>_!#le8@!sh+`!sh%>`!sh,a!vk$!s?%S>b!sb3A!wh1!#4s&!#h6$B!#>K&>d!#le2C!#le7CO1!w|-!s:3!tc,e!#lt+!sE'S>f!#lt8D!sG+!&$c%>g!x#2h!#lt+!sS,i!#lt8E!sG+j!w{&j!w{2k!#lt+!sS,l!#lt5FO!#lt4>m!#lt+!sF'S>n!#lt5G!sd+!s5'!sk,o!t3,!sM'S>p!se0!&1V'>qQ1wQ<]Q<^Q<_Q<aQ<bQ<dQ<eQ<fQ<gQ<hQ!#ir$!#ih$<kQ<nQ<oQ<qQ<rQ<sQ<tQ<uQ<vQ!#fk0Q<zQ<{Q<}Q<~Q=1Q=2Q=3Q=4Q=5Q=6Q=8Q=9feQ=7O1S>!#6e+f!#m<$f`!#:B%S>sfm!sL&t!sL,!&&?$fh!sL+u!#dK8!s%5!%M/&VW!#c~%=:!s+$;!#d/%5tO2O3!#dB/4LO2!s71KO2S>v!sa,==!#Fb'!#e_'=A!sZ07B!sk+>v!tI4F!tA,GQ=>!s=$@!s}-!#e9'O2!#fo3!ta%O!tr3N!s73M!s7+!tF+>vO3Q!#fA&!#fC3O3S>w!$A@?2!s<0!%OV-7O2f9!$@V+f9!s>&5O2!s4$!$Am<!sr56!sr4!sD/9!sD1!sF$;PO4!#h$+!sw48!sw4!s28O4O4S>x!$B^Y!#f{V!%\K%IO2S>y!#g-1!$i4I!$CS$BO2S>z!#g6'Q!#g1$>y!$A7+4WO1!#Ts$!'hF$:O2S>{!%b`,S>|!#gFY!$?p9;O6!u2G11Q4yO1O2S>}Q5mQ!$DV'O7S>~!#kUXQ!#jbJ!%%l$!vR%>z!#i7$5nO3!vh3;TQ8MO3Q>}!vP/?0!$F8~Q1wQ4zO2S?1!#Ng'!s^??1!v]3?2!v]~!vW089!vR8!xP&!1`F%2S?3O3Q?1O3S?4!#nTb!#rFL1Q19!tM%5!#rK'!zq9<!$Gc/!vRy!}]0IQ?5!yh-!tIC!t#A{!#3H/!sr,!v^V;X!$J9+?3!$J9$?6!zEH!s[&6!|V%!sl+;X!s/&!}%%8MQ6_!|{&!&;_/O8O8S?!s/&!#rOUDi3A4__x5pB013Ai3B4__x6!s4$Bi3C4__x!sb$3Ci3D4__x8!s4$Di3E4__x9!s4$E!#sC?!s%4<lQ!#sC&!#C?$f4!$+''f9!%_5$!#C6'?8Q1Sf:!$$A$!#@^%?9Q!#s{'30Q2Kf6!%ph%!#Yn&!#t0+5O2f:!sv/:!#A^+!sY$Vf9!s~+;Q!#t{-8!#t{16O2f;O2S?<!st'!sq,:O2f?O2!sf+f:!s^,7O2f<!tQ,!sG&;Q1!11I%!#fk$8!#^Y$?=Q2Kf9!s3&>O!#e|&?>!uT1!sN$Q30f:!$'X$!sB'!s$%!t8%!s+/S??!s;5!s+2!$O,;3A!s+$!s8$3C!s+$!s>%E!#v{11Vfk!vl$!v5&]O2f;f]fdfkf:p,1Sf^feflf@f4fcf3fjf2fqp+02JOCS?@!#i:-!s+$b!s+$c!s+$d!s+$e!s+$!+$Y$gi3F3H3!#r~$Fi3G3H!#ra$3Gi3H2r!#rs$Hi3I2q!s2%Ii3J3H3!#sL$Ji3K3H3!#sM$Ki3L3H!#s6$3L!sk'M3H3!#sO$Mi3N2r!t+%Ni3O2q!s2%Oi3P3H3!#sW$Pi3Q3H3!#sX$Qi3R3H3!#sY$R!tr'S3H2!#u?$SpB212!+&<$i!s+$j!s+$k!s+$!#x]%!s+$m!s+$n!s+$o!s+$!&X=$q!s+$!#x5%!s+$!~X%!+&}$u!s+$v!s+$w!s+$!#we%!s+$y!s+$z!s+${!s+$|!s+$}!s+$!#w=%pB21!v}&!u=%!uP%!uc%!v6%!#vq%!s2$!#vk%!s2$!vt%!w/%!uf%!#vT%!s2$;O:S?AQ!#k@Cb!#k@V_!#k@4_!#O8&?B!${3B?C!%vj8O2S?DeQ!s&'73Q=eQ=hQ=jQ=kQ!#ih&!tr$39!&EH%6wg03WCS?E!&Do&wO2S?F!#hel>y!#heM2I!#h`3?G!tZ&1!%~YV!%}kB!#:b%:Q>y!#:|%!%}vQ8!05i&8<!$xu$!%}jE?H!yn??C!%yi3O2S?IeQ!s&'8U!xH%!%p$$g03X]S?J!sw&?C!#p$%=iQ=lO3S?KO3S?LeQ?LQ5^Q5b!#ou$?MQ?KO2Q1IQ?Mg03YcS?NQ1eg03ZjS?OQ7VQ5qQ2\Q2ZQ2_!s/&5qQ2]Q2Z!#Pn%?P!{-$?Q9NO1Q6}Q9N!%}#,?Q!sD6dO2S?R!{J$!s?%O1S?S!st%Tg03\=S?UQ22Q9PQ:@Q3L!|lT`!|l5`!|l+V!|l5O2Q=bO5O7Q!vI%WdQ?Wg03]IS?Xp,2fxQ1eQ!v0%?PQ?T!ti&=bp+05d!tkQa!tk5a!tk+Y!tk5S?ZQ79!~Z%Q2!'5\&bQ24g03^TS?[Q7ZQ28O1S?\Q2\!w&$A!+:G%!s4%ZQ2FO1S?]!s7&9J!sN,4JO1S?^!s7-KO1S?_!s7-LO1S?`!s7-MO1S?a!s7-NO1S?b!s7'@Q7\!%d;$?c!t@'A!sC'Y!tc,1U!tq'g03_]Q9K!y3$!sG7Q7AQ7F!s4+9I!s=-H!sK0I!sK,D!s/'B!s/'>!s/'C!s/'@!sa'[!s8'E!s/'F!s/'G!sJ'!u2'9H!t?-!tr1V!s40WO1Q2]!{K%3!s$IS?d!sA=eQ2]g03`eS?f!#8G$7cO1S?gQ!%8^$!%9]'!%9L'!%9;'!%9&':>Q!%9312qQ9c!%cH$!s=0!#zd%!sB8u!s=84J!s=9K!s=9L!s=9M!s=9N!s=9O!s=85t!s=87B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9!vw97!vw97!vw97!vw97!vw97!vw97P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=%!%A6-!s$YS?h!s3,!t5$HQ:K!s/'NQ2]Q:H!~8%Q2]!$27%:HO2O1S?i!sE'Q!$2R$=eQ9NO2S?jQ5{!s4%Q=jQ7d!u8%!s=0i!#<1'4Q2]Q?j!#<[&kO9S?lQ8Z!#>z&^Q5xg03akS?mQ5b!&-2$2S?nQ5{Q!s9,Q!s[$O4S?o!#>/%ng03c4S?p!#:x+5q!#:{%!#<l4?Z!#;i%S?qQ!&/A&8Q?oO3dQ5rg03d5S?rQ16f0O1Q16f!&n0&IQ16f2O1f1f0O!&b#'3dSS?sf3f2O2Q!s/$1O2O3S?t!#Q6-Q?s!/nm$!s/%0O2!sh&6f3O1f!%;5%!#PH$uQ?!$#3$6f4O1!t$$!sB&g03e=!2Al%3f0n20!$7X&12!s-%0i3T2b2pB013Ti3U2b1!s2$U!s+$@S?vQ!uR4?upB113T!s+$U!s+$@S?wf0Q1<Q23Q1QQ2!xv$x!#G}%!0[M$!uM&!sK%!uO$Q1<Q?xO2O3d!+N;$3;S?yf6f5f4f3f2Q6tQ?MQ?K!s+$!#Cj&!#KA$e!#KAVb!#?f4b!#?f'z!#KAC{f0O3i3V1l!v<$Vf1Q?N!y[7qO7f0O6ON!&eI-g03eaS?|Q?{g03ffS?}Q?lO1S?~!y6%SQ2YQ1IQ2ZQ!20:$3gjS@0g03i2Q9Pg03j:O2S@1Q?~!#p[$_O3S@!&vD&!&c{'!0FT%S@3!#V9,0!tP%k=S@4!$=+%cQ?{Q?lO4!&g3:!0I$%5!0Hi$S@!&g6-!%}G$!uA$lAS@6!uA%@7O2O1g03mCS@8Q?{!se$g03nJS@9!sJ&:O!0>f&!#X\&!&eZ$!&hn/?|!xW&f!xWWc!xW5c!xW'@;!xWC@<Q!wZ0!w%5!'jz%S@=!w%2Q!v|+dQ@<!v|@!'mI%5!'m2$S@>!v|4@<Q!vo%Q@8Q@<!s|&!v]9!&lKFg!t@&e!&lK8!s=%O4S@?!uo$!&lN3!2<c%@@!s?-!&kv3d!&kv'dO!&kvSi!&kv<S@A!yE1f0!yA3h!yAWe!yA5e!yA+!#W5C@C!yAC!,CG%S@D!yA<fQ@C!yA@!,En%5!,EW$S@E!yA5C!yA/C!s|&!yA3!vL0i!vLWf!vL5f!vL+F!vLDGQ?~f1!vL51J!#;N$!vR&!0Q]%S@H!vR<gQ@G!vR@!0T+%5!0Sm$S@I!vR+1!vR'G!vR/G!s|&!vR1!|eGk!t8&i!|e9!1Xb&S@J!|e,!|RAh!|R+h!|RU!1Xg=S@K!|R4!x~+k!x~Wh!x~5h!x~+L!x~BQ?~f3!x{86!x{-!,D\%S@M!x{<j!u9&l!u9Wi!u95i!u9+N!{9DO!zD@!,HL%5!,H5$S@P!y5+4!zD'O!zD/O!sS%!zD4!v@47!v@-!0X3%S@Q!v@<k!v@&m!v@Wj!v@5j!v@+R!v@DS!v@@!0[{%5!0[d$S@T!v@+5!v@'S!v@/S!sS%!v@0!}\Go!t6&m!}\9!1Y3&S@U!}\Kl!}\+l!}\T6!076$@V!}_;W!}_4!xo29!xo$@VO3S@X!xf<n!xf%60!xfWm!xf5m!xf+Y!xfDZ!xf?6!,Iq%5!,IZ$S@[!wY+8!xf'Z!xf/Z!sS%!xf2!ua-o!ua&1!uaWn!ua5n!ua+\!uaD]!ua@!0a]%5!0aF$S@^!ua+9!ua']!ua/]!sS%!ua-!{GF63!t4%61!{G8!s=&O4S@_!{GJ60!{G'60!{GU5!#9}>`!{D4!x5'61!x5&3!x5V!u$$!x51!s9$!x5%!%wPB!x2@!,Jb%6!,JK$S@b!w#+<!x2&!u,%4!u,W1!u,+;!#KcDc!yA/!uY$2!yA1!u79!0f9%6!sN%S@d!u7+!'6z$8O1S@e!sH,O4S@ff!%]R$2S@g!s~0!sd3!uu+5!uuW2!w|5!%c9&S@h!v/DiQ?\!v/+i!u8&]Q?!1vB$!v4A!'uZ%6!'uZ1>Q!v%%!'uZ&S@j!{/%ef0O1Q@fQ?vQ!#XA'9Q@e!#X9&8!#X929!#X9'@e!#X90@k!#7t&K!sP$8Q1OQ1P!s2%O2dO3Q@eO3S@lQ6tQ1=Q@e!sT$!u@9!,K{%6!,Kd$S@m!uC+@f0!s?,O4i3W1bpB013Wf1Q29f0O6S@n!s~;!/R~%6!/R~1?!#3]%!/R~&S@og03oMS@p!#4XC9!sy&7!#4X87!sy+q!#4XJ6!#4X'6!#4XT;!#4X>r!#4X-f@Q8\!{o1!w,-!u5&!w-'S@!&dq/f@!&cc$@t!&e=-@u!sJ3<O2S@v!#Su-w!sI3?O2S@x!uz35!uz+5!uz,S@y!sd3CO2S@z!t//{!sI3EO2S@|Q2GO3S@}!sD3JO2S@~Q2WO3SA0!vr01JfB!#Eo+6!,Ql5SA1O2SA2O2SA3O2SA4O2SA5O2SA6O2f0Q8\Q@uQA6g03ogSA7!{_$t!#3k/8!#3kV5!#3k'<Q!#3YBA8g040ESA9Q?e!w}$O2O1!w~+f<Q2:O1SA:!~T$=!x?,2SA;O6Q@u!}h&!s?'!s2$IQ1=f0!xl-!};%QA;Q1JfA!t6$!}C$A<i3X1ApB213X!v/$wQA5Q!v&&!&_&&A8Q!tn&<!tn+!xA$f<Q2<O1SA=!tm+!$#{&A>O6Q@w!tl+!#y]$!tk0!y+&!tj%SA?QA>!tm&<O2SA@f0!&6'$!th&yQA4!th'x!th4?!th,!zf0<QO2O1SAAf<Q2?O1SAB!tz&AAO2SAC!'O_%!s{$AAO3SAD!u',!~U0<T!t0%!u:0!{~/7!{~+7!{~,!#5V%U!uQ&?!w@'E!uQ-{QA3!uQ'z!uQ4C!w;5CO1SAFQ!w'%{!w'2!vh/C!t='G!t=-}QA2!t='|!t=4E!t=,2FO1SAHf<Q2EO1SAI!vY'HO2SAJ!vY,|QAHO3SAK!tY&AH!vE/2G!z@+!#:k,AHQ2G!#:k&F!#:k1AH!#:k'2G!#:k/!uO&E!uO'L!uO,A0QA1!uO'~!uO4J!uO&2Wf<Q2JO1SAM!uG&2WO2SANO6QA0!u9&2W!u90W!|S,N!tQ&J!tQ'O!tQ&2YQ2`f:f1g041If1Q2^Q2^Q5rf0O5O2i3Y2Hr!sl$YpB0120SAPO!&pr1i3Z3Hms!sx$Z!uh%i3[4__r!$;a$[!sf$Zi3\4Hinv!s4$\f1f0O2n211100001012!#q4%!sF$;i3]3Hf!tI%]!sSE^2HR!s2$^!sRC!#:K%!sL&0!sL-122000i3_1e!u-$_i3`5Hacc!uQ%`i3a4Hac!uK%ai3b4Hsok!s4$bi3c3Hf!$=w$ci3d3Hv!s3%di3e5Hpin!sk%ei3f4Hsc!$?9$fi3g4Hsc!$>u$gi3h4Hneg!tw$h!#s\$TQ!'Vf'XO1O2!'1\&!'$j,6p+05\!#O?V!'R}+78!s/&!'VW'!#8T'SAQ!#8Y;RO3SASQ!'Oi&!'$x,!'Nf,2_Q7fQ!'NT/AT!sE'>Q9?!'Pf8AU!s{4>Q7YQ5@!'PD%?gO1SAVO4SAW!su-JQ4\!sH$ZQ4^O1SAXO4SAY!#z='3SAZO3SA[O3SA\O3SA]O3SA^O3SA_O3SA`Q!':yGQ!':tj8@Q!w%>a!':]NAa!$;k+O3SAbO!'8B8AR!':`/ASQ7_QA_!':`/AR!$<_,AcQAc!':`1AR!':`$SAd!sn-eQA^!':cKAa!%6V$Ae!':fDAa!':f@AR!':f/ASQATQA]!%:f/1!$lX+!%R74Q=<!%Q1$Af!$ih3!$DG'!'9Fa!%=m%M!$Yq3!sr9!'8\,9x!%K[W!un/6oQ8QQ8R!$QW%3O2SA!&2t+!s+/!%JE7Q!'622TQAc!y@'gO2!wV5AT!wV1UQA\Q!'Yi45B!'Yi$7sQ7uQ!'H@~!'H@65@O2SAhO3SAi!w]&SAj!soAAi!'H@`!tB%kO2SAlQ1VQAk!$ITE!|bM9?!#38;!~q?AU!~q4[Q!~;/AWQAZg042TSAm!s`+!+4D0!s/+fBQ!'qM$!s@+1!'qS%!sI,0O!'qQ&!xaG!xJC8N!+1O-!wWDIQ1wf0!tR%!w<%!+6Y+!wA0Q5N!'k7,xO2g043bSA!04f,6x!%_&G!$wg%?!sD$XO2SAo!$vi$!sE&=!#4/%p!#4/<!$t]$!'F_$!%]v+!$tI'SAqO4SAr!%]jw!|>%QO2!$jR,4O2SAs!$jM'}O7SAt!#5-C5!$l:y5m!'}x,Au!$TQF6_!$nE%6[QAsO3!%\H1SAv!'}~G9}!'GkN!#7J/B!%\#91TQ5Qf1O2!#7Q$!s:$;\f5O2SA!1=v$~!$do%2Q1oQ1Xf!%[T$3!sU$y!#lq$AgQ1Vf3Q6!%-Y,!#8<F!s+$!&aQ%5!1F+&!,l#'!{_'p!2&0%3Up+03mO8!#4a/3O6!'y%$!#4eBAeQ5@!#>>DAV!#>>@AW!#9f0!#C{'Q!#4],!/e6&Q4^p+02L!#4T%4!{5%!tC$4^!#4H3!$]F`!%R:$^O2SAzQ8NQAz!$]QC!tW&Q4^O3!$]O0Q5NQ4^Q6xO2QAn!s1%!ttJ!$ux\!u$-!#;_?zQ5m!%Tj,!uW>!%6O&4^O2Q1V!u>$!zb$!+%44!y[I!#;B%JO2Q4\!ycFX!ycBYO4eQ!'OR$AS!'OR+!s$'!'N/+!sU$!'N`'A`O3O4SA{eQA{Q!'OP3Aa!'OP'AY!s/'W!#LY2!#Lk'ATQ8Y!#J;+SA|!'OS2AaQA|O4SA}eQA}Q!'F/~!#Kn>~Q!'Er=A~Q!'ED=A~!'ED>A~Q!'E4=A~Q!'Di=A~!'Di>A~!'Di>A~!'Di>A~Q!'DY=A~Q!'DI=A~Q!'D9=A~!'D9>A~Q!'D%=A~Q!'Cn=A~Q!'Cf=A~Q!'C^NB0eQB0eQ9MQA~!yt%9PO3SB1eQB1Q8\Q!';\$!';;$!':p$!':9$9!'UA$!%_H'!#BR&2SB!~g$!#B3'9TO2SB3O2SB4!':+$B5O2SB6O2SB7O2SB8O2Q!'5p'B8Q!'--'B7Q!'%j'B6Q!&}e'B5Q9~Q8\Q!sx$!s/$2QB3!%csa!#6U9AuQ7n!&Q=1!%cRM1!1{n%!'53&!'}Z7f0Q3?!#<}-40O!''p8!#EqGAo!%>q$!#EX>!#E3D!#D/};VQ!#Bo/9k!#BS_B!&P;9AwQAxQ1Sf7Q!#B#$Vf3!'5g0!#AwI!s+$Af0Q3=!#B$DFp+03X!x3%9!x3/O4!'WR1!|P0!&|]m!#8/<B9!&|X$B:!#=E$B:!&|/9B9!&|X$B;!sO&;!sO>aO2SB<!sO&<!&|X9B9!&|X$B=!sO&=!&|X9B9!&|X$B>!sO&>Q!&|X%!sO5?gO2SB!&Al%B?!tr'!#5P0SB@eQB@eQ:8QB9Q!$aH$!$j'X?g!&}-$BA!$ax1SBBO2SBCeQBCQ:BQ!&{zj:D!x<=!&{c$BDeQBDQ8\Q!&{^u!y`>EQ:LO4SBFQ!&z{0BEQ!&z{15@!&z{$BG!&z{$BHO4SBI!s^A!#gw$:JO3SBJ!s^&KO4SBL!s^BJQ4\Q5!s^$M!s^&NO4SBO!#9s%PO2SBQ!&|E$:QQ:RQ:SQ:TQ:VQ:XQ:YQ:ZQ:\Q:_Q:bQ:cQ:fQ:iQ:jQ:lQ:mQ:nQ:oQ:pQ:qQ:sQ:tQ:vQ:xQ:zQ:{Q:|Q:}Q:~Q;0Q;1Q;2Q;3Q;4Q;5Q;6Q;7Q;8Q;:Q;<Q!&n<4fIO3SBR!&n/+;=!#4X&SBSQ;^pB212M!s+$N!s+$O!s+$P!s+$!&'[$R!s+$!%0g$!#`v$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!%y%$\!s+$]!s+$!t:%_!s+$`!s+$aQ!%~@6BE!%~@$BT!%~@0BT!%~@/Q=TQBE!%~;-Q=V!%vF-BEQ!%}h&!s1%!%v83BFeQ8\QBIQBQQ8\Q;9Q!%}]~!%}]5!#b7'!%}]]5@O!#Tn-!#>?'Q!%}M1!%z]6BE!#k,$BU!sm&!w2'U!%z]3BEQBG!%z]5BH!%z]0BE!%z]+BHO3SBV!wK+BV!wK6I!wK%LQBPQ!',m'5E!tZ+5D!xf,!|f~!|fABRQBSQ;@Q;BQ;CQ;DQ;EQ;FQ;GQ;HQ;IQ;JQ;KQ;LQ;MQ;N!#B13!y^2!%X$63QAqO4f1Q8KO!&q8~!&;1&AhO3SBW!#n/2!&otF!'D\-!#C'PW!&o_0!&lP&!#^Xi!{{'2!{4'!&l$'9yQ1SQ;[f6!yn%!sN%3!&kL>!#^;A;Q3ep!&jr'5Df:p+045p+04Q!#^+/E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!#74~!#748aQ;_!'&-'BX!%xT+5BQ!%xT'5D!%jB$!sN+Y!$9[+SBZQ;e!sA,[!%xT/BY!#B&%Y!%xT0B\Q;h!s[,]!%xT/!s[%TQBYQ!%id/B^Q;l!s[,_!%x++5DQ!%iN,B`Q;o!sN,a!sN,BYQ5B!sN,b!s_$!s=$1wQ;rQ;vQ;wQ;zQ;{Q<0Q<1Q<2Q<3Q<5Q!&aO$!&aD$<8Q<<Q<=Q<@Q<AQ<EQ<FQ<HQ<IQ<KQ!&\]$!&\C$<NQ<OQ<PQ<RQ<SQ<UQ<VQ<WQ<XQ<ZQ!&X8$!&W~$!%j3~!%j3=!#n`8!&L~,!&L8D!&K<Z!%WZKBWQ8NQ!&J$6!&G{n=L!%Qc/3Q5@O2Q!&GO,!&FvNQ!&FT0!s+$!%N:A!s+$!%L+~!%L+~!%L+b!#@+69?O2SBc!#D81c!#D86BJ!#@+6K!#@+=KO3SBd!#@++d!#@+5L!#@+$O!#[[%!tm%4]!tZ%5K!#?|$!&@`a!'jDO!#=V$9o!#mR&\O2O3SBe!#DwV!'j3'2KQ9q!sr%!#Dx5!'j10:O!'a#n!'i@J!um25!&Sf6!upOs!yb&9q!sr$!x6$!up8!'i=,!up2!zo9JO2SBf!vj&!zo'f!t3,!zo-M!zo7N!zo>NO3SBg!zo,g!zo6Oe!#[X,Q!&CS,BEQ!&C?%!&CH&BH!s/'K!s/'NQ!&CR$!#V~$hO4SBieQBi!%TI&!&C@?Q!&C;~Q1wQ=g!#V<<f!&B|1!&Bm6!&Bc=BjQ!&B?'=jQ!&BH:9?!&Bu2BkQ!&Bu=5@!&Bu&Bl!s{=JQ4\!sN+mQ=kO3SBnO3SBoO3SBpO3SBqQ!%Zz~!%Zz%?B!#Z=>r!%Zc;BseQ!s&'!y@%BjQ=jQBpQ!%V8@Br!#Q7%t!%V;1BueQ!s&'!sx+BkQBo!%[]'Q=oQ=rQ5E!$Cj'=sQ=tQ=uQ=vQ=wQ=yQ=zQ={Q=|Q=}Q=~Q>0Q>1Q!&@{1BXQBZQB[QB\QB]QB^QB_QB`QBaQ!#DL1>3Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q><Q!&>L1>>Q>@Q>AQ>DQ>EQ>HQ>IQ>KQ>LQ>NQ!&9V$!&94$>QQ>SQ>TQ>WQ>XQ>[Q>\Q>^Q>_Q>aQ!&4n$!&4T$>dQ>eQ>fQ>hQ>iQ>kQ>lQ>mQ>nQ>oQ!&0=$!&0'~!&0'CQ>rQ>sQ>tQ!&/CL!&'u,!&%-D!%~^D!%}ED!%{xD!%zR~!%zR0Ah!%zR$!%z%6!%t/^pB013A!s+$!s8$3C!s+$!s>%!%s_Q?8Q?9Q?:Q!%r#35@O2Q!%qn,!%os~!%os$Q!%o4TpB213F!s+$!$[=$!&as$I!s+$J!s+$K!s+$L!sJ-M!s+$N!s+$!$Ww$P!s+$Q!s+$R!sz-!%n-~!%n-~!%n-i!#8%A!$D]7O2SBveQ!s&'!#8'+lQBn!%lb3!$D2$6wQ?EQ?FQ!%jy`!$HLB!}O%Ai!%jy[A!&a\%QAk!%jyJ!va<Bt!$:Y-O2SBweQ!s&'!vT,m!%p8-Q3hQ3f!$:$%6wg044!vUf!vR@!+6t'82O3SBxQ6]Q!#KT'!w5GBe!w5,!s7%xQ!+tr,!$LqKQ30f0!+uY$ByQ!%}^$0Q4U!$7\%SBz!#H^+z!wd%2KQBy!'N2%!wl/2sp!wmL!{P&!$8k1O2SB{eQ!s&'!%oe$Bj!$8;-!%Rz+Br!#EO&iQBqO3SB|O3SB}eQB}Q5^Q?MQB|O!%o^%!%Qs+!,-X'?gO1SB~O1O1SC0!%oi5!s/0!%or+O3SC!#D$$!%oV%!%od0?R!sB=!%p$$AV!%is$!s<2XO2Q!%p-$!t4'2!%ZA+BB!%p/`?V!#Ey/O2QBhO5O7Q!vS$C3dQC3Q!%ok0C0QC1QC!tM'Bhp!%ok^?Y!tO0SC4!%oT9Q?[Q!%oG9!%o?4!%o7'!%o/'!%o#'!%nw'!%no'!%nd>@QAVg045_Q4_!$]n$2Q!%kh=C5Q!%'<%QB~Q!$$VUBAQ!%bT-!%bV4BG!s/'J!s/'MQ!%bh,!sZ$!%b\0!%b:-BmQAX!%bQ4BlQAV!s=6k!%bh,?k!t-&9SC6QA|!}w'^Q!%bM3!sF$O4SC7!|v&nQ!%bH'!|a%!yX%!{,5C4!zA&SC8Q!%bH+C7!%bH$Q!%^Y5B|!%^Yt?z!#Nx=C9!$K=&!%^=0!uP/C8!%^=6Q?|QC9Q?}QC6O1SC:!%^37Q@0Q@1QC:!z+$2_O3SC;Q!%]`3!%>4+cQC9QC6!%2@1!%]A5C9Q@6!tJ&<O2!%35$C9!sj%@9!s@&=!%]2~!%]22@;!w0?>Q!vB0C;Q!%\\?C>!u}6!%\B4C>Q!uu->!sb&=!%\BD!%[[:!,Hx7dO1!$}B%3Q!%ZV~!ve%!#Vi>C?!ve5!%Z$>C?!ve6!%Yf4C?!ve/?!sb&=!%Yf}@F!u\?@QC:!%YO,C;Q!%Y2?C@!u\6!%Xp4C@!u\/@!sb&=!%Xp<!%X1-!y;Dh!y;/!%W?|@L!$9[=C:!%W$,C;Q!%Vc~!%Vc$@N!x6?A!w^6!%V24CA!w^/A!tl%!w^4!uJ+!%Um~!uJ%R!uJ?B!uJ6!%U<4CB!uJ/B!tl%!uJ0!z$1U!z$Nl!z$/!%S`7C;Q!%SL~!%SL$@Y!vE?C!vE6!%Rs4CC!vE/C!tl%!vE2!%Rst@\!u0?D!u06!%RB4CD!u0/D!tl%!u0-!xM1_!xMM60!xM/!%Pi~!%Pi$@!$KJ=!v$6!%P8|!wY>E!w2/Ep+062!w20!%O6~!%O6,@h!ts?F!%Nw,CFp!%Nw8!%N83@kQ@lQ@nQ@oQ!%K3-!%JL-!yID!1it$2SC!,~R$!%I]6!%I5$!%Ho-!%BY$!sv85!zA,SCHQA5O2SCI!%FO,CIQ!%FJy!w#>JQA9QC5!%F@4QA:Q!%F$&A<pB!%=B&!u1$!%E?2!sm,!%E?,!u|/5NQ<QQ5!'+~$1SCKQ!%EQ'CKO2!%?w+vQCKO3!%AO+!sk3T!sk&SCL!%CY3!w=87!w=,pB013Wg046g!vG$!%BX$QQCLQC!%@_&1!#Gg%Q1Q!$&J1!s%+!$\a'AfQ!,C7E;Q!,YQ-f1Q8J!$AiD!#]a??3Q!,Ad-!$@mY!#_O@0Q!+oK+!v7%gO2!#^i-!$AR0!$z@H?3!&im-6_Q8M!,TBMp!#n97!,BU2w!%2<&!#mR&2f3O2!s/%4!%Py/!#m<A!,B9/!ye+8O1!zH&Y!''`$!z0'fYp+042!,S?0O8Q!%L}G!|N,!%L}&AAQABQACO6QADQ!%K;C!sg,!%K;1Q!%K4,!%JjC!sl,!%Jj&AHQAIQAJO6QAKQ!%I&C!sg,!%I&+QAMQ!%Hp&!%H@'!%Gf4!s?$!%G_%!s+$!%GW%p!%GOGp!%GHGp!%GBg!tl$_!s+$`!s+$a!s+$!%Fu%!s+$!#on$!%Gg$f!s+$gi3i4Hpos!t2$if0O1n200213W!t,%2!t6$!s'$i3j2b!t5%j!s+$!3P8F5!3`^%5!3`^85!3`^I5VO!$pi1!-2?-!3`^P5!3`^Kei3k5RD15!#s5$ki3l3Hw!z+%li3m3Hzx!s3$mi3n5Hw3!#tr$3ni3o4Hlen!s4$oi3p4Hbsu!w&$pi3q4Hw3!t3$3q!x>7!xd/i3r3Hsx!s3$r!sS?213?i3s3C!+56$3si3t4C!u1'ti3u2Q!tB%ui3v3Q1!&pi$v!z5+0!tO;w3Q2!&pl$w!%ORDx3Q!#5o$3x!uQEy3Q2!&r2$y!t$Ez3Q2!u&%z!sSE{3Q24!s3${!sSE|3Q2!#<t$|!u&E}3Q2!vf%}!t$E~3Q2!&E,$~!sSD403Q2!s3$40!sSE13Q19!sS$1!sSE23Q1!x0$42!sSE32Q!t#%3!sRE42Q!s~%4!zYB;i453A!+;g$45i463Wao!s3$6i474Wlbs!s4$7i483Ww!s3%8i493US8!s3$9i4:3L5!yE$4:i4;3L6!xP$4;!tvE<3L7!w{$4<!sSE=3L8!wN%=!sSE>3L8!uy%>!sSE?3L9!u7%?!sSE@4L10!uX%@!sTEA4L11!uY%A!sTEB4L1!z&&B!{YD4C4L16!u[%C!t&ED4L17!u\%D!sTEE4L13!sT%E!sTEF3L1!sS%F!u,EG4L16!u[%G!t%EH4L14!w5%H!sTEI4L15!w5%I!sTEJ3L!#4<$4J!u,EK2L!w2%K!sREL3L!#9?$4L!tTEM3L4!t$%M!sSEN3L4!vZ%N!tU?!~9%O2G!tT%Oi4P2G1!s2$P!s^+0!s^8?i4Q3_H!s_%Qi4R3SST!s3$R!uoES3SPB!sS$S!sSET3_H!tb%T!sSEU3_H!uo%U!sSEV2_H!sR$V!sREW3SSS!sS$W!sSEX3RTC!sS$X!wEC!#BcE2!15a%2!15a82!15aI!$44$!#Bc92U!#BcO2!15aKe!y7'Y2A!~Z%Y!yp?!v^%Z2A5!sR$Z!sRC!y-2!sL?!y#D!xyK[2A!zN%[!sRE\2A!zM%\!xwg;!xw&9!xw99!xwJ8!xw?8!xwQ=!#H\L4]3HHIpB214]i4^3Hfl!s3$^i4_3HKF!s3$_i4`3HIN!vS$`i4a4HOU!#3_$a!yOEb5Hstrm!sU$b!wdEc3H!#46%c!sSEd3HHD!sS$d!sSEe3HPV!sS$e!sSEf2HW!sR$f!sREg2H!#45$g!sREh3Hsp!sS$h!z<Ci4i2H!#4a$ii4j4HGR!vd%ji4k2MF!s2$k!tAEl3_H!~E%l!sSEm3_H!~F%m!sSEn3_H!#<t$n!sSC!y>Eo3_H3!ss$o!sSC!sL$Q!syEp2Zs!sR$p!sxH!#:jC!sL$!#4be2!sL'oi4q2MP!s2$!#QoD4r2M!z#%r!tRHQ!sLH!ul~!ul1!u:%s3Hsc!sS$s!sS'1!{g<t4El!-R$$4ti4u3Eh!s3%u!xjEv3Ew!sS%v!sS=i4w3HS!z4%wi4x3HRZ!s3$x!t/Ey2H!#4V$!#Sp+0!u>;z3H!u=&zi4{4Hstr!s4${i4|3P1!sz$4|i4}3HRG!s3$}i4~4HSPL!s4$~i503HA!~Q$50i513HDI!s3$1i521X!s1$2i531m!s1$3i542m1!s2$4i554reg!tN$55o").
Qed.

(* the state's shadow byte spilled to SP + 128; every other frame cell kept *)
Definition SP128H (m M : word -> option byte) : Prop :=
  cell s6a_segs M (SP + 128) 8 (S / 2 ^ 3 + 2147450880)
  /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 288 <= a -> a + Z.of_nat w <= sp ->
        (a + Z.of_nat w <= SP + 128 \/ SP + 136 <= a) -> cell s6a_segs M a w v).

(** * f + 0x2e0 (_tr_flush_block's return): block_start := strstart; strm = s->strm, strm->state (= S); the state's
    shadow byte to SP + 128; to the inline flush_pending's _tr_flush_bits call (ret f + 0x330) *)
Lemma fbr_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 2 = zw SP -> getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 22 = zw 2147450880
  -> getr regs 18 = zw ((S + 172) / 2 ^ 3 + 2147450880) -> getr regs 21 = zw (S + 172) -> getr regs 27 = zw S ->
  0 <= ds_strstart X < 2 ^ 31 ->
  exists R M1 M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x2dc)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_bits) : word) M s6a_rom)
    /\ DI M1 M (set_block_start X (ds_strstart X)) /\ AF M /\ agree_out [(sp - 288, 288)] m1 M1 /\ SP128H m M
    /\ getr R 10 = zw S /\ getr R 26 = zw S /\ getr R 9 = zw strm /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880)
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_huff + 0x32c)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 19; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_4 ()) [] "#6xEp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Eg0089S1Ff2f1f0O<g009PS1G!s]:Q1EQ1Ff2O8g00:dS1H!sO%5flush!sI$f3O4g00=JS1I!u;%=dS1Jf6g00>eS1KQ!vE$?HS1L!v3/Mg00?fS1Ng00@BS1OQ15Q1MO2dO3O2g00@eS1Pg01>cS1Q!t\&L!w%41Q!v}%RO1S1S!t%%TO1S1U!s2%VO2S1WO1S1XO3Q!tq$Q1Jf7Q!tg$!sx$!w`$YQ1NQ!tS&Y!tS&Q1Pg00]NS1Zg00]kS1[Q1Zp,1S!tX11Q!tM%\O1!s$%S1]O2S1^g00E6S1_Q1M!sX$1!ut+`O2S1aO2S1b!uL7!s%A1!s%O!t?&cO1S1dO1S1eO1S1f!ty'!s$/S1g!s=7!sE,h!s,%iO2S1jO1S1k!vr/8!vr-!tt%!|3$lO1S1mO1S1n!w&-n!w&,Q1iO1S1o!sr/9!sr-SO1S1p!sb-p!sb/ZQ!w\7!ur%2!tQ&qO1S1r!u>,sO2S1tQ!wG%uQ!uG%vO1S1w!tS/:!tS-rO1S1x!tS-x!tS/tO1S1y!sb/;!sb-!t[+!wU,zO1S1{O1S1|O1S1}!t#-}!t#,p,!{9$3g00CES1~g00C`S20g00D<S21g00AiS22f9O1!|B$DZS23Q!s7%Q!z6,eO1S24O2S25O2O2f9Q!#3;G!~\&<f;f:O<Q!tN$GOS26g00HPS27!}G:!s+/1!zp42Q!ut$28O1S29!yw02:!s,%;O!z932<!t::1Q!sT7=!th=!s/$!t7%!s^5>g00Id!v,=O6S2?!vR1g00K5S2@g00KRS2A!sV$O1!tO$7O1S2BO2S2Cf<f;O;!vb%M1S2!wFN=f<g00NBS2Ef;O1g00O\S2F!s2&Q4S2G!s2&RLS2Hf;O1O?Q1~Q1Ig00SdS2Ig00TBS2Jf;O1Q2J!tr&O3!sL%Q!sG$U\S2K!sG%K!sG-IQ2IQ2A!s?%!uT'O3O2O2!z1$W9S2LQ1>Q1>Q2LQ1BQ1B!s/,!uf$WSS2MQ27p,3RNGg00X[S2Np,2fxfB!|6$!xL=!yZ3!sA+!#6k+2OO1S2P!x@7O1S2QQ1NO3S2Rf@g00Y\S2SO5Q!tN'2!tN4!#6A4!tZ52Q1m!t+%T!tE9!tK'U!tK&Vf0Q2SO5S2WO4!w<$!xoN1f0g047DS2Xf?Q22f?O1O2!}H$Q!#=QB0O8S2Y!wN%gIS2Zg00_oS2[g02CUS2\!xM$IO2S2]g02EHS2^!s9%Q1WQ1VO4g00`OS2_Q2]O1S2`O3S2afAf!yU%g048dS2bf@f0O2!yf&!#5Y$2!#5Y,qO1!v$&c!#50/S2d!sZ<2Q1{O1S2e!sb+f!sb2g!sb<RO1S2h!s]&i!#=a%15hS2jp,1p!wc%kO3S2l!sj<\!tF+m!#9b,!#9_$aO2S2n!#90$2oO1S2pO3S2q!ss<3!ss+rO2!{Z:!yu/!#4U$!{;<s!ss&tO3S2uQ16Q15O1S2v!~S%^HS2wg00^hS2xf0Q2[Q2vQ2r!s/'i!s/'c!s/&!tw,l!tw&!sH'm!s/'fQ2_Q2v!~[$!s$+S2y!~d$`oS2zO3S2{!uu,4f1O2S2|Q1JfDf1O2O3!#FD$i201rpB1120!#3M$!s$1i211MpB0121O2i222M1!s4$!sA$31R!s3$3O2f0Q26Q27Q2<Q2=Q2>Q!#7B2Q2Cf>f=O;Q1~Q!#6qN@f?Q2Ef>O1Q2F!s,%G!s,%Hf>!#6]+!|7$J!s?%!#6S5Q2K!sB%!#6N6>!#6N6!tvSAf@Q2Ef?!tv%!s,$G!s,%Hf?!tv4?!tv>?!tv;?!tv5Q!#8??Q!#8:,!#6e'FQ2RfDQ!#6y$!#5YXQ2XfCQ22fC!#5T+2Y!s+$ZQ2afE!#4@%Q2bfD!#4;&!#3e$!#3/$!~I%!}Z%2u!{:$!zl'!zc%H!zc/!z^=!zY'!zS'!zN/!uINCfBQ2EfA!x&%!s,$G!s,%HfA!x&4B!x&>B!x&;B!x&6!s{/C!s{>C!s{;C!s{3!x}VJQ2RfH!x}dGQ22fG!x}9I!x}-H!x}XL!#4n$}!y$`!w2+E!w2>F!w2;F!w24!s]/G!s];G!s]1!wgVNQ2RfL!wgdKQ22fK!wg9M!wg-L!wgXP!}fd!vi+I!vi;J!vi1g00aO!#9jCLfKf=!#MH&bTS2~!sY/fL!sR'fKO8!sK%c_S30Q27!sB%fK!w8$g00diS31fKO1!s5%f@S32!sM'p!sM&!vn$!tT&fL!#Bt%0hPS33!su%g00iTS34!w5%33fLg00j\S35!#AB$Q2CO3!#ZZ$kiS36!w'$A!sw&0O1g00lBS37Q1@O1S38O3O1S39Q!sP'fNf1O1Q!s?%!#=y&41x!wY$4!wS1!t~$!v,1M!v,+L!v,$Q!v$%!s=$fL!uY%31fL!u{$Q!uv%M!sV&!uv4M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|XVSQ2RfQ!|XdPQ22fP!|X9R!|X-Q!|XXU!#;@d!xB1O!xB+N!xB/P!xB$O!xB+O!xB/P!sV$O!xB5P!x1+P!xB3P!xBAR!xBG!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!z-VWQ2RfU!z-dTQ22fT!z-9V!z--U!z-XY!z-d!wx%S!wx$R!wx+S!wx/T!wx$S!wx5T!wg+T!wx3T!wxAV!wxE!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!yOV[Q2RfY!yOdXQ22fX!yO9Z!yO-Y!yOX]!yOe1fV!wc/X!wc$W!wc5X!wR+X!wc3X!wcAZ!wcC!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!y-V_Q2Rf]!y-d\Q22f\!y-9^!y--]!y-Xa!y-e!wW$[!wW$Z!wW5\!wF+\!wW3\!wWA^!wWA!t62]!s}+]!t63]!t6A_!t6>!xeVcQ2Rfa!xed`Q22f`!xe9b!xe-a!xeXe!#@Fd!wB-_!w1+`!wB3`!wBAb!wB?!sh%a!sy3a!syAc!sy<!x;VgQ2Rfe!x;ddQ22fd!x;9f!x;-e!x;Xi!}ze3fc!w,3d!w,Af!w,=!sf%e!sfAg!sf:!wkVkQ2Rfi!wkdhQ22fh!wk9j!wk-i!wkXm!wkgg!vrAj!vr:fV!#_GOjfiQ2EfhO1Q2F!s,%G!s,%H!v>$?!#S/$ldS3:Q27fjg00mgS3;!ti&!#k}%g00noS3<g00oNS3=!s8$omS3>Q2IQ2Efi!#|k$11?S3?!s:/O7!yZ$!t''12QS3@!t''MQ3<!s%$=O1O1S3AQ!sw&F!sc%Q!sr&F!sr93WS3B!sr-!se+G!se1G!se-g014]S3C!sj$Q!#op&!v[&1SQ2H!sS$6!sQ%6nS3D!sQ$!sH$!sD'4!sD%87S3E!sA23!sA%9SS3F!wmMkfj!sg'<g01:hS3G!sK$!vf&!uy&!uA&!sQ'5!z+/!|{VpQ2Rfn!|{dmQ22fm!|{9o!|{-n!|{Xr!|{e!yG$lQ!{;3!z8'!yL'Efk!yL/!s5&!z3/mQ!zz0!zm-l!zm1l!s`6!zh:!s`0G!s`0!zc$m!zc9l!zc&Q!z^%m!zC+l!z^&Q3E!s<2!#8\$!zTNnfm!sb'<Q!zO-l!zO%!s,$!u$$!sL'!zO1!us+n!vU<m!vU1m!vU3n!vU<!s`0G!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'!vU-!}|VtQ2Rfr!}|dqQ22fq!}|9s!}|-r!}|Xv!}|jp!ya<o!ya1o!ya3q!ya<p!ya1p!ya3q!ya9p!ya1q!yK+p!ya-!s<1!yaTrfq!sb'!ya0p!ya%!s,$!u$$!sL'!ya/!uq+r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|R^xQ2Rfv!|RduQ22fu!|R9w!|R-v!|RXz!|Rjt!x}<s!x}1s!x}3u!x}9t!x}1u!xg+t!x}-!s<1!x}Tvfu!sb'!x}0t!x}%!s,$G!s,%!sL%5!{n0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$G!s,%!sL%5!{2\|Q2Rfz!{2dyQ22fy!{29{!{2-z!{2X~!{2e!xA$x!xA9w!xA1y!x'+x!xA-!s<1!xATzfy!sb'!xA0x!xA%!s,$G!s,%!sL%5!zN-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$G!s,%!sL%5!y~Yp+01AQ2Rf~!z%d}Q22f}!z%8p+01@!z+-~!z+Wp+01C!z/e!wz$|!wd+{!wz-}!s<+|!wzW~f}!sb'!wz0|!wz%!s,$G!s,%!sL%5!y_+Ef~!tJ+}!tJV!w#%~!se'!tM0}!tM%!s,$G!s,%!sL%5!yG[EQ2R!wT$!yJcp+01BQ22!s-$!yP<D!yP,!xr%!ySZG!ySeE!|>$!wq'!w<$!wtZC!ur&!sk$A!wz2!s:&Q2F!s0+G!s0+!sX+5!yS&!tGQD!x$&H!w;'!tG3B!tG+B!tG+B!tG+BO1O5!yMYI!yM&G!yMgF!yM&F!yM<H!yM1G!yM[K!yMe!whQ!s'$E!w6&D!wh$1~g01<:S3H!uj&Q1~!sz&!s6+Q2Zg01=QS3I!t1@!t#&EO1O8!v7$!si%!{'%3!vz%!$h5'EO2S3JQ1EO!#cb2!w%'!#ro=!yn1F!yn+F!yn+F!yn+F!yn]M!yn&K!yngJ!yn&J!yn<L!yn1K!yn[O!yna!s^%f0Q!y&%H!y&2I!y&'Q!x}IH!x}'!tj$I!x}/IQ!xp=K!#xaB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#to>!zP1J!zP+J!zP+J!zP+J!zP]Q!zP&O!zPgN!zP&N!zP<P!zP1O!zP[S!zPi!xa,L!xaRL!xa'Np+01M!xa/M!xa>O!#zRA!tNLM!tN'O!w7%!tN-N!tN>P!#vx<!z/1N!z/+N!z/+N!z/+N!z/]U!z/&S!z/gR!z/&R!z/<T!z/1S!z/[W!#5Yi!xOLO!xO'Q!w~$!xO/Q!xO>S!#|IA!vT%!sf=T!#|I:!y51R!y5+R!y5+R!y5+R!y5]Y!y5&W!y5gV!y5&V!y5<X!y51W!y5[[!#;hj!wg$T!wg>W!wgIU!wg+U!wg+U!wg+UO1O5g01?@!vuC!%+c'ra!#D&-,2HH!vo%1~Q20Q1E!sD$O2Q20!sN&!$zg'fO1S3KO2S3LO2S3MO2S3N!sa,21p,1SO2S3O!sp$!%'25!$z@4lO1S3PO1S3Q!$k-33RO2S3SQ!t=%TO2S3U!t='3Q21!#w>'!t|$Q1Z!#wO+2@Q1M!$[8,2S3VO2!sp$O2S3W!u+/!#m/'!sm,!#m@&!s[0X!s[1B!s[3B!tJ1K!tJ-Y!sm-Z!sm15!sm3!$'b,!s[,[!s[0!$pU'2S3\!s^&!s:'!w74cO1S3]O1S3^O1S3_!vy%`O2S3a!vy&bO2S3c!t1/g01@[S3d!yX$!tl/!s8'Q1Zg01AaS3eg01BAS3fQ2Ig01BaQ2H!uq'!tp$gO1S3hg01D<!sA/S3iO2S3jO2S3k!u_+l!tQ/EYS3m!tQ-3!tQ$!s8'!#hL$g01F^!tA3nO2S3o!s{+pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3w!#6V%NQ3w!#5GX^!#5G%\!#5Gf[!#5G%[!#5G;]!#5G0\!#5GZ`!#Pyd!vR$1~Q3UQ3v!v[Yb!v[&`!v[g_!v[&_!v[<a!v[1`!v[[d!v[e!vR$1~Q3WQ3u!v[Yf!v[&d!v[gc!v[&c!v[<e!v[1d!v[[h!v[e!vR$1~Q3XQ3t!v[Yj!v[&h!v[gg!v[&g!v[<i!v[1h!v[[l!v[e!vR$1~Q3ZQ3s!v[Yn!v[&l!v[gk!v[&k!v[<m!v[1l!v[Z20!v[e!vR$1~Q3[Q3r!v[X22!v[%20!v[go!v[&o!v[;21!v[020!v[[4!v[e!vR$1~Q3cQ3q!v[Y6!v[&4!v[f23!v[%23!v[<5!v[14!v[[8!v[e!vR$1~Q3lQ3p!v[Y:!v[&8!v[g7!v[&7!v[<9!v[18!v[[<!v[elQ3pg01H7p!#MEb!#HX$1F!#GA%FQ1EO2O2g01IK!t'i!sN'O2S3xQ20!s6'Q1L!%M0$3yO2S3z!tC$Jc!tC]A!tC'g01L9S3{Q3J!#Og71Q!#Ni$|O1S3}O2S3~O2S40!tP$ML!tPU!#Kq02O!#Oc,41!tl,S42!#nM$NhS43!#m@'41O2S44!s-&5Q1~Q43p,1Sg01P9S46O2S47!s=%!#P%+3VO2S48!s='!#OQ-S49!s='!#O3&3YO2S4:!s='!#N[-S4;!s=&!#N:&g01Q=S4<O2S4=!sV$!#ME'3jO2S4>O2S4?O2S4@O2S4AO2S4BO2S4!su$DO2S4E!sz$5Q4D!~:YB!~:&@!~:W!w;$!~:-?!~:&!%F1G!sc%0O8S4FQ!~^/A!~^1@!~^[D!~^d!vv%1~Q47Q4C!w#YF!w#&D!w#gC!w#&!%;\,!v[2E!v[1D!v[[!%;ed!vR%1~Q48Q4B!v[YJ!v[&H!v[gG!v[&G!v[<I!v[1H!v[[L!v[e!vR$1~Q49Q4A!v[YN!v[&L!v[gK!v[&K!v[<M!v[1L!v[[!%87d!vR%1~Q4:Q4@!v[YR!v[&P!v[gO!v[&O!v[<Q!v[1P!v[[T!v[e!vR$1~Q4;Q4?!v[YV!v[&T!v[gS!v[&S!v[<U!v[1T!v[[X!v[e!vR$1~Q4=Q4>!v[YZ!v[&X!v[gW!v[&W!v[<Y!v[1X!v[[\!v[e=Q4>!x>$!#>tB!tw$!%B+%1RES4G!u@$O!%Ao$1S\S4HQ27!s;$p,1SQ46!vc%!s=,!#Cg/!sB4@!sB>!#Cq,!sB4!#Cv,!sB3!#k7'4<!sB%2!%EL$0!#C|+f1O2S4!s:$1Zf2!s5%JQ3kO2S4K!#o'$f2O2S4Lg01TiS4M!t,&^f4f3O4!wC%S4N!wL+000i254len'!wZ$5i262P!s2%!$mQ%V5S4O!tu+!$5m'FO2S4PQ1Q!w9%O2S4Q!u/$g01WES4R!w9,!uA-m!uA0SQ20Q4JQ3oO2S4TQ!tg1!t_%!tY/XaS4U!we5!z]$!s?+!$t;0!s?-!#Gc-3!#rQ&nO2S4V!sK&!#l|/n!zk'!ze7!s$%!}wY_!}w&]!}wg\!}w&\!}w<^!}w1]!}w[!%0dd!}=%[!y&%!{a+\!}89\!}8>\!}8>\!}8>\!}8>\!}8;4IQ4KQ4LQ!|\+a!|\1W!zs>Q!|I+\Q4PQ!|1&Q!|+%\!|+/4SQ4TQ!ssBU!v853!s?0!{c9\!{c3!{X+]!{XS!vQ/]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1X!x$H]!x$5]!x$6X!x$E]!x$;]!x$;]!x$<^!x$P!#4XXc!#4X%a!#4Xf`!#4X%`!#4X;b!#4X0a!#4XZ!%8Wd!yr+_!{I9`!{I>`!{I>`!{I>`!{I>`!{IMe!{I1Y!{IH`!{I5`!{I6Y!{IE`!{I;`!{I;`!{I<a!{IQ!vO/a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1Z!wgHa!wg5a!wg6Z!wgEa!wg;a!wg;a!wg<b!wgN!#40Xg!#40%e!#40fd!#40%d!#40;f!#400e!#40Zi!#40lc!{0>d!{0>d!{0>d!{0>d!{0Mi!{01[!{0Hd!{05d!{06[!{0Ed!{0;d!{0;d!{0<e!{0O!vM/e!wI>e!wI>e!wI>e!wIMj!wI1\!wIHe!wI5e!wI6\!wIEe!wI;e!wI;e!wI<f!wIL!#3QXk!#3Q%i!#3Qfh!#3Q%h!#3Q;j!#3Q0i!#3QZm!#3Qlg!zj>h!zj>h!zj>h!zjMm!zj1]!zjHh!zj5h!zj6]!zjEh!zj;h!zj;h!zj<i!zjM!vK/i!w'>i!w'>i!w'Mn!w'1^!w'Hi!w'5i!w'6^!w'Ei!w';i!w';i!w'<j!w'J!~mYo!~m&m!~mgl!~m&l!~m<n!~m1m!~mZ31!~mmk!zL>l!zL>l!zLL31!zL1_!zLHl!zL5l!zL6_!zLEl!zL;l!zL;l!zL<m!zLK!vI/m!ve>m!veM2!ve1`!veHm!ve5m!ve6`!veEm!ve;m!ve;m!ve<n!veH!~1X33!~1%31!~1f30!~1%30!~1;32!~1031!~1[5!~1mo!z-=30!z-M5!z-1a!z-G30!z-430!z-6a!z-D30!z-:30!z-:30!z-;31!z-I!vG/1!vGM6!vG1b!vGH1!vG51!vG6b!vGE1!vG;1!vG;1!vG<2!vGF!}MY7!}M&5!}Mg4!}M&4!}M<6!}M15!}M[9!}Ml33!yhM9!yh1c!yhH4!yh54!yh6c!yhE4!yh;4!yh;4!yh<5!yhFg01Z5!#3|&g01[Og01[j!s8'!x$$g01]<!s83^J!s\-_OQ2[g01`eS4dg01aig01bmQ1<g01cSO2O1Q2_Q4dO1O3!vD$g01d`!sw%1g01f9!s2&!td%fIO3!uZ$g01gQS4e!t:-hSS4f!%ku&!s%/AO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lg01icS4mO5Q!sv,Q4mQ!sA$k3S4n!%:,&!sF+6Q4fQ4lQ!s\16!s\%Q4nO!$ucX3<!}H&:!}Hg9!}H&9!}H<;!}H1:!}H[>!}He!vb'8!vx89!vx-!w0%!&zB5!u9$!|y&!s_';Q1ZQ1W!$J`,q!$JT$oO1O2S4pQ4l!$MV'5!saA28O1S4qO1S4r!sd%sQ4l!$L_%!s%Q!&w$?!s$%S4t!t_>:O1S4uO2S4v!tR'cO1S4w!sZ;YO2S4x!sR$`!s~=4q!uO%y!w3$!ss<]O2S4z!ss$!&w?74oO1S4{!u=%|O2S4}!&d{$4~!&d{$50!uR>U!tR$51!t-=!s%2!$xa$S52O1S53!vc-2S54!tG%55!tG&6!tG:!tu$57!tB>!x$$!t,38!t,&9!t,&:!uN>9O1S5;O2S5<!v}A!u]/1!'$H$5=!y-+5>O2S5?!tx$i!si@!&nu$S5@O2S5A!uQ%!vg81Q52!uN-!uP$B!tlGr!sX/C!v[Am!sR/D!vV&E!vV&F!t<Gd!uE%G!sk'H!}s$1S!sb:3`O2S5I!td$^!~;De!tk,J!sY$v!sY@!~a$1S5KO2S5L!vz-!s8%M!sc=!w\$2S5N!vM,5M!v,&O!v,&P!}Y>{!se%QQ4lQ5D!ts>!t6&R!sO$8!sO>;O1S5SO2S5T!zW$}!#6y-!sO-3_O1S5UO2S5V!yd81!ve,!tI$W!%vn0!s$=!#;tXA!#;t%?!#;tf>!#;t%>!#;t;@!#;t0?!#;tZC!#;tl=Q!#:`>>Q!#:@$!#9@3>Q!#9,$!#413>Q!#8r9>Q!#8b9>Q!#8W$!#7x3>Q!#7h$!#6p3>Q!#6e$!#6&3>Q!#5o9>Q!#5E9>Q!#5,$!#4[3>Q!#4<$!#3^3>Q!#3<:>Q!#319>Q!~o:>Q!~W%!~K4>Q!~;%!}}4>Q!}m:>Q!}]:>Q!}J7>Q!}7%!|oN!s{/?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-<?!y-;?!y-;?!y-;?!y-;?!y-;?!y-;?!y-8?!y-R!#6uX!%dQ%3C!#6uf!%dQ%3B!#6u;!%dQ03!%dQZ3G!#6ulA!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O<B!|O;B!|O;B!|O;B!|O;B!|O;B!|O;B!|O8B!|OS!sy/C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk<C!xk;C!xk;C!xk;C!xk;C!xk;C!xk;C!xk8C!xkP!#6:X!%m>%3G!#6:f!%m>%3F!#6:;!%m>03!%m>Z3K!#6:lE!|4;F!|4;F!|4;F!|4;F!|4;F!|4;F!|4;F!|4;F!|4;F!|4;F!|4<F!|4;F!|4;F!|4;F!|4;F!|4;F!|4;F!|48F!|4Q!sw/G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP<G!xP;G!xP;G!xP;G!xP;G!xP;G!xP;G!xP8G!xPN!#5\X!%u+%3K!#5\f!%u+%3J!#5\;!%u+03!%u+Z3O!#5\lI!{q;J!{q;J!{q;J!{q;J!{q;J!{q;J!{q;J!{q;J!{q;J!{q<J!{q;J!{q;J!{q;J!{q;J!{q;J!{q;J!{q8J!{qO!su/K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x5<K!x5;K!x5;K!x5;K!x5;K!x5;K!x5;K!x58K!x5L!#4~X!%{Z%3O!#4~f!%{Z%3N!#4~;!%{Z03!%{ZZ3S!#4~lM!{V;N!{V;N!{V;N!{V;N!{V;N!{V;N!{V;N!{V;N!{V<N!{V;N!{V;N!{V;N!{V;N!{V;N!{V;N!{V8N!{VM!ss/O!wr;O!wr;O!wr;O!wr;O!wr;O!wr;O!wr;O!wr<O!wr;O!wr;O!wr;O!wr;O!wr;O!wr;O!wr8O!wrJ!#4HX!&%s%3S!#4Hf!&%s%3R!#4H;!&%s03!&%sZ3W!#4HlQ!{;;R!{;;R!{;;R!{;;R!{;;R!{;;R!{;;R!{;<R!{;;R!{;;R!{;;R!{;;R!{;;R!{;;R!{;8R!{;K!sq/S!wW;S!wW;S!wW;S!wW;S!wW;S!wW;S!wW<S!wW;S!wW;S!wW;S!wW;S!wW;S!wW;S!wW8S!wWH!#3jX!&0P%3W!#3jf!&0P%3V!#3j;!&0P03!&0PZ3[!#3jlU!zx;V!zx;V!zx;V!zx;V!zx;V!zx;V!zx<V!zx;V!zx;V!zx;V!zx;V!zx;V!zx;V!zx8V!zxI!so/W!w<;W!w<;W!w<;W!w<;W!w<;W!w<<W!w<;W!w<;W!w<;W!w<;W!w<;W!w<;W!w<8W!w<F!#34X]!#34%[!#34fZ!#34%Z!#34;\!#340[!#34Z_!#34lY!z];Z!z];Z!z];Z!z];Z!z];Z!z]<Z!z];Z!z];Z!z];Z!z];Z!z];Z!z];Z!z]8Z!z]G!sm/[!vy;[!vy;[!vy;[!vy;[!vy<[!vy;[!vy;[!vy;[!vy;[!vy;[!vy;[!vy8[!vyD!~VYa!~V&_!~Vg^!~V&^!~V<`!~V1_!~V[c!~Vm]!zB;^!zB;^!zB;^!zB;^!zB<^!zB;^!zB;^!zB;^!zB;^!zB;^!zB;^!zB8^!zBE!sk/_!v^;_!v^;_!v^;_!v^<_!v^;_!v^;_!v^;_!v^;_!v^;_!v^;_!v^8_!v^B!}xYe!}x&c!}xgb!}x&b!}x<d!}x1c!}x[g!}xma!z#;b!z#;b!z#;b!z#<b!z#;b!z#;b!z#;b!z#;b!z#;b!z#;b!z#8b!z#C!si/c!vC;c!vC;c!vC<c!vC;c!vC;c!vC;c!vC;c!vC;c!vC;c!vC8c!vC@!}BYi!}B&g!}Bgf!}B&f!}B<h!}B1g!}B[k!}Bme!yd;f!yd;f!yd<f!yd;f!yd;f!yd;f!yd;f!yd;f!yd;f!yd8f!ydA!sg/g!v$;g!v$<g!v$;g!v$;g!v$;g!v$;g!v$;g!v$;g!v$8g!v$>!|dYm!|d&k!|dgj!|d&j!|d<l!|d1k!|d[o!|dmi!yI;j!yI<j!yI;j!yI;j!yI;j!yI;j!yI;j!yI;j!yI8j!yI?!se/k!ue<k!ue;k!ue;k!ue;k!ue;k!ue;k!ue;k!ue8k!ue<!|-X41!|-&o!|-gn!|-&n!|-;40!|-1o!|-Z43!|-mm!y-<n!y-;n!y-;n!y-;n!y-;n!y-;n!y-;n!y-8n!y-=!sc/o!uI;o!uI;o!uI;o!uI;o!uI;o!uI;o!uI8o!uI:!{OY5!{O%43!{Of42!{O%42!{O<4!{O043!{O[7!{Ol41!xj:42!xj:42!xj:42!xj:42!xj:42!xj:42!xj742!xj;!sa/3!u-;3!u-;3!u-;3!u-;3!u-;3!u-83!u-8!zpY9!zp&7!zpg6!zp&6!zp<8!zp17!zp[;!zpm5!xO;6!xO;6!xO;6!xO;6!xO;6!xO86!xO9!s_/7!tk;7!tk;7!tk;7!tk;7!tk87!tk6!z:Y=!z:&;!z:g:!z:&:!z:<<!z:1;!z:[?!z:m9!x4;:!x4;:!x4;:!x4;:!x48:!x47!s]/;!tP;;!tP;;!tP;;!tP8;!tP4!y\Y!%&l%4!%&lf4!%&l%4!%&l;4!%&l04!%&lZ4!%&ll4=!wq;!$~6:4!$~6:4!$~674!$~64!s[0!$y=:4!$y=:4!$y=74!$y=2!x~Y!$xu%4!$xuf4!$xu%4!$xu;4!$xu04!$xuZ4!$xul4A!wV;!$tD:4!$tD74!$tD2!sY0!$oK:4!$oK74!$oK0!xHY!$o'%4!$o'f4!$o'%4!$o';4!$o'04!$o'Z4!$o'l4E!w;;!$jR74!$jR0!sW0!$eY74!$eY-!wjY!$e9%4!$e9f4!$e9%4!$e9;4!$e904!$e9Z4!$e9l4I!vx8!$``-g01l?!uz'g01mR!v;C!&s`3!vH$!&vO%O!+ro%g01nfS5!+[V$1YO2S5YQ21O3g01oF!sp&3HWF!vA&0!%E|0;O1S5Z!%DL$[O!+x]-2Q20!s5,Q!%L=75[!%Aw&S5\!s,%]!w|$2g020U!tL;3O!+to-2Q23!s5,!&w?%!%KA$^!sq&1d!sq721Q3i!se%3i!s^&4uO2S5_O2S5`!sa$32S5a!w0^Q3=!+@#'1Ng024IS5bg024eS5cg025PS5d!sL-!uF&!+@e'O2S5eg025hS5fg026MS5gQ2IQ5dQ3eQ23g026lS5hQ3=Q21g027NS5iQ2IQ2!sc$j!tN,!vZ&!sD%!t--kO<Q2_g027hS5lO1g028TS5mQ!s3&94S5nQ2I!s3%RS5o!s3':0S5pg02:TS5q!s;';?S5rg02;^S5sQ5sg02<>S5tg02<^S5u!z5$2=IS5v!tu,wg02=lS5xQ!s<%!tm-yO4g02>SS5zO7g02?3Q!t;&Q5tO2S5{g02?Uf0f2!uR$wg02@GS5|O2S5}!{N$!s9$gf0f2O2Q5|O3dg02AS!tM%f1O3O4S5~i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q5ef0i2:7__arith!s<$:O4i2;7liafas!sO%;Q1NQ5bQ5c!w{$!+E}&<Q4lO1S60!xa%!{@+hO2S61Q5fQ!xW1Q5h!x95kQ60Q2h!xB&!sb%2!x=$!x'$Q!x3&Q!x-&Q!x%&Q5p!vb,rQ!wm$Q5tQ!wc$Q5yQ!wN+!sy%3O4Q5zO7Q5{Q5~!v>%!v2%!v%&61f0!uv'!uk%O@g02B2S64g02C9S65Q2]Q3=g02D5Q41!|W%2sp!|\1O6S66Q!,BP'21Q21O4S67O4S68Q!sl&!u}&66Q!s?%9O2Q42Q!&~gb4W!#:$%U!#:$fT!#:$%T!#:$;V!#:$0U!#:$Z!+t'd!&~Ce4[!v[&Y!v[gX!v[&X!v[<Z!v[1Y!v[[!+q7d!&~Ce4!&d~%4!&d~f4!&d~%4!&d~;4!&d~04!&d~Z4!&d~e!&~Cd4!&[%%4!&[%f4!&[%%4!&[%;4!&[%04!&[%Z4!&[%e!&~Cd4!&QT%4!&QTf4!&QT%4!&QT;4!&QT04!&QTZ4!&QTe!&~Cd4!&H^%4!&H^f4!&H^%4!&H^;4!&H^04!&H^Z4!&H^e!&~Cd4!&@L%4!&@Lf4!&@L%4!&@L;4!&@L04!&@LZ5!&@Le=Q4>g04:A!tW$!uY++04lp+04M!#Ol-mQ1tQ!y2+l!'n[$4;!uk$n!sa/mp+04N!sa/n!%i,&21O2S6:Q4!&A,+!sl$<k!sP&o!s>+!w-&1S!'ot$4nO1p+03fO7!s~,oQ!'j;-5UO2S6;!$$9'g02USS6<Q2IQ6:Q2I!v_$?Q5m!,Ae$6=O1S6>g02Y6S6?!sz%51Q1Pf0O1Q4lO4g02Z6S6@Q6=g04>4S6A!u202O2S6BO3i2<1z!vw$<f1p,1Sg04?1S6C!tX$1O6Q1IQ6>Q!t4+0!,^l'!t6$Q6BO3g02]8S6Dg02]YS6Eg02^aS6F!tg'g02_gS6Gp+053g02`kS6HQ2IQ2[Q2I!vI%[!u]$W!s9'!'Js%!s=%!x#$50O1!s6'!vW'2_Q2IO1O3S6I!,\,&g02aHS6J!s0$bOS6Kg02cRS6LO4S6MO3S6Ng02dVS6Og02e^S6Pg02ffS6Qg02gnS6R!&+G6!s%U60O1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jg02i6S6kQ1!'rI$6lQ1`O2S6mQ1i!tl$=O1Q6kQ21O1O4S6nQ2[Q!x#$j>Q2zg02kF!sF'!sN/o!sN%Q6OQ6PQ6QQ6jQ6kQ1]O1O2!t2&p!t2:q!sb'!sk/jQ1sQ4hQ!w:/!u;%rO1S6sO1S6tO1S6uO4S6v!tu'4?RS6wg03AgS6x!tZ$j!tM&yQ1iQ1!&&E$!,yS$6zO3S6{Q6xQ6jQ21Q5@O3S6|O2S6}!tZ-y!u/:~!u/921Q4l!u/&!tr$70O1S71O4S72!sP'wQ!tm&QQ7!s{$5U!vI,73Q1iQ!tm$74Q!t_$75!t2,!sE%!t_576!t_4!t5$71Q5UQ5SO3S77!tF$RQ!ve$78Q1LQ5ZO1S79Q5>O3S7:O2S7;!sf,77!tO&<!tO-!sw$4lQ6jO4S7=Q2_Q6E!|~$7!sk$?O3S7@O3S7AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7Kg02n2S7L!#3+&!~f$3RQ1tp+02B!#UJ$p-0!~P$!#T<0g02IhS7MQ2If1O2S7NQ!#YI+JFS7O!#TK6g02JjS7P!#Tg8!#T~?wg02LTS7Qg02M;S7RQ2IQ13O2S7S!#U0%S7Tg02oGS7U!sp7f3O6S7VO7S7WQ37Q5sO1Q7TO8!#Uh:i2=4__x!,hv$=i2>4__p!s4%>S7X!v7&1!#_p%f0O2S7Y!v+%Z!s:&!s3$!&ja+12=!s+$>S7\f0Q3Tp,1Sp+03EO3!#Vy$i2?;!#Yo%_de!#ZS$?S7]!#Yv%!#Xb`w!#Xb+3RO2S7^!#XbB!'6[%RO2!#Xj&!#Xh$S7_!y4+!s%%!#X;&!y=4okS7`!tM$!tz%f1Q!s6%!s+&!yY$2O2S7af2!sK'O4!s2/O4S7b!uZ+!yq;30IS7c!uv8!z0:!y>:4O6S7d!vj@g030mS7e!u8$SQ7^O3S7fQ7Q!#a1&iO2S7g!v}&O7!tPR5O6S7h!x<A!t=$g02L1S7i!v~$!tH%MO2S7jQ10Q3|!#3/$k!tU+O7!{_,O!vHO!ynA!#ct'2!s%O!&<3Q5!,~Z'!s$[S7lO2S7m!vV$31PS7n!vg$!#3Q$!{w$o!uC&4!}o$pO!#ak&S7q!wr;6O6S7rO7S7s!v{+!x#EQ!wz%!wo%5G!wo%t!wo'8!#4C<!#4;&@4__x!#H_$@!#4A$i2A4__p!s:%Ai2B4__p3!s4$B!}]2g0323S7uQ1~f!+19%f0!~r&v!z{$O2Q1~f3Q20Q7vQ3~!#J-$!#5C%7lQ1Qf2!vD&wO2S7xf5O2S7y!'FR&!ss&z!'gL+!u[$2S7{O2!#5f'!#5l0@!#5r$!s+$A!s+$Bf0Q40Q20Q3{p,1SO2S7|Q3O!#eK&Sp+02ap+02iO7!#4N,?S7}!#60&!#4B3Q!#:J+!{UX7S!x-$!~Z'!{d&sO2S7~O3S80!yJ'8!xwB80Q5xQ7f!#3++!xb@Q!#9c&f!wv&!tB$82O2S83Q23Q82Q7v!#Nu$112=f0!#JD$!v6/O:Q2LQ6=Q6=Q1~!#Jx2!-%F%g032MS84Q!#JN$4Q!#JIU1O1Q!#J0+Q6JO3Q6KQ6LO4S85Q6mO2!y~%!,4c'O4Q6@Q6=f0O2S86!#x++2ZXS87f0O1Q84Q85!#Bf'2O3S88O2i2C2bs!vC$CO2eQ!#Le+Q6MQ6nO4eQ6DQ6EQ6NQ6oQ7JQ5j!t+%Q84!sJ$!sx'S89Q89O3!sk4oO4eS8:!sn-qQ7IQ!#Ar5^!#Ar$7]Q7_Q!zE~!zE9]O2S8;O3S8<!zE+=!zEB<!zEb!tB$>O2S8?!zE$>!zEi!x\'p!yA7!y7$88!#W9%!xe7q!xe4HQ!x/0vQ7Gg042TS8@!#To+!#WN+!#RM$!s0'f3g02VMS8AQ!#Rn0I!y`&!{^+f0O!#6t$<!xjH!xSBg036;S8BQ!#Fe'!weAS8C!tb+f0!tZ%1!s>$Df!&ji%!&Is$!wV/Q5X!uI-!#7Y$2@Q1YQ3eQ4hO1S8EO2O2S8FO2g043bS8G!sX-8F!{MI!#?ZO7T!{gD5x!#<6/1e!&\F%!{^%H!#@}-!t2l:!t2-O7!#=?B!|<&7YQ23f0Q25O2S8I!#<8$7[Q23f1Q5_!|<&!#;U'!wp/p+04hO2!|M03O6O8!|QNjO2S8JQ1s!|T$4h!|O'!#5Z%!#6[/uO2O3!|f>v!|f1}Q7FQ!{{$!#8i$IQ7u!#>C$Q2nQ6zO2S8!$3e$!+Nz+5@O2S8LQ2o!#bC'<g04@ZS8!,y,&SQ8L!s,$46!s,&fI!#6I~7Q!|o,S8N!y+H!#60U!#:{$O!x{%!#5|BS8P!s^%!v2'O2S8QQ23!v0$!vj&46O2S8RO2O2e!vAJ8N!t~E8O!tf=Q8QeS8S!#54e!#:[0!y,%TO3S8U!wW$f!#5HG!tP$!#:&%5@O!#A;$!u4>20Q8LQ8RO2eS8VO<Q6:Q!#eD,!z}+!#>Y%yO2S8W!{0$!s<-!|`$X!#hc$8Y!{D'Q8X!u<&Z!s4$W!#Gr%!|U6}!|U1~Q7E!#?44p!#Fa%!#?5,8P!#<'Oy!#<'X~!#<'3D!#<'/72Q7C!~U1!tb>3Q!+g~%4l!#4$7!#j2'!#3~,!#<0%!#=1+!{T%!'-r,!s/'f0!tW%!s@-!#=&'!sI+!#=%18CQ!#;V$!tH'1S8[!y<05X!sv,!#;W2lO1S8\!#;W$]O2Q8G!sR,8]!#;Q~!#;Q:!|W13`O2S8^O3S8_!#Pz21fO1O3S8`!#5C'a!#;mt<O3S8b!#5u'S8c!#;nM!#QD&!u;$d!+\9$8e!#;y0!$@q%SO2S8f!wO%g!#</2!#rk&+031!#<-7!~V1!|bGJ!~O$!{/=!}'%7!~s$h!#<4>72!|o075Q7B!#<491[Q6;!&af$8i!#<?%j!#<?&8L!tf$i!#\_$8k!#<>+Q8MQ6;!st$8L!&{=-!#<=&5!#K`~!#K`45UO2S8lO3S8m!z9+n!#K`AmQ5xQ8_!#K`Z!tB%oO2S8pQ23Q8oQ8d!#<b+Q!~Q1S8!#{y$!'0n,6;!$@#$6;!#x|/4<!#7{%fIQ8SQ!#9;D73O2S8r!#9;$!#8}&!#8r%r!#8r;75!y;16Q7A!#8r,!t^,3`Q6;!+S>$!xB%7XQ!#h/$b!{m23!#5:/!#gzk8!#goJ`!#go2!#glGQ!#f|CQ!#fwQ!#f\@Q!#65%!#f>Eh!soH!#eXO!#a}I!t%&!#ajL!s+$!#ab%!s+$A!s+$!#aR2Q!#aM,8d!#aC28d!#aC+!#`|-`O2Q!#`i[!$%K,Q3\!$/B$!zv-2M!#`p5Q8q!#A?N73!#A?W76!#A?3@!#A?0;Q7?Q!$R~c4j!}C&!$M7%=Q4j!$Re/zO1S8sO2S8t!$M,9=Q21Q5jQ4jQ8s!$L{%!sX%u!$L{c!#s?,!sy%v!~NC8t!$L{2!uW04jQ!$O[&8s!$Mw$8w!uO9!uF%8u!$OL%!$OAd8vQ5xQ!$O6D8w!u93S8xO@Q64Q!$ND'4j!$N?'8yO2!#4|'!#4v:!#uI$af!u%+O4S8z!#53Y!#DAF!#oH-!/&E%2S8{Q7pO3S8|!s-$!#R[/!#3{F8|!#5o+!#sVu7m!t30Q7d!t6/!v&]!#?q'S!#ga$}!#@5,!vF$8{!#du&VO2S8~O3S90!s9&79O2S9!#[A+!t@G!sc+5>O2S92!w1%!#A6'!#7[S!#7I-!#DK%Qf1!#q=$93!s-$!#DG'dQ9!-`i'7xf3O2S94!s_+f2!#Gc$95!sl&3!uj%96!u_&7!#R1'96!u5&8!s^&UO2S99O2!#8;Bf0Q40!#7s0f2p+02jO5!#7p-i2D2A!$$x$D!#Ao3!uQ$:!t{&;!s?-8O2S9<!t|$!ty,<!ty$!s1$:!tw&=!#B87;!#B80<Q7>!#][:!#BC&!tQ%>!#HH,6;!#H=,!#8Qa!$3%%!#8V2!s=+!$^_08sO2S9?!$^_K!#6B&!$^Th!#8LD9?!#8L3!#69'9Q!#6$7!#6';!$+j/2!$+d/!{;$@f3!#6K,9AO4!#6\/9B!#6\|8{Q7^!#6>V{!#6>~!#6>%!#8I/qO2S9C!#8D$9D!#N>&9EQ7hO7S9F!#6]_!#6G$!uK+!vXJ8T!#5e[i2E4__x!#Zq$E!#5s2!}t-f!$4&&!#5k&f1O!$$U2!#66$O2S9Gf4O2S9H!se&95f3!#3a&f3!#b9$!#5NEE!#5T2!#3Y$!#5X16!#5X-!#5R%!#PQ69;!#P>-!#4|9<!#4|0!$=|'!#^|,Q!$Kc'p,1Sf1!#5D01I!s3&!#^g:p!#du4!$v/%!#^?%!s2&!#^:~!#^::f!y\$!#]f'9IO7S9J!{8+!#\jQ7v!#\`$9KO2S9LQ!#\F2p!$<`'!#qIZhQ5U!#\3?J!#\$?=O4eg036bS9M!x`%O2O6!s$?g037CS9N!sm/!$DP%nQ7KO3O4S9OeQ9Og038J!s?$!tB'2Q85!/'}$6E!yp$!s/%!$E9&!$EV+!$FG&!$FY'!$G-'!$Gq+!$Fk'!$H^'!$I3'v!sJ4!$K34n!{>'!/,B-!s$5S9Pf0O4Q!ug+2Q85Q9PO4S9QeQ9Qg039XS9RQ!$W{$!$Wx$5!/-l&MQ1NO3O2S9SQ!/IU$~!sO9Y!sO+TQ1kO3S9U!sR<n!sR+VQ1oO3S9W!sR<p!sR+XQ1wO3S9Y!sR<x!sR+ZQ1yO3S9[!sR<}!sR+\!/5F-9]Q5bO2S9^O2S9_O2S9`O2S9aO2!$Y6$9RQ9UQ9a!$Z#$9RQ9WQ9`p+04l!s4$YQ9_p+04k!s4$[Q9^p+04j!s4$]Q5!$`4$Q1NO4!s$,!ts,9SQ1PQ!$33'5!$33V2!$33=9bQ78O2!,nY&!tC&T!tC&9bQ6QQ6pQ6kQ1iO1S9cO2S9d!sW4V!sW,9c!sD4X!su1m!sJ$S9e!sO4Z!sO-l!sD4\!sD-j!sD&5bO!$_7,S9feQ9feg03:3Q9b!vQ%2[Q2\!$=,$;;S9gO2S9h!$y7%9gQ1MQ78O4Q2[Q!s=0YQ9d!s=6nQ9c!s=6pQ9e!s=6xQ6l!s=6}Q6jO4Q2_Q9h!}g1S9iO3S9jeQ9!y:$1~Q3O!#zs'!$D3R!s%~!s%&5]O!$DFB9k!sIC!s$CS9lO1S9mO2S9n!#@/$!$O~&Q1WO2S9oQ23Q1WQ!sJ%pO2S9q!sM&3x!v]$!|#&!#J:$rO2S9s!sn0!|:%!#UX$9tQ!,3d&53!#JJ$9kO1S9uO2S9vO2S9w!t+'\!sQ$!#Lu&!tN%xO2S9y!#3?%zO2S9{O2S9|O2Q9RQ3OQ9!#hY3!$Qb'H!#hT6!$U|8!#>t]VQ!#>G$}!$G{IS!#]y+!uY%~!#?7&:0!#ElG!#EX&1~f1Q9KO2S:1!#t[$!sv$:2!$Tt4f0Q3O!v5:O4Q9RQ9qQ9|!s/$oQ9p!vIy!v6Ap!#LL/S:3Q7VO7S:4!vvI5w!#KR,SQ8~O3S:5!#Ih&!vvHS:6!$Xy/4!$Xy$:7f1O2S:8!|5'Qf1!#Wk$:9O!w36S::f0Q3M!#Hb$+03L!zF~!zF/!z6C!#F</:;O7S:<!v{I:5Q5xQ!zh+!zeU20f0!#Fm$:=O2S:>Q23Q:9!zp$!zm8!wE$!v`$O2S:?!vj;!z{&sQ9{!~n$xQ9r!~n3z!#X`'+02m!wR~!wRR!$%y%yO2!#TS4!#3IE!#Xk'!wT[y!#]g$3f!#[,$!#3<8x!v[>!wC&wQ9z!s/$tQ9v!wC2!#8J'5O1Q25O2!s5,p+04k!wT~!wT/!$B@/!#7ELu!wa,!w&T8I!v{'9u!{J=!#;t'5O1!v;B!w4&yQ5b!{Q$\Q9x!{Q3!#|t04!v|~!v|0aO7S:@!w#+!#:fV8eO2S:AQ!#:\:\!uP?O4!#Il/!#?s-g03<CS:B!#Il%6!#IlV3!#Il=:CQ6iO2S:D!#dg$:DQ9m!#[A&!#AH':BQ:CQ6rO2S:E!sO&E!sO>sO2S:F!sO&F!}U$!sO9tO2S:G!sO&G!zp%!sO770O2S:H!sO&H!tI'!#Ij-S:IeQ:Ieg03=GQ:C!#Ic%5gQ2IO2S:JQ2^!#g'%6iQ9mO4S:KQ2[Q!s@0r!s@&L!s@4sQ8sO4S:M!s@4tQ9uO4S:N!s@370!st&OQ2_Q:JO1S:P!#IW,:QO2S:ReQ:R!{C%eQ5beg03>P!x^&7!x^W4!x^=Q:PO2S:SeQ:SQ9Rg03?YS:T!#UV%6!tD&8!tDW5!y|?UQ2^g03@aS:VQ2!$xx$m!$x`':WQ2zO4S:XO4S:YQ1~Q!tb-!sc$Q!s^,p!s^,Z!s^&[O4S:\!s^?|!sP&]O4S:^!sP?{!sP&_O4S:`!sP>74!sP&aO4S:b!sP?:!sP&cO4S:d!sP?7!sP&eO4S:f!v$BjQ1]Q4|O3S:gQ5|O4S:hO4S:i!tZA!sP%jO4S:k!#K`$:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:r!#Kt$!#Dm%v!#sM'1u!$6g%fO2g03BmQ3gO1S:s!sQ&3hO2S:tg03CRS:uQ!/xC&:v!sr't!sr%21!s?&w!s4'u!#gc0S:xQ:uQ!+$}&:y!sN&4}O2Q!s\+4~!s\3zg03DCS:{Q1M!%#o$:|!$+[&MO2S:}!t?'`O!$+t'!t0$~!so0;!#;4&!s\$;1Q5bg03DkS;2!t$%f1O3pB0000i2F2HapB012FS;3Q!sS$Q:w!#8f,FS;4g03EO!#Ty$YO2S;5Q!,|d$21!s7$!s1&5!sB$6!tZ17Q!uF%3KO2S;8Q!u;+3K!u;+3L!v%2;9!tX&!u$%3K!u$,!tz':!sH&!ss&!sh/!sF$;!tF&4uO2S;<!tF,4u!tF+5_!tF3=!tF04u!tF5>!tF0!sh0!sF$?!uf'}O2S;@!uf-}!uf,!xi3;A!uf1}!tF5B!uf1~!tF3CQ:uQ!+,`&;D!tn'8!z1/59!tF3E!s\$!+/E%;F!sN'4!s\05!s\3G!s\$!+$=%;H!sN'M!s\0O!s\3I!v8&5;O2S;J!v8,5;!wX,^!s\3K!v805;!v85L!wX1^!v83M!tF&24O2S;N!tF,!/5w$!tF$2!uZ4O!tF024!tF5P!tF0!sh0!sF$Q!vD$!+-b%;!#4@&5D!vD0E!tF3SQ:uQ1^!s\&T!sN&1^O2S;U!s_,1b!s_3V!$Ab0!#|hH3Q!#|I%!%&[/a!#|k/;W!s5/O4S;X!#F=C!s=9!#VRF!$01$CQ7~O3S;Y!#yt&!#|?A!t$G!$RM-!00+&O3S;Z!t24TO8S;[O8!#}]Y7qQ7h!%&3y!uA$9C!#VW&;\Q7r!#N,J!w$/7SQ7gO3S;]!sq+^O8O8S;_!$4'M!#}<&B012A!z>4!zg%Zf2!$h1$!{],f2O2S;!+]1%S;!+V2%Q!$4B$4!#}`'21f4O2f6O2S;b!su,3!$ET%!{e1!+Ll+!#}O7!s+$Af0Q3TQ4!$di%2spQ1ufDp+03Bp+03^O!u_%:i2G8__sat17!uw%Gi2H!s8'!sJ%Hi2I!s8'9!s8$Ii2J!s8&8!$/N$Ji2K!s8'!#|U$Ki2L!s8'!#y`$Li2M!s8'!#M~$Mi2N!s8'!$06$Ni2O!s8'!$5{$Oi2P!s8'!$#[$Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8&9!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[4cstr!s4$[g03F@S;d!#BY';e!-?j%2IQ1aQ2!}e$fO1S;g!s<'tQ1ZQ2@Q1aQ1uO2Q5X!sd,h!%QC+S;ig03FaS;j!sF,kQ:!#Nz,;h!#8\$;h!sE$!yv'S;lg03GHS;m!s`,nQ23!t`&2S;o!sk$!s7$!sk%0Q;h!$[Z$!sk+pg03GoS;q!sk,rQ;f!u='u!uS$!sS'sg03HUS;t!sS,u!sS,;hQ1t!sS,v!sd$!s=$2IQ;d!#C,,w!v]-!%z[$S;xO1Q!$+G'!v['Y!0-''!s^$yO2Q5Y!v\/zQ;j!sG-{!#ET&!s4$|Q1~Q;6Q23Q5Y!s:$!un,}Q;m!s_-!vF%!tZ$2!vT'Y!t:$Q20Q!%|P$!sd,<0Q;q!sd,<1Q;x!u{'y!vP/<2Q;t!sO-3!sO,5Yp,1S!sP,4!sa$I!t:$If5Q5ig03I;S<5g03IaS<6!uO'O2Q;|eO1S<7Q!$wS,!sA%S<8f=Q5iQ<5Q!sY&!yK$Q:~eS<9O1S<:!#4u+8O2S<;Q23f!#C#%<<O2S<=!#[l'!#670!s%%[Q5lg03VWS<>g034=S<?!#x]$4fS<@Q2IQ4iO2S<AQ!s?$Q!s:&hO2S<BQ!sS'JBS<C!s1&k!s-%K!%y9'<D!s\'gO2S<EO3S<F!s9&3AO2S<G!#S%$g033QS<H!s}+KjS<I!s1%L!$34$!w@$J!sc'=O2S<KO3S<L!tm'C!s+$!t@+jO2S<MO3!sE'F!s/'GQ!t$$Q!ss,!%~@&S<NO3S<OO3O3S<P!tg&5OS<Q!wC$!#A%%O3!#A'7!#A765!$>s%4O2S<RO4f5!#A0,<Sf5!#AJ+!s@-!#Ai4!s{85O2S<T!s{3U!s{+!sV-!s6$9@!sP1V!#_I%!#BLWg03M<S<W!#?KU!$L\$!x>$XQ8BQ5w!#ep&6S<Y!#?SH9CQ8B!#?S$g03M`S<Z!xB$X!$?c%29O2S<[O3!s6&3PO2S<\!%%{+8!#Av|!t@%4qO2S<!#A6'<^!%Bj:!um$_!#CWE!s=9!wIW;Z!w>4`!w>I;Y!w>+Q!w9%;ZQ7SO3S<aQ<]O3S<b!w%L!t8@<\!tr0!#GSZ!w:98O6S<c!#mUA!#JJ'!$H=%!#vo+<d!#nBK!$U\06zO!$T?&!vE'S<eO8!s$'!#GALi2\4__x4!s4$\i2]4__x5!s4$]!#G]?!#:~$xg03NCS<f!#:W&!#A%%f2!#=K'f5O2f3!#==+Q;bQ;fQ!sY,h!#>;&Zf4Q1sO!sa+af3!#H#%<i!sd+!t,%5Q2!$4,$f:Q!$Fc$5!%HD$<j!-QX%!s=+!#_5'!#HI'!s+;!#Ha6\!s+$]!#Hm2OQ23f!$u0%<kf5f;f4p,1Sf<f:f2fAflp+03ZO<!w>$!$V''^2H!#F>$^i2_2H!#EH$_i2`2r!s>%`i2a2q!s2%ai2b2H!x$%bi2c2H!x:%ci2d2H!#Er$d!sh'e2H!#FP$e!s+$0i2f1q!s1$fi2g2H!#G#$gi2h2H!#GE$hi2i2H!#Gc$i!tc'j1H!s1$j!#pA$!#L<&Q84Q:UQ6mO2S<l!$jv&!#c8$<l!w%,O2eg03N`S<mQ:UQ:WO2eQ2wp-0g03OeS<n!#da%:XO3g03PBS<o!#e&,g03QFS<p!sL-S<qO4Q!sv%<qO2n010!s#$20101eQ:YeQ9RQ:\Q:r!#e$,j!#e$+b!tn,Q:sQ:tQ:vQ:xQ:yQ:zQ:|Q;0Q;3Q;4Q;5Q;7Q;8Q;9Q;:Q;;Q;<Q;=Q;>Q;?Q;@Q;AQ;BQ;CQ;DQ;EQ;FQ;GQ;HQ;IQ;JQ;KQ;LQ;MQ;NQ;OQ;PQ;QQ;RQ;SQ;TQ!#XID!#WX~!#WX'8;O3S<r!#5e2!#VG/!#Sdx]!#F'$!#SN&!#Rj[bf1!#Rj4!s+$G!s+$!{$%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[Q;d!#^L'<sQ!#O_+^!#O_,b!#O_%!sN't!#L%,<uQ;j!sA,v!#OZ/<t!#OZ$<t!#OZ0<wQ;m!s[,xQ!#OJ-!s[%0Q<t!#Kt1yQ;q!s[,z!#OE,b!#Ks/{Q;t!sN,|!sN,<tQ1^!sN,}!s_$!s=$2IQ;wQ;zQ;{Q;}Q;~Q<0Q<1Q<2Q<3Q!#LC0Q<7Q<8Q<:Q!#K#;[Q5lQ!#IC&Q<E!#Hp3GO3S<~!s='NQ<L!#v$%<Q!#H5-S=0!#H8K3Q9@O4!#b8/=1f3Q;W!$`&1=2!$%TY<^!$]O$=3!#C0Z!#BBI<rQ8BQ!#A~M!#A2:rQ!#@7/<eO8S=4!#?NP!#3'>1~Q;`f3O2S=5Q!#>M-3Q1]!#>M-2O2f4O2S=6!#>M+~f6!#>%%3Q3R!-lM'!s:+!#8J'S=7!zq&=8!#>7E!#>'/<kf;!#=u%2fA!#=q$8S=!#]4$!$^G-^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!sJ-!#=D%!s+$!&K>$g!s+$!&Jk$i!sz-!#=$9pO2S=:!#=$0=:!#=$/!#<'%:Z!#<{'Q!#<v+[O3Q!#<q/Q!#<l+[O3S=;!#<l'=;!#<l5\!#<l$^Q:q!$_}1!$]'&8L!wE&<O!$n-&!$H5$=<!$H5;JO3S==!un$!$3ph!$GqJ!%HK$!%=U+!$3{N:1!z3&1!$eF$!#EJ/!$4$/O!u^0>!u^/O4!$dy1!xb6jO2S=?!#7}%!xb'?!tC,!xb,6|!xb7]!xb>]O3S=@!xb,@!xb6^!xb%`Q:p!#BP+2o!tZ%8K!#BHX:u!#^X$aO2S=AQ3O!#sL+2n!#je1=B!#Bw~!#Bwm;\!#B?~Q2IQ;`!#B0d2nf>p+03Cp+03_!#B0~!#B0Fi2k!#kF&!v6%k!s+$[!#g['!y8$C!#BC'p!#gH,a!yB$!$lM&!sP%D!#BE,=E!#gH'!sB$F!#BF/=!$<_%=D!#BF0=G!#gE'!s\$H!#BG/!s\%0Q=D!#BG0=I!#g='!s\$J!#Ax+2n!#BH-=K!#g='!sO$L!sO,=Dp!#g=-=M!sa$I!t:$!#BJo!#AX,!#@gD!#@H~!#_|,!#@H6!#?]n!#?S,f3Q!#?:,!#>^NQ!#>C~!#>CJyO2S=N!#>C1N!#>C66{!#8_6_!#8_=_O3S=O!#8_+O!#8_5`!#8_$bQ:o!#8_+8k!#8_%j!#T%~!#T%>:u!%PL&!ta&6;O2S=P!#9P+8i!#9P0!#8c4!#^33!$-,E4!#jG+4!#JP-Q!$-B6!sH-!s_+!so,<R!#j{^!$&GM!%&I$dO2S=RQ8lO3S=S!#Uz?!tW;s!#K+Y!tyF=R!t`'!#i^GP!#=%:<c!uK/^!#dcT!s+$\!#3b/B!%Jl6!s%&!$+A+5UO2S=T!#XU-7y!#w#+5O2S=Uf7!#yl$=Uf9!zy+!#dK$iO2S=V!#cQ?!#cK<!%KH23TQ3bQ4!%[t,!#>P'8if3!#>P'K!#>U$;!v+$!#Y_~!#Y_D!#>I+!%[^'=W!#Ye+!%WQ%@Q1a!~9$Q5X!sN,X!#>F-YQ;j!sA,Z!#>E0X!#>E%X!#>E1[Q;m!s[,\!#>D0X!#>D%X!#>D1]Q;q!s[,^!#=r+8i!#>C/_Q;t!sN,`!#>B,XQ6;!sN,a!s_$!s=$!#>A{!#4Q-=1!#X[-!#4n'!#X~+!s64a!#4aH!#?+~u!u0$S!#XNk!#qRE=RQ8!#r?2!#Y'1!#@IwQ=TQ!#X^;`!#X^+!#XL&!#@iL!$^b$<kf;!%7h+!#XN'F!#JE/!#A-~!#A-<73O2S=b!#A-1b!#A-674!#A-6a!#A-=aO3S=c!#A-+c!#A-5b!#A-$dQ:n!#n9,ZQ1W!%Jh$=dO2S=eQ20Q5?!#XT%f!#Wpa!$tkQ!zZ$:5Q91O3S=!%`c&S=h!$tnI=i!#X+&!$tZ'ZQ:9!uV&jO2S=k!yc4>S=l!$t^0NO!$e4/S=m!u}c!$smI!uw,!#{w3=n!#Z}P>!yx&:9!%N$$!x>%o!ut5f0Q!$se,NO3S=p!ut/!{398O2S=q!vw&r!{6,q!t<,O2S=s!{9+:!{97c!{9>cO3S=t!{9,t!{96d!{9%fQ:mQ9RQ=PQ20Q9>!#I9$!$l\aW!zxO!%GA+!wkO!&V;&!#_m%UO2!#_j:!$o>06O!$o>n!$nw,!#bL@}!#bL]AQ!#bL'S!#bL?\!u`?!zJ91O2S=u!v^&!zG'u!t7,!#6W,7!zD7e!zD>eO3S=v!zD,v!zD6f!zD%iQ:lQ!%5}$;UQ20Q4}!tM&!u'&!$eB$2S=wQ1!'7M$4B1S=x!tH+1PQ1^O1S=y!%EH$5|O3S=z!{2'!xMY!%H/,!#L;\!&E:+={!$1rO!ug%|!#4|1!&<<H9L!x\/f1!&EV$=}O2S=~!yf+4|!xU+!yh/!%Iv+JO!%Iv/Q9RQ=wQ=z!vs'!vp2!#DJ%!vu+!{zA;Q7QQ=!%d/'!uJ:Q=w!%vK0g04C1S>0!xi,^Q4l!#4al={!#;xI>1!#4:+=~!#;b5>2Q!#oB~!#oB;!%V|%<Q<XO3S>3!#4&US>4!#4,&!#oS%Q=}!$j;$!#4-8S>5Q!#oG0!y:&5cg04D@S>6!%`w+l!#3r%!1U3&YO2S>7!%`w+>6Q3eQ20g04DZ!%`y7lQ1Y!'Ev&!sd$8!%a+e7QQ<X!zMC>7!zM'S>9!%pB'>:Q1=!#4Z&^g03dSS>;Q1<f0O2S><!#Pw$><Q1ZQ1^Q8\O2S>=!}/$!'[,$g04E<S>>!sj+Q!se%1O2S>?O2S>@!sh$?Q>=O2S>A!#5q$!s<+!s~%!$O3$O2S>Bg04EcS>CQ>@Q>A!sO32If!$fw$4Q1YO1S>DO2S>EO2g04FLS>FQ>@O1Q5fQ!#KQ%3!sY/!s4$!wo$FQ23f1f0O2O1i2l1y!sH$l!sN%S>G!u#$?!wp&!u>%HQ>=Q>Eg04FjS>!#Y5-!s%'1Z!t;0!s18!sJ$!w~$iQ2Ig04GP!s7%g04H3Q1Z!td&4O2i2m1m!s]$mi2n1n!s1$nS>J!vP$^!y]'^O2Q8\Q>Dg04HW!zH&!s%%3e!zN$!tW85g!sg&3ef0O!'+5&4!za&>8O<S>KOBO<O6f0O4Q>B!#dO5!#dC$!#dU/!$9R}!w3-!|@2!%gnE!#;NU8<Q!%diL8{Q5xQ>3!#S`4!#5l:F!#=;_!%@&%!tkO!&LB,!#U@W!wH/!~M%8>f!'U#$f!#B{$>!#5+%!#U$$9H!sM%f2!%f&$3f3Q7zO!%ezS!#3Y%HO2S>!1JA$Fp+03E!%e~/!$;a~!$;a?i2o3Hx!#6Z$oO2i2p2Hx!vP$p!|a%O8!%6_2Q!$%F$1]O2S>N!#F?+?!#@h-Q1~Q!#De&Q!#D`0>NO1g04I<S>OQ1QQ4|!$?c$1!#Do%!#F~%!#F^/:gO4!#G-4h!#G-=hO3S>P!#G-'>P!#G-5i!#G-$kQ!%<O$1~Q=eQ=f!%l4+!#QA$S>Q!u?8=dO1S>R!#Fy,>S!#Fy`!|Y::3Q:;!}J/!sM9=hQ=nO!&[>J:7Q:=!wo&kQ=o!#Ed4!#Sh'!#Ee3>QQ>S!#Eef91Q7QQ92!#>>CQ!&=21!#E`,=dQ4lQ!#XA~!#XA5=g!#Cn%T!#CnWU!#XD2=j!#Cn@VQ!#X30Q!#A2-=dQ!#@{0=d!#@{%W!#@{%3Tf1Q!#@v'=d!#>T%X!#@l&WO2S>Y!#@l%X!#@C+=d!#5j%Z!#@o$[Q>CQ>XQ>Y!sM3!#@Z$\O2Q>FQ>XO!#@U>!#@0'>HQ>WQ>\Q!#?x^>JQ=dQ=d!#>P%=dO2S>]!#?<$Q>KOBS>^!#>G+[!#>G~!#>GO!z`2!&6jE!#<WU=g!#>DTT!#<W'S>_!#lDY!|QA!&#+-S!%~y$>!#lD&Q7dO7S>a!#?F_>`!#?FTe!s_'!t]$b!#?TX!#?N,!#Jr%ZQ1Qf0!%\,$>c!#b_$>d!#?`/>!|t'e!|t%f!#9v&lQ93!$`,$S>g!s;'w!#?v+1ZQ7w!&#K%!#?~A!#?x$Q>!#g[$!#?j&!&5D-!#?j~!#?j?!s+$o!#I:%!#?]3=sQ1~Q!#<q:rO1Q!#?,$5>!&6p$!#?,>7:!#?,6j!#?,=jO3S>h!#?,+h!#?,5ke!%t11!s$%g03Qc!s|/!%Mu$!t#$O2S>iQ:XQ2[Q>iQ:[!s/']!s/'_!s/'a!s/'c!s/'e!s/'h!s/'jQ2_Q>i!%z]6S>jO4S>keQ>kQ6DQ2\Q2\Q9!%OJ%>lQ5gO2S>mQ>mQ2\Q!s7$p-0f0!sM+p-0f1g03RlS>n!'U}&^Q1=Q5g!&L7+!%Lv$>!%LvV;!%Lv<f!&>v%O1f!#Pd%q1si2r1kn200112l00012112q12ri2s1a!s?&s!s?'l12!#Q3$sS>oQ2^!uY%Q2^!uT%!%Ml$O4!&N9+S>p!vv$m!sS7p!sS4q!sS=jQ1sO4Q4hO4S>r!sN@]O4Q4lO4S>s!sN=y!tK4t!s{?21!s{+u!sN<73!s{4v!sS=8Q79!s{+w!sN=1Q5U!sN+x!z\$mO1S>yO3S>zO3S>{O3S>|O3S>}O3S>~O3S?0O3S?1O3S?2g03T1S?3!z-'o!#6G$Q1[Q1QQ3S!'yx,?!%Dh%?5!$E5$!s@-6Q1v!#]`'3e!u[+1S?7g03U<S?8!#>u%?7O2S?9!#FSf!#]k$5y!#FSB!#_s-!u&'!#Fe0S?:Q=CQ=EQ=FQ=GQ=HQ=IQ=JQ=KQ=LQ!$EG2eQ;iQ;kQ;lQ;nQ;pQ;rQ;sQ;uQ!%1W3Q!vT+;!$1W+?!#[$$@Q1aQ?5!$1W$!sN+<!$1W,?=Q;j!sA,>!$1W/?!#Ea%?<!$1W0??Q;m!s[,@!$1W/!s[%0Q?<!$1W0?AQ;q!s[,B!$1/+?5!$1W-?CQ;t!sN,D!sN-<Q?4!sN,E!s_$!s=$!$1WZfEQ<9O1S?F!uk+f@!#=%$@!ui&S?GfM!sL&H!sL,!%_u$fH!sL+I!$2K8!s%6!$eD$>!%/,860O2S?J!%/,+!%1D'B!sQ-NO3S?K!$eZ&!$f7'L!%1p/6SO2S?L!sf-P!$f4,O2S?M!t[3?J!sT'M!tm4BO3S?N!tJ$!tE;!sR'?L!u6+!sx,!%1\$lO2S?O!s:'~Q!%13$!tf0!}i'!s9$!$6$6!$5_09!$DC4MQ2If8O2O4O4!&ID+!s\3!sL$6O2S?PO4f9!$6z+!%1EA9Q<T!sW$!sx99!tF&3!tF@7O2S?Q!tF3O4S?R!#J[C!$7T9!%0XI!%0>%8O2S?S!%+K2!%0^'11Q3!+82$3Q<[!%0U,S?T!$8,Z!%'a8;O6!u#G3^O2S?UQ5xQ!%My'S?VO7S?W!t_D!vP:!$:~I!#LM%!vE$?!'SN$Q5yO3!%0$6!v['!#:V&XO3Q?UO3S?Y!va-Z!#NJv!%4;-1|O2S?[!#MKG?[!vs0O7S?\!vp~!vp$!vj+~!ve88{O3S?]Q?[O3S?^!#Z1+!vU~Q2IQ2eO2S?!&xY&S?`!zs;<O6!%7g\!vCJ!}T0aQ?_O3S?a!v&L!t&@<[!%6k9!v_V;]Q!$;G'8{!%U^$?b!z9H!xv&b!|]%!sl+;]!$'R&!}0$?XQ7S!}&&!'@d,S?c!$Cq$S?d!%6PV!s+$!$Pk$]i2t4__x6!s4$ti2u4__x7!s4$ui2v4__x8!s4$vi2w4__x!sv%w!#V$%B!%6x<!s%/!%6s'!#B|'Yf9O2f5!#Bo-e!%6'$<<O2S?f!$wM,QQ1Zf6!$vz$!#E<'!#Cm'f5O2S?gf:!sr/h!#@?+9!#@?$9!#@?'i!$xP/8!%7w16O2S?jf;O2S?k!$Fs,!st&:O2f?O2!$`f+:!sa,7O2f!#E9,!sG&;!%8W&!#YA$f8!$Sk$?lQ1Zf!-nh%?m!#nB'?m!uZ1!sN$Q1Qf:f8!uv/!#X~7!ur$n!s;5!s+2!#rM6!%9=-t!s+$u!s+$v!s+$w!#Yw$!s+$Af0Q23fK!#E~%o!v8&=O2S?pf7f=fDfKf6p,1Sf>fEfLf<f4fCf3fJf2fQf}OCS?q!#JB,!$IR/i2x3H1!#Ja$xi2y3H1!#[$$yi2z2r!#l6$zi2{2q!s2%{i2|3H1!{T%|i2}3H1!{g%}i2~3H1!#tS$!|$%yi303H14pB2130i312r1!s2$1i322q!s2%2i333H13!s3$3i343H1!t:$34i353H1!sM%!te%xi362H9!s8$!t8%!$K_r:Q!#WZC9!#WZV6!%}R=?r!'[K8O2S?seQ!s&'6DQ>mQ>oQ>qQ?1Q!#RJ-?6Q1!+O@+?7Q?8Q?9Q!#OtO<sQ<uQ<vQ<wQ<xQ<yQ<zQ<{Q<|Q!%231?;Q?=Q?>Q??Q?@Q?AQ?BQ?CQ?DQ!#MEfQ?FQ?GQ?HQ!#L]R!#K1+!#JT&!#I{+!#J7$kO2S?t!#KE2?!%32+!%343!#J<,!#G[D!#F4D!#DuD!#C=D!#Ao~!#Ao08;!#Ao$!#AS6!#;Ud!#;M$!#;E$!#;=$!#;5V?eQ?fQ?hQ!#9b4]O2Q!#9N,!#7S~!#7S$Q!#6i<!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~!sJ,30!s+$!#6#%!s+$!#5~$!#6Q$5!sz,!#5d~!#5d:?r!'bo8O2S?ueQ!s&'!#4e+rQ?0!#4e'p,!+&?&Q4hQ8Eg03WCS?v!'1e&E!$%P+!#_Bev!yC$BO2S?w!#_MM2B!'=;8!st$!#~p=!#F^88!$CXH0Q?w!#E~%!'YMQ83!#@f%82!u1$!'hKF!xOBjO2S?x!'^m-O2S?yeQ!s&'!xM,sQ>~!xM5^Q4lQ8\Q!xH,\O2S?!$J{&>!$|^$;S?{!vy`!'lGA>!vn1S?|!vqK?Q20Q>L!vi$S?}!vlZ?x!$3z%Q4l!va%~eQ!s&'!va,tQ>}!#=o22o!#=oa!#=E~!#=E+!#=?>!%I01!%lU%!%I9,G!#<w&K!#<w2S@0!#<z+!#`67!#^2&2Q<U!#_:,<Sf5Q!%h[$!$%^Y<_!#S@A_!#Wx1!#[g~!#[g1!#Yv%lO2S@1!+0B$@2!#[u1?]Q?_!%hi~!%hi'<!#[I'!$|z/!u}y@1!#WW/!#am/!#V`e!&,2'!#7RF;]!#VR@8{!#VR7!#Ame!#AU?1~f5Q23f!#oD$!#SG,!#U5%4!%dK$@3!#R\,!%e&-~Q=Uf8!#T#-6!#T#+4O2S@4f7!#T&-!$84$VQ=V!$B}+V!#Sa0=V!#Sa%5!&/S$!#SaB!#BqK!#S-/C!uh$!#S'%<O2f<fCp,1Sf=fDf3fBf2fI!%%1/!#C&9!#BR~!#BRby!#BR8@5eQ!s&'!#9H+uQ>|!%NH0!t+7!+Sp'!$/{%<!#=^2!s,$!#=_'?zQ!#=EaN!|lG7SQ<X!#A@Y!1F^%!&%1%!#A?F!%M~0!#=_=!'c~,O2S@6eQ!s&'!w=,vQ>{!#=_+!'cA$!&s~'1aO2S@7!x3$Q!$$5/a!$#s,@!&&T%@9Q@7!#_s/8k!#>P,g04I\!#>R%;d!t31!#}@+!s=,!#}F&!sz$!'lH/!t;$!#`g,Q;j!su2!#}L-@:!#}L$@:!#}L/Q;m!tR3!#}L,!s[%0Q@:!#}L/Q;q!s[3!#||&@7!#}L,Q;t!sN<:!s@+!sT+@7!s@'IQ=WQ=YQ=ZQ=[Q=\Q=]Q=^Q=_Q=`Q!%0R2dQ!wA&!v],@8!vW-9!vW%!wf+;!vQ1!sc'!vK0!&Ic%@;!vK4!t:+!vE/;!vE&;!vE4!sU+!uo+9!v?2!sH5;Q@8!v3,9!s:&!#Z=~!#Z=,[Q5lQ@0!#Z73!#Y{3!$#j+F!#Z+G!#|%<7!s64?Q!#};=7!#|X$7!#}1C<R!sK/!s20!#|u87Q?P!t$3!#Ee[!#s&99O6S@<Q?V!#EV~!#EV95=O2S@=!%5@$!#ES&!#yy,!#]_~!#]_M@=Q8l!#]_<!wMQ!#wT<:O6S@>!#F~~!#F~$=!u?$!#wI5!#tX&!#_zo!#_nE1~f7Q23f6!#53%!#EE25!%9p$!#D=/@4f8!#Dp321f7!#sG$7!sq5Zf7Q5U!#q^%gf9!sd1<;f<!#F/-9!sM$j!#tW-!#rt+6!#rg$@?!s|%!s3%@!#F9'@@!tz2!$p^$Qf8f6!#F9O!#b8Z!#FQ+?oQ?p!#rC$!%<d+!#rF$!#rD,O?!#@Z-!#D|,!#bT~!#bT~!#bT@!'o#7O2S@AeQ!s&'!#Bi+wQ>z!#Bi+44Q41!$`Q%8\g044E!#FMd!#\i@`Q7QQ!%<Z'!sSBTQ7QQ!$Uc,!#FlG20!$UJ$41O2S@BQ>d!{2%>e!z}$B!$T`-!$eB+!#aAQ78O2!$RP%!#Fz'CeQ!s&'!w7,xQ>y!#][,!#C6&3`!'T#$!w=%K7!#Jden!#d~Gm!#Jd'!+%uR8p!#d~&o!$d\%!+%i<!v^E1O2!'RM-O2S@DeQ!s&'9M!v^%!'Qx6g03X]S@E!t,&?!$OA&>pQ?2O3S@FO3S@GeQ@GQ5iQ5m!$Ll$@HQ@FO2Q1IQ@Hg03YcS@IQ27g03ZjS@JQ6gQ5|Q2[Q2wQ2z!s/@_Q2w!$UE+S@KQ2[Q1?Q9gO1Q6@Q9g!+UP,@L!sD/!s41!sR&uO2!sJC!vO$!snCj!#DL$!s<&!$W72S@Mg03\=S@NQ2QQ9iQ:QQ3!$gN$!#}TN7!#}T/O2Q>jO5O7Q!w?%OdQ@Og03]Ip,2fxQ27Q!v{%@KQ@M!tD&>jp+05;!tFQ8!tF0S@PQ6J!#~u$Q2!/0H%59Q2Sg03^T!wG$UO1S@QQ2[!v<$R!#P4$!s4&kQ2s!s4+78!sK,4g!sK,RQ4h!s40i!s40j!s40k!s4+9d!s~'!sF+j!tF-1!s]/6U!s40V!s40W!s40X!s40Y!s40Z!tK,e!s='QQ6y!'Q$$@R!sQ-]!s_,l!sZ'c!sF-`!t#0a!s40bO!uH5j!sF-e!sT0f!s40!vv06!vv$_!zg%3!s$aS@SQ2[g03`eS@Tg04LQS@U!$X~$Q4lQ@R!'Q?$@TQ@U!'#m&lQ6u!'Q?$@T!tQ%S@VQ3<Q7!,,d%:JQ!'0?'!'0-'!'/u'!'/d':OQ!'/m13!3rn&9lO1O1S@W!tM%!sJ0!#WY%!sB8A!s=84g!s=9h!s=9i!s=9j!s=9k!s=9l!s=860!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9!z'96!z'&!'7}-!s$c!t2$VQ:W!s/'Z!s/&6|!s/'{!s/&74!s/':!s/'7!s\'g!sA-_Q:V!~2'X!t<5!$lv$:VO2S@YQ!'31$!sr%6|!uj%!s=27:!s=64!sT86{!s=&_Q@Y!#51+Q@X!tH&>mQ9gO2S@ZQ2^!s4%Q>x!'^T%[Q!s=0v!,29+!sB4uQ7!s=7t!sY>r!#5I%!s=2q!sY>p!sB/_Q@Z!#7T39S@[Q9P!#Bl%5iQ2\g03akS@\Q5m!'k]$2S@]Q2^Q!s9,Q!s[$O4S@^!#Br%]g03c4!#>m+5|!#>p%!#@<4@P!#?[%S@_Q!'li&8Q@^O3dQ5}g03d5S@`Q16f0O1Q16f!0MU%1IQ16f2O1f1f0!'pm'>;f3f2O2!s/%1O2O3S@!&z0'!sI'2f1!sI%!$oy$!40K$6f3O1!sA$!$I6&@bQ@a!sB&4O1!t$$!sB&g03e=!4:i%3f0n20!$tz&12!s-%0i372b2pB0137i382b1!s2$!$L6$nS@cQ!uM4@bpB1137!s+$8pB1!sO$df0Q1<Q2RQ1PQ2QO1S@e!,cO&Q!w8%!uM$!sK%!uO$Q1<Q@eO2O3d!%Hr%jf6f5f4f3f2Q8AQ@HQ@F!s+$!#HJ&!$CI$<!$CIV9!$CI=@ff0O3i391l!uu$9f1Q@I!y17_O7f0O6ON!,M;+1~g03eaS@gQ@fg03ffQ@[O1S@h!xa%~Q2v!uu$wQ2xf0g03gjg03i2Q9ig03j:O2Q@hO2O2Q2zO3S@iQ!'pD&!1G8%@j!'pP%!0EE5!tM%k=S@!,It%5:Q@!tP$4!,Nh95!0H:%5!0H:&!s@%f0!'lb%!u;$lA!u;&lO2O1g03mCS@mQ@f!s_$g03nJ!sG&nO!-F&$O!2P,%!yP$!3pE/1~Q@g!x%&=!x%W:!x%?oQ!w/0!v\+!vS+?!vS8Q!vN+;Q@o!vN@!-9\%5;!vN:oQ!vD%Q@mQ@o!sy&!v59!,SaW5@!tO&>!sx$S@p!,Sd`5=!vv&=O1!,Sd8!vR$!,Sd+5>!,SdZB!z~%q!wE1!#`J&!s$/!v>$!,Sg8!yY2?!yYW<!yY?r!yYCA!yYB=Q@r!yY@?!x0&=!yY:r!yY/r!sy&!yY3!u|0@!u|W=!u|?sQ@!-k4+!u|-1J!#:C$Q!x53!uy0>Q@s!uy5@p!ub+1!ub's!ub/s!sb&!ub1!|5YD!w'&B!|5&t!|5bA!vT&A!|5<C!|51B!|5[F!|5%u!|5`!y1+B!y1W?!'Wz=@hf3!y-86!y-$!u:%E!|2BA!tl&C!tlW@!zw?v!}1@C!y+&A!}114!zM'v!zM/v!sP%!zM3!up57!{x%u!ug>!'b1&D!ugWA!ug?w!|w6t!uP+5!uP'w!uP/w!ta%!uP0!|uYH!vo&F!|u&x!|ubE!ui&E!|u<G!|u1F!|u[J!za5!|rR!xt29!{f-H!{fBE!x}&G!x}WD!x}?y!{f@G!wu&E!{f18!y<'y!y</y!sP%!y<1!u</F!u<&H!u<WE!u<?z!{;6x!t}+9!t}'z!t}/z!ta%!t}-!{9YL!vB&J!{9&{!{9b!ug'I!{9<K!{91J!{9[N!{9d!xI+H!xI&J!xIWG!#95>!z\>K!w@&I!z\1<Q!+<9-K!t`WH!z'?|!y\/|!tO%!y\0!zD/{!te+=Q1P!#lS%}g04MWS@~Q@~!vT%=yQ!,o?%!xj-3Q>R!s='oO2SA0!t3+SA1!%WI+!t>>!u}+L!u}WI!u}>A2Q@Q!u}'A!sU$JQ@V!u}9!w{-!-Hq%5K!w{1>Q@}Q!v/+K!v/3J!v/,!u|-!zx%ef0O1QA1Q@cQ!#VI'VQ@}!#VA&U!#VA2V!#VA+}!#VA/!#7D&K!sM$UQ!4ap%<!sj$dO3Q@}O3Q8AQ1=Q@}!|[$!u\9O!u\&M!u\1@f0!u[,M!u[3L!u[8i3:1bpB013:f1Q2Vf0O6!tE;!2-B%5L!tE1?!v-$!tF'L!tF3K!tF8!#}u%:6Q!+392eO!&5y09o!%d>~!%d>3:5!+6?$A!&%-V!%d;2:9Q1V!&63>!&=V,f!un2!sh%1W!sh-!xE$!#8FMp+05P!yG$!x,$O<g04NYp!+dr\p+05Q!s|,!xP&OO1Q1^f0!$'9G!wI@8<Q8B!&4a+!$&jE!}/$8>Q8>O3pB!$ND;C!vUSQ!{5&P!{53!22U$3!#<=%O!s<0<g04P9p+05R!se&Q!se3!4>G$3SA4!sh&P!s?/SA5Q=dQA0!vkg:5!$2~1!vkC20Q>cQ>dO!$2,>Q20Q4PQ=dO2eSA6Q8AQ5gQ4!%S=$!$Z?$d!&$['SA7!si%!#=m$n!uKe!$4v$!,SnI!uK'ef0!uJD>W!tx&eQ3fQ1@QA0O2SA8g04QZSA9!#;n+:O6SA;O8!yiJ!2~N$!x}%R!#5\'@~QA4!s4+A5O<!ye%!20;D5RO8g04Rj!}~T!2O[+!2pB+p+05SQ1^!zc0R!x&%<!zD+>1Q>2!'%p/g!#4\1!xu51^!xu-=!#5Y%012nSA>!s}'4Q>5!'$7/g!#5[4>!sb%SA?!w`+<O2SA@Q!w[&!u%/AO!zP0g04TCSAB!3'5F!v-%O8SAC!u2-!+f$$ng04ULQ!-OU'3JQ1Q!sa%O2!#s1$2]!sE+p,!1tu&!s>1!1h'1!sC3@!sC?!1PK/!sC3!1E]/!sC2!$;m'4<!s`6!19D+hO4Q2`!#Bl&O3O3SADO3!&8}$g04V!'cY$46QAD!s;%!~'H8=!}YE8?!#7`<!,S`%!'wY$AEeQAEe!tGH?|!tGE?}!tG@!z9$RO2SAFeQAFeO7O5QABQ!y7%8\O3eQA@Q!z3$!$WV8!tm2!&56x!&I^%!%s%'!'v+]9E!'uWM!,Dq18{O3SAG!#Af'!&4HUB!'<d97[f!4_$%9Gf5O2Q20f2Q1Z!&4@$SAHO!$MC2!&497!s+$A!%sE$5`!~]%3iQ3hfvp+03K!,:[0OE!4wIB!#7{%SQ=yQA<O3O8g04Wi!s=&T!#>92S!#>9&I!#=z'A6QA;O6!t7FQAI!#8|&O8g03oMSAJ!#VNU!2Eg%5!2Egf5!2Eg%5!2Eg;5!2Eg05!2EgZ5!2Eg_fHQAJ!vAM!00J%5W!#LU0JQ!4~J'!vR_!00[%5!00[;5!00[05!00['!#`j'JQ!4|z1!sD3f!sD@iO2Q2k!s>5mO2Q2p!s>5rO2Q2tO3!w`1}!w`&!01iW!|1&V!{9'SAK!wi,!w`=X!w`&V!w`1I!w`^!tX&W!tX,L!wq+U!wq&U!wq<WQAL!wr/V!wr4I!wr$SAM!wW;I!wu$SAN!sG>iO2SAO!w{5I!w{$SAP!w~5I!w~$SAQ!x%51JfK!#gD,Z!x/O!#U>+U!#552T!#55&!#Fc'SASQ9R!x;;!-i:%5U!x;1HQ2VQAS!x<ZAK!sb$!x,$T!tg/SATO<SA!+y4$!#H2@QASO8SAV!xX0VQAKO3SAW!x[,UQASO2SAX!w?0H!x_&Y!+xN-AZ!sJ3!xb$[!sJ0\!sJ3!xe$]!xe$SA^!sD3!xh$_!xh$SA`!sD3!xk$a!xk$SAb!xn3J!xn-!-k[5SA!u9$dO2SAeO2SA!t|$gO2SAhO2SA!tg$jO2SAkO2f8Q9RQAUQAkg04YN!wsSATQATf3Q5iQ1CQATO2O?!sx$VQAjf0!s1$WQAig04Zd!wT'!wY%=dQA0g04\2!s>'O!%Bz&=iQ!&rz2!+`Q1SAl!#K|2A7!#Km/!&B#%Q>UQ>V!#ZK0m!#Kn5W!#Kn%neSAoQA8QA:O6!#@P%20Q=!35C$!+%+$!#S+%QA8O1SAp!|q%Q6<Q5gQA8Q5g!s[,2O2SAqQ23f2QA7!}A+nf0Q4l!t2%!sR+1!t/%1Q!&@~$!&@w%!sd'>WO2SAr!#4P$!s;+!&@_$AsQ>CQAqQAr!sA,!&@S%AqO!&@S@f2!-zq%I!$>:$!&@X$!&?R+As!'<DS=AQ!'MTO!+FK%SO2!+FH,S!v,$Q21!#_g0000!+FE0S!+D}2!+Dz/!#`K1F!'NhT!#I}1!&@oD!&?TD!&>U-c!#Jik!#[y$!&>lOA!&Xy,7hO!,]zX!vL/>fQ>g!,]w$Q!$hN$2!&>r$At!&>-/At!s=$O2!%gh$!#Iw?!#Iq+<fQ40fL!~#$fIp+03h!&V~~!&V~Kki3;!'P]&!vL$3;i3<!s8'!%b7$!'wK$!&>d%!s+$pg04]>Q!2[5$e!vk$!&>u%QABQ2aQ=dQApO3eO9Q9RQAXQAhQ9R!-dP$QAS!$nn%2oO5Q2I!$QO%!-dm&5X!$H/%5SA!,C2$W!#N,$v!#[$$f4Q3ef3O1O2!vm$O2SAw!,C]+5Q3ef4O1O2Q=!$mM%5?f5!#3t$x!tQ&!#?5'\!#?52[!#=L$yO3SAz!#?8&!$Gk$O5!x[2!s++i3=1vpB113=i3>1w!s1$!xk%sg04^F!um$R!&M=%!up$Q>]QAlQAoO9!uy,AuQAvQAwQAxg04_\SA{!s`$z!tO%!#9o$Q!s;$!u3$!s=&1^QAyf3!#nn0!%K,4!%Js&<NQ<KO3!%,b3!#Wu+!,jqC!%&6FoQ8~!,Lo2!#UuX7q!,[-1TO!&J1Y20Q:9f0O2Q94Q;`!}sA!&ay+f8f4p+03T!,WD0SA|!#Yw-!s%+Q!#Z$+!%OS=G!wL/SA}!sP&A}Q!%2<B!%OH+!'MJ/!s='4!%1U+!'Mv-A~!%0{F!xH@AGQ!+Q/-!x=D!,q/P!'?-A@2!yb$!,q/D!%Q^B!so&!,q/O!u@P!+4aID!&RH$B0!uNJ@<!s}A!so&!-Z1e9EQ!%1o/!y'F!#zP,O!'P=ii3?4__p4pB013?i3@4__p5!s4$@!}$@!%Fg$f1O2SB1f2O2!,tf%5Q20Q@!+V8&!'D:'@3!,tf,!sO$8!sj%Q1Qf!3=A$!%#p$B2!sa-9Q20QB2!-Wf85!%$0%f!%@G%1Zf4f5!#}$2!s+5!%/{<!'QT/pB113?!s+$@!,v&-44!t=%21!s1%!-Ww%1!'Qm%3ef7O1f8!'Qs$Lp+03P!#5,$!''60!u#%6Q3ef5O!uo$3!u/$eSB4!#qP:40!#qP:!#q,<!sZ4!#pz,yO2SB5!#pz/!#=1$B6!#pz0!#>8+7Q3ef6!sK%7!&zx$20QA=f!#L+,!#;j3!#7J7M!%_w,KO3SB8!#;s'!sP2A!sP-N!#7t+B9!sP&!s/+!#8O-!su-!#88+!#8<6a!'P^5!#7mH!,`:V!~#%!%ZM-@1!$,k$B:Q!,oEQB:!'E$'!#><'!#4=D!tmF@1!#9sI!#6%@:!#?~P!,vca@1!#89%;!,vS'?X!vlN?X!+F\'B;!vlL!#NHV!&g@$!t3+!#qM0!ykc?X!+;e$B<!y`O<!%XC+!y`,!%C]a>!~`3!#3K$B1Q!,u4&98f0O2!#7d'1!+0'&!s6$Qf5Q1VO2!#9R&!#8|'6!#8w%=!,vo$!#s:$Q<jQB=!#8r37!#8r&8!sk-f5!%B1$Zf7!&}w$B>!tR'QB!'%V$!#L:$!#9;=!#9AC!,hN1!#8e'2f3f4f~!#8a$:!#7@/!v>&3!#6U'>=f6O2O2eQB5QB6O6O=QA|Q!#8o'!#^G444!#8p;!#^0<!s[4Ane!#]z'!#8T4B7!#O['A7!#8FB!#}[2!#6r+9@!#6`~!#6`-?X!#6`%?!'W%$B@!{I&SBA!|+H?!#6fV!~x]!&Ca+!-to+!#~81!v69!uEJ@!~K;!#}kS!xY/!~<+!#Z^$!,~W/AtQ5>!&i[%2Q!,r@'AH!#D/'1V!%Co%SBB!}C,B!}C%2!}C6!#~D7!'3W,!}#,!|y%6!|y9!{0'>W!|y'!{_&O=i3A3Ha3pB013Ai3B3Ha!{O$3Bi3C3Ha!$yj$Ci3D3Hkc!s3$Di3E2v0!s2$Ei3F2w!s2%Fi3G2a!s2%G!,F0$AZQAgg03ogSBCQ1=QAY!$MM/W!$MMVT!$MM=BDg040ESBEQ@SQ2cO2O2O1!#nd'fDQ2cO1Q5iQ1=!#nz+2SBFO6QAZ!$KB%!/?a'1=!#n1$f!/?u+!$5g$3:SBGQBFQAMf0O6i3H1ApB213H!um$\QAfQ!uh&[!uh&BDQ!td&f!td6fO1Q!tS%\!tS3!t7&Nf0!xN%!t2&^QAe!t2']!t24!-H|$1Q2kfDQ2i!uj+2kO2SBHO6QA^!t7&2k!u^/2k!uX'QBHQAO!tD2`QAd!tD'_!tD4m!tD'pfDQ2m!tD,pO2SBIO6QA`!tD'p!tD0p!tD,IQAP!tD2bQAc!tD'a!tD4r!vn+Q2sO1SBJfDQ2r!tL+BJO2!/E8$!sf%BJ!$Pt'BJ!tT0t!tT+!$RK,BJQ2t!$RK&s!$RK1BJ!$RK'2t!$RK0AQ!u<-2vQ2{fBf1g041If1Q2yQ2yQ5}f0O5O2i3I2Hr!tJ$IpB0120O4!s$;i3J4HAF!%VJ$Ji3K4HAF!%VR$K!s:'L4HDI!sH%Li3M4HDI!sH%M!s:'N3HB!s9%Ni3O3HB!sT%Oi3P3Hms!s3$!#g<$ji3Q4__rc!s:$Q!ts$Pi3R4Hinv!s4$R!'Ic$n211100001012!s/$0!#nM$ji3S3Hf!uV%S!sSET2HR!sR$T!sRC!s+$!'Lp%n20!sL-124000i3U1e!u-$Ui3V5Hacc!uQ%Vi3W4Hac!uK%Wi3X4Hsok!s4$Xi3Y3Hfb!s3$Yi3Z3Hv!s3%Zi3[5Hpin!sk%[i3\4Hsc!vf%\i3]4Hsc!vg%]i3^2C!s2%^i3_3C5!xz%_!s9'`4C17!%[L$`i3a3AM7!uk$ai3b3AM6!s3$b!uR+0!vL;c3AM!#Ws$c!sSEd3AM!#XV$d!sSEe3AM!{w%e!w%7!sS1f3AM!#91$f!sSEg3A!6%Q$3g!sSEh3AM!#9M$h!sS?!zi%i3A0!wV%ii3j3Wao!s3$ji3k4Wlb!x#%ki3l3Ww!s3%li3m3US!#ns$mi3n3L5!wC%ni3o3L6!vN%o!zvEp3L7!uy%p!sSEq3L8!uL%q!sSEr3L88!sS$r!sSEs3L9!u7%s!sSEt4L10!uX%t!sTEu4L11!uY%u!sTEv4L12!uZ%v!xUEw4L16!u[%w!t&Ex4L17!u\%x!sTEy4L13!sT%y!sTEz3L1!sS%z!u,E{4L16!u[%{!t%E|4L14!w5%|!sTE}4L15!w5%}!sTE~3L2!t%%~!u,D402L!w2$40!sRE13L3!tT$41!tTD423L4!t$%2!sSE33L4!s3$43!tU?!~9$442G!tT%4i452G1!s2$5!s^+0!s^8si463_H!s_%6i473SST!s3$7!uoE83SPB!sS$8!sSE93_H!tb%9!sSE:3_H!uo%:!sSE;2_H!sR$;!sRE<3SSS!sS$<!sSE=3RTC!sS$=!wEC!$wdW2!1B7%2!1B7f2!1B7%2!1B7;2!1B702!1B7Z2!1B7aep!z'&>2A6!s2$>!zd?!wR%?2A5!sR$?!sRCp!yz1!sL?!ysDp!ymJ@2A!{B%@!sREA2A!{A%A!yky!%Aj%2>!ykW!47$2!%Ag%2!%Ag,!47$1!%Ag02!%AgZ2B!ykbi4B3HHIpB214Bi4C3Hfl!s3$Ci4D3HKF!s3$Di4E3HIN!wG$Ei4F4HOU!#5G$F!zCEG5Hstrm!sU$G!xXEH3H!#5v%H!sSEI3HHD!sS$I!sSEJ3HPV!sS$J!sSEK2HW!sR$K!sREL2H!#5u$L!sREM3Hsp!sS$M!{0Ci4N2H!#6I$Ni4O4HGR!vd%Oi4P2MF!s2$P!tAEQ3_H!#39$Q!sSER3_H!#3:$R!sSES3_H4!sS$S!sSC!y>ET3_H3!ss$T!sSC!sL$6!syEU2Zs!sR$U!sxH!#<RC!sL$!#5Ve2!sL'Ti4V2MP!s2$V!w6EW2M!z#%W!tRH6!sLH!ul~!ul1!u:%X3Hsc!sS$X!sS'1!{g<Y4El!/QX$4Yi4Z3Eh!s3%Z!xjE[3Ew!sS%[!sS=i4\3HS!z4%\i4]3HRZ!s3$]!t/E^2H!#4V$^!u>+0!u>;_4Hstr!sT$_i4`3P27!s3$`i4a3P2!#;M$ai4b3P!#LK$4bi4c3P1!#Ft$ci4d2P!s2%di4e2P!#ER$ei4f4HSPL!s4$fi4g3HA!~v%gi4h3HDI!s3$hi4i1X!s1$i!u5$mi4j2m!tE%ji4k4reg!vK%ko").
Qed.

End Walk.
End FXG.
