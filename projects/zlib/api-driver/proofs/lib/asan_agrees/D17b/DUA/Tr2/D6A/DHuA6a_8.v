(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 887c7c7188a2f6f4275b4915b76fda56 *)
               
(*                       (ASan deflate side, footprint form;           item 3, the huff lz arm): deflate_huff on the
   dsl ASan image, the tail's ends and the epilogue: fin1_blkH f + 0x7b8 (FLUSH_BLOCK(s, 1)'s end: return
   strm->avail_out == 0 ? finish_started (2) : finish_done (3), f + 0x9a4); tnt_blkH f + 0x970 (FLUSH_BLOCK(s, 0)'s
   end: strm->avail_out == 0 ? return need_more (f + 0x9a4, a0 = 0) : block_done f + 0x9a0); one_blkH f + 0x9a0
   (a0 := 1); epi_blkH f + 0x9a4 -> ra (the 13 restores, as       's DRlA6a_11.epi_blkR). Kit: DHuA6a_1's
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
Ltac2 kr_t_DHuA6a_8 () := KReplay.lz_vm "#%0WC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DHuA6a_1<DHUF_FRAME6a!t$p9!t$&!s}i:!ux&A6a4AF!tyr4SPLL!y@25Logic2eq00C8!y8UPropExec4getrK!zfD!{{>1Z!{t/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=pow!wY83and00!s^<2le!vj@1C!~Nr<cs_avail_out!t's7ds_strm!ue>!tBt:ds_pending!uEwwrap!zOY7BitsLib2BR!~]g6Segs6a8s6a_segs!#7OqF!{_>mul!vys>ds_lit_bufsize!uCrRZ!t~s9ds_window!y{wprev!s~wheadI!#3e>0!vFx_!xA$!#4grds_hash!t'$!#;D9x00I!}bU4LibA5ExecF7mstepsF!#<4amkst!~Rn7s6a_rom!#DL;4bool!#9\=3eqbC!sc;3or!sC=4negb!#5VX9!#=#$Tac6reg_inK!t3<list!#>u3!sF31K!uuA2!#7M`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!|Zf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#?{&_bufC!#DH7notK!#OVB2!v2`5cell!xUc8p!#;@%!t{<3na!}u?!sE$!#FGf6ZIface7arr_len!sxrge!~[c6p!#=`$!sldhea!{/[Z!#47&z!#47k6p!#IK$!t_a9zsl_inpu!#;`g<DeflBlkApi6a:zsl_outA!#Soh!#Dw+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!yfb6zp_out!#A&;6of_nat!#@h;6length!#QEscs_out_!~f]!uW'5zp_in!tns8cs!}<m!xH,5dsh_K!szq9dsh_flush!#_yq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!|>&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#A]^!{J'8z!#BM&!#dOfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#H:75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#mUA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#PA_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#kd<6modulo!#=cY@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_a!#K[q8apart_ij!#g{7!#zU$0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#9w2Peano2lt!siB5mkrelI!#Y;?!#f`34Znat5Nat2Z6inj_lt!#|j72eq01I!tN5:ZM!tY,!sw$!vl$!$,^=!#ea$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#j|A1!sxA=!sx0C!xo<4fin!#]qY:FillWinMem5!}i$!|w,5Lists7ListDef3nth!xe=prod00!#4?^!#Yj%_free:zr_!#Nc%K!tAA1!#4df4DS6a9ds6a!#_yf=zsl!$+;,!tnk<!tn$!$&r&!ulqwrap!#IX76eq_ind!#w]^3rdn!#kWC1!$>}:?!s<26BvBase=Z_to_le_bytes!#=\;7add_0_r!sG<8eqb_spec!{@<7reflect00K!|#:6Forall02I!#DPX!#ww$8sidecon!|TY!sn/c_deno!#k<Y!#yU+3mkE!#z|<app!t/c6NoVa!#pVZ!sm,2F0!uadF0'K!x'i5!snY!$;m,4expr0:!snj2!snj1!v>j1K!$JF?5Instr;branch_!sX$!u8k3!tHT!#9Rg9!#M'$Sym6sh0_rd!#Ck?2!#CME8!sJF5!#AIH3!#B;D!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$4R8or!#6uZ!$F_-ed!#:eRbytes_le_to_Z!#<p78!#<p$_r!#5;b=symex_read_le!y6I1!#<#;9mod_small!#;]B1!#:m_9scs!#:nh=!t^%_of_rev!#O773a!~T$!t7b7pins_okI!#4fh!zVfvv!uJc8vb_go!#=De8f!soj7rg!so$!#BS_6!#K'$!#dsW!sl51!#VF=9is_nonneg!#O+59SatDivModCZ_div!sP&!sW'!}:;>pow_pos!sNC:pow!tKJmod!tKJ7div_mo!#_$<=mod!tl$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#II;:comparison!$B|=7!sL%!#6$6!#[#:2!#6TC5Psatz!#;57!sO8!sxL4!#;A=3Pol!$[cA3!t6K5!sOK7!vVN1!#>`E!#=rE5!#=r75False!#Mla7flat_ok!#M#<s!#YwZ!#3K&sok!t/@fs!#;Ic8!#62%!#6{V!$NM,6acc_in!ska<rng_acc_litZC>!sqU!#qj3!$e_%83FXG4Walk4FRsd!t%y3FRs!t$|f!v,|z!v,}z!~NN3!{/Y7!{/%F7accs_ok!sla8run_acc!#}qh!$lt&5dhuCA!}_c;entry!$r[$!u\a<symexF!#h[%!#4O^9sym!$t=%1!#BS`s!uT$!$[[W!t]8!#8%`3run!$_t=N00!$%T@;bv_unsigned!sPA5bv_eq!#9~`reg!{a]!wG+_reg!#HPdchang!$U2Z!sn-sr_pi!$XFZ!uJ&5sr_i!#<painv!vyc4s_pc!sh`9mem!#RO^!v-+_log!#zU9x01!#Vj;tra!wQb6s!$Td]!y,,:!$b}$_su!$cpV!$$v12_free;sx32_u64_nz!tmY!#S\,6szwrap!#b|i;!snj<".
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

(* the tail flush's join registers: s11 = S, sp (DHuA6a_7.FINREGSH);
                       , zlib 1.4: also s3 = the state's shadow byte (1.3.1 read it back from SP + 176) *)
Definition FINPINSH : list (Z * expr) :=
  [(27, EVar 32%nat); (2, EVar 33%nat); (19, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880))].

(* the join's reads: the state's shadow byte's byte, strm (35), the shadow base (SP + 136), avail_out's shadow byte,
   avail_out (36) *)
Definition FINRDSH : list (option expr) :=
  [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36%nat)].

(** * f + 0x7a0: return strm->avail_out == 0 ? finish_started (2) : finish_done (3), to the epilogue f + 0x9b4.
                        , zlib 1.4 (deflate.c:1671-1677, the model's DeflateBlk.deflate_tail / fin14; as
    DRlA6a_12.tret1_blkR): with no room left, finish_started only if pending != 0 or wrap != 0 ([a1115] beqz avail,
    [a1115] ld pending, [a1115] lw wrap), else finish_done; 1.3.1's entry was f + 0x7b8 *)
Lemma fin1_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> getr regs 27 = zw S -> getr regs 2 = zw SP ->
  getr regs 19 = zw (S / 2 ^ 3 + 2147450880) ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending X < 2 ^ 63 -> 0 <= ds_wrap X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x7a0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word) m s6a_rom)
    /\ getr R 10 = zw (if cs_avail_out (ds_strm X) =? 0
                       then (if negb (ds_pending X =? 0) || negb (ds_wrap X =? 0) then 2 else 3) else 3)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DHuA6a_8 ()) [] "#='Ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg0089S1Ef2f1f0O<g009PS1F!s]:Q1DQ1Ef2O8g00:dS1G!sO%5flush!sI$f3O4g00<6S1H!u8%<PS1If6g00=QS1JQ!vB$>4S1KQ11!s%$2!s+$!v9&LO1S1MO1S1NO1S1Og00>RS1Pg00>nS1QQ15Q1OO2dO3O2g00?QS1Rp,1SO1O3Q!tC$Q1If7Q!t9$Q1K!w>/SQ1PQ!sj&S!sj&Q1Rg00@US1T!u[&K!w}41Q!wy%U!sm%VO1S1WO1S1X!s7%YO2S1ZO1S1[!tS/8!tS-1Q1UO1S1\O1S1]!tV-]!tV0A2S1^g00AOS1_p,1Sg00AlS1`Q1S!sn'!uC&aO2S1bO2S1c!u&7!s%A1!s%O!t?&dO1S1eO1S1fO1S1gO1!s$5S1h!s=7!sE,i!s,%jO2S1kO1S1lO3g00BIS1mg00BdS1ng00C@S1og00C^S1pg00E;S1qf6!sc%r!xh$FSS1sQ1rQ!v;,!|W$tO2S1uO2O2Q1mQ1nQ!so$FoS1vf7O1O2Q1sQ!s2%!sa-gO1S1wO2S1x!sa3HJS1yf8!sa+!s2$!sa-!v+$zO2S1{O2O2f8Q!};H!|\&;f:f9O<Q!uu$IbS1|g00JcS1}!zH:!s+/1!x;42Q!|Q%~!w?220!s,%!wY522!t7:1Q!sT73!te=!s/$!t7%!s^54g00L7!v&=O6S25!vO1g00MHS26g00MeS27!sV$O1!tO$7O1S28O2S29f;f:O;!v_%ODS2:!wCM<f;g00PUS2;f:O1g00QoS2<!s2&SGS2=f:O1Q1qf:O1O?!y,$Hg00T_S2>g00U=S2?!sI$2?!tm&O3!sL%Q!sG$VWS2@!sG%@!sG-HQ2>Q27!s?%!uO'O3O2O2!{C$X4S2AQ1>!s%$mg00XNS2BQ1}p,3RNGg00YVS2Cp,2fxf?Q1JQ1<!w_-1!s/11!s;:\!wa%D!s,%E!x#7!sA%FQ1PO3S2Gf=g00ZWS2HO5Q!tN'0!tN42!zP1!y5/!t4>I!t4&Jf=Q2HO5O4!vh&!#6M$0!#7z04O1S2KO1!s[&LO2S2M!#6D$[jS2N!wF%\JS2OQ1pQ1qf<O1O1Q1oO2Q!sE+gS2Pg00]DS2QQ2OQ1vf<!sK&O1Q!s:&y!s:-O2!~V$an010!s#$20000!s74!xU%6Q15O1S2R!x`$Ng00]bS2Sf0g00^iS2TQ2RQ2LQ!s/%!#8|/!uU$U!uU+V!sJ4~!sB&!s?4M!s?&g00_IS2WQ2RO1O3S2XO3O3O3S2Y!yz$_iS2ZO3S2[!w&,2f1O2S2\Q1IfAf1O2O3!#?O$i201rpB1120O2O2i211RpB0121O2f0Q1|Q1}Q22Q23Q24Q!~$3Q29f=f<!}\$Q!}WO?f>Q2;f=O1Q2<!s,%=!s,$1qf=!}H,!|\$?!sF%!}>6Q2@!sB%!}97=!}97!tvS@f?Q2;f>!tv%!s,$=!s,$1qf>!tv4>!tv>>!tv;>!tv5Q!#3&,Q!~}-!}P+CQ2GfAQ!}d22J!s:&!|o/!|J$!{~%Q!|@+@!|@2Q2P!{z'vf@!|66@!|6X2RQ!zC+!z:%E!z:/!z5,!z0-!wdOBfAQ2;!tk$2<!s,%=!ty%!uY%!wd1A!wd>A!wd;A!wd6!s{/B!s{>B!s{;B!s{3!x_DGQ2GfE!x_6E!x_ID!x_?D!x_6D!x_jI!x_D!vi+D!vi>E!vi;E!vi4!s]/F!s];F!s]1!wFDKQ2GfI!wF6I!wFIH!wF?H!wF6H!wFjM!wFK@!tA$!vK8I!vK1g00`I!#8eCKfJf=!#F~&aNS2]!sY/fK!sR'fJO8!sK%bYS2^Q1}!sB%fJ!vs$g00ccS2_fJO1!s5%e:S2`!sM'p!sM,fCS2a!tY+fK!yX$g00gJS2b!sz%g00hNS2c!ys%2bfKg00iVS2dp,1pO1Q29O3!#R=$jcS2e!vh$A!sw&0O1g00k<S2fQ1@O1S2gO3O1S2hQ!sP'!w4$1Q!s?%!#<N&21x!w>$2O!s$0!tP$!v21L!v2+K!v2$Q!v,%!s=$fK!yz%2_fK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!|?DPQ2GfN!|?6N!|?IM!|??M!|?6M!|?jR!#:@D!w|1N!w|+M!w|/O!w|$N!w|+N!w|/O!sV$N!w|5O!wk+O!w|3O!w|AQ!w|G!tl+P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!yhDTQ2GfR!yh6R!yhIQ!yh?Q!yh6Q!yhjV!yhE!wZ$R!wZ$Q!wZ+R!wZ/!yx%R!wZ5S!wI+S!wZ3S!wZAU!wZE!tW%S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!y1DXQ2GfV!y16V!y1IU!y1?U!y16U!y1jZ!y1E_!t;%!wE'W!wE$V!wE5W!w4+W!wE3W!wEAY!wEC!tK+X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!xhD\Q2GfZ!xh6Z!xhIY!xh?Y!xh6Y!xhj^!xhE!w9$Z!w9$Y!w95[!w$+[!w93[!w9A]!w9A!t62\!s}+\!t63\!t6A^!t6>!xGD`Q2Gf^!xG6^!xGI]!xG?]!xG6]!xGjb!xGE!v|-^!vk+_!v|3_!v|Aa!v|?!sh%`!sy3`!syAb!sy<!wuDdQ2Gfb!wu6b!wuIa!wu?a!wu6a!wujf!wuEbfb!vg3c!vgAe!vg=!sf%d!sfAf!sf:!wMDhQ2Gff!wM6f!wMIe!wM?e!wM6e!wMjj!wMGf!vTAi!vT:fV!#\COifhQ2;fgO1Q2<!s,%=!s,$1qfg!#\C%g00k^S2iQ1}fig00laS2j!ti&1KQ13O1g00miS2kg00nHS2l!s8$ngS2m!vv$;fhO1O2g0109S2n!s:/O7!xM$!t''11KS2o!t''SQ2k!s%$l!#jz$pQ!sw&<!sc%Q!sr&<!sr92QS2q!sr-!se+=!se1=!se-g013WS2r!sj'4bS2s!sj%!v`&1SQ1q!sX$6!sV%5hS2t!sV$!sH$!sD'4!sD%71S2u!sA23!sA%8MS2v!wrMjfi!sg'<g019bS2w!sK$!vk&!u~&!uF&!sQ'5O!#Fb-!|bCmQ2Gfk!|b6k!|bIj!|b?j!|b6j!|bjo!|bE!y-$kQ!zz3!yw'!y3';!u;$!y3+!s5&!yr/lQ!za0!zT-k!zT1k!s`6!zO:!s`0=!s`0r!s`&!zE7k!zE&Q!z@%l!y}+k!z@&Q2u!s<2!#7}$!z6Nmfl!sb'<Q!z1-k!z1%!s,$!u$$!sL'!z11!us+m!vU<l!vU1l!vU3m!vU<!s`0=!s`0r!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0!z%$!u[$!u$&!sL'5!}^NqQ2Gfo!}^6o!}^In!}^?n!}^6n!}^js!}^Jo!yC<n!yC1n!yC3p!yC<o!yC1o!yC3p!yC9o!yC1p!y,+o!yC-!s<1!yCTqf!sb+!yC0o!yC%!s,$!u$$!sL'5!|p7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0p!uq%!s,$!u$$!sL'5!|4LuQ2Gfs!|46s!|4Ir!|4?r!|46r!|4jw!|4Js!x_<r!x_1r!x_3t!x_9s!x_1t!xI+s!x_-!s<1!x_Tuft!sb'!x_0s!x_%!s,$=!s,$!sL&5!{P0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$=!s,$!sL&5!zlJyQ2Gfw!zl6w!zlIv!zl?v!zl6v!zlj{!zlE!w{$w!w{9v!w{1x!we+w!w{-!s<1!w{Tyfx!sb'!w{0w!w{%!s,$=!s,$!sL&5!z0-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$=!s,$!sL&5!y`H}Q2Gf{!y`6{!y`Iz!y`?z!y`6z!y`ip+01@!ycE!wV${!w@+z!wV-|!s<+{!wVW}f|!sb'!wV0{!wV%!s,$=!s,$!sL&5!y;+uf}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$=!s,$!sL&5!xxEp+01BQ2G!vw$!x~5!s=,!y%D~!y%?~!y%6~!y%mD!y%Eu!uA$!wG+~!wGV!vJ$p+01AQ1q!su$!wP2!s:&Q2<!s0+=!s0'!sX,5!x~&!tGQC!wp%!sm%A!tG6A!tG+A!tG+A!tG+AO1O5!x{GF!x{&D!x{9D!x{H!u#$!x~>!sF&!y%3!s=1!y+dH!y+E!wJQ!s'$D!uV-!$1F$1;4S2!v[$EO1Q1m!sz&!s6+Q2ag01<KS2y!t1@!t#&DO1O8!wQ$!si%!#e<%!s3$Q!$Yu'DO2S2zQ1D!#a03p+01G!#sNA!yP0E!yP+E!yP+E!yP+E!yPKJ!yP&H!yP9H!yPLG!yPBG!yP9G!yPmL!yPA!s>%f0Q!xd%G!xd2H!xd'Q!x_IG!x_'!zt%!x_/HQ!xR=J!#tgB!t`,I!t`RH!t`'!x$$I!t`/I!t`>K!#u9?!z20I!z2+I!z2+I!z2+I!z2KN!z2&L!z29L!z2LK!z2BK!z29K!z2mP!z2I!xC,K!xCRK!xC'!sd$L!xC/L!xC>N!#vXB!tNKL!tN'N!tS$!tN/M!tN>O!#w,=!yi0M!yi+M!yi+M!yi+M!yiKR!yi&P!yi9P!yiLO!yiBO!yi9O!yimT!#4uJ!x1KN!x1'P!tx%!x1-P!x1>R!#xOAp+01Q!sf>S!#xO;!xo0Q!xo+Q!xo+Q!xo+Q!xoKV!xo&T!xo9T!xoLS!xoBS!xo9S!xomX!xoK!wI$S!wI>V!wIIT!wI+T!wI+T!wI+TO1O5g01=]!#BUB!$v&'ra!#Bb-,2HHO<!w@$!$n7$D!sD$O2Q1n!sN&xO2S2{O2S2|!sN-op,1SO2S2}!s5$^!#VX$!$kh1!$g+02UO1S2~O1S30O!$e[231O2S32!t=%33O2S34!t='sQ1o!#sJ'!ti$Q1^!#s[+26Q1S!$TH,2S35O!sp%O2S36!u+/!#iY'!sm,!#ij&!s[07!s[1q!s[3q!tJ1@!tJ-8!sm-9!sm1d!sm3!$#U,!s[,:!s[1!#Z^%O2S3;!s^'!s:&!w74dO1S3<O1S3=O1S3>!vy%?O2S3@!vy&AO2S3B!t1/g01?8S3C!yE$!tl-!s8+Q1^g01@>S3Dg01@^S3EQ2>g01A>Q1q!uq'!tp$FO1S3G!}h&!s?'S3HO2S3IO2S3J!u]+K!tO/BYS3L!tO-s!tO$!s8'!#e:$g01C^!t?3MO2S3N!s{+OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3V!#5{%|Q3V!#4lF[!#4l%Y!#4l8Y!#4lKX!#4lAX!#4l8X!#4ll]!#N~D!v4$1mQ34Q3U!v=G_!v=&]!v=9]!v=L\!v=B\!v=9\!v=ma!v=D!v4%1mQ36Q3T!v=Gc!v=&a!v=9a!v=L`!v=B`!v=9`!v=me!v=E!v4$1mQ37Q3S!v=Gg!v=&e!v=9e!v=Ld!v=Bd!v=9d!v=mi!v=E!v4$1mQ39Q3R!v=Gk!v=&i!v=9i!v=Lh!v=Bh!v=9h!v=mm!v=E!v4$1mQ3:Q3Q!v=Go!v=&m!v=9m!v=Ll!v=Bl!v=9l!v=l21!v=E!v4$1mQ3BQ3P!v=F23!v=%21!v=8!s=&!v=F!%0%$!v==20!v=8!s=-!v=d5!v=E!v4$1mQ3KQ3O!v=G7!v=&5!v=95!v=L4!v=B4!v=94!v=m9!v=EKQ3Og01E7!#JHdnQ1oQ1E!#DW%EQ1DO2O2g01FK!t'i!sN'O2S3WQ1n!s6'Q1K!%,w$3XO2S3Y!tC$Gc!tC]A!tC'g01I9S3ZQ2zO!#Lj,!%@M,!#L#$[O1S3\O2S3]O2S3^!tP$JL!tPU!#M@6!%5#$!s$,S3_!tv,S3`!#j:$KhS3a!#i,'3_O2S3b!s-&c!{g$ap,1Sg01M9S3dO2S3e!s=%!#MI+35O2S3f!s='!#Lq-S3g!s='!#LS&38O2S3h!s='!#K{-S3i!s='!#KZ%g01N=S3jO2S3kQ3a!#Je,!#Ix$lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3s!sz$cQ3r!}~G?!}~&=!}~9=!}~L<!}~B<!}~9<!}~mA!}~E!v4$1mQ3eQ3q!v=GC!v=&A!v=9A!v=L@!v=B@!v=9@!v=m!%0lD!v4%1mQ3fQ3p!v=GG!v=&E!v=9E!v=LD!v=BD!v=9D!v=m!%-JD!v4%1mQ3gQ3o!v=GK!v=&I!v=9I!v=LH!v=BH!v=9H!v=m!%,AD!v4%1mQ3hQ3n!v=GO!v=&M!v=9M!v=LL!v=BL!v=9L!v=mQ!v=E!v4$1mQ3iQ3m!v=GS!v=&Q!v=9Q!v=LP!v=BP!v=9P!v=mU!v=E!v4$1mQ3kQ3l!v=GW!v=&U!v=9U!v=LT!v=BT!v=9T!v=mY!v=EkQ3l!tD$Q!%`8<!#A$$+02W!%64%1OES3tp+02XO!%5w$1P\S3uQ1}!s;$p,1SQ3d!vC%!s=,!#@y/!sB4o!sB>!#A',!sB4!#A0,!sB4!#ei&3j!sB%2>Q2>Q1n!#A6+f1O2S3v!#e4$!%Kx%3wQ3JO2S3x!#i]$f2O2S3yg01QiS3z!t,&]f4f3O4!v{%S3{!w++000i234len'!w:$3i242P!s2%4!vL%S5S3|!tu+!$-l'EO2S3}Q1T!w9%O2S3~O!sY&TES40!w9,!uA-L!uA/41!s:$wQ3NO2S42Q!tg1!t_%!tY/UaS43!we53Q1mQ!s?+!$j`0!s?,!#Du/3!#m'%3MO2S44!sK&Y!#gX,3M!zK'O2!s$;!}YG\!}Y&Z!}Y9Z!}YLY!}YBY!}Y9Y!}Ym!$}iD!|w%Z!xd%!{C+[!|r9[!|r>[!|r>[!|r>[!|r>[!|r;3vQ3xQ3yQ!|>+`!|>045!zU>Q!|'+[Q3}Q!{k&Q!{f%[!{f/41Q42Q!ssA!zF%[!{E;[!{E;[!{E3!{:+\!{:S!vQ/\!x$9\!x$>\!x$>\!x$>\!x$>\!x$Ma!x$16!x$H\!x$5\!x$66!x$E\!x$;\!x$;\!x$<]!x$P!#4:F`!#4:%^!#4:8^!#4:K]!#4:A]!#4:8]!#4:l!%,\D!yT+^!{'9_!{'>_!{'>_!{'>_!{'>_!{'Md!{'17!{'H_!{'5_!{'67!{'E_!{';_!{';_!{'<`!{'Q!vO/`!wg>`!wg>`!wg>`!wg>`!wgMe!wg18!wgH`!wg5`!wg68!wgE`!wg;`!wg;`!wg<a!wgN!#3jFd!#3j%b!#3j8b!#3jKa!#3jAa!#3j8a!#3jlf!#3jLb!zj>c!zj>c!zj>c!zj>c!zjMh!zj19!zjHc!zj5c!zj69!zjEc!zj;c!zj;c!zj<d!zjO!vM/d!wI>d!wI>d!wI>d!wIMi!wI1:!wIHd!wI5d!wI6:!wIEd!wI;d!wI;d!wI<e!wIL!#33Fh!#33%f!#338f!#33Ke!#33Ae!#338e!#33lj!#33Lf!zL>g!zL>g!zL>g!zLMl!zL1;!zLHg!zL5g!zL6;!zLEg!zL;g!zL;g!zL<h!zLM!vK/h!w'>h!w'>h!w'Mm!w'1<!w'Hh!w'5h!w'6<!w'Eh!w';h!w';h!w'<i!w'J!~OGl!~O&j!~O9j!~OLi!~OBi!~O9i!~Omn!~OMj!z->k!z->k!z-L30!z-1=!z-Hk!z-5k!z-6=!z-Ek!z-;k!z-;k!z-<l!z-K!vI/l!ve>l!veM1!ve1>!veHl!ve5l!ve6>!veEl!ve;l!ve;l!ve<m!veH!}kF30!}k&n!}k9n!}kLm!}kBm!}k9m!}kl32!}kMn!yh>o!yhM4!yh1?!yhHo!yh5o!yh6?!yhEo!yh;o!yh;o!yh;30!yhI!vG-30!vGM5!vG1@!vGG30!vG430!vG6@!vGD30!vG:30!vG:30!vG<1!vGF!}/G4!}/%32!}/8!s=&!}/F31!}/A31!}/8!s=-!}/d6!}/L32!yJM8!yJ1A!yJH3!yJ53!yJ6A!yJE3!yJ;3!yJ;3!yJ<4!yJFg01W5!#3^&g01XOg01Xj!s8'!}2$g01Z<!s83[J!s\-\OQ2Tg01]eS4Bg01^ig01_mQ1<g01`S!xt%WQ4BO1O3!vD$g01a`!sw%1g01c9!s2&!td%fIO3!uZ$g01dQS4C!t:-eSS4D!%_x&!s%/pO1S4EO1S4FO1S4GO1S4HO1S4IO1S4Jg01fcS4KO5Q!sv,Q4KQ!sA$h3S4L!%0D&!sF+5Q4DQ4JQ!s\15!s\%Q4LO!$mBF39!}&&7!}&97!}&L6!}&B6!}&96!}&m;!}&D!vD+7!vZ88!vZ-!vj%!&c@5!vS$!|[&!s_':Q1^Q1Z!$E<+2KO1O1S4MO1S4NO2S4OQ4J!$H5'5!sdA1~O1S4PO1S4QO1S4RO2S4SQ4J!&OZ&!s%P!&_O?!s$%S4T!tb;tO2S4U!tJ'dO1S4V!u6>8O1S4WO2S4X!sZ$a!sR=4PO1O2S4Y!w9$V!v3D2!&W-%!u#%ZO2S4[!t2$^Q1_!$ox3!wA%!&W_$4]O2S4^Q1bO2S4_Q1jO2S4`!t@>XO1S4aO2S4b!t1=!s%2!$ps$S4cO1S4d!v}-2S4e!tJ&f!tJ&g!tJ:!tx%h!tB>!xB$!t,3i!t,&j!t,&k!uQ>9O1S4lO2S4m!w?M1!xH&nO1S4o!wJ'pO2S4q!t{$j!slG2!$tA$4r!se%!$mj&4t!uf%!$u%94c!uc-!sV$u!u%I2KO1S4v!s`/w!vx@!tg%!sR'x!vs&y!vs&z!tDGeO1S4{O1S4|!sn'}!~X$1S!se:3?O2S4~!uy-!{B$50!t=GMO1S51O1S52!t=&53!uYA!v,/54!uY%55!uY%56!tB@4QO!t9$7O2S58!u#-!s8%9!~I>!$wQ$5:!tj,59!tJ&;!tJ&<!se>\!se%=!zo$x!ts>W!sO%>!sO$i!sO>;O1S5?O2S5@!sR$^!#8V-!sO-3>!sx%A!za81Q5!zW/5B!%lF0!s$=!#=0F>!#=0%<!#=08<!#=0K;O!#=0@;!#=08;!#=0l@!#=0L<Q!#;q>=Q!#;N$!#:N3=Q!#:C$!#4}3=Q!#:$9=Q!#9p9=Q!#9N$!#8o3=Q!#8\$!#7d3=Q!#7Y$!#6v3=Q!#6c9=Q!#669=Q!#5d$!#5:3=Q!#4k$!#453=Q!#3h:=Q!#3]$!#3Q3=Q!#3+$!~N4=Q!~6%!~&4=Q!}r%!}\4=Q!}L:=Q!}<:=Q!}%7=Q!|q%!|QN!s{/>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-<>!y-;>!y-;>!y-;>!y-;>!y-;>!y-;>!y-8>!y-R!#6WF!%[4%3!%[483@!#6WK?!#6WA?!#6W8?!#6WlD!#6WL@!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|1<A!|1;A!|1;A!|1;A!|1;A!|1;A!|1;A!|18A!|1S!sy/B!xk;B!xk;B!xk;B!xk;B!xk;B!xk;B!xk;B!xk;B!xk;B!xk;B!xk<B!xk;B!xk;B!xk;B!xk;B!xk;B!xk;B!xk8B!xkP!#5tF!%d,%3!%d,83!%d,K3!%d,A3!%d,83!%d,l3H!#5tLD!{n;E!{n;E!{n;E!{n;E!{n;E!{n;E!{n;E!{n;E!{n;E!{n;E!{n<E!{n;E!{n;E!{n;E!{n;E!{n;E!{n;E!{n8E!{nQ!sw/F!xP;F!xP;F!xP;F!xP;F!xP;F!xP;F!xP;F!xP;F!xP;F!xP<F!xP;F!xP;F!xP;F!xP;F!xP;F!xP;F!xP8F!xPN!#5>F!%ks%3!%ks83!%ksK3!%ksA3!%ks83!%ksl3L!#5>LH!{S;I!{S;I!{S;I!{S;I!{S;I!{S;I!{S;I!{S;I!{S;I!{S<I!{S;I!{S;I!{S;I!{S;I!{S;I!{S;I!{S8I!{SO!su/J!x5;J!x5;J!x5;J!x5;J!x5;J!x5;J!x5;J!x5;J!x5<J!x5;J!x5;J!x5;J!x5;J!x5;J!x5;J!x58J!x5L!#4`F!%rI%3!%rI83!%rIK3!%rIA3!%rI83!%rIl3P!#4`LL!{8;M!{8;M!{8;M!{8;M!{8;M!{8;M!{8;M!{8;M!{8<M!{8;M!{8;M!{8;M!{8;M!{8;M!{8;M!{88M!{8M!ss/N!wr;N!wr;N!wr;N!wr;N!wr;N!wr;N!wr;N!wr<N!wr;N!wr;N!wr;N!wr;N!wr;N!wr;N!wr8N!wrJ!#4&F!%xb%3!%xb83!%xbK3!%xbA3!%xb83!%xbl3T!#4&LP!zu;Q!zu;Q!zu;Q!zu;Q!zu;Q!zu;Q!zu;Q!zu<Q!zu;Q!zu;Q!zu;Q!zu;Q!zu;Q!zu;Q!zu8Q!zuK!sq/R!wW;R!wW;R!wW;R!wW;R!wW;R!wW;R!wW<R!wW;R!wW;R!wW;R!wW;R!wW;R!wW;R!wW8R!wWH!#3LF!&#?%3!&#?83!&#?K3!&#?A3!&#?83!&#?l3X!#3LLT!zZ;U!zZ;U!zZ;U!zZ;U!zZ;U!zZ;U!zZ<U!zZ;U!zZ;U!zZ;U!zZ;U!zZ;U!zZ;U!zZ8U!zZI!so/V!w<;V!w<;V!w<;V!w<;V!w<;V!w<<V!w<;V!w<;V!w<;V!w<;V!w<;V!w<;V!w<8V!w<F!~nGZ!~n&X!~n9X!~nLW!~nBW!~n9W!~nm\!~nMX!z?;Y!z?;Y!z?;Y!z?;Y!z?;Y!z?<Y!z?;Y!z?;Y!z?;Y!z?;Y!z?;Y!z?;Y!z?8Y!z?G!sm/Z!vy;Z!vy;Z!vy;Z!vy;Z!vy<Z!vy;Z!vy;Z!vy;Z!vy;Z!vy;Z!vy;Z!vy8Z!vyD!~8G^!~8&\!~89\!~8L[!~8B[!~89[!~8m`!~8M\!y|;]!y|;]!y|;]!y|;]!y|<]!y|;]!y|;]!y|;]!y|;]!y|;]!y|;]!y|8]!y|E!sk/^!v^;^!v^;^!v^;^!v^<^!v^;^!v^;^!v^;^!v^;^!v^;^!v^;^!v^8^!v^B!}ZGb!}Z&`!}Z9`!}ZL_!}ZB_!}Z9_!}Zmd!}ZM`!ya;a!ya;a!ya;a!ya<a!ya;a!ya;a!ya;a!ya;a!ya;a!ya;a!ya8a!yaC!si/b!vC;b!vC;b!vC<b!vC;b!vC;b!vC;b!vC;b!vC;b!vC;b!vC8b!vC@!||Gf!||&d!||9d!||Lc!||Bc!||9c!||mh!||Md!yF;e!yF;e!yF<e!yF;e!yF;e!yF;e!yF;e!yF;e!yF;e!yF8e!yFA!sg/f!v$;f!v$<f!v$;f!v$;f!v$;f!v$;f!v$;f!v$;f!v$8f!v$>!|FGj!|F&h!|F9h!|FLg!|FBg!|F9g!|Fml!|FMh!y';i!y'<i!y';i!y';i!y';i!y';i!y';i!y';i!y'8i!y'?!se/j!ue<j!ue;j!ue;j!ue;j!ue;j!ue;j!ue;j!ue8j!ue<!{hGn!{h&l!{h9l!{hLk!{hBk!{h9k!{hl40!{hMl!xh<m!xh;m!xh;m!xh;m!xh;m!xh;m!xh;m!xh8m!xh=!sc/n!uI;n!uI;n!uI;n!uI;n!uI;n!uI;n!uI8n!uI:!{1F42!{1%40!{18!s=&!{1Go!{1Bo!{19o!{1m4!{1L40!xL:41!xL:41!xL:41!xL:41!xL:41!xL:41!xL741!xL;!sa/2!u-;2!u-;2!u-;2!u-;2!u-;2!u-82!u-8!zRG6!zR&4!zR94!zRK43!zRA43!zR8!s=-!zRd8!zRM4!x1;5!x1;5!x1;5!x1;5!x1;5!x185!x19!s_/6!tk;6!tk;6!tk;6!tk;6!tk86!tk6!ytG:!yt&8!yt98!ytL7!ytB7!yt97!ytm<!ytM8!wn;9!wn;9!wn;9!wn;9!wn89!wn7!s]/:!tP;:!tP;:!tP;:!tP8:!tP4!y>G!$}D%4!$}D84!$}DK4!$}DA4!$}D84!$}Dl4!$}DL4<!wS;!$xf:4!$xf:4!$xf74!$xf4!s[0!$sm:4!$sm:4!$sm74!$sm2!x`G!$sM%4!$sM84!$sMK4!$sMA4!$sM84!$sMl4!$sML4@!w8;!$nt:4!$nt74!$nt2!sY0!$i{:4!$i{74!$i{0!x&G!$i[%4!$i[84!$i[K4!$i[A4!$i[84!$i[l4!$i[L4D!vu;!$e&74!$e&0!sW0!$`174!$`1-!wLG!$_i%4!$_i84!$_iK4!$_iA4!$_i84!$_il4!$_iL4H!vZ8!$[8-g01i?p!&N0%g01jRp!&h~R!&hX'HO<O!+^y%g01kfS5Cp,1SQ4WO2S5DQ1oO3g01lF!sp&3HWF!x[%1n!%>j0;O1O1O1S5EO!+dF-2Q1n!s5,Q!%F\75!+w3'S5F!s,%GO1O!%TQ$mU!tI;3O!+`v-2Q1s!s5,!&lZ%4lO2S5H!sq&nd!sq8oQ3H!se%3HQ!,'9$g0202!vt^Q2l!+-S'1Pg021IS5Ig021eS5Jg022PS5K!sL-!tN%1o!uO'O2S5Lg022hS5Mg023MS5!zy$5KQ3DQ1sg023lS5OQ2lQ1og024NS5PQ2>!zq$S5Q!tN,!vI&!sD&!t-,RO<Q2Wg024hS5SO1g025TS5TQ!s3&64S5UQ2>!s3%RS5V!s3'70S5Wg027TS5X!s;'8?S5Yg028^S5ZQ5Zg029>S5[g029^S5\!yy$2:IS5]!tu,^g02:lS5_Q!s<&!tm,`O4g02;SS5aO7g02<3Q!t;&Q5[O2S5bg02<Uf0f2!uR$Ng02=GS5cO2S5d!{:$!s9$gf0f2O2Q5cO3dg02>S!tM%f1O3O4S5ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q5Lf0i287__arith!s<$8O4i297liafas!sO%9Q1PQ5IQ5JQ5K!+4Q+kQ4JO1S5f!xa&!wd&1K!,6X$5gO2S5hQ5MQ!x_1Q5O!xA5RQ5fQ5g!xJ&5gO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q5W!vg,YQ!wr$Q5[Q!wh$Q5`Q!wS+!sv$4Q5aO7Q5bQ5e!v@%!v4%!v''hf0!ux'!um%O@g02?2g02@9S5ig02@US5jQ2>Q2>O2S5kQ2lg02A5Q3_!|f%2sp!|k1O6S5lg02BHS5!%b#&1oQ1oO4S5nO4Q5iQ5!+??'Q5lQ5nO4O2Q3`Q!&suP4T!#9\%R!#9\8R!#9\KQ!#9\AQ!#9\8Q!#9\l!+`HD!&suS4X!v=&V!v=9V!v=LU!v=BU!v=9U!v=m!+]TD!&suS4!&\>%4!&\>84!&\>K4!&\>A4!&\>84!&\>l4!&\>E!&suR4!&RA%4!&RA84!&RAK4!&RAA4!&RA84!&RAl4!&RAE!&suR4!&Hl%4!&Hl84!&HlK4!&HlA4!&Hl84!&Hll4!&HlE!&suR4!&?v%4!&?v84!&?vK4!&?vA4!&?v84!&?vl4!&?vE!&suR4!&7d%4!&7d84!&7dK4!&7dA4!&7d84!&7dl4!&7dEkQ3lg02Bh!uq$!#H^'+04kp+04M!#MD-l!%_2'oO2S5oQ4J!%{L'O5g02D;!sP&!+J|8!sj$O1p+03eO7!s~,mQ!'Yd/tO2S5pQ4F!vi,lO1!t1&EH!uO$!tw/mp+04O!tw/!'^i'4NO2S5!$?`$!w:$m!sm&F^p+04o!sm/np+04P!sm/o!sm+RO2S5r!ta$!wj$n!sm&H1S5sQ2>Q5oQ2>!wE$?Q5T!,+H$5tO1S5ug02HMS5v!s{%51Q1Rf0O1Q4JO4g02IMS5wQ5tg02IoS5x!vs02O2S5yO3i2:1z!w}$:f3p,1Sg02JlS5zp,1S!+8t$HQ5uQ!t4+0Q!,XF&!t6$Q5yO3g02KMS5{!vu+50!#O|$|!x?$g02KoS5}Q!,1h$!s<%3Q2O!s1&2O2!{E/!%dr$!{E+!s^+!sF+2!sF'3!}+F58!}+%56!}+8!s=&!}+:f!|o955!tn&S5~!|r1!s@+!|re5:!|rB1!v63!#uG'3S60Q!yU%!sC+4!wX$61!yd&!xA/6Q1RQ5pO1S62Q4FO4Q!yN$Q5xQ4Ff!tC$S63O3!y=&7Q1of0!y055Q!se6!xN&S64O3Q5{!v^2!xK-!s>/3Q5~!y&&!s=$!%~S&S65!y$1!sD$7!x{N=!x{&;!x{9!s=%O4S66!#7+9PQ2Qf!#6W15:!tn+7O1S68!xi9!xX=?!xX5S69!x[9!ui$8!xV+:!xV'!s>$9O!xN7;!xN$qO1S6;!}k&!wg+J!xN%!xK+;!xK::Q!sb6!xK&!xH&!v%0!wk-!s>/3Q67!xH&!s=$!#oM&S6<!xH1!sD$<!xHN!#l,%5!#kn$S6=!xK4!#l0&S6>!xK:!xH%!x%P!#k1%S6?!x+1@!x+9!uM$=!x++A!x+'!s>$>!x+8@!x+$rO1S6B!|m%!}B-?!wu:?Q!sS+4O3g02LRS6Cg02M3S6Dg02N;S6E!t0'g02OAS6F!vf$g02PES6G!v0$TQ2>p,1S!s0%Q1Z!s9'!'O7%!s=%!#<P'2WQ2>O1!,UF$O3S6Hg02PbS6IO3S6Jg02QiS6Kg02RlS6LO4S6MO3S6Ng02T0S6Og02U8S6Pg02V@S6Q!&5R6!s%U5fO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6!t7$gO1S6hO1S6iQ1aO2S6jQ1j!tZ$lO1g02WHS6kQ1oO1O4S6lQ2TQ!w[$XPS6mQ2Zg02YXS6nQ!sL&Q!sT-o!sT%Q6OQ6iQ1oQ4JQ!vF/!tG%pO1S6!~P$!yO$sO4S6t!s`-QQ!sI%uQ4p!sh$kQ1jO1S6vO4S6w!sP-Pg02ZJS6xQ6s!sM$t!#:y$!uN$y!uN-!ts/z!sg'!t|/sQ1tQ4F!sN/{!sE'mQ5cg02[RS6|!ul7}!t`/Q6xQ6iQ6kQ4N!t[-~!t[970!t[7iQ4N!uo'!sN&1!sN7!t;/R!t;,72!t;:3!t;:R!up174!sN-WQ6DO1O3S75O3S76O3S77O3S78O3S79O3S7:O3S7;O3S7<O3S7=O3S7>O3S7?O3S7@O3S7AO3S7BO3S7Cg02\DS7D!~>'!}x$31p,1Sp+02R!#co$p-0!}s$!#b\0g02]YS7EQ2>f1O2S7FQ!#gn+^7S7G!#bk6g02^[S7H!#c/8!#cF?^g02_?S7Ig02_fS7JQ2>Q13O2S7K!#cS%S7Lg02`IS7M!sp7f3O6S7NO7S7OQ2fQ5ZO1Q7LO8!#d3:i2;4__x1pB012;i2<4__p!s4%<S7P!v7&!#n+&f0O2S7Q!v+%R!s:&!s3$S!#8B,;!s+$<S7Tf0Q33!w2&3UO3!#eD$i2=;!#h<%_de!#hx$=S7U!#hC%!#g&`^!#g&+3!th$V!#g,B!'<n%1O2!#g5&!#g3$S7W!y4+!s%%!y:$!y=7`mS7X!tM$!tz%f1Q!s612!s6&!yc%2O2S7Yf2!sE'O4O4S7ZO4S7[!u]+!yt<aKS7\!uy8!z3:!yA:4O6S7]!vm@g02aoS7^!u1$KQ7VO3S7_Q7I!#oY&jO2S7`!w$&O7!tPR5O6S7a!x?A!t=$g02bRS7b!vq$!tH%SO2S7cQ10Q3[!#38$d!tU+O7!{b,G!vHO!yqA!#rD'2!s%O!&E'Q!#y<$!s$_S7eO2S7f!vV%c5S7g!vg$J!zz$UO2!|,'_O2S7hO3!#3a'i!wo;6O6S7jO7S7k!vx+!w|EQ!ww%!wl%4|!wl%l!wl'8!#4C<!#4;&>4__x!#Di$>!#4A$i2?4__p!s:%?i2@4__p!#D0$@S7m!}`2g02cXS7nQ1mf!+2%%f0!~u&o!z{$O2Q1mf3Q1nQ7oQ3]O!$6G'1nQ7eQ1Tf2!vG$O2S7pf5O2S7q!'Le&!sp$!'jx+!uX$2S7rO2!#5c'!#5i0>!#5o$!s+$?!s+$@S7sf0Q3^Q1nQ3Zp,!{>%tQ2}!#sa&Sp+031p+039O7!#4N,=S7u!#60&!#4B3Q!#:J+!{RX7K!x-$!#9l+v!sVD5_Q7_!~h,!xI@Q!#9J&f0!#9I$wQ1sf0Q7o!#JJ$112;f0!#YR$!ui1xO:S7yQ2AQ5tQ5t!#L+%!#If-AQ1RQ1^g02d2S7zQ!#IB$CQ6JQ6KQ6LO4S7{Q6jO2!xp%!,0Q'!#O7&!t`%|!$,2+2e6S7}f0O1Q7zQ7{!#@K'2O3S7~O2i2A2bs!uQ$AO2eQ!#Jm+Q6MQ6lO4eQ6CQ6DQ6NQ6oQ7BQ5Q!#Lv%7z!sJ$!sx'S80Q80O3eS81!sn3oO4eS82!sq-tQ7Ag02f3S83!#Ke'>!v<?BQ!+GX%4JO4Q!u\,Q!uW&!#^T'3S84!#Nu%A!s-&:g02fQS85!#B'/!#_1,!s/+f?Q!t_$!s@->!t6&!sI+0!#Nx&S86!{-H!z?Bg02g_S87!zt,!zBAS88!td+!zE$3!z6%S89f!&h;+O1S8:!zA08;Q5C!#dx,!~]$26Q4WQ3D!$%W$8<O2O2S8=O2S8>g02hFS8?!sZ,8=!}oI!#:ZO7L!v@B!#=\&!#8L%?O2S8@O3S8A!#7R21g!xo%B!~]'8C!#<A-!tNZ!#3%$!t5+<O3S8D!#37'S8E!#8_BS8F!wx$mQ7Q!#7t+!u>$G!+CY$8H!#7c$7SQ1sf!wc'5!sI$I!wZ%J!#7<-S8K!xZ-p+03!{R$!x\,O3O6O8Q5oQ!#g,+S8L!#4-E!#31&iO2S8MQ!#nB%!}+:!sR&sO2S8NO3!}-,!#3R3t!#3R0wQ7@Q!}G,!%+/'Q1jp+01P!}=&1j!}7,1j!}1,!#H@f7`Q87Q!#D3'!#H5<!tL&Q1jO3!#H80Q5CQ1jQ8=O2Q8?!s1%!tiJ!#M~X!{W$!u$,!uUB5_Q!zg-!uW=!++~'jO!$56$jQ!z4%!ud1O3O6S8OO8S8P!y_NuO2Q4p!y\FvO2!yY@w!yY1zQ7?Q!#S#+!&pA,?Q5pp+02>!wR&7PQ!#O9$A!|A23!|A/!#O+l8@!#NyI?!#Ny38Q!#NyGQ!#N-CQ!#N%Q!#Mf@Q!#6j%!#MHEa!soH!#LbO!#I2I!t%&!#HwL!#Ho-!#Hg$!#H_%8R!wF3!#HZ,8G!#HP28G!#HP+!#H4-?O2Q!#G|Q8S!#G|,!#x9,S8TQ3;!$F1$!{&-2]!#H-5!#H'~7I!#<~21tO2S8UO3S8!#WX&S8W!wpBV!|5$A!#HDT!#<&$!tB%XO2S8YQ1sQ8XQ8G!#HP+Q!#A02ZO:S8[!#4bMy!#H367|O3Q7~!#4P=z!#GW3>Q!#Fv/{Q7=!#;=-!$$X%oQ1of:!#;:&!#~l&!s2$!#EE-\!#4Qi87Q5^!#;=IoQ1o!#;=2S8]Q5C!sB$!#Ds1FO1S8^!#@?$_!#;[%oQ8_!#;[~^Q7I!uF,S8`!#7IF!#Dd/:!#Dd$a!#;qNoO2S8b!$Og&uO2S8c!#;w8dO8S8e!z;G8N!{@$O1!#rU$!z-E{!z-1}Q7<Q!#N=4}!sL070Q7;Q!#h#3Q5q!#g~$7UQ7WQ!#TQ~!#TQ$!#3L04NO2S8fO3S8g!x8+h!#3LAg!#TjZ!#3L$!tB%iO2S8jQ1sQ8i!#TvD8kO:S8l!#3QM~!#3QW70!#3Q3:!#3Q/71Q79!#3Q/!#Gh$oQ1of5!#3Q+8\Q!}d+!#E~'o!#E~c!|tI!#ETI!|V+8IO2S8m!|V7O8S8n!|SHM!xG$!#ED/!w0@1!w048!w013Q77!|?7r!|?~!|?ERO2S8oO3S8p!|?+q!|?Bp!|?b!tB$rO2S8s!|?$r!|?DO:S8t!|<M72!|<Y3!x246!x214Q75!|<0r!#<g+0Q8dO8!yrKR!#7GM74!tf3!#xw%Q82g02hiS8u!sB%O2O6!s$Ag02iJS8v!t-/!#yv%lQ7CO3O4S8weQ8wg02jQS8x!sB$!t^'AQ7{O!#zx3!#zb/!s8%!sJ5!#|C3!#|}+!#}j'{!#{z3!#~~'!$#p't!sJ4l!v-'!$,D&O3O3S8y!s1,z!s1,{!s,%|f0O4Q!u~+AQ7{Q8|O4S8}eQ8}g02k_S8~Q!$1[$!$1X%!-]9&O!-]i$90O2S91Q!-qu-m!sX9S!sX&2O2S93Q1[O3S94!sU<]!sU&5O2S96Q1lO3S97Q5IO2S98O2p+05=Q8~Q94Q98p+05<!s4$7Q5!so$;Q1PO4O4O4S99!t4,!tz$Q!#g;'D!#g;-9:Q6iO2!u<193!sW&9:Q6u!sD46!sD-xQ6jQ6vO2S9;!sO&5I!#L<$S9<eQ9<eg02l:S9=Q9:!tM%2TQ5j!#h2$mBS9>O2S9?Q!$a,$9>Q1OQ6iO!yr$!s=0SQ6u!s=6]Q9;O4Q2WQ9?!xz'S9@O3S9AeQ9AQ8~Q1mQ2}Q1sp!'&M0!s%~!s%Q5G!#u5C9BO1S9C!sNC!s$AS9DO1S9EO2S9FO2S9G!xE$!#En'ZO2S9HQ1sQ1ZQ!sM%!z:$J!sM&3W!vc$!+_s,LO1S9KO2S9LO2S9M!sO';Q1s!#YK+!sq%NO2S9O!{5&PO2S9QO2Q8~Q2}Q9F!#Ye2!$%x'X!#Y`6!$-:8!#gn]N!#<5A_Q7IQ!#gB'O7S9R!#xcIK!$&z+!u~%S!#<a&9T!#VcG<S9U!$,i'f1!#w]%!,%$%9V!#fs$!t%%W!$,g59Xf0Q2}!vm:O4S9YQ8~Q9JQ9Q!s/$HQ9I!w+y!vGAh!#v|/Q7NO7S9Z!w+I!#cd%g!#@u/1YO2O3S9[!#Zs'!w4I\!$1w/3_f0O!+H|$9]!|8'Tf1!t,$S9^!#ZA,!w;-_f0Q2{!'Hp'\!{'~!{'MK!{'4`!v}I9[Q5_Q!zx+!vgKa!zu1f0!zt+bQ1sQ9^!zu$!v]7cf0!wB%!v`$O2S9d!vj;O4S9e!zw$MQ9PQ8~Q3WQ9L!#3V2Y!$}V'+03=!wU~!wUR!#tG%X!$vx'!#cZ,!#3_LK!se,!wbJf!wb4!tR$2!#3U%K!w^9gf0Q3W!vi>O4S9h!wT$OQ5I!wT$;Q9N!#jk@D!wU~!wU/8CO7S9i!v~+!#7#Lj!vL/8HO2S9kQ!#6m8lf0Q3;!uV?O4S9m!#C2'!$\%%!#<s%g02nJS9n!#C3%E!#C3/oQ6hO2S9p!#py$9p!|N$!$11%!#=\&9nQ9oQ6!|C$q!sO&q!sO>qO2S9r!sO&r!ya%!sO8rO2S9s!sO&s!sx'!#Cu&O2S9teQ9teg02oNS9uQ9o!#Cr%5NQ2>O2S9vQ5m!%$u%6hQ9EO4S9wQ2TQ!s@0p!s@&x!s@4qQ9KO4S9y!s@4r!sZ&zQ2WQ9vO1S9{!#Iu'9|O2S9}eQ9}!yr%eQ5IeS9~g030WS:0!w4&F!w4-Q9{O2S:1eQ:1Q8~g031`S:2!#JX%E!sX&G!wf/:3Q5mg032hS:4Q2Ng033nS:5Q!$N~$1!'X{$!/8X$:6O3S:7Q2ZO4S:8O4S:9Q1mQ!t0-!su$Q!sp$Q:5!$Nl%1KQ52O1S::O3S:;!sf&<O4S:=!sfB!$Nj$aO3S:>!s^&?O4S:@!s^ByQ1jQ!t~%A!s^&BO4S:C!s^BsQ1t!uk$VO1S:DO3S:E!sf&FO4S:G!sfB~!tF,H!s^&IO4S:J!s^A!$Mq$!s^%K!s^&!wd$M!#EQ$:NO2S:OO2S:PO2S:QO2S:R!#E`$!#=t%kO2S:S!#qB$Q1cQ:6O2!#\N$:Tg0354Q3FO1S:U!sW&3GO2S:Vg035YS:WQ!'R#&:X!sG&54O2!t''!s?$Y!s?'5!#r@0S:ZQ:WQ!'[c&:[!sN&4^O2Q!s\+4_!s\3\g036JS:]!$\l$O2S:^!#h-&SO2S:_!tM'aO!%90'!t0$`!so1a!sN'!s\$bQ5Ig0372S:c!t$%f1O3pB0000i2B2HapB012BS:dQ!sS$Q:Y!#5j,BS:eg037VS:fp!%>d':gQ!,O\%o!s7$!v%'DO2S:h!t]1iQ!uI&wO2S:jQ!u>,w!u>,x!v+3k!t['!u'%w!u',!t}'l!sH&!ss&!sh/!sF$mQ:!-bE$!vC%nQ2}!wE,1c!t?3o!tu'tO2S:p!tu-tO2Q8c!sT1q!tm1t!tm5r!tm1u!tm3s!t>&3\O2S:t!t>,3\!v5+3]!tt3u!tF03\!tF5v!tF0!sh0!sF$w!z[$!'`m%:x!x3'i!z[0j!tF3y!s\$!'bR%:z!sN'e!s\0f!s\3{Q:W!'Z5':|!y<'9!s\/5;!s\3}!v8&4lO2S:~!v8,4l!v8+5H!s\2;0!v804l!v84;1!v80!sh0!sF$2!xp'zO2S;3!xp-z!zg,{!tF34!xx1z!tF55!xx1{!tF36!vz$!'aR%;7!uc'x!vz0y!tF38!$+N0!#BD5XQ2>!s+0!$TC&3!$T=%3O2S;9O4f3!$T?+S;:!$Ts33!sl'Y!sP1;O4O4S;<!#CTCG!#PYT!#Ot%!$[P$~O2S;=!#Sz&;>!$+`B!t$G!#xO-!/P7&O3S;?!#Qs&!$\4-S;@O8S;A!$SeY7iQ7a!$TK[;>Q7j!#JqJ!uT&!$W`'`O3S;!$@^';CO8O8S;D!$/AHi2C4__x!$#g$C!#Go$!s+$?!z;3!zd$f2O2S;EQ:YQ;E!zf'F!s/%Q1mQ7pf!'|>$!sU&4O2S;Gf6!#<G+^f3!$0'%!{S1H!|@-!$/c-C!#I$$!s+$?f0Q33Q3^p!%E6&Q1cf=p+03Rp+03nO!#I2$8i2D8__sat17!$/^$Di2E!s8'!sJ%Ei2F!s8'9!s8$Fi2G!s8&8!#tK$Gi2H!s8'!#oZ$Hi2I!s8'!$B+$Ii2J!s8'!#J^$Ji2K!s8'!%Gc$Ki2L!s8'!wP%Li2M!s8'!w\%Mi2N!s8'!u&%Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8&9!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8'!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X4cstr!s4$Xg038GS;I!#=%+;J!,j+%2>Q1bQ1oO3S;KO1S;L!s<%!sQ%^Q26!sF$cO2Q!%WQ%!sf%M!${x+S;Ng038hS;O!sG-PQ:`!#Lr+;M!#7m$;M!sE$!yz'S;Qg039OS;R!sa-SQ1s!td&2S;T!sl$!s7$!sl%n!sl$o!sl/Ug03:6S;V!sl-WQ;K!uX'c!uX$!sT'Xg03:\S;Y!sT-Z!sT,;Mp,1S!sU,[Q1c!s>%!s+$I!#Bi+;\!vd,4W!vd&]O1!va44WQ!/_~$!s^&^O2Q5D!va/_Q!v\&!sG%`!#;:%!s4%aQ1mQ:hQ1sQ5D!s:$!uq,bQ!vZ&!sQ%cQ1s!tZ&!~L%!s4$5D!vW%!%\P$!sd-dQ!vR&!sd%eQ;]!u|'^!vR0fQ!vM&!sO%g!sO,5D!vM1hQ;^!s>%Q2>f5Q5Pg03;BS;ig03;hS;j!uO'O2Q;aeO1S;kQ!$Mw%sf0!sA&S;lf=Q5PQ;iQ!sY%!yO%Q:`eS;mO1S;n!#4}+8O2S;oQ1sf8!x?&pO2S;q!$Bp-!#60+2TQ5Sg03<IS;rg03=5S;sQ2>g03=^S;t!x>$EO2S;uQ!s?'>GS;v!s1%?0!s-&Q!%Y3&;wQ!s\%2!tE$xO3S;y!sa%!s?'!%\f&S;zg03?oS;{!sl%@X!yU%O2S;|!sT'lO2O3S;}!#T0$g03AAS;~O2!#?P&O3S<0!#?UHYO4f3Q;:O4f1!#?$,<1!#hTv!#>y-51O2S<!#_?&S<3Q7!s-$4!#<zC!s=8g03AmS<5!tcU;?!$;}/O6S<6!#=hH;=Q87!#=h$g03BQS<7!sw&7KO3S<8Q<2O3S<9!#at'S<:!#@7Zj!#c7A^!t`&7VO3!#hX/S<;!#c|K!$-H0:6O2!ss&!$2M&S<<O8S<=!$HQO!#@-@mQ;Ef3O2S<>Q;Kg03C4S<!%1#%S<@!#3N$f3!#9e'f2O2S<Af4O2S<B!#3`&Q1mf6!~M$^f3!$i}%!/k;%!s:&!#Vf+<C!t+'D!#@[-!#@RC2}Q1sf;!#3I$<Ef;p,1Sf<f2fAp+03jO8S<F!uz$!#bj%i2Y2H!#=v$Yi2Z2H!vF%Zi2[2r!s>%[i2\2q!s2%\i2]2H!sb%]i2^2H!#?8$^i2_2H!v|%_!sh'`2H!#>0$`!s+$0i2a1q!s1$ai2b2H!#>_$bi2c2H!#>}$ci2d2H!#?C$d!tc'e1H!s1$e!#dX%!#Ct%Q7zQ:3Q6jO2S<!$M,+nQ1^Q<G!vj,O2eg03CQS<HQ:3Q:7O2eQ2Np-0g03DVS<I!#\&&8O3S<Jg03E3S<K!#\N,g03F7S<L!sO0MO4Q!sy%<MO2!%7V,101eQ:!#nR$:=Q:RQ!$h6/!$_p,!s9$::!xc+NO!$gZ%!#{\%<N!#{\;Z!#jQo!#zkK!}42:!}44!#joH!tw&9V!{a&1!u|,!{O4<!#z]/!un2O4!$bE1<O!y:7iO2S<P!#>y%!y:'P!tC,O2e!x:&:;!y5+Q!y0,<O3S<QQ!y'0Q!x~,!sE$R!x~,R!x~6=!x~%@Q:Q!#bH+4qO2S<SQ1nQ4b!xs&T!x:cZ!#OST9[!$=p&pO2O3S<U!#sTP<V!x@'!#{h'^Q9^!su%!xA6S<W!#{f0^!{5q`!{5O!us,a!{5ZS<X!uv'b!yt&9^!su$!{9:S<Yf0Q!#zr,!uv2O4S<Z!{/7uO2S<[!vv&!{/'[!t9,!{/->!{/7?O3S<\!{/<!sE$]!{/,]!{/6@!{/%CQ:P!#jQ,!+;K$p!#9o%^!%-c$<_O2S<`!tv'^!#;#-aQ:UQ:VQ:XQ:ZQ:[Q:\Q:^Q:aQ:dQ:eQ:gQ:iQ:jQ:kQ:lQ:mQ:pQ:qQ:rQ:sQ:tQ:uQ:vQ:wQ:nQ:oQ:xQ:yQ:zQ:{Q:|Q:}Q:~Q;0Q;1Q;2Q;3Q;4Q;5Q!#^o$!tw+!wu%oQ5pO2S<c!#^r+<^!#VE1<dQ;7Q!#^x&!#H\0!#^~N4Q;9O4S<ef4!#FK+f!sX7!#_N$4O2S<f!sS0!s21!#_E'!s=-O4O4!#_?}!#8T$J!|B$nO2S<gQ8UO3S<h!#^>2;@O8S<i!#E$Ck!#EJY!t|F<!$U&'<j!%0y:7O6S<k!#_K_!t#98O6S<lO7S<m!v2,CO8!s$%!#EuLi2f4__x4!s4$f!#F'/B012@!zT91!#^W,tO2S<nO2Q!#_;'7q!#Q5+5O2S<of7O2S<pQ1mQ<of9O2S<q!sk,4!~3&!$g{4!#EvBf!#E|-!s+$@!#_V%AQ3!%dO+p!#_b'<^f2p+03Sp+03[p+03oO;!#5w,D!s+$E!s+$!#FM$G!s+$!#DW$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wi2g!#]9&!#Fq$g!s+$XQ;I!#3U+sQ!#\m&!s:$!#\l&<^O2Q5C!sN,t!#Y0,<uQ;O!sA,v!#\e/<t!#\e$<t!#\e0<wQ;R!s[,xQ!#\T-!s[%n!s[$!#X{-<yQ;V!s[,z!#[x+<!#Xz/<{Q;Y!sN,|!sN-tQ5p!sN,}Q<^!s=&2>Q;\Q;_Q;`Q;bQ;cQ;dQ;eQ;fQ;gQ!#YJ0Q;kQ;lQ;nQ!#X-:!#Uq9!#Uk+!#Ud%!sC/;;!#mw-!s2/!#5bD!#U%ZQ!#T6J<hQ87Q!#Sm/~!#Sm~Q<gQ8@!#Sm2=0!#59,<<!#43R!#3}/!wx3>Q!#Rg&Q<nQ!#RT;?!#RT+!#RB&!#3GE!#kk,;Q<Ef!$5u+!#R:+V!#ki&!s+$=!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!sJ-!#Q_%!s+$a!s+$b!s+$c!s+$d!sz-!#QC9yO2S=1!#QC0=1!#QC/!#B~&A!#B~6BO3S=2!#B~;!sE$3!#B~'=3!#B~5C!#B~$GQ:OQ8~Q<c!tU&!$Md':D!#Bc&=4!$;qbO!#K2N!$wJ'!#G|I=5!tg&!%RT&!#P9$1t!#Js9=6!$>Y4F!#Jwpi!#S-XD!#JwZ=7!#Jw&k!|R&!x--!uy78!$>|4F!#Jz3=9!zz7sO2S=:!v}&!zz':!t=,!zz-E!zz7FO3S=;!zz<!sE$<!zz,<!zz6G!zz%JQ:N!#Jz3q!#:,$==!#?m$=>O2S=?!tv'=!#Jz,=@!#Jz&W!s],A!st&5q!$%Q-==!#I]1=B!#KX~!#KX9!#Jw,Q!#Jq;!$%a~!#eq'8fO3S=C!#I=7=D!s6,D!#e2k!~6'2!$pH$!#Ev,!#}OZ==fE!#Dk'o!#8d/!#Df~!#Df9!s+$!#DZ-!zO'E!#DZ,q!#DZ+==!#DZ%!sN'F!#DZ,=GQ;O!sA,H!#DZ/=F!#DZ$=F!#DZ0=IQ;R!s[,J!#DZ/!s[%n!s[$!#DZ-=KQ;V!s[,L!#D2+==!#DZ-=MQ;Y!sN,N!sN-FQ5q!sN,OQ==!s=&!#DZ{!#rqD!#Co~!|^$=C!#Co2=P!#BQ+=!#BOx1^f3!%#8$=Q!#BY-!#mSNQ!#m-0!s+$!#Au~!#Au7~O2S=R!#Au1R!#Au7H!#9y6IO3S=S!#9y;!sE$T!#9y+T!#9y5J!#9y$M!$V|%!#9y/r!{L&U!#9y%VO2S=W!tv'U!#9y-X!#]u~!#]uC!tw'!$@v'r!#;;/U!#;;2Z!#9y~!#9yRoO3S=[!#9y8\!#9y~2!$|O$!#9yfU!#Wf,!#9y~!#9yX!y5']!#9y,r!#9y,U!#9y%!sN'^!#9y-_Q;O!sA,`!#9y0^!#9y%^!#9y1aQ;R!s[,b!#9y0^!#9y%^!#9y1cQ;V!s[,d!#9Q,U!#9y/eQ;Y!sN,f!sN-^Q5r!sN,gQ=U!s=&!#9y~!#9y~!#9yG[!#9y1!#9v~!#9v,RO2S=h!#9v~!#9v~Q:3Q72O2S=i!#9v1i!#9v7K!#9v6LO3S=j!#9v;!sE$k!#9v+k!#9v5Me!$fX,!s$%g03FTS=l!s{/!$dG$!s~$O2S=mQ:8Q2TQ=mQ:<!s/'?!s/'B!s/'F!s/'I!s/'LQ2WQ=mO1S=nO!%//,O3S=oO4S=peQ=pQ6CQ5jQ5jQ9>Q2>O2S=qQ5!tH$rQ=rQ5jQ!s7$p-0f0!sM+p-0f1g03G]S=s!&;8%5mQ1=Q5N!%68+!$d7$M!$d7,f1O2f0O2O1f2O4O2i2h1yi2i1si2j1kn200112h00012112i12ji2k1ai2l1n!sD&k!sD'h12l!{$$kS=tQ5m!tw%Q5m!tr%!$e2$O4!%7X+S=u!v;$r!sS7iQ1oO4Q4JO4S=v!sN=uQ4p!sN+w!sN=y!tK4x!sS=sQ1tO4Q4FO4S=y!sN=~!s{4z!uH?4N!tx+{!sN<72!s{4|!s{@R!tx+}!yy$rO1S=~O3S>0O3S>1O3S>2O3S>3O3S>4O3S>5O3S>6O3S>7g03HbS>8!yL&1kQ1^Q1TQ1_Q1TQ32!&qn,>!$[%%>:!$Ht$!s@-;Q1k!&5;'3D!u3+1S><g03ImS>=!&o1%><O2S>!%_[&!#A/2!%E/2!#@^@`Q7IQ5!%erDn!&qC/!u&$!%Qb1>?Q;JQ;NQ;PQ;QQ;SQ;UQ;WQ;XQ;ZQ!$Hg3Q!v&+@!#=p+>9!#=p+>:!#=p$!sN+A!#=p,>BQ;O!sA,C!#=p/>A!#=p$>A!#=p0>DQ;R!s[,E!#=p/!s[%n!s[$!#=p->FQ;V!s[,G!#=H+>:!#=p->HQ;Y!sN,I!sN-AQ>9!sN,JQ>:!s=&!#=pZfEQ;mO1S>!/26+f@!uj$f@!ui&S>L!$Gu9!s%%TQ5SQ;r!$Fu/4FO2S>M!s:'!$Gu%Q;x!s/'v!s+$wQ;zO3S>NQ!$Fq&O3Q;~O2S>O!$Fq+!$#EE5!s65EQ2>f5O2S>PO4S>QO4!&4s-f!#pq85!$$5$>R!sx+!sF3<fO4S>Sf5!$Gz,>T!$#`G!#o?8<k!#e'AJQ2>Q3=O2S>UQ5_Q!$^m'S>V!#}RE!#B4`!%2:%!$%1,1MO2S>W!$Ee$5`O3S>X!$GT'Q!$GO+!sS%2!#4D'YO3S>ZQ>U!&1{'O8S>[!#rmY!#MqF!tP%NO2S>\!vQ+]Q<lO7S>^!vW~Q2>Q>W!v3-8Q>\O3S>_!up-!$6k+!uYW;BQ7IQ!$bD'!#k^F;B!wu$!#Q+,B!xG'!xS$>YQ7K!xB&!wj,7S>a!$'?T!s+$fi2m4__x5!s4$m!#G}>!#QI%mf5Q1sf!$xV$O2!#H9,T!$&i$!$Iu$!#9,&!#80'f3O2S>bf6!#7~+!$'T%8!sl-f6!sW,4O2S>cf7!sW11nQ<rQ<r!#G+'<r!t<1<r!#=$$f5!$e,$!sB'!s$%!#Im1!#IyB!$+N$m!#SZ11sfC!#8H%d!#77%<O2S>ef<fCp,1Sf=fDf3fBf2fI!$+M/!#J\/i2n3H1!#<F$ni2o2r!$J>$oi2p2q!s2%pi2q3H1!#p6$qi2r3H1!$Jp$ri2s3H1!sM%s!sk't2H!$cl$!'0H$!#Kbr:Q!#GVCH!%+g->f!&5q8O2S>geQ!s&'6CQ=rQ=tQ=vQ>6!$Jt0!t?7!&kS'O!$Ju&!#Bo&!s\$!&NO$Q4JQ8<g03KHS>h!#B+%8!wo$i!#B+m!$B?$WO2S>j!#B7M4W!#B24k!te'!%^'V!&<BC!#xH&>jO3S>lQ7I!%]KS7w!}'%!$aA%!%]>E!$L31>m!yW?>f!$L?$>nQ!&/G,O2S>oeQ!s&'!yB,wQ>5!xg+Q3bQ3_!&-p%!xe$LbQ>iQ!vsa!#<gFKQ7hO3S>pQ7IQ!$J~'!wSG<U!wS$!#8=+>pQ!&Gh,!%b$KQ1Tf0!&HO$>q!#5T%0Q1Y!&+Q%S>!#6++>r!%,p%^Q>q!&Ea%!x0/2sp!%bI3>s!w{C!&,c1O2S>teQ!s&'!wx,xQ>4!wx,!#i2$!&;A+bO2S>u!#i8$>v!#Mn0@!#MT-w!sR&xQ>u!#Mn0yQ<_!#Mn'><g03N<S>zQ>>Q>?Q;I!t<3{!#KT+!s@,!#KZ'u!#KZ$!sZ2|!#K`-}Q;O!sG3~!#Kf0|!#Kf%|!#Kf0?0Q;R!sa2?1!#Kl0|!#Kl%|!#Kl0?2Q;V!sa33!#KJ,u!#Kr-?4Q;Y!sT35!sT-|!sC+!sZ,6Q>u!sC'>Q<sQ<uQ<vQ<wQ<xQ<yQ<zQ<{Q<|Q!$;q2IQ!we'?7!#OQ,w!vu-x!#OQ%!sN'8!vo-?9Q;O!sA,:!vi0?8!vi%?8!vi2;Q;R!s[,<!vc0!s[%n!s[$!vc0=Q;V!s[,>!v/-x!v]0?Q;Y!sN,@!sN,?8Q>w!sN,AQ>x!s=&!#fC[>KQ>LfM!#OW$?B!#OW+!'Mm$fH!uo&S?C!#OW?!#O],>O!#Of9IO2S?D!s:1HO2S?E!s:1GO2S?F!#O|3uO3S?GQ;}O3S?H!#P#,!#O|+!#O~G7!s64>PO4S?IO4!&]~'!sR=!#PR$7O2S?J!#br$!#PE9!sa;6O2S?KO4O4S?L!%1J+!s+$<ff7!#QF,!s2-!#P[]!$Mf99O6S?M!#PvF4{O2S?N!#Pv0?O!#Pv~!#Pv:\O2S?P!$Bn$5`O3S?Q!#Pv<!%2m%2S?RO3S?SQ?NO3S?T!#N/+?U!#Py~!tS&3<!tS%!&5m'?!&5mA?V!w12XO7S?Y!w4~!w4$!vb$?P!$V~$?Z!vv,>ZQ?VO3S?!%`L+S?\!vX}>!#@a&S?]!z|;:O6S?^!zA~!zA%?P!#T`0!v9$!#T`,?!#T`f!w+&Y!%84$?a!#CWM?a!#Tn@?R!#Tn8?b!#Tn&!#TrV!#Tj$i2u4__x6!s4$ui2v4__x!sZ%v!#U-D!#U4'7Q1sf6!#9]%!#U425!&R~$?c!#Sy0>cf8O2S?d!#TW11!$Yn$?eQ1sf7!#</%f!s}0^f7!%J%$!#UM'5O2S?gf9!#UM0;!#Si$?h!#V%+!#gd+!#7k$if:!#V%31^f6!#E#$?j!t;&!s3$k!#G7'?k!uB1!sN$Q1Tf8!%<0$!#V=K!#VINu!s+$v!#VU4K!vC&l!v]&=O2S?mf=fDfK!$P$+>fEfLf4fCf3fJf2fQO?!#I%-!s+$!#z@-ni2w3H1!yc%wi2x2r!#VB$xi2y2q!s2%yi2z3H1!sj%zi2{3H1!$[V${i2|3H1!zD%|!sk'}3H1!${K$}!s+$o!s+$!&v}$!${R$!%:A$!#WA%!s+$!#W;~!#W;9>f!&Df8O2S?neQ!s&'!#Kj+yQ>3!#Kj+!#G]'3?!&DE%8^g03OW!#VN&^O2S?o!#VNr2!|^$p!#VNM28!#VN3?q!#RY^!&JLB!#5-$8VQ?p!$Oh%!&JWQ8!$7\$^Q8X!u4$!&JK>O:S?r!xUCsO2!&C0-O2S?seQ!s&'!xP,zQ>2!#Q<,kQ>;Q=>!#PE,Q>=!#P@&!#u:K=EQ=GQ=HQ=IQ=JQ=KQ=LQ=MQ=NQ!$DP1>@Q>BQ>CQ>DQ>EQ>FQ>GQ>HQ>IQ!#s5f!#Jb$Q?BQ!#JBG!#JH+g03Q1S?t!#I`3t!t6$fO2S?uO3!sE&!#J0'>MQ>N!#Iu&!#K%'}!#Jb/6RO2S?v!sX,!sj&G!#s{,{!s/$|!#su$?w!$'u+Q;~O2O2!#L49JO2S?!#tb&!#L='!#L2+!u<'>MO3S?y!#Kv%z!#Kv9S?{!#KyE9!s64?KO4S?|O4S?}!#K|3!sU34!#KA%!~B$~!#K|?!t86JO4O4S@0!#Kr1!sH,>PO4!s_6!tB%9O2S@1O4S@2!tG%S@3!$A1Y!%=FV>j!%=F2@4!#G6I!#vb$<O2S@5!#K'2>j!#IV&fO2S@6O3Q>\!#ts-@!$uWZ!#Fn9;O6S@8Q?OO7S@9!#N7~!#N71@5!#w|,@:Q87Q!#MX-@;!tZC!#L#~!#L#,@5!$Yh$@<!tq$!#Kq,@=!wQZ!#KD<<O6S@>!#KD~\!uJ'7Q!#K6-@?!tAC!{tA\!{t0S@@!su+!#J0&S@A!#J7b!#J/$!#J#$i2~4__x8!s4$~i304__x9pB0130!#JCJ!s%%;]Q!%Co'@B!#Ha%4!#Ha%4Wf9O2f5!#`g,@CQ1mf:Q;pO2S@D!#Jx26!#y-1S@EQ1^Q?gf:O2S@F!sn,G!#J{+9O2S@HQ1sf!$0W%@IO2S@J!#J~/8Q4N!#IQ%if;O2S@K!#Km4!t3$Lf?!#z%-:!#J~+7O2S@Mf<!#J~-!sJ$;Q1oO3S@N!#K6+8!#K%$@OQ1^f9!s3&P!#K6'@P!#K60!sN$Q1Tf:f8!#K64S@Q!#K#4S@R!#KHo~pB1!xn$!#KT/?lQ?mf7!#KB$f6p,1S!#K?%<!#KA-p+01NOCS@S!#C6-!s+$!#KI/!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!sJ-!#Jr~!#Jrg~!#Jr8@TeQ!s&'!#EH+{Q>1!#zA2!&[a%8<Q>h!#tWd!&_|B!#H|%g!#sw+!#xIQ8j!#H|&i!#xJJS@U!vd<>n!&[V-O2S@VeQ!s&'!vW,|Q>0!#Hy3V!#Hyb]Q=_Q=`Q=aQ=bQ=cQ=dQ=eQ=fQ!$SP1!#Hy~!#HyY!#Ew,!#C@D!#A,D!#@KD!#?9~!#?9SoO3S@W!#?91!sk+!#;rp!#;j$!#;bV@CQ@DQ@GQ!#:%4RO2Q!#9w,!#7p~!#7p$Q!#7?~!#7?~!#7?Y!&c27O2S@XeQ!s&'!#3f+}Q=~!#7?4r!#[-$Q>hQ?oQ!#Y=aq!#7?Gp!#Y='!#7?Ss!#7?&r!#Y=$!#7?FY!#7??R!#Y:-@ZeQ!s&'8u!vW%!&dF6g03Q]S@[!s}&>f!$SK%=uQ>7O3S@\O3S@]eQ@]Q5PQ5T!$S@$@^Q@\O2S@_Q1HQ@^g03RcS@`Q1}g03SjS@a!x6$!s%j6!tB$bO1S@cO1!s$OS@dQ5cQ2TQ2NQ2Z!s/3!sA>!s/0WQ2N!&_4'@e!#X3&S@!vN$1?Q9!y>$wQ9>!'HU,@g!sD6sO2S@h!s?6vO2S@i!s?/!sf1!s4_W!s4'O1S@j!#ZD+!u?,kg03U=S@lQ2FQ9@Q9|Q3EQ2>Q6HO2Q=oO5S@mO7S@nQ!y&%odQ@og03VIS@pp,2fxQ1}Q@aQ@dQ@fQ@k!sl&=op+05JQ6HQ6I!$>a$Q2!+[g%5HQ2Hg03WTS@qQ6kQ2IO1S@rQ2T!v1$Q!#>o$!s4,!$Y#'@s!s<'u!sE,4EO1S@t!s7-FO1S@!sH/GO1S@v!s7-HO1S@w!s7-!tP$x!s7-JO1S@y!s7,5fO1S@z!s7'kQ1aO1S@{!s7-o!u',!s41!tH-6V!uP/6W!s40X!s40Y!s40Z!s4+9;!s=-\!sK0]!s40^!s40_!s40`!s40a!s40b!s4,i!s=-d!sK0e!s40f!s40gO1Q2W!z8%3!s$GS@|O3S@}!sF=~Q2Wg03X]SA0O1Q@b!t=$vQ!&MO'!&M>'!&M,'9!ws%!&M6,2lQ1KQ12Q9!2RS$A1!&ji%!sJ/!#F,%!sB8p!s=84E!s=9F!s=9G!s=9H!s=9I!s=9J!s=85f!s=86R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9!xQ:g!s=%!&UF+!s$[SA2!s1'Q2TQ:4Q:7!s/';!s/'>!s/'A!s/'E!s/'H!s/'KQ2WQ:4!~b3SA3Q2W!$s>%:4O2O1SA4!sR'Q!$sY$=rQ9>O2SA5Q5m!s4%Q=}!'xI+Q2TQ!sB0|!sB>{!sB>z!sB>y!sB>x!sB>wQ6v!s=6vQ6s!s=6u!sp/WQA5!vO,SA6!s,%7!s,%8O3O9SA9Q8|!#D?&PQ5jg03YcSA:Q5T!&~I$2SA;Q5mQ!s9,Q!s[$O4SA<O2Q1HQA;g03ZlSA=!#=V+5c!#=Y%@mQ!'#<&8QA<O3dQ5dg03[mSA>Q16f0O1Q16f1O1Q1!&{X$6f2O1f1f0!'d&+3\KSA?f3f2O2Q!s/$!'c}$A@!#_}-QA?!07l$!s/%0O2!sh%16f3O1!sA$!#b,&AAQA@!sB&4O1!t$$!sB&g03]5!2tw%3f0n20!$zp&12!s-%0i312b2pB0131i322b1!s2$!$VS$lSABQ!uR4AApB1131!s+$!#Ht$lSACf0Q1<Q2GQ1RQ2FO1SAD!$#H%2F!v|%!uM$!sK%!uO$Q1<QADO2O3d!+`~%eSAEf6f5f4f3f2Q83Q@^Q@\!s+$!#He&!$YZ$K!$YZ-AFf0O3i331l!u4$3f1Q@nf0O6ON!+7F-g03]YSAGQAFg03^^SAHQA9O1SAI!wi%mQ!2bu&Q!2bp$3_bSAJg03`jQ9@g03b2O2SAKQAI!#wx$ZO3SALQ!+6x1Mf!z,$MO3SAN!#Rf,0!tS%c5SAO!$~p%IQAFQA9O4!+93:!0M<%5!0L}$SAP!+93,!'&K$!uD$d9SAQ!uD&RO2O1g03e;SASQA!vO$Ig03fBSAT!sJ&UO3!+9j%!$26&!+8^$!+:n/A!w5'L!w50VQ!vO0!uv5N!uv%WO3SAX!uv2Q!uq+JQAV!uq@L!uq&J!uq&Y!uq5VQ!ud%QASQAV!s|&!uR9!+=@FM!t@&K!t@&Z!+=@3K!+=@&A[!~D'!+=@&1aO1SA\O3SA]!+=$8O!v6%^!}W'!v3%SA_!wH/f0!wD3N!wD0`!wDC!-Kx%SAa!wA<LQA`!wA@!-O#%5!-Nh$SAb!wA5`!wA/`!s|&!wA3!u>0O!u>0cQAIf1!u>51I!#5k$SAd!uG&!+/F$AeO3SAf!uJ<MQAc!uJ@!0SW%5!0S@$SAg!uJ+!'4t&Ac!uJ/c!s|&!uJ1!y]GQ!t8&O!t8&h!y]4O!y]+i!u;$!yG:S!+HL5Aj!yD2!v~+Q!&nb-AIf3!v{86!vl%k!t1&!-E:%SAl!vx<P!t-&R!x-0m!w3@!-HT%5!-H=$SAn!uy+4!w3'm!w3/m!sS%!w33!u557!u5%o!u5&U!s5%pO3SAq!u8<Q!u8&S!u80r!u8@!0V_%5!0VH$SAs!u8+5!u8'r!u8/r!sS%!u80!yCGU!t6&S!t6&t!yC4S!yC+u!yC?W!v%%v!yF3w!yF,SAx!yI$!vr29!s`%yQAvO3SAz!vf<T!vf&V!vf0{!vf@!-B$%5!-Ai$SA|!uV+8!vf'{!vf/{!sS%!vf1!tS/U!tS&W!tS0}!tS@!0X]%5!0XF$SA~!tS+9!tS'}!tS/!t7&!tS-!x9GY!t4&W!sZ$!x64W!x6'B0!x6?[!~S6B1!~S3!v+'W!v+&Y!~[0!v%>!-:h%5!-:Q$SB2!tv+<Q!'CS-Z!v}/B3!v<-B3!sf%!v<0!t;9!1:@%5!1:%$SB4!t;+=Q1R!#]z$B5!sH,O4SB6f!#nl$2SB7!s~0!sd3!ty+[!ty08Q@r!ty+8!t&&WQA!+S1%!t~@!+w&%5!+w&1>Q!ts%!+w&&SB!056%ef0O1QB6QABQ!#G&'JQB5!#Fz&I!#Fz2J!#Fz'B5!#Fz0B:!}H'J!sP$IQ!3:q%<!sm$dO3QB5O3SB;Q83Q1=QB5!yN$!u@9!-5,%5!-4n$SB<!uC+@f0!s?,O4i341bpB0134f1Q2Jf0O6SB!s~<]!s~&[!v@1?!{J&[!v@+>g03gESB?!|ED!1=>%5!1=>8!s=&O4SB@!|E?!1;i5SBA!|E,f@Q8~!yf1!v2-!t:&!v3'SB!$hI$!#5x&@Q2LO2SBCQA\O3SBD!tR01IfBf1O2SBE!t[&!-705SBF!}p$8~QBDQBFg03g_SBG!x8$C!{60^!{6-g03h=SBHQ@~!tR$!{@%\f<Q2LO1SBIQ5PQ1=QA\O2SBJO6QBD!y6&A\!tk$HQ1=f0!u/$!xU%QBJQ1IfA!uJ&K!x`%Li351ApB2135!uT%f:f1g03iASBMf1Q2YQ2YQ5df0O5O2i362Hr!sw$!$Yh$0SBN!$B0$i373Hms!sq$!$SG$ei384__rc!s:$8!s\$7i394Hinv!s4$9f1f0O2n211100001012!#Qc%!t+$ei3:3Hf!t?%:!sSE;2HR!sR$;!sRC!y4&!sL&0!sL-122000i3<1e!u-$<i3=5Hacc!uQ%=i3>4Hac!uK%>i3?4Hsok!s4$?i3@3Hfb!s3$@i3A3Hv!s3%Ai3B5Hpin!sk%Bi3C4Hsc1!s4$Ci3D4Hsc0!s4$Di3E3C48!s3$E!#9w/!+a^<Q5c!+a_=!+a30ei3F2Hw!vF$F!+9e$eQ6AO1g03jLSBO!+a4,!%|L/!&@d;Z!&_n/BP!%Y$C!$GiU7K!$Gi2BQ!$B0Y!t6AfQ7!'Io'!+H{$KO2!%$--Q7]O7SBR!tLZ!+7HR0Q1fO1!+J>+BSO7SBT!tL,!$iXX5_!+=9-!t_E!'t?'SBUO7SBV!$--Q<!y\,!$?&$0Q1oO3!$B++BWQ!&w|$3O2SBXQ1mQ;EQ1sf2Q!3J-$Q!$zz%of3O2Q1sf3!,GR%SB!'3&+!s+/!$,Y0<f0Q3^!&wq%!{G$@O1!%fT$8p+057O!u1%!$#U&2!&op+5Cg03k`SBZQ1t!|+,!%\2%!u>$O1!'e0&!'eJ,Fp+05BQ!+i1Y!sL%!t;$?O!+iA3O3Q6IO3!#A7+[O3SB\Q!+f<&!'c_,!'cq'!'d''!+d=4!'da'!'ds&!+c+4!'eQ5!+b;@QQ@bO1SB]O4SB^!sH'mQ5cQ6nQB]!+b],B_!#e='3SB`O3SBaO3SBbO3SBcO3SBdO3SBeO3SBfO3SBgO3SBhO3SBiO3SBjO3SBkO3SBlO3SBmO3SBnQ!+KiGQ!+Kd-!wpd@!wpFo!+Lf9!+9B7Bo!+LW/BpO!'lO8B[!+LQ/B\Q6oQBm!+LQ/B[!$&z,BqQBqO3eSBr!sn3oO4eSBs!sq-tQBlQ!+BPKBo!%:/$B!&EF%!+;r>Bo!$+@$Bu!+;u;B[!+BP/B\Q6wQBkQ!+=OKBo!+=OIBo!+=O@B[!+=O/B\Q6zQBjQ!+1EKBo!+1E>!xK@z!xK4iQ!wj0{QBhQ!+'bHBu!+'b4!tK@{!tK1}QBgQ!yN5}!sL070QBfQ!+$,KBo!+$,>!tl?!+$,-!v9&e!v9071QBdQ!'}HHBt!'}H4!tK@1!tK4c!tK13QBbQ!'ynKBo!'yn>!tX@3!tX4a!tX0B^QB`!'yn5!#9Y'!s0+f@!+':&!#9u+!+7l'!#<&'!+L/288Q89f0!sH&AO1!$<o0Q5C!sv-!+6P'!s8-!$?WH!#BL8!#AHD7LQ!#@I$v!#@EB!u]$!''E+1{O2SBwO!+R30!#?a%x!#?U-!us/p+058O!+Q~6!zDJ!'}r2!#4[5B]!#4[@B^!y%0!#<T+f1!#@l+!#8g$B]O2QBqO3O1!sl4_O4eQ!'~[$B\!'~[D!'{V+!se$!'|M'BnO3O4SByeQByQ!'~Q3Bo!'~Q'B_!s/'^Q!'|Y%Bz!'|Y2BoQBzO4SB{eQB{Q!'z@@!#=ocA!#=oE|!'{B>B|!'{B>B|Q!'{74B}eQB}eQ9=QB|!u?%9@O3SB~eQB~Q8~Q!'vo$!'vN$!'v'$9!&uF$!%{Q'!u3$BO1O2SC0Q1s!s8,Q1KQ9BO1SC!sC$2O2SC!tK%SC4O2SC5O2SC6O2Q!'r/'C6Q!'j9'C5Q!'eo'C4Q9mQ8~Q!sg$!s/$0QC2!~-&!&zK&!tK+DO1!|c$!s5,p+05;O!'f3~!'f3+BS!'j0VC1!'j0Q!u0&1mf1Q!#3C$sf1!sm$!#Kg3<!'n[$!wu+D!$dT$!v;>O4!&#;/!xa0!'fj-!{]dB!{]EC7!'gl$C!%K,%C8!'gC9C7!'gl$C9!sO&9!sO>qO2SC:!sO&:!'gl9C7!'gl$C;!sO&;!sx=@bO2SC<!sO&<!x?%!'h=-O2SC=eQC=eQ9uQC7Q!$8f$!$AMO@bQC1O4SC>!$95/SC?O2SC@eQC@Q9~Q!'gG-!widC!wiD!'hI$CAeQCAQ8~Q!'hD6!tUdD!y@FBQ:8O4SC!'fh2CBQ:<O4SCD!s?6?O4SCE!s?6BO4SCF!s?6FO4SCG!s?6IO4SCH!s?6!tl$I!#5S%JO2SCKO2SCLO2SCMO2SCNO2!vX$SQ:T!&CPT!&C8$!&CV:!&CP4]Q!+jO&CO!'[@+5?O2Q8m!#X4-SCP!'[8/5?!'[83CQ!'[8/8!uY$!$_f+!sI$S!&Dk<fQ!#XD-Z!#9?$T!sm&!'h~&CTO2QC!&_{&5C!sZ0!0:;$CV!sZ&WO2SCX!u;1Y!&|9h2!%zb$CZ!&|97!%,^,!s6$;9!sM/SC[O4O4SC\!#9PB!'YoD!#cfW!%'O$7O2SC]!#cq2C!%wzD!&{wZ;>Q<kO7SC_!#d|v!%Ly$C]!#ar&C`Q<l!&I;-!&{A'SCa!$i4Y!&{>Jf3O2SCb!&IC'SCc!#G$$f2!#bi1Cd!#93%!,,R$4!,,R&Ce!%F[$!$|,&6O2SCf!$z_$mQ<!$|>$Cg!#=b&^f!0Df$O!%F~;SCh!#c49!&{n;SCi!#B%-]!#B%&!'\[2!sD,cf@fOp+03Up+041p+05TO<!#?4,!&KH~!&KH?i3!']\&9!#oU$Gi3!']\&99!s8$!tR%X!&5LP!#4+-K!#e~'SCj!#Lc+8I!xb$SCkO1SCl!s<&!s_/L!#4e$!,eH$6!sW$_QCm!&C}%Q5C!s3,!$G}'CnQ;O!s>'SCoQ8!#?m,!#5m1M!t-%p!sR&!+&8%Cq!sz&!sx'rQ;RQ!sL+!+Q`$!u2$2SC!#PP$!s7$!t'2N!t'%u!s]&vO2Q1nQCvQ!%fJ/CwQ;VQ!sL+xQCk!#U;&_!su0O!su%y!#if+!sh'zQ;YQ!s?&SC{!sh,!t_2!0Wr$C|!sh%C|!sh,}!vv$!s?%SC~!sb6Q!x1,D!~6$!$ylQ!'Y+1!x/&8meO1SD1Q1mQ!'Xw&!sA%SD2!$zA%!$z;,!&81G!%Av4?FO3SD3!%C7,}O3SD4O!%A}4SD5!#;&G;9O4f5Q>T!#:z5!&7B&>Q!&7,/D6O4SD7O4SD8!&73Z3!#8v$D!$|$C!&3G~\!vd$=Q87Q!&39-D:!#=%v<2!#<v2D!$~SC!#=@E!%==9MQ<;O7SD<!sgZC`Q?^O7SD!%>g+<<O8SD>!#<O%D?!$~ac!#<Y/i3I4__p4pB013!|4@1mQC!%]8$D@Q<p!%8z+5Q1^Q>!%8w$DAO!%8s06!#=+1DB!s\,!s?1CQ1mf<Q1n!%]B$31O2SDD!'X['mQ?ef>!#5Y$!sG$!&Tm'!sg'E!#=15DF!s;5!#==?m!#=C4pB113ISDG!#=I-^!#=I%SDHQ2}Q>dQ1sf<!#56%IfCf<p,1S!sS,fDf3f2fIfOfPp+042p+05UO@SD!#='$!%$q@!%$A~!%$A@!&YG3CB!'YS$DKQ!&YG/DK!&YG3CB!'YN-Q<J!&Y9-CBQ!'X{&!s1%!&Y'3C!'-r$CDQCNQ!'Tp4CB!#tN$DLQ!'Tp/DL!'Tp3CB!'Tp0Q!tW3R!tW,!'TT5CD!tW%EQCMQ!'N@4CB!'N@$DM!'N@0DM!'N@3CB!'N@0\!tW3]!tW,!'M|5CE!tW%FQCLQ8~Q<`Q!'MH~!'MH%COQCPQCQQ!#Pp=CUQCYQ<bQ!'M#3!%359!#Ou=CZf6!#O`5!s+/>P!sI0!s21!#<_63Q?K!sO1O4SDNO!'>BDi!#:3Y@@O6SDO!#9a{7i!&I`$DP!sgZ<jQ?MO7SDQ!#Q'\!#:J$R!#;3\@8!#PV7!%:ei!#Pc0!#;$C2!&s<,4!'M2$DS!&s?,SDTQ!#:^'3!#:^2U!#P}/5!#P}&DVf9!#:^$;of;!s0+=!#:r'?!#37%oQ?kO!%psJ!#:eHu!#:k<Wf0QDH!'N++!#H|1^O1O2SDX!#:o%!&5Y+!#QS2^O1Q<^f2!#:v%3Vp+03^!#;$,A!wz$!#QZ~!#QZEpB213!t:$3Hi3!+/f%20!$BJ$!t@%X!&7OMCjQCnQCoQCrQCsQCwQCxQCzQC{QC}Q!#Lm$!#LSWQD1Q!#K~L!#K1:Y!#Jw2!s+/;9!#Js0Z!s5/f5Q!#K+$[!#5pD!#Jb~!#JbI!'MV$!#Jb/!&+:C!#It~MQ=0O7SD]!sg+!#I-&!#I'p!#4yD!#Hq0!#]\%tO2Q!#Ho,DBQ!#HC3?O2SD^!#HC&!#Gy6!#Gvl_!#41%;Q>dQ!#GZ$!&BH,!#G_93^!#G_%!vX$!#G\~!#G\syO2SD`!#G\1`!#G\7!'Ol,!'O^0CBQ!'OP&!s1%!#DR4F!#DR$GQCKQ!'II4CB!$<X$Da!'II0Da!'II3CB!'II/!'I;0CBQ!'I,&!s1%!tW5!'I,$CHQCJQ8~Q=?Q!'HQ'=AQ!'Gy~!#F1G!#o{1[!#;8$!'vn$!vQ&Db!#ox=]!sW%c!#;i%d!#=R0!#orN!#nlD!'H3,!#k$~!u^%=Q!'5C-!#iSUDe!#?C+^!#>o6==fH!#>m+!#>h&!#iD~!#iDKp!#>h,p!#>\-!&$rL!#>\~!#>\X!#afD!#=c~!#=cI!'GJ$!#=c,!#<3+?!#<,~!#<,J4N!#<,1!#\IkQ!#[J~!#[Jz~O2SDf!#:l1f!#:l7!'Hc,!'HU0CBQ!'HG&!s1%!#9;4H!#9;$I!$9H%=WQ!'Gk~!'Gk%!#X@L=YQ!'GM0!#Pe6!#X:@5!$$t=!&}<83!&-e$5!#Ws0g!#I%D=!#GDD!#WW~!#n:%h!sgC!'{\,!t1QC`Q?M!#VO;!#3Ek!xW;!#<,%h!#<,-DCQ!#Up$DV!$#I&?ef:!s0%Cff<!#UT+jO2SDi!#H:@SDj!#3pX!#=$,QDY!#='7U!#Tt0!#=,&>!vD$!#=,~!#=,_!%t~K!#=,~!#=,~!#=,~!#=,F[!#=,~!#=,eR!#=,~!#=,~!#=,v72O2SDk!#=,1k!#=,7!'Kr,!'Kd0CBQ!'KV&!s1%!#=,4I!'KV4Q!'KQ,CBQ=oO4SDleQDlQ!%sz%!'J0?Q!'J'F!$EvcJ!$EvCf!'K,1!'Jv6!'Jl=Dm!%rS$!&'?2!'EI,!&'?X!&&mM!$5R0S!$0G'Q!$597T!#Q~$!y@$!$59'Dn!$00&5C!s3,!|s+;O!s;'!$53>U!t$%!$EE%D!,8n%D!$4u$!#S5&Q;RQ!sI&Q!$4z=V!sr%!$5o$SD!&}'%Dr!$4z/Q;VQ!sI&!$4t;!1XK$Ds!#U>%!$4t'Q;YQ!s<'!$4n:X!sb%t!sL%Dt!$$z+_Q!s<'!s\5Y!wG,!#9Sa!&/S3!#EG9!s%%!$4D1!&OE3?FQ!&O2/SDu!$46-v!#F/7?L!'DU-SDw!&N;93!s624Q?JO4SDxO4!&sU'?I!&ru-SDyO!&rx\>]!#t|%z!#DjY?^Q?XO7SD{!#<?~2>Q!'D=$!&IL-D|!u&[]Q@8O7SD}!u&~!u&$W!&I42D~!#Jid!$M8]4O2SE0!$7@2E1!vgZ!$L,EE0!$L,&E2Q@>O7SE3!t<+!'D2+O!#zZjv!#AWV!s%%1mQ;Gf7O2Q1mf9Q!&mL0!&J:$>cf9O2SE4!#4q'!&m4-8Q!&JS+!s9&9!#{51E5!sR+!s?0Q1mQ@HfAO!$M8&@OQ@O!#?q'@O!&I899!&I86!#CP7!s+A!#{YHv!#Cz:SE6!$7L-g!$Mo&!&mk'DO2SE7Q1sf=!#:%$E8fDfKf=!$7U,gO1!&m{%!&I^%fXfY!#M}$C!xt$!#E$@!&9F~!&9F~!&9F1!#C;$H!#C;eE!$b3DE9!'Fj;E:eQ!s&'!#E_$Dm!'Fj%!'AH@E9!$8o$E;Q!'AH0E<eQ!s&'!sx,!'AH$s!sxC!'=E4E=eQ!s&'!su,!'=E0>vQ!'<N2Q!'<I'>{Q>}Q>~Q?0Q?1Q?2Q?3Q?4Q?5Q!'9B[?7Q?9Q?:Q?;Q?<Q?=Q?>Q??Q?@Q!'6k2IQ!$aA&E>!#E9+Db!#E#0b!#E#-b!#E#1SE?Q;O!s>'SE@!#E,%CXQ1sQCW!#D`/SEAQ;RQ!$b&&EB!#Df/Dd!#DI%d!$RE0ECQ;VQ!#qe&ED!#DO/!$-g%!$R3-EEQ;Y!s?'SEF!#DC;_O1O2SEG!sh%EG!sh,HQ1_Q!s?&SEI!sb6`!$R3+EJQ!#DLffU!':^$E!'c7,PO2Q1sfP!':^&EL!#DrK!#Dx,Du!#E%3!&nS&?!'cG&?!'cG3?EO3SEM!'cG3ENQ!&mQ-EO!#ED8!&m#44!s629Q?~O4SEPO!&lx-!&lQ3>Pf9!#e?,9Q!&l2$SEQ!$-hE}!#?=Y@>!#?@@@6!'540ERO7SES!#CS~2>Q!'8v-?SQ@6O3SE!&i~,E!'8X}?N!t6&!&lm$EV!ub~!ub$!'7b1NO3SEW!ub-X!#HIZW!&jo:=O6SEYO7SEZ!uS~!uS$!'780?VO3SE!#Jv,E\!#HPv>U!#HE3]!#I`}LO2SE^!tA4!$ng}E!&mj'E`!xS;>O6SE!+9?-!'9<0!#I|q!&Y?6!#J0O!s%%<qQ1mf;Q@IO2SEb!&m]/D^!'711gf;O2SEc!#I~+mQ@LQ1sf:!#9>'d!#eb/9!'9C'?if<O2SEe!sc/!#:&$;O2f@O2SEf!#K5+;Q1^Q@Mf=!#>O-g!sC&<!#K?2hQ@N!#K5/>efE!#K5'1^f:!&mN$EiQ1^f!25O%Ej!#KI'Ej!u`1!sN$Q1Tf<!#qM$!#KI6SEk!#K@C!#KXf!&\r5!#Kd0l!#Kd-o!$\2&EmQ1sf!,HB%En!w1&EO2SEoQ1sf>!#?I%pfEfLfSf>!$;n2oO1fFfMfTf5f4fKf3fRf2fYf`fap+05fO!#rE$!#K~Ai3K3H!#JY$3Ki3L2r3!s2$Li3M2q!s2%Mi3N3H2!s3%Ni3O3H22!s3$Oi3P3H2!%cT$P!sk'Q3H1!$rc$!#s4$!#M,~!#M,~!#M,'E9!';Z;EqeQ!s&'!#J#+yQ>3Q!'7#@E9!'7#6EreQ!s&'!su,!'7#~!'7#oE>QE?QE@QEAQEBQECQEDQEEQEFQEHQ!#Gu$!#G[iQEKQ!#G;S!s%%TQ5SQ!'7^:6UO2!'7[+!'6#-!-CV%!'7[<VO2!#f72E!++^,?wO3SEs!#Gz/!'7M:6SO2SEt!#I';!#Hz+DO3!#Hw2!#Ht0u!$tJE;!s64!'65$!/;?+!s+/EQ2>f;O2f;!#Hl,!s2/!#If25Q@1O4SEvO!'7`<!tQ6~!sU$!'7]8;!$`k$!s\5!tl%:O2SEw!#u=&SEx!#hqC!s=9!'6lJ!'6a=4o!yg$!'6^0Ey!#FBZ]Q!#F#$!#jRZEaQ!#Ky$!#jR~!v1$:Q87Q!#Kk/!#jRC!#Jz~!tc%<!tc$!#Jl+!#Jis?O6!'6W~!'6W,E[!u<L!#IdD!#HkD!'6k,!z0R!#H`;@!vJ0!#H]0SE}!#Hd|i3R5__x10!s5$Ri3S!s5$!&R+$S!#I&b!s%%@!${<,!'83&;O2!+1G-SE~!$8k%<O2SF0Q1mf>Q<EO2SF1!'8@28!+2H5?i!#HO/F2!#H&$!$z6$!#Ih%F3!#Ih/:!'8,'@Mf>O2SF4!#Ih-?mfC!'7{-<Q!'7{'8O2f?O!'7x2>!#mb1Eh!s?&?!s?%!#Jd'>O2fI!#Ij-<!#I]$F5Q1^f!+wr%F6!#Ij'F6!ub1!sN$Q1Tf>!$</$!#n5TSF7!sMG!#Iv\3R!s+$S!#J&:f0QEmQEnQEoQEpf8!#IQ&f7!#nH,!#IN+=!#IP71V!#IU$KSF!#IR$!#nXE3K!s+$L!s+$M!s+$N!s+$Op!#I0,p!#I%~!#I%~!#I%9!'9i9F9eQ!s&'!#H2+{Q>1Q!'7#=E;!'7#1F:eQ!s&'!sm,!'7#~!'7#o!#Hy~!#Hyk!#F;,!#CID!#B2D!#AkD!#ALD!#@S~!#@SJW!#@S:!#;z~!#;q$!#;hnE~QF0QF1QF2Q!#:D4RO2Q!#::,!#7b~!#7bFQ!#6l~!#6l~!#6l~!#6l,!'9>:F;eQ!s&'!#5}+}Q=~Q!'6T=E;!'6T1F<eQ!s&'!'6T$Dm!%t?6!&lh+E9!'0=$F=eQF=Q!'6-&Q@`!&qd/2!'4N]5cQ!'4N,SF>!#T5&O3SF?Q!'2v<!'43/!'4$v!'5/$B]O2Q!'3{$SF@!s,%A!tr/BQ!'3|'C?!'3|%!$'|^F!$'|6!'4s%O7!wV&CdQFCQ!'4h3F?QFB!tX&!'4h&!tZ_G!tZ7SFD!'5b9Q@qQ!'5U9!'5H4!'5@'!'58'!'50'!'5$'!'4x'!'4p'!'4h/SO1SFE!s7&B]Q!'1/=FFQ!&W7%Q@!zT$!%n[IC>Q!'#n+O3QA3Q!&~c0!&~X1B]O4Q!&{g%FGQBz!}R'PQ!&{R3!sF$O4SFHO!&{R%Q!&{M1!x>%!yv5FD!':t&FIQ!&{i+FH!&{i$Q!&wzM!$3lcH!$3lDFJ!&-m&!&xw$`!u[6FIO7!&y64QAGQFJQAHQFGO1SFK!&y+7QAJQAKQF!%u=$2ZO3SFLQ!&xV3!&`P+IQFJQFG!&]'1!&x75FJQAQ!tJ&MO2!&]x$FJ!sj%AT!s@&N!&x$R!w;dI!w;FOQ!vM0FLQ!&xh?FO!v06!&xN4FOQ!v$-O!sb&N!&xND!&wd5!}v$PO3SFQQ!&w8E!vTdK!vTFR!vT5!&w{>FR!vT6!&wa4FR!vT/R!sb&N!&waA!ugdL!ugFSQFK!&xc,FLQ!&x@?FS!ug6!&w~4FS!ug/S!sb&N!&w~<!&w<$FQQ!&vk?!v0dN!v0DQFK!&wm,FLQ!&wMH!thdO!wrFT!wB6!&x54FT!wB/T!tw%!wB3!uU,!&wjG!uUdP!uUFU!uU6!&xR4FU!uU/U!tw%!uU0!yo1u!yo'w!yo2!uv&!&vzG!uvdS!uvFV!uv6!&wb4FV!uv/V!tw%!uv11!&wb8!u;dT!u;FW!u;6!&xJ4FW!u;/W!tw%!u;-!x10!&wc$FQQ!&w:-SFX!&w=;!u_dV!#3,E!u\3!&w}>!t_dW!w@FY!vq/Yp+05X!vq0!&x&M!t~dX!t~FZ!&y+,FZp!&y+8!&xE3B:QB;QB=QB>Q!&u@-!&tY$FQQ!&t04!&s`-BCQ!#?Y$[Q!&r|+!s3$Q!&rw:!v'd[!ydEBHQFF!&st+FPQ!&sm'FPO2SF\O6QF[!&sm%F!s?$!&sm&FP!#H'%4QF\Q!&sc%F]pB2135Q!&s%&!s5$!&rz%!s2$!&rr%!s+$9!&qiF!&rcD!sL$!&r]c!tl$<!s+$=!s+$>!s+$?!s+$@!s+$!&v3$B!s+$C!s+$Di3T4Hsx!#\+$T!&qqJ!4R>$!&qqH!uT$Ff0O1n10213412001021113<1112l!tJ$!'#C$0Q!'-<E!1IN%5!1IN85!1INAP!&t&'2QQ6<!#rC$!0VmN!1HZAei3U3C4!wV%Ui3V2Hp!uz$V!&tg':!&kA4:!|G&<!|Ga!0\p+!#3LA^O3SF_!&kA}!0OG-B]O4SF`QB`O3SFaO3SFbO3SFcO3SFdO3SFeO3SFfO3SFgO3SFhO3SFiO3SFj!/[?+:!v,$!0MY+!/:=3!-J7'OO!&K@/SFkQ!0Gy&Q7mQ!0;@&!0;432kp+033!0;41FlQ7xO:!&XR>;Q!$bg1=!x5f:!x5Fm!&k^NFm!&k^/FnO!&Y|6:QF^!&k^/F_Q6oQFi!&k^/F^!&k^,FoQFoO3eSFp!sn3oO4eSFq!sq-tQFhQ!09+J<!09+4!08l4!&aV+!y9%!08g79!08g286Q8;Q8>Q!05w78FQ!01Y3;O!01YC!y;JFm!$fk$FrQ!&n+CFm!%XR$Fs!&^u9!w/%t!ww1wQFg!v6-!01V2JQ8O!&`e@!t|2!&nJGFm!&nJ>!tv%w!tv1zQFf!~A-!wP,!0+s'8!~E3!-%S0!&Yy2!0'G&Q8RQ!/}c&!/}R9W!~L6Q8Z!~ILFm!&p$>!|m@z!|m4eQ!|40{QFd!x-/!/zG-4!/d^C!ts'Fs!&pC4!tf@{!tf1}QFcQ!~35}!sL070QFb!#7M4!/u#%LQ!#6|$FlQ8k!vyP~!vyX!&ph-!vy&a!vy0F`!&mi/:Q!1#$,59O1!s0,f;!&mi&!0r71!#7I-!&mi<!sH$;!&mi7!sv+!/rp'!s8-!sn&2!&ayn!'17G!-;k+Ft!$:|,!0AVD!v/$!&n;,xO2SFuO2Q!0A'0!v3/p+053O!&n%Q!{=+r!&uG4!#4:5!&n%=!yA$F`!yA0!&n%,0!&n%/F^!#t~$Fo!&n%1!sl$!&n%-F_!&n%<!&lv+!s]$!&my'FjO3O4SFveQFv!&my2;QFm!&my4F`Q!/k_$SFw!&my0;QFmQFwO4SFxeQFxQ!/kO1>Q90O2SFy!/kA=>Q92O2SFz!/k3$F{!sG65O2SF|!/j}$F}!&\s$F~!/j}$7Q8~QF{QF~p+056!s4$}Q!/j}$5!%Bg'!s{,!t[$!#Aq+>!#Aqe;!#AqDG0!&o`5Fz!tY&G0!&o`5F|!sD,!&o`4G1eQG1eQ9=QG0!vE&@O3SG2eQG2Q!&o`G!u3$!,$D$G!4}6$!s8'!/b{$G4O2SG5!w6%G6O2SG7O2SG8O!/g'ERO!&nk5Q9UQ!/cd1!sN2O4!u2$JQG8Q!/ca0Q9\Q!/`32V!t39aQ9c!-`|0V!t48MQG!yU$!/\mD7!t79fQ!/YV57!t:8OQG!z[$!/YSE>!t;9jQ!/WP6>!t<7!w{$!s/$3QG4!t<2!xW+>O1Q1xO2!s5,!|Q$O!&sl~!&sl+!#8D/!/ZvJ!tV&1mf1QFuO2!/Zp7!&s3+!uN'!uZB!&s3G?!#30e<!#30E9!&s3$G!&r9%G:!&qh9G9!&s3$G!&r9%G;!sO>qO2SG!&r9%G<!&s39G9!&s3$G=!sO&=!sx=@bO2SG>!sO&>!/\J4O2SG?eQG?eQ9uQG9Q2!&s3W9EO4SG@!&s30GAO2SGBeQGB!&s3/@!wif=!wiD!&s3$GCeQGCQ!&s3-?!tU&A!tUf>!y@FD!&s3$G!&rY0?QGDQ!/\u44RO3SGF!/YU$GGO4SGH!s^5:?O4SGI!s?6BO4SGJ!s?6FO4SGK!s?6IO4SGL!#94%MO2SGNO2SGOO2SGPO!&s4~!&s42!-I{D!$Bf3!&paK4Q<f!-m80SGQ!0{_5!&pL%GR!&pL~!&pL<?R!%#M2G!%0ZD!&pAC!&oz~?R!#J>&GT!&H]$G!%13+!&o},GV!&'{fQ!&mL'!}5$T!#;a&!&'-2!sD,cf=fKp+03Lp+03hp+05L!&'-~!&'-K!&lzO!-79b!|G4!%;M1!,'T&?yQ!&fR8GW!|s8<ef4QGQ!$om$YO4SGX!&en\7jO7SG!+b+C!/<6D!|BF!tS:kQ!/;x/!t-;!{H,<<O8SGZ!{I%[!$Q][!&4HFmQC!,o<$G\!$cW+4Q1^Q<Af5O2SG]!#n?&!%wW$f8!$by%5!&b%$G!&@d'!&x&%^f5!&az3G_!$Q7-SG!/i=/!#CE,!&5XA!}\/P!}\&SGaQ2}Q!/<+&!sD,!-hz$fGp+03dp+05HO<SG!$N{$!#D&%!s+$!$QW-!%nI~^Q7zQGD!&`t$Gc!%nI0Gc!%nI3GD!&`t;?QGD!&`t'!s1%!%nI3G!&]j$GHQGP!/:q95r!%/f$Gd!#iV+~Q2}QGd!#OA;T!#J@o!/:hJ8pQ!/:Uf4R!zU0!#JV1!#QN+T!#JA3!#kA0!xC6iO2SGe!&d`0Ge!t@,!xC,GFO!-@Z4GGO3!xN3L!sB-SGf!x\+Gf!x\6!&2-$GIQG!-nF$SQ!/:9&Q<VQ!/7g2!0<T7Q<XQ!/5@2!0963!ur7uO2SGg!&e{0Gg!&e{3GD!&e{;!ug%]!{7,!&e{5GI!uY%JQGNQ!&e{~!&e{/!#Dn:!&eiJ!#Dz7>T!&eT:!&V20!s2,2QDZO!-|IFi!#:ed!&3OD!#;/:j!'4-0!sdQ;>!&3k0!sdQGTQ!,[2/!&4Qy!$f@CDTQ!'57$Ce!%h8%Q?e!&c0&?e!&c0&Cff=O2Q!&4EB!#;gE!&',;!#;s-U!#;s'h!/2#>!sS,<^f2fLp+03Mp!'53%3ip+05M!,U,/!-YU~!-YUF!,rbM!#Fkr!#F:9!#P%+!#F?&!sC-C[!'Ar/!1LK/!~8C!#FAE~!#FA~!/-L/!#Er$!#Eo~!#Ee,QDSQ!#E\8?c!#ER&!#E70!#E4[Ga!/-q3!#E#8P!#E#%!uc$!#D|~!#D|CyO2SG!-Y;1Gi!#D|7!&^<9?QGD!&^<'!s1%!#<k4!-ko$GKQGMQ!/-f$!/-M&Q=5Q!/+:6@!#?J7=7Q!/%l6@!#?NFsO2SGj!&_F0Gj!&_F3GD!&_F;!ua%<!ua,!&_F5GK!ua%L!#je%!&_F~!&_F2!#]De!#\SD!&^3,!#Y6iDef0Q!#9Q%^!#9E6==fE!#9E,!#9@%!&]/~!&]/O!&\uO!#9@~!#X7D!#8UD!-{H,!#V:~!#7I01^f4!%;;$!#7P,!#U=ZQ!#TT~!#TTJ~O2SG!&Cw1Gk!#6V7!&Y~9!#3s$T!#3s+!&Y~5GL!&Cw2!&Cu+!sf$!-g_%!-h=&GGQ!-h=F!-h+0SGlO4SGmeQGmQ!&DbhG!#oMe!'cZD!&DbaGnQ!-h+'!-ge'!-gF'!-fz'!-f['!-f7'={Q=~O3SGoO3SGpO3SGqO3SGrO3SGsO3SGt!&E^~!&E^B!,IM]!#f<>!s%%T!'N28!,jy-!-5p9SG!%XUF!&@O26Q!-4X$!-^dE6!'b`$Gv!'9C96!&`N$!'9C/O!-^^[lQ!-]~F!-\8D!&ApD!-Z2-!sH9!&aSD!'K_,!&;{0!%:?c!&`2H!$&w$6Q1sf5!-'/6G!%pV-!'KT-mQCff9!%L}-7Q!-';,DB!#S?%!'7?%1nQ?jQ?!%nu+?!%nu1!-%b'7!-%b~!#J\7!#Su'Y!#sH&>dQ!-Y7+!sC,!-YA-fPp+05!-%dC!s+$!&:0~!&:0cB!#8ae!+GqEGw!&:0;GxeQ!s&'!#;,$GnQ=vQGs!&:0AGw!#f?%y!&:01GzeQ!s&'!sx,wQGr!&:0AGw!&:06G{eQ!s&'!su,xQGq!&:0~!&:0l!,\>n!#9u9!#9{7!&5]3!%lj'D!%k_4Gu!-HqG8!s64!#9~'!sOD!,{f@4!sW5!%lW$!&6838!#;9,8!#:Tg?^Q!-G\F!-EkD!,^~D!-B}D!&8-D?!#;@C!&Q1D!&P=,!&,C4!%N]n!#;PL2!#;V&8!&P31!,s^'?!#:9-Q!&P=,;q!#Mk/8!&+j$!&PE-mQ@Hf=!,rs0!,`L,E5!sI$LfAO2Q!,q`6!#;Ci!%OC,!#;O<a!#hF'|!,qr%!->40!sM,!->>4fX!#;t$!&OA~!&OA~!&OAUGw!&%:;G}eQ!s&'!#91+yQGp!&%:AGw!&%:6G~eQ!s&'!su,zQGo!-9;~!-9;~!-9;\!#:$?!#:-,ENQ!&$e:Et!&$]+!&g6-!&$]CT!&$]+E!#:q+!&$O5!&#T+!#:zE:!s64!&#Q1!s?,!%~n?4!sn5!%~n>:!%~n$!tL5!%~d+!#:uB!-5&[@>!#;?G!,s?f!-2KD!%d2D!-0sD!#;?D!%x{\2Q!&BB~!&BB;!%c`$!#<5R!s%%!%x86:!%x80Q!&BY2D!#<Q-!&BO+!&B=34NO2Q!&B3,EfQ!&A]':!&e]2!s<$!/e'$Q!&@L~!&@L8!%dp$!#tf4|!-/A6!#<L3<!#<N31H!#<S$!&?nG!s+$!#<S~!#<S~!#<S/!%td9H0eQ!s&'!#;\+{Q=~!%td>Gy!%td1H1eQ!s&'!%dv$Gn!$k42!%Y`+G!#bo'uQGtO3SH2O3SH3eQH3Q5PQ@^QH2O2Q!%e0R!%dX&SH4Q!%dTL!%cB&SH5!%\F+GA!%c>`!zE$!+q37O2QGlO5O7Q!ul%6dQH6!%c>4H4QH5!tX&Glp!1Uo&!tZ\!+[v7SH7!%c>5B!%c>~!%c>5!%c6-!t?+6TO1Q@|O3SH8!v[-!s$0SH9Q!%cIWG@!%cI0!,d;1GFQ!,d;G!,d24!%d8>{!%d8%7O3O9SH:QFw!|l'!%d85!sF$O4SH;O!%d89!y8%!zp5H7!yy&SH<Q!%d8+H;!%d8<H2!%d85E!#]te!+ZMEH=!%d8>!u[%H<!%d8:H=QAHQH:O1SH>!%d8>H>!#E+$ZO3SH?Q!%>51Gf1O2SH@O!%>8/Q!%PC-CQH=QH:!,BT<E!|M&CQ2HO5SHA!%^13H=QAQ!t{&BO!%I]%H=!s[%AT!s@&C!%diOF!wlf!+ZPDSHDQ!v~0!va5!3Xf5!v^0DQHD!v^@!#4,&!3[j3!v[&DQ!vS-D!sy&C!%e<D!t=:!74F%5!74F8!s=&O4SHEQ!%M[$!%D^7!72q5SHFO!%f6?H!wyf!&zgEHG!wyCJ!{\%H!w|>FQHG!w|@H!ve&F!{\&I!x#5G!x#/!sS&!x#4!v@0I!v@fF!v@FJQH>!%fg,!v@+!,`C'K!v@%K!v@>GQHJ!v@@I!v@&G!v@&L!v@+!%g@&HJ!v@/J!s|&C!%g@<!%qY;!zz%!79'&SHM!zz0!%r]0SHNO!%g}9K!wFf!%u[DQH>!%g},!wC,kQAW!w7>J!ts&L!tsf!%s;EHO!xL5!%rc,!%h0&HO!x2/!%rc%!x23!u`3oQ!,je2!u`0K!u`&M!u`f!'K5DSHP!u`6!,mS+!%h;&HP!u`/P!tw%!u`0!zj=g!zj4!7=X&SHQ!#6f8Ae!#6]2RO!%i'3!vq,y!sW4!vq0N!vq&P!vqfM!vqFS!~y@P!~y&!9@b$SHT!v=+!%iP&HS!w3/S!sS%!w31!uU/O!uU&Q!uUf!%rvDSHU!yH6!,m>+!%iP&HU!u;/U!tw%!u;-!yF=s!yF4!7@a-!yC6p!xj1!#572!%q}q!vF$!%q}D!xr@!3^m%5!3^V$SHV!ui+!%jQ0T!tyfQ!xAFW!wr/W!th%!wr0!wf/!,lU+=!,b;%!,lU'HX!,d0&!sY=!uV/U!uVfR!uVFY!%k%,HY!u%&!,e/>!%sv,!,dp&!5/_&!z%%!%kN$HX!%kN%!,c]E!3a:%5!3`{$SH!#6c+!,c]%!3a<&pB!,cX/!tf1!%sI+!,c>&!7FO'!%lt$FX!,ae4!t:/!s\&!3bQ-F[!|a0!,aA'!3`y5SH[!%mC,H[!%mC8X!xEfU!|pEBHQH9!%mC2!%m8&!%lg'!,aG'Q!,aB$!9k,02VQ!9j%$!,aX-!wH$!,aR&H\O!%mO~!%mO~!%mOO!%mA0!3H9>!%mD$!3Gx?!3GO0!uN%V!%mIn!6LA%5!6LA85!6LAA!u<$65O!3JP0!6KmBO!%mX;;!%mXCW3Z3!'$7$Wi3X2Hz!v1$X!%mX'0O1QBOQ6!,c5C!,bxD!,b2D!,a-DBv!sH+!,^d^BWQ!,^D1!:&j$!,^'T!3S8&!:'|$H]f2p+02np+04o!,^3>!'Fn%6!'Fg&Q!,^#86!#4h%8!#4h`!tt'5!tt%^!#:7C_O3SH`!%qlZ!3CF,B]O4SHa!s@'mQ2ZQ6|g03lhQ5?g03n0Q1t!%Y8$2SHb!,]N,HcQ!,]N+HdO3SHeO3SHfO3SHgO3SHhO3SHiO3SH!%qt,!#q2$!%qt+H!%%C;KO!$ci0!%qqHgp+02o!%fK1!%qnB7Q!$BM19!x?`H]!x0Dk!%qgNHk!%qg/Hl!%]b76QH_!%qg/H`Q6oQH!%qg0H_!%qg,HmQHmO3!sk4oO4eSHn!sn-tQH!%qdL8!%qdP!y%%!%qd75!%qdd7O!%qd_!y1-HkQ6i!~j%2!%bR?Hk!$jm$Ho!%bU9!w+%t!wq1wQH!%qa,6!%qa2F!%qaC!ty2!%qaGHk!%qa>!tv%w!tv1zQH!%qa,6!wM,!%qa'!%W~2!$nz1!%ZQ2!%qaMS!~<7!%qaB!v62!%qa<!|g@z!|g4eQ!|1/HaQH!%qa,6!%qa%H^QH^f8!{-&H^Q2!%mQ&H]!%mJ<!#8`&7!#8`$p!%mR4H^!,\6'!s1$!sh&2!,\/W!#=M,!,[hSuO2SHqO2Q!,[V3Hpp+050O!%lLQ!wu'Ho!%tc4!z}6!%lL=!x#$Ha!x#0!#:U+!%lL1H_QHbO2QHm!%lL1!sl%c!%lL+H`!%lL4!%kA+!sU$!%lD'H!%lD$HreQHr!%lD27QHk!%lD'Hc!s/'aQ!2Y0$SHs!%lD07QHkQHsO4SHteQHtQ!%lD1:!%lD$Hu!%lD=:!%lD$Hv!%lD$Hw!sG65O2SHx!%lD$Hy!%U~$Hz!%lD$3Q8~QHwQHzp+052!s4$y!%lD%1!%lD5!t[$!#<G+:!#<G`p!#<GC{!%l=5Hv!#\L&{!%l=5Hx!sD,!%l=4H|eQH|eQ9=QH{!v>&@O3SH}eQH}Q!%l=G!~+'!:SC$H~O2SI0Q1sQH~Q1KQ9CO1SI1O2SI2O2SI!,\x%I4O2SI5O2SI6!%lFFNO!%hk7!%lF3!sN2!%lF'I6Q!%lFD!%mS9!%lF4!%mT8MQI5Q!%lFG3!t79!%lF73!t:8OQI!s/$!%lFE:!t;9!%lF8:!t<7I!,a4&I0QI!,a46!xr':!xr$I7Q1uO2QI7!|b$O!%I,n!%lG<BU!$?~,!%~GE!,a5$I!,a5^H!,Cc$f1!sm$!#Nq3!%m$+I7!v,;!%lrG;!#3^`~!#3^BI8!%lk$I!,`O%I!,`O:I8!%lk$I!%m<%I:!sO>qO2SI!%m<%I;!%lk9I8!%lk$I!%m<%I<!sx=@bO2SI!%m<%I=!x&%!%lk1I>eQI>eQ9uQI8Q2!%lkWI1O4SI?!%lk0I@O2SIAeQIA!%lk/<!#R|h9O1!#`kD9{O2SIBeQIBQ!%lp-;!tZ&!&B/`I7!y>DC!%li$I!,`]0;QIC!%li6WO3SI!2HX%IFO4SIG!s^5:?O4SIH!s?6BO4SII!s?6!sq$J!#9>%KO2SILO2SIM!%lKM!+m?'!wF'?!#4h$NO2SIO!%WB$IP!}t'O!+mJ8!sb'A!sb%QO2SIR!%'h%!#Zd-SIS!%mee!+]XF!+]L\>S!$|41!+\kF!%mJD!+9$x>Y!%ml2IT!tXD!+]:|!%mlE>Y!%ml&IU!+]g~!+]gCCcQ!+\^]!#>&-S!{\%V!#>&$!+\u$!|&+IVO2SI!++S$SIXp!%=/'IVQ1cf?fN!,]Q$Kp+03gp+05L!+]+~!+]+\!,]9R!~_&SIY!+NY3!vW'B!vW%ZO2SI[Q!+0`-I[!#3D%Q5C!s3,!#jb&SI\Q;O!s>'SI]!+Ng9!t6'!2wj$2SI^!sW&_!#<$%_!#4R/SI`Q;RQ!sL+a!+Nr9!s}'!/7~$IbO2SI!+11%I!+1W%I!+1W1IeQ;VQ!sL+f!+O$6!s}'E!s}%gO2SIh!#he+!sp'iQ;YQ!s?&SIj!+1q6!sp'!4ko$IkO2SIl!sp%Il!sp,m!w0$!s?%SIn!sj9!2{n$!+1~%IoQ2!,7^~!,7^<>Rf2!,7^&D7O!,7#~!,7#'!,YjD!,6-D!#75E!,X]ZIU!%_T0<<O8SIp!#6CwB013IQ!,U<'!y3'T!yw%q!#[e$Ir!,UD%!,U:,Iq!,4R2hp+05M!,4R~!,4RvIC!%s:$Is!%Ed0Is!%Ed3IC!%s:;;QIC!%s:'!s1%!%Ed3I!,SW$IGQIMQ!2/,?4W!}N+t!#k5+~Q2}QIt!#V>;P!#Q<o!%sCJ!0aM$!%sCdW!%sCHP!#Pj3!%sC?IC!%4&$Iu!%sC0Iu!t@,!xL,I!1Zj6IF!%sC-!xW%L!sB-SIv!xe+Iv!xe6!,8`$IHQI!,We$!%sC@!%xQ7!%sC6!%vE4!ur6!}t$w!%sC0Iw!%sC3IC!%sC;!ug%]!{@,!%sC5I!%uv$IIQIKQ!%sCIIPQ!#JR8!,%+u!,Z@hGv!#J^2!,Y@g!#J^D!#9aE!,X]C!,X>D!,Ww[IU!,Ww~!,Ww8QDWf0QIr!,Ty5IqO2SIx!#AL$!#a-'!#Hl+q!,Th/L!|Y$!#:],!,Th~!,ThW!s+$!,T\TIYQI\QI]QI`QIaQIeQIfQIiQIjQImQ!#DC$!#C|~!#C|@!%%4&!#D%+!,T&~!,T&,!,S1f!}FF!'zL+!#C>~QD_!{l&!,P\7!#C%4T!#C%~!#C%~6yO2SIy!#C%1y!#C%7!%q?9;QIC!%q?'!s1%!#:g4!&/+$IJ!#l{%!%q?E<!#=F7!%q?9<!#=JFsO2SIz!%q?0Iz!%q?3IC!%q?;!ua%<!ua,!%q?5IJ!%dJ0!%dH+!sd$!%dH1I!%d,'!%dH6!%d?-SI{O4SI|eQI|!%d=iC!#hNh@!#hNE!%dBaI}!%dBJ=~O3SI~O3SJ0O3SJ1O3SJ2!,&^~!,&^K!vN'IO1O1SJ3!$A9&!#[3:J!sN%4O2SJ5!#[3/J5!zo&Q5C!s3,!#WN&Q;O!s;'!#[,AK!#[,%J6!#M+$J7!#[,$J7!sy&!sw'RQ!sI&!#[#AL!u%%8O2SJ9!sz&:!|{%J:Q!,&{2!sI&!#Zy>M!sw%;O2SJ!-%F$Q!,''0!s<'!#Zs=N!sj%=O2SJ!+Lj$QJ>!sj+1_Q!s<'!sd8O!#Zm,Q2!,'8~!,'81!,&Q3!,&<;7QDxO4f3Q!,%jH!%fYD!,%+D!,$3D!%SMD!+~sf!&2:[GTQ!0Kn/!+}J~!+}J2Q!+yM'!y{']!za%?!#j/$?lQE7Q!+yA/J?!+y:8V!+y:~!+y:~!+y:\>!#:Th;!#:TESJ@!%f5;JAeQ!s&'!#<}$I}Q=vQJ1!%f5AJ@!$Fl3O2SJBeQ!s&'!su,wQJ0!%f2AJ@!%f26JCeQ!s&'!su,xQI~!+y<~!+y<n!#7,1P!#7,-!#;x:!7p;$JDO2SJE!#;x0E!#;x-E!#;x6E!#;xFR!#;x&F!#:|%G!#;x%G!#;x4F!#;x4IX!#oT%X!#;S3!#uH%!#;S/!#St&!#;90!s<'!#;9=U!tu'H!#;6%H!#;6/H!#;6=V!#;6s!+7JU!+xO9!#;=04Q?|!%Ut59Q!+xL'!+wuh!+w%D!+uzD!+7`D!+t&D!+sHD!+rAD!+NmD!,_x[C`Q!+oj~!+ojOQ!+j9'!{='e!~y%I!#<P$!+GO'!+ix3JI!+iq>^!%Q%L!+7Q~!+7Q~!+7Q\J@!%g-;JJeQ!s&'!#:,+yQ=~!%g-AJ@!%g-6JKeQ!s&'!%Qa$I}!$PI-!%G,+J@!#P%&uQJ2O3SJLO3SJMeQJM!%Q]%JLO!%Q]9@eQ!%Q9M@!#TV%JN!%IG+I@!%Q9`!z|'<!#@;8O2QI{O5O7Q!uM%OdQJO!%Q>4@eQJN!t]&I{p+05@!t_c=!t_9SJP!%QC5>!%QC~!%QC5!0C=3!%Q5=JQQ!%Q5WI?!%Q5?I!%Pr'>Q!%Q55!%Q+2!%Q&>y!%Q&%6O3O9SJRQH!|=+!%Q&5!sF$O4SJSO!%Q&9!x|%!za5JP!ye&SJTQ!%Q&+JS!%Q&<JL!%Q&5A!#Hnh>!#HnGU!%Q/>!u`%JT!%Q/:JUQAHQJRO1SJV!%Q/>JVO2!%Q/&JWQ!$yd1C!%MLA?QJUQJR!%3E<A!|6&?!$|'2!$Y5$JUQAQ!tu&XO!%/]%JU!sX%AT!s@&Y!%Q%O!&4e`IN!w_DZQ!vq0JWQ!5CD0!v@0@QJZ!v@5!5E5/!v%&ZQ!uy-Z!sb&Y!%PO[!9a-%5!9a-85!9a--!/l\:!9_VD!wA2!/>8`IQ!wAD[!wA4!u%2F!zoBBQJ[!zo@D!%bD,!zo7[!wl/[!sy&Y!%P<>!%]?`IZ!v3D\QJV!%P5,!v3+AdQ!%[yAJ\!v&5!%[_,!%Og&J\!uk/\!sb&Y!%Og<!%W;$A]Q!%Vj3!v4+!&P~`Ib!v4BQJV!%N{,!v1,kQ!%VNA!tl%!%XR`Ig!wzD]!w?6!%WB+!%Nt&J]!w?/]!tp%!w?3!uY3oQ!%UgA!uY%!%Wk`Ik!uYD^!uY6!%V[+!%Nm&J^!uY/^!tp%!uY0!yp1M!yp'!%Ut2!uz0yQAM!uz>!%TRhJ3!uzD_!uz5!%TK,!%M\&J_!uz/_!tp%!uz11!%S~sJ4!u4D`!u46!%B~+!%MU&J`!u4/`!tp%!u4-!x-1Q!x-'!%S,2!uU+M!uU&!+G5`J8!#3$C!z\4!%R>+!%LJ0!%T<`J;!w/Da!v`/ap+05N!v`1!wH/!%Qw+!%LC&!0@7'Jb!%LC8!sY/!uO/!%T6`J=!uODc!%L<,Jc!tz&!%L<?!+F[+!%L<&!7aC&!~+%!%L<$Jb!%L<A!%Q^,!%Kz%!61O&p!%Kz>!%U#+?!%U#2!%Kz$Ax!%Kz5!t:-!s\&!62d-!0-F1!%Kz'!6145SJdO!0-=+Jd!%Kz8!%Sq`JD!|#CBHQJQ!0/--QBIQ!0-t&B!#[<$5Q!%K3~!%K3~!%K3Ri3Y3Hsx!s3$Yi3Z3Hn!%G8$Z!%JCJi3[2C!tL%[!s+$E!s+$U!s+$W!s>%i3\3AM!vS%\i3]3AM6!s3$]!uF+0!ul9i3^3AM5!sS$^!sSE_3AM!{j%_!sSE`3AM!#Q9$`!vu7!sS1a3AM2!sS$a!sSEb3AM!,2W$b!sSEc3AM!&9f$c!sS?2!sS$d3A0!,M1$di3e3Wao!s3$ei3f4Wlb!020$fi3g3Ww!s3%gi3h3US8!s3$hi3i3L5!wC%ii3j3L6!vN%j!z>Ci3k3L7!uy%k!sSEl3L8!uL%l!sSEm3L8!|g%m!sSEn3L9!u7%n!sSEo4L10!uX%o!sTEp4L11!uY%p!sTEq4L12!uZ%q!xUEr4L16!u[%r!t&Es4L17!u\%s!sTEt4L!%Xv%3t!sTEu3L1!sS%u!u,Ev4L16!u[%v!t%Ew4L14!w5%w!sTEx4L15!w5%x!sTEy3L2!t%%y!u,Ez2L!w2%z!sRE{3L!0h=$3{!tTE|3L4!t$%|!sSE}3L4!vZ%}!tU?!~9%~2G!tT%~i402G1pB0140!s^+0!s^8ki413_H!s_$41i423SST!s3$2!uoD433SPB!sS$3!sSE43_H!tb%4!sSE53_H!s3$45!sSE62_H!sR$6!sRE73SSS!sS$7!sSE83RTC!sS$8!wEC!#\bE2!0Qm%2!7eW82!7eWK2!7eWA2!7eW82!7eWl2!7eWAe!ye'92A6!s2$9!zF?!w4%:2A5!sR$:!sRC!y\2!sL?!yUD!yOK;2A!z|%;!sRE<2A!z{%<!yMg!6/|%2!6/|8!s=&!yMG:!yMB:!yM9:!yMm?!%e5B4=3HHIpB214=i4>3Hfl!s3$>i4?3HKF!s3$?i4@3HIN!w%$@i4A4HOU!#4c$A!y}EB5Hstrm!sU$B!x:EC3H!#5:%C!sSED3HHD!sS$D!sSEE3HPV!sS$E!sSEF2HW!sR$F!sREG2H!#59$G!sREH3Hsp!sS$H!zjCi4I2H!#5e$Ii4J4HGR!vd%Ji4K2MF!s2$K!tAEL3_H!~s%L!sSEM3_H!~t%M!sSEN3_H4!sS$N!sSC!y>EO3_H3!ss$O!sSC!sL$1!syEP2Zs!sR$P!sxH!#;nC!sL$!#58e2!sL'Oi4Q2MP!s2$Q!w6ER2M!z#%R!tRH1!sLH!ul~!ul1!u:%S3Hsc!sS$S!sS'1!{g<T4El!5k\$4Ti4U3Eh!s3%U!xjEV3Ew!sS%V!sS=i4W3HS!z4%Wi4X3HRZ!s3$X!t/EY2H!#4V$Y!u>+0!u>;Z3Hwr!sS$Zi4[4Hpdb!s4$[i4\3Hav!s3$\i4]3P19!s3$]i4^2P!#DU$^i4_3P!$6x$4_i4`4HSPL!s4$`i4a3HA!~j%ai4b3HDI!s3$bi4c1X!s1$ci4d1!#3A$di4e2m!#<G$ei4f4reg!vD%fo").
Qed.

(** * f + 0x984: strm->avail_out == 0 ? return need_more (a0 = 0) : block_done (f + 0x9b0) (                     
    1.3.1's entry was f + 0x970) *)
Definition tnt_pcH (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) =? 0 then ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word)
  else ((waddr! (AddrA.f_deflate_huff + 0x9b0)) : word).

Lemma tnt_blkH : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> getr regs 27 = zw S -> getr regs 2 = zw SP ->
  getr regs 19 = zw (S / 2 ^ 3 + 2147450880) ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x984)) : word) m s6a_rom)
           (mkst R (tnt_pcH X) m s6a_rom)
    /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P27 P2 P19 Hav. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32.
  unfold cell in C0, Z32. rewrite Z.add_0_r in C0.
  unfold tnt_pcH. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - run_gen FINPINSH 30%nat [false; false; true] FINRDSH [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)]
      [strm; cs_avail_out (ds_strm X)].
    all: try solve [spill_rd].
    all: try solve [region_sep].
    all: try solve [bcond_close].
    all: try solve [rewrite Hz in *; first [lia | bcond_close]].
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|]; split; [intros _; reg1 HR Hfr | fr_weak Hfr]
    end.
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run_gen FINPINSH 30%nat [false; false; false] FINRDSH [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)]
      [strm; cs_avail_out (ds_strm X)].
    all: try solve [spill_rd].
    all: try solve [region_sep].
    all: try solve [bcond_close].
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|]; split; [intros ?; exfalso; lia | fr_weak Hfr]
    end.
Qed.

(** * f + 0x9a0: a0 := 1 (block_done) *)
Lemma one_blkH : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x9b0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word) m s6a_rom)
    /\ getr R 10 = zw 1 /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & _). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DHUF_FRAME6a in *.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  run_gen [(2, EVar 33%nat)] 5%nat NoDirs ([] : list (option expr)) ([] : bounds) ([] : list Z).
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; split; [reg1 HR Hfr | fr_weak Hfr]
  end.
Qed.

(** * f + 0x9a4: the epilogue (the 13 restores, add sp, ret) *)
Lemma epi_blkH : forall regs (regs0 : bvmap 5 word) m,
  FRMSL m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word) m s6a_rom) (mkst R ra m s6a_rom)
    /\ getr R 2 = zw sp /\ getr R 10 = getr regs 10
    /\ getr R 1 = ra /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18
    /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21
    /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
    /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) P1 P2.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret. rewrite P1 in C1.
  unfold cell in C1, C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & _). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (symex_ret _ Hret) as Ej. rewrite zw_u in Ej.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DHUF_FRAME6a in *.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  run_gen [(2, EVar 33%nat)] 20%nat NoDirs
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
     RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
    [(35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64);
     (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64);
     (47%nat, 2 ^ 64)]
    [bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
     bv_unsigned (getr regs0 27)].
  all: try solve [symex_ret_auto | spill_rd].
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    rewrite Ej in Hms;
    exists R; split; [exact Hms|];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
  end.
Qed.

End Walk.
End FXG.
