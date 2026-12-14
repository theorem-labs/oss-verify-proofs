(*                      (                  ;            D6A/DflA6a_[3567GHIJKLMNOPQRSU]): the AU port of the 11-15 Both
   text (     ), from              's hand-over draft                                  (bundle                    port_r4 +            ,
   retarget_r5 +            , counted     edits, comment addresses as function + offset, decscan r17 0). My edits, proof
   only: the text-local LiaFastL lia; Proof using pins from the pre-speed build's Suggest Proof
   Using (           ); further speed edits are marked inline `             `. *)
(* RETARGET     (                               ,                         ): R1 x1 R2 x1 RX1 x5 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b4 (seat of             ): deflate() on the both image, flush_pending's return f + 0x2c7c behind the trailer (tr_retA), made by                            from the ASan text and the run's file of                   What the both code changes (both-patched.dis l.102088-      , l.102368-      ): the code points; pending is read through s0 = x8 after one frame slot; wrap's shadow address and address ride in x23 / x18. The other comments are the ASan text's. *)
(* reloc14 83bec5a427062ff98848b19723b16ff6 *)
(*                    (ASan deflate() G5, footprint form): the trailer, part 3: flush_pending's return (+0x2b58): wrap > 0 -> wrap := -wrap, then a0 = (pending = 0), to the epilogue (tr_retA). Kit: DflA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DflA6a_K () := KReplay.lz_vm "#%@dC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPLD!yb25Logic2eq00C8!yZ[PropExec4getrK!{6D!|K>1Z!|D/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=pow!we9or!~c/!vS60C!~_x7ds_wrap!td83and00!uD<2le!xV@1!u%y:ds_pending!ti>t!y<_7BitsLib2BR!}]n6Segs6a8s6a_segs!#6kxF!zZ>mul!wZy>ds_lit_bufsize!uPyRZ!u3y9ds_window!|r}prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1$!#;^9x00I!#31Z4LibA5ExecF7mstepsF!#<Tgmkst!#4#t7s6a_rom!#?`v7pc_epiA!x6l>Ref!x9&Trl17td_post!#GO;4bool00C!sF<neg!#=i=eqb!u1l6ZIface4Z_OK!s{s<Z_STREAM_END!#;%f6BR_ou!#;t_8DSLayout;dsl_scalars!swh:dsl_arrays!vgl9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#CQ&_bufC!#E[7notK!#R}B2!vDf5cell!xyi8p!#?7%!u/<3nat!#Lw3!sE21!#3Cr7arr_len!s~xge!#3Kh6p!#Ac$!srjhea!{_aZ!#53&z!#53q6p!#B8$!tkg9zsl_inpu!#>un<DeflBlkApi6a:zsl_outA!#Xbo!#IT+6RZmisc!t&x3CST!t#x<region_facts!x7h6zp_out!#@7;6of_nat!#@u;6length!#T$ycs_out_!#L:{<cs_avail!#?yc!vn'5zp_in!t|y8cs!}&t!yr,5dsh_K!t%x9dsh_flush!#dhx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!#31%s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#Cdd!}3'8z!#DZ%I!#fo<0!#A:;4list01I4!#5a%9micromega:ZM!s1';!#5v$!tp$!#pU=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#pS72eq!#q3-!#Xr71!t:A=!t:0!sR6!{z&4find!|_@3!sD@!vVF5!#]@nRtCellsA9rt_c!s0$!#7+jShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#<814rwin!t%n4DS6a@ds6a!#W2/!#VOd4cell!tws<!tw/!t's9!t'$wrap!#QLladler!#HO|!t,%!t|g<zsl_total!#JP{;cs!t0,!#IPv8apart_ij!#7^5;ZifyClasses;rew_iff_rev!#_\2Peano2lt!siB5mkrelI!#]X?!#~z34Znat5Nat2Z6inj_lt!#<sH5!xP_:FillWinMem5!v>$!uh,5Lists7ListDef3nth!#BW<prod00!#H1_@!#YH,_free:zr_!#J7%K!tGA!#aCs3arr!$0;@;bv_unsigned!#eq78eq_ind_r!#pf<lt!#q'<6ltb!xp$!#I'?!#CP6!#Iw:2!ydD5Psatz!#Fz7!sO84!#@4=3Pol!$4YA3!t6K!u\O!#ApE4!|eI!$0py8set!#9<$!y-<op!sC=8eqb_spec!}B<7reflect!#x>3!zV%6!zV%!#|wd3rdn!#n:C1!$E/:?!s<26BvBase=Z_to_le_byte!~U-!#4:06Forall02I!#?o^!$:L$8sidecon!#4m^!st/c_deno!#`/_9!sr%Tac3mkE!#cU;3app!t5i6NoVa!#r=`!ss,2F0!usjF0'K!xOo5!st_!$@k,4expr0:!stp3!stp2!stp1!wLp!#T1B2K!$QB?5Instr;branch_!sx$!sXU4!uHp3!stf6!#@x$01!#Fyn!#S/$Sym6sh0_r!#x:_!$IS-ed!#7}Rbytes_le_to_Z!~}i=symex_read_le!#B#<modulo!sF<9mod_smal!#H}<:comparison!#ei=!sL/2!t=<7div_mo!$Dv<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!u14!uW%e!#C=J5!sOK7!sO6!#dS27!#jE75Fals!$YQq!|C+<sh_!#PA$sub!#?qB1!#>{e9scs!#>|n=!tj%_of_rev!#dB73and!u2a!t=,7pins_okI!#9rn0!#4bjvv!u\i8vb_go!#Adk8f!sup7rg!su$I!#:0l!#WN>9is_nonneg!#X_59SatDivModCZ_div!sP&!sW'!#3m:>pow_pos!sNC:pow!sJ'!ude7flat_ok!#H<<snd!t6f6sok!t5@fst!#<KJ>Riscv!sE+8store_ok!yai>!#<N$!s{'!#6~2!#^H%e!#]^Ee!#^lA7!#_W%!sMB9and_morph!#Yg8!#`A$fl!smB6mkapp2!sLB3in!#a^68ZifyInst7Inj_Z_Z!#a?Da!#T|=6to_na!#8=i8!~Z&!#3Q\!$Sy,6acc_in!sqg<rng_acc_litZC>!#=@k8DflA6a_K3FXG4Walk4FRsd!t0~lk3FRs!t/~!t/$!#pm_7!x}%F7accs!~jb!sr'8run_accs!#LVe3cfg01!#:=e5aview0!#Vji;entry!$wP$!vQg<symexF!$#t%!ude9sym!$y>%!v[g6s!uf$00K!srm!tfg!u]-!#_tf3run!$rW=N00!#lS@5bv_eq!#?Dfreg!}Dc!w5+_reg!#D]i6reg!#84^!#ER0chang!$XY`!st-sr_pi!$\,`!#31&sr_i!#CCginv!x4i4s_pc!snf9mem!#PAd!vF+_log!#m0[7CatExec6wbyte!x#]!#x['Slow6_1_freeD!#m//_mod_eq!#<x~k;DI_s!#qa$D!$0{x9AF_!vJ&!w:cD!$QQ$_!vD0!y%`!$0u$;sub_frange!$|Ax3GDo!tvfA!tv-_lat!$-u`!s{&@!s{/here!$>U9x!#[Da!t<&cell_write_other!$#=;tra!#5ng6sr_get!#mBo=C3!#<@$7tactics<f_equal_hel!#zu=lt!#zuA8BoolSpec!%0|m!$u^1?!$:A&!$uf%".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*               (proof only): the text-local LiaFastL lia (as            's ASan editions) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_H.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.   (*            pinned (           ), the Section names this proof uses *)
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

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

Local Ltac side_closer :=
  try solve [ assumption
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
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runC_open = runC with symexF_open; runC_tail = runC's own tail *)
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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
(*             (    speed,       sdcp1b): ob_acc / ob_sc cut after their symex_cbn (which makes the goals) *)
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
(*               (proof only): run_cfg with symexF left open (its six obligations closed at the call sites) and its
   post step run afterwards on each goal (dfl_post): the same tactics in the same order; each wrapper W gets W_open
   right after its own definition (its cfg may be defined between run_cfg and W) *)
Local Ltac run_cfg_open C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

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

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.   (*            pinned (           ), the Section names this proof uses *)
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof using HH. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.   (*            pinned (           ), the Section names this proof uses *)
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Abbreviation TREG := (DflA6a_H.TREG S p flush sp).
Local Abbreviation TCALL := (DflA6a_H.TCALL S p sp).

Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TR" g; fail end.

Local Ltac tr_run pins dirs rds vbx pvx :=
  run_cfg DflA6a_H.dfCA8
    ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (12, EVar 35%nat); (11, EVar 34%nat);
      (8, EAdd (EVar 32%nat) (ELit 40))] ++ pins)
    200%nat dirs rds vbx pvx.
Local Ltac tr_run_open pins dirs rds vbx pvx :=
  run_cfg_open DflA6a_H.dfCA8
    ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (12, EVar 35%nat); (11, EVar 34%nat);
      (8, EAdd (EVar 32%nat) (ELit 40))] ++ pins)
    200%nat dirs rds vbx pvx.

(* after the call: sp, s0 = &pending, s7 = wrap's shadow address, s2 = &wrap *)
Local Ltac tr_run2 dirs rds vbx pvx :=
  run_cfg DflA6a_H.dfCA8
    [(2, EVar 33%nat); (8, EAdd (EVar 32%nat) (ELit 40));
     (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880)); (18, EAdd (EVar 32%nat) (ELit 48))]
    60%nat dirs rds vbx pvx.
Local Ltac tr_run2_open dirs rds vbx pvx :=
  run_cfg_open DflA6a_H.dfCA8
    [(2, EVar 33%nat); (8, EAdd (EVar 32%nat) (ELit 40));
     (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880)); (18, EAdd (EVar 32%nat) (ELit 48))]
    60%nat dirs rds vbx pvx.

Local Ltac open_t HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & _ & _);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold amem_rng, SHB, HIGHMEM_LO in AS5; lia);
  unfold ds6_SIZE in AS1; unfold zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C48 := fresh "C48" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (ds6a_wrap _ _ _ _ Hsc) as C48;
  let Z96 := fresh "Z96" in let Z16 := fresh "Z16" in
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96; pose proof (zsl_total_in s6a_segs _ _ _ _ _ Zs) as Z16;
  unfold cell in C16, C40, C48, Z96, Z16;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L56 & L64 & L72 & L80 & L88 & L96 & L104 & L112 & L120 & L136 & L144);
  unfold cell in L56, L64, L72, L80, L88, L96, L104, L112, L120, L136, L144;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).

Local Ltac pb_step D D' Pk c v :=
  pose proof (DflA6a_H.DI_pbyteT ROM mem S p zp ds flush ra sp K HA _ _ _ (PB + Pk) c v D
                ltac:(rewrite ?DflA6a_H.pending_putT; lia) ltac:(rewrite ?DflA6a_H.pending_putT; lia)
                ltac:(rewrite ?DflA6a_H.pending_putT; lia)) as D'.
Local Ltac af_step G G' X Pk c v :=
  pose proof (DflA6a_H.AF_pbyteT ROM mem S p zp ds flush ra sp K HA _ (ds_strm X) (PB + Pk) v c G
                ltac:(lia) ltac:(lia) ltac:(lia)) as G'.
Local Ltac fr_step Fr Sp Fr' Sp' Pk c v :=
  destruct (DflA6a_H.frame_pbyteT ROM mem S p zp ds flush ra sp K HA _ (PB + Pk) v c _ ltac:(lia) ltac:(lia) Fr Sp)
    as (Fr' & Sp').

(** * flush_pending's return (+0x2c7c), wrap 1 or 2: wrap := -wrap, a0 = (pending = 0), to the epilogue *)
Lemma tr_retA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 48) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 48) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap Y = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap Y = 2) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 63 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c7c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.pc_epiA M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflateTrl1.td_post Y) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflateTrl1.td_post Y) =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses *)
  ltac2:(KReplay.run1z (kr_t_DflA6a_K ()) [] "#@blp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Ef2f1f0O<g008JS1F!sY>Q1Ef2O8g009eS1G!s>$f3f5O3g00;?S1H!sc,5flush!sI%4O5g00<XS1I!uO%=2S1Jf8g00>9S1KQ!v\$>\S1L!vJ/Mg00?:S1Ng00?VS1OQ15Q1MO2dO3O2g00@9S1Pg00ACS1Q!t9$Q!sh&2Q1;!sk%RO1S1SO2S1TO1S1UO3Q!tT$Q1Jf9Q!tJ$!s[$!wZ$VQ1NQ!t6&V!t6&Q!t1%`S1Wp,1S!t0-2Q!xi%XO1S1YO1S1ZO1S1[O2S1\O1S1]!t;/:!t;-1!s%$!sc$^O1S1_O1S1`!tK-`!tK,Q1Wg00B=S1aQ!tQ72!sr$!vQ&bO1S1cO1S1dO1S1eO1S1fO2S1gg00BZS1hQ1M!tQ'!sZ&iO2S1jO2S1k!t$4!s%D1!s%O!t?&lO1S1mO1S1nO1S1oO1!s$QS1p!s,%qO2S1rO1S1s!w0/;!w0-!tq%!}+$tO1S1uO1S1v!w0-v!w0/gO1S1w!{5$C7S1xQ1Ig00CQS1yg00CoS1zf8O1!t$$3O1!tC&yQ!s='M!zW&EMS1{g00EhS1|g00FDS1}g00FbS1~f9O1!sL$HCS20Q!s7%Q!w`,oO1S21O2S22O2O2f9Q!~2LQ1Ef<f;f:O<Q!tO$H_S23g00IfS24!xL:1!x:@cO1S25!wG226!w\627!yU=1Q26O1S28!s\59!te<!sT7:g00KA!uy>O6S2;!vG1g00LYS2<g00M6S2=!sW$!x4&7O1S2>O2S2?f<f;O;!vV%N[S2@!w;N=f<g00P3S2Af;O1g00QSS2B!s2&S1S2C!s2&TOS2Df;O1O?Q1{!yV%g00UmS2Ef;O1Q2E!tn&O3!sG/WMS2F!sG%F!sG-!z=$2=!s?%!uP'O3O!yQ$g00Y0S2GQ!#9J$2GQ1B!s%${g00YJS2HQ24p,3RNGg00ZXS2Ip,2fxfB!|P$<!w`-1!w`0!s%0!s8/u!wv3J!x13O1S2KQ1NO3S2Lf?g00[_S2MO5Q!tK'1g00]9f0Q2MO5S2NO4!u~$!{jO@f0g00^US2Of>O1!{t$Q!#:yC0O8S2P!sQ$!#:z%0fA!wL&!#:x90O5S2Q!wn'=Q1Jf1!#4+&M!u\&RO2Q1UO3S2S!sO9LQ1XO1!sT&TO2S2U!#9k$`5S2V!xm%`US2Wg00a3S2XQ1~Q!uP&1Q1}O2!yp$aPS2Yg00beS2Zn010!s#$20000!yc/!tJ1i!tE&[O2S2\Q1JfBQ2[O2!#6N-!sS'2>!sS&]O2S2^!sS&]O2!z-'!s$,i201MpB0120O2i211R!s3$1O2f0Q23Q24Q27Q29Q2:Q!}e3Q2?f>f=!}A$Q!}<P@f?Q2Af>O1Q2B!s,%C!s,%D!vK$!}$,Q2E!s?%!|{6Q2F!sB%!|v7>!|v7!twTAf@Q2Af?!tw%!s,$C!s,%Df?!tw4?!tw>?!tw;?!tw5Q!~h7Q!~c-!}9+FQ2LfC!}7$Q!}7XDf0Q2OfB!}2'!|e3E!u=%!|I%!{~/!{a$Q!{\$Q2WQ!{R+B!{R-Q2YQ!{HA!{0%F!{01!zp%F!zp:!zk'!zf/!xAOCfBQ2AfA!xA%!s,$C!s,%DfA!xA4B!xA>B!xA;B!xA5g00dB!|\DDfCf5!#>Q&eMS2_!sY/fD!sR'fCO8!sK%f^S2`Q24!sB%fC!xq$g00gnS2afCO1!s5%iKS2b!sM'p!sM,jZS2c!tY+fD!uX$g00kgS2d!sz%g00m1S2e!xw&dfDg00n?S2fp,1pO1Q2?O3!#JL$oRS2g!u}$A!sw&0O1g00okS2hQ1@O1S2iO3O1S2jQ!sP'fFf1O1Q!s?%!#ME$i221xpB112!xj2!tP$!v21E!v2+D!v2$Q!v,%!s=$fD!{x%2afD!v$$Q!u{%E!sV&!sC%!uv-!{T'd!sf%Q!ul-EQ!ug3Q!u;/G!u;4!u65!~5MKQ2LfH!~5^I!~5%G!~5;J!~5SG!~5VK!~57K!~5N!xX1G!xX+F!xX/H!xX$G!xX+G!xX/H!sV$G!xX5H!xG+H!xX3H!xXAJ!xXG!tl+I!tl$H!tl+H!tl/I!tl$H!tl5I!t[+I!tl3I!tlAK!tlD!zDMOQ2LfL!zD^M!zD%K!zD;N!zDSK!zDVO!zD7O!zDN!x6$K!x6$J!x6+K!x6/L!x6$K!x65L!w}+L!x63L!x6AN!x6E!tW%L!tW/M!tW$L!tW5M!tF+M!tW3M!tWAO!tWB!yeMSQ2LfP!ye^Q!ye%O!ye;R!yeSO!yeVS!ye7S!yeNafN!wy/P!wy$O!wy5P!wh+P!wy3P!wyAR!wyC!tK+Q!tK$P!tK5Q!t:+Q!tK3Q!tKAS!tK@!yDMWQ2LfT!yD^U!yD%S!yD;V!yDSS!yDVW!yD7W!yDN!wm$!#;<$R!wm5T!w\+T!wm3T!wmAV!wmA!t62U!s}+U!t63U!t6AW!t6>!x{M[Q2LfX!x{^Y!x{%W!x{;Z!x{SW!x{V[!x{7[!x{N!wX-W!wG+X!wX3X!wXAZ!wX?!sh%Y!sy3Y!syA[!sy<!xQM_Q2Lf\!xQ^]!xQ%[!xQ;^!xQS[!xQV_!xQ7_!xQNdf[!wC3\!wCA^!wC=!sf%]!sfA_!sf:!x%McQ2Lf`!x%^a!x%%_!x%;b!x%S_!x%Vc!x%7c!x%P_!w0Ab!w0:fN!#WhPbfaQ2Af`O1Q2B!s,%C!s,%Df`!#Wh%g010MS2kQ24fbg011VS2l!tj&!#o{%g012dS2mg013CS2n!s8$3bS2o!vm$Afa!#oe$15:S2p!s:/O7!wO$!t'+6RS2q!t''MQ2m!s%$n!#gj$rQ!sw&B!sc%Q!sr&B!sr97^S2s!sr-!se+C!se1C!se-g018jS2t!sj':;S2u!sj%!va&1SQ2D!sX$6!sV%;GS2v!sV$!sH$!sD'4!sD%<VS2w!sA23!sA%>9S2x!wsNcfb!sh'<g01?US2y!sL$!vl&!v#&!uG&!sQ'5!z'/!}@MhQ2Lfe!}@^f!}@%d!}@;g!}@Sd!}@Vh!}@7h!}@N!yc$dQ!{W3!zT'!yh'Afc!yh/!s5&!zO/eQ!{>0!{1-d!{11d!s`6!{+:!s`0C!s`0t!s`&!zz7d!zz&Q!zu%e!zZ+d!zu&Q2w!s<2!wq%!zkOffe!sc'<Q!zf-d!zf%!s,$!u%$!sL'!zf1!ut+f!vV<e!vV1e!vV3f!vV<!s`0C!s`0t!s`&!vV7e!vV1f!v@+e!vV-!s<1!vVUgff!sc'!vV0e!vV%!s,$!u%$!sL'5!~<WlQ2Lfi!~<^j!~<%h!~<;k!~<Sh!~<Vl!~<7l!~<Sh!yx<g!yx1g!yx3i!yx<h!yx1h!yx3i!yx9h!yx1i!yb+h!yx-!s<1!yxUjfi!sc'!yx0h!yx%!s,$!u%$!sL'5!}N7j!ur<i!ur1i!ur3j!ur9i!ur1j!u\+i!ur-!s<1!urUkfj!sc'!ur0i!ur%!s,$!u%$!sL'5!|jUpQ2Lfm!|j^n!|j%l!|j;o!|jSl!|jVp!|j7p!|jSl!y<<k!y<1k!y<3m!y<9l!y<1m!x~+l!y<-!s<1!y<Unfm!sc'!y<0l!y<%!s,$C!s,%!sL%5!|-0!u6$n!u69m!u61n!tx+m!u6-!s<1!u6Uofn!sc'!u60m!u6%!s,$C!s,%!sL%5!{JStQ2Lfq!{J^r!{J%p!{J;s!{JSp!{JVt!{J7t!{JN!xX$p!xX9o!xX1q!xB+p!xX-!s<1!xXUrfq!sc'!xX0p!xX%!s,$C!s,%!sL%5!zf-!tf$r!tP+q!tf-!s<1!tfUsfr!sc'!tf0q!tf%!s,$C!s,%!sL%5!z>QxQ2Lfu!z>^v!z>%t!z>;w!z>St!z>Vx!z>7x!z>N!x0$t!wr+s!x0-u!s<+t!x0Xvfu!sc'!x00t!x0%!s,$C!s,%!sL%5!yn+wfv!tK+u!tKXwfv!sc'!tK0u!tK%!s,$C!s,%!sL%5!ySO|Q2Lfy!yS^z!yS%x!yS;{!ySSx!ySV|!yS7|!ySNwfx!wm+w!wmXzfyQ2D!u~&!wm-x!wm%!s,$C!s,%!sL%5!y8&!t3O{fzQ2Dfy!t33y!t3%!s,$C!s,%!sL%5!xxLp+01AQ2Lf}!x{^~!x{%|!x{:p+01@!x~S|!x~U!uB&!y%4!s>&!y+L!waO}f|Q2Df{!wa3|!wa%!s,$C!s,%D!uJ$5g01@n!t0C!$GS'ra!t=/p,2HH!w&%1{Q1|p,1K!sF$O2S2z!s7$2spQ!#n=$S2{!sO+Q1}p,1SO2S2|!s5$!$X`;!s++_O1S2}O!$KL3~O2S30!t2$S31O2S32!t5&20Q1}!#[n'O2!t7%!#\#+2<Q1M!$=V,2S33O2!t|'34!t|/!#QG'!sm,!#QX&!s[05!s[1s!s[3s!tJ1F!tJ-6!sm-7!sm1!#hF%O2S38!sp'!#hZ,2S39!sa+:!sa1u!sa,;!sa'!s:&!w54lO1S3<O1S3=O1S3>O1S3?O1S3@O2S3A!w&&BO2S3C!t4/g01BPS3D!yH$!ud-!s8+Q1Wg01C\S3Eg01D<S3FQ1yg01D\S3GQ2D!u}'!tv$HO1S3Ig01F=S3J!sD/S3KO2S3LO2S3M!uh+N!tW/G`S3O!tW,20!tW$!s8'!#L[$g01HkS3P!t%1QO2S3RO2S3S!t%+TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[!#6?%{Q3[!#5=OFQ2Lp+01!$Ho]p+01!$Hr$p+01B!#5F=!$HxR!sv'!#5IUF!#5I9!$I%N!vk$1{Q32Q3Z!vtPJ!vt&G!vtaH!vt+F!vt>I!vtVF!vtYJ!vt:J!vtM!vk%1{Q34Q3Y!vtPN!vt&K!vtaL!vt+J!vt>M!vtVJ!vtYN!vt:N!vtN!vk$1{Q35Q3X!vtPR!vt&O!vtaP!vt+N!vt>Q!vtVN!vtYR!vt:R!vtN!vk$1{Q37Q3W!vtPV!vt&S!vtaT!vt+R!vt>U!vtVR!vtYV!vt:V!vtN!vk$1{Q3:Q3V!vtPZ!vt&W!vtaX!vt+V!vt>Y!vtVV!vtYZ!vt:Z!vtN!vk$1{Q3CQ3U!vtP^!vt&[!vta\!vt+Z!vt>]!vtVZ!vtY^!vt:^!vtN!vk$1{Q3NQ3T!vtPb!vt&_!vta`!vt+^!vt>a!vtV^!vtYb!vt:b!vtNNQ3Tg01JJp!#OYd|Q1}Q1E!#If%Ep,1KO2O2g01Ke!t,j!sO'O2S3\Q1|!s6'Q1L!%&X$3]O2S3^!tD$MD!tD^A!tD'g01NaQ!%,`%!uJ%S3_!u[$!s9$Q!%&\/_O1S3`O1S3aO2S3bO2S3c!t\$P;!t\b20!vs+g01QX!uSdg01S;S3dQ3_!uN'e!|p$dp,1Sg01TSS3fO2S3g!s=%!#S2+33O2S3h!s='!#RZ-S3i!s='!#R<&36O2S3j!s='!#Qa0k!s='!#Q=%g01U]S3lO2S3mQ3d!#PE,!#OP$nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3t!#N>$3eQ3t!#3+Ok!#3+%h!#3+`i!#3+'g!#3+=j!#3+Ug!#3+Xk!#3+9k!#3+M!vk$1{Q3gQ3s!vtPo!vt&l!vtam!vt+k!vt>n!vtVk!vtYo!vt:o!vtN!vk$1{Q3hQ3r!vtO23!vt%20!vt`21!vt+o!vt=22!vtVo!vtX23!vt923!vtN!vk$1{Q3iQ3q!vtP7!vt&4!vta5!vt'23!vt>6!vtU!sv$!vtV7!vt:7!vtN!vk$1{Q3jQ3p!vtP;!vt&8!vta9!vt+7!vt>:!vtV7!vtY;!vt:;!vtN!vk$1{Q3kQ3o!vtP?!vt&<!vta=!vt+;!vt>>!vtV;!vtY?!vt:?!vtN!vk$1{Q3mQ3n!vtPC!vt&@!vtaA!vt+?!vt>B!vtV?!vtYC!vt:C!vtN!vk$1Ng01VkS3up-0p-0!#j\$WGS3vg01WgS3wO1g01XSS3xQ!s3&Y3S3yQ1yf1O2S3zg01YQS3{Q1y!sE%oS3|g01ZSS3}!s;'[>S3~g01[]S40Q40g01\=S41g01\]S42Q!sQ&Q3~Q!sG$Q!sB$]AS43!sB;eS44!sB7f3O6S45g01^IS46!se:^mS47!uf%_XS48!s1%`;S49Q1yQ13O2S4:g01`^S4;!x&$~O2S4<O3S4=g01aAS4>Q!sA%1qO2S4?O4g01ahS4@O7O7Q!u19Q!u+:4O6S4AQ!u#9Q!tz$Q4=Q4>g01bHS4B!s7$!tM%MO2S4CQ10Q3`O1O3S4DO4Q4@O7S4E!tZ$2hQ40O1Q4EO8g01bk!t4+41O2S4Fg01cMf0f2g01d?S4GQ2Vg01dYS4HO2S4IQ1I!s9%e9f0f2O2Q4HO3dg01ee!tS$}f1O3O4S4Ji234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!z]$6i274__p!s4%7i284__p!zy%8!zd+Q1xQ1{f1!#t9$f0!wc&K!wP$O2Q1{f2Q1|Q4KQ3bO2S4L!s=%!sT$1!sT&M!sB$!$_t,6!s+$7!s+$8f0!sU$!%S2~11!se4RO!#{C+4NO1!s$aS4Op,1SO2Q2|p!%/Q%i297__arith!wE$9i2:;liafast_de!wi%:Q1|Q30!v?$Q1NQ!#3#,Q3v!~h$Q!~p&Q3zQ!~\&Q3|!z{9!~>8!|-<5!{kB8!s+$:!{c&3@O2S4PO3S4QQ4>Q4?!{a&!}8>!|uC!so%!|R,R!|R1RO8Q4FQ4J!{G%!{;%!{2%!{&%!zz%!zrC!u0%S!zr4S!w=$!zo03@O2!zlF4O!#~Q,Q3;!s4+f4O!to%9!xM-A!xM8!xP5g01fDS4T!sA$yQ1yf2O2S4Uf!s@$bS4V!vg$O4S4W!xyrA!xyIg01g@S4X!s4$!#7f$!%b@%2S4Y!y?&2>O2S4ZO3O3S4[!yAK!#7S85O6S4\!tkB[!y\2]!y\1]!y\Ci2;4__x!#5R$;!yj:!ym'2!#5a+<f1!uc$O2S4^!yt-3!y9$^!yt52<f2!sX&!y{9;!z%9!$-7'Q38!%F3+!s>+f9O5!z349!t0%+02A!%T[Cp+02!%Bx$g01gcS4_p+02EO!%Eo$1iAS4`Q24!s;$p,1SQ3f!#Ch$!s=,!#]z/!sB4q!sB>!#^+,!sB4!#^1,!sB4!$0M&3l!#ED%!wk%|!#^7+f!zU$a!wE&2!s5%bQ3MO2S4c!$4G$!|q%dg01jUS4e!t,&Jf4f3O4!wf%S4f!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%khS4g!tu+!%ji'EO2S4h!s6$!w:$O2S4i!u0$g01m?S4j!w:,!uB-O!uB0k!y$$bQ3SO2S4lQ!th1!t`%!tZ/nbS4m!wf53!vj$m!w'5!s?0!#aw/3!$7n%3RO2S4n!sK&F!$22,3RO3!tV%!#G;0!s$/!#JtOK!#Jt%H!#Jt`I!#Jt'G!#Jt=J!#JtU!%H>U!uN&!#Jt7!%HDM!}W%!%Gl%!{{+H!}R9H!}R>H!}R>H!}R>H!}R>H!}R;4aQ4cQ4dQ!|v+M!|v1o!{4>Q!|c+HQ4hQ!|J&Q!|E%H!|E/4kQ4lQ!ssBm!v853!s?0!{|9H!{|3!{q+I!{qS!vQ/I!x$9I!x$>I!x$>I!x$>I!x$>I!x$MN!x$1p!x$HI!x$5I!x$6p!x$EI!x$;I!x$;I!x$<J!x$P!#4qOO!#4q%L!#4q`M!#4q'K!#4q=N!#4qUK!#4qXO!#4q9!%NqM!z3+K!{b9L!{b>L!{b>L!{b>L!{b>L!{bMQ!{b1q!{bHL!{b5L!{b6q!{bEL!{b;L!{b;L!{b<M!{bQ!vO/M!wg>M!wg>M!wg>M!wg>M!wgMR!wg1r!wgHM!wg5M!wg6r!wgEM!wg;M!wg;M!wg<N!wgN!#4IOS!#4I%P!#4I`Q!#4I'O!#4I=R!#4IUO!#4IXS!#4I9S!#4IUO!{I>P!{I>P!{I>P!{I>P!{IMU!{I1s!{IHP!{I5P!{I6s!{IEP!{I;P!{I;P!{I<Q!{IO!vM/Q!wI>Q!wI>Q!wI>Q!wIMV!wI1t!wIHQ!wI5Q!wI6t!wIEQ!wI;Q!wI;Q!wI<R!wIL!#3jOW!#3j%T!#3j`U!#3j'S!#3j=V!#3jUS!#3jXW!#3j9W!#3jUS!{'>T!{'>T!{'>T!{'MY!{'1u!{'HT!{'5T!{'6u!{'ET!{';T!{';T!{'<U!{'M!vK/U!w'>U!w'>U!w'MZ!w'1v!w'HU!w'5U!w'6v!w'EU!w';U!w';U!w'<V!w'J!#3-O[!#3-%X!#3-`Y!#3-'W!#3-=Z!#3-UW!#3-X[!#3-9[!#3-UW!ze>X!ze>X!zeM]!ze1w!zeHX!ze5X!ze6w!zeEX!ze;X!ze;X!ze<Y!zeK!vI/Y!ve>Y!veM^!ve1x!veHY!ve5Y!ve6x!veEY!ve;Y!ve;Y!ve<Z!veH!~JP_!~J&\!~Ja]!~J+[!~J>^!~JV[!~JY_!~J:_!~JV[!zG>\!zGMa!zG1y!zGH\!zG5\!zG6y!zGE\!zG;\!zG;\!zG<]!zGI!vG/]!vGMb!vG1z!vGH]!vG5]!vG6z!vGE]!vG;]!vG;]!vG<^!vGF!}fPc!}f&`!}faa!}f+_!}f>b!}fV_!}fYc!}f:c!}fV_!z%Me!z%1{!z%H`!z%5`!z%6{!z%E`!z%;`!z%;`!z%<a!z%Fg020=!sS$!y9++02`p+02IO5g021^S4|!#4^&!%3G-9O1S4}O2!%nh&!s%/rO1S4~O1S50O1S51O1S52O1S53O1S54!uA+!t0$2f!yp$!tN/ap+02JO5Q!tI+bQ1\Q54Q1~!sF$!sa&4Cp+02c!sa/bp+02K!sa/cQ1gQ50Q1z!sF$!sa&5]!sE&!$_H+!|'&1SQ2D!s_$O1p+01cO7!ss,d!%286eO1S55O1S56O2Q54g026l!sk,!t@&8K!yy'!t@<d!t@%d!t@/e!t@0!w8$!t0$9]!s[,!t0&;?S57p!$d,\HQ2n!%lN'1NQ3ug02<]S58g02=HS59!sG-!%2T%}!%m/&O2S5:g02=`S5;g02>ES5<Q1yQ59Q3EQ20g02>dS5=Q2nQ1}Q4G!|'$}O2S5>!tD,!%m|%!sD&!t%,?O<!$;w3!$6-%!$6%'!$3L@;!t>,@g02?FS5A!s<'!t6,B!$3l%!$3X:Q5:f0!$1C$O4i2>7!$>0%!s9$>!vT%Q58Q59!%p8+mQ54O1S5C!vR&!uZ&1LQ1tO1S5DO2S5EQ5;Q!vP1Q5=!v745?Q5CQ5D!v@&!sb%F!v;c5BQ!v'+!sy%G!u~DE!u~,!us%O!vu$mS5Hg02A:S5Ig02AVS5J!#5]$O2S5KQ2ng02B6p,1K!z]%!zB%!zb-O6S5Lg02COS5M!#6@%1}Q1}O4S5NO4S5OQ5IQ5K!v;+5LQ!s?%PO2Q!{ie51!x61nQ5!{U,3]O2S5Q!wt:!{A$5>Q51Q3]!wj&!sX%R!wjd@!wj,!sy%S!wjDQ!wj3!uO051Q!zR'3]!xf&T!uO9!uF%5R!z;&!z0fSQ5AQ!y}FT!u93S5UO@Q5HQ!xu+5!xp-V!xpi2!xp42!#5G/bO1S5WO2S5X!xxC2Q5W!}d'!sX$Y!xxo!sy%Z!veDX!xxA2!xx+5W!xx&[!xx:!uF$5Y!xxmZ!xxJ[!xx5\!xx32!xx,]!xxf!#3f&1!#8#7!~t+!#7B%!}L%^!#7oL!|c&!#7dh!~mF^!xs4!|Z+PQ!|Ih!v8'2!vO92!vO1!z{%_!vOM!z:&!vOj!|DE_!vO5\!vO,!yxf5!vJ45!vE,3]!v@&`!#7;B!v6kS!v6J`!v6=V!v6$p+02j!#Q;Smp+02lp+02k!#Q9%!&uSC!s],!&uYTp+02n!sg$Q2A!sj%1Q2B!s0+C!s0+D!s0&!&nW0!sE+!&nZ8!sE+!&n]5!sB+!&ut3!#URM3!${6%3!${6`3!${6'2!${6=3!${6U2!${6X3!${693!${6M!yPIo!xq$!yPX31!w@&A!u_&!yP&o!yP+o!yP+o!yP7o!yPAo!yP>oO!&|Fe!xB$!u?$!u:%30!u:'!s0%C!s0+D!s0&!u:4!sE%!u:<!sE%!u:9!sB%!&|aYp+03!%#|%3!%#|`3!%#|'3!%#|=3!%#|U3!%#|X3!%#|93!%#|M!xtS4!t}$!xt&2!xt+2!xt+2!xt+2!xt'2k!#WF$34!#]H+1!&Ci9!v+'!&Cl+!s8+!&8c,!ss&!&9H8!si4B!si>!&0G8!si4C!si3t!si,!#Z?8!sT$!&$i+!sR$!sI$!sE-!zD$2w!sB8!y[%x!z`R!ta&!sl+!%n0-!s:&!v-,!uM,!sX-!&DP3!}z/4!}zA4!}z>4!}zb!%/&%3!%/&`3!%/&'3!%/&=3!%/&U3!%/&X3!%/&93!%/&J!#f$$f0!{<,6!|tI5!|t45!|167!|t?6!|t46!si9!|t=6!|t46!|t67!|t<6!|t47!|X/6!|t1!sB4!|tX8!ta&!sl+!|t36!|t+6!|t+6!|t+6O!&NF:!t'$!w7?7!w747!w768!w7?7!w747!w768!w7<7!w748!vs/7!w71!sB4!w7X9!ta&!sl+!w737!w7+7!w7+7!w7+7O!&H,3!#5'-8!#5'@8!#5'=8!#5'a!%99%3!%99`3!%99'3!%99=3!%99U3!%99X3!%9993?!#5'[:!{}?9!{}49!{}6;!{}?:!{}4:!{}6;!{}<:!{}4;!{a/:!{}1!sB4!{}X<!ta&!sl+!{}3:!{}+:!{}+:!{}+:O!&Q+8!t%$!vJ?;!vJ4;!vJ6<!vJ<;!vJ4<!v-/;!vJ1!sB4!vJX=!ta&!sl+!vJ3;!vJ+;!vJ+;!vJ+;O!&KF1!#3G-<!#3G@<!#3G=<!#3Ga!%Ad%3!%Ad`3!%Ad'3!%Ad=3!%AdU3!%AdX3!%Ad93C!#3G[>!{8?=!{84=!{86?!{8<>!{84?!zt/>!{81!sB4!{8X@!ta&!sl+!{83>!{8+>!{8+>!{8+>O!&SX6!t#$!u]<?!u]4@!uA/?!u]1!sB4!u]XA!ta&!sl+!u]3?!u]+?!u]+?!u]+?O!&NM/!}m/@!}mA@!}m>@!}mbG!}m&D!}maE!}m+C!}m>F!}mVC!}mYG!}m:G!}mT!zK'B!zK<A!zK4C!z//B!zK1!sB4!zKX!sd$C!sl-!zK3B!zK+B!zK+B!zK+BO!&Ur4!s}%!tk-C!u/1!sB4!u/X!u4%!sl-!u/3C!u/+C!u/+C!u/+CO!&Q1,!|R/D!|RAD!|R>D!|Rb!%21%3!%21`3!%21'3!%21=3!%21U3!%21X3!%2193K!|RT!yu'F!yY/E!yu1G!sB/F!yu[H!sq$!sl-!yu3F!yu+F!yu+F!yu+F!yu/!tf%H!tf/G!tf[I!sq$!sl-!tf3G!tf+G!tf+G!tf+GO!&ST'!{[/H!{[AH!{[>H!{[b!%+s%3!%+s`3!%+s'3!%+s=3!%+sU3!%+sX3!%+s93O!{[T!yT$J!yT/I!yT[!w0$K!sl&J!yT6J!yT+J!yT+J!yT+JO!&Z&W!wf$!tM$!sn&K!tH6K!tH+K!tH+K!tH+KO1O5!zt3L!ztAL!zt>L!ztb!%#F%3!%#F`3!%#F'3!%#F=3!%#FU3!%#FX3!%#F93S!ztT!y6R!u'$N!x\&M!y66N!y6+N!y6+N!y6+N!y62!#g<,OO1O2!$Ov'!sF0B!sF,!y^9!#Mg,!sM&F!sM2g02CoS5aQ!&TX$!w@+3Q!so/1WQ3EQ3FQ1yQ!#9L'!sO$O2O1S5bQ!&VB$!s<'S5cO2!$QG$1!&4r&!s9$1|Q3IQ5b!wJ/!{}3P!{}AP!{}>P!{}b!${Y%3!${Y`3!${Y'3!${Y=3!${YU3!${YX3!${Y93W!{}S!z]5Q!z]BR!z]IR!z]9Q!zX/R!zXKR!zX,d!zX,!s<$S5e!zX5e!zX,d!zX:!uH-S!uHIS!uHFS!uHKS!uH,f!uH,!s<$S5g!uH5g!uH,fO!|x<T!|xAT!|x>T!|xb!$yK%3!$yK`3!$yK'3!$yK=3!$yKU3!$yKX3!$yK93[!|x`!z6$U!z6IV!z6FV!z6KV!z6,h!z6,!s<$S5i!z65i!z6,h!|V>C!w$'!twCW!twKW!tw,j!tw,!s<$S5k!tw5k!tw,j!|,;X!|,AX!|,>X!|,b!$w-%3!$w-`3!$w-'3!$w-=3!$w-U3!$w-X3!$w-93_!|,`!ye$Y!yeFZ!yeKZ!ye,l!ye,!s<$S5m!ye5m!ye,l!ye2!tN/[!tNK[!tN,n!tN,!s<$S5o!tN5o!tN,n!{39\!{3A\!{3>\!{3b!$tS%3!$tS`3!$tS'3!$tS=3!$tSU3!$tSX3!$tS93c!{3V!y</]!y<K^!y<,p!y<,!s<$S5q!y<5q!y<,p!y<3!t/8_!t/,r!t/,!s<$S5s!t/5s!t/,r!zC7`!zCA`!zC>`!zCbg!zC&d!zCae!zC+c!zC>f!zCVc!zCYg!zC:g!#6PX!xu8a!xu'!xr,!s9&!xo2!sE+b!sE&!x{%!sx5!sF&!s&$2!sf6c!sfBc!sf,!yz3d!yzAd!yz>d!yzb!&X<%3!&X<`3!&X<'3!&X<=3!&X<U3!&X<X3!&X<93k!yzT!xT1e!xTBf!xT=g!xTAg!xT>g!xT5!xk$!+Vx:!wY$O5!u#$Q1{!$}3'3jQ1WQ1TQ1LQ3>O1S5tO2S5uQ54!s?$a!$~l3:O1S5vO2S5wQ1jO2S5x!&@C$5y!#[D$!t%71;O1S5zO2S5{Q54Q5w!sR>!&:]$u!#7G$|O1S5}O2S5~!tb/p!'7l01!$y~$60!s[$6!w8$S62!to%63!to%64!tCAZO1S65O1S66O2S67Q54Q62!twD2Q1^O1S6!+q#$69O1S6:O2S6;!u#%!ty%VO2S6<!ss:5!t?$=!uW,6<!u1&>!u1&?!tUG1!$r4$6@O1S6AO1S6BO1S6CO1S6DO2S6E!xE:!tk$F!tA&G!tA&H!tA:3@O2S6I!v<$F!teGmO1S6JO1S6KO1S6LO1S6MO2S6NQ54!&k~'!uVI8O1S6!#`C$!w4$PO2S6Q!uM-\!u<&R!u<&S!%/o,!s|25|!sj%TO2S6UQ5!$S;+!$G/0!s$'!to0kQ!|3%!{\4kQ!{I:kQ!{%%!zE4kQ!z&:kQ!yZ%!yN4kQ!yC%!y,4kQ!xR%!x'4kQ!wx:kQ!wM?kQ!v{%!ve1kQ!vME!#9jN41!#9j%n!#9j`o!#9j'm!#9j<40!#9jUm!#9jW41!#9j841!%=XM!w;'m!z/;n!z/;n!z/;n!z/;n!z/;n!z/;n!z/;n!z/;n!z/@n!z/8n!z/G!sm/o!v2;o!v2;o!v2;o!v2;o!v2;o!v2;o!v2;o!v2@o!v28o!v2D!}9P5!}9%42!}9`43!}9'41!}9>4!}9U!sv$!}9V5!}9:5!}9U41!yl:42!yl:42!yl:42!yl:42!yl:42!yl:42!yl:42!yl?42!yl742!ylE!sk/3!uo;3!uo;3!uo;3!uo;3!uo;3!uo;3!uo@3!uo83!uoB!|[P9!|[&6!|[a7!|[+5!|[>8!|[V5!|[Y9!|[:9!|[V5!yQ;6!yQ;6!yQ;6!yQ;6!yQ;6!yQ;6!yQ@6!yQ86!yQC!si/7!uT;7!uT;7!uT;7!uT;7!uT;7!uT@7!uT87!uT@!{}P=!{}&:!{}a;!{}+9!{}><!{}V9!{}Y=!{}:=!{}V9!y6;:!y6;:!y6;:!y6;:!y6;:!y6@:!y68:!y6A!sg/;!u9;;!u9;;!u9;;!u9;;!u9@;!u98;!u9>!{GPA!{G&>!{Ga?!{G+=!{G>@!{GV=!{GY!'ms94A!{GV=!xs;>!xs;>!xs;>!xs;>!xs@>!xs8>!xs?!se/?!tv;?!tv;?!tv;?!tv@?!tv8?!tv<!ziPE!zi&B!ziaC!zi+A!zi>D!ziVA!ziYE!zi:E!ziVA!xX;B!xX;B!xX;B!xX@B!xX8B!xX=!sc/C!t[;C!t[;C!t[@C!t[8C!t[:!z3PI!z3&F!z3aG!z3+E!z3>H!z3VE!z3YI!z3:I!z3VE!x=;F!x=;F!x=@F!x=8F!x=;!sa/G!t@;G!t@@G!t@8G!t@8!yUPM!yU&J!yUaK!yU+I!yU>L!yUVI!yUYM!yU:M!yUVI!wz;J!wz@J!wz8J!wz9!s_/K!s}@K!s}8K!s}6!xwPQ!xw&N!xwaO!xw+M!xw>P!xwVM!xwYQ!xw:Q!xwVM!w_@N!w_8N!w_7!s]/O!s]8O!s]4!x<PU!x<&R!x<aS!x<+Q!x<>T!x<VQ!x<YU!x<:U!x<VQ!w?8R!w?4!wU%!uh&!v4$!t@$!tn%!s^+TQ1WQ4h!#v\0n!#vT+VO2S6W!%|T$ECS6XQ1<!u3&V!,VD,3O!,VD%6Y!u8$5!t3>6L!t%%ZO2S6[!uA$!s|7V!sw&\!swD!#xb'3<O1S6]!u4,^O2S6_!t1;5D!t1&`!t1D!%+U$S6aO2S6b!u&<v!sw&c!u&M!#}9$d!u&,eO2S6f!t1<LQ60!w3+g!w3EC!s|%hO2S6i!s|>1Y!s|+j!u4J!,es+S6kO2S6l!t-?1Q1XO1S6m!t6+n!t6D5!t0$S6oO2S6p!v2?8!s|+q!u4G!+=+&S6rO2S6s!t%<`!s|&t!w0E9!sw%uO2S6v!v$?d!tz+w!w0J6m!w0,xO2S6y!t->25!t-+z!u+E!w$&{O2S6|!w$?A!s|+}!s|&!sy;!sw$~O1S70O2S71!s|?!v&+7!#5Q$!#wu5O!#DKR!'~v%4!'~v`4!'~v'4!'~v=4!'~vU4!'~vX4!'~v94Z!#9<UVQ6W!w^3XQ!#7d7WQ!#7L4YQ!#7>7WQ!#6l4YQ!#6^7WQ!#6F4YQ!#687WQ!#5f4YQ!#5S7WQ!#5;4YQ!#5$7WQ!#4^4YQ!#4C7WQ!#4'4YQ!#3p7WQ!#3S4YQ!#3E7WQ!#3,4YQ!~r8WQ!~P5YQ!~=8WQ!}}5YQ!}j5WQ!}O5YQ!}<B!t7/X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,9X!y,6Z!y,6X!y,6Z!y,@!#7AO!+3C%4!+3C`4!+3C'4!+3C=4!+3CU4!+3CX4!+3C94^!#7AUZ!|g6\!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g9[!|g6]!|g6[!|g6]!|gA!t5/\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX9\!xX6^!xX6\!xX6^!xX>!#6?O!+>f%4!+>f`4!+>f'4!+>f=4!+>fU4!+>fX4!+>f94b!#6?U^!|:6`!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:9_!|:6a!|:6_!|:6a!|:?!t3/`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'9`!x'6b!x'6`!x'6b!x'<!#5=Of!#5=%c!#5=`d!#5='b!#5==e!#5=Ub!#5=Xf!#5=9f!#5=Ub!{e6d!{e9c!{e6e!{e9c!{e6e!{e9c!{e6e!{e9c!{e6e!{e9c!{e6e!{e9c!{e6e!{e9c!{e6e!{e9c!{e6e!{e6c!{e6e!{e=!t1/d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV9d!wV6f!wV6d!wV6f!wV:!#4;Oj!#4;%g!#4;`h!#4;'f!#4;=i!#4;Uf!#4;Xj!#4;9j!#4;Uf!{86h!{89g!{86i!{89g!{86i!{89g!{86i!{89g!{86i!{89g!{86i!{89g!{86i!{89g!{86i!{86g!{86i!{8;!t//h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%9h!w%6j!w%6h!w%6j!w%8!#39On!#39%k!#39`l!#39'j!#39=m!#39Uj!#39Xn!#399n!#39Uj!zc6l!zc9k!zc6m!zc9k!zc6m!zc9k!zc6m!zc9k!zc6m!zc9k!zc6m!zc9k!zc6m!zc6k!zc6m!zc9!t,/l!vT6n!vT9l!vT6n!vT9l!vT6n!vT9l!vT6n!vT9l!vT6n!vT9l!vT6n!vT6l!vT6n!vT6!~7O52!~7&o!~7`50!~7+n!~7=51!~7Vn!~7X52!~7952!~7Vn!z6550!z69o!z6551!z69o!z6551!z69o!z6551!z69o!z6551!z69o!z6551!z66o!z6551!z67!t'-50!v#62!v#850!v#62!v#850!v#62!v#850!v#62!v#850!v#62!v#550!v#62!v#4!}5P6!}5%53!}5a4!}5'52!}5>5!}5U!sv$!}5V6!}5:6!}5U52!ya64!ya93!ya65!ya93!ya65!ya93!ya65!ya93!ya65!ya63!ya65!ya5!t%/4!uR66!uR94!uR66!uR94!uR66!uR94!uR66!uR64!uR66!uR2!|3P:!|3&7!|3a8!|3+6!|3>9!|3V6!|3Y:!|3::!|3V6!y468!y497!y469!y497!y469!y497!y469!y467!y469!y43!t#/8!t}6:!t}98!t}6:!t}98!t}6:!t}68!t}6:!t}0!{1P>!{1&;!{1a<!{1+:!{1>=!{1V:!{1Y>!{1:>!{1V:!x_6<!x_9;!x_6=!x_9;!x_6=!x_6;!x_6=!x_1!s}/<!tP6>!tP9<!tP6>!tP6<!tP6>!tP-!z/PB!z/&?!z/a@!z/+>!z/>A!z/V>!z/YB!z/:B!z/V>!x26@!x29?!x26A!x26?!x26A!x2/!s{/@!s{6B!s{6@!s{6B!s{+!y,P!,]O%5!,]O`5!,]O'5!,]O=5!,]OU5!,]OX5!,]O95F!y,VB!w]6D!w]6C!w]6E!w]+g02EmS73Q1y!'\O$5CO1!ug$!wuN!,^P%5!,^P`5!,^P'5!,^P=5!,^PLf2!whU!,^C95!,^CJi2?1z!s3$?Q!'Tm%!t2$2Vg02FKS74f1f0!+uO%Q20!+`I%75!%bD$Q20!sF%S76!s]%Q74!sJ%!sX$!sL%S77Q75!sF,3!+vI'!sF%g02Fh!sn%f0n20!uo'1!up$000i2@1m!tt$@i2A1n!s1$A!u#&7!+ez$@!s+$Af!'O^$z!yu$O!'J'&!uQ&!s%&g02GHS78Q3wg02GhS79g02HTS7:!sD%I=S7;!s1&f!s-%JGS7<!'\i&7=g02JeS7>!x'$!'_L&S7?O3Q!s;&nO2S7@O3g02KNS7AO2S7BQ!tC$Q!s/~!s/I!'EQ%O3!s$A!'Eq+TQ1y!s+6!+p%$5O2S7Cf5!'F@&O4S7D!s5/f5!sV03O2S7E!sG/O4f!t32U!sf>4O2S7F!t>1GO4O4!+q@Z!+p~E!+pp$^O2S7HQ4<O3S7IQ4>!s?'9O2S7J!'H['!swE7JQ4PO3S7KQ4>Q7H!+qL+!+p;&!u:sg02L:S7L!uE-XO2S7M!s4'tO2S7NO3S7OQ!s-%P!tj$!uMI!u?&O!u?~yQ!t`&H!t`II!t`S!'hcESO2S7QQ5AQ7N!tT'!wxw:g02L]S7RQ!'i^,!sXAQ7RQ4C!ud5!']7F:!s]'8!s$'!+~+E;i2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__x!sV%DQ!#7$0Q1xQ!+ri$3!,,o$7Sf4O!+wD&4!%l%$7Tf3O2O2!sS+Q1Q!#92$S7Uf2O2f5!sY+5!sY&VQ7U!sZ44!#3x$W!s,%X!s]0!tL%YQ7W!s]$20Q1!tY&xQ1IQ1yf!/Uu$!'>R%!s8'MO3!sT&}f5O!+y4+!s+;!+yL0B!s+$C!s+$Df0!$vU'!#?Z$!#?L'z!#?B%p+02Mp+02Op+02Qp+03Tp+05=O:!'U1$!s+$:O3i2E1H!s3$E!#<\'!#;U+CO!#=,&Q73Q2VQ4HQ2!,ijO5!&g[%5!&g[&!s@%!/Lw%!/Ru-!%on'!s+'!/RO77Z!$kd%[f!/R4%7\O4S7]!#BmVIf0Q2VQ1Cf2g02MDS7^p+05Gg02NcS7_!u|&G!tJ$2S7`!s4$!#BD1!#CL:!&i7O!t5&!#CTT!&i295!&i26S7a!#CW8F1b!s3$F!#A27!s%,!#>K%9Q7:!s5$>!~m$!t$$b!s:1!vM$cQ7@O3O3Q!#@Y$d!sf'!s/[!#?i9!#?YC!#>2%f8!#>K%8O2S7eO4f8Q7FO4f2!sN:6O2S7f!#?Q6!sO+7CO4f3!#@o57O2S7gf8!#?x,!s2-!#?`G!#7&A!#?0+dO2S7h!#9QJ!#@HE:Q7hO3Q7R!s7'Y!t9'1!#FN'iO3S7j!#:n~!#A|,3<O2S7k!#A|%l!ur,60O2S7m!#A|Nm!#A|%nQ4>Q7k!#;C'S7o!u=}!#Az-6@O2!vn'cO2S7pO3S7qQ!s-%r!te$!uHI!u:&q!u:-s!#Azwr!vJ0!sSBl!tc4t!zS`!#Ar%p!sw&S7u!#@6H4:!tW$j!#@63!#@8H!#@0$!#@$$!#?x$i2G4__x!sF%Gi2H4__x!,8z$Hi2I4__x8!s4$!&<X$!s%8|Q1}!~{%v!#>Y$Q1Wf1f8O2!,4T$3!#7s$!#@z&7!#?T%w!sH%!s:$8!#@G%xf7!#7|$y!#@I/7!#4f$zf6O2f9!s\+9!s\&{Q7z!s]%|!s]08!td%!tk$!s]0!tO%~Q7}!s]$80!#A$%8O2S81Q1|f6!tx$f8!#9S$!#@eA!#@kC!s+$G!s+$H!s+$If0!&9I'5!-7`$!#A483K!&9]7!sZ%O2!+6=$Qp+01U!#AV6O>!#AQ-Q1|!sq6D!sq'Q3LO2g02O@!#=T%E!#=T%g02ObS82!xL'!sC/3!#>'+!sU'S83O2!s=,F!s=&Q2VQ!sj2G!sj+!#B\M!&z\%5!&z\%7\O4S8!#]QWMf0Q!#AU$KQ!#AP'K!v,&<S85!#A=9NO3S86!#A@Ff3!uX$!#Gb&!#A5G!&zd95!&zd+S87O!#]f?f1!w,0H!w,&S88!#IG'!ud&IO!/zM,S89!sC5MO3S8:!whPP!wh&M!wh/;!whWN!wh+L!wh,L!wh,!#F#:OO3S8=!wh?!uk'1S8>O3S8?!wP6P!wP:P!wP-@!wPAp+05@!vs0J!w81Ag02PES8B!sH,K!#fJ$1IQ1?Q3x!/cI$8CO1S8Dg02PaS8E!#gM%MQ1wQ50O4g02QgS8FQ8Cg02RIS8GQ50f!+F{$!#QP$?S8Hp+02Y!tM'f0O6S8IQ1IQ8DQ!sz+L!sz'S8JQ!sx$Q!ss$!u++!sy$S8KQ!u'&~!w[&!u'&!sr/NQ1]Q54O4!so-4!td1p+02[Q1}f3O6S8L!sh3M!sh7!#Jr$!tT$Mg02SFS8Ng02SgS8Og02U5S8P!tP'g02VAS8Qp+05Qg02WKS8RQ!#Ip$1yp,1S!s0%Q1T!s9'!%NA$!s=&!#7>&Q3vQ1y!#Hy+S8Sg02WhS8TO3S8Ug02Y5S8Vg02Z>S8WO4S8XO3S8Yg02[HS8Zg02\VS8[g02]dS8\g02_2S8]Q2m!s%f5!y7$^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8ug02`@S8vQ1fO1O2S8wQ1iO2S8xQ1q!tl$nO1Q8vQ1}O1O4S8!wB$!wp$aNS8zg02b\S8{g02c<!sN'!sV/|!sV%Q8ZQ8uQ1fQ50!sE$!}y,}O4S8~!sM'zQ!ss%nS90!sv,}O4S91!sJ'|!tR+d`S92g02enS93Q!wU%!uP$94O1S95Q6PQ6TO3S96Q93!tP$[Q1LQ6BO1S97O3S98O2S99!tt,!s[%54Q8\Q8[!s+$u!tW$[!v?$9:!v?%9;!s;$qO1S9<O2S9=O4S9>!sn&92Q93Q9;Q1q!ua$1Q1p!ud$9?O3S9@Q!tE%A!tE-;!w799B!ul2!vh'[!tr$!sN,CQ3vQ8OO1O3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9Mg02g:S9N!},'!|g$2~Q1gp+033!,[r'Q1!,a>W3!#H2T!#P^%!#`b&S9OQ45O7S9P!#H:'9O!,_vHS9Q!,Y+&!&[=%f0O2S9Rf!x=$S!s:&!s3$T!#D?37S9Uf0Q3!#Ca$+04:O3!#Bu-S9V!#WK%!+A[f<!#L@'!+4z9!-cE%~O2!+5&&!s+$>S9W!#Xz+!wiVE!#L1I=!w]$!,nC$CQ10Q6KO1O3!#LA'!wWAS9!,`:$LQ1|Q4M!-;{+!sl$!#H|-!sS$Yf0!w<&3?O2!w<1Z!ueH!z9W!#Ne$!,h=11fO2S9[O3S9\!zR+]!soA9\!xB$=!#iE+!v;@!z`+f0!,``$!tB%^O2S9_Q20Q9^Q4K!vD&126!v;%O1!v61`O:Q2GQ8CQ8!-ee$!#=$0OQ!0Dd%2hVS9aQ!#<I$RQ8UQ8VQ8WO4S9bQ8xO2!,ax$!'xG'!#=Z&!|J%c!#go&g02i`S9df!}H$aQ9b!#4A'2O3S9eO2i2J2bs!uZ$JO2eQ!#=t+Q8XQ8yO4eS9fQ8NQ8OQ8YQ8|Q9LQ5>!#BW%9a!sM$!s{'S9gQ9gO3!sn4|!sn$h!sn-~Q9Kg02j]S9i!#@a+g!#AD,!#B''1Q!$&n%!s>'y!#C}&!#BL'!#A$%!~KhBQ!#o{0!~K:!tQ0!#EN+!~X1g02l1S9j!sN,!|c$2<Q1VQ3EQ50O1S9kO2O2S9lO2g02lQS9m!sV+9l!uJK!#7n[!#r^I!+Zv%!#3d,1:!#:m$n!|RD!#8''!#Fh+!+I2-!v3%5vO2S9oO2!#6=2O3O6S9pO8!|JF!{M'uO2S9q!}\$O1Q50O4Q9cO3S9r!zx'!{|0}!#K;$!{n<~O4e!z{,91Q9JQ4Gg02m4S9sg02mZO2S9t!~h$g!{}'}O2!sr591!sr08|Q9IQ!|%/99Q9H!#jz5!#jn74~O2S9u!s:02rO2S9v!#jn/9w!sf&!s/8!#jJ'S9x!#jEI7Ff4!$%V,9y!s5/f2!sA/z!#j/+!#j%%4!sk'E!s\/!$&@~!#he$<O3S9{!$#[S4Y!#b}+9|!#fv~!s2$:Q7HO3S9}!s-&~!u#T9}!u#,:0!u#w!tc%!v7+!sSB{!tc41!#fcf!$',&S:2!#AX+!wDfQO3S:3!#?C%6TO2O3S:4!#?_,!,z]&1[O2S:5!#BA'!zFK!sc$97O2S:6O3!t#,!tC,P!tC%7!vQ-!#h^[Q!#3L-!#fD$4Mf3!#f4'3Q3@O2f!&|l%!#fd,1f3O2S:9f3O2!$%u&7TQ:9!sP4!sE$S::f4O2!t$'7SQ::O!$%'+5O2S:;!$%o0!$-n$:<!w+$S:=!$%j$!vu%>!$%|,97O2Q1WQ:<!v9$S:?O!#ge@!#gY7!$%@0!+mJ,+02Vp+02Xp+02Zp+03]O8!#CA-!u+,!#8%$9!uC$@!u,$!s<,8uO2S:A!u6&B!u6'Q:A!x[&C!s4$@!xM%!#8j69!#9^0>Q9GQ!#AV,!%{A&Q6Sfl!#AL%6SQ!#AG'6S!#AB+S:!+r7&6!w&$EQ9j!sS$!#?h14O1S:FO2O2S:GO2S:HQ9mQ6SQ:Gg02n@S:IQ1\!&u1$:J!/od&yQ1V!#d$$:KO1S:L!s<'\Q1W!t+&!&sL%!s_$MO2Q9j!s6,N!#]=$1000S:Og02naS:P!sF,Q!#Mc%!s4%R!#?#+:N!yg%:N!sB$!xs'S:Sg02oHS:T!sk,U!sk$!tv$2S:VQ1!/3$$V!sk%1|!sk$}!sk/Wg02ooS:X!sk,YQ:K!uS&:M!ui$!sS'Zg030US:[!sS,\!sS-NQ1\!sS,]!sd$!s=%yf5Q4GQ9sg031;S:^!u`'O2Q:ReS:_O1S:`Q1{Q9RQ20f0!sD&S:a!#UE'!-,C,!#>cB8`O2S:!$&S08_O2S:c!s:1^O2S:d!s:&9vg031\Q1yg032E!t/$VO2Q7@O3S:eO3S:f!#>k%7AO2S:g!tL:aO2S:h!s:';!s+$=Q:cO3S:i!$+804O2S:j!s:'!tl'9uQ!t>%k!$'L'!t@%l!t@3!t5+!t#,b!sb$!s[-m!s[&!t~+!s/,!sA+l!sA3!t0,!ve'!vZ,?!t03n!sm4m!smE!um5!v2&0O2S:o!ux&p!ux2q!t0'q!u:=n!$Guf!#C@%6!$/'$6!sC82Q7f!sC%!#CY+f!st77C!sK/!s23!#DI&!sn0O4S:r!#]c}!$&K$!vr$s!#?='t!saA:s!+v;+!~^%u!#=F,v!#@qB!s=9g032nS:w!u@U:uQ7RQ5@!tR'6S:x!#\$I!#A7$pQ:5O3S:y!$1C,X!t$&4:O3Q:sO3S:z!t/'8S:{!#G4}p!#I#$:|!wg-OO2S:}!#BMM:}!$18$:!#Gl$p!wg,;0!#I@~!s+$HQ7MO3S;1!s-&2Q4>Q!u5J!u#%;1!u#-3!u#w!tc%!v7+!tcB|!tc44!#I@_!u\%!-B/+;5!sua|!su26!#K-fM!su+!$9rD!#cZV;!s+$OO2S;8!v~0!tlBH!uc29O7S;:!tqw!#5{$!zx+S;;!-Gl:8O6S;<O7!tT}!$7B+;=!tT;9O6S;>!$Pr-!#8h\!#h:'?O3S;!-J}&S;@!|fB?!#^n0<O3S;A!|G-B!$8r-!$8|b!s+$G!s+$!-Jn7!s%/!#pw&5O2S;CQ20f5!#ET'Kg033RS;D!#F6%;E!#FM&>!#IO'f2O2S;Ff7O2S;G!#Fa';H!#M<%7Yf6!#Nz'6!$8X$;If5!#PD35f4O2S;Jf4O2f7!sY+7!sY&KQ;J!sZ46!u,%L!s,%M!s]'7wQ;!-[V'7{!-[h$;N!s4$~!s4&OQ8!,Lw$|Q4OQ1Qf:f!#R$%|f:!sJ&PO2!v?,=O2S;Qf?!s:%;QfA!sD-Q1Wf;!'@j$;R!#KZ$;R!#cQ&zO2S;SO!$:AL!s+A!$:_H!-O2+31Q3Bf3!$:X8f4f2f9p+02^p!,Mw&bp+03Fp+03Gp+03ep+03fp+03np+04BOC!#Rk-i2K2H!#ex$Ki2L1r!s1$Li2M1q!s1$Mi2N2H!z|%Ni2O2H!#r~$Oi2P2H!#oz$P!sf%!s+$EO3O6!#f]N95O2!#SK$1!$-@$!#oZ+!#fW09=!#fW@9>!#Sw0AQ9Fg033oS;!0SH%~!#|]'\!#R;$!s6$9!{b$Up+03S!s'$!#uG~!#uG-:5O3S;V!#43'W!#43AV!#u<a[O2S;XO2S;Y!{H$X!#u<D;!#xLH;W!tZE;Y!t6?[!w;I!#C4D4:Q:6O3S;\!w2$!vL'!vJF|!vE%97O2!v7$!t}?]O<!#\53;O2S;^Q9?O2Q!#[w&!#[l$;!-[+&!zs6A!zs1BQ9EQ!$+N5\!$+N$9VQ9WQ9ZQ;Z!#yuG!|I';O!#y]5!|w$9e!|`>B!#oE3D!#oE0!$/1'!#]p-!,YI%}Q1}f0!#x>&}!s+$!#\F$}!#x4q@!#MB/!#x4B}Q1}!#x&2S;_Q9jQ1}Q:GO2Q9m!s1%!#wV~!#wV$@!#DLG!$-3$!#?X,!#wCE}!$gZ&Q!#:[$!#w-4!#7LIqQ1[!#7D1!yK@CO4eg035QS;`!y>%O2O6!s$/S;a!s1'g0362S;b!sh/!$6;%yQ9MO3O4S;ceQ;cg037?S;d!sB$!t@'OQ9bO3S;e!s[&9CQ!$7&1!$7<'!$7i'!$8I+9!sS4!$:W'~!sA38y!$7\+O3S;f!#Yg2S;gO3S;hf0O4Q!uG+OQ9bQ;hO4S;ieQ;ig038SS;j!zK$=!$Fh%SQ2RO2S;kQ!/W8&!sD16\O2S;lQ1]O3S;m!sG6tO2S;nQ1sO3S;o!sG6cO2S;pQ1wO3S;qQ3uO2S;rO2S;s!$Ge$JQ;jQ;mQ;sp+05I!s4$oQ;rp+05H!s4$qQ3up+05GQ1N!#Zd$!%-I%!t8$;kQ1PQ!$-g'S!$-g-;tQ95O2!$NH0;l!sW&;tQ9:!sD4n!sD,8\Q8xQ9<O2S;u!sO4p!sO-w!sD&3u!#6l$O2S;veQ;veg038nS;wQ;t!tm%78Q5J!#d>$:<S;xO2S;yQ!,[_$;xQ1MQ95O4Q78Q!s=0VQ9:!s=6`Q;u!s=6vQ8wO4Q3vQ;!$FR-;zO3S;{eS;|Q;{Q;jQ1{Q2|Q20p,!/vF5!s%~!s%Q!-{7d!s$GS;}O1S;~O2S<0O2S<!#I_$!#5/'TO2S<!#52$TQ!sM%3O2S<!zK%{Q3\!vg$!$J}%5WO2S<5O2S<6!sG';Q2!#sD+!si&7O2S<8!|#%<9O2S<:O2Q;jQ2|Q<0!#8W%9QQ!$?K1=!$?K0!$B_y!-|`B!$>'31oO1O3S<;!#E3&<<O7S<=!#ayI:!#d:+!v<%>!sn+?!$CRI<@!$CR'!-|A$4K!/yx$<AO2S<BQ20f!wB'C!#M337S<Df0!/%L%!w-6O4Q;jQ<4Q<:!s/$2Q<!$F{01!#pM39v!#lR+!$/t,!$/V,<E!#jS8!#j0'!s6&U!$/9-!#j4$!$/G'<F!xRC!#\fx!#\[$!$%,+M!$$V'S<GQ4AO7S<H!xlI!#[f%!sf,I!#WqO7!wH,!#~j$1O2S<J!}w&!#T[$1f!xx$K!$#G$S<L!~:'Qf2!$#,$<M!#Su3!-{31f0Q3cp!0-1&p+03`p+03a!-zr2!}G~!}G=:Q4>Q!}4+O7S<N!wCI:3Q5AQ!|~+!|{KO!|{1f0!0%:&<P!wL$Qf1!vv&Q!}&$!}#7Rf0Q2z!vl'4A!}$86Q<9Q;jQ3\Q<5!#5l2^!#6t&p!+6,$!wO~!wOP!,cI'!%3oJ!#5W$!,]G'!wLKS!wL43]O!$/[$f!,bt$!w>7Tf0Q3\!vY>!wA&8Q3u!wA$;Q<7!wA3!+v:,+03i!wB~!wBMQ!{k2!wB+!#9;LU!#9;2!01S&Q!#9'8Vf0!/5m-!v&6O4!#F=2!#??%g03;JS<W!#F?%T!#F?-<XQ8tO2S<Y!#Mk$<Y!|T$!#ax%!#@$&<WQ<XQ94O2S<Z!sO&Z!sO=2mQ94O1S<[O2S<\!sW&\!y>$!sW;<[O1S<]O2S<^!sW&^!t0'!#Fs,<_eQ<_eg03<TS<`Q<X!#Fn%5<Q1yO2S<aQ5M!,fy%8tQ;~O4S<bQ78Q!s@/94!s@&c!s@3<[Q5!v7$d!s@4]!sZ&eQ3vQ<aO1S<!#MB'S<gO2S<heS<iQ<h!zV%eQ3ueS<jg03=cS<k!wG&U!wG-Q<fO2S<leS<mQ<lQ;jg03?2S<n!#M}%S!s[&V!w|0oQ5Mg03@@S<pQ2VQ93Q!$d\$9?O3S<qQ8{O4S<rO4S<sQ1{Q!sv-!sc$Q!s^&8!sP&tO4S<u!sP?6!sP&vO4S<w!sP?@!sP&xO4S<y!sP?!$d<$fQ97O3S<zQ4HO4S<!sc$|!#F/%}O2S<~O2S=0!#F4$!#<>%rO2S=!/?x%Q1k!#]3$;SO2S=2g03ALS=3!$zH2!+]z%S=4O1S=5!sq&3EQ=4!s>%6Q=3Q3HO1S=7!sD'IO2S=8g03B1S=9!++`'=:!tX'\O2S=;!s4'!sB$<!s4&6R!#>&0S==g03BbS=>Q1M!$fC$=?!$8S&MO2S=@!so'i!#X4'!sz%A!so1B!sN'!s\$CQ3ug03CJS=D!t$%f1O3pB!%Te$Q2HapB012QS=EQ!sS$Q=<!#3l,QS=FQ!tb%2!v#$GQ!tW+2!$Q}&}Q2!#m@1S=H!st'!tD$21!tD,!t>'I!sH&!ss&!$_G0QS=J!tF&3aO2S=K!tF,3a!tF+!/=p/!tF$L!tF03a!tF5M!tF0!/>Z1QS=NQ=9Q!+7Y&=O!ww'2O2Q!x,,3!tF3P!s\$!+4i%=Q!sN'F!s\0G!s\3RQ=9Q!+:^&=!$fl%Q5w!s\/5x!s\3TQ=9Q1g!s\&U!x^'gO2S=V!s_,1k!s_3W!ts$!+7y%=X!te'<!ts0>!s\3Y!#w12!#aR3!$6,;3Q4U!%=J$!$57'!$5f7E!sI/S=Z!sX0!s2-!$S#D!$%]V!#{o-7pQ9[O3S=[!#c+&!$&_^!t$&!#Q\-!2#5&O3S=\!t239OO8S=]O8S=^!#MIY;;Q4\!$$N[!$#y<6O6S=_!t#-;@!#~/W!#}u:!zq%Wf1!$h%$=`O2S=a!zV+f2O2S=b!zR'c!s/%!#>m'f3O2S=d!$Nd${Q=d!#}Y'!s{$!+BW$O!#zl8!#z<6!#z&1!#z$/Q1kf2p+048p+04L!$M@&i2R8__sat14!#NM$Ri2S!s8'6!s8$Si2T!s8'7!s8$Ti2U!s8'!sn%Ui2V!s8'!#CF$Vi2W!s8&5!#iG$Wi2X!s8'!#q\$Xi2Y!s8'!#zK$Yi2Z!s8'!w^%Zi2[!s8'!wj%[i2\!s8'!u&%\i2]!s8'!u&%]i2^5cstr!tI%^i2_4cst!#{{$_Q:IQ1g!$><$=eQ!$Lv+g!$Lv0!sI'f!$Lv%!s6'g!$Lv,=hQ:P!sA,iQ!$Lf-=g!#8C$=g!$Lf0=jQ:T!s[,kQ!$LV-=!+qp%=g!$LV0=lQ:X!s[,m!$K|+=f!$LQ-=nQ:[!sN,o!sN-gQ1g!sN,p!s_$!s=%yQ:JQ:OQ:QQ:SQ:UQ:WQ:YQ:ZQ:\Q!$Lv0Q:IQ6F!t+&q!v\,6F!v\0!sI+r!v\%!s6+s!v\/tQ:P!sA,u!v\1s!v\&s!v\2vQ:T!s[,w!v\1!+\o%=s!v\2xQ:X!s[,y!v4-r!v\0zQ:[!sN,{!sN-sQ6F!sN,|!s_$!s=$!v2&<!sZ&}!v2-<!v21!sI'~!v2&!s6&>0!v2->1!v2$!sA'2!v20>0!v2%>0!v21>3!v2$!s['4!v20!s[$1|!s[$!v2/>5!v2$!s['6!ub-~!v2/>7!v2$!sN'8!sN,>0Q6<!sN,9!s_$!s=$!v2&2!sZ&:!v2-2!v21!sI';!v2&!s6'<!v2/=!v2$!sA'>!v21<!v2&<!v22?!v2$!s['@!v21<!v2&<!v22A!v2$!s['B!ub-;!v20C!v2$!sN'D!sN-<Q6!u0-E!s_$!s=$!v2%5w!sZ&F!v2,5w!v20!sI+G!v2%!s6+H!v2/IQ:P!sA,J!v21H!v2&H!v22KQ:T!s[,L!v21H!v2&H!v22MQ:X!s[,N!ub-G!v20OQ:[!sN,P!sN-HQ5w!sN,Q!s_$!s=$1yQ:`Q:af=Q:_O1S>!u;,f8O2S>SQ20f8!u<&S>TfE!sO&U!sO,@O2S>VQ20f@!sO+WfM!sO&X!sO,!v4%f!v3'S>YfU!sL&Z!sL,P!sL%P!sL+[f]!sL&\!sL,X!sL%X!sL+]!$[,V53O2S>^!s:'!$Y_&7bO3Q!$Y1$!$V3$>_!sf&>_!$Up-S>`!#FP'!$Sq[:tQ;<O7S>a!#B_B!s=:!$QiJ=[Q7RQ!$QB->b!tAC!$MWD!$KED!$JpD!#l[[;>Q;9!#c5K!%/%09?O2!$m`$!$+`'S>c!$E++S>d!$E3~!$E3-;Cf6O2S>eQ!$Dk'!$lD$fO2S>fQ!$Da+!$D^&X!#F'&;I!%oN&1|Q;!/x6$!sH$w!s1%!#ms$!sS${f=Q1|f8!/ip%!|W$Wf7!#X<+!t1%!s+;S>g!s;2!$BBR!#o?$3_O2S>hQ20f[!#4Z%if[!$BW9\f2fap!,I6%43p+044p+04Rp+04SO?S>j!wU$!#c=%!s+$Ki2`2H!#Es$`i2a3H1!#E_$ai2b3H1!s@%bi2c3H2!s@%ci2d3H2!s@%di2e2r!xU%ei2f2q!s2%fi2g3H2!#HB$gi2h3H2!#Ha$hi2i3H2!#F|$i!sk'j3H!yC&ji2k2r!yU%ki2l2q!s2%li2m3H!yn&mi2n3H2!#HY$ni2o3H2!#Hx$o!tr'p3H1!u`%pi2q2r!sR%qi2r2q!s2%ri2s3H1!tr%si2t3H1!tr%ti2u3H1!tr%u!s+$bi2v3H1!tr%vi2w2r!t?%wi2x2q!s2%xi2y3H1!tr%yi2z3H1!t:%zi2{3H1!sM%{!s+$ai2|2H!tq%|i2}2!#Iy%}i2~2q!s2%~i302H!tp$30i312H!to$31i322H!tn$3!t/%`i332H!tm$3!tN%L!s+$M!s+$N!s+$O!s+$!$GA04!#<x+!$=2$<oQ8xO2S>k!/rf'|Q1WQ>!#`y,O2eg03CnS>lQ<oQ<qO2eQ2Vp-0g03E9S>m!#bG%<rO3S>ng03EVS>o!#bk,g03F`S>p!sO0qO4Q!sy%>qO2!%Y',101eQ<seQ;jQ<uQ=0Q;jQ!#a2$;U!#b\$>r!#nRa!%DM,!#VsE!$GK'!#n6I>s!tg&!%Dc&!#T;%[!#=$$t!#3/37S>u!$+F/?O3S>v!t%$!#q;h!$'BJ!$F6$!#8G,w!ujKx!tj&<!#dc$Wf1!$FJ$!ww%y!uj7z!$'&/!uj${!uj/!zo9uO2S>|!vl&!zo'|!t;/}O2e!yr&98!zm+Q!zh,tO3S>~Q!zc0Q!z^,tO3S?0!z^+?0!z^6u!z^%wQ<~!#jO+6QO2S?1Q1|Q6!zi&?2!$,/2!$+V,!$'uf!$&vQ!%+5&S?3!$&vPS?4!u:-JQ!$&T+WQ<M!%&&$?!&+N4!$&U1S?6!$&X4bp+03c!$&Xo!$%gK4!{V0!{SJ?!$,|&<P!z?&<Q!%,N$?8!#>p0!{T,?9!$%W0CO3!{RD95O2S?:!%'k%!t9&?:!%+Z$!#7C%!{O'6!{O7vO3S?;!{O<!sE$<!{O,<!{O6w!{O%yQ<}!{O-!{A$=!t`&6R!#rx,?>Q=5Q=6Q=7Q=8Q=:Q==Q=?Q=BQ=EQ=FQ=GQ=HQ=IQ=JQ=KQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ=SQ=TQ=UQ=WQ=XQ=Y!z9,!#jPL2!#jP$2!#jP0!s2'!#it|:y!#hZ2=]O8S??!#go]A!#gT3!$5hV>tQ!#fm-=bf3O2S?!#ue'Wf2!#f\8!}|2!#:J'Q6Rf<!#f9$!}t/R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!#a<M=qQ=tQ=uQ=vQ=wQ=xQ=yQ=zQ={Q!#^Z1=}Q>1Q>2Q>3Q>4Q>5Q>6Q>7Q>8Q!#[x1>:Q>=Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ!#Y>1>FQ>IQ>JQ>KQ>LQ>MQ>NQ>OQ>PQ!#V\1=eQ=hQ=iQ=jQ=kQ=lQ=mQ=nQ=oQ!#d02`Q:aQ>RQ>TQ>UQ>WQ>XQ>YQ>ZQ>[Q>\Q!#U8C!#T;O!#StD!$}?,!#Op~!#Op,>eQ;HQ!#M}`Q!#M#6!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!0K2$g!s+$!0FV$i!sJ-!t$%k!s+$l!s+$m!s+$n!s+$o!sz-!0F}$!$iQ$!#le$s!s+$!/07$!#KD%!s+$!#D'$w!s+$x!s+$y!s+$z!s+$!#Jt%!s+$|!s+$}!s+$~pB2130!s+$1p!#JP,p!#JJf9;O2S?A!#JJ0?A!#JJ/!#:,&@!#:,6xO3S?B!#:,;!sE$C!#:,+C!#:,5y!#:,$|!$:+%1{Q=VQ>rO2S?D!u%'f!$js$?!&C`%g03G=S?F!tC+!%uQ%Q4HO3S?GO!-tY&!$:=n9OQ<<!$y+g!%b#+?HQ>w!%dlE?!#Xx${Q9RQ<!$so%=aQ>y!#@#0S?J!%dg'4!%dg1Q;jQ?EQ?!$bbK!u>?9[Q4>Q:6!#;]&!$at:?E!$dE1?Kg03H=S?L!x&,!%_~$!#Odj?H!#CyJM!#O:+=a!#Cf6NQ!#Np~!#Np;!#`L$9\Q4ZO3S?O!#FNWP!#N{1Q=`Q2>!#^=2!uc-QQ!#Ni0!y=&58g03IRS?R!%tP'5!#rE%!%_H&2>O2S?S!-~:+?RQ3EQ1|g03Il!s]+!sU'5?Q50Q2>!%J_%!sd%T!/%ae4>Q4!-~QC?S!zP'S?U!/0o'?VQ1=!#3s&g!&kE$f0O2S?W!#b8$?WQ1WQ1gQ9kO2S?XO2O2S?Yp+04if1g03JN!se31O2S?ZO2S?[!sh$ZQ?XO2S?\!}u%!s<+!s~%!0Md$O2S?]g03K5Q?[Q?\!sL31yf!$6i$2Q2>O1S?^O2S?_O2g03K^S?`Q?[O1Q5!%>t$!$S7$!sY-!#<y&?`Q76O1i341ypB013!&W]$2!ts$Z!w_&?ZO2Q?XQ?_g03L<Q!#=\41W!t+/!s1:W!sS&!s{$g03Lb!s7%g03MEQ1W!&iq$O4O!$lo$@!s+$A!uc$g!/GE&gO2S?aQ9kQ?^g03Mi!z#&!s%%3E!z,$!tM85<!/@'&Ef0O1!t3&2!z@&?TO<OBO<O6f0O4S?bQ?]Q!$@O4U!$@O%?cO!$A1$}Q3EQ?!27w$!#M'o!uH'!{p3W!$MiZ!#7k?!$zp$!%_MH4YQ5AQ?!&b-+S?d!#;Q_!%$J%!tLO!%$9,S?e!#E}H!y='!}R$9^f!$B5$f1Q1WQ9^!#4+%f!}0%g!sM%!$\<$Q20f2Q4M!#MR/!#Ew'f0!~D&AO2S?hp,1Sf?!#UV/!#MHqi353Hx!#D6$5O2i362Hx!}r$!u_%2O8!$Q72!#_,%1fO2S?iO2Q>}!#4%%!&^_&!#Ax-PQ?iO1g03NNQ1QQ97!%oF%S?j!#B7%!#D<%!#Cq/<zO4!#DD4{O3S?k!#DD;!sE$l!#DD+l!#DD5|e!$S],O4g03NnS?m!sw/!$Q8$!sz$O2S?nQ<rQ78Q?nQ<t!s/'v!s/'x!s/'{Q3vQ?n!%Qg-S?oO4S?peS?qQ?pQ8NQ5JQ5JQ;xQ1yO2S?rQ5<O2S?sQ?sQ5JQ!s7$p-0f0!sM+p-0f1g03P=S?t!&AS%5MQ1=Q5<!%%r+!$Pd$\!$Pd,f1O2f0O2O1f2O4O2i371si381kn2001134000121137138i391a!s?&9!s?'412A!xy$9S?uQ5M!tm%Q5M!th%!$QZ$O4!%'0+S?!v6%s!sS7uQ1fO4!&>I$?w!sN&!sW+!s8+!s`595Q6PO4Q54O4S?x!sN=;!t]4y!t]@[!s{+z!x'$sO1S?!y[$|O3S?}O3S?~O3S@0O3S@1O3S@2g03QHS@3!wP&1WQ1a!$?F$jO2S@4!%<K$@5!s@$QQ1aQ1QQ3!&@|,S@6!sR&7Q@4O2!s@/8Q1r!#@f'3E!u@+1S@9g03RYS@:!#9n%@9O2S@;!#HCf!#@q$!%~{E|!%~x3!&2R2@<Q:I!v,-=!%eQ,j!%eQ$@>O1S@?!s<%!sQ%!$2X$j!v,%9j!sf-@!$2N,@AQ:P!sB-BQ=A!#4B+@@!#B/$@@!sE$!$1r'@CQ:T!s\-DQ20!tZ&2S@EQ!$2[%j!sg%1|!sg$!$2[-@FQ:X!sg-GQ@!&+w&@4!$2\-@HQ:[!sO-I!sO-@p,1S!sP,J!sa$y!t:$y!$Bl&!s[$KQ!v9'!$Bl,jQ1k!$Ba+!sN$L!v7/M!$Ba&!sA$N!v61L!v6&L!v62O!$Ba&!s[$PQ!v&0L!v&&L!v&2Q!$Ba&!s[$R!uX,1k!v%0S!$Ba&!sN$T!v$-L!$Ba-@U!s_$!s=%!v#$!|'+V!v#,@6!y9-7!v#%!sN+W!v#/XQ:P!sA,Y!v#1!#H@%@W!v#2ZQ:T!s[,[!v#1W!v#&W!v#2\Q:X!s[,]!uW-7!v#0^Q:[!sN,_!sN-WQ@6!sN,`!s_$!s=$!%k0+Q!%k'%!t}$Q=AeS@aO1S@bQ!%k'-!sD$S@cf=Q!sE%dQ1{Q!$9-'!sE&efE!sE&f!sE$!$8|&!sE&g!#aPA!s%/!%g<2!%g3'd!$8$0CO2S@!%ja3>^O3!%g>$@i!#;m$!$8/$@j!t#4!%h'&!$8m+b!$8v3c!st&!sq0k!sq&!s/,j!s/4!sJ~!$:?-!s$?S@l!#n[E:!s624Q7eO4!&qK5!sO36!&pw%:O2O4S@mO!&q]<!sa35!sa&9!sa%n!&qy37gf:!#p<,!s2-O4O4S@o!#JwZ!$Wn8<O6!#I?A!%e@$JO2S@pQ5AQ!$ZE'S@qO7S@r!#h{B!#i::!%iJU=\!%iJ2@s!#ZAH!%eY%lQ5B!&sd/X!s}'iO3Q@p!&F],S@t!#s3Y!#b/E!vt&]O2S@u!#MgG@u!wC0O7S@!%miYQ!vRK!$a9%kQ9[!vR84YO3Q@uO3S@w!vU-x!vU~!vU$3=O2S@!#x0&S@z!{C;=O6S@{!$a4D!vFb7k!v;7:O3Q@y!yg0!&8;C!&xUD!&vcD!&uHD!&ts-!%3/V?Q4!&4j-?O3S@!%q;N@}!}<%!sl+;?!%p70i!v\%5BO3!v^,7S@~!%dH-SA0O!%dSjH!s+$Ii3:4__x9pB013:i3;5__x10!s5$!10l=!s%;{f:Q20f9!#>J&A1Q@>Q!%d{'A!&pr'QQ7w!&FJ,!#Br&f4O2SA3f;!#Bh,A!#rs+f:!#XB$:!#A:$A5O2SA6Q!s},Wf9Q1f!sw/!sI$7f<O2SA8!$HF+!sw';O2SA9f?O2!sl+f;!sd,6O2SA:f=!t],!&x{+;!&wR$A;f<!$HM'<!&8X$;O2O!%f40;f:O2SA<f:O2f=!sV+=!1:c$A<!sW4<!ti%=f;!sW2!tC%>QA=!sZ$!$J0$!tP$!uJ%Wf:!#PF$A?Q;R!s_'Q;R!w51A?!t7+:!#PG-!s$%!ub%!s+ASA@!sG>!#{mH!&yi%pB113:!s+$!16T220fC!x\&AQ;Cf5f<fC!$J}96f=fDf4f;f3fBf2fIp!/YG&6p!/Ju%4;OFSAB!#Pw,!#}':!#{K~!#{K@:Q!#Z;CW!%'y-AC!&Wy8O2SADeQ!s&&SAEQ8NQ?sQ?uQ?wQ@1Q!#Vx&p!&d?'Q50Q9kg03T;SAF!#Uu%9kO!#zJ&?!#aV$>!#zYG!#zB:!&\GA!#sS$!#dv'SAG!%f4I9_Q1|Q?fQ4KO2SAH!{,$!%bl9O:SAI!w-?AC!$C:$AJ!&Rb-O2SAKeQ!s&&SAL!vq-vQ@0Q!w'2?~Q!sJ0xQ?}!w=+!1tB%!&?{%:Fg03U\SAM!w=&:FO2SAN!#Z4l!&0k'!#Z4GV!#Z/3AO!$DC2!#lrl!1FRA7Q!#kO/!$$pa!%Ih'4YO3SAPQ!$E9-!#=eF:7Q:uO3SAQ!#=h+AP!su$!tp+!$E|OAR!#<K,!1F6&Sf!-H^-<KQ!$C8%PO2SAS!#8$'A!-=&%AT!sG$Kf!#7j2!$FK2AU!-D&'1SO2SAV!$FV/f!#yh%!|8+!|5B!%t:2O2SAWeQ!s&'!{c,yQ?|!{c,@5Q@8Q6S!#c&'@9Q@:Q@;Q@<Q@=Q@AQ@BQ@CQ@DQ@FQ@GQ@HQ@IQ!#^/5!%66%AX!#^/,!&Gm'jQ6R!&Gb+!sN$Y!#?D-ZQ!&G]%!sA$[!#[-/A!%@I%AY!#[-0A\Q!&GM%!s[$]!#[-/!s[$1|!s[$!#[--A^Q!&G=%!s[$!#Z^,6R!#[--A`Q!&G8%!sN$a!sN,AY!&G8-Ab!s_$!s=%yQ@VQ@XQ@YQ@ZQ@[Q@\Q@]Q@^Q@_Q!#[X0Q@bQ@cQ@dQ@eQ@fQ!#ZNO!#Vd,!#TFD!#S/D!#Q#D!#OY~!#OY0:5!#OY$!#O@-Ac!sk+!#HJt!#HB$!#H9YA1QA4Q!#F{4[O2Q!#Fg,!#C&~!#C&$Q!#B+~!#B+~!#4m&;!#Aq9deQ!s&'!#4r+zQ?{!#An4\!#=W$QAFQANQ!#;n&Q!#AUW!&$`B!#PN%VQ:u!#P_%!&$kQ;Y!#J1&!$vm$!&$_CO:SAe!vd<AJ!%uA-O2SAfeQ!s&';`!vW%!%t{2g03W=SAg!sy&ACQ!#wi'@2O3SAhO3SAieSAjQAiQ4GQ3x!#vR$AkQAhO2SAlQ1IQAkg03XISAmQ24g03YVQ<fQ3v!#{8%;x!tg$78Q;x!'/e%!#uZ%AnQ3vQ;xO1O3Q!'5d$7Z!s/&!%ma/1!s+1!s/-6~!%kS:!tA%!sp9!s%81Q6!sq<!su$!'7G/Q3vg03Z_O1O5SAoQ2m!s%l<]O1SApO1SAq!t_?!s$5SArQ4HQ78Q2VQ8{!s/?3vQ2V!%r8,As!vM$?!wU$Q8F!ws$!&{X'At!sD6}O2SAu!s?59=O2SAv!s?/!sf1At!vj$!s4%O1SAw!tS'x!s,%yg03[jSAzQ2KQ;zQ<g!$6$%8SO2Q?oO5SA{O7SA|Q!zc%}dQA}g03]<SA~p,2fxQ24QAoQArQAsQAy!sl&?op+05YQ8SQ8T!#Nz$Q!1Y,&5VQ2Mg03^MSB0Q8vQ7ZO1SB!zx/n!{-+An!s/&95!sF,4~O1SB2!s7,50O1SB3!s7-1O1SB4!s7-2O1SB!sj-53O1SB6!t+':!s@-CO1SB7!s7'}!s/'!'9v%!sN+8`!s40a!s40b!s40c!s40d!s40e!s4,w!s=-g!sK0h!s40i!s40j!s4+;u!s=-l!sK0m!s40n!s40o!s40p!s40q!s40r!s40s!}b%!#3^$!s$KSB8!s?;9Q78g03_\SB:g03`hSB;!'>g/!+$A&1!%{x$B!'#8$B<QApQ!%\S$!%]8'!%]#'!%\n'<eQ!%\w12n!#4b%;}!|,$B=!%}7$!sJ0!#H~%!sB8r!s=84~!s=850!s=9!t&952!s=93!s=94!s=9C!s=88^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9!zB98s!s=%<f!|{9!s$MSB>!s1,?!t6$pQ<q!s/&98!s/'6!s/'@!sJ'zQ3vQ<p!}Z%@!sk,AQ!$=~'<pO2SBBQ!%cP$!sd%98!uE%!s=06!s=%3vQBB!%9v%BCQB@!sq&?sQ;xO2SBDQ5M!s4%Q?z!'G8,BE!sy$!sE/y!sE/F!sE4xQ9=O4SBG!s@4wQ8}!tq&!s=/v!sv,!tv$D!uo%H!um'IO3O9SBJQ;h!#D7%4GQ5Jg03b4SBKQ3x!&8J$2SBLQ5MQ!s9,Q!s[$O4SBMO2Q1IQBLg03cCSBN!#<l+4H!#<o%A{Q!&9=&8QBMO3dQ4Ig03dJSBOQ16f0O1Q16f1O!&/\$IQ16f2O1f1f0!&M,'6X!+:5%!s/$!'=W$BP!#M}%!sI+!+:x$!s/$0O!'YV&6f3O1!sA$!#Tj&BQQBP!sB&4O1!t$$!sB&g03dh!4b9%3!+;493<2b2pB013<i3=2b1!s2$=pB012ASBRQ!uM4BQpB113<!s+$=pB1!sO$Sf0Q1<Q2LQ1PQ2KO1SBT!$WY&KO!#Pg&!+BG$2L!uO$Q1<QBTO2O3d!#[n%ESBUf6f5f4f3f2Q73QAkQAh!s+$!#IW&!#i+$Z!#i+-BVf0O3i3>1l!u4$>SBWf1QA|f0O6ON!'_|+1{g03eLSBXQBVg03fWSBYQBJO1SBZ!wg%{Q16Q15O1SB[Q!$dl&gaSB\f0g03hnSB]g03j<Q;zg03kJO2SB^QBZO2O2Q8{O3SB_!ud$=Q1J!+@Q%B`!&=`%\!x\'!$_#-L!tf%lSSB!&?]&WQBVQBJO4!'as:!,m/%5!,m/$SBc!+&>'0!&<>%!uW$m]SBd!uW&eO2O1g03neSBfQBV!se$g0402SBg!sJ&hO!+iE$O4!#a/&!'`/$!va/QBX!wK&[!wK0iQ!vb,B[Q!u|+!us+]!us'j!us2Q!un+XQBi!un@!/J<%5!/J<$SBk!un5iQ!ua%QBfQBi!s|&!uO9!'f-O]!tI&Z!tI&lQ7\!+ICX[!'f-'Y!'f-+YO1O1O2!+,+;\O!+,+3!'ee7]!'ee9]!+HtISBmf0!xX3]!xX0n!xXC_!{\%oO3SBp!x[<ZQBn!x[5Bl!xA5n!xA/n!sb&!xA3!u#0^!u#0qQBZf1!u#51J!#6~$SBr!u0&`!zb's!u,<[QBq!zb@!,g@%5!,g@$SBt!+4j-!uG%q!uG/q!s|&!uG1!zZPa!tA&^!tA&u!zZ\_!zZ+]!zZ,]!zZB`!zZJa!zZ:a!zZLvf0!xS,`!xS0wQBZf3!xS86!xS%x!t=&c!s5%yO3SBz!xV<^!t4&a!t40{!zp6u!xO+4!xO'{!xO/{!su%!xO3!tv57!tg%|!tv&d!zK'}!ts<_!ts&b!ts0~!z^@!,__%5!,__$SC0!u5+5!u5'~!u5/~!sS%!u50!z\Pe!t?&b!t?&1!z\\c!z\+a!z\,a!z\Bd!z\Je!z\:e!z\KC2f0!xA39!xA$C3!sr&f!xA&C4!xA<b!xA&e!xA/C5!xA5C1!x#+8!x#&C5!x#-C5!su%!x#1!t9/c!t9&f!t906!yT@!,Wv%5!,Wv$SC7!tS+9!tS'6!tS/6!sS%!tS-!yRPi!t=&f!t=&8!yR\g!yR+e!yR,e!yRBh!yRJi!yR:i!yRL9f0!w_,e!w_&h!w_0:!xr68!wE+<Q!&Z_-i!s`0;!wX/;!vn%!wX0!wC9!,P=%5!,P=$SC<!t;+=Q1P!#b9$C=g041;SC>!sP%1w!'{O%!+]Y+C?O3SC!0F6$O4SCA!$va+!uA/!t+2!uA+j!uA0BQB1O2O1SCC!uD$B!tE%B<!uDD!/HS%5!/HS$SCD!t>+>QC=Q!u7%hQ1wQ!u#%E!sv&!}`%ef0O1QCAQBRQ!#L\&7[QC=!#LT%7Z!#LT17[!#LT'C=!#LT0CF!#3#&K!sP$ZQ!5%B%<!sm$dO3QC=O3SCGQ73Q1=QC=!yl$!uN9m!uN&j!uN&H!uN+@f0!uM&j!uM'!uJ+012Ff1Q7[f0O6!t%;l!t%&!4$h$SCI!t%+?!us$!t&$i!vQ,J!wI'8BQ8CQC?Q8C!t&;!,Jw%5!,Jw&!t#&A!t#,kQ1wf0!u&03>SCKf0!yy'!}}'iO1O1SCLO2SCMg042CSCN!zC-QCL!'hG:9j!sK+9l!$'d$7_!&zU$lO2SCOO!'NC&CP!$9|&j!tH$!$@6%!sO%O2SCQ!t\,fNO6O4!vw2!w`/!u\,!wa%MO3SCR!|1+Sg043fSCT!wL$!v'$!sR%!ui+j!ui%U!'y2$5iQ?aO7!#5kSl!w1-!vs&CUO2SCVO3SCW!#6/%j!s;$O<g045OSC!3/2_!$~c%kO1!tN%1g!x;3k!uP%YO2SCZ!uR%!$>1%MQ?N!%[,/XO!$y:-:SC[Q73Q5<Q50Q5<!$FA&g!%$]'SC\!%1H%012ASC!%D$%Q?PQ?Q!%YC/!t$2Q1|Q?X!%N_$C^eQ3FQ1@QCZO2SC_g046oSC`!v\$!u,$aO6SCb!tZ/g048ESCcg049TSCd!waA!vC&lO1O8!u6-!zH%Ag04:mSCeQ!1FF'3_Q4iO4SCfQ78Q5K!s@+p,!2;k%SCg!sA2!2-c0SCh!sF4!1z?-SCi!sF4!1nW-SCj!sF4!1cS-SCk!sF4!+2R'lO4SCl!sF3!1W#,!+B,3k!#=N%!#aF%5KO1SCm!#e1/CnO3Q1gQ9kg04<BSCo!v'&QCn!s>%!$&:G9]!$%AD9_!$%%<!3e/$S!%0d$CpeQCpeSCq!tJHAG!tJEAH!tJ@Q?XQ30O2e!s2&!'/[%3fO2O2eSCrO7O5QCcQ!zQJkO1O8SCs!v`%O3eQC_QCaO6fVOE!2[xC!#3t%lQ1wQCZO3SCtO8SCug04=VSCv!#DFK6!,Qt%5!,Qt%!#DCY60!#DC'n!#4/+n!#DC@61!#DCH6!,Q@96!,Q@HfCQCv!u~D!/OL%5!/OL$SCw!#9Y'DQ!+cq+Cx!#GZXo!v=+m!v=,m!v='SCy!v@:0O3SCz!vC,!#L}'DQ!56I+C{!sA3TO2SC|Q8!0n}%!sA/[O2SC}!v_&!/Oi$SC~!vz+!sK%]O2SD0!sK,!s6$1!w/;!zK&m!#F1,!uY'lO1O1SD2O2SD3O3SD4Q;j!wI;0!wI&!49Y$SD!#@Z+CQ7[QD4!#AK&!wGVnQD4!wH&lQ!t^%6O<SD!3my$!||CD4O8SD8!we-QD4!xF$O3SD9!s>$!/ca8QD4O5SD:!wM0C!'$v$D;!x-%D<!sD3TO2SD=!x-$SD>!sD3[O2SD?!wd&0!s6&@O3SDA!sN0!w|$B!sN,!s6$CO3SDDO2SDEO2SDFO2SDGO2SDHO2SDIO2SDJO2f2Q;jQD7QDJf1!s1$8QDIf0!s1$9QDHQ;j!,1u$QD!/]t$TQ6VO2SDK!,1~2o!-UY%SDL!,8X,!s]-ZO2SDM!s]6\!s]%NO5SDO!s`7^O2SDP!s`6`!s`%QO5SDR!s`7aO2SDS!s`6c!s`%TO5SDU!s`7eO2SDV!s`6g!s`%WO5SDX!s`7hO2SDY!s`6!$e-$DZO5SD[!s`7kO2SD\!s`6n!s`%]O5SD^!s`7oO2SD_!s`6q!s`%`O5SDa!s`7rO2SDb!s`6t!s`%cO5SDd!s`7uO2SDe!s`6w!s`%fO5SDg!s`7xO2SDh!s`6!+^n$DiO5SDj!s`7{O2SDk!s`6!+^q$DlO5SDm!s]370O2SDn!s]5!,9p$SDoO5SDpO2SDqO2SD!v2$sO2SDtO2SD!u_$vO2SDwO2SD!u4$yO2SDzO2g04>0SD{!#W-%mQ!|#%DLQ1gQD3p+01G!$Yq2!%w6~!%w6C!$XT%!'|['VO2O3SD|!$`A&D}!%lZZ!%wI5VO2SD!&v}-!$W|7!%wF34<p+04=O5SE0!#B}0N!%wI~!%wI&!vA%D|!$[o$E1!%X/VE2!%X/&!%wW&!$[H%VO!&Fj$!%X7:E3!%w\0]O3SE4!#E{21WQDK!$bE$E5!#M|$E6e!#O];Y!#O]1E7!#N%+!#O:=!s]2Q!#O/+D3O2SE8Q!#O&$D2O2SE9O6SE:!#P^0xQ1|QE5!#IC$E;Q1|QC\QDK!#?;'ASE<!#IQ+!s%%9x!%/52U!+5\33Q=ZO4SE=O4SE>!xhC!+0AD!+/la!y;%!$y\'9[O3SE?!$buME?!%_5$E!}[$!}E+O7SEA!$W_P!vf,!$tB-0f!wj$Bf2!+-l$Q!+Kn$EBO!s>$C!$t;%!xE$D!s`,D~!zk%!&_,$fO2SE!3d/&WQEE!%QV$EFQD~O2!~EBBf0p!+,O139!~K$O5SEG!{H1xQ!yC%?X!yC&SEHeQE8QE9O6O=Q;jQDOQDzQ!#6x-MQ54QDN!#6x+C!#6x~!#6xcZO2O3SEI!#6x&EJ!#6xmZO2SEK!#6xBQ!#6^~!#6^AEI!#6^%L!#6^WM!#6^9Z!#6^BNQ!#6M8M!#6M%O!#6M%PeQE7Q!#5#8O!#5#%Q!#5#&M!#5#-R!#5#=!#4Z~!#4ZJ!w7$!#4LI!#4>$!zc+O7SES!#4>ZECQ!#3b-EK!wo%!#3X&EFQEK!#3MDQ!#325Q!#32&!wN$SET!#322RQDy!#32/PQ54QDQ!#32$f~!#3/~!#3/c^!#3/$U!#3/'V!#3/m^O2SEW!#3/~!#3/cU!#3/%X!#3/WY!#3/9^!#3/BZ!#3/9P!#3/%[!#3/%\!#3/=[!#3/%]!#3/&P!#3/-^!#3/~!#3/eX!#3/TU!#3/,_!#3/jW!#3/4W!#3/X]!#3/&!wN$SE`!#3/2UQDx!#3//SQ54QDT!#3/%z!#3/~!#3/ca!#3/$a!#3/'b!#3/maO2SEc!#3/~!#3/ca!#3/%d!#3/We!#3/9a!#3/Bf!#3/9S!#3/%g!#3/%h!#3/=g!#3/%i!#3/&S!#3/-j!#3/~!#3/ed!#3/Ta!#3/,k!#3/jc!#3/4c!#3/Xi!#3/&!wN$SEl!#3/2XQDw!#3//VQ54QDW!#3/%v!#3/~!#3/ce!#3/$!,F:&SEn!#3/meO2SEo!#3/~!#3/cm!#3/%p!#3/Wq!#3/9e!#3/Br!#3/9V!#3/%s!#3/%t!#3/=s!#3/%u!#3/&V!#3/-v!#3/~!#3/ep!#3/Tm!#3/,w!#3/jo!#3/4o!#3/Xu!#3/&!&z\$Ex!#3/2[QDv!#3//YQ54QDZ!#3/%r!#3/~!#3/ch!#3/$!%\l'Ez!#3/mhO2SE{!#3/~!#3/cy!#3/%|!#3/W}!#3/9h!#3/B~!#3/9Y!#3/$F0!#3/$F1!#3/<F0!#3/$F2!#3/&Y!#3/,F3!#3/~!#3/e|!#3/Ty!#3/+F4!#3/j{!#3/4{!#3/W!wN%?X!wN&SF5!#3/2^QDu!#3//\Q54QD]!#3/%n!#3/~!#3/ckO2O3SF!&MH&SF7!#3/mkO2SF8!#3/~!#3/bF6!#3/$F9!#3/VF:!#3/9k!#3/AF;!#3/9\!#3/%<!#3/%=!#3/=<!#3/%>!#3/&\!#3/-?!#3/~!#3/d!w7%!#3/O!zc+O7SF@!#3/iF8!#3/3F8!#3/X>!#3/&!$/>$FA!#3/2aQDt!#3//_Q54QD`!#3/%j!#3/~!#3/co!#3/$!&84&SFC!#3/moO2SFD!#3/~!#3/cB!#3/%E!#3/WF!#3/9o!#3/BG!#3/9_!#3/%H!#3/%I!#3/=H!#3/%J!#3/&_!#3/-K!#3/~!#3/eE!#3/TB!#3/,L!#3/jD!#3/4D!#3/XJ!#3/&!wN$SFM!#3/2dQDs!#3//bQ54QDc!#3/%f!#3/~!#3/cr!#3/$!-6G&SFO!#3/mrO2SFP!#3/~!#3/cN!#3/%Q!#3/WR!#3/9r!#3/BS!#3/9b!#3/%T!#3/%U!#3/=T!#3/%V!#3/&b!#3/-W!#3/~!#3/eQ!#3/TN!#3/,X!#3/jP!#3/4P!#3/XV!#3/&!wN$SFY!#3/2gQDr!#3//eQ54QDf!#3/%b!#3/~!#3/cu!#3/$!&j9&SF[!#3/muO2SF\!#3/~!#3/cZ!#3/%]!#3/W^!#3/9u!#3/B_!#3/9e!#3/%`!#3/%a!#3/=`!#3/%b!#3/&e!#3/-c!#3/~!#3/e]!#3/TZ!#3/,d!#3/j\!#3/4\!#3/Xb!#3/&!wN$SFe!#3/2jQDq!#3//hQ54QDi!#3/%^!#3/~!#3/cx!#3/$f!#3/'g!#3/mxO2SFh!#3/~!#3/cf!#3/%i!#3/Wj!#3/9x!#3/Bk!#3/9h!#3/%l!#3/%m!#3/=l!#3/%n!#3/&h!#3/-o!#3/~!#3/ei!#3/Tf!#3/,p!#3/jh!#3/4h!#3/Xn!#3/&!sf$SFq!#3/2mQDp!#3//kQ54QDl!#3/%Z!#3/~!#3/c{!#3/$r!#3/'s!#3/m{O2SFt!#3/~!#3/cr!#3/%u!#3/Wv!#3/9{!#3/Bw!#3/9k!#3/%x!#3/%y!#3/=x!#3/%z!#3/&k!#3/-{!#3/~!#3/eu!#3/Tr!#3/,|!#3/jt!#3/4t!#3/Xz!#3/&!,pv$F}!#3/-!~~/n!~~$o!~~&Y!~~~!~~d70!~~%~!~~'G0!~~m70O2SG1!~~~!~~e~!~~%G2!~~WG3!~~970!~~BG4!~~:n!~~%G!$cO%G6!~~=G!$b%%G7!~~'n!~~-G8!~~~!~~f!w7%!~~Q~!~~,G9!~~jG1!~~4G1!~~X!wN%?X!wN&SG:!~~-!'/E+!s$1QD9eQ;jQD:QDG!$yW/!1P'5!s=$!1F/'SG;!s@1!1<l'SG<!s@0!14/+SG=!s@1!1+$'SG>!s@1!0|W'SG?!s@1!0ud'SG@!s@1!0oO'SGA!s@1!0ip0SGB!sE1!0dy'SGC!s=-!0dz1SGDO2SGEO2SG!|4$GO2SGHO2SGIO2SGJO2SGKO2SGLO2!#78-!vj'!$d='20!#7;~!#7;b5tO2O3SG!,P>'GN!#7;l5tO2SGO!#7;~!#7;bGM!#7;%P!#7;WQ!#7;85t!#7;BR!#7;85u!#7;%S!#7;%T!#7;=!%<[%GU!#7;%5u!#7;-V!#7;~!#7;eP!#7;S!zc+O7SGW!#7;jO!#7;4O!#7;XU!#7;%!wN%SGX!#OD1G;QGL!#32/!#6_%!$pI+l!#32~!#32cz!#32$!&[Z&SGZ!#32mzO2SG[!#32~!#32cY!#32%\!#32W]!#329z!#32B^!#329{!#32%_!#32%`!#32=_!#32%a!#32&{!#32-b!#32~!#32e\!#32T!-4n,Gc!#32j[!#324[!#32Xa!#32&!wN$SGd!#322<QGK!#32/!#BQ%!#32+h!#32~!#32c}!#32$e!#32'f!#32m}O2SGg!#32~!#32ce!#32%h!#32Wi!#329}!#32Bj!#329~!#32%k!#32%l!#32=k!#32%m!#32&~!#32-n!#32~!#32eh!#32Te!#32,o!#32jg!#324g!#32Xm!#32&!wN$SGp!#322=QGJ!#32-!#NC&!#32+d!#g_~!#g_c6!#32$!/%H&SGr!#g_m6O2SGs!#32~!#32cq!#32%t!#32Wu!#32866!#32Bv!#32867!#32%w!#32%x!#32=w!#32%y!#32%67!#32-z!#32~!#32et!#32T!/1,,G{!#32js!#324s!#32Xy!#32%!wN%SG|!#322>QGI!#32/!#Z5%!#32+`!#32~!#32c:!#32$!,}m'G~!#32m:O2SH0!#32~!#32c}!#32$H!%LMWH!%LM::!#32AH3!#329;!#32$H4!#32$H5!#32<H4!#32$H6!#32&;!#32,H7!#32~!#32d!w7%!#32P!-UT,H8!#32iH0!#323H0!#32W!wN%?X!wN&SH9!#322?QGH!#32/!#f#%!#32+\!#KJ~!#KJc!#?>$H!-w['H;!#KJm6O2SH<!#32~!#32bH:!#32%=!#32W>!#KJ9!#?>BH?!#329=!#32%@!#32%A!#32=@!#32%B!#32&=!#32-C!#32~!#32e=!#32S!zc+O7SHD!#32j<!#324<!#32XB!#32&!wN$SHE!#322@QGG!#32/!#qq%!#32+X!#?>~!#?>cD!#32$F!#32'G!#?>mDO2SHH!#32~!#32cF!#32%I!#32WJ!#?>9D!#32BK!#329E!#32%L!#32%M!#32=L!#32%N!#32&E!#32-O!#32~!#32eI!#32TF!#32,P!#32jH!#324H!#32XN!#32&!wN$SHQ!#322AQGF!#32/!#}c%!#32+T!#32~!#32]PO3SHR!#3&'S!#3&l3@O2SHT!#3&~!#3&cR!#3&%U!#3&WV!#3&83@!#3&BW!#3&9I!#3&%!&?V%HY!#3&=X!#3&%Z!#3&&I!#3&-[!#3&~!#3&eU!#3&TR!#3&,\!#3&jT!#3&4T!#3&XZ!#3&&!wN$SH]!#3&2BQGE!#3&/!$1M-!#3/+P!#?;~!#?;cM!#?;$^!#37'_!#?;mMO2SH`!#37~!#37c^!#37%a!#37Wb!#?;9M!#37Bc!#379N!#37%d!#37%e!#37=d!#37%f!#37&N!#37-g!#37~!#37ea!#37T^!#37,h!#37j`!#374`!#37Xf!#37&!wN$SHi!#372CQGD!#37/!-~w&!#32'L!w{&?4Q?6!{~~!{~>A!$yMWH!$a;0AT!{`<!$a'96Q!{`&!$a'%H!$a'=H!$a'%H!$a'&6Q!{`/!$a'~!$a'eA!$y=T!/38-H!$a'j?5!{`4?5!{`Y!$a'&!wN%SHq!$Tz9!$EY0!{],K!#;i~!#;iS:4!#;S'!#x4nTO2SH!#x4~!#x4c:4!#;S%!#x4WH!#x43?8!#;K@!#x+:U!~i&!#x+%H!#x+=H!#x+%H!#x+'U!~i/!#x+~!#x+eH!#x+T!z[+O7SH!#x+jH!#x+4H!#x+XH!#x+'!wN$SH|!$TeAQD:!$Ta$<QDFQ!&p2$!&P>'RO2!s6$IQ1=f0Q1U!&df%FSH}p+05gQD;f;Q2RQ4GQ2VQB\Q2RQ78QB[Q2T!s/&1!2,z'^O!2&v$Q3vQB[!'F^%H~O!&H:$I0O6!tX$>QDEg04?DSI1Q1=QD!&ts/60!&ts,g04?bSI2QB9Q2T!so$1Q8>f?Q2TO1SI3Q4GQ1=Q8>O2SI4O6QD>!u[&8>!uQ/8>!uQ'QI4QC|f0O6i3?1ApB213?!tf$AQDDf;Q2[!ud-[Q!u6,5f;Q2]!sC-]!sC-6!wC7i3@2G!'j$$@i3A2D!s2%ASI7i3B3Hms!s6$B!s+,2Ei3C4__rc!s:$CpB013Bi3D4Hinv!s4$D!+nW$n211100001012!s/$0!&xz$Ei3E3Hfr!sS$E!sSEF2HR!sR$F!sRC!s+$1!sL'0!sL-122000i3G1e!u-$Gi3H5Hacc!uW%Hi3I4Hac!uK%Ii3J4Hsok!s4$Ji3K3Hfb!s3$Ki3L3Hv!s3%Li3M5Hpin!sk%Mi3N4Hsc!vb%Ni3O4Hsc0!s4$Oi3P3C4!s3%Pi3Q3C!,vW$3Qi3R2Ew!uW$R!'H'$!'q/$!/{C+MO3SI8Q!/{92!/z<'Mf0O6SI9Q!-a-%!/y|1M!xq$3SI:Q8LQ8M!-g,,!/s_%Q!/s8;MO1SI;O4SI<!sH'zQ8{Q!/s-,!sE%=Q9JO3SI>O3SI?O3SI@Q!/b@1I?!-h@/I<QI>Q!/a]4MQ1M!/aS+!&mX$!v0%M!-h;p4C!0Qq/!#6E:!tL+!wO$!+-<0Q9jQ1M!&yd%m!s1%!tiK!+HK\C!#8}G4CQ5AQ!/`UI=!&H5$MQ!/`8;IA!-h31!/_Z8I;O!-x%?I<!-nG/!yN$Q!/_H1!sj$!s`5=O4eQ!-h>+Q!-h99I@O3O4SIBeQIBQ!-h4$!-g|jI=!s/'<Q!-g^5ICO3SID!-g^5IDO4SIEeQIEQ!-aa$!-Am$!-A;$!+pK$!'tD$!'t1&QAmQ!'Vs1!'n>;!'ne$I;O2SIFQ!'n3%IGQA{O7SIH!'mj$IIdQIIQ!'me6IG!'meJQB0QB1QB!v8$B:Q!'g_5!98?'IJ!'gg1IKQApQB?QBAQ!'\D'BDQ!'[{'!'[e'!'[T7I;O4Q!'[-'ILO3O9SIMQID!&l7%4GQ!'Zq3!sF$O4SINO!'Zq%Q!'Zl4!vI$Q!'Zl+IN!'Zl$Q!'W&8BWf1QIH!'VQ4QBXQBVQBYQIMO1SIO!'M1,!+y-$B\f0QB]QB^QIOO!'U~'IPQ!'U^3Q!'UY0IM!'EB2!'U?6QBd!tJ&Q!'C;'!'U5$QBg!s@&R!'U0IBiQ!u80IPQ!'T^B!ts5!'TD7!tk-!'TD%!tc:Q!'Q80Bn!t`5!'PcA!t`5!'Pc7!t`-!'Pc%!t`4!tR'qQIO!'PP,IPQ!'P0B!tR5!'On7!tR-!'On%!tR2Q!'Lb&BwQIO!'LO,IPQ!'L+?B{!tR6!'Kq7!tR-!'Kq%!tR3!t@,!'KQ>B~!t@5!'J|8!t@-!'J|%!t@0Q!'Gp&IPQ!'GP?C5!t@6!'G=7!t@,!'G=&!t@1!s~/cQC6!s~6!'Fh7!s~-!'Fh%!s~-Q!'C\2C:!s~6!'CI4C;!s~/!'C6%!s~/!sf0!'An-!'@V'!'Bg,IJO2SISO3SIT!'9W&IU!'BbD!'B?0IK!tM:!'A}<!tB%V!s\&!x5%!'A}$IUQCFQ!'@m=!'@S<IS!'@SG!'@9=!te%W!uC'!'@9$ISQCKf0QCMQ!'>x$IJ!'>s,!#Eg,9jQIJ!#D'$!'>Z,IX!'>Z0M!'>U+IY!'>U5CSQI!,tL$!#M}/p!#Mu,!#MmH!#MfH!#M`h!tl$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!#L_+!'nK'102!t7$!s'$!'P%8!0Q-$!0P7-!0O~HQ4!0NR$!'C1&!0P#5!0OJBei3S2E!+bc$S!zy$2gQ88O1Q1xQ89Q!0Nr:!0NG$!0MP-!0M?A}!#Ac$ZQ!0LZH8AQ8IQ8K!#G{&!#G[&M!'MJ%PQ!0HMX!sL&!0K3'!0H]1O3Q8TO3!'NL'I[O3SI\!#Pb6!/0P&!0D;3!#H0+!#HB+!#HT'!0Az@]QApO1SI]O4SI^!#CB'3SI_O3SI`O3SIaO3SIbO3SIcO3SIdO3SIeO3SIfO3SIgO3SIh!/<P+!8{y%!0Ax&!+\K&!-~g49!&ta1IiQ!0=`'9XQ!0;I->O!0;I0IjQ!08<BNQ!+_<1Q!x-fM!x-Fk!0999!/HS7Ik!09&/Il!#OX7MQI[!08|%Im!z^&I\Q8|QIg!08|/I[!+<J,InQIn!08|/!sn%|!sn$o!sn-~QIf!#V@+MQ!08w80Q!03+B!w:-Ik!+_H$Ip!03+4Iq!u~8!03+<!u-%!03+,I\Q91QIe!#RP%In!us'!02r2!s`$!02r-!vU&dQ!uw/99QIc!#pI2!s%+!,,C2o!/%u&u!02b/Ir!sP&!s/8!#Wm%O3SIs!yM&!#Wx'!,'W37D!-]x/!,s41!,&^1!15RH!,$+V!0o~%7O2SIt!,$72Iu!#lBB!02&D!00KD!#mPO!sH:!#[h\It!#to&Iv!+}&:!v&$w!+c:,!0,`+!#mkP!s+$!+VM-7!zJ6!|F$!1DX$3!+vx+Ix!#nA'f2!+sJ$Iy!1/N&7V!+aj$!#nd+1Qf2f5O2SIzf5O2!-?E,Iz!sP43f6O2SI{f6!0-d+1Wf4!t5$QI{O!+tV+7!#Ik$7v!+s{$!sk-6!+bj$I|!0+A&f7!-/S/f7!0-B'I|!0+-'!#pC1!s+;!#p[1!s+$!+X7-7f!0p5$~p+05NO1Q!8|Y$!0-i,!sB,!'$J'f5p+02Up+02Wp+02Yp+03\p+05DO<!#:&-!u^,!#41$9!vw$}!0-z-I[!#5b%~!/V0$J!,b]&WQI~!,m-$J1!s4$}!0-z6!#4r$9!#5T0>QIb!#7Y-!0-z-kQ!0-z':DQ:EQ!0-3,!-\lN`Q!0&/0!zN7!#5x6!0$g%cO2SJ2!,<62:hO3SJ3!s=&!,=L+bQ!/}T2J4!t#:bO2SJ5!#75&!0$b'c!-O,%!sf+6!sf&!s/+!so+!te+!tW+>^!0$51J7!sd'7!sm3!s/,4!s/3!t0,!tn-!0+7$!s}&8!sP?!v35!s/&c!,?a,!sq+9!tp4!s/+!sA+8!tp,!#9y'!s$A!#:6=!#9k&7!10:$7!sC83Q7g!sC%!,=?+!-r58f!sK/!s20!,?W&7F!sn1O4SJ:!#;1C!+g{C!/}-D!#;uV7i!#;j2J;!t6C!/|TD!-TDE!/yZC!-Tf~!-Tf+!/vZ[;;Q!/t</!sdR!-tB;:O6SJ!/vk~Q7i!#>_&J!tT<;O6O7SJ>!tT+!/u1:!#>ma!+n<-!+n&%i3T4__p3pB013T!#7kA1!,5L&6O2SJ?Q20f6Q1!/uO$!-WQ-6!+nE$1WQ;Ff8O2SJ@!+Fx'J!'Vu$yf3!#@01JBQ7yQ7|Q8!+z;$Wf;!7Hp+Q1|QA;!-Wj-:O!+{_&4OQA!,57$f<!-Ws'!tx'?O2SJC!/s~&JCfC!s0%;QfE!sN-!,5q$1qO2SJD!t2%JDQ;!/t/l!#?tN!+q,-!+ps%pB113T!#@4-V!#@4&!/tY?!sS,!/tc$f=p+02]p+02_p!6B;%!54&$!4Gt$p!/tj&mp+04Ap+05LO!$3@/!s+$!+pj$!+q6H!/czC!#Oy0!/tHHIk!/tH>!#AE$>!#AE0AQIaQ!/tC9!/t7$R!s'$Q;ZQ;[Q!/n+3I[!-2h$JE!-2X$!#C%&!#Bv$JE!/n+6!tW%A!tW1BQI`!#XZ6\!#XZ$!#X2$Ij!/n+C!vV2!/n+<!#V1>!/n+-!#RW%_!#RW/!#[8+!#UU/!6HO+!1%U$!s0'!1%%$!1kE-L!'~6-!#Xr'!$,63!$Aj@!#Q;@!1X#$:!$,4A!#5w$!tZ+f0!tR%1126f!#Ir,!'r'19j!u>-!/nf'!s8-!u6H!#9MP9O!ugD5A!/I[+SJF!,5#D!szI!$Dw+!$DyC!#8_%!,a1&22O2SJG!#6R$9T!,yv$!#6?1!w02p+05D!#`E0!#34LIp!/p04!#3+5I]!#3+@I^O4eQ!/pB$I\!/pB3JH!$/&4!s^$!#dV%yQIhO3O4SJIeQJIQ!/p81NQIkO3SJJ!sV&I^Q;gO3SJK!$-70NQIkQJKO4SJLeQJLQ!/nj1R!'lr$JM!/nj7R!/nj$JN!/nj$JO!sG6tO2SJP!/nj$JQ!sG6cO2SJR!/nj$JS!/F`$JTO2SJU!#iu$IQ;jQJOQJUp!/n\&JQQJTp+05G!s4$SQ!/nj$F!/nj7JMQ!+8n-R!#eBeNO!#eBCJV!/ol5JN!tY&JV!/ol5JP!sD,!/oa4JR!sD,!/oa6JWeQJWeQ;wQJV!u_%;zO3SJXeSJYQJXQ;jQ!/j|$!/j[$!/j@$<!'s6$!#?u'!uV$!+d&$JZ!#>4+O!/jY&J[O2SJ\!wn&]O2SJ^O2SJ_O!/j^E<!+052!sN$<@Q!/f~1!sN2!/f~'J_Q!/f~3!#Dc/!$Ny,!#Nd$E=f1Q4UO4SJ`!#5kB!#M%E!#H~Z<GQ4\O7SJa!sgZJ=Q=_O7SJ!-{q+!/f$$!#HhU!,7T:IQ1yf1!#GD2cQE!-I`&4OQ::!1iS$SJd!yK+f4O2SJef7O2SJf!y_&:<!#F??!#Ea6!,SB-!z5&Q!#EC%SJg!'k+%!s?,!#^J$8p+03_p!/g7%5GO9!yx7OQ!/cw2@!yy86QJ^Q!/cwGa!{19SQ!/`p5a!t:88QJ]Q!/`pHh!t;9UQ!/^A6h!t<7!}h$!s/$ZQJ[!t<2Jg!vt-!vc$!t=6!$\N[!#Qy:5Q!#>}/!/a]J!zr'{f1QJG!/aR9!,JF+!uN'O2!uZ@!/a_/!-7P1!/a\'S!#91eO!#91Eh!/b^$J!/X=%Ji!/b59Jh!/b^$Jj!sO&j!sO=<[O2SJk!sO&k!/bV9JhQ<]O2SJl!sO&l!sx=ApO2SJm!sO&m!/bw4O2SJneQJneQ<`QJ!v5$!,+FRAp!/b?$Jo!+|-/SJ!tK$qeSJrQJqQ<jQ!/b%'T!wlfP!wlD!/c'$JseSJtQJs!~0$!/``&R!tX&U!tXfQ!yFFuQ<rO4SJvQ!/b6-RQJuQ<tO4SJw!s?6vO4SJx!s?6xO4SJy!s?6{O4SJz!#>8%{O2SJ|O2SJ}!#>8$=1Q=2!-Hn5Q!+8N$SJ~O1SK!4qr'EQJ~!s>$K1!-nys!#\95!$Sq3!#gg;4Q7EO4!1-R/1Q9z!#zeD!/W^D!#?GD!#bd<!/W#/!#bdS!#xT/!#?`S!0Zt/!/XK&!#aI[!#?e&!#a/>!#^Y&2!$'$$2!-pV+IxQ>eQ!/9c$8!#_9%C!#_{$!s['5!/XA>!#^NH!#^<;`!#?w&K2!/Xn7!sK+1kf2fGp+047p+04Kp+05V!#wE/!-qlr!-oJM!-r>~!-r>~!-r>;!-qlQ!#x|J!-6w4:jO3!#x\%!#u@$K3!s[&K3!#tt-SK4!#3r'!#ruD!}1::tQ;>O7SK!#p2C!/G$D!#LKE!/GJ~!/GJdJ<!/GJ0!u^;!#o3+!/G+-O8O8SK6!#o-tp!#n~IJ?f7O2SK7!#no2fO2Q!#ne+QJB!#f{%;M!1w2&7x!0ch&;NQ!0cR&f?Q!0c909O2!#n+$|!,_7$!/G5I!s+/SK8!#5xK!#mHL6C!#mH&>hQ!/GJ<!sS,!/GT$fjp!5k0%42p!/G[&Qp!/G[%69OCSK!#OR/!s+$!-yZ~!-yZ~!-yZ~!-yZ;Ju!/D~$K:!-yZ0K:!-yZ3Ju!/Dy-Q>n!-\-+RQJuQ!/DN&!s1%!-[x3JveQ;jQJwQJ}Q!/DN$!/DC&Q>sQ!/B,1>O3SK;!u+$!#RP0>xQ!/?l1!sQ$!$4c/!u]9uO2SK=!/?l0K=!/?l,K>!u`,!/?l/~!u`2!/?P&!s1%!u`5!/7#$JxQJ|Q;jQ?1Q?2!#]CC!#]3~!#]3+!#\lD!#\M,!/?W$!#\M\SK?!ug3!#\:$JdQ!#[l+?!#[lZSK@!#Bv-S!#z4'!#[l-S!#[l&:p+03ap!/@K%5I!#[l7?7Q!/>42B!#U|4!yr495O2SKA!/>40KA!/>43Ju!/>4/!/=~-!yo%<!yo,!/=p5Jx!yo%yQJ{!yo$=Q?>QK0Q!#MWx!w|,!#MQL3!#MQ$!0%&1U!#MQD!/<ZD!#MQ\=!/~SG!{_-!#LO+!#e-i!#L;,[!#L;31{QJef!yY$B!{~,1Wf4!#L4D!#ds@K2!/>4&!#K\+6Rf<!#K\$!#KW%!{n/!/>E~!/>E~!/>E~!/>E~!/>E,!#Dh;!#JeO!#JFD!$>\,!#G3~!#G3?K7QJAQ!#EAlQ!#D5~!#D5~!#D5~!#D5Q9;O2SKC!#D51C!#D56!/>i-!/>[-!#:b$C!#:b+!/>M5J!/>M$Jz!#nK%!/>B$!-{84R!/>20KDO!-Bf'IQ!/;M-!$dk1!sz$EQKDQ?KQ!/9|'RQ!/9|,!+[f$Q!#E57?PQ?QQ!#D}0Q!/3D$!/2l$hf1Q!/,^:T!#cn%KEO!/,^,KEO!/,^s!#=4K7E!1jm/KF!/SWN!/+p,!sH:!$^eD!#=&9Iv!#=&0?e!#<^Y!v#/?gQJBQKB!{D%f3f4!-S9$4Q7!$AD<!#<07!#E--c!#E-&!s5,!/,#&fJp+05YO7!yE-!#<1qpB!/,#$pB!/+yBK=!+]7$KGO2QK>!#Uo$!|g8PQKGO1Q!/+g:!#lY$!/+g,!/+Y-!~B%l!~B,!/+K5Jz!/+K0Q!/+F'!sd%oO4SKHeSKIQKH!-3g&!/'>?!-O|D[!#pweWO!#pwBf!/+;1!/+16!/++=KJ!-2D$!-D82!/$<,!-D8X@KQ@MQ@NQ@OQ@PQ@QQ@RQ@SQ@TQ!-xj1!-Aai!#]~<!s%-!#dy1!-u-'!#e&':jQ!-tk0KK!s[4!sR+!1^z4!#eh&@h!-tk5KL!#el&!s/+K!s/4!sJ~!$]#JSKM!#MnE;Q@n!-tY5;!s627!-sv%;O2!}1%!-tV94Q@m!-t:4ef;!#Nv,;!$]11KN!#i:Y@{Q@qO7SKO!#8{B!-G9f!-nO[!-mo<>O6!#PMD!-l]D!$tS]4O2SKP!$_g1!t>C!-mu~!-mu7!w6Q!$\oEKP!$M-'!w`9?!w`0!-mH0O8O8SKQ!#TxY!-L$Gi3U5__x1!,zb$Up!#LvR!s%0{f;QA5O2SKR!-LG,QQ1Wf8!$t=$!-i;03f!0Ep-KSQ1{QA9Q20f;!-nA&KT!-M9/:!-m6'A7f=O2SKUO!-m+3<O2f@!-m%-<!sW$:f>!t<,!s@&9!$>#0!#nt%A>f!1|l+>!-m'$!-kv$!$v2-=f<O2SKV!t>$?!sV+?!$^v$KV!sW4>!u$%Wf=!sW2!v9$K!3$p-!#A2%!uF%>O2fH!s7,Wf<!$^j$KXQJD!#LW'JD!v|1KX!tE+<O!-m9W!s+/SKY!sG>!#RUN!-QA33UpB!$$<>l!#F<&!-mYC!sW,!-mc4fSp+033p!7CM&7p+04:p+05bOJSK!#FB$!#T+@!-mj~!-mjcV!#DleRO!$6eCK[!-nl;K\eQ!s&&SK]!#G;%KJ!-nl%!-kv@K!$|p%K^!-kv1K_eQ!s&&SK`!s{-vQ@0Q!t52?~Q!sJ0!-kv?QAM!-UE/ARQAUf0Q!-d~1e!-d~NK[!-d~6KaeQ!s&'!tk,!-d~wAXQAZQA[QA\QA]QA^QA_QA`QAaQ!-bOx!#8gG!#DN,!#BaD!#BB~!#BB+!-aQ,!#<O~!-aQ$!#<FaKRQKSQ!#;P4[O2Q!#;F,!#7H~!#7H4Q!#61~!#61~!}^'!-ao9KbeQ!s&'!}c,zQ?{Q!-_,=K^!-_,1KceQ!s&'!-_,$KJ!$cf2!-<O+K[!%hI$KdeSKeQKd!%iTW!-YI0!-Y>>!%i~%]O2Q!-Y9'Kf!s,%gQ!-Y4'Jp!#aV%!#9K^S!#9K6!-Z'&KhO7!uq&idQKi!%k<7Kg!t[&!%k<$X!t]`T!t]7SKj!%l65U!%l6+!-Uz'!-Zh?!-Z`'!-ZX'!-ZP'!-ZH'!-Z@4!-Z8&g04@lQI]Q8}O2Q!-VT;KkQB<QA!-Kw$!$PWHJoQ!-Lc+O3SKl!%mp2!-K'-I]O4SKmQ!-IW%KnQJK!zf&!%mO6!sF$O4SKoO!%mO<!yl8Kj!xu+pQ!%mk+Ko!%mk?!-Eo4Y!#A1eU!#A1Eq!$v5&3>SKrf1!}R6KgQKpO7!%oX8KqQBYQKnO1SKs!%oX>KsO2!%oX&Kt!$iq%!->$'[!-/6%K!8fs+!%fd2VQKqQKn!,}n<Y!%tY,O5SKv!%lZ3KqQBd!t{&w!%e-&Kq!s[%Bg!s@&x!%p1I!wo%Z!wofV!woFyQ!v~0Kt!%s;@Ky!vJ5!%s;5KyQ!v$-y!sb&!ux9Q!-0~N\!wS&Y!wS&z!-0~[Z!,hJ'X!,eo+X!-0~A[O!,ka3I!0l1$!%_S$!-0~&\!-0~9\!-0~JK{!-Fd4\!y%fX!y%F|!y%4!|d2^!|d'!%qd<YQK|!y@5Kz!y@5|!y@/|!sb&x!%u~8!u~%]!u~fY!u~F~QKs!%w;,!u~,rQBoO3SL0!uu<ZQK~!|76l!%wI3K~!uu/~!sb&!uu1!|/P`!|/&]!|/%L!-@[\^!|/+\!|/,\!|/B_!|/J`!|/:`!|/KL2!-H9-_!y%f[!y%EL3QKs!%{j,!y%,!-I2&b!|%&L!%yM<]!u&&`!u&f\!u&F5!zG5L!%zb+!%}>&L5!zG-L5!tw%!zG3!ul3|QByO3SL6!uc<!-Kl,!ucd]!ucF7!}+6!&#{+!%~a&L7!uc/7!tw%!uc0!}&Pd!}&&a!}&&!-D3\b!}&+`!}&,`!}&Bc!}&Jd!}&:d!}&L9!&%m$!xo+!-JV'e!{]':!xx<!#_c&d!xxf`!xxF;!{]6!&%A+!&'A&L;!xx/;!tw%!xx1!u;/!-Lk,!u;da!u;F<!u;5!&,V,!&+V&L<!u;/<!tw%!u;-!{3Ph!{3&!;O2$SL=!{3\f!{3+d!{3,d!{3Bg!{3Jh!{3:!;NkJSL>!&/b-d!xG&g!xGfc!xGF?!z\6=!xG+!-MB0h!tbfd!tbF@!y\/@!xr%!y\0!zD/!|Y,!&24,f!-I=1SL!-Mb9!sd/!ua/i!uafe!uaF!-Nd'LC!ud$B!u4%!-Nd:!&3~,!&3K$!-P;&!#5D$!&3;$LA!&3;B!&2R+@f0Q!-KT'!v?$!&3-:!&4m+!&3-$!-O\&!-L1;!&4I,A!-I<0!-Kr4LD!-Kr4hO1O1SLEO2SLFQ!-Km0LEQ!-Km0CPQ!-Ju'hO1fM!-Ju6!um-!&5A1LF!yA-GQ!-Jm$!-Jh$!sJ%CL!-J^%h!-J^XkQCR!#42%iQCLO2O<Q!-J>gj!%23$kQ1gQCV!tp%!$D],!$b|/W!%541!&gW'!,yB=!sZ3!-IK,VO2SLH!,yB%CUO2SLIO6!&hU/CcQ!-A9$!-Hg0QCeQ!-HQ'!-H?'!-H$'!-Gi'!-GR'!-G;'!-F|Pj!-F|,!-Ft1LJO!-Ft%Q!-Fo+LJ!s9'qQ!-CxSj!-KK&!-Cu$LHQLIO6fU!-CuGWO8Q!-C]CCw!#;I'!-?8-!-?#-!#:G7!->>,2^Q!->#<!#:3&!-B0=D5Q!-AZZnf0QD6!#<^;!;P'/!-A%-C|Q!&8G'!s<-}QD@!uM+D0QDC!-@N<tQ!-?|;5!:Ty%5!:Ty&!#3$%CQ7[QCt!#5;&!ufVmQCt!~Q&kQCYO2O<SLK!uT$u!ut-QCt!v<$O3SLL!s>$!-?P9CtO5SLMQ1{Q!-?8-!&kF$!&;^%LN!s?-!-?%%5!:U'&SLO!sA'B!sA,]!sA%PO2SLQO2SLRO2SLSO2SLTO2SL!~6$V!->q&LKQLV!->q$CuQLU!->q$LLQLTQ!+D@'CtQ!->f4n!->f&LW!+DU-CtQ!->[4n!->[&LXO5SLY!sU1P!sU6!->P$LZO5SL[!sU1S!sU6!->E$L\O5SL]!sU1V!sU6!->:$L^O5SL_!sU1Y!sU6!$4t$L`O5SLa!sU1\!sU6!+HQ$LbO5SLc!sU1_!sU6!-=q$LdO5SLe!sU1b!sU6!-=f$LfO5SLg!sU1e!sU6!-=[$LhO5SLi!sU1h!sU6!-=P$LjO5SLk!sU1k!sU6!-=E$LlO5SLm!sR-!-=:3!4}L&SLnO5SLoO2SLpO2SLqO2SLrO2SLsO2SLtO2SLuO2SLvO2SLwO2SLxO2SLy!+G|-l!zN&LWQ1gQCZp+01F!$u1~!$u1z!-=<$O!$lPk!$u-4!39#%VO2SLzO!%R#em!%9-&L{!$u90m!$u9&Tp+04;p!->>%5cO9SL|!#?[/!#@'$E2Q!-;l2\O3SL}!sR0E6eQC[Q!-b4-!-9a&!$'?2Is!$L11!$\V$!$K919yO4O4SL~!x|C!$\DD!&;?}Iv!%Xu$M!&$J+!-98$!$/J[!&:H3!&:/,!2@'$4O2SM!s,$f!$eR%IyQM1!}n$M2Q:;Q!%@2$7O2SM!4&R+QLz!'&/$>f!$@W'>f!-9J$M4QLzO!$sCT!%@K%f0QL{!yz3!&8K&Tp!0,$'!y~'M!1=a0EH!-`5'!'?;$LYQLy!#3N/MQ54QLX!#3N+B!#3N~!#3Nz!-9j$!#3N~!#3N%ZO2SM6!#3NZQ!~f9MQENQ!~U3P!~U5R!~UD!~3~!~3P!}l/S!}lt!}B%!}8/M6!}81M4QM6!},]Q!|V3T!|V3[QLx!|V0P!|V$Z!|V%f}!|S~!|S}V!|S~!|S/^O2SM7!|SrYQEZ!|S4\!|S5^!|S~!|S}_!|S~!|S+7!|S57!|Sn`!|S3]QLw!|S0S!|S$\!|S&y!|S~!|S}b!|S~!|S/aO2SM8!|SreQEf!|S4h!|S5j!|S~!|S}k!|S~!|S+8!|S58!|Snl!|S3_QLv!|S0V!|S$^!|S&u!|S~!|S}n!|S~!|S/eO2SM9!|SrqQEr!|S4t!|S5v!|S~!|S}w!|S~!|S+9!|S59!|Snx!|S3aQLu!|S0Y!|S$`!|S&q!|S~!|S}z!|S~!|S/hO2SM:!|Sr}QE~!|S3F1!|S4F3!|S~!|S|!-+F$!|S~!|S$:!|S5:!|SmF5!|S3cQLt!|S0\!|S$b!|S&m!|S~!|S|F7!|S~!|S/kO2SM;!|SqF:QF;!|S4=!|S5?!|S~!|S}@!|S~!|S+;!|S5;!|SnA!|S3eQLs!|S0_!|S$d!|S&i!|S~!|S}C!|S~!|S/oO2SM<!|SrFQFG!|S4I!|S5K!|S~!|S}L!|S~!|S+<!|S5<!|SnM!|S3gQLr!|S0b!|S$f!|S&e!|S~!|S}O!|S~!|S/rO2SM=!|SrRQFS!|S4U!|S5W!|S~!|S}X!|S~!|S+=!|S5=!|SnY!|S3iQLq!|S0e!|S$h!|S&a!|S~!|S}[!|S~!|S/uO2SM>!|Sr^QF_!|S4a!|S5c!|S~!|S}d!|S~!|S+>!|S5>!|Sne!|S3kQLp!|S0h!|S$j!|S&]!|S~!|S}g!|S~!|S/xO2SM?!|SrjQFk!|S4m!|S5o!|S~!|S}p!|S~!|S+?!|S5?!|Snq!|S3mQLo!|S0k!|S$l!|S&Y!|S~!|S}s!|S~!|S/{O2SM@!|SrvQFw!|S4y!|S5{!|S~!|S}|!|S~!|S+@!|S5@!|Sn}!|S/!|J/n!|J$n!|J&X!|J~!|J|G0!|J~!|J-70O2SMA!|JqG3QG4!|J3G!$C'4!,rc&!|J~!|Jv!,r:$!|J~!|J$A!|J5A!|JmG:!|J-!%uU+!s$1QLLeQ;jQLMQLS!$UA/!,r[6Ct!,r[-MB!s@1!,r[+MC!s@0!,r[,MD!s@1!,r[+ME!s@1!,r[+MF!s@1!,r[+MG!s@1!,r[+MH!s@1!,r[1MI!sE1!,r[+MJ!s=-!,r[2MKO2SMLO2SMMO2SMNO2SMOO2SMPO2SMQO2SMRO2SMS!$Q]0!,r[-!$E5$o!#4_~!#4_{N!#4_~!#4_+5tO2SMT!#4_qQQGR!#4_3T!#4_4V!#4_~!#4_{W!#4_~!#4_&T!#4_4T!#4_mX!#GX1MBQMS!|V0!,p#,!|V%k!|V~!|V}Z!|V~!|V/zO2SMU!|Vr]QG^!|V4`!|V5b!|V~!|V}c!|V~!|V+U!|V5U!|Vnd!|V3CQMR!|V0!,mK,!|V%g!|V~!|V}f!|V~!|V/}O2SMV!|VriQGj!|V4l!|V5n!|V~!|V}o!|V~!|V+V!|V5V!|Vnp!|V3DQMQ!|V/!,jo-!|V%c!|V~!|V}r!|V~!|V-66O2SMW!|VruQGv!|V4x!|V5z!|V~!|V}{!|V~!|V+W!|V5W!|Vn|!|V3EQMP!|V0!,h;,!|V%_!|V~!|V}~!|V~!|V/:O2SMX!|VqH2QH3!|V3H5!|V4!,eg&!|V~!|Vv!,e>$!|V~!|V$X!|V5X!|VmH9!|V3FQMO!|V0!,e_,!|V%[!|V~!|V|!,ef$!|V~!|V&56O2SMY!|Vr>QH?!|V4A!|V5C!|V~!|V}D!|V~!|V+Y!|V5Y!|VnE!|V3GQMN!|V0!,c',!|V%W!|V~!|V}G!#:-~!#:-,DO2SMZ!|VrJQHK!|V4M!|V5O!|V~!|V}P!|V~!|V+Z!|V5Z!|VnQ!|V3HQMM!|V0!,`O,!|V%S!|V~!|V}S!|V~!|V-3@O2SM[!|VrVQHW!|V4Y!|V5[!|V~!|V}\!|V~!|V+[!|V5[!|Vn]!|V3IQML!|V0!,]{2!|[%O!|[~!|[}_!#:3~!#:3,MO2SM\!|[rbQHc!|[4e!|[5g!|[~!|[}h!|[~!|[+\!|[5\!|[ni!|[3JQMK!|[0!,[G,!|V%!/^&&K?QK@!xg:jQH!$Af3H!$Af4H!$Af~!$Af{H!$Af~!$Af&:!$Af4:!$AfmHq!$899!,XN4!xd%J!#6<~!#6<{!#f%~|Q1}Q:!$^2qHuQH!#ev3H!#ev4H!#ev~!#ev{H!#ev~!#ev&:!$^24:!$^2mH|!$87AQLM!,V,&LRQ!,V,,5o!,V,$!,Uo$fQD;Q!,U#&LNQLQQ!,Tz65o!%|3ekO!%|3BQI2QKk!,Uw+!,$g'74!sj-!&p5,!+uX&}!,$v2SM]Q!,VS'M]O2O6!%k'+M]O3!v1'!t04l!t0/SM^!t3<SM_O!vI$!s~$!&Dk$!%l&$!y=$Fg04B:!ut$!%lE$PQM_Q!;eE+=!xe%Q1PO2g04BW!tN7g04C9SM`!&p\0!uw-!2UI,!sE'O2QM^O3!uH,m!sY02VQ!sv/n!svAn!s=%!vX$1JfH!1-o$Ma!vW+f1!wL>!%r3%y!sQ&!ww=Q!2MX%13?f1!tk,o!tk1!tT$Ma!15C$!'@K3!2<s%2SMbO!'@K,MbO!'@Kz!'@E83z!'@0N!'&Z@YQ5A!36N,!#5\B!''eVY!''ZQ!'&&\!3Gp,5!+MI-!s`@B!tm1!#7]J!#7K&!3/?$!yY+JcQ?!6XD'!zJ+!&kI&!#759!'B&-6@!'B&/6@O1f@fgp+066!3nM~pB013?!uQ$E!,^;$!}`3o!|21!%|V+;!sc4n200212F0!,9B2f2O1i3V2b!&l0$!tz%FO8!,e>%!s;$?Q;jQLOQLPQI5Q!,d]8!sO$@!s+$ASM!,ac$!,=K~!,=K~!,=KP!,=E,QI8QI9QI:!+[#,yQ!,Xw2!,ae&I=QIeO3SMdO3SM!s0$fQ!,2k1Me!+[c0<QMd!,255MQ1Mf0Q!,\w3!,1M8!,\w=!+TR$<!+]:/!tv$!,1M2!,\w3!s`%=O4eQ!+TsDMfO3O4SMgeQMg!+Ts%!+Tc-ICO3SMh!+Tc5MhO4SMieQMiQ!+OE$!+;P$!+:+$!'Hk$!&qF\IFQ!&pc%MjQ!&oP+MkdQMk!&oP7Mj!&oP1!&nVBKkQIKQAqQ!&lA4KmQ!,ZY%MlQM!26a,!&l03!sF$O4SMmO!&l0<MjQ!&kl/Mm!&kl?!&j>9!sl$!&j>@MlO1SMn!&j>>MnO!&j>'MoQ!&j#BMl!&`A2!&ie:!tJ%p!&ie5!s@%q!&ieIKyQ!u80Mo!&hPC!ts4!&hP8!tk-!&hP%!tc:Q!&eD0K|!t`4!&cpB!vU5!&cp7!t`-!&cp%!t`4!tR'~QMn!&b[,MoQ!&bMB!v45!&bM7!tR-~!sb%!tR2Q!&_A&L3QMn!&^+,MoQ!&]m?L5!tR5!&\X8!tR,!&\X&!tR3!t@,6!t@<^QL7!ul6!&[57!t@-!&[5%!t@0Q!&X%&MoQ!&Wj?L;!uZ6!&VU7!t@-!&VU%!t@1!s~/bQL<!s~5!&U@8!s~-!&U@%!s~-Q!&R42L?!t~6!&Pw4L@!s~/!&Ob%!s~/!tf0!&Ob<!,XL,SMr!&ObD!&N=0!,Zb;!&N=1!,[n'!wo%!&N=$Mr!&N=P!,YX'!tr$!&N=I!,[t'!,Z5+LDf0Q!&M@'IJ!&M;,MQIXQ!,YV'!&M6-LGQ!#C1~!#C1~!#C1b!,YP~!,YP'8{O!,YPb!u$$S!u$$10212F12L!u&%13G1112A!wz$F!s+$L!u69!7HL\7`O<Q!7Em8ei3W3Hl!-+b$W!7K]/DO!'bP$6i3X2Lw!sH$!>>4O5!9ZL%5!9ZL`5!9ZL'5!9ZL=5!9ZLJ83O!7IqN!9Z895!9Z8Je!7l[+CO1O1g04C]!s4'6i3Y3F!#gU$3Yi3Z3F!#Re$3Z!-2TD[3F!#S@$3[!sSE\3F2!&ZG$\!sSE]3F2!'0>$]!sSE^3F2!ud$3^!sSE_3F2!'WX$_!sSE`3F2!,bl$`!sSEa3F1!3G5$a!sSEb3F1!'CU$b!sSEc2F!t#%c!sREd2F!s~%d!sREe2F!v%%e!sR?!-9G$f4L14!x-%fi3g4L!'qG%3g!t6Eh4L1!vf&h!#766!sT1i4L11!x>%i!t&Ej4L10!tf%j!sTEk3L9!u,%k!sSEl3L8!vj%l!sSEm3L8!uY%m!sSEn3L7!uX%n!sSEo3L6!uW%o!sSEp3L5!uW%p!xBEq5HSPL!#;O$qi3r4_H!w?&ri3s4_H!'`j%si3t2Ho!s2$t!x/+0!tR;u2E!sR%u!sREv4_H!3PD%v!y1Ew3_H!{p%w!sSEx3_H!x,%x!sSEy3_H!#5[$y!sSEz3_H!w'%z!uXE{3_H!#5{${!sSE|3_H!xZ%|!sSE}3_H!#5{$}!sSE~3_H!xJ%~!uWD403_H!xi$40!sSE13_H!s3$41!sSC!tuD422_H!sr$2!z}+!sR6!z}$433A!58x$43i443A!4o;$44i453A!4r=$45i463A0!s@%6i473A0!s@%7i483A01!s3$8i493Z!sg&9i4:3Z9!s3%:p!#Cw%213Pi4;3C!sL&;!vk%i4<3SST!u&$<!vKE=3SPB!sS$=!sSC!wFI!w?I!vq1!tm=>3SSS!sS$>!sSE?3RTC!sS$?!sS?!ws%@4B47p!vX$@i4A4B47z!s4$Ai4B4B47S!s4$!#JF$}i4C3AS!|r$4C!yLED3AS!|r$4D!sSCp!{i10!wB~!wB&i4E3AS!|]%E!woe!vm%F3HFK!vP$Fi4G3HHI!s3$Gi4H3Hfl!s3$Hi4I3HKF!s3$Ii4J3HIN!t/$Ji4K4HOU!zu%K!w#EL5Hstrm!sU$L!ugEM3H!{L&M!sSEN3HHD!sS$N!sSEO3HPV!sS$O!sSEP2HW!sR$P!sREQ2H!{_%Q!sRER3Hsp!sS$R!wpCpB013{p!#7xGp!#7qGp!{#Hi4S2Zs!tr$S!{S~!{S4p!z~H!u`%i4T2MP!sX$T!w;EU2M!wg%U!tRG!#;+D!ul~!ul6!u:%V3Hsc!sS$V!sS'!#B|;4W3HS3!sS$Wi4X3HRZ!s3$X!xiEY2H!}4%Y!t4+!#<3;Z2H!{1%Zi4[2Hw!s2$[i4\3P!#Kg$4\i4]3P!#NM$4]i4^2P!s?%^i4_2P2!s2$_i4`4HSPL!s4$`i4a3HFR!s3$ai4b3HAF!s3$bi4c3HDI!s3$ci4d1Y!s1$d!u2$@i4e2m!#6%$ei4f5regs!uM$4fi4g4reg!{:%go").
Qed.

End Walk.
End FXG.
