(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(* b4 (seat of             ): deflate() on the both image, block_done's tail, the plain walks (the flush select f + 0x2648, _tr_align's return f + 0x2660, the flush_pending call site f + 0x27f4 and its return f + 0x27fc), made by                          from the ASan text and the runs' files of                   What the both code changes (both-patched.dis l.101973-      , l.102080-      ): the code points; strm in x12; GCK's eight registers; the stage frame's eleven slots. The other comments are the ASan text's. *)
(* reloc14 5db5e6240c40431d0f481a8674f50258 *)
(*                    (ASan deflate() G4, footprint form): block_done's tail, the plain walks: the flush select at +0x2270 (Z_BLOCK straight to the flush_pending call site, Z_PARTIAL_FLUSH to _tr_align, else _tr_stored_block(s, 0, 0, 0)) (gd_selA); _tr_align's return (+0x2288) to the call site (gd_taretA); the flush_pending call (+0x27a0) (gd_fpA); and its return (+0x27a8): avail_out = 0 -> last_flush := -1 and Z_OK through the epilogue, else D_TRL (gd_fpretA). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_B () := KReplay.lz_vm "#%3BC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#qflA6a_A3GCK!zb25Logic3and!z}4!sA%2eq00C8!zu[PropExec4getrK!|QD!}f>1Z!}_/!tp-4True01C9!trZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!tR_8DSLayout6p_strm!t7=div!sC=po!u6=2le!v~@1C!#4Mw<cs_avail_out!t1y7ds!vSA2lt!{E:x00I!w}[4LibA5ExecF7mstepsF!#6|o6Segs6a8s6a_segs!}>fmkst!tpu7s6a_romC>!#4dsB3FXG4Walk;gd_fpret_pc!#<Y;4bool00!|/=eqb!zBy>set_last_flush!|x@3K!u6A1!sFB2!#3p^9!#5D$Tac6reg_in!t;=list!#6u3!sF3!#6y_7BitsLib2BR!#@ExFd!xz=mul!xzzds_lit_bufsize!uPyRZ!u3y9ds_window!#7S|prev!t+}headI!}6?0!vX~_!x`$!#<8xds_hash!t1%!}+f6BR_out!#@Fg;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mappe!#Erh8dsl_SIZE!sth=p!vP$ing_bufC!#K`7notK!#S]B2!vDf5cell!xyi8p!#6=%!u/<3na!#<E>!sE$!#H[l6ZIface7arr_len!s~xget!#Lkjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#H\n<DeflBlkApi6a:zsl_outA!#XNo!#?f+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_fact!z>i6zp_out!#GB;6of_natC!#6z;length!#@vx:cs_out_!~hc!uc'5zp_in!tzy8cs!}~t!xg,5dsh_K!t%x9dsh!#Qa$!#ePx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,~fr!t'y!}~&s_amem!v8r8amem_rng!|A\3D6S3DS68ds6!#Cld!}3'8z!#Db&!#3r:>pow_pos_nonnegI!#fd<!#Zv<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uD$!#qi=!#X%$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op2!#`k>!wQ$!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#pL72eq01!srA=!sr0!sR6!{Z&4f!zE5!t3&or!#j6o8RtCellsA9rt_c!s0$!#6KjShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#;W14rwin!#Tme4cell!#:Mg=zsl!#t],!#BXv8apart_ij!|Z6;ZifyClasses;rew_iff_rev!#Xl2Peano2lt!siB5mkrelI!#Vh?!#<C34Znat5Nat2Z6inj_lt!sH>9i!#=N&!tY69SatDivModCZ_div!sP&!#>#8!te,:comparison!#>1=7!sL%e!#=:?!#7ZI5!yR_:FillWinMem5!xI$!ws,5Lists7ListDef3nth!#=><prod00!#CD_@!#RG,_free:zr_!#EJ%K!tGA1C!$&|?;bv_unsigne!#p_<8eqb_spe!#wE<7reflect00!#`}76eq_ind!#{-d3rdn!#anC1!$9C:?!s<26BvBase=Z_to_le_byte!vn-!xS16Forall02I!#5,^!#wJ$8sidecon!y-_!st/c_deno!#`9_!#y4+3mkE!#Uv;3app!t5i6NoVa!#eq`!ss,2F0!usjF0'K!xOo5!st_!$4/,4expr0:!stp3!stp2!stp1!wLp1K!$E6?5Instr;branch_!sX$2!sXT1!#?;n!#E2$Sym6sh0_r!#id_!$:e-ed!#5sRbytes_le_to_Z!|si=symex_read_le!#9$78!#9$$_r!#=~H1!#cw<modulo!sF<9mod_small!#BQA9and_morph!sOB6eq_if!#uN88!#C}$f!t;C6mkapp2!sLB3in!#EB68ZifyInst7Inj_Z_Z!#D{Dapp!#Bn<div_mo!#>]<=mod_pos_boun!sMBneg!sM25!u&%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#RF?!#[`/2!yfD5Psatz!#Xc7!sO8!sxL5!sOK7!uFN1!s{K4!#WD=3P!$9R$!sG4!#H>+!#ZzF7!#XOD5!sIE4!#Vi75False00!#B|B1!#B-e9scs!#B/n=!tj%_of_rev!#ZM73and!u2a!t=,7pins_okI!#<}n0!#9wjvv!u\i8vb_go!#Dok8f!sup7rg!su$!#JJe6!#ON$00K!srm!|4g7flat_ok!#JI<snd!t6f6sok!t5@fst!#@bJ>Riscv!sE+8store_ok!xci>!#@e$!s{'!#4v2!#Zy%e!#Z7Ee!#=HA7!#\0%!#A+<to_na!#4ni8!{3&!|&]!$Ro,6acc_!#aR]!sq-<rng_acc_litZ!$Pq~k4FRzd!t0~lk3FRz!t/~!t/$f!vB~!vB$s!vB~!vB%!#7E_7!{8%F7accs!~Tb!sr'8run_accs!#7De3cfg01!#9%e5aview0!#Xai;entry!$m[$!vQg<symexF!#tk%!ude9sym!$oI%!v[g6s!uf$!#<^h!sr&!tfg!u]-!#akf3run!$Rj=N00!#g_@5bv_eq!#?-freg!}Dc!w5+_reg!#CIjchang!$M7`!st-sr_pi!$Pc`!~<'sr_i!#B8ginv!w?i4s_pc!snf9mem!#N8d!vF+_log!#n2[7CatExec6wbytes!{tA4BvW!#<M~lkADI_s!$go-D!$Nor3ar!$:}y9AF_!vd&!wTcD!$E6$_!#qi/!yC`!$#O$;sub_frang!suhA!su-_later!s{f@!s{/here!$1p9x!#OFa!t<&cell_write_other!#e~;tra!#5/g6s!$V/$!t679False_in!#76i:!$oI$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_A.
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
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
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
Proof using HL.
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
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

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
Proof using .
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
Proof using .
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
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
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
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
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
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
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
Proof. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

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
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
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
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Definition dfCA6 : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27f4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2814)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Abbreviation GCK := (DflA6a_A.GCK S p sp).

Lemma le4_m1H : Z_to_le_bytes 4 18446744073709551615 = Z_to_le_bytes 4 (-1).
Proof using . apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. reflexivity. Qed.

Local Ltac open_gd HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let MF := fresh "MF" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & _) & _); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  clear AS1 AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L56 & L64 & L72 & L80 & L88 & L96 & L104 & L112 & L120 & L136 & L144);
  unfold cell in L56, L64, L72, L80, L88, L96, L104, L112, L120, L136, L144;
  let Z32 := fresh "Z32" in
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32; unfold cell in Z32;
  let A01 := fresh "A01" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 1%nat 6%nat A16.

Local Ltac gd_run pins dirs rds vbx pvx :=
  run_cfg dfCA6 ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat);
                  (8, EAdd (EVar 32%nat) (ELit 40)); (20, EAdd (EVar 35%nat) (ELit 32));
                  (22, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
                  (23, EAdd (EVar 32%nat) (ELit 8));
                  (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]
                  ++ pins)
    40%nat dirs rds vbx pvx.

Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GD" g; fail end.

(* the bounds a walk with no memory access needs (the pins' ranges) *)
Local Ltac open_regs :=
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI; unfold DEFL_FR6a in HFK, HKF;
  let Hfl2 := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl2.

(** * The flush select: +0x2648 *)
Definition gd_sel_pc : word :=
  if flush =? 5 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27f4)) : word)
  else if flush =? 1 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) : word) else ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block) : word).

Lemma gd_selA : forall regs m,
  GCK regs -> getr regs 11 = zw flush -> getr regs 12 = zw strm ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2648)) : word) m s6a_rom) (mkst R gd_sel_pc m s6a_rom)
    /\ GCK R
    /\ (flush = 5 -> getr R 12 = zw strm)
    /\ (flush <> 5 -> getr R 10 = zw S)
    /\ (flush = 1 -> getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2660)) : word))
    /\ (flush <> 5 -> flush <> 1 ->
        getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x26c4)) : word) /\ getr R 11 = zw 0 /\ getr R 12 = zw 0
        /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m (P2 & P21 & P19 & P8 & P20 & P22 & P23 & P24) P11 P12.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. open_regs. unfold gd_sel_pc.
  destruct (Z.eqb_spec flush 5) as [F5|F5]; [|destruct (Z.eqb_spec flush 1) as [F1|F1]].
  - gd_run [(11, EVar 34%nat); (12, EVar 35%nat)] [true] (@nil (option expr)) (@nil (nat * Z)) (@nil Z); gd_fin.
    exists R. split; [exact Hms|]. split; [unfold GCK in *; repeat split; reg1 HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros Hc; contradiction|].
    split; [intros Hc; lia|]. split; [intros Hc; contradiction|]. fr_weak Hfr.
  - gd_run [(11, EVar 34%nat); (12, EVar 35%nat)] [false; false] (@nil (option expr)) (@nil (nat * Z)) (@nil Z); gd_fin.
    exists R. split; [exact Hms|]. split; [unfold GCK in *; repeat split; reg1 HR Hfr|].
    split; [intros Hc; contradiction|]. split; [intros _; reg1 HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros _ Hc; contradiction|]. fr_weak Hfr.
  - gd_run [(11, EVar 34%nat); (12, EVar 35%nat)] [false; true] (@nil (option expr)) (@nil (nat * Z)) (@nil Z); gd_fin.
    exists R. split; [exact Hms|]. split; [unfold GCK in *; repeat split; reg1 HR Hfr|].
    split; [intros Hc; contradiction|]. split; [intros _; reg1 HR Hfr|].
    split; [intros Hc; contradiction|].
    split; [intros _ _; split; [reg1 HR Hfr | split; [reg1 HR Hfr | split; reg1 HR Hfr]]|]. fr_weak Hfr.
Qed.

(** * _tr_align's return: +0x2660 -> the flush_pending call site, a2 = strm *)
Lemma gd_taretA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLD S p flush sp m -> GCK regs ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2660)) : word) m s6a_rom)
           (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27f4)) : word) m s6a_rom)
    /\ GCK R /\ getr R 12 = zw strm /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof using HF HH.
  intros regs m1 m X HDI HAF HSPL (P2 & P21 & P19 & P8 & P20 & P22 & P23 & P24).
  open_gd HDI HAF HSPL.
  gd_run (@nil (Z * expr)) (@nil bool) [RVal (EVar 35%nat)] (@nil (nat * Z)) (@nil Z); gd_fin.
  exists R. split; [exact Hms|]. split; [unfold GCK in *; repeat split; reg1 HR Hfr|].
  split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(** * The flush_pending call: +0x27f4 -> flush_pending(strm), ra = +0x27fc *)
Lemma gd_fpA : forall regs m,
  GCK regs -> getr regs 12 = zw strm ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27f4)) : word) m s6a_rom)
           (mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) m s6a_rom)
    /\ GCK R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27fc)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m (P2 & P21 & P19 & P8 & P20 & P22 & P23 & P24) P12. open_regs.
  gd_run [(12, EVar 35%nat)] (@nil bool) (@nil (option expr)) (@nil (nat * Z)) (@nil Z); gd_fin.
  exists R. split; [exact Hms|]. split; [unfold GCK in *; repeat split; reg1 HR Hfr|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(** * flush_pending's return: +0x27fc -> last_flush := -1 and Z_OK (avail_out = 0), or D_TRL *)
Definition gd_fpret_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) =? 0 then pc_epiA else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2814)) : word).

Local Ltac gd_close HDI HAF X :=
  clear_aparts; let A01b := fresh "A01b" in apartF 0%nat 1%nat A01b;
  repeat match goal with H : mstepsF _ _ _ _ |- _ => rewrite le4_m1H in H end;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    first
    [ lazymatch M with wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v) =>
        pose proof (DI_st_last_flushD _ M1 _ v a HDI ltac:(lia)) as HDI2;
        pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
        pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) M1 a (Z_to_le_bytes 4 v) HAF ltac:(lia)
                      ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                      ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo;
                            apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE; cbn; lia)
                      ltac:(lia)) as HAF2;
        exists R, M; split; [exact Hms|]; split; [exact HDI2|]; split; [exact HAF2|]
      end
    | exists R, M; split; [exact Hms|]; split; [exact HDI|]; split; [exact HAF|] ];
    split; [unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells|];
    split; [unfold SPLD, DEFL_FR6a in *; repeat split; frame_cells|];
    split; [unfold GCK in *; repeat split; reg1 HR Hfr|];
    split; [first [intros Hc; discriminate Hc | intros _; split; reg1 HR Hfr]|];
    split; [first [intros Hc; discriminate Hc | intros _; split; reg1 HR Hfr]|];
    fr_weak Hfr
  end.

Lemma gd_fpretA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> GCK regs ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27fc)) : word) m s6a_rom) (mkst R (gd_fpret_pc X) M s6a_rom)
    /\ DI m1 M (if cs_avail_out (ds_strm X) =? 0 then set_last_flush X (-1) else X) /\ AF M
    /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ GCK R
    /\ ((cs_avail_out (ds_strm X) =? 0) = true -> getr R 10 = zw 0 /\ getr R 2 = zw SP)
    /\ ((cs_avail_out (ds_strm X) =? 0) = false -> getr R 11 = zw flush /\ getr R 12 = zw strm)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HF HH.
  ltac2:(KReplay.run1z (kr_t_DflA6a_B ()) [] "#B=pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Ef2f1f0O<g008JS1F!sY>Q1Ef2O8g009eS1G!s>$f3f5O3g00;?S1H!sc,5flush!sI%4O5g00<XS1I!t+-spf8O4g00>0S1Jg00>KS1K!up%>eS1Lf9g00?lS1MQ!v}$@OS1N!vk/Og00@mS1PO3S1QO2g00AIS1Rg00BSS1S!t3$Q!sZ&2Q1;!s]%TO1S1UO2S1VO1S1WO3Q1JQ!tI$Q1Lf9Q!t?$!s^$1!s^$!xO$XO1S1YO1S1ZQ!t@%[O2Q1R!t--!s%J1!s%O!ua&\O1S1]O1S1^O1S1_O1!s$QS1`!s,%aO1S1b!uiA1Q!zf%cO1S1dO1S1e!ui&f!ui$p,1SO1!sj>!{G$g!sZ&h!sZ$g00C0S1ip,1S!vQ-!vt$jO1S1kO1S1lO2S1mO1S1n!t,>!sV$o!t,&p!wL&ig00CMS1qp,1pO1!sO$!|m$rO2S1sO1S1t!sz>!w^%!xX$uO1S1vO1S1w!t2&x!t2-DYS1yQ1sg00E6S1zQ1O!vV'!wr&{O2S1|O2S1}Q1aO2S1~O1S20!w;AuO1S21O1S22!tD%23!tD'!vR%gO2S24O1S25O3!u;<!yy+!t[%26O1S27O1S28O1S29!t&&:!t&'Q1yQ24Q!t~$2;!t~%2<O1S2=O3O2!s$,Q!}Z$ESS2>g00EoS2?g00FMS2@g00H0S2Af6!tB%B!}A$INS2CQ2BQ!vB,^O1S2DO2S2EO2!sK%jS2FQ!#5J$2FQ1B!s%$Jg00JDS2Gg00KRS2Hp,3RNGg00LmS2Ip,2fxf=!uo$<!uo-1!ux1!|y+!},22Q!{@$2J!|'+2K!s1,L!s,%M!|L02N!vV&Of:g00N4S2PO5Q!tY'1g00ONS2Qf9O1f0Q2PO5O4!x\$!#75JQ1Ef;f0g00Q7S2RQ1Cg00QWS2SQ2@Q2Af9O1O1Q2?O2S2Tg00R4S2Uf9g00SYS2V!x_%2f9n010!s#$20000O<!tT$!#7|B0O8S2W!sQ$!#7}%0f<!zn&!#7{90O5S2X!sH$!#7|11O4S2Y!{R&2RQ!t}$T7S2Z!{h22!zy-XO1!w%&!#6U%2?!#3i$!sS-QO2Q1WO3O2S2\!#;I$!t43WS2]!t4>u!t4+^!#4x%!uI%!t94!sX'27!sX+_!|A&!#3g%O1S2`!tZ%a!tZ'6Q15O1S2b!tb%g00U7S2c!xE$VDS2dQ2bQ2[Q!s/&^!s/'_!s/&!~o/!}p%e!tM&g00VdS2fQ2bO1S2gO3!s$%S2hO2Q2]O3S2i!u8,3f1O2S2jQ1Lf?f1O2O3!tr%i201rpB1120!~;/O2O2i211MpB0121O2i221R!s3$2O2!sa%f0!t-,;!wS,!w20<Q!#;\$b!s>5!#91=<Q!#8s$n!s>5pO2Q!#7^3<Q1xO2Q!#6P3<Q23O2Q!#5v0<Q2:O2Q!#4}5!sJ,=!u,:=!u,@=!u,:=!u,:=!u,:=!u,7=!u,7Q1JQ2>Q2?!~r&:!zE%kO2Q2CQ2kQ!#6V$Q!#6Q6Q2GQ!#6G&!#4g'AQ2Of>Q!#4{0Q2Qf=!#4v^?f0Q2RQ1CQ!#4l'=!#4l,lQ2Uf=Q!#4b+=!#4b6!#4=2@!vT%!#3y$!#3e/lQ2ZO3Q!~q6l!|$$Q!}W+2bQ!|4+!|'%C!|7%m!|-'!|%9!{|'!{w=?!yX:@!yX@@!yX:@!yX:@!yX:@!yX7@!yX;!sH+A!tk$S2n!tn-S2o!sJ3hO2S2p!tt$S2q!sD3pO2S2r!tz$S2s!sD3xO2S2t!u$$S2u!sD223O2S2v!u-$S2w!sA0:O2S2x!u4$S2yO2S2zO2S2{O2S2|O2S2}Q!{s2>!{s%~!{s&~!{sTEQ2OfB!{s6A!{s_C!{s5A!{s,30Q2UfA!{s-A!{sGD!{s;30!{s;30!{sDG!#8x-!{p[C!{X@D!{X:D!{X:D!{X:D!{X7D!{X5!s[0E!tK:E!tK:E!tK:E!tK7E!tK3Q!z^2B!z^$31!z^%31!z^TIQ2OfF!z^6E!z^_G!z^5E!z^-2Q2UfE!z^-E!z^GH!z^<2!z^<2!z^DK!z^gG!xs:H!xs:H!xs:H!xs7H!xs7!sD+I!t1:I!t1:I!t17I!t11!y|3F!y|%3!y|&3!y|TMQ2OfJ!y|6I!y|_K!y|5I!y|-4Q2UfI!y|-I!y|GL!y|<4!y|<4!y|DO!y|gK!xY:L!xY:L!xY7L!xY5!sB+M!so:M!so7M!so/!yH3J!yH%5!yH&5!yHTQQ2OfN!yH6M!yH_O!yH5M!yH-6Q2UfM!yH-M!yHGP!yH<6!yH<6!yHDS!yHgO!x?:P!x?7P!x?3!s@+Q!sU7Q!sU,!xl3N!xl%7!xl&7!xlTUQ2OfR!xl6Q!xl_S!xl5Q!tx%8!xo&9Q2UfQ!xo-Q!xoGT!xo<9!xo<9!xoDW!xogS!x$7T!x$738!wt&8!wt&fQ!v|QTfSfR!v?$g00WDS3:Q2H!#i?9!#^~4!s%-27O1S3;O!#h:03<!s71!s;%=Q!#jH;1Q3<O1S3>!s\5?!te<!sT7@g00XK!ut>O6S3A!vB1g00YcS3Bg00Z@S3C!sW$!#gg%!uU$DO2S3!vS$O;!vQ%[eS3F!w6NUfTg00]=S3GfSO1g00^]S3H!s2&`;S3IfSO1Q2AfSO1O?!z;%g00aYS3Jg00b7S3K!sI$3K!tn&!#3,'!sG$cWS3L!sG%L!sG-KQ3JQ3C!s?%!uP'!#@&'!~BLZQ2OfW!~B6V!~B_X!~B5VO!#80+MQ2UfV!~?-V!~?GY!~?<M!~?<M!~?D\!~?Uf0Q!|e%3=Q3?Q3@Q!z73Q3EfVfU!yk$Q!yfPXfWQ3GfVO1Q3H!s,%I!s,$!va&?!y1+Q3K!sF%!yM6Q3L!sB%!yH7V!yH8!twSYfXQ3GfW!tw%!s,$I!s,$2AfW!tw4W!tw>W!tw;W!tw5!{?M^Q2Of[!{?6Z!{?_\!{?5Z!{?-NQ2UfZ!{?-Z!{?G]!{?<N!{?<N!{?D`!{?Y!xrO[fZQ3GfY!xr%!s,$I!s,$2AfY!xr4Z!xr>Z!xr;Z!xr5g00e!}5E\f[f5!#;O&fES3O!sY/f\!sR'f[O8!sK%gVS3PQ2H!sB%f[!y5$g00hfS3Qf[O1!s5%jCS3R!sM'p!sM,kRS3S!tY+f\!uX$g00l_S3T!sz%g00miS3U!us%3Tf\g00o7S3Vp!#zx$3EO3Q1=g010JS3W!x>$!sw'0O1g010cS3XQ1@O1S3YO3O1S3ZQ!sP'f^f1O1Q!s?%!xg%i231x!xl$!#jB/!~O&!v21]!v2+\!v2$Q!v,%!s=$f\!|<%3Qf\!v$$Q!u{%]!sV&!sC%!uv-]!u[+!sf$Q!ul-]Q!ug3Q!u;/_!u;4!u65!~fMcQ2Of`!~f6_!~f_a!~f5_!~f-[Q2Uf_!~f-_!~fGb!~f<[!~f<[!~fDe!~fY!y11_!y1+^!y1/`!y1$_!y1+_!y1/`!sV$_!y15`!xx+`!y13`!y1Ab!y1G!tl+a!tl$`!tl+`!tl/a!tl$`!tl5a!t[+a!tl3a!tlAc!tlD!zuMgQ2Ofd!zu6c!zu_e!zu5c!zu-\Q2Ufc!zu-c!zuGf!zu<\!zu<\!zuDi!zuY!xg$c!xg$b!xg+c!xg/d!xg$c!xg5d!xV+d!xg3d!xgAf!xgE!tW%d!tW/e!tW$d!tW5e!tF+e!tW3e!tWAg!tWB!z>MkQ2Ofh!z>6g!z>_i!z>5g!z>-]Q2Ufg!z>-g!z>Gj!z><]!z><]!z>Dm!z>YQff!xR/h!xR$g!xR5h!xA+h!xR3h!xRAj!xRC!tK+i!tK$h!tK5i!t:+i!tK3i!tKAk!tK@!yuMoQ2Ofl!yu6k!yu_m!yu5k!yu-^Q2Ufk!yu-k!yuGn!yu<^!yu<^!yuDq!yuY!xF$k!xF$j!xF5l!x5+l!xF3l!xFAn!xFA!t62m!s}+m!t63m!t6Ao!t6>!yTMsQ2Ofp!yT6o!yT_q!yT5o!yT-_Q2Ufo!yT-o!yTGr!yT<_!yT<_!yTDu!yTY!x1-o!wx+p!x13p!x1Ar!x1?!sh%q!sy3q!syAs!sy<!y&MwQ2Oft!y&6s!y&_u!y&5s!y&-`Q2Ufs!y&-s!y&Gv!y&<`!y&<`!y&Dy!y&YTfs!wt3t!wtAv!wt=!sf%u!sfAw!sf:!xZM{Q2Ofx!xZ6w!xZ_y!xZ5w!xZ-aQ2Ufw!xZ-w!xZGz!xZ<a!xZ<a!xZD}!xZ[w!waAz!wa:fN!#[_PzfyQ3GfxO1Q3H!s,%I!s,$2Afx!#[_%g011ES3bQ2Hfzg012NS3c!tj&1N!w'$g013\S3dg014;S3e!s8$4ZS3fQ3JQ3GfyO1O2g0162S3g!s:/O7!zJ$!t'+7JS3h!t''OQ3d!s%$e!#mq$iQ!sw&H!sc%Q!sr&H!sr98VS3j!sr-!se+I!se1I!se-g019bS3k!sj$!$JG'!v\&1SQ2A!sS$6!sQ%;3S3l!sQ$!sH$!sD'4!sD%<BS3m!sA23!sA%=eS3n!wnN{fz!sh'<g01?AS3o!sL$!vg&!uz&!uB&!sQ'5!y~/!}lLp+01AQ2Of}!}o6|!}o_~!}o5|!}o-pQ2Uf|!}o-|!}oFp+01!$E-;3p!}r<p!}rCp+01!$E1$3q!}xU!zC$|Q!|73!{4'!zH'Gf{!zH/!s5&!{//}Q!{v0!{i-|!{i1|!s`6!{d:!s`0I!s`0!{_$}!{_9|!{_&Q!{Z%}!{?+|!{Z&Q3m!s<2!#:H$!{PO~f}!sc'<Q!{K-|!{K%!s,$!u%$!sL'!{K1!ut+~!vV<}!vV1}!vV3~!vV<!s`0I!s`0!vV$~!vV9}!vV1~!v@+}!vV-!s<1!vVT!{m$f~!sf'!vY0}!vY%!s,$!u+$!sL'5!~|ZEQ2Op+01!$H75p+01!$H:^!}+%!#3,2!s|&!#30'rQ2U!#4U%!#33&!s5$!#36I!$HI<r!#36;r!#36FG!#>,XbQ2H!uE%!zr:!#5;$!zu/!s8+!zx-!wY%!z{:!va'!z~,!s8+!{%-!si%!{+7!sT'!{/,!sR$!zt'!sE'!{5&!sB8!{;XC!ta%!sl,!{A/!s:&!v-&!s0$!uM'!sX-5!~~6!t%$!vJ?B!vJ4B!vJ6C!vJ<B!vJ4C!v-/B!vJ1!sB4!vJXD!ta%!sl,!vJ3B!vJ+B!vJ+B!vJ+B!vJ/!~oPI!~o&F!~o9E!~obG!~o8!$LQ-s!~o&E!~o1E!~oJ!$LZ<s!~o<s!~oGK!~oaE!z`?D!z`4D!z`6F!z`<E!z`4F!zD/E!z`1!sB4!z`X!zD$F!sl-!z`3E!z`+E!z`+E!z`+E!z`0!u]/G!u]<F!u]4G!uA/F!u]1!sB4!u]X!ta&!sl,!u]3F!u]+F!u]+F!u]+F!u],!}=PM!}=&J!}=9I!}=bK!}=8!$Oj-t!}=&I!}=1I!}=J!$Os<t!}=<t!}=GO!}=Y!ys'I!ys<H!ys4J!yW/I!ys1!sB4!ysXK!xQ&!sl+!ys3I!ys+I!ys+I!ys+I!ys-!u//K!tk/J!u/1!sB4!u/X!#5h$!sl-!u/3J!u/+J!u/+J!u/+J!u/'!{zPQ!{z&N!{z9M!{zbO!{z8!$RD-u!{z&M!{z1M!{zJ!$RM<u!{z<u!{zGS!{zY!yE'M!y%/L!yE1N!sB/M!yE[!w}'!sl+!yE3M!yE+M!yE+M!yE+M!yE+!tf+O!tf/N!tf[P!sq$!sl-!tf3N!tf+N!tf+N!tf+N!tf%!{'PU!{'&R!{'9Q!{'bS!{'8Q!{'-v!{'&Q!{'1Q!{'J!$Ta<v!{'<v!{'GW!{'Y!x|$Q!x|/P!x|[S!w^&!vQ+!x|3Q!x|+Q!x|+Q!x|+Q!x|&!tHVT!tM$!sn&R!tH6R!tH+R!tH+R!tH+RO1O5!zDPY!zD&V!zD9U!zDbW!zD8U!zD-w!zD&U!zD1U!zDJX!zD<w!zD<w!zDG[!zDY!x^RV!uq&!v5$T!x^$1Jg01@ZS3!wf$VO1Q1J!s{&!s6+Q3Sg01B8S3y!t2A!w7-8!wV$!sj%!{|%!z'$VQ1S!sX+O2S3z!s/$!#n\2!w2$!$$6@!zg1V!zg+V!zg+V!zg+V!zgT]!zg&Z!zg9Y!zgb[!zg8Y!zg-{!zg&Y!zg1Y!zgJ\!zg<{!zg<{!zgG_!zgU!sR%f0Q!yz%X!yz2Y!yz'Q!yuJX!yu'Z!se%!yu-YQ!yg>[!$-wB!tb,Z!tbSY!tb'[!se%!tb-Z!tb?\!$&@>!{I1Z!{I+Z!{I+Z!{I+Z!{ITa!{I&^!{I9]!{Ib_!{I8]!{I-|!{I&]!{I1]!{IJ`!{I<|!{I<|!{IGc!{I]!yX,\!yXS\!yX'^!vF%!yX-]!yX?_!$0rB!tPL]!tP'_!tU$!tP/^!tP?`!$+S<!{$1^!{$+^!{$+^!{$+^!{$Te!{$&b!{$9a!{$bc!{$8a!{$-}!{$&a!{$1a!{$Jd!{$<}!{$<}!{$Gg!#7K^!yFL_!yF'ap!}E,!yF%a!yF?c!$2sA!xA%!sg>d!$2t:!z,1b!z,+b!z,+b!z,+b!z,Ti!z,&f!z,9e!z,bg!z,8e!z,-~!z,&e!z,1e!z,Jh!z,<~!z,<~!z,Gk!z,_!x]$d!x]?g!x]Ie!x]+e!x]+e!x]+eO1O5g01CQ!w\C!%WE'ra!wi0,2HH!vz%1JQ2>p,1K!sF$O2S40!s7$2sp!%]=,_O1S41O2S4!ux$S43!sb+Q2?p,1SO2S44Q2>Q!%cW3!$|c-!s+$21O1S45O!${2246O2S47Q4!t0$8O2S49!t5'CQ2?!$+m'O2!t7%!$+~+3BQ1O!$k+,2S4:O2Q!t|';!t|/!#yL'!sm,!#y]&!s[0<!s[1j!s[3j!tJ1L!tJ-=!sm->!sm1V!sm3!$:6,!s[,?!s[0!%YW'2S4@!s^&!%fT/!w//\O1S4A!vo%BO1S4CO1S4DO2S4E!vy&FO2S4G!t1/g01E3S4H!yR$!tl-!s8+Q1ig01F?S4Ig01F_S4JQ3Jg01G?S4KQ2A!ut'!ts$LO1S4M!~W&!s?'S4NO2S4OO2S4P!u`+Q!tR/H`S4R!tR-C!tR$!s8'!#rM$g01IkS4S!t%1TO2S4UO2S4V!t%+WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^!#7N$43Q4^!#6>On!#6>%k!#6>8j!#6>al!#6>7j!#6>+4_!#6>%j!#6>0j!#6>Im!#6>:4!$N^;4_!#6>E20!#USW!wG%1JQ49Q4]!wPO22!wP&o!wP9n!wPa20!wP8n!wP-`!wP&n!wP1n!wPI21!wP<!$M+;4`!wPG4!wPY!wG$1JQ4;Q4\!wPP6!wP%23!wP822!wPb4!wP722!wP-a!wP%22!wP022!wPJ5!wP<!$Kz;4a!wPG8!wPY!wG$1JQ4<Q4[!wPP:!wP&7!wP96!wPb8!wP86!wP-b!wP&6!wP16!wPJ9!wP<b!wP<b!wPG<!wPY!wG$1JQ4>Q4Z!wPP>!wP&;!wP9:!wPb<!wP8:!wP-c!wP&:!wP1:!wPJ=!wP<c!wP<c!wPG@!wPY!wG$1JQ4?Q4Y!wPPB!wP&?!wP9>!wPb@!wP8>!wP-d!wP&>!wP1>!wPJA!wP<d!wP<d!wPGD!wPY!wG$1JQ4GQ4X!wPPF!wP&C!wP9B!wPbD!wP8B!wP-e!wP&B!wP1B!wPJE!wP<e!wP<e!wPGH!wPY!wG$1JQ4QQ4W!wPPJ!wP&G!wP9F!wPbH!wP8F!wP-f!wP&F!wP1F!wPJI!wP<f!wP<f!wPGL!wPYQQ4Wg01KJp!#TFc!#O`%E!#NI%Ep,1KO2O2g01Le!t,j!&'r'2S4gQ2>!s6'Q1N!&7_$4!sA$i!tD$ND!tD^A!tD'g01OaQ3z!uM$!sL$!#Vd,1!#Uq%jO1S4kO2S4lO2S4m!tN$Q;!tNb2C!ve+g01RX!uEdg01T;S4n!#[6&2S4o!}>$np,1Sg01USS4pO2S4q!s=%!#WV+4:O2S4r!s='!#V~-S4s!s='!#V`&4=O2S4t!s='!#V0-S4u!s=&!#Ug&g01V]S4vO2S4wQ4n!#Tr,!#T&$xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~!#Rp%oQ4~!#3ROS!#3R%P!#3R8O!#3RaQ!#3R7O!#3R+50!#3R%O!#3R0O!#3RIR!#3R:5!%y7;50!#3RFU!#3RX!wG$1JQ4qQ4}!wPPW!wP&T!wP9S!wPbU!wP8S!wP-1!wP&S!wP1S!wPJV!wP<1!wP<1!wPGY!wPY!wG$1JQ4rQ4|!wPP[!wP&X!wP9W!wPbY!wP8W!wP-2!wP&W!wP1W!wPJZ!wP<!%zS;52!wPG]!wPY!wG$1JQ4sQ4{!wPP_!wP&\!wP9[!wPb]!wP8[!wP-3!wP&[!wP1[!wPJ^!wP<3!wP<3!wPGa!wPY!wG$1JQ4tQ4z!wPPc!wP&`!wP9_!wPba!wP8!%Ps,54!wP&_!wP1_!wPJ!%P|;5!%|Q;54!wPG!%Q#X!wG%1JQ4uQ4y!wPPg!wP&d!wP9c!wPbe!wP8!%MN,55!wP&c!wP1c!wPJ!%MW;55!wP<5!wPG!%MZX!wG%1JQ4wQ4x!wPPk!wP&h!wP9g!wPbi!wP8!%J`,56!wP&g!wP1g!wPJ!%Ji;5!&#';56!wPG!%JlX!wG$g01WkS57Q1OQ4kO2S58!#y=%1OO2S59!#My%4!&Ib&?Q4lO!#}c%S5:!s/';!#NI&!s\$<g01XSS5=g01XoS5>!t,%f1O3pB0000i242Ha!t[$4S5?Q5<Q5=!t9'!t-+!uA$4S5@p-0p-0Q3JQ2fg01YSS5AO1g01Z?S5BQ!s3'_S5CQ3Jf1O2S5Dg01[=S5EQ3J!sE$[[S5Fg01\?S5G!s;'\jS5Hg01]IS5IQ5Ig01]iS5Jg01^IS5KQ!sQ&Q5HQ!sG$Q!sB%mS5L!sB:_QS5M!sB7f3O6S5Ng01`5S5O!se:`YS5P!#wh$aDS5Q!s1&gS5RQ3JQ13O2S5Sg01bJS5TQ3JQ46O2S5UO3S5Vg01bmS5WQ!sA%1aO2S5XO4g01cTS5YO7O7Q!u19Q!u+:4O6S5ZQ!u#9Q!tz$Q5VQ5Wg01d4S5[!s7$!tM%!x|$\Q10Q4jO1O3S5]O4Q5YO7S5^!tZ$3XQ5IO1Q5^O8g01dW!t4,JO2S5_g01e9f0f2g01ekS5`Q2RQ2ZO2S5a!|4%g01fEf0f2O!#BN$dg01g1!yD$?f1O3O4S5bi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!za$8i294__p!s4%9i2:4__p!|Z%:!zZ+g01gPS5cQ1Jf1!#~X$f0!wc&d!wP$O2Q1Jf2Q2>Q5d!{N$S5e!s=$!sT%1!sT&f!{j38!s+$9!s+$:f0!sU$!&ll~11!se4TO!$,Y+5gO1!s$aS5hp,1SO2Q44p,1SfHO4i2;7__arith!wJ$;i2<6__sat2!s6$<i2=!s6%3!s6$=Q2>Q47!vJ$Q58Q5;Q5?Q!#330!~y$Q!#3%%Q5DQ!~m&Q5F!{49!~O8!|?<N!{|BQ!s+$S!{t&4DO2S5iO3S5jQ5WQ5X!{r&!}I>!}-C!so%!|c,k!|c1kO8Q5_Q5b!{]%!{Q%!{H%!{@%!{8%!{02Q!{'4!u0$l!{'4l!{'&m!{'1!sT$n!{'F5h!$1+,Q4@!s4+f5O4!xs'>!xc%7!s6$>i2?!s6%8!s6$?!xs$E!t:%+02h!&hBCp+02k!%w<%1gjS5op+02lO!%w#$1iHS5pQ2H!s;$p,1SQ4p!#?6$!s=,!#]8/!sB4h!sB>!#]B,!sB4!#]G,!sB3!$45'4v!sB%3!s%$2>!#]M+!#;;$q!wK&2!s5%rQ4PO2S5s!#=Q$f2O2S5tg01j\S5u!t,%31f4f3O4!#=`&v!wy+000i2@4len'!w{$@i2A2P!s2%A!vL%koS5w!tu,!&{@&EO2S5x!s6$!w:$O2S5y!u0$g01mFS5z!w:,!uB-R!uB0{!y8$rQ4VO2S5|Q!th1!t`%!tZ/niS5}!wf53!vj$}!w'5!s?0!#a5/3!#@x&UO2S5~!sK&m!$5z,4U!#BM&!#BG2!s$,!#FZN3!$0n%2!$0n82!$0na3!$0n72!$0n,6!#aN&!$0n02!$0nI3!$0n;6!#aN;6!#aNF3!$0nX!~3%n!yw%!|W+o!~-9o!~->o!~->o!~->o!~->o!~-;5qQ5sQ5tQ!}R+4!}R061!{h>Q!}?+oQ5xQ!|~&Q!|y%o!|y/5{Q5|Q!ssB}!v853!s?0!|X9o!|X3!|M'30!|MS!vQ-30!x$830!x$=30!x$=30!x$=30!x$=30!x$M5!x$12!x$G30!x$430!x$62!x$D!v823!s?0!x$830!x$<1!x$P!#5MO!$:k%3!$:k83!$:ka3!$:k73!$:k,6!#bO%3!$:k03!$:kI3!$:k;6!#bO;6!#bOF3!$:kX!zg+2!|>93!|>>3!|>>3!|>>3!|>>3!|>M8!|>14!|>H3!|>53!|>64!|>E3!|>;3!|>;3!|><4!|>Q!vO/4!wg>4!wg>4!wg>4!wg>4!wgM9!wg15!wgH4!wg54!wg65!wgE4!wg;4!wg;4!wg<5!wgN!#4}O!$D@%3!$D@83!$D@a3!$D@73!$D@,6!#c$%3!$D@03!$D@I3!$D@;6!#c$;6!#c$F3<!#4}`6!{}>7!{}>7!{}>7!{}>7!{}M<!{}17!{}H7!{}57!{}67!{}E7!{};7!{};7!{}<8!{}O!vM/8!wI>8!wI>8!wI>8!wIM=!wI18!wIH8!wI58!wI68!wIE8!wI;8!wI;8!wI<9!wIL!#4FO!$M6%3!$M683!$M6a3!$M673!$M6,69!#4F%!$M603!$M6I3!$M6;6!&j\;69!#4FF@!#4F`:!{_>;!{_>;!{_>;!{_M@!{_1:!{_H;!{_5;!{_6:!{_E;!{_;;!{_;;!{_<<!{_M!vK/<!w'><!w'><!w'MA!w'1;!w'H<!w'5<!w'6;!w'E<!w';<!w';<!w'<=!w'J!#3bO!$UH%3!$UH83!$UHa3!$UH73!$UH,6<!#3b%!$UH03!$UHI3!$UH;6<!#3b;<!#3bFD!#3b`>!{A>?!{A>?!{AMD!{A1=!{AH?!{A5?!{A6=!{AE?!{A;?!{A;?!{A<@!{AK!vI/@!ve>@!veME!ve1>!veH@!ve5@!ve6>!veE@!ve;@!ve;@!ve<A!veH!~~P!$\v%3!$\v83!$\va3!$\v73!$\v,6?!~~&!$\v03!$\vI3!$\v;6?!~~<?!~~GH!~~aB!z{>C!z{MH!z{1@!z{HC!z{5C!z{6@!z{EC!z{;C!z{;C!z{<D!z{I!vG/D!vGMI!vG1A!vGHD!vG5D!vG6A!vGED!vG;D!vG;D!vG<E!vGF!~BP!$ch%3!$ch83!$cha3!$ch73!$ch,6B!~B&!$ch03!$chI3!$ch;6B!~B<B!~BGL!~BaF!z]ML!z]1C!z]HG!z]5G!z]6C!z]EG!z];G!z];G!z]<H!z]Fp!#5<$Jg020DS6D!#4|&Q1iQ1VQ1NQ4BO1S6EO2S6F!&Gy&!s%/iO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LQ1~O5Q1JQ!t&71;O1S6MO2S6NQ6LQ1s!sR>2Q12Q2!t%$OO1S6PO1S6QO2S6R!sb$iQ1y!%<~4dO1O1S6SO1S6TO2S6U!'uB$6V!$='$6W!tAAkO1S6XO1S6YO2S6ZQ6LQ6U!tuC1vO1S6[O1S6\O1S6]O2S6^Q6LQ24!uYD!+'p$6_O1S6`O2S6a!s_$<!tCD2Q2eO1S6b!sg%cO1S6dO2S6e!v?/!{r,1gO2S6f!v/&g!v/&h!t6:4DO2S6i!uw$f!tZF!%V0$S6jO1S6!ve$lO2S6mQ6L!$l9'!slF1!+-y%!$:O%6nO2S6o!uG-m!u6&p!u6&qO5!sy;6P!sj%rO2S6s!sj$!v&&!&D80!s$'!tl0IQ6FQ!{77IQ!z|:IQ!zY%!yz4IQ!y_:IQ!y<:IQ!xt:IQ!xL%!w}4IQ!wr:IQ!wJ?IQ!v{%!ve1IQ!vME!#;0OO!#;0%L!#;08K!#;0aM!#;07K!#;0,!&-+%3K!#;00K!#;0IN!#;0;!&-+;6!&-+F3Q!#;0W!wo+K!zc;L!zc;L!zc;L!zc;L!zc;L!zc;L!zc;L!zc;L!zc@L!zc8L!zcG!sm/M!v2;M!v2;M!v2;M!v2;M!v2;M!v2;M!v2;M!v2@M!v28M!v2D!}mP!$v5%3!$v583!$v5a3!$v573!$v5,6!&/w%3!$v503!$v5I3!$v5;6!&/w;6!&/wF3U!}maO!zH;P!zH;P!zH;P!zH;P!zH;P!zH;P!zH;P!zH@P!zH8P!zHE!sk/Q!uo;Q!uo;Q!uo;Q!uo;Q!uo;Q!uo;Q!uo@Q!uo8Q!uoB!}7P!${t%3!${t83!${ta3!${t73!${t,6!&2'%3!${t03!${tI3!${t;6!&2';6!&2'F3Y!}7aS!z,;T!z,;T!z,;T!z,;T!z,;T!z,;T!z,@T!z,8T!z,C!si/U!uT;U!uT;U!uT;U!uT;U!uT;U!uT@U!uT8U!uT@!|YP!%$}%3!%$}83!%$}a3!%$}73!%$},6!&4@%3!%$}03!%$}I3!%$};6!&4@;6!&4@F3]!|YaW!yj;X!yj;X!yj;X!yj;X!yj;X!yj@X!yj8X!yjA!sg/Y!u9;Y!u9;Y!u9;Y!u9;Y!u9@Y!u98Y!u9>!{{P!%,P%3!%,P83!%,Pa3!%,P73!%,P,6x!{{&!%,P03!%,PI3!%,P;6x!{{<x!{{Ga!{{a[!yO;\!yO;\!yO;\!yO;\!yO@\!yO8\!yO?!se/]!tv;]!tv;]!tv;]!tv@]!tv8]!tv<!{EP!%1E%3!%1E83!%1Ea3!%1E73!%1E,6y!{E&!%1E03!%1EI3!%1E;6y!{E<y!{EGe!{Ea_!y4;`!y4;`!y4;`!y4@`!y48`!y4=!sc/a!t[;a!t[;a!t[@a!t[8a!t[:!zgP!%4\%3!%4\83!%4\a3!%4\73!%4\,6z!zg&!%4\03!%4\I3!%4\;6z!zg<z!zgGi!zgac!xq;d!xq;d!xq@d!xq8d!xq;!sa/e!t@;e!t@@e!t@8e!t@8!z1P!%7=%3!%7=83!%7=a3!%7=73!%7=,6!&Lg%3!%7=03!%7=I3!%7=;6!&Lg;6!&LgF3m!z1ag!xV;h!xV@h!xV8h!xV9!s_/i!s}@i!s}8i!s}6!ySPo!yS&l!yS9k!ySbm!yS8!'ZU,6!&Jq%3k!yS1k!ySJ!'Z^;6!&Jq;6!&JqF41!ySak!x;@l!x;8l!x;7!s]/m!s]8m!s]4!xpO43!xp%40!xp9o!xpa41!xp8!'Yq,6!&Ha%3o!xp1o!xpI42!xp<!&Ha;6!&HaF45!xpao!ws740!ws4g021L!sD&1!s>+!vo&!&fi&40O1p+02XO7!sr,1Q1sQ6H!vt+40O1!sx&2_S6~!woC!zY%!%kF8Q3e!'EM&g024=S70g024hS71!sA-O!%Ej&1!'F$$O2S72g025@S73g025eS74Q3JQ71Q4IQ2Cg026DS75Q3eQ2?Q5`Q3J!xu%76!'Fe'!ss&!sD&!t%-7O<g026fS78Q4LO1S7!%GE'MO2S7:g027KS7;!$#C'7<!sG&1mO2!s1'!s?$!%Fl&6pO!$x]/S7>Q!%H]$1{O2S7?Q!%HR'1{!uf,!sj$!$=6%S7!,0f&7B!%Gp%!%H@$1{!%H@+!y9$4S7C!sH&7!$IW+!s>$D!tD&4!u`$E!tD,4!w+,42!tz'S7F!s/'G!tA041!tA5H!%IU02O!%IU07I!%=T-Q7;Q!$0:&7!%r?&6UO2S7KQ!vT,V!vT3L!u6&2DO2S7M!u6,2D!u6+2E!u6,N!s/'O!u602D!u65P!u60!sk,!u6'Q!u&$!$/5%7R!tq'fO2!u#-g!u#3SQ7;Q1s!s\&T!xR'sO2S7U!s_,1}!s_3VQ7;!,%q'7W!te'4!t=/2;!s\3Xf4Q5`g028<S7Yg028bS7ZQ!%Nq%O2Q59eS7[O1S7\Q7Nf8Q!s3%]Q5:f;!s3&^Q7Ff>!s3&_Q7A!%BA2g029CS7`!%@>%!%BK&!%@Q?T!}:,ag029aS7b!%J^&!}2,c!%@q%!%@]:Q72f0!%>q&B8__sat15!sC%Bi2C!s8'!%?=$Ci2D!s8'!%E4$Di2E!s8&49!s8$Ei2F!s8'!t9%Fi2G!s8'!t$%Gi2H!s8'!%@/$Hi2I!s8'!%@1$I!st'J!t@'!tv%Ji2K!s8'1!s8$K!tX'L!s>'!%Fh$L!u&'M!s>'!t^%M!uT'N!s>'!tR%Ni2O4cstr!s4$OO4Q70Q7!'Tv,dQ6LO1S7d!|%%!#5G&1N!,,x$7eO2S7fQ73Q!#6=0Q75!#5|377Q7dQ7e!#6,%!sb%gO<Q79Q7:Q7<Q7>Q7?Q7BQ7CQ7DQ7EQ7GQ7HQ!~W3JQ7LQ7MQ7OQ7PQ7QQ7RQ7SQ7TQ7VQ7WQ7XQ!zZ$Q!zS$Q!zL$Q!zE8Q!z@P7cQ!z0+!u5%h!z'Df!z''!wI%!wg%!x,%!s+$E!s+$F!s+$G!s+$H!s+$I!sD-J!s+$K!s\-L!sn-M!t$-N!s+$OO4O@S7ig02:HS7jg02;US7kg02<1S7l!$C{$O2S7mQ3eg02<Qp,1!+QL%!#<N$!#<n,O6S7ng02=jS7o!$D^%2?Q2?O4S7pO4Q7kQ7m!x]+7nQ7pO4S7qO2S7rQ!#=ub!s}&6J!zZ26J!zR426O1S7sO2S7t!zRL6JQ7s!zR'!sb$u!zR~!zR~!u5'v!zRDt!zR~!zR>!x/&6JQ!#3V&7s!|V&w!wu9!wb%7u!#3?%!#34~!#34uvQ7bQ!#3%Ew!#3%~!#3%>Q7jQ7q!}v&6J!}q'O2!#Iw$!#L+%p+044p+046!#L/$!#IM'5Q1iQ5x!$G40^!$G/'7xO2S7yQ6Lg02>JS7zQ1<!#Ky%7!,8X,!}s$PO3S7{O2O2!#Q80!t326k!t%%|O2S7}Q6LQ!s|2h!siD!$I+'!&_|$!t{'~O2S80!sx6!tv$7!,J>%81!t-D4C!sw$82O2S83!sw;1NQ2J!uo'84!u+M2eO1S8!&f+'S86O2S87!t66f!vlEc!si%8O2S89!si6p!tfJ!+e7+S8:O2S8;!ss6[!t^E_!si%<O2S8=!si6x!t^G!&iA&S8>O2S8?!sn5!'&v%!tY@\O1S8@O1S8AO2S8B!sl6:!w|KY!v<,CO2S8D!y+>!$}:$!y+$E!ttEX!s|%FO2S8G!s|>6b!s|+H!s|&!sy;SO1S8IO1S8JO2S8K!s|>85!s|+L!s|%O2!s$7!#[,O;!#[,%8!#[,747!#[,a9!#[,647O!#[,'8M!#[,$47!#[,/47!#[,I:!#[,:8!+f^;8M!#[,F=!#[,_47Q7y!x:39Q!#6r78Q!#6Z4:!#6Z88Q!#634:Q!#5}78Q!#5e4:Q!#5R78Q!#5$4:!#5$88Q!#4h4:!#4h88Q!#4F4:!#4F88Q!#4-4:!#4-88Q!#3i4:!#3i88Q!#3N4:!#3N88Q!#3+4:Q!~q88Q!~Y5:Q!~F58Q!~'5:Q!}pB!t7/9!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,99!y,6;!y,69!y,6;!y,@!#7uO?!#7u%<!#7u8;!#7ua=!#7u7;!#7u,N!#7u%;!#7u0;!#7uI>!#7u;!+o<;8N!#7uFA!#7u`;!}C6=!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C9<!}C6>!}C6<!}C6>!}CA!t5/=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX9=!xX6?!xX6=!xX6?!xX>!#6sOC!#6s%@!#6s8?!#6saA!#6s7?!#6s,O!#6s%?!#6s0?!#6sIB!#6s;O!#6s;O!#6sFE!#6s`?!|n6A!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n9@!|n6B!|n6@!|n6B!|n?!t3/A!x'6C!x'9A!x'6C!x'9A!x'6C!x'9A!x'6C!x'9A!x'6C!x'9A!x'6C!x'9A!x'6C!x'9A!x'6C!x'9A!x'6C!x'6A!x'6C!x'<!#5qOG!#5q%D!#5q8C!#5qaE!#5q7C!#5q,P!#5q%C!#5q0C!#5qIF!#5q;P!#5q;P!#5qFI!#5q`C!|A6E!|A9D!|A6F!|A9D!|A6F!|A9D!|A6F!|A9D!|A6F!|A9D!|A6F!|A9D!|A6F!|A9D!|A6F!|A9D!|A6F!|A6D!|A6F!|A=!t1/E!wV6G!wV9E!wV6G!wV9E!wV6G!wV9E!wV6G!wV9E!wV6G!wV9E!wV6G!wV9E!wV6G!wV9E!wV6G!wV6E!wV6G!wV:!#4oOK!#4o%H!#4o8G!#4oaI!#4o7G!#4o,Q!#4o%G!#4o0G!#4oIJ!#4o;Q!#4o;Q!#4oFM!#4o`G!{l6I!{l9H!{l6J!{l9H!{l6J!{l9H!{l6J!{l9H!{l6J!{l9H!{l6J!{l9H!{l6J!{l9H!{l6J!{l6H!{l6J!{l;!t//I!w%6K!w%9I!w%6K!w%9I!w%6K!w%9I!w%6K!w%9I!w%6K!w%9I!w%6K!w%9I!w%6K!w%6I!w%6K!w%8!#3mO!%@N%4!%@N84!%@Na4!%@N74!%@N,8R!#3m%!%@N04!%@NI4!%@N;8R!#3m;R!#3mF!%@N`4K!{?6M!{?9L!{?6N!{?9L!{?6N!{?9L!{?6N!{?9L!{?6N!{?9L!{?6N!{?9L!{?6N!{?6L!{?6N!{?9!t,/M!vT6O!vT9M!vT6O!vT9M!vT6O!vT9M!vT6O!vT9M!vT6O!vT9M!vT6O!vT6M!vT6O!vT6!~kP!%AL%4!%AL84!%ALa4!%AL74!%AL,8S!~k&!%AL04!%ALI4!%AL;8S!~k<S!~kG!%AL`4O!zj6Q!zj9P!zj6R!zj9P!zj6R!zj9P!zj6R!zj9P!zj6R!zj9P!zj6R!zj6P!zj6R!zj7!t'/Q!v#6S!v#9Q!v#6S!v#9Q!v#6S!v#9Q!v#6S!v#9Q!v#6S!v#6Q!v#6S!v#4!}iP!%A~%4!%A~84!%A~a4!%A~74!%A~,8T!}i&!%A~04!%A~I4!%A~;8T!}i<T!}iG!%A~`4S!z=6U!z=9T!z=6V!z=9T!z=6V!z=9T!z=6V!z=9T!z=6V!z=6T!z=6V!z=5!t%/U!uR6W!uR9U!uR6W!uR9U!uR6W!uR9U!uR6W!uR6U!uR6W!uR2!|gP!%B4%4!%B484!%B4a4!%B474!%B4,8U!|g&!%B404!%B4I4!%B4;8U!|g<U!|gG!%B4`4W!yh6Y!yh9X!yh6Z!yh9X!yh6Z!yh9X!yh6Z!yh6X!yh6Z!yh3!t#/Y!t}6[!t}9Y!t}6[!t}9Y!t}6[!t}6Y!t}6[!t}0!{eP!%Av%4!%Av84!%Ava4!%Av74!%Av,8V!{e&!%Av04!%AvI4!%Av;8V!{e<V!{eG!%Av`4[!y;6]!y;9\!y;6^!y;9\!y;6^!y;6\!y;6^!y;1!s}/]!tP6_!tP9]!tP6_!tP6]!tP6_!tP-!zcP!%A<%4!%A<84!%A<a4!%A<74!%A<,8W!zc&!%A<04!%A<I4!%A<;8W!zc<W!zcG!%A<`4_!xf6a!xf9`!xf6b!xf6`!xf6b!xf/!s{/a!s{6c!s{6a!s{6c!s{+!yaP!%@6%4!%@684!%@6a4!%@674!%@6,8X!ya&!%@604!%@6I4!%@6;8X!ya<X!yaG!%@6`4c!x96e!x96d!x96f!x9+g02?4!vV,!&/2$8Y!vY$g02?VS8ZQ!-/l$!s<%3Q2S!s1&2O2!w;0!+KU+!u{$!s^'!sF+f!t'%[!sm&!yZN!+>\%4!+>\4RQ1=f3!-}>3!&+G'!-}>11Q!-|w+!s$3S8\!$YB%]!-~66!sd%!-}K08^!sX&!#4F1!{8`!+@:'f!&{9%4!+?z04!+?zI4!+?z:f!&{8:f!&{7F5!+?xV1!xz3!%C\'3S8`g02@9S8a!sH0h!w$%bQ3!tl$1?Q5B!-3w$8cO1S8dg02@US8e!{N&jQ1tQ6HO4g02A[S8fQ8cg02B=S8gQ6Hf!ts%3i2P1z!tf$PfgQ2?f0O6Q1KQ8dQ!sq+i!sq'Q!sl$Q!sg$!{X&O3g02C:S8hg02C[S8ig02DiS8j!tV'g02F5S8k!wI$g02G?S8l!uQ$dQ3Jp,1S!s0%Q1V!s9'!$w#$!s='!%7?%Q2fQ3JO1!-|w'8!st$\S8nO3S8og02HiS8pg02J2S8qO4S8rO3S8sg02K<S8tg02LJS8ug02MXS8vg02NfS8w!&<S6!s%^7dO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9Cg02P4S9DQ1rO1O2S9E!%6Y$9FQ1a!t{$eO1Q9DQ2?O1O4S9GQ2dQ!x0$QBS9HQ2]g02RP!sI'!sQ/I!sQ%Q8tQ9CQ1rQ6H!sE/J!sE,8wQ!th%KQ6rQ6LQ9CO4S9L!sg-KQ6lQ6L!sQ$!u6$MO4S9N!sH&9HQ2Zg02SBS9O!tZ7P!sq1Q!sq$vQ8u!s+$wQ!v<%QQ9DQ6T!v$%R!v$&SQ9DQ1aO1S9TO2S9UO4S9V!sv-S!vI:W!tk'I!tK1Y!uX$RO4S9XQ2fQ8iO1O3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`O3S9ag02T4S9b!}},!{f'4DQ1sp+01T!$yj~!$yj2!'P`\!'O?9!$zA?aQ5WQ5S!'O<&9cQ5NO7S9d!'O@'9c!'O@HS9e!u1&1!%<;%f0O2S9ff!xo$g!s:&!s3$h!#7c,!'Nk%S9if0Q4!,H^,+02kO!%4E$!${_~!${_3!%#G~!%#GqaQ7bQ5i!%#GB!%B2%DO2!%#O~!%#O:S9j!vq0!%EJ%NQ6jO1S9kO2S9l!%A|+9!'f~+!+3P$!sH%mO!%B/&9n!s/'o!%B//9k!%B/39p!%B//!sk,!%B/%9q!xO~!xO$fA!%@R$9rQ9n!~6Zk!'Y\+!'Z@E!'dC$\Q10!w#$O3S9s!'[D&!~#BS9t!sc$mQ2>Q5n!vN38S9uf0!}W0FO!%@b$;i2Q!%>X&!%?r$Q!xw-!yy~!yy$Qi2R!tL'!%B0$R!s+$!~%~!~%6!xKB!#7DU5S!x@$!'`j01rO2S9vO3S9w!#7]'x!soA9wQ7bQ5j!'a<,!xv?!#7k'f0!'_|$!tB%yO2S9zQ2CQ9yQ5l!#H7$1128!y'-O1S9{!sr$!#3j~!#3j5|O:Q2FQ8cQ8c!#Jo%!#Gy-k!/QT&2UPS9}Q!#GE$nQ8oQ8pQ8qO4S9~Q9FO2!'bY$!%>e'!#HS&f0O2S:0O!-Z2%g02VZS:1f0O1Q9}Q9~!#@;'2O3S:2O2i2S2bs!vp$SO2eQ!#Hp+Q8rQ9GO4eQ8hQ8iQ8sQ9IQ9`Q76!#Kn%9}!sJ$!sx'S:3Q:3O3eS:4!sn3IO4eS:5!sq-JQ9_g02WWS:6!#@d+!%Y7$?Q2?f0g02XkS:7!zr$?!x]$!#M5$?f0O3!#Kd$!#;M~!#;Mrg02YIS:8Q7a!#;RB!u_'Q2?O3!#;U~!#;U:g02Z0S:9!#;#+3BQ1gQ4IQ6HO1S::O2S:;O2S:<O2g02ZPS:=Q2?Q:<Q70!#B<'Q2?O2S:>!#;r%:<O2S:?!#_V$!s<+!t//3DO2S:@O2S:AO2S:B!t+$[3S:CQ:>Q:?!s+$Bg02[\S:D!s4$>Q5`p-0Q:>O2O3Q73Q!%I5%CQ3Jf!#<U$3!s4%!{{%\BS:EQ2Cf1f0O2O1i2T1y!sM$T!sS%S:F!u3%Q76Q:<Q:Ag02\`S:G!t%&!s%/1z!t5/!s19!sJ$Q3J!%HP$g02]FS:H!t_+]iS:IQ1z!t_&4O2i2U1m!sc$Ui2V1n!s1$VS:JQ1OQ1O!%_s&OO2S:KQ:;Q:@Q!tl83B!tlE!sJ$!tl+Q!tg'Q:IQ3B!tb,!t]%!tX'LQ1gQ1g!tX'gO2S:MQ::Q3Dg02^MS:N!%Fj%!s%%4IQ4I!tO:74!sm&4If0O!#Xb&3S:OQ6HQ3D!sD&!y3%PO<S:QOBOBS:RO<O6!~cZ!#Ci$!z&%S!#Ca+:@O2Q:B!#CE%:T!s/'U!#CN/:@!#CN3:V!#CN/:A!#CN1:W!#3~Ff7!#Bj$:XQ:TQ7^Q5:Q7_Q7FQ9r!#43G!#Mw[!#4E,!#IFE!#CH,1:O1O3S:Y!#=PC!~U61rO2S:ZO2!#In1!#By4!#4m$!#Byw!s+$!#Bm%O4O3O6O8!#=?E!#<B&CO2S:[!uA$O1!#^R$:0O3Q:!#`t&!#<I6J!#<I0LQ9^Q!#;Q,!%nV0!s/+fiQ!#;X$!s@+!#;^'!sI+!#;d'S:\!#E3~!#E3R!#DtA:8!#U:+!#IyA:]!um+f0!uf%1!s>$^Q!#C_~!#C_;:_Q:9!ws-!#;x1LO1S:`O2S:aO2S:bO2S:cQ:=!sX,:b!#;|%4@Q2!'-m,!sR%dO2S:e!sE6!t7/!#7$$fO2S:!s0$hO2S:iQ:CQ4@Q:d!s+$hQ:DQ4@Q4@!#;y%4@!#;yA:F!zB5!#8A&!#Gt&2Q:bQ:gQ!#;d^!#:w':KQ:aQ:f!#:l_!#:;':MQ:`!s/$!#:'L:O!}0$gQ:MO<!#9]$jO<O6S:k!|\f!#9l%!wn$!#VO,:f!#VO':!%p&'S:m!s/'n!#9t0f!#9t4o!#9t0g!#9t2p!~#9:mQ:X!~,$!#9a3!#`on9c!#UnR1_!#9L$q!#PN&:r!+1A-!t5ZS!#:[0<O3S:!#Vx'7S:t!#V}C:u!{=$JQ9fQ!+1k%2O2S:v!#FT$9hQ2Cf!}Q'6MO2S:wO!sH$x!#WM/:y!#WM1n!#WM&!s+$!#;F~!#;FrKO2S:zQ6!#;F%L!#;F&!#:6$!#Q6%:[O3!#;U=L!#;U0NQ9]!#;U/!&15-!s-'fn!#;S$!#rz'!#8c&!sG+!#;Q,{!#;Q~!#;Q3:]Q:^f0!&37'!%u$$!#:4~!#:45|Q:9!v:+!#9A$}Q:=!s9-!#9l&gQ2C!sP2~O2S;!sD7gO2S;1O2S;2Q:CQ4gQ:~Q4gQ;1Q:DQ4gQ4g!#9T&g!#9TC!xA3!#9R$!vU+!#9Q'!#7$$;3!x3f:lQ:nQ:oQ!#5i~!#5if!#_?$!+@z$hO2!#5^&;4!#5^,!#4_E;5!#4_-f0!ss$S;6O2Q!#4A1;7!zp,p+02g!#4@~!#4@x:zQ6l!#45>!#4a%MO2!#4=?N!#4=0PQ9\Q!#]m4P!sL1VQ9[!#4c/!&o2%Q6Wp+01G!#I1%6W!#4W'Q6W!#]c,!#B6$6WO2Q:9Q6W!}@$Q:=!s1%g02_2S;8Q6U!#Cs$;9!,TT%3JQ1g!$+V$;:O1S;;!t+'UQ1i!#DN&y!s_,<!t0&!s6'=!$-&+S;>g02_SS;?!sF,@!#Nq&!s4$A!#Z}+;=!#@E$;=!sB$!#@G';Bg02`:S;C!sk,DQ2C!tv&2S;E!sk$!s7$!sk%>Q;=!$+m%!sk'Fg02`aS;G!sk,HQ;:!uS&;<!ui$!sS'Ig02aGS;J!sS,K!sS-=Q6!'Ar'S;LQ;<!s=&3Jf5Q5`Q7YQ!&1w%!u?$Q;AeS;MO1S;N!|K'Cf0!sD&S;O!#]}/1if!#ej$S;PO2S;Q!v3$P!#6I$;R!#>Y$!s<,!tl$SO2Q:CQ;QQ;R!s+$SQ:D!s/$Q!#6>%;Q!#HlD;PQ;!yP';P!#6/1!#6+&!#5r:!#5l8!+L#+!s%22dQ5Ag02amS;Tg02bYS;U!#]X$cBS;VQ3JQ8yO2S;WQ!s?$Q!s:&xO2S;X!s:07dO2S;Y!s:03iO2S;Zg02ck!s}%d!#md$gO2!sI'eO2S;[O3S;\O3S;]!$1m$g02e=S;^O2S;_!tv%Q;T!tS1zO2S;`Q!u$'eiS;a!s1%fR!uT$!$8M&S;bQ;XO3S;c!sh06LO2S;d!s:1IO2S;e!s:1GO2S;fQ!tp%!01Z'Q!tm%h!tm4!tb&Q!t=3JO2S;i!sm$!sf-j!sf'!u^5!w<+!w1+!t{+!tp2HO2S;k!t%+!t,+!sy'!t3+h!t3F!w_%!&Dq&S;l!up&m!s}-!#;{$!t<,!tB&!&;-+g3S;n!su$!s+4!+bd$5O2S;of6!#^0&O4!s22!sS/3O2S;p!sG/O4f1!s|6!~&$q!sp>4O2S;r!s;26O2S;s!s\/S;tO4O4O4!$/#}!zd%!w%$u!#>K'v!saA;u!&/_+!#5k$w!#`4+!#Mc'!ty:!s=8g02gQS;x!u=U;wQ!#od-O6S;y!#~tI!#yT$!+f0$uO2S;z!uJ&6TO2S;{O3S;|Q:8!sP%g02h5S;}!tC&5SO3Q;uO3S;~!$#K'S<0!uvDK!uZU!tx%;zQ5UO3S<1!x#,19O2S<2!#e:G!sl%<2Q5iO3S<3Q5WQ;z!x#M!u/[g02hXS<4!w4-XO2S<5!s4'cO2S<6O3S<7Q<6O!tg1!t/A!v&%<7!u<M!st@3!+`80<8!sua1!su29!su`!|~&UO2S<:Q7bQ<6!t$+;!t$DL!t?[5hO2S<<!w-0!unB5!un0!w[F!#4m[!{a+S<=!+p&:8O6S<>!tT~!zk,S<?!tT;9O6S<@!#\[D!#7ZF!$/='XO3S<A!tK+B!w^BAQ7bQ!#]0,O8!s$5!#O^@i2W4__x!#LQ$Wi2X4__x!#K0$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[!s+$!+iG3!s%2!$AB'5O2S<CQ2Cf5!#Gm':g02i;S<D!#HJ%<E!#Ky&if5!#7f$<F!#Km'f2O2S<Gf7!#KX+Q5cQ!+e]$5!+r/$<Hf6O!+j>&6!']g$<If!$g#$!sS'Q1Sf5f4O2S<Jf4O2!sY1!sm$KQ<J!sZ$!s=%8!sp$!+of$!s8+6!s8+CQ1Uf7!#I@$!+k2%Sf9f8!sh&f9!sN$!sF+2?f<O2S<Lf>!s:%<Lf@!sD-Q1if:!#JQ$<M!t-%<MQ!#aa$!#TC'!s+Y!$EE&W!s+$X!s+$Y!s+$Z!s+$[!$Ec$!s+$:f0Q48Q4Ff!+6#+!&LP-Kf<f:fAfxfyp+02Bp+02Cp+02ap+02bp+02jp+03>O!#Tm$!#V%$!#UcROO4i2\2H!#xO$\!s+$0i2]1q!s1$]i2^2H!$GL$^i2_2H!#W>$_i2`2H!#_A$`!sa%i2a1!t@%a!#V3PQ!#V3EU!#V3AV!#Ue0WQ9ZQ!$N2+p,1SQ46Q6Up+01h!#bm~!#bm39eQ!$KA$8!xK$+03?!$K<~!$K<~!$K<~!$K<3U!#<4'!$K<@6!$K<~!$K<<!vn09lQ9oQ9pQ!$Ig~!$Ig$Q!$I`^^!#IjIVQ5WQ!$IMK!sY$eQ2>Q5f!$IJ3f0!{]&2G!#cYA!ws}!#cY/!$I&~!$I&~!$I&8;{O3S<N!#@k'O!#@kAN!|j$V!#EK+!$HwP!#>r$PO2S<QQ2CQ<PQ5d!$Hw-p,1S!#q$~!#q$:!$HlG!#9C&S!$HT6!$2UDW!$Gx3YQ!$G?/!$aW'!#hX/!'O1%!#9s%C!#hX&UQ!#hX+U!$G=~!$G==!$2T]<NQ:8Q!z8+!y^F!ua$<PQ<P!$2S&!yE~!yEBS<R!#kL%!#lV'U!#w:+7KQ2C!sC'S<!yE$!s</gO2S<T!#gj$7KQ<S!s+$TQ:DQ7KQ7K!#gj%7K!#gjD!y-$!#n<&UO2S<U!#gm7!#vs~!#vs~!#vsNVQ5WQ!$,K+<VO7S<W!#Oqe!#5v,X!#5vF!#Oc/!#5xG!$,g%d!$,g$<YO2S<Z!#K7/1!#6:%[O2S<\Q2CQ<[!#K:2!#;u-3B!#xP~!#xP|Y!#ICER!#ICAXO4eg02iXS<]!#6Z$O2O6!s$5g02j9S<^!sc/!$q|%GQ9aO3O4S<_eQ<_g02kFS<`!st$!t;'kQ9~O3!sX'X!$r_2!$rq+!$sF&!$tG'!$ty+!$uL&!$uw'!se,G!#8\&O3O3S<a!#kH2S<bf0O4Q!u6+kQ9~Q<bO4S<ceQ<cg02lZS<dQ!%$/$!%-Y$oQ1QO2S<e!0xI3!sD&!yw$fQ1bO3S<g!sG6fO2S<h!0n/-<i!sM6hO2S<j!0n2$<k!sG6pO2S<l!0n5$<m!sG6xO2S<n!0n8$<o!sG523O2S<p!0n;$<q!sG6:O2S<r!0nA$<sQ5=O2S<tO2S<uO2S<vO2S<wO2S<!t9$y!%4g%Q<dQ<gQ<yp+04_!s4$iQ<!%Mr%<dQ<kQ<wp+04W!s4$mQ<vp+04S!s4$oQ<up+04O!s4$qQ<tp+04K!s4$sQ5=p!%v3$P!#n1$!s$,!u4,<eQ1RQ!$a:'o!$a:-<zQ9KO2O1!x%/<f!sW&<zQ9T!sD4h!sD-Q!sD4j!sD,8vQ!${[$1lO1O2S<{!sT4l!sr-E!sD4n!sr1F!t\$S<|!sO4p!tC7g!tC%}!sT4r!sT08uQ<}!'7h$!t,%~!sW&5=O!%051S=0eQ=0eg02m5S=1Q<z!y/&dQ7l!#jS$nCS=!sQ$3Q!&~;$=2Q1OQ9KO4Q2dQ!s=0ZQ9T!s=6eQ9Q!s=6gQ<{!s=6oQ9E!s=6wQ<|!s=522Q<}!s=69Q<~O4Q2fQ=3!#wB4S=4O3S=5eQ=5Q<dQ1JQ44Q2Cp!-X76!s%~!s%Q!,RjHS=6!sKE!s$AS=7O1S=8O2S=9O2S=:!z'$!#<['VO2S=;Q2CQ1VQ!sM%<O2S==!sM&!$;[07sO2S=>O2S=!-XT&!$Ni1!si%@O2S=A!#42$=BO2S=CO2Q<dQ44Q=9!#\A~!#\AEB!#\A~!#\A~!#\AJ!%-4sNQ<VO7S=D!#XaIS!#}c+!x~%E!#E&&=F!%-?I=G!%-?'f1Q<YO2S=H!$K9$!sy%I!#gn39S=Jf0!,[a%!xW~!xWAO4Q<dQ==Q=C!s/$;Q=<!xk~!xk7!#og5!$/D2k!s/'fQ;[O!$-~4S=K!yN+!$,d-!#b{%f4!s<'pf4!$,4,=L!$->3;q!sH/!s_+!so-rO4S=MO4O4S=N!zaC!#z6x!#z'%!$#7$SQ<6O3!#TZ'!#v{86O6S=OO7S=P!#xT|!$$\%]!$G;+=Q!t_;7O6S=RO7S=S!#{c}5!v5'<>O7S=T!~oI!sc&!v}+:O3S=!#i&&!#xuH!s+$W!s+$X!s+$Y!#3/$!s+$:i2b4__p!#[]$bS=V!{l:CQ1Uf1O2S=WQ!#uv-1f2O2S=XO2f5O2S=YQ1JQ<Cf7O2S=Z!s3&9O2S=[!#<#&Sf4!$%p$=\!#u`?!#u<<!#u0%!s+$bS=]!#u9&Q4m!#u:1!-r_%p+02ep+02fp+02n!#59$!#53$!#:j~!#:j~!#:j~!#:j:!#gYE!#YO'O7S=!#lwI=UQ7bQ!#;1'!#;-J_!#;--!$Qn$!#IF%`!zn$Sf1!y~&aQ=8!#XO0!#;=&bf0Q40!y:'3F!#;>~!#;>A?Q=BQ<dQ4gQ=>!#Co~!#Co<i!$U20!#Cs~!#Cs~!#Cs~!#Cs@!$Yp/!#CpE!'K''!{ZKc!{Z/;6O2!#C_$7s!{E9df0Q4g!xD~!xDI!{H&AQ5=!{H$@Q=@!{H~!{H>!%Mo0n!{I~!{I~!{I~!{IE:rO7S=e!{L+!#K^Lf!zz/:vO2S=gQ!#KT8hf0!,z<-!wr~!wrAO4!#_j,!#UU-g02oQS=i!#_d$50!#_d-=jQ9?O2S=!%O%%=kQ=8!$8G&!#V>'=iQ=jQ9@O2S=!$95%=l!sO>AO2S=m!sO&m!~P$!sO9BO2S=n!sO&n!sx'!#^5+S=oeQ=oeg030[S=pQ=j!#^$%74Q3JO2S=qQ7o!${T%9?Q=8O4S=rQ2dQ!s@0@!s@&s!s@4AQ7sO4S=t!s@4B!sZ&uQ2fQ=qO1S=v!#\~+wO2S=xeQ=xQ1PQ5=eQ5=eS=yg031jS=z!w4&1!w4-Q=!y_${eQ={Q<dg0339S=|!#ib%o!sX&2!wf0}Q7og034GS=~Q2Rg035SS>0Q!%c#$1!1pu$!1u]$>1O3S>2Q2]O4S>3O4S>!xv$!t0-!su$Q!sp$Q>0!%bu%1NQ6OO1S>5O3S>6!sf&7O4S>8!sfBKQ6QQ8JO3S>9!s^&:O4S>;!s^BSQ1aQ!t~%<!s^&=O4S>>!s^BQQ6TQ6YO3S>?!s^&@O4S>A!s^??Q2ZO4S>BO4S>C!#]E$>DO2S>EO2S>FO2S>G!#]O$!#Il%~O2S>H!$An$Q1}Q>1O2Q:wO2S>I!#5if!#5c$!#5o$!#U<D!#LH,!#5r1!$\R:;pf3!#T<,!s2;1!#TT13!#T{+!sM-!$[NGF!#PzZ!$Us'9vO3S>J!#Q0&!$Qg^!t$&!%&]-!1y2&O3S>K!t239cO8S>LO8!#SYY!$Oi<5O6!$Of[<?Q=O!sd-<B!#SHW!#SB%S>M!yd4!$l[,rO2!'xq,f2O2S>!'{L&>O!s/%!#7d'f3O2S>Pf4O2S>QQ1JQ>P!$KX&!sx%3!-7t%!#S2K!#S+%S>R!#R~'!#R{-Q1}f7p+030p+03DO!%]G$!#AA~!#AA4;8Q1s!$bU$>SQ!$tD'1s!$tD/!sI+T!$tD$!s6+U!$tD,>VQ;?!sA,WQ!$t4->U!#;V$>U!$t40>XQ;C!s[,YQ!$s|-!s[%>Q>U!$s|0>ZQ;G!s[,[!$sJ+>T!$sw->\Q;J!sN,]!sN-UQ1s!sN,^Q>T!s=&3J!v2$m!sZ&_!v2-m!v21!sI'`!v2&!s6'a!v2/b!v2$!sA'c!v21a!v2&a!v22d!v2$!s['e!v21a!v2&a!v22f!v2$!s['g!ub-`!v20h!v2$!sN'i!sN-aQ1!1pl'S>jQ>`!s=&!v2%6f!sZ&k!v2,6f!$z\0!sI'l!$z\%!s6'm!v2/nQ;?!sA,o!v21!#B?%>m!v22pQ;C!s[,q!v21!+31%>m!v22rQ;G!s[,s!ub-l!v20tQ;J!sN,u!sN-mQ6f!sN,vQ>l!s=&!v2%24!sZ&w!v2,24!v20!sI+x!v2%!s6+y!v2/zQ;?!sA,{!v21y!v2&y!v22|Q;C!s[,}!v21y!v2&y!v22~Q;G!s[+?0!ub-x!v2/?1Q;J!sN,2!sN-yQ24!sN,3Q>x!s=&3JQ;9Q;>Q;@Q;BQ;DQ;FQ;HQ;IQ;KQ!$}h0Q;NQ;Of=Q;MO1S?4!#7-+8O2S?5Q2Cf8!uf&S?6fE!sO&7!sO,@O2S?8Q2Cf@!sO+9fM!sO&:!sO,H!#TT$H!sL+;fU!sL&<!sL,P!sL%P!sL+=!$}2A!%Cn$6MO2S?>!%Cn+6!$[r%2?Q:w!w>+??!s/'@!%Cn/6M!%Cn3?A!%Cn0w!#VY/4S?B!#BW-!#p=K!}~%bQ;fO3S?CQ!$}/$!#pK1!#Bd==L!#ot1!#BR<4!#pO-!s1&r!sX/!s$%S?!#ReZ;vQ=OO7S?E!#?nC!s=9!$u,J>JQ:8Q!$tC-?F!tAC!$oOD!$nz-!#]:?!%q%0>1O2!$r/$!$?`'S?GO8O8S?H!#nF]!yX2>QQ!$g$-4Q1rO2Q1iQ<Gf5O2S?I!~\'Q!$e[$4!$em34!$em-!s8&!#K6'!{3+!{u$J!s5/!#B#9!#n3%f0Q2Cf[!#4A%Kf[!#B,/f\f:fap+02gp+02hO9S?!#A5$!#B1$!$cxS!s+$\i2c2H!vl%ci2d3H1!$\4$di2e3H1!s@%ei2f3H2!s@%fi2g2r!#X{$gi2h2q!s2%hi2i3H2!s3%ii2j3H2!$CB$ji2k3H2!$LO$k!sk'l3H1!%y=$li2m2r!sR%mi2n2q!s2%ni2o3H1!#Dg$oi2p3H1!+:o$pi2q3H1!xn%q!tr'r3H1!+=e$ri2s2r!t?%si2t2q!s2%ti2u3H1!tr%ui2v3H1!t:%vi2w3H1!sM%w!s+$di2x2H!tq%xi2y2r!uw%yi2z2q!s2%zi2{2H!tp%{i2|2H!to%|i2}2H!tn%}!s+$ci2~2H!tm%~!s+$!sh%]!s+$^!s+$_!s+$!$go%!s+$aO!#91+!$Ti%=}Q9FO2S?M!-Yu&!#RR$?M!zB,O2eg036_S?NQ=}Q>2O2eQ2Rp-0g037jS?O!#So&3O3S?Pg038GS?Q!#T;,g039QS?R!sO0SO4Q!sy%?SO!-AJ-101eQ>4eQ<dQ>8Q>GQ<dQ7U!ti&!$3J'>5!#TC&?!&7T~!&7Tl!&6`,!#QuE!%~i'!#c9I?U!tg&!&6v&!$M9$!#O@$!#3939S?V!#h2330!#h2~!#h2q?>Q?@Q?AQ!#=z0!x6<:XQ??!$T>4!x<\!#g},!#:7O5!#:73!xOKW!tz&=g!#8w%!{j-!xO7X!#hg333!xO0!$R`~!$R`A!#476CO2S?Y!#W2&!#47%Y!uZ,O2e!#37%>6!#42'Q!#4,+7O3S?ZQ!#4$/Q!#3{+!sE$[!#3{+[!#3{58!#3{$;Q>F!#aE+6R!t]+1VQ8JO2S?\!#4$%]!$7[~!$7[H!$7&,!$5of!$4XD!$3AD!$2PP!|0%=U!%:c&QO2O3S?^!$2Xm!s+$bS?_!va:WQ=YQ=ZQ!$1o+iQ=\!tY$S?`!#]^9!#BcC!#]j$!s+$bS?a!$1pG!#Bo$!#^%,!$1p~!$1pp!#78~!#78G^!#78N!z-+8J!z-%b!#7;W!$$s&=`!#3%%=a!#3%%d!#7?;e!$1?0K!#7;~!#7;bKO2S?f!}K%!#7;'f!uY$!#7;29!#7;6:O3!#78;:O3S?g!#78+g!#785;!#78$>Q>E!#78,W!tZ+6V!#F$+!#D4~!#D49!#qK;!#U6&!s632!#UF+2!#pr~!#pr-;|!#oX2!#oS^?Q5Z!#nU3!#7CK!#SI,<\Q!#mq->Nf3O2Q;Q!#6_?9!$TS'Q6Vf:!#5z$!tA%!#l}~!#l}5!#`MK>_Q>bQ>cQ>dQ>eQ>fQ>gQ>hQ>iQ!#ga1>kQ>nQ>oQ>pQ>qQ>rQ>sQ>tQ>uQ!#e#1>wQ>zQ>{Q>|Q>}Q>~Q?0Q?1Q?2Q!#bE1>SQ>VQ>WQ>XQ>YQ>ZQ>[Q>\Q>]Q!#l;2NQ;OQ?4Q?6Q?7Q?9Q?:Q?;Q?<Q!#`oC!#8J9!#_XJ?CQ!%Xo7!|c+!#^=D!#]vD!%RB,!#[J}3Q6TO2Q!#[@,!#ZVNQ!#Y~f!s+$c!s+$d!s+$e!s+$!/9U$g!s+$!/4t$i!s+$j!s+$k!sJ-l!s+$m!s+$n!s+$o!s+$!/:,$q!sz-!+lt$s!s+$!/:<$u!s+$v!s+$!#XJ%!s+$x!s+$y!s+$z!s+$!&3b$|!s+$!#W~%!s+$!#WxcSO2S?h!#Wx1h!#Wx/!#:R&<!#:R6=!#:R==O3S?i!#:R+i!#:R5>!#:R$AQ>DQ<dQ7K!tR%!#4c$Y!#W\'j!#W\~!#W\v<X!#ALJk!#W2+<\!#A96l!$eB/D!#Vv~!#Vv:S?m!#Fg~!#Fg~D!#VyW6YO2S?n!#j53o!xDI!#Fg&H!#V|'!{2-p!xS5!$e;/GO3S?!#3?$!#Fe~!#Fe[QO2S?r!%,#$?s!#3<+r!u[,O2S?t!#3?'?!#3?6@!#3?=@O3S?u!#3?+u!#3?5A!#3?$C!$JZ%!%58$?j!%S/'!$:[$2S?vQ1K!$=d$9nS?w!t@+1RQ6UO1S?x!&G_$2ZO3S?y!#GA[!{Pj!{MY!%3oD<XQ?o!%2pH!%2Z$<\Q?p!#NS0!%2=+!%G4B!z_~!z_/Q<dQ?vQ?y!$PD~!$PD3!we3!#Ka%!wj,!#3o>;{Q5WQ?n!#K,&!wT:Q?v!%O~~!%O~:g03:n!|1+6UQ6HQ!#8J~!#8J~!#8JQ<N!#8J%3DO2S?zO3S?{!#X6W|!#8M1Q<[!s{$!#X3;}Q!#8>~!#8>LQ70g03<CS?~!',;'6H!#80%!1az&DO2S@0!,#7+?~Q4IQ2>g03<]!s]+1!,+0,HQ3DQ:P!,'}~!,'}u5WQ?z!}\C@0!}\~!}\<S@1O4Q1=!#;1&U!'D,$f0O2S@2!$2F$@2Q1iQ6UQ::O2S@3O2!,L}$mf1g03!%,C$!sb/1O2S@4O2S@5!se$4Q@3O2S@6!#<@$!s<+!s{%3DO!$V3$@7Q:CQ@5Q@6!sJ4!&RC,DO1S@8O2S@9O2Q:EQ@5O1!%Jz@@4Q@!&et&@4O2Q@3Q@9!&UB9i!&TLD!sJ$!~M$!sy$!&h:-1i!&h:8!%LN%<UQ::Q@8Q:QOBO<O6f0O4Q@7!{5~!{553!#_#=;qf!{F+O4S@:!$`UZ!{y?<N!$|/,!3Rb%2S@;!|1+!sc?@;Q7bQ?{!#6H&!%uy`!$sY$!tIP!%[{,!#WsH!yp'!|4$<Pf!,MT$f1Q1iQ<P!#5]%<O!%qn'!${8$Q2Cf2Q5f!$#/7Wf0!|{&EO2p,1SfC!#O3~!#O3:i303Hx0pB2130O2i312HxpB013!/j6$3O8!$c]&?t!s+$!#Gi%Q!#Gd0?sO1g03=fQ1SQ6YQ6!%D'$!#Gp$!#V8%!#IW/>?O4!#J#4B!#J#=BO3S@=!#J#'@=!#J#5Ce!%FN1g03>FS@>!sy/!$cO$!s|$O2S@?Q>3Q2dQ@?Q>7!s/':!s/'=!s/'@!s/'BQ2fQ@?O1S@@!%@y/@AO4S@BeQ@BQ8hQ7l!t5$2Q3JO2S@CQ74O2S@DQ@DQ7lQ!s7$p-0f0!sM+p-0f1g03?US@E!'Ry%7oQ1=Q74!%a,+!$c4$8!$c4,f1O2!&y:$f!&w]$321si331kn200112T000121132133i341a!s?%34!s?&2T12V!xe$4S@FQ7o!tm%Q7o!th%!$c}$O4!%bC+S@G!v/$D!sS7CQ1rO4Q6HO4S@H!sN=KQ6!sN$LO4S@I!sN@l!sN+J!sN@Q!sN+K!sN=S!uC4L!s{@Y!s{+M!sN=QQ6T!uk+N!y;$DO1S@OO3S@PO3S@QO3S@RO3S@SO3S@TO3S@UO3S@Vg03@`S@W!xc&!-\{%!&ii'|O2S@X!%}~$@Y!sE$S!sH$SQ4E!#B=&O2S@Z!sR&[Q@XO2!s@/\Q1!#CN+4I!ur+1S@]g03B1S@^!#<O&]O2S@_!#C#~!#C#v!,VLD!#F8,!v8+!#C9~!#C9<`Q;8!xN3a!&SN,|!&SN$@bO1S@c!s<'!sV+!$Tj$|!xS%!&rR/!sp$d!$Te,@eQ;?!sG3fQ7@!#Zl+@!,IX%@d!sE$!$Ov'@gQ;C!sa3hQ2C!tn&2S@iQ!$T|%|!sl&>Q@d!$T|0@jQ;G!sl3kQ@b!uL&@X!$U&-@lQ;J!sT3m!sT-d!sC+!sZ,nQ@X!sC&3J!$af&!s`$oQ!v\,!$af'|Q1}O!$a['!sN$p!vP/q!$a[&!sA$r!vJ1p!vJ&p!vJ2s!$a[&!s[$tQ!v90p!v9&p!v92u!$a[&!s[$v!u],1}!v30w!$a[&!sN$x!v,-p!$a[-@yQ1}!s=&!v#%!~o+z!v#,@Z!yW-[!v#%!sN+{!v#/|Q;?!sA,}!v#1!,i-%@{!v#2~Q;C!s[+A0!v#1{!v#&{!v#1A1Q;G!s[,2!uW-[!v#/A3Q;J!sN,4!sN-{Q@Z!sN,5Q@[!s=&!&YP4!t}$Q7@eSA6O1SA7Q!&YP-!sD$SA8f=Q!sE%9Q1JQ!$[4'!sE&:fE!sE&;!sE$!$[&&!sE&!#R<'!#65F!#xE/!#u|2!s%+!%JB>!s/%Z!$Y=3lO3!&Sd,!&Sb/!&W=06KO2SA=!s:'i!s/'e!#y^,\O3SA>!sq0!#ye&O3SA?!$Z67!$'E3!$Y`&7Q;sO4f7!$'R-f!$Zr6!sh'7Q;oO4SA@!sZ/!$v9+!sR2!&S$$7O2SAA!t51SABO!&S$\<@!#KTARQ3JQ85O2SACQ7bQ!$uL'SADO7SA!$[T[!&RIU>K!&RI2AF!#^DH!%J'%!&RO,2JO2SAGQ5iO3Q7cO3!&RF'Q!&RA$>K!#Ov&!$xB%2SAHO3QACO3SAI!#^u'SAJ!$/hY!$@aF!tP$6bO2SAK!#OxGAK!wl0O7SAL!wiZ!v{K!vT%AGQ9v!ve8@;O3QAKO3SAM!vU-N!vU~!vU$3;O2SAO!zn+P!$|L::O6SAQO7SAR!vI~!vC&!y}6SO3QAOO3SAS!v>-T!#VE_<A!$G9+@;!&M@$AU!yYH!x>&U!{}%!%&:+A!s/'!|[$AH!u/%7cO3!%Wf'O7SAVO!&MdK!#W4$!s+$!$0%-Z!s+$[i354__x!sR$3!&M^$!&MJB!%;p$7Q2Cf6!#:['WQ@bQ!&M@'AX!#?z&SQ!&Ll$D!#Jx-!#?2'f4O2SAYf8O2SA!#<y'!#>o'!#72$[Q2Cf7!#=U%\O2SA]Q!t/,if7!$fG'!sz%5O2SA^f9O2SA_!sz/?5f<O2!sb+f9!sZ,6O2SA`f:!&Nz,!tS%1if6!#MZ$Aa!t;&!s3$b!#zU'Ab!uO1!sN$Q1Sf8f6!uk/!s$%!t'%!vE'c!s5/!s+2!$4#<!&Lz,35!#lq$!s+$:!$go$K!vI&!$B_%f=O2SAef=fDfK!#G/'f>fEfLf<fCf;fJf:fQO?!yL$!$4{p!$3s~!$3s@:Q!#X]C3!%<k-Af!'\M8O2SAgeQ!s&'8hQ@DQ@FQ@HQ@UQ!#T++!#KD&4D!'Zj%::g03CS!#gT&:O2SAhQ@1!#fs~!#fs6!#uM>!#5J8!'c5B!#4P$9wQ?z!#4j%!'c@Q9z!|J&9y!#u-$!'c4-!'FF~!'FF;O:SAi!yH?AfQ9CO2!'LX-O2SAjeQ!s&'!y0,IQ@T!y0,!0zL$!'LD%:`g03E4SAk!y-'`O2SAl!#Y-~!#Y-v!&qB'!#Y-Gg!#Y%~!#Y%=Am!$Pt~!$PtL!#p^\!0NtA<:!#o-/O7SAn!#@``!%l?&@;O3SAoQ!$a%5rO2O3SAp!#@vNpQ;wO3SAq!sw,Ao!t3&rO!#pgP!#@3$SAs!w7,!0PV&!%ly$O2SAt!#=V%=XQ!$[-$6rO2SAu!#=M+u!$|^$Av!sG$Xf!s]$!&?73!#<q,9SAxf0!#Wq%1UO2SAy!$aE/kO4SA!#:`$!#4k~!#4k5!#4hBKO2SA{!'E}-O2SA|eQ!s&'!#4k+JQ@S!#4k4m!#4k$QAkQAlQ!|f~!|fr!{ub!{g9l!{g%}!{gO}!{g&~Q5WQ!{Y[B!#H`,!{H6lO2SB!1aC+B!/M6%B2Q!{>BB3Q!zv~!zvWA{!'@[-O2SB4eQ!s&'!zk,KQ@R!zk5R!zk~!zk~!zki!$qA'!zUG?^!zU%B5!zU^!zR@QO2SB!&to'QB6!zR&7!zRB!zO~!zO\Q!zO08eQ!s&'!zO,LQ@QQ!#w90!%R1$|O2SB9Q1a!#P3$!#w1+7!#vo,B:!sO&;QB9!#S7/6W!#w-'@]g03FUQ@_Q@`Q;8!t-+!#kt'!s8%!#ku&!sp$:9!tU-<!#RD,;?!sf,!#kq-B<!#kq$B<!#kq/Q;C!t>-!#kl,!sV%>QB<!#kl/Q;G!sV-!#k?&B9!#kg,Q;J!sI7<p,1S!sJ+B9!s;%Q3!%N2$U!uh1Q!'Ie+|Q6VO!'IZ'!uf$=!uf0!sc+!ue0!'ID%B=!ue3!t:,!ud/!'I-%B=!ud3!sU,!u@'6V!uc1!sH5B!'Hp-Q6V!s:&!ua%!y&&!ua,B:!xJ-;!ua%!yO+>!ua1!sc'!ua0>!ua&>!ua4!t:+!ua/>!ua&>!ua4!sU+!u?+;!ua2!sH5>QB:!xD,;!s:&3JQA7QA8QA9QA:QA;Q!#otv!#n,O!#mY,!#n2BA@f7Q;rO4f3Q!#m?H!#l@[!#kR]eO2SB?Q5U!#kR,!#k%,!t_C!#iX~!#iX,B?Q;{!tk&M!tkM!#gz~!te&:8Q!#ga,!s]+!#ealp!#eYOAW!#d3,SQ<H!#8|,!#dy,!#dZ36TO2Q!#dF,!#bbuAdQ!#bN&p,1S!#bI~!#bI~!#bIhAf!&v/8O2SB@eQ!s&'!#?%+MQ@P!#FR4Z!#N?~!#N?~!#N?o?nO3SBA!#F`MBA!#F`%B!#F`zYO2SBC!#F`+C!#F`%D!#F`~!#F`yY!#F`/EeQ!s&'!z],NQ@O!z]+p!'8#'!#ih'H7Q!#i]~!#i]m!''sB!$_c$!$Nv'SBF!#iUI<QQ2>Q@<Q5dO2SBG!#iP&!''e~!''eC!#4QAQO2!$MV%!#iR&BHeQ!s&'<]!xm%!&sN4g03IXSBI!t'&Af!$F&%@GQ@VO3SBJO3SBKeQBKQ5`Q5B!$Ew$BLQBJO2Q1KQBLg03JdSBMQ2Hg03L1Q=vQ2f!$Kh%=2!tc$2dQ=2Q!+mr%!$Dr$BNQ2fQ=!&it$!+oB%!+vP3!+wE$!4u&$!s$/!sW&8^!s/'\!si:!4>?-2!s5-1Q6\O1!s$=!su7!sr2!4??,8@!spT!tp/!tm16[!ss=!su6!+zh7!s/'8I!sp?!+sH0!$7M%2fg03M:O1O5SB!3Q;'!s%'9BO1SBPO1SBQ!sm%SBRQ2ZQ2dQ2RQ2]!s/'!s8/fQ2RO1O3SBSO3O3SBTQ2dQ1?!xl$Q8fQ=2!+ST,BU!sD/!s41!sR&CO2SBV!s?6MO2SBW!s?6U!$:e$!s|@R!$:>$!s<&O1SBX!v:1SBYg03NESBZQ2NQ=4Q=wQ4J!z?$mO2Q@AO5SB[O7SB\Q!|I%]dQB]g03OWSB^p,2fxQ2HQBOQBRQBTQBY!sl&@Ap+055Q8mQ8n!#zt$Q2N!,$g$52Q2Pg03PhSB_Q9DQ8\O1SB`Q!|d,e!|r+BN!s/&9K!sF,6GO1SBa!s7-HO1SBb!s7-IO1SBc!s7-JO1SBd!s7-KO1SBe!s7&<{!s@,7dO1SBf!tF'!+t@%!s4,!'n]%1SBg!s<'R!sd,8{!~~/8|!s40}!s40~!s4/90!s401!tA,Q!s/'E!s/'T!u+'|!s/'}!s/'~!sj-8!sx09!s40:!s40;!s40<!s40=!s40>!|w%!#5>$!s$GSBh!sC?iQ2dg03R7SBjg03SC!&;p&HQBg!&vS$B!+h#$BkQBP!tX$qQ!&A]'!&AL'!&A;'=u!s/&!&AD'3e!#3e%=7!w}%l!&wj%!sJ/!#]e%!sB8i!s=86G!s=9H!s=9I!s=9J!s=9K!s=9L!s=87d!s=88x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=890!s=9!wM992!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=%!&IT+!s$[SBm!s1'!t3$~Q>2!s/'6!s/'9!s/'<!s/'?!s/-fQ=~!}`%n!s~,!#Aq&~Q=~O2O1SBoQBnQ!$hO$@DQ=2O2SBpQ7o!s4%Q@MQ9R!u`%!s=0L!,&~+!sB4KQ9U!s=6JQ9MO4SBq!s@4I!,,}$Br!s@4H!t5>G!sB/fQBp!ud%s!vh09SBtQ<b!#EX%5`Q7lg03TOSBuQ5B!'8Q$2SBvQ7oQ!s9,Q!s[$O4SBw!#E^%vg03U^SB!#<O,2Z!#<R%B[Q!'9D&8QBwO3dQ5ag03VeSByQ16f0O1Q16f1O1Q!'10%6f2O1f1f!'<t+7zf3f2O2!s/%!+m`$Bz!#Y~%!sI+2f1!sI%!$j}$!4^I$6f3O1!sA$!$Vm&B{QBz!sB&4O1!t$$!sB&g03WC!5K\%3f0n20!$nq&12!s-%0i362b2pB0136i372b1!s2$!#L6$VSB|Q!uM4B{pB1136!s+$7pB1!sO$}f0Q1<Q2OQ1RQ2NO1SB~!$4I%2N!vw%!uM$!sK%!uO$Q1<QB~O2O3d!1Sb%aSC0f6f5f4f3f2Q:7QBLQBJ!s+$!#Jx&!$<a$6!$<a-C!uW$i381l!u4$8f1QB\f0O6ON!,CF+1Jg03WgSC2QC1g03Y2SC3QBtO1SC4!wd%JQ!59g&Q!59b$3Z<SC5g03[JQ=4g03\XO2SC6QC4O2O!58}%C7Q!';v&!1RE%C8!,?j%!1;{%SC9!#UT,0!tY%]aSC:!$ry$53QC1QBtO4!,E095!1?}%5!1?}$SC;!,E3'0!'7|%!uJ$^kSC<!uJ&=O2O1g03`3SC>QC1!se$g03a@SC?!sJ&@O!sw%O4O!,AG+!uO$!vT,QC2!w;&7!w;0AQ!vU0!u|+!us+9!,B_4!su$!uk'4QCA!uk@7!uk&4!,Gu0!uh+AQ!u[%QC>QCA!sy&!uI9!,I=N59!tF&6!w3&B!,I@,8]!,G[%SCC!,G^W57f!1R8%55!+6/+!,GC:58O!,O=92Z!%Co$CD!,GG'SCE!sF1!z\$F!,GN'SCG!,GQ8;!zt%HO3SC!&c5-!,OOF!y:29!y:0J!y:=CH!y1>6QCJ!y15!wO-!xr+J!xr/J!sb&!xr3!tp0:!tp0KQC4f1!tp5!v:+<!{+B7QCK!{+@!1<q%5!1<q3!u8&K!u8/K!sy&!u81!z|P=!t>&:!ze&LQ!zh[;!zh+9!zhF<!zh5!zN%!z4;!,={$CM!v{1!z1F!x9+<!&dV-C4f3!x651Lf6!t6%NQ!t93!x60:!sz&=!y50O!zD6L!x2+4!x2'O!x2/!wD&!x23!tg57!tg%P!v-&@!z$B;!tp&>!tp0Q!z;@!16f%5!16f15!u/'Q!u//Q!sP%!u/0!z9PA!t<&!5G-$SCR!z9\?!z9+=!z9F@!z9SCf!,]jV!x,29!x,%S!sz&B!s5%T!x0>>!x0&A!x00U!yz6R!wq+8!wq'U!wq/!v9$>!wq2!t9/?!t9&B!t90V!yC@!10G%5!10G19!tP'V!tP/V!sP%!tP-!yAP!3{C%5!3{C$SCW!yA\C!yA+A!yAFD!yAS!3z'X!wN+A!wN&D!#4Y-!x^5W!w4+<Q!'W\,5E!x,0X!wG/X!v]%!wG0!w29!1%g%5!1%g$SCY!t;+=Q1R!#a;$CZg03bISC[!sP%?x!,\=&!+O:'C\!t8+SC]!%Fc+!u>/!t%2!u>+F!u>0^QB`!u>+^!t?%Bk!u>D!-ei%5!-ei$SC_!t;+>QCZQ!u1%DQ?xQ!ty-!x#%ef0O1QC]QB|Q!#Kr&8]QCZ!#Kj%8\!#Kj18]!#Kj'CZ!#Kj/!~_'M!sM$\Q1Pg03cQSC`!s7%O2dO3QCZO3Q:7Q1=QCZ!yg$!uJ9!3xB%5!3xB$SCa!uJ+@f0!uI&F!uI2i391bpB0139!#Eh%O6!t-;H!t-&E!t-&b!t-+?!uw$!t/$E!t/2Q7iQ7rg03d4!sj$!wC$!tt&!x}%!'vD$5EQ<RO7!}iTH!tF&G!tF,U!t,0O2O<!s7%!t%SI!u#,!~b%!5#aD!s],!5#gTp+05J!sg$!37$$5HO!37$%!s0%!s~&!37$%5H!4x42!sO+!4x78!sE+!4x:5!sB+!5-L[p+05!-Tm%5!-Tm%!#7'ZM!#7''K!#7'EN!#7'R!-SRX!xiI!wJ$J!xiYM!vY%!xi%K!xi+K!xi+K!xi+K!xi7K!xiAK!xi>KO!5,me!wS$!u?$!u:&L!u:+L!u:+L!u:+L!u:7L!u:AL!u:>LO!5-0\p+05!-P}%5P!z{aQ!z{+O!z{FR!z{S!-ObX!x5SP!u6%!x5%!3pJ'5!3pJ'5!3pJ'5N!x5'!4/H&5P!10;+!$k3&!#qN&!4GI&!t,$O1!4GL,!s8+!4;C05P!4<-=!si1H!si>!41$;!si1I!si3k!si+!&GU+!vR$!0+h&!sT$!4#T/5P!sI$!sE-!y]$3m!sB8!xl$!3hDQ5Q!ta%!sl,!3m|15O!wx+O!wx+O!wx+O!0Z&6!};/P!};AP!};>P!};b!-PO%5T!};aU!};+S!};FV!};S!-O4U!sR%!48W,5R!|5IQ!|54Q!{J6S!|5?R!|54R!si9!|5=R!|54R!|56S!|5<R!|54S!{q/R!|51!sB4!|5XT!ta%!sl,!|53!3w3'5!3w3'5!3w3'!sX$!|54!vL+T!w7?S!w74S!w76T!w7?S!w74S!w76T!w7<S!w74T!vs/S!w71!sB4!w7X!}#$T!sl-!w73S!w7+S!w7+S!w7+S!0^f4!#4D-T!#4D@T!#4D=T!#4Da!-T+%5X!#4D`Y!#4D'W!#4DEZ!#4DR]!#4DfV!{>?U!{>4U!{>6W!{>?V!{>4V!{>6W!{><V!{>4W!zz/V!{>1!sB4!{>XX!wy&!sl+!{>3!3{s'5!3{s'5!3{s'!sX$5!#3M9X!vJ?W!vJ4W!vJ6X!vJ<W!vJ4X!v-/W!vJ1!sB4!vJXY!ta%!sl,!vJ3W!vJ+W!vJ+W!vJ+W!0bD2!~`/X!~`AX!~`>X!~`b!-W#%5\!~`a]!~`+[!~`F^!~`Sa!~`gZ!zQ?Y!zQ4Y!zQ6[!zQ<Z!zQ4[!z5/Z!zQ1!sB4!zQX\!w6&!sl+!zQ3!3~G'5!3~G'5!3~G'!sX$!zQ0!u]+\!u]<[!u]4\!uA/[!u]1!sB4!u]X]!ta%!sl,!u]3[!u]+[!u]+[!u]+[!0d~0!}-/\!}-A\!}->\!}-b!-YJ%5`!}-aa!}-+_!}-Fb!}-Se!}-_!yd'^!yd<]!yd4_!yH/^!yd1!sB4!ydX`!vK&!sl+!yd3!4#b'5!4#b'5!4#b'!sX$!yd-!u/+`!tk/_!u/1!sB4!u/Xa!sq$!sl-!u/3_!u/+_!u/+_!u/+_!0f{-!{k/`!{kA`!{k>`!{kb!-[T%5d!{kae!{k+c!{kFf!{kSi!{k_!y6'b!xr/a!y61c!sB/b!y6[d!uw&!sl+!y63!4$t'5!4$t'5!4$t'!sX$!y6+!tf%d!tf/c!tf[e!sq$!sl-!tf3c!tf+c!tf+c!tf+c!0h_+!zt/d!ztAd!zt>d!ztb!0uO%5h!ztai!zt+g!ztFj!ztSm!zt_!xm$f!xm/e!xm[h!uX&!sl$f!xm6f!xm+f!xm+f!xm+f!xm,!tHSi!wk&!sn$g!tH6g!tH+g!tH+g!tH+gO1!-kK$!z5/h!z5Ah!z5>h!z5b!0v1%5l!z5am!z5+k!z5Fn!z5R61!z5_!xORkp+05j!wu&i!xO6j!xO+j!xO+j!xO+j!xO2!#bz,kO1O2!1uh'!sF0H!sF,!xw9!#Js,!sM&L!sM2g03ecSCcQ4!#A?&!0z8$4T!so/1iQ4I!$h}%!4+3$!sO'O2O1SCd!-dL'!s<%SCeO2!1w9$1!%94&!s9$2>Q4MQCd!wJ/!{>3l!{>Al!{>>l!{>a6!0xW%60!{>`61!{>+o!{>E62!{>S5!{>^!yv5m!yvBn!yvIn!yv9Q!yq/n!yqKn!yq,f!yq,!s<$SCg!yq5g!yq,f!yq:!uH-o!uHIo!uHFo!uHKo!uH,h!uH,!s<$SCi!uH5i!uH,hO!|9;60!|9@!sE%!|99!sB%!|9^!$TY%64!|9a5!|9'63!|9F6!|9S9!|9kH!~6$!yOH62!yOE!sJ$!yOG!sO%!yO%j!yO+!s<%SCk!yO5k!yO,j!{o>!tw$3!twF3!twK3!tw,l!tw,!s<$SCm!tw5m!tw,l!{F;4!{FA4!{F>4!{Fb!0V'%68!{Fa9!{F+7!{FF:!{FS=!{Fk!x~$5!x~F6!x~K6!x~,n!x~,!7$u$Co!x~5o!x~,n!x~2!tN/7!tNK7!tN,p!tN,!$z5$Cq!tN5q!tN,p!zL98!zLA8!zL>8!zLb!0LZ%6<!zLa=!zL+;!zLF>!zLSA!zLa!xU/9!xUK:!xU,r!xU,!6x+$Cs!xU5s!xU,r!xU3!t/8;!t/,t!t/,!7:n$Cu!t/5u!t/,t!y\7<!y\A<!y\><!y\b!0CC%6@!y\aA!y\+?!y\FB!y\SE!#5&c!x68=!x6'!x3,!s9&!x02!sE+!6S'$!x<'!sx5!sF&!s&$2!sf6?!sfB?!sf,!y;3@!y;A@!y;>@!y;b!$Sz%6D!y;aE!y;+C!y;FF!y;SI!y;^!wm2A!wmBB!wm=C!wmAC!wm>C!wm5g03g7!w+C!-=Q&!4-'6!u#&DO1!wH$Q6UQC\!u9$Q78!uM3D!uM%SCvO1SCw!v4&4IQ!s7%xO2SC!'3c~!'3c4?kQ!'Cx04[O!&sk~!&sk3i3:5cst!'|c$3:!s;$OQ:7Q74Q6HQ7!4c=%Q6U!-dc'SCz!'/B%012VSC{QCwQ!vV\!'<7j?|Q?}!'B8-4^O!'at~!'atI!vq+2>Q@3!'DB$C|eQ4JQ1@QC\O2SC}g03hW!$bf1~O6!wM/g03imSD0!4qjI6EO1O8!w|-!+x%$Vg03k<Q!190'3z!2W-$2dQ7m!s=+p,!3?l&!s>1!32,1!sC3h!sC?!2pc/!sC3!2e$/!sC2!&Cr+v!sC5!2Wr+CxO4Q2fQ7mO1!%5G-SD1O3Q6U!%Yf$lQ!uR&QD1!s;%!zz`!%Yvv<O!'C9EQpB!%Xr~!%XrB!{;-!vn$6UO2SD2eQD2e!vo~!voYBF!voEBG!vo~!voQQ@3Q47O2e!s2&!'Xl%4pO2O2eO7O5Q!~dMD!~d'::O3eQC}QC~O6!wi~!wi:!-Cq@!'c}9!,5n6!%z27;r!%z,+t!-<{?!%zF&6Q;o!+`A0!%y}D!%j^E5S!&e8&7O2SD3!&as-@;QAHO3SD4!%kW&!%w'B!t>?D3!&g_/SD5!suD!&bZ[AG!u$'!-0B~WQB?!t6+@!+|/M5WQ!vr+!%yPj!--ID!#N3%f0f3O2!'?9$2O!%EW%3Jf4Q2?!#GC$A[f8!#Gl$A[f:O2Q2>f4Q1if5f6O!#Hq'!s+8!%yGG!-'#2!$7T,1!/`^+!1::$Q4N!#If8X!#If&fJp!51^%4G!#Ed$<!vX$!#5b~!#5b9OE!3rsC!$v`$6!$x$'O8g03meSD6!#ObL!0UX%6H!#Ob`I!#Ob'G!#ObEJ!#ObR!0T=Sp+01AQD6!uvD!2y;%6!2y;0p+01B!%CN+!v2YH!v2+F!v2F!2x\/!7`s1!t]$!tS%CD!sF$!v=$!v:$1CQ2[O2SD7Q!7`V4!sF%!7`Y,!v`%!so$F!so6!7`6=!sH&_O2Q!7_p%D8!st&!wy/!sO%Df1O2!x&&!2z+K!{5&!%%@'SD9Q<d!x#;!%&3%6F!x#4AQ8]QD9!x$^G!se$!x%$!5{,,O<SD!,We$!}NCD9O8SD;!xR-QD9!y%$O3SD!xp$!7fg9QD9O5SD=!xs:AO4SD>!xv9B!xv&?!xv,SD@!sI21QO2SDA!x|$SDB!y#'SDC!y&9B!y&DB!y&/!st'D!y&03q!xy&!5}:5SDEO2SDFO2SDGO2SDHO2SDIO2SDJO2SDKO2fpQ<dQD:QDKfn!s1$;QDJf0!s1$<QDIQ<d!/s&$QD9Q!+B'$7xO2SDL!/s316H!1E:%SDM!/zA,!s]-|O2SDN!s]5!14z$SDOO5SDP!s`7~O2SDQ!s`5!0}g$SDRO5SDS!s`68!sE$T!s`64!s`%UO5SDV!s`76O2SDW!t|6f!s`%XO5SDY!s`78O2SDZ!s`6p!s`%[O5SD\!s`7:O2SD]!s`6[!s`%^O5SD_!s`7<O2SD`!s`6x!s`%aO5SDb!s`7>O2SDc!s`5!07w$SDdO5SDe!s`7AO2SDf!s`6:!s`%gO5SDh!s`7CO2SDi!w\6E!s`%jO5SDk!s`7!{2$l!s`6H!s`%mO5SDn!s],?\!sR6L!sR%oO5SDpO2SDqO2SDrO2SDsO2SDtO2SDuO2SDvO2SDwO2SD!{Z$yO2SDzO2g03n?SD{!$I8$6FQ!{t%DM!#aZ'2?!#aZ5E!#aZ%D|O1SD}!#aZ+D|!s>%~!#MO~!#MO8!#EZ2!+K_~!+K_~!+K_:7xO2O3SE0!#I=f!+K_/!+K\P7xO2SE1!#HcY!+K\/!+KYF4?p+04@p+04Hp+04\O;SE!'vh-!#Vz~!#Vz4D}Q!{C\!+Kh~!+KhtE0!&@6$E!+[uV!tr&!+K]'!&@$$7xO2Q1g!'rU;!+K_/4cO3SE!4@y%!s+$!#hl~!#hlI1iQDL!&{i$E5!u<$e!y%`!#owj\O!'dd~!'dd7!v5'SE!#kJ,C{!|0~!|0L!#oN5_!#oN~!#oNSC|!#bF'SE7!#sP/!-^r$E5!#gV$E8Q2>QCzQDL!#Lq'V!z0}!#8U5!#b[2e!#bd,!,qK7E9!&]jA!,q6/!s='4Q!,pl%E!'$$D!-ri[!,lK+5O3SE;!s-$Q!'pFL!#c''5U!s^%E!'$v,E<!#c3_!-nZ%!,nz&SE=!#a{Y=Q!,&P$E>!#bd|!vN+SE?Q=RO7SE@!t<,!wfVE!'D`,@;!-Q{$E!&S\NEAQ?zO3SEB!w^$0!&S\,!#A]e!{}5!-iQ-0f2O2SECf2O!&&I$!-XG$ECO!s>$!/6&$Uf3O2SEEQ!,q^$6O2SEFQ!$2;&f4O2SEGf8O2SEH!t+,E!&{x$Q<FO!&T}&<F!'vh$EIQE1O2!#Bf`!#d?6!25l,+01@p+04;p+04Dp+04XO:SE!#5Y$!&^kX!#BEH5cQ!#5Q$@3!#5Q%!#6/'O=Q<dQDPQDzQ!#L#-NQ6LQDO!#L#+;!#=0~!#=08!#KP~!#KP~!#KPQ|!#KP$K!#KP~!#KPF|O2SEL!#KPfQ!#Jq~!#Jq~!#Jq~!#JqtK!#Jq%M!#Jql|!#Jq@Q!#J`~!#J`ZN!#J`%N!#J`%E6Q!#D48N!#D4%O!#D4&N!#D4~!#D4=!#C[,!#C#D!#A@D!#@kD!#@LD!#?Xb!zB$!#?JI!#?<%K!#?<~!t6$DQEEQEFQ!#>B/L!#>B0EIQEL!#>7bQ!#=[~!#=[,!$0|&!zx%!#=[2SQDy!#=[/QQ6LQDR!#=[+7!#=[~!#=[~!#=[~!#=[g~!#=[$P!#=[~!#=[F~O2SEQ!#=[~!#=[~!#=[~!#=[~!#=[]P!#=[%R!#=[l~!#=[~!#=[yQ!#=[%S!#=[B!$CA%ET!#=[&Q!#=[~!#=[~!#=[~!#=[XR!#=[TP!#=[~!#=[<Q!#=[4Q!#=[~!#=[nT!#=[&Q!#=[6VQDx!#=[/TQ6LQDU!#=[+3!#=[~!#=[~!#=[~!#=[f82!#=[$U!#=[~!#=[E82O2SEV!#=[~!#=[~!#=[~!#=[~!#=[]U!#=[%W!#=[k82!#=[~!#=[yT!#=[%X!#=[BX!#=[%Y!#=[&T!#=[~!#=[~!#=[~!#=[XW!#=[TU!#=[~!#=[<V!#=[4V!#=[~!#=[nY!#=[&T!#=[6YQDw!#=[/WQ6LQDX!#=['1o!#=[~!#=[~!#=[~!#=[g6!#=[$Z!#=[~!#=[F6O2SE[!#=[~!#=[~!#=[~!#=[~!#=[]Z!#=[%\!#=[l6!#=[~!#=[yW!#=[%]!#=[B]!#=[%^!#=[&W!#=[~!#=[~!#=[~!#=[X\!#=[TZ!#=[~!#=[<[!#=[4[!#=[~!#=[n^!#=[&W!#=[6\QDv!#=[/ZQ6LQD[!#=[+k!#=[~!#=[~!#=[~!#=[g8!#=[$_!#=[~!#=[F8O2SE`!#=[~!#=[~!#=[~!#=[~!#=[]_!#=[%a!#=[l8!#=[~!#=[yZ!#=[%b!#=[Bb!#=[%c!#=[&Z!#=[~!#=[~!#=[~!#=[Xa!#=[T_!#=[~!#=[<`!#=[4`!#=[~!#=[nc!#=[&Z!#=[6_QDu!#=[/]Q6LQD^!#=[+g!#=[~!#=[~!#=[~!#=[g:!#=[$d!#=[~!#=[F:O2SEe!#=[~!#=[~!#=[~!#=[~!#=[]d!#=[%f!#=[l:!#=[~!#=[y]!#=[%g!#=[Bg!#=[%h!#=[&]!#=[~!#=[~!#=[~!#=[Xf!#=[Td!#=[~!#=[<e!#=[4e!#=[~!#=[nh!#=[&]!#=[6bQDt!#=[/`Q6LQDa!#=[+c!#=[~!#=[~!#=[~!#=[g<!#=[$i!#=[~!#=[F<O2SEj!#=[~!#=[~!#=[~!#=[~!#=[]i!#=[%k!#=[l<!#=[~!#=[y`!#=[%l!#=[Bl!#=[%m!#=[&`!#=[~!#=[~!#=[~!#=[Xk!#=[Ti!#=[~!#=[<j!#=[4j!#=[~!#=[nm!#=[&`!#=[6eQDs!#=[/cQ6LQDd!#=[+_!#=[~!#=[~!#=[~!#=[g>!#=[$n!#=[~!#=[F>O2SEo!#=[~!#=[~!#=[~!#=[~!#=[]n!#=[%p!#=[l>!#=[~!#=[yc!#=[%q!#=[Bq!#=[%r!#=[&c!#=[~!#=[~!#=[~!#=[Xp!#=[Tn!#=[~!#=[<o!#=[4o!#=[~!#=[nr!#=[&c!#=[6hQDr!#=[/fQ6LQDg!#=[+[!#=[~!#=[~!#=[~!#=[gA!#=[$s!#=[~!#=[FAO2SEt!#=[~!#=[~!#=[~!#=[~!#=[]s!#=[%u!#=[lA!#=[~!#=[yf!#=[%v!#=[Bv!#=[%w!#=[&f!#=[~!#=[~!#=[~!#=[Xu!#=[Ts!#=[~!#=[<t!#=[4t!#=[~!#=[nw!#=[&f!#=[6kQDq!#=[/iQ6LQDj!#=[+W!#=[~!#=[~!#=[~!#=[gC!#=[$x!#=[~!#=[FCO2SEy!#=[~!#=[~!#=[~!#=[~!#=[]x!#=[%z!#=[lC!#=[~!#=[yi!#=[%{!#=[B{!#=[%|!#=[&i!#=[~!#=[~!#=[~!#=[Xz!#=[Tx!#=[~!#=[<y!#=[4y!#=[~!#=[n|!#=[&i!#=[6nQDp!#=[/lQ6LQDm!#=[+S!#=[~!#=[~!#=[~!#=[gF!#=[$}!#=[~!#=[FFO2SE~!#=[~!#=[~!#=[~!#=[~!#=[]!,e<%F0!#=[lF!#=[~!#=[yl!#=[$F1!#=[AF1!#=[$F2!#=[&l!#=[~!#=[~!#=[~!#=[W!zB%!#=[P}!#=[~!#=[<~!#=[4~!#=[~!#=[m!zx%@3!zx&!#=[-!#=R,!&=d$Do!#=R+R!#=R~!#=R~!#=R~!#=RW?b!#=<~!#=<FJO2SF3!#=<~!#=<~!#=<~!#=<~!#=<\?b!#=<%4!#=<e?d!#=4~!#=4v?\!#=4%5!#=4B!&4D%F6!#=4%?\!#=4~!#=4~!#=4~!#=4X4!#=4S!#5?+!#=4~!#=43F3!#=43F3!#=4~!#=4n6!#=4%!zx%!#=4,O4!s$9QD<eQ<dQD=QDH!&\2/!6IL5!s=$!6>t'SF7!s@1!64}'SF8!s@1!6'd'SF9!s@1!5{%'SF:!s@1!5r|'SF;!s@1!5kU'SF<!s@1!5dd'SF=!s@1!5^Q0SF>!sE1!5X~'SF?!s=-!5Y#1SF@O2SFAO2SFBO2SFCO2SFDO2SFEO2SFFO2SFGO2SFHO2!#AF-!vj'!%\b+!%/P~!%/P~!%/P~!%/Pg6EO2O3SFI!#A\~!#A\E6!y$$J!#A\~!#A\~!#A\~!#A\~!#A\\FI!#A\%K!#Wrk6E!#Wr~!#Wrx6F!#Ad%L!#AdBL!#Ad%M!#Ad%6F!#Ad~!#Ad~!#Ad~!#AdXK!#AdS!#5G+!#Ad~!#Ad4J!#Ad4J!#Ad~!#AdnM!#Ad%!zx%!#nO1F7QFH!#=[/!#A0%!#=[+!%/P~!%/P~!%/P~!%/Pg6M!#=[$N!#=[~!#=[FMO2SFO!#=[~!#=[~!#=[~!#=[~!#=[]N!#=[%P!#=[lM!#=[~!#=[y!&HQ%FQ!#=[BQ!#=[%R!#=[&!&HQ~!&HQ~!&HQ~!&HQX!zB%!#=[PN!#=[~!#=[<O!#=[4O!#=[~!#=[nR!#=[&!&HQ6F8QFG!#=[/!2u>'!#=[&!%/P~!%/P9Q?_Q?a!#8`~!#8`~!#8`~!#8`n!-^b$!#8R^B7!#8B~!#8BrR!#8B%!&C8BF!&C8%F!&C8&6R!#8B~!#8B~!#8B~!#8BW!z2%!#i]P^!#8B~!#8B;?!%WI4?!%WI~!%WInF!&C8&!zx%!#8B29QFF!#8B/!2E$+!#8B%!%&7~!%&7~!%&7~!%&7X!-OB'!#Na~!#Na?YO2SFU!#Na~!#Na~!#Na~!#Na~!#NaV!-U%$!#=#_D!#=#~!#=#r!%mJ%FV!#=#BV!#=#%W!#=#&!%mJ~!%mJ~!%mJ~!%mJX!z2%!#=#O!#5%+!#NC~!#NC4U!#NC4U!#=#~!#=#nW!#=#&!%mJ6F:QFE!#=#/!#~4%!#=#+!%%[~!%%[~!%%[~!%%[g6]!#dx$X!#==~!#==F]O2SFY!#dx~!#dx~!#dx~!#dx~!#dx]X!#dx%Z!#dxl]!#dx~!#dxy^!#=[%[!#=[B[!#=[%\!#=[&^!#dx~!#dx~!#dx~!#dxXZ!#dxTX!#=[~!#=[<Y!#=[4Y!#=[~!#=[n\!#=[&^!#=[6;QFD!#=[/!$<O%!#=[+!%%[~!%%[~!%%[~!%%[g6`!#=[$]!#=[~!#=[F`O2SF^!#=[~!#=[~!#=[~!#=[~!#=[]]!#=[%_!#=[l`!#=[~!#=[ya!#=[%`!#=[B`!#=[%a!#=[&a!#=[~!#=[~!#=[~!#=[X_!#=[T]!#=[~!#=[<^!#=[4^!#=[~!#=[na!#=[&a!#=[6<QFC!#=[/!$Rj%!#=[+!%%[~!%%[~!%%[~!%%[g6d!#=[$!$kE~!$kEF6dO2SFc!#=[~!#=[~!#=[~!#=[~!#=[]!$kE&d!#=[ld!#=[~!#=[ye!#=[%e!#=[Be!#=[%f!#=[&e!#=[~!#=[~!#=[~!#=[Xd!#=[T!$kM~!$kM=c!#=[4c!#=[~!#=[nf!#=[&e!#=[6=QFB!#=[/!$i,%!#=[+O!#=[~!#=[~!#=[~!#=[aiO3SFg!#=S~!#=SE4DO2SFh!#=S~!#=S~!#=S~!#=S~!#=S]g!#=S%i!#=Sk!0GA$!#=S~!#=Su!%Ve%Fj!#=SBj!#=S%k!#=S&!%Ve~!%Ve~!%Ve~!%VeX!zB%!#=SPg!#=S~!#=S<h!#=S4h!#=S~!#=Snk!#=S&!%Ve6F>QFA!#=S/!%#@-!#=X+K!#=X~!#=X~!#=X~!#=XWA!%VTtSFl!#SzQlO2SFm!#=MfSFn!#=P~!#=P~!#=P~!#=Pn!0<b$!$?N_!#=2~!#=2sm!#=2%o!#=2Bo!#=2%p!#=2&m!#=2~!#=2~!#=2~!#=2W!z2%!#=2OA!%V<~!%V<<Fm!#=24m!#=2~!#=2np!#=2&m!#=26?QF@!#=2/!%=,%!#=,+G!#j<~!#j<~!#j<~!#j<gn!#j<$q!#j<~!#j<FnO2SFr!#Sg~!#Sg~!#Sg~!#Sg~!#Sg]q!#Sg%s!#j<ln!#Sg~!#Sgyo!#=[%t!#=[Bt!#=[%u!#=[&o!#Sg~!#Sg~!#Sg~!#SgXs!#SgTq!#=[~!#=[<r!#=[4r!#=[~!#=[nu!#=[&oO!%lq<!5=k1!#=X'F!#S_~!#S_~!#S_~!#S_Xp!#=B~!#=BFrO2SFv!#=B~!#=B~!#=B~!#=B~!#=BV!0q~$!#=4^Av!#<|~!#<|rs!#<|%w!#<|Bw!#<|%x!#<|&s!#SY~!#SY~!#SY~!#SYXq!#SYTp!#<|~!#<|<v!#<|4v!#<|~!#<|nx!#<|&sO!%laDQD=!%l]$>QDGQ!46%01A!,LH$Fy!46%61A!46%$Fz!46%$F{!sG6fO2SF|!46%-F}!sM6hO2SF~!46%$G0!sG6pO2SG1!46%$G2!sG6xO2SG3!46%$G4!sG523O2SG5!46%$G6!sD3:O2SG7!45~$G8O2SG9O2SG!s=$;O2SG<O2SG=O2Q!/VX$!,E$$I!,U[%=!su%f0!vF$pB0139SG>p+06=QFyfxQ1QQ!:\\%cQ1QQ!>5\>!5&R%SG?O2O2SG@O2O6Q<dQF{QG=!tN3[!tN2b!tN,Ap+069QFzfxQ1[!tN-[Q!t&'B!t&+}QG<!t&3f!t&2!x3+!t0'Cp+065QF|fxQ1f!t0-f!t0+D!t0'G0QG;!t03h!t02n!t&,!-To$QF~fxQ1h!t&-h!t&+F!t&+2QG:!t&3p!t&2t!t&,!-Sv$QG1fxQ1p!t&-p!t&+H!t&+4QG9!t&3x!t&120!t&,Ip+05iQG3fxQ1x!t&-x!t&+J!t&+6QG8!t&223!t&25!t&,Kp+05eQG5fxQ23!t&,23!t&+L!t&$!sy2:!sy2=!sy,Mp+05dQG7fxQ2:!sy-:!sy+NO2O6!#3<2!2MK$DCQDFQCD!s2$@QDBg03oSSGOQ1=Q!,Y&$!/bg&6J!/bg,g0401SGPQBiQ2!6vJ$1!,YW&f}Q2[O1Q5`!u&$!,Yl%2SGQO6QD@!uR'!s>%!z^1!,Z?%!uR%QGQQD7f0O6i3;1ApB213!z?1J!}u%!}_%>QDAfyQ1QQ!}$%O4i3<2_H!ss$<!uW$DQDEQCFQ8a!/}}&R!1z%$f0Q5=Q<Dn01139!6G]&i3=1e!se$=Q1PQ2!/ad$<Dg041;SGRQD8f0O!#Fe$ai3>2Hc!sT$>!,[,$fzf1g041Zf1QG?Q2hQ5af0O5SGSO2i3?2Hr!sU$?pB0120!#8'6i3@4HAF!t1$3@i3A4_H12!s\$Ai3B4_H1!03<$Bi3C2Ho!s2$!5rx%!03z'1012!s/$0!/hF$ai3D2E!sR%D!sREE4_H1!s4$3E!sT+1!sT;F3_H9!sS$F!sSEG3_H8!sS$G!sSEH3_H7!sS$H!sSEI3_H6!sS$I!uXEJ3_H5!sS$J!sSEK3_H4!sS$K!sSEL3_H!{4%L!sSEM3_H!xJ%M!uWEN3_H!xi%N!sSEO3_H!x0%O!sSC!tuC!sl$<!sL'1!sL6!{s%P4HDI!zv%Pi3Q4A01b!s4$Qi3R3Hms!s3$R!sU'S4__rc!s:$S!t1$Ri3T4Hinv!s4$T!t?+!uZ<U3Hf!|^%U!sSEV2HR!sR$V!sRC!s+$2!vT7123!uf&3=i3W5Hacc!uL%Wi3X4Hac!uF%Xi3Y4Hsok!s4$Yi3Z3Hf!v&%Zi3[3Hv!s3%[i3\5Hpin!sk%\i3]4Hsc1!s4$]i3^4Hsc!t>%^i3_3Z3!v}%_i3`2E!xM%`f0O1Q3WQ8`O1!4em&!4UC&!3mg%4lQ!6P{Y!0`4$bQ!0\b3Q8nO3!/tR'GTO3SGUQ!6MR&Q!6M078wQBPO1SGVO4SG!4Vg'!4VL'!6LY-]Q9OQGV!6K3,G!6Jh-GYO3SGZO3SG[O3SG\O3SG]!4{C+i!1U11!&ap$!#]E~!#]E1!3xr:jO!37f~!37f:!6Cs1!4w`~!4w`89tQ!6@53EO!#[u-!#Vr4!v/}!#Vr,2OQ!6:DBjQ!1\p04m!|\`!6]b'iO1O1SG^!|kD_!6;I9!4bI7G_!6;:-!#XT%!4bN0iQGT!6;1/GUQ9IQG\!6;1/GT!0f[,G`QG`O3!sk4I!sk0GWQG!5\?,i!1_:%8bQ8bfgQ!4rb$!6`K'3JQG^!4rb~!4rb=!5ie%!-sT+!8Fi%!y%$!}R~!}R6:9Q8bQ:<O2Q:=!s1%!5ZI/8bO2SGaQ2C!sN'SGbO2Q1JQ!s<,AO2SGcO2Q:CQGaQGb!s+$cQ:D!s/$a!4qS%GaO!4qSC!wt$!0'o&bO2!68^$Q!64%_:SQ:UQ:VQ!62rHQ!62k:!#e5W!1d^:!5vyQ0!8Rd$!1r-&SGd!2KUD!t2I!63O,!#^iB!|I$!2-A+2EO2SGe!x|%!5wp&!63c$!#]z-!{O/!>Vm$Gf!,e$$!#7$@!#ft~!#ft'!4p|H!#7',G_!0sP$Gg!6404!#5d5GV!#5_@GW!#5_0LQGZ!#4r-!64G:hQ!64G1:\Q:_Q!6/O7:eQ:iQ!6&ng!4zw^:uQ!5}\3m!xr~!xr~_!1^]$Gh!5}\AGg!#;K?L!xj1NQGY!xj0!5}\7mQ!5}\0:{Q:|Q!5zI6;0Q;2Q!5xT~!5xTG;5Q!5v%2f!xe~!xezGh!5v%DG_!5v%>!xb%N!#@B0!#Ju'f0!2G}+!#A6$GVO2QG`O3O1!#3<3XO4eQ!4}@$GU!10p0!4z{+!sQ$!4{`'G]O3O4SGieQGiQ!4}-1jQG_O!4}-&GXQ!4|b:GWQ!4|D+SGj!4|<0jQG_QGjO4SGkeQGk!#m414n!#m4$Gl!4|77n!#m4$Gm!#m4$Gn!sG6fO2SGo!#m4-Gp!sM6hO2SGq!#m4%r!sG6pO2SGs!#m4%t!sG6xO2SGu!#m4%v!sG5!#m4$w!#m4%x!sG6:O2SGy!#m7%z!48d$G{O2SG|O2SG}O2SG~O2SH0O2SH1!4|7$bQ<dQGnQH1p+04^!s4$pQH0p+04Z!s4$rQG~p+04V!s4$tQG}p+04R!s4$vQG|p+04N!s4$xQG{p+04J!s4$z!4|7%I!4|7?Gl!#eX-4n!#K2h!<Ek%!#K/@H2!4}>5Gm!t^&H2!4}>5!xx$!sD'!4}>3Gq!sD,!4}-4Gs!sb-!4}-3Gu!sb-!4|{3Gw!sD-!4|k3Gy!sD-!4|X=H3eQH3eQ=1QH!xk$nQ=4O3SH4eQH!4P3$:Q1JQ!4vC$!2oc$=A!t6$!-zO24!/HJ$H5O2SH6Q2CQH5Q1NQ=6O1SH7O2SH8O2SH9!zE%H:O2SH;O2SH<O!4vO~!4vOOAO!4Q7~!4Q7~!4Q7IQ=GQ!4sb1!uj~!uj=!4sb'H<Q!4sb~!4sb:Q=VQ!4hvIdp!4h{&m!vM%!vG%!y9~!y9~!y9H_Q!4e^2E!y:~!y:C?QH;Q!4e^~!4e^Qf!#3&~!#3&~!#3&LcQ!4c05f!xr~!xrCAQH:Q!4c0~!4c0Rm!xs~!xs~!xsOfQ!4a,6m!xt~!xtBH9!3EJ%H6QH8!xt~!xt=2CQGfQ2EO2Q!#\/&!xv~!xv~!xvL!$Hb[!-9-:NQ!#an0!#b`ETQ3JQH7!5+j'!$I-O1Jf1QGeO!3,\%H7!$I46!/=-'Gf!xI~!xIFO!4iW-!#M+%!#H8&!4iT&4o!#M%_H5!#LuC=!4jO$H!1|a%H>!4i~9H=!4jO$H?!sO&?!sO>AO2SH@!sO&@!4jO9H=!4jO$HA!sO&A!sx=BPO2SHB!sO&B!y8%!4jx-O2SHCeQHCeQ=pQH=Q!1G;$!1OzOBPQH7O4SHD!1Gb/SHEO2SHFeQHFQ=yQ!4j&'0!#Qehl!#QeE!4k1$HGeQHGQ<d!4gB+n!tZ&1!tZim!#SAGHQ>3O4SHIQ!4hu-nQHHQ>!v_$J!s?5!4k-2l!4k-$HK!4in$HLO4SHM!#P?%N!#P5$>HQ!4ho~!4ho4Q>MQ!4`AA2op+03C!4`A~!4`A;!3pJL!3rB~!3rBD!4UaQ!3rBs!$Ra23!-Ql4i!2xc3eO3SHOQ!6O9$!4RzL!/5c'5!2v},!s2/!3|E,!-RC35!se'p!s1,o!sd/!#8i%!#<nX;vQ=R!/3BD!4R5D!2vcV@;!2vc1!t3C!4SBP!v#PE?!/6C0!4S@$!$Yf_!/4e$!$Yl<!#zY$EGf5O2!3w6/5!4SZ-6O!-zv'!sH%f3!/4q$!2m}&Q2>Q<I!4ST'<K!s1%!-P4'6O2f;!sB%1if6!4Sp8!$ZrWZ!$Zx-!#G5$!#|E'!9Kj$HP!#GD$!4T=3QHP!4T@$fgp!5C>&gp+05=O=!vy$!#64$!#5tR!3yD~!3yD~!3yDmHH!4R>$HQ!3yD0HQ!3yD3HH!4R9-Q?P!3Iw+nQHHQ!4Qf&!s1%!3Ii3HIeQ<dQHJQHNQ!4Qf$!4QM~!4QM4Q?UQ!4O:52o!#ND~!#NDq!$p:iQ?WQ!4Ll62O!-i9~!-i9I!3tp6HH!$-3$HR!4Ll0HR!4Ll3HH!4Ll0Z!ze3[!ze,!4LP5HJ!ze%M!#V,%!tT%6mO2Q!4L:~!4L:4QFlQFn!#h3G!#5f'!#Dy&!#h3~!#h3p!{7lcQ!4Dd2J!{3~!{3dKO2SHS!$&p$!{3+S!4Dd3HHQHKO!3|w4HL!3Yv-!{>%R!sB-SHT!{L+HT!{L6M!3Yv+Q!3Yk'!sn$!3Y3%!3Y`3HLQ!3Y=&SHUO4SHVeQHV!2;+&!3Xy?!3#=D7!#P|g53!#P|Ef!3Y{1!3Yq6!3Yl=HWQ!3YH'!3Y%'!3Xb'@JQ@OO3SHXO3SHYO3SHZ!2Eo+@YQ!3U60@]Q@^!2]+%@aQ@eQ@fQ@gQ@hQ@jQ@kQ@lQ@mQ!3MO1@oQ@qQ@rQ@sQ@tQ@uQ@vQ@wQ@xQ!3Jx1@zQ@|Q@}Q@~QA0QA1QA2QA3QA4Q!3HI0!2VIp!#F:5!#MN;!6wz'!6t'&!3F\'HO!3G:Ci!-y&5!3Fy;!#N28r!3Fq2of8QAAO4f8!/\p=!#N408!2X>$!sW-!3Fn98!3Fn%8O2!t/3!#NS[AQQAD!#NSD!3CTD!2WTD!3@i[!3@1<;!5=WF!3>q-!#P_OD5!#P5D!-zB\D!5oDB<!uS0!2XD0!#P7a!2XH%i3a4__x!$lB$a!#PQ/B!%9D<!#Pc0f8QA\!3=:,Q1SQ<I!3<O1Yf9!#Pi,A:!2Xp/8!#Q9'A^!3=f52?f9O2f=!3>F-:!sT$`f;!#Qg39!#Qg1!sj+:O2fA!#Qb'!tE%aO2SH[Q1if!2m>$SH\!#<>+\!u:1!sN$Q1Sf:!/`Y$!3>c<!#RJi!2[0,3a!#R\-!s+$b!#Rb1!;E<$H]!#Rb$!2[V,!#;4+H]!2[^4fXp+04nO!#?s$!#Rgp!3?0~!3?0c2!#hohn!#hoG^!3@7;H_eQ!s&'!#AB$HWQ@HQHYQ!3:|@H^!3:|6H`eQ!s&'!su,IQHX!3:|;!2]v~!2]v;QAsQAxf0Q!31F1jO4SHa!x4$!#uR~!#uR4:!w2CKO2SHb!31F1HceQ!s&'!w5,J!2ZN-!31F~!31FKQB0QB3Q!vx~!vxWHb!3,H1HdeQ!s&'!2XN$HW!$N\+!24G+H^!#GV&GQHZO3SHeO3SHfeQHfQ5`QBLQHeO!2X9%QBMQ!29T-!2RA'BSO3SHgQ!2PqAGVO!2Q=0!2Qz/BWQ!2Q$+SHhQ!2Pu'HE!/VS%!#3hao!#3h8O2QHUO5O7Q!us%idQHiQ!2Qf3HgQHh!t]&HUp!22A$!#M<`0!t_9SHj!2Re51Q2PQ!2R`%^O1SHkQ2!2M~&!2R`?!2RX'!2RP'!2RH'!2R@'!2R84!2R0'GV!sw'M!s/'CQ!2Nd?HlQ!2NF%QB!2QD$!#}EHHDQ!2E,+O!2E/<HKQ!2Dl'!sO$Bo!s7'Q!2Bc$!2CJ'!2C97GVO4Q!2Bf'9SHmQGj!{w&5`Q!2BK3!sF$O4SHn!{p&vQ!2BF1!y2%!zo5Hj!ys&SHoQ!2Bb+Hn!2Bb$Q!2>x5He!2>x55!#TDh1!#<QGp!$t;&!2?z$M!u`6HoO7!2@94QC2QHpQC3QHmO1SHq!2@/7QC5QC6QHq!#Yh$]O3SHr!$Qh%!2<u'7!/lG4!t/$!1{$&!t7$Hm!1w]<5!|D&2!/r+/!27%'HpQC<!tu&sO!1xd%Hp!sX%C?!s@&tO!2?PN6!wki2!wkHuQ!v}0HrQ!2C53!vL,3QHu!vL5!2Bn5HuQ!v,-u!sb&!u}9!0O8N58!wU&5!so$SHv!tI+1Q8_!/{\%SHw!/v]W56!0}4$4!0}N;7O!/~^3!zO&!?V=$SHx!2?w+Hy!sF1!z`$z!2?w+H{!0#:75:f1O2SH|O!0OyOf!2?t38!y^i4!y^H}!y^4!}@+!u@3!yi05QH}!yi5!xF-!yi+}!yi/}!sb&!yi3!uw09!uwi5!uwH~QHq!2B&,HrQ!2D|0!ul06QH~!|W6!2H:-!ul&~!ul/~!sb&!ul1!|OP<!|O&!0#l$SI0Q!|;[:!{y%8!|;<;!|;5!{y%!{_;>!{_$I1!{_T!x`+;!x`i7!$;vFHq!2BQ,!{V,NQ!u73!xh09!tx&<!txi8!zZGI2!z&5I0!z&+!2CO&I2!z&-I2!t|%!z&3!ue3P!2E/K!ueg9!ueH3!|i6!2F6+!2D,&I3!ue/3!t|%!ue0!|gP@!|g&=!|g&4!|g\>!|M%<!|g<?!|gM!2Bp2!|[F!xM0!2Cf&A!#A~A=!xV&@!xVi<!xVH5!{=64!xV+!2Dj&I5!xV/5!t|%!xV11!2E}8!u@g=!u@H6!zp6!2G++!2EZ&I6!u@/6!t|%!u@-!znPD!zn&A!zn&7!zn\B!zT%@!zn<C!#8WRF!0j0T!2EM-@!x1&C!x1i?!#8\G!zH47!x-+!2FT0D!tdi@!yoH8!yH/8!x^%!yH0!z0/!2HV+!2GA$^O1SI9p!2Ko'O4SI:!2Fy8!sa2!2I9-!ucgA!ucH;QHk!uc+;!u-&!2}_&!uh8!2I$+>Q!u`%!2JE$!2G`0I:!2G`/_QI9!%Bo&^O!2G`1_!2G`'I9O!2G`<^Q1PQ!2G[%^!2G[$I9!2G['I9!{u$!tx/!2F9+@!|c%E!tw+!2G1&_!2G13!2JC,?Q8_p!2J]'!2Fd&Q!0MhM5!0Mh%5!0Mh%!#35ZI!u6%G!#35;J!#35R!0M[Sf!0MXF5!0MX%5!<Gm1B!#Pw+!uwYH!u]%F!uw<!0MH>f!0ME%H!%0p/f!0MB$Q!A-o5!0M</SI<!vD%!si$z!si3^O2SI=!A-O;!0M<$SI>!0G;/!wZ01Lf!0M9,5!0M9K!v/$Q!0M'1!2Ov,A!z}&F!w>^G!sg$p+05EO<SI!2CR$!=J}D5FO8SI@!wl-!sn+HO3SI!%-?$!0Ld8!se%5SIB!x97AO4SIC!x<6B!x<<B!0RR4SID!x<6!0LN$SIE!x<2SIF!sK0!x?$G!x?$SIH!sz,I!|y1m!x?&!0LW6IJO2SIKO2SILO2SIMO2SINO2SIOO2SIPO2f1Q<dQI?QIPp+05D!s4$@QI!|m$C!s4$AQINQ!+oQ&!xX%!0LT35H!:jh75!/w0&!sQ1!:ZD&SIQ!sT3Q!sT5!:J}&SIR!sT3T!sT6!:<`%SIS!sT3W!tX6!:/E%SIT!sT3Z!sT6!9{+%SIU!sT3]!sT6!9om%SIV!sT3`!sT6!9eX%SIW!sT3c!sT5!9\E&SIX!sT3f!sT6!9T4%SIY!sT3i!v`6!9L}%SIZ!sT3l!sT6!9Fp%SI[!sQ/!0K#35!0K#&O5SI\O2SI]O2SI!{p$!{P$`O2SIaO2SIbO2SIcO2SIdO2SIeO2SIfO2f~!zM$QQIffz!s1$RQIefv!s1$SQIdfr!s1$TQIc!0Tc$IUQIbfj!s1$VQIaff!s1$WQI`fb!s1$XQI_f^!s1$YQI^fZ!s1$ZQI]fV!s1$[QI\fRfQO4!s$9QI!5@v$IBQIM!|42!<C/85F!+xc-Ig!sB3!+xe+Ih!sB3!+xg+Ii!sB3!+xi+Ij!sB3!+xk+Ik!sB3!+xm+Il!sB3!+xo+Im!sB3!+xq1In!sG3!+xs+Io!s?0!+xu2IpO2SIqO2SIrO2SIsO2SItO2SIuO2SIvO2SIwO2SIxO2p+01k!w7$gQIxp+01g!s4$hQIwp+01c!s4$iQIvp+01_!s4$jQIup+01[!s4$kQItp+01W!s4$lQI!%oY%<dQImQIrp+01O!s4$nQIqp+01K!s4$oQIpp!?WK'!xz9B!xz%CQILQ!%Jn,f!&8y%I!&8y4f!&8v%I!&8v%I{Q1JQ2oQ2}O2SI|!&6R05I!&'[,5=QIyf9!&'[+!tJ${QI|!sY3[O2QG!#ZD$QIzf9Q1[Q!&54+!t;$!sY3fO2QGCp!#l>$nf9Q1fQ!&4]+2qQ2!t44hO2QGEp!#zf$pf9Q1hQ!&44+2sQ2{!sY3pO2QGGp+04mQ2rf9Q1pQ!&3c+2uQ2z!sY3xO2QGIp+04iQ2tf9Q1xQ!&3:+2wQ2y!sY223O2QGKp+04eQ2vf9Q23Q!&2i45!&2i%GMp!9X}$xf9Q2:Q!&2@7IC!xX%DQIKQHx!&/[&]!&/[-<DQ5=!&/[0pB!&/V'Z!&/V%QGRQI<f!&/Q'!sI$>!t'$IQIJQH!#5A$FQIHQ!&3@$IE!#O-/J!#O-hF!#O-G}QGPQHlQ2^O2O2O1!#@Q/f>Q2^O!&4J+!#@k,2SI~O6QIF!&4O'!sC,!s6$K!&<4+!#AH+!#MW$QI~QI=f0O6p!&4T$!u}&G!#Yr&!tc+_!tc&2`f>Q2_!tY+2`O2SJ0O6QIH!tO&2`!tE/2`!t;+J0QI>!t;,!#O+%<!&3|%;f1QGS!#GA$!&3b>!sc$Qp!&'M,p!&'E,p!&'=Gp!&'6Gp!&'0m!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^p!&&5'n10213912001021113=1112V!sN$!6>$$0!#^BN4j!#OH$4g!#OH0!9c=&f!9c=ahf!9c=,!9^Q$2SJ!>Co%4f!0q7+!s5$!9[7Ii!#yy:J!>Co;J!>CoF4l!#_[Tei3b3F!$Ke$3bi3c3F2!&7Z$c!&1xDd3F2!&7Z$d!sSEe3F2!|3%e!sSEf3F2!|x%f!sSEg3F2!|x%g!sSEh3F2!&7Z$h!sSEi3F2!#73$i!sSEj3F1!&<d$j!sSEk3F1!$OH$k!sSEl2F!t#%l!sREm2F!s~%m!sREn2F!v%%n!sR?!&8k$o3A!6Ie$3oi3p3A0!&5j$p!s+$_i3q4L14!xN%qi3r4L13!y^%r!tVEs4L1!w-&s!#4&6!sT1t4L1!&B^%t!t&Eu4L10!tf%u!sTEv3L9!u,%v!sSEw3L8!w2%w!sSEx3L8!uY%x!sSEy3L7!uX%y!sSEz3L6!uW%z!sSE{3L5!uW%{!xbC!sL$Li3|3SST!s3$|!wcC!sL$M!sLHN!sLHO!sLH<!yKE}3SS!#<D$}!sSE~3RTC!sS$~!sS?!|#$404B47zpB2140i414B47S!s4$!|i%Ki423AS!w:$4!#<H+!&C`>L!sLHM!sLH!w,ji433AS!uH$43!wZe!vX%43HFK!vI$4i453HHI!s3$5i463Hfl!s3$6i473HKF!s3$7i483HIN!tU$8i494HOU!zY$49!v+Ci4:5Hstrm!sU$:!ugE;3HPB!sS$;!sSE<3HHD!sS$!zJE4=3HPV!sS$=!sSE>2HW!sR$>!sRE?2H!{J$4?!sRE@3Hsp!sS$@!wpCpB013G!s+$Hi4A2MF!s^$A!xvHI!sLHJ!sLHK!sLC!xsCp!|mni4B2Zs!v$$B!sxH!#5H~!#5H/!#7c,4C2MP!tr$C!y%ED2M!yU%D!tRH!#86~!#86Z4E3Hsc!u;$!&Xv'!#@b;4F3HS3!sS$Fi4G3HRZ!s3$G!xiEH2H!~z%!&XU'!&T4;4I3Hao!sS$Ii4J3P!#G+$4Ji4K3P!#Fd$4!{@Di4L3P!#Fd$4L!uP?!sS%M3P!#B/$4!&WmD4N2P8!sR$!&WlD4O3P!#Fc$4!#9&EP3P!#H:$4P!u%EQ2P!uU%Q!t#ER4HSPL!sT$Ri4S3HFR!s3$Si4T3HA!#4N$Ti4U3HDI!s3$Ui4V1X!s1$V!sl$Ui4W2m!tl%Wi4X5regs!vQ%Xi4Y4reg!~;%Yo").
Qed.

End Walk.
End FXG.
