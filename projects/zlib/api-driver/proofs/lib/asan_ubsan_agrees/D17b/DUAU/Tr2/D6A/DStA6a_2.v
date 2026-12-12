(*             (AU speed helper for          ): proof only; every run in the     OPEN-ASSERT split (symexF_open and
   ob_sc .. ob_acc word for word from the placed DStA6a_B; run_gen_open / b2a_runA_open / b2b_runA_open = the run
   tactics with symexF_open and without their tails, the tails on the side goals); b2b2A's case sweeps one sentence
   per case; b2aA and b2b2A as Section lemmas per first case split (statement plus the case premise), the parents by
   the same split *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET     (                    ,                                 +                     the range WITHOUT addr!, as the placed DeflKitF6a): 1 code place(s) where an 11-15 Both image value stood in DECIMAL -> the AU value by name; the family's forms: (the 11-15 image range -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); the 11-15 image shadow -> rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo); the .got slot / shadow variable -> AddrAU.a___asan_memcpy_2 / AddrAU.d___asan_shadow_memory_dynamic_address = ShadowA.A_SHGOT / A_SHVAR; a call return -> addr! (AddrAU.f__tr_stored_block + 0x39c)); 0 comment place(s) whose 11-15 listing addresses became symbol + offset. retarget_r5 (TOOLS         ,            ): no hex literal to retarget. *)
(*     VALUES KEPT (                   decimal-trap rule;                                     ): every decimal literal left in this text's code inside an image range is the 2^16 bound of a stored block's length (len < 2^16, MAX_STORED + 1), a VALUE, not the image floor; the shadow base SHB (and SHB + 1) is outside every image. *)
(*      DONOR (                   /       ):                                                                                                                 (byte-equal to src-bo17b); the       source is replay-refused and was never opened. Statements as the donor states them. *)
(* zlib 1.4 head re-walked by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the loop head: have = (bi_valid + 42) >> 3 against avail_out (lhA), then U's b2a / b2b / b2d / b2e on the ASan code. Kit: DStA6a_1's (               ). *)
(* both image (                       , the stored re-walk): the same four pieces on the both code (frame 240,
   DStA6a_1's both SPLA / HREGSA). The loop head is +0x174; its blocks are the ASan ones renamed (len in s5, left in s7
   and a2, flush in a7 from SP + 112, the out flag in s11, last in s6) plus three UBSan checks: s->strm null and
   aligned (+0x190, +0x198) and the signed subtraction strstart - block_start (+0x200). The walks use dsCB, DStA6a_1's
   stops plus the loop head's inner block heads and the loop's exit +0x708. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_2 () := KReplay.lz_vm "#%GMC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DStA6a_1?DSTORED_FRAME6a!t2w<!t2,!t/p:!v;&A6a4AF!u2y4SPLA!t#w6HREGSA!zr25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!}Q>Z01C!{Mx;ds_bi_valid!tN@2!tNy<cs_avail_out!t1y7ds_strm!wA>t!sB<3powC9!teZ2E17BitsLib2BR!z/n6Segs6a8s6a_segs!#4KxFd!v5=mul!wty>ds_lit_bufsize!uPyRZ!u3y9ds_window!{1}prev!t+}head!#4m72eq!#<{-!#3$50!vr~_!xz$!#40xds_hash!t1$!uq:x00I!~c[4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#AvC!#C3,!uH-4True01!#4@t7s6a_romC>!t$l!#<K&23FXG4Walk6lhA_pc!vbfgetr!#8+^:SymEx2Expr2z!#8v_8DSLayout6p!#:K$!tdi6szwrap!|Hl>RefDeflStored24hdrb!#Hp;4bool00!uA_9!uA%Tac6reg_inK!t;<list!#K=-!sF81K!t{A2!#>&f6BR_out!x}h;dsl_scalars!swh:dsl_arrays!y+l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#KQ7notK!#S^B2!vDf5cell!xyi8p!#B8%!u/<3na!~_?!sE$!#M\l6ZIface7arr_len!s~xget!#9Jjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_input!#@im<DeflBlkApi6a:zsl_outA!#W@o!#Ka+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#Q?<sub!tDx<region_facts!tM=ad!{qi6zp_ou!#W-<6of_natC!#7\;length!#M9x:cs_out_!#3Jb!uc'5zp_in!tzy8cs!~`t!y+,5dsh_K!t%x9dsh_flush!#d|x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!}>&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#CId!|-'8z!#D?&!#hrmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#JW75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk1C!#b>?7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#SBe!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#HH<di!#omy;!#z1'in!tM=ltb!tMyCds!#Z_-_!#u\{5UBT_dI!t%m7TrApi6a3UBT!$/Wo!t#'6ubt_S1!t$|8!#N=<modulo!tHv9ubt_strm1!t'~m8!t'v7ubt_pb1!#Gc_@DeflSlow6_1_free6wf_wsz!s{ulb!$%]x8apart_ijC4!yS&9micromega;ZifyClasses;rew_iff_rev!#B;2Peano2lt!siB5mkrelI!#ch?!$3$34Znat5Nat2Z6inj_ltK!#}v:1!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!}=;>pow_po!tX'I!#zz<!$6#<:pow!sf+!tg4:ZM!w@,!s_$!y>$!$?-=!#s_$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#xzA1!sxA=!sx0C!xo<4fin!#az_:FillWinMem5apar!#a[,5Lists7ListDef3nth!xk=prod!#}C]!#6v'!#g8%_free:zr_!#Z^%K!tGA!#;Dn4DS6a9ds6a!$&%$!#3+66eq_in!$:?<7add_0_r!#pBg<dsl!$A\'!#[hg=zsl!$A-,!$0<~9hdrb_rngA!vK<8ltb_spec!yt<8BoolSpec00K!z\:6Forall02I!#MR^!$+^$8sidecond!$,T`!st+c_deno!#w3_!$-H+3mkE!#l6;3app!t5i6NoVa!#|k`!ss,2F!$1=i3F0'K!xOo5!st_!$5@,4expr02!stp3!stp:!stp1!wLp1K!$\1?5Instr;branch_!sX$2!sXT1!uvp;!tNT!z$q<!|^i=symex_read_le!#;178!#;1$_r!#7f;9mod_small!#;V<div_mo!#;w<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#B@4!#MR-9and_morph!sOB6eq_if!$5O88!#N~$fl!sjCmkapp2!sLB3in!#PC68ZifyInst7Inj_Z_Z!#O|DappK!#Ec?!#L:/3!#HBC5Psatz06!sOK2!sOK4!#J0=3Pol!$gC>1Z!u08!u\;!tbL5!sOK7!tLN1!#Ov?3!sD@2!#OvE8!sJF7!#MrH!#NdE2!sIE3!sIE5!u&F5!u&I3!sqF6!t`E4!smF!uOF7!#W/75False!#V83!#Ye%or!$Ttf3rdnC!#:5h2ed!$CZC1!$s0:?!s<26BvBase=bytes_le_to_Z!#_en!#m9$Sym6sh0_rd!u{j<!$RN$!#;S$!xgE6!#m6<opp!#LXB1!#Kbe9scs!#Kcn=!tj%_of_rev!#a`73and!u2a!t=,7pins_okI!#B9n0!{xkvv!u\i8vb_go!#NKk8f!sup7rg!su$!#S~e6!#[3$!$#i]!sr5!|4g7flat_ok!#S}<s!#_j`!u&'sok!t5@fs!}^j8!w{&!xr]!$g~,6acc_in!sqg<rng_acc_litZ!#]-~k3FRf!t/~lk4FRsd!u9~!u9$s!u9~!u9$z!u9~!u9%z!{8_7!{8%F7accs_ok!srg8run_acc!vz~alk4dsCB!~'i;entry!%2H$!uwg<symexF!#o+%!#5,d9sym!%46%1!#8tfs!uf$!$uj]!ti8!#fif3run!$zC=N00!$:q@;bv_unsigned!sPA5bv_eq!#:zfreg!|Hc!w_+_reg!#?=jchang!$iY`!st-sr_pi!$m,`!u\&5sr_i!#>+ginv!w?i4s_pc!snf9mem!#J+d!vF+_log!{+A4BvWf!$+~9x01!#bn;tra!x:h6s!$i\c!yz,:!$xq$_sub!sw_!#|~,!#P]%32_u64".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(*             (AU speed helper;          's tip, via                 ): no cleanup pass in Z.div_mod_to_equations *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
(*             (AU speed helper): b2aA's branch lemmas live in the helper module DStA6a_2h1 (file-time rule) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_2h1.
Import DStA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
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
Local Abbreviation SP := (sp - 240).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4480) 4480.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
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
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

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
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

(* both: the stops of the stored walk: DStA6a_1's two (+0x170 the back edge's test, +0x174 the loop head), the loop
   head's inner block heads (+0x1cc after the avail_out test, +0x244 len known, +0x28c the break test, +0x2a8 the
   block), the trip's join +0x588 and the loop's exit +0x708, and the callees *)
Definition dsCB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x170)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x1cc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x244));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x28c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2a8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x588)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf] [].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(*             (AU speed helper; ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and
   ob_sc .. ob_acc word for word from the placed                            ; run_gen_open = run_gen with symexF_open
   and without its tail; ob_side = the tail on a side goal; the openers for goal-range sentences *)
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
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac ob_side := side_closer.
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac rg_open :=
  cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac rg_rest :=
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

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

Lemma cell_write_same_eq : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4 by lia; reflexivity
        | rewrite mod8_off by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | lazymatch goal with |- context [ds_pending_buf_size ds - 5 <? ds_w_size ds] =>
            destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds));
            repeat (rewrite (szwrap_small 32) by lia); lia end
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 240, HB1 : sp - 240 + 240 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSTORED_FRAME6a in H.

Lemma wbytes_localA : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FR6a, DSTORED_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSTORED_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localA; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Abbreviation FRMSA := (DStA6a_1.FRMSA sp).
Local Abbreviation SPLA := (DStA6a_1.SPLA S ds flush sp).
Local Abbreviation HREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.HREGSA S sp).

(* the facts a run reads: DI and AF on the run's memory, the frame's spills, the loop's registers *)
Local Ltac open_m HDI HAF HSPL HRG :=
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L48 & L56 & L32 & L24 & L40 & L72 & L120 & L88 & L128 & L16 & L64 & L96 & L104 & L8
                      & L80);
  unfold cell in *;
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2);
  let U := fresh "U" in pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U;
  pose proof (ubt_S1 _ _ U) as US1; pose proof (ubt_S8 _ _ U) as US8; pose proof (ubt_strm1 _ _ U) as UT1;
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; clear U;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

(* a lw-loaded value compared unsigned: for values >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.



Lemma hdrb_rngA : forall b, 0 <= b <= 16 -> 5 <= (b + 42) / 2 ^ 3 <= 7.
Proof using . intros b Hb. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

(* both: the loop-head registers as pins (DStA6a_1.HREGSA): s0 = S, s8 = SHB, s2 = sh(S), s1 = S + 152,
   s4 = sh(S + 152), s9 = S + 16, s10 = S + 40, s3 = 65535, sp = SP *)
Definition PHA : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 16)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 40)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 65535); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)].

(** * +0x174: the loop head (both): the shadow of bi_valid (address from SP + 104) and of s, then s->strm (UBSan: not
    null +0x190, aligned +0x198), the shadow of strm + 32, bi_valid (address from SP + 96) and avail_out; have =
    (bi_valid + 42) >> 3 (`srlw`); s11 = 1; avail_out <u have ? +0x708 (out) : +0x1cc. a1 = strm, a3 = avail_out (lw),
    a4 = have *)
Definition lhA_pc (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdrb X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x1cc)) : word).

Lemma lhA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X <= 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (lhA_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdrb X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 27]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  ltac2:(KReplay.run1z (kr_t_DStA6a_2 ()) [] "#8UNp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008PS1Ef2f1f0O<g00:1S1F!s]:Q1DQ1Ef2O8g00;LS1G!sO%!sF$5flush!sN$f3O5g00<eS1H!sH&spf6O3g00>@S1Ig00>[S1Jg00?7S1Kg00?US1Lf4O1O2Q1JQ!s2%g00A7S1MQ!vF%NO2O2Q1I!sG$Kg00AUS1Og00C8S1Pf5!v=%QO2g00DVS1RQ1Qg00E2S1SQ1M!wH/T!s6$!w?$UO2S1VO2O2f5Q!v]H!u~&8f7f6O<Q!uF$EOS1Wg00FVS1X!t;'!s%21!s/-!s%5!sA+!tq&YO1S1ZO1S1[O1!s$/S1\!s71!s;%]!tD:!s{%\O1S1^!s\5_!tz=!sT6`g00H1!v5=O6S1a!vZ1g00IIS1bg00IfS1c!sV$O1!tE$!{n$dO2S1ef8f7O;!vj%KKS1f!wNM9f8g00LcS1gf7!yK$NCS1h!s2&OaS1if7O1Q1Pf7O1O?!t3%Q?S1jg00QYS1kg00R7S1l!sN%l!tr&O3!z'$jQ!sG$SWS1m!sG%m!sG-jQ1kQ1c!s?%!uT'O3O2O2!zG$U:S1nQ1>!s%$Ig00UTS1oQ1Xp,3RNGg00VbS!uQ$fxf<g00WiS1qQ1<!w_-!y:52!s54!sM+!vs$rO1S1s!w{%tO1S1u!x5/v!xH5wg00XLS1xO3S1yf:g00XhS1zO5Q!tk'0g00ZBS1{f9O1f:Q1zO5O4!vA$!~E-0O3S1|!vW'=g00[fS1}f0Q1qQ15!uL$!tw%!{G$~O1S20O1Q!tH$21!vR$\mS22!sP$!{r%23O3S24!s{+Q!sv54O1S25!sn+6O2Q22g00^7S27p,1p!so%8O3S29!so<~!sg+:O2S2;!sj%_CS2<Q1UQ1OQ1Pf9!vR$2!y6/!so4!wT+!u7&=O1S2>!t++?O2S2@!t+%`QS2A!s{&3Q16Q15O1S2BQ!z]$anS2Cg00bNS2D!wI$c[S2EQ2B!t<1!uv$F!t/&Q!sG%26Q!sP3Z!sH2:!s/'?!s/'1g00d;S2GQ2B!{/$!s$+S2H!wd$d[S2IO3S2J!ur,2f1O2S2KQ1}f>f1O2O3!#:?$i201rpB1120!{y%!s$%i211RpB0121O2f0Q1WQ1XQ1]Q1_Q1`Q!#3K2Q1ef:f9O;!w7$!~zN<f;Q1gf:O1Q1h!s,%i!s,%Pf:!~k&!}z'l!s?%!~\6Q1m!sB%!~W7:!~W7!tvS=f<Q1gf;!tv%!s,$i!s,%Pf;!tv4;!tv>;!tv;;!tv5Q!#4H,Q!#4C,!~Q+@Q1yf>Q!~e1Q1{f=O1!s>&!~`&!~P$!}Y%!|n/!|Q$Q!|L/=!|L7!{r$Q2A!sD&3!zH$!yu'!yl%B!yx%L!yo'!yj5!ye/!wAN?f>Q1gf=!wA%!s,$i!s,%!t{%!wA1>!wA>>!wA;>!wA7!s{-?!s{>?!s{;?!s{3!x<DDQ1yfB!x<6AO1!s>&!x<SA!x<@A!x<<F!#3&-!x9A!vC'A!vC>B!vC;B!vC5!s]-C!s];C!s]1!vxDHQ1yfF!vx6EO1!s>&!vxSE!vx@E!vx<J!vxSmfE!u};F!u}1g00e;!#7NCHfGf=!#G=&fFS2M!sY/f!#>i%1pfGO8!sK%gWS2NQ1X!sB%fG!vI$g00hgS2OfGO1!s5%jDS2P!sM'p!sM,kSS2Q!tY+fH!vO$g00l`S2R!sz%g00mjS2S!vj%2RfHg00o8S2T!#>Y$Q1eO3Q1=g010KS2U!uy$A!sw&0O1g010dS2VQ1@O1S2WO3O1S2XQ!sP'!w<$1Q!s?%!#;?&21x!wF$!wD-!~X'!v22I!v2+H!v2$Q!v,%!s=$fH!yP%2OfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!{qDMQ1yfK!{q6JO1!s>&!{qSJ!{q@J!{q<O!{qL!wV2K!wV+J!wV/L!wV$K!wV+K!wV/L!sV$K!wV5L!wE+L!wV3L!wVAN!wVH!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!yBDQQ1yfO!yB6NO1!s>&!yBSN!yB@N!yB<S!yBM!w4$O!w4$N!w4+O!w4/P!w4$O!w45P!v{+P!w43P!w4AR!w4F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!xcDUQ1yfS!xc6RO1!s>&!xcSR!xc@R!xc<W!xcMOfR!vw/!v@$fS!vw5T!vf+T!vw3T!vwAV!vwD!tK'U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xBDYQ1yfW!xB6VO1!s>&!xBSV!xB@V!xB<[!xBM!vk$W!vk$V!vk5X!vZ+X!vk3X!vkAZ!vkB!t61Y!s}+Y!t63Y!t6A[!t6>!wyD]Q1yf[!wy6ZO1!s>&!wySZ!wy@Z!wy<_!wyM!vV-[!vE+\!vV3\!vVA^!vV@!sh$]!sy3]!syA_!sy<!wODaQ1yf_!wO6^O1!s>&!wOS^!wO@^!wO<c!wOMRf_!vA3`!vAAb!vA>!sf$a!sfAc!sf:!w#DeQ1yfc!w#6bO1!s>&!w#Sb!w#@b!w#<g!w#Oc!v-Af!v-:fV!#XMOffeQ1gfdO1Q1h!s,%i!s,%Pfd!#jM'11FS2YQ1Xffg012OS2Z!ti'!#e|$g013]S2[g014<S2\!s8$4[S2]Q1kQ1gfeO1O2g0163S2^!s:/O7!w6$!t'+7KS2_!t''TQ2[!s%$\O1O1S2`Q!sw&h!sc%Q!sr&h!sr98WS2a!sr-!se+i!se1i!se-g019cS2b!sj$Q!#gc&!v[&1SQ1P!sS$6!sQ%;4S2c!sQ$!sH$!sD'4!sD%<CS2d!sA23!sA%=fS2e!wmMgff!sg'<g01?BS2f!sK$!vf&!uy&!uA&!sQ'5!yt/!|7DjQ1yfh!|76gO1!s>&!|7Sg!|7@g!|7<l!|7M!x[$hQ!zO3!yL'!x`'g!t<$!x`+!s5&!yG/iQ!z60!z%-h!z%1h!s`6!y|:!s`0i!s`0b!s`&!yw7h!yw&Q!yr%i!yW+h!yr&Q2d!s<2!#7+$!yhNjfi!sb'<Q!yc-h!yc%!s,$!u$$!sL'!yc2!us'j!vU<i!vU1i!vU3j!vU<!s`0i!s`0b!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}8NnQ1yfl!}86kO1!s>&!}8Sk!}8@k!}8<p!}8Rl!xu<k!xu1k!xu3m!xu<l!xu1l!xu3m!xu9l!xu1m!x_+l!xu-!s<1!xuTnfm!sb'!xu0l!xu%!s,$!u$$!sL'5!|J7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!{fLrQ1yfp!{f6oO1!s>&!{fSo!{f@o!{f<t!{fRp!x9<o!x91o!x93q!x99p!x91q!w{+p!x9-!s<1!x9Trfq!sb'!x90!u<$h!s,%i!s,%!sL%5!{&0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$i!s,%!sL%5!zFJvQ1yft!zF6sO1!s>&!zFSs!zF@s!zF<x!zFM!wU$t!wU9s!wU1u!w?+t!wU-!s<1!wUTvfu!sb'!wU0t!wU%!s,$i!s,%!sL%5!yb-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$i!s,%!sL%5!y:HzQ1yfx!y:6wO1!s>&!y:Sw!y:@w!y:<|!y:M!w,$x!vo+w!w,-y!s<+x!w,Wzfy!sb'!w,0x!w,%!s,$i!s,%!sL%5!xj+dfz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$i!s,%!sL%5!xOF~Q1yf|!xO6{O1!s>&!xOS{!xO@{!xO;p+01A!xRMdf|!vm+{!vmW~f}Q1Pf|!vm3|!vm%!s,$i!s,%!sL%5!x7&!t2Mp+01@f~Q1Pf}!t53}!t5%!s,$i!s,%!sL%5!wzCp+01CQ1y!vO$!x$5!tC$O1!sD,!x-R!sf&!x1=!sG,!x4:E!x4M!vjQB!uK&!tr+!$&_$1@[S2g!sG$O1Q1I!sz&!s6+Q2Qg01B9S2h!t1@!t#&AO1O8!w'$!si%!yp%R!s3$g01CRS2i!s\'O2S2jQ1DO!#]P2p+01D!#jA@!x{,!ty+h!s0+i!s0+P!s0&!y/IG!y/&E!y/9D!y/%E!y/[D!y/CD!y/?I!y/I!sF%f0Q!xC%D!xC2E!xC'Q!x>ID!x>'F!sd%!x>-EQ!x+=G!#oGB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#lA>!yd1F!yd+F!yd+F!yd+F!ydKK!yd&I!yd9H!yd%I!yd[H!ydCH!yd?M!ydQ!wu,H!wuRH!wu'J!ud$!wu/I!wu>K!#q8B!tNKI!tN'K!tS$!tN/J!tN>L!#nJ<!yC1J!yC+J!yC+J!yC+J!yCKO!yC&M!yC9L!yC%M!yC[L!yCCL!yC?Q!#4%R!wcKK!wc'!yq$L!wc/M!wc>O!#s/Ap+01N!sf>P!#s/:!xI1N!xI+N!xI+N!xI+N!xIKS!xI&Q!xI9P!xI%Q!xI[P!xICP!xI?U!xIS!v{$P!v{>S!v{IQ!v{+Q!v{+Q!v{+QO1O5g01Co!#@rB!$g<'ra!#A#-,2HHO<!v/$!$fL$D!sD$O2Q1J!sN&SQ!$e{%!$^;&!$Y:$kO1S2lO1S2mO1S2nO2S2oO2S2pO2S2q!sy-Kp,1SO2S2rQ1Jg01EQS2s!#SU$M!$cr3!s+-25O1S2tO1S2!$^s,!s$%S2vO2S2wQ!tB%xO2S2y!tB'RQ1K!#o,'!uA$Q2s!#o>,b!uH$!$L0'2S2zO2!sp$O2S2{!u1/!#eb'!sm,!#es&!s[0|!s[1a!s[3a!tJ1m!tJ-}!sm-~!sm1T!sm3!#ze,!s[+30!s[1!$_K&2S31!s^'!s:&!w702>O1S32O1S3!$^Z$34O2S35!vq%36O2S37!t%/g01EnS38!ym$!td-!s8+Q2sg01G:S39g01GZS3:Q1kg01H:Q1P!ui'!th$;O1S3<!}T&!s?/=O2S3>!uR+?!tL/I[S3@!tL-R!tL$!s8'!#a^$g01Jf!s{3AO2S3B!s{+CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3J!#5z%qQ3J!#4kFX!#4k%V!#4k8U!#4k$V!#4kZU!#4kBU!#4k>Z!#MBL!uf%IQ2yQ3I!uoG\!uo&Z!uo9Y!uo%Z!uo[Y!uoCY!uo?^!uoM!uf%IQ2{Q3H!uoG`!uo&^!uo9]!uo%^!uo[]!uoC]!uo?b!uoM!uf%IQ2|Q3G!uoGd!uo&b!uo9a!uo%b!uo[a!uoCa!uo?f!uoM!uf%IQ2~Q3F!uoGh!uo&f!uo9e!uo%f!uo[e!uoCe!uo?j!uoM!uf%IQ30Q3E!uoGl!uo&j!uo9i!uo%j!uo[i!uoCi!uo?n!uoL!uf&IQ37Q3D!uoF20!uo&n!uo9m!uo%n!uo[m!uoCm!uo>22!uoM!uf%IQ3?Q3C!uoG4!uo%22!uo821!uo$!sD&!uoU21!uoB!sG&!uo:6!uoM?Q3Cg01LE!#GEdJQ1KQ1E!#A+$1EQ1DO2O2g01M`!t'i!sN'O2S3KQ1J!s6'Q1M!$yL$3LO2S3M!tC$O?!tC]A!tC'g01P\S3NQ2j!#Ig92tO1S3OO1S3PO2S3QO2S3R!tP$R6!tPU!%/==1Q18O1S3S!xh$!s$0S3T!u00g01SYS3UQ!#dQ&3TO2S3V!s-&W!{P$Up,1Sg01U1S3XO2S3Y!s=%!#I}+2zO2S3Z!s='!#IM-S3[!s='!#I/&2}O2S3\!s='!#HW-S3]!s='!#H6%g01V;S3^O2S3_Q3U!#GI,!#F_$`O2S3aO2S3bO2S3cO2S3dO2S3!su$f!#ES$3WQ3f!}dG<!}d&:!}d99!}d%:!}d[9!}dC9!}d?>!}dM!uf%IQ3YQ3e!uoG@!uo&>!uo9=!uo%>!uo[=!uoC=!uo?B!uoM!uf%IQ3ZQ3d!uoGD!uo&B!uo9A!uo%B!uo[A!uoCA!uo?!$yIL!uf&IQ3[Q3c!uoGH!uo&F!uo9E!uo%F!uo[E!uoCE!uo?!$x@L!uf&IQ3\Q3b!uoGL!uo&J!uo9I!uo%J!uo[I!uoCI!uo?N!uoM!uf%IQ3]Q3a!uoGP!uo&N!uo9M!uo%N!uo[M!uoCM!uo?R!uoM!uf%IQ3_Q3`!uoGT!uo&R!uo9Q!uo%R!uo[Q!uoCQ!uo?V!uoM_Q3`!sv$Q!%KV<!#=x$+02T!%#q%1WIS3gp+02UO!%#\$1XgS3hQ1X!s;$p,1SQ3X!un%!s=,!#=t/!sB4_!sB>!#=~,!sB4!#>',!sB4!#_@&3^!wJ&k!s%$J!#>1+f1O2S3i!#^k$!%<N%3jQ3>O2S3k!#c4$f2O2S3lg01Z;S3m!t,&Zf4f3O4!w'%S3n!w4+000i234len'!wB$3i242P!s2%4!vL%[NS3o!tu,!$#3&EO2S3pQ2i!w9%O2S3qO!sY&\eS3r!w9,!uA-@!uA0s!s:$jQ3BO2S3tQ!tg1!t_%!tY/^HS3u!we5!z5$!s?+!$_G0!s?,!#Ap/3!#fZ%!#`_$v!sK&V!#a:,3A!zS'!zM/!s$1!}3GY!}3&W!}39V!}3%W!}3[V!}3CV!}3?!$phL!|Q%W!x>%!zu+X!|L9X!|L>X!|L>X!|L>X!|L>X!|L;3iQ3kQ3lQ!{p+]!{p1w!z/>Q!{]+XQ3pQ!{E&Q!{@%X!{@/3sQ3tQ!ssBu!v853!s?0!zw9X!zw3!zl+Y!zlT!vQ-Y!x$9Y!x$>Y!x$>Y!x$>Y!x$>Y!x$M^!x$1x!x$HY!x$5Y!x$6x!x$EY!x$;Y!x$;Y!x$<Z!x$P!#3lF]!#3l%[!#3l8Z!#3l$[!#3lZZ!#3lBZ!#3l>!$x[L!y-+[!z]9\!z]>\!z]>\!z]>\!z]>\!z]Ma!z]1y!z]H\!z]5\!z]6y!z]E\!z];\!z];\!z]<]!z]R!vO-]!wg>]!wg>]!wg>]!wg>]!wgMb!wg1z!wgH]!wg5]!wg6z!wgE]!wg;]!wg;]!wg<^!wgN!#3DFa!#3D%_!#3D8^!#3D$_!#3DZ^!#3DB^!#3D>c!#3DT_!zD>`!zD>`!zD>`!zD>`!zDMe!zD1{!zDH`!zD5`!zD6{!zDE`!zD;`!zD;`!zD<a!zDP!vM-a!wI>a!wI>a!wI>a!wIMf!wI1|!wIHa!wI5a!wI6|!wIEa!wI;a!wI;a!wI<b!wIL!~eGe!~e&c!~e9b!~e%c!~e[b!~eCb!~e?g!~eUc!y~>d!y~>d!y~>d!y~Mi!y~1}!y~Hd!y~5d!y~6}!y~Ed!y~;d!y~;d!y~<e!y~N!vK-e!w'>e!w'>e!w'Mj!w'1~!w'He!w'5e!w'6~!w'Ee!w';e!w';e!w'<f!w'J!~%Gi!~%&g!~%9f!~%%g!~%[f!~%Cf!~%?k!~%Ug!y`>h!y`>h!y`Mm!y`040!y`Hh!y`5h!y`5!ssBu!tx&!y`9h!y`;h!y`<i!y`L!vI-i!ve>i!veMn!ve11!veHi!ve5i!ve61!veEi!ve;i!ve;i!ve<j!veH!}EGm!}E&k!}E9j!}E%k!}E[j!}ECj!}E?o!}EUk!yB>l!yBL31!yB12!yBHl!yB5l!yB62!yBEl!yB;l!yB;l!yB<m!yBJ!vG-m!vGM2!vG13!vGHm!vG5m!vG63!vGEm!vG;m!vG;m!vG<n!vGF!|aF31!|a&o!|a9n!|a%o!|a[n!|aCn!|a>33!|aUo!x|M5!x|14!x|G30!x|430!x|64!x|D30!x|:30!x|:30!x|;31!x|Fg01_c!#38&g01aDg01a_!s8'!|d$g01c8!s83dM!s\-eXQ2Eg01g5S45g01h?g01iIQ1<g01ioO2O1Q2GQ45O1O3!vD$g01kC!sw%1g01lc!s2&!td%fIO3!uZ$g01nBS46!t:-oJS47!%Q]&!s%/`O1S48O1S49O1S4:O1S4;O1S4<O1S4=g020aS4>O5Q!sv,Q4>Q!sA$28S4?!$}-&!sF+2Q47Q4=Q!s\12!s\%Q4?O!$cyF36!|\%34!|\833!|\$!sD&!|\U!$Zu$!|\>!sG&!|\:8!|\L!uv+4!v485!v4-!vD%!&K6:!v2$O5!w007Q2s!#{F+!$?$02kO1S4@O1S4AO1S4BO1O1S4CO2S4DQ34O2S4EQ4=!$B9'!t%64D!s|-ZO1S4FO1S4GO1O2S4HQ4=Q!$c452!sK$IO1S4J!tC%KO2S4L!t0=!w3$2S4M!sx%g023KS4NQ4L!$e90!$_r$4OO2S4PO2S4Q!$An<!s%;1!s%?2!$Jt$!s$0S4RO1S4!$B[5!sJ/T!s,%UO2S4V!u`;!sD$W!vU1!vq%XO2S4Y!s^:!sD%Z!s^%Q4NQ4YQ!uv%[Q!t@%\!vz=4JO1S4]O2S4^!sh$<Q1Ug023hQ!$a@04_!xqD2Q1rO1S4`O1S4!$W3%S4b!xv4!y8$1S4cO2S4d!tj>B!sh%e!y`8!wX%!v=$f!w1+2S4g!tvF25!sX/hQ4=!ti'R!ti%i!skA;O1S4j!sd%k!w?-g!w?&l!w?&m!sm;NO2S4n!tF&2=O1S4o!tA>!t>$pO2S4q!|d:!$lo-!$lb$S4rO!zD/2S4s!yX;!wP$t!w,;!s+$4!xI$!&MY-4vO2S4w!y,G~O1S4x!s^'yO2S4z!vU-w!vU&{!vU&|!sz>8O1S4}O2S4~Q4=Q!vU$!uG5KO2S50!t1$CQ1kg025JS51Q2ig025g!{?&Q3LO2S52!$o8-Q!s5/n010!s#$20000S53!%\/0!s$3!#:WF;!#:W%9!#:W88!#:W$9!#:WZ8!xZ%!#:W<!sG%!#:W9=!#:WT9Q!#8v>:Q!#8V$!#8,3:Q!#7u$!#5d3:Q!#5Y$!#5E3:Q!#5:$!#4|3:Q!#4i$!#4P3:Q!#4'$!#3j3:Q!#3Z$!#323:Q!~k%!~^4:Q!~F%!~04:Q!}}%!}u4:Q!}b%!}'4:Q!|x%!|H4:Q!{{%!{e4:Q!{R7:Q!{G%!zSE!sq-;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV;;!wV8;!wVH!#3%F?!#3%%=!#3%8<!#3%$=!#3%Z<!#3%B<!#3%>A!#3%T=!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z3;>!z38>!z3J!so-?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;;?!w;8?!w;F!~FG!%OL%3!%OL83!%OL$3!%OLZ3!%OLB3!%OL>3E!~FUA!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp;B!yp8B!ypH!sm-C!vx;C!vx;C!vx;C!vx;C!vx;C!vx;C!vx;C!vx;C!vx;C!vx;C!vx;C!vx8C!vxD!}hG!%T,%3!%T,83!%T,$3!%T,Z3!%T,B3!%T,>3I!}hUE!yU;F!yU;F!yU;F!yU;F!yU;F!yU;F!yU;F!yU;F!yU;F!yU;F!yU;F!yU8F!yUF!sk-G!v];G!v];G!v];G!v];G!v];G!v];G!v];G!v];G!v];G!v];G!v]8G!v]B!}2G!%WS%3!%WS83!%WS$3!%WSZ3!%WSB3!%WS>3M!}2UI!y:;J!y:;J!y:;J!y:;J!y:;J!y:;J!y:;J!y:;J!y:;J!y:;J!y:8J!y:D!si-K!vB;K!vB;K!vB;K!vB;K!vB;K!vB;K!vB;K!vB;K!vB;K!vB8K!vB@!|TG!%Zd%3!%Zd83!%Zd$3!%ZdZ3!%ZdB3!%Zd>3Q!|TUM!xw;N!xw;N!xw;N!xw;N!xw;N!xw;N!xw;N!xw;N!xw;N!xw8N!xwB!sg-O!v#;O!v#;O!v#;O!v#;O!v#;O!v#;O!v#;O!v#;O!v#8O!v#>!{vG!%^9%3!%^983!%^9$3!%^9Z3!%^9B3!%^9>3U!{vUQ!x\;R!x\;R!x\;R!x\;R!x\;R!x\;R!x\;R!x\;R!x\8R!x\@!se-S!ud;S!ud;S!ud;S!ud;S!ud;S!ud;S!ud;S!ud8S!ud<!{@GW!{@&U!{@9T!{@%U!{@[T!{@CT!{@?Y!{@UU!xA;V!xA;V!xA;V!xA;V!xA;V!xA;V!xA;V!xA8V!xA>!sc-W!uI;W!uI;W!uI;W!uI;W!uI;W!uI;W!uI8W!uI:!zbG[!zb&Y!zb9X!zb%Y!zb[X!zbCX!zb?]!zbUY!w~;Z!w~;Z!w~;Z!w~;Z!w~;Z!w~;Z!w~8Z!w~<!sa-[!u-;[!u-;[!u-;[!u-;[!u-;[!u-8[!u-8!z+G_!z+&]!z+9\!z+%]!z+[\!z+C\!z+?a!z+U]!wc;^!wc;^!wc;^!wc;^!wc;^!wc8^!wc:!s_-_!tk;_!tk;_!tk;_!tk;_!tk8_!tk6!yNGc!yN&a!yN9`!yN%a!yN[`!yNC`!yN?e!yNUa!wH;b!wH;b!wH;b!wH;b!wH8b!wH8!s]-c!tP;c!tP;c!tP;c!tP8c!tP4!xpGg!xp&e!xp9d!xp%e!xp[d!xpCd!xp?i!xpUe!w,;f!w,;f!w,;f!w,8f!w,6!s[-g!t5;g!t5;g!t58g!t52!x:Gk!x:&i!x:9h!x:%i!x:[h!x:Ch!x:?m!x:Ui!vj;j!vj;j!vj8j!vj4!sY-k!sr;k!sr8k!sr0!w\Go!w\&m!w\9l!w\%m!w\[l!w\Cl!w\>41!w\Um!vO;n!vO8n!vO2!sW-o!sW8o!sW-!v~F43!v~%41!v~840!v~$!sD&!v~U40!v~B!sG&!v~:5!v~T41!v4742!v4-!vu%!'ju,!t8$!tn/!tK%6!'fY%4}!'h#$54O2Q22p,1S!uE1!sU2X!sU&5!sU$Q4UO1S56!sW=1MQ4`O1S57!s_&8!s_%2sQ4Np,1S!$FC$59!$FC$5:O1S5;!sv@1rO1S5<!sv&=!sv'!$HP-tO1O1S5>O2S5?O1S5@!tpAIO1S5A!sx&B!tp-Q5?!to&C!to$O1S5D!tlA[O1S5E!sr&F!tl1N!sh%G!t\AxO1S5H!sh&I!sh04]!sh%J!tRAsO1S5K!sh&L!sh%1MQ4SO1S5MO1S5NO3!sd9T!s\&O!xO&DO1S5P!'hl&!s$'!}3G8!}3&6!}395!}3%6!}3[5!}3C5!}3?:!}3L!vD/8Q!|6B9Q!|$$!{x79Q!{b$!{C79Q!{,$!zd79Q!zN$!z379Q!yu$!yd79Q!yN$!y=79Q!y#$!xo49Q!xa$!xY7!sg1:!uY=:!uY=:!uY=:!uY=:!uY=:!uY=:!uY::!uY9!{2G!%uH%4!%uH84!%uH$4!%uHZ4!%uHB4!%uH>4>!{2X<!x6==!x6==!x6==!x6==!x6==!x6==!x6:=!x6;!se1>!u<=>!u<=>!u<=>!u<=>!u<=>!u<:>!u<7!zJG!%y{%4!%y{84!%y{$4!%y{Z4!%y{B4!%y{>4B!zJX@!wq=A!wq=A!wq=A!wq=A!wq=A!wq:A!wq9!sc1B!tw=B!tw=B!tw=B!tw=B!tw:B!tw5!yhG!%}t%4!%}t84!%}t$4!%}tZ4!%}tB4!%}t>4F!yhXD!wT=E!wT=E!wT=E!wT=E!wT:E!wT7!sa1F!tZ=F!tZ=F!tZ=F!tZ:F!tZ3!y-G!&%3%4!&%384!&%3$4!&%3Z4!&%3B4!&%3>4J!y-XH!w7=I!w7=I!w7=I!w7:I!w75!s_1J!t==J!t==J!t=:J!t=1!xLG!&'h%4!&'h84!&'h$4!&'hZ4!&'hB4!&'h>4N!xLXL!vr=M!vr=M!vr:M!vr3!s]1N!sx=N!sx:N!sx/!wjG!&,c%4!&,c84!&,c$4!&,cZ4!&,cB4!&,c>4R!wjXP!vU=Q!vU:Q!vU1!s[1R!s[:R!s[,!w0G!&-|%4!&-|84!&-|$4!&-|Z4!&-|B4!&-|>4V!w0XT!v8:U!v8,g027Qp!&G>R!&F^'HO<g028l!s\'O2g02:E!s5'f0O!&%x%p,1S!sC$;_!sC+1!te&kg02=9S5!'yF$4}O2S5RQ1K!tl$=Y!sV+2!ss'!%;I'!sx$?6!sH+3!sx'Q5Q!%;n+!sx%S!sx'@S!sV+4!sx,T!sx-An!uo&3HWF!z/&J!$}1+4jO1O1S5TO!+8e-!&M}$!s5'!$}_0!s%'5!$2<$!sd$U!s,%V!y+$2g02CC!tD;3O!+5c-2!u%$!+R++!%1B$NO2S5W!sq&DXS5X!xD^Q2\!'^C&g02F6S5Yg02FaS5Z!sA-!tX&K!tr'O2S5[g02G9S5\g02G^S5]!wS$ZQ39Q1Rg02H=S5^Q2\Q1Kg02H_S5_Q1kQ1KO2S5`!'_`'!ul'!sD&!t-,a!z/$I9Q3;O1S5b!&RE%3<O2S5cg02I^S5d!%,%'5e!sG&4gO2S5f!s4'!sB$g!s4'lO!%I|/S5hg02JOS5i!y[3jQ!&na$1K!s7&k!s4&5SO2S5l!sm1mQ5i!{:-nQ2rQ!sX,RO2S5o!sX1pg02K@S5qQ1TQ4OO2S5r!w''TO2S5s!tL'O!wD+!uC%t!so1u!sN&!s\%vg02KhS5wg02LDS5x!t,%f1O3pB0000i252HapB0125S5yQ5vQ5wQ5g!#3w,5S5zQ!tg%2nO2S5{Q!t\+2n!t\+2o!vk3|!st'!tD$2n!tD,!t>'}!sH&!ss&!sh/!sF$~Q5d!#gQ+60!vf$!x+'59!t?261Q5d!%/D'62!vP'wO2S63!s_,4{!s_34!uV&3!s_$5!uV,3P!uV+3Q!s\36!uV03P!uV467!uV0!sh0!sF$8!tF&1UO2S69!tF,1U!|r,V!tF3:!tF01U!tF5;!tF0!sh0!sF$<!vG$L!vG&=!v6'LO2S6>!vG-!ui4?!s_$!%;6%6@!sN'YO2S6A!s_-[!s_3B!u`'NO2S6C!u`-N!u`+5W!s\3D!u`1N!u`5E!u`0!sh0!sF$FQ5d!#l9'6G!sN'?O2S6H!yb-C!tI3IQ2Gg02LhS6JO1g02MTS6KQ!s3&N4S6LQ1k!s3%RS6M!s3'O0S6Ng02OTS6O!s;'P?S6Pg02P^S6QQ6Qg02Q>S6Rg02Q^S6S!#;Q$RIS6T!#5k'6Ug02RlS6VQ!s<&!#5c'6WO4g02SSS6XO7g02T3Q!t;&Q6RO2S6Yg02TUf0f2Q5_Q2Cg02UGS6ZO2S6[Q1j!s9&gf0f2O2Q6ZO3dg02VS!tM%f1O3O4S6\i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5[f0i297__arith!s<$9i2:8__sat129!s8$:i2;!s8&30!s8$;i2<!s8'1!s8$<i2=!s8'2!s8$=i2>!s8'3!s8$>i2?!s8'4!s8$?i2@!s8'5!s8$@i2A!s8'6!s8$Ai2B!s8'7!s8$Bi2C!s8'8!s8$Ci2D!s8'!u&%Di2E!s8&4!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L4cstr!s4$LO4Q5YQ5Z!'t_+[Q4=O1S6]!|\&!#<5&<O2S6^Q5\Q!#=$0Q5^!#<b4aQ6]Q5<!#<k%!sb%_O<Q5bQ5cQ5eQ5hQ5jQ5mQ5nQ5pQ5rQ5uQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q62Q64Q65Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q6?Q6@Q6BQ6CQ6DQ6EQ6FQ6GQ!}2$!|x$Q!}$&Q!|{&Q!|v&Q6N!{W,PQ!|b$Q6RQ!|X$Q6WQ!|C+!u;%`O4Q6XO7Q6YQ6\!vb$!vv%!xn%8Q6^f!xC%!z_&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$LO4O@g02W2S6ag02X?S6bg02X[S6c!%Yr$O2S6dQ2\g02Y;Q3Tp!#}y'!#C`/O6S6eg02ZTS6f!%ZT%1KQ1KO4S6gO4S6hQ6bQ6d!xh+6eQ!s?%iO2Q!#Dgc4;!zT'\Q4;!#DS/YO1S6jO2S6k!zJ:\Q1KQ5`Q4;Q6j!z@&!sX%l!z@~!z@{U!z@,!u;%m!z@Dk!z@~!z@D!x#&4;Q!#3H&6j!|J&n!ww9!wn%6l!#39%!#3-~!#3-{m!wl$!~{En!wa~!waDS6oO@Q6aQ!}t+4;!}o,p!}oe!~j&!}t,!s7+!#9B0!{/%q!#9BK!y8'!#97~!#97~!}jFq!}j~!}jE!y/+iQ6!#Yw$[4p+04!#Y_'p+04^p+04C!$8C-_!$3['KO2S6rQ4=!#YN+5g02\N!u{$rQ1k!s\,af0!sO1i2M1zpB012Mf0p,1Sg02\jS6!t&$O1O6!sb,`!#O&$!t52]K!+^?-!t2$!u//!s8$EO9!tQ-Q4wQ49Q1L!sF$!sm&^]!sE&b!t,+!{a&1S!#_i%!'7O$3]O7!ss,bQ!'D\/UO2S6t!t+$O!s\,!t1&`0!tB&!&:@$4]!#ZC'3LQ4NQ2s!sF,!#[F%!%^b$S6uO2!#KB%v!#[o$6vQ4o!#ZL%aWS6w!t?,c!sY%x!sy0cO1Q!sl-y!s_$b9S6zQ1RQ6xQ6y!t#&yQ6xO2Q51!s<'O3Q51!t,,d!t,%{!t,0d!t,/O2Q2CQ!t$%!s]+e!s]%|!s]0e!td1}!tQ&}Q6|O!#iUG!$Jt%4!$Jt32CQ1=f2Q!,,f2!%bc,!#_E21Q1!'ML3!s$,S6~!$:7$70!s{41!s{-1Q!,,z57!,%t%72!%]10!u1,!#g8Uh!t%%3!#g;8!w,/h!w,&S74!w0%75!#gQ<!$LzJ1!xM0!zf%76!tF0f!xM077!z3%]S78g02c>S79g02dLS7:!|\&hg02eXS7;p+04jg02fbS7<Q1kQ2EQ1k!}B$!s0$Q4D!s9'!'2R%!s=%!}@+!s5%!tU%g!s6,!t}'g!t}%=Q2GQ1kO!,+[/g02g?S7>!s0$hLS7?g02iUS7@O4S7AO3S7Bg02j_S7Cg02kmS7D!%w'6!s%X6]O1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]Q4y!%xS$m;S7^g02nIS7_Q7^Q7DQ!sO%`g02oWS7aQ4vO1O2S7b!#bH$7cQ7a!$H_$7dO2S7eO4S7fQ2EQ79Q7CQ7cQ4U!u^$\O1Q7aQ1KO1O4S7g!sJ%g030eS7hQ2Ig0323S7i!sL'!sT/j!sx-_Q7`!tL&k!t':l!sU'hQ6Zg032eS7m!s~7n!s~-`Q1KQ4=Q!xH+!v>%oO1S7pO1S7qO4S7r!t%,2IQ7mQ7q!sw/s!sE1ig033WS7tQ4OQ7qO2S7u!sU/v!uN1^!st'UO1O2!u[&w!u[:x!sb-]Q4c!u2$bO4S7y!uL04vQ49!uL&!u?%zO1S7{O4S7|!sP'!w#/qQ1U!sY-!sT$}O1S7~O4S80!vz24eS81Q7tQ4pg035WQ1UQ7~O2S82O2S83!uO'{Q7aQ6u!yU$84!uR%85O4S86Q2GQ79O1O3S87O3S88O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8AO3S8BO3S8Cg036eS8D!#3a&!$Up'Q4|fjg0389S8!#3R$|!~z$j!s2%f0O3!#?v$!#PM%4|O2Q5Q!sM$!#p:$bQ4}Q39!#Xz$8FO2S8GO2S8HO2g038WS8IQ4|Q8Hg039:S8JQ4w!#l2$8K!'cY&kQ4}Q1KO3S8LO1S8M!s<'wQ2s!t1&!%ps%!s_$N!tS&!s6'O!#7K+S8Pg039[S8!sF-R!#lL&!s4$S!#rl&KQ8!#lh%8O!sB$!#c7&S8Tg03:BS8U!sk,VQ1R!tv&2S8W!sk$!s7$!sk%JQ8O!sB$!sk,Xg03:iS8Y!sk,ZQ8L!uS&8N!ui$!sS'[g03;OS8\!sS,]!sS-OQ4w!sS,^!sd$!s=$1kQ8J!#pi18_Q!vb+!#8T+!vh-!sU2`O2Q5S!vc/aQ8!#xC28bQ!vY%5lQ1RQ5S!vQ2cQ8U!sY3dQ!vG/5S!vG%!#y5$!sa-eQ8Y!sa3f!us-`!vH0gQ8\!sT3h!sT,5S!#G:+!sZ+i!sk$!sC$!vO$!#sP+8j!vJ+!#<A$!vE,!sK-kO2Q5R!v@/lQ8!#|R,8m!v;'o!v;$R!v;2nQ8U!sT-o!v61R!v6&R!v62pQ8Y!s\-q!v1-k!v10rQ8\!sO-s!v+-Rp,1S!sP,t!sa$k!t:$kQ5Y!{r,2sf?!$[>$8uO2S8v!|#$uQ8HO2S8w!#Hn$!s<+!~\/!tC%xO2S8yO2S8z!~Y$<5S8{Q8vQ8w!s+$zg03<^S8|!s4$vQ5_p-0Q8v!#G{$\Q!#_C%RQ1kf!#nJ$!#S1$kQ1kg03=DQ1Rf1f0O2O1i2N1y!sJ$N!sP%S8}!tz$u!#4V%8uO2Q8HQ8yg03=bS8~!t-'!s%/S!t:0!s19!#l,$k!s~%g03>HS90!td+>kS91Q1S!tg&4O2i2O1m!sc$Oi2P1n!s1$PS92!vN$T!#|t&TO2S93Q8GQ8xQ!tl9b!tlFb!tl/Q!tg'Q91Q1b!tb,!t]%!tX'4!wz%!#7x&}O2S95Q8FQ4}g03?OS96!#W4%!s%%39Q39!tO:5]!sm&39f0O1!t9&2S9!&7p$}Q95O<OBOBS98O<O6!#W]&!#W?-!#W3:!#W#,!#u?$!yy$9!#wy,8x!#d@'8y!#st19!#wy08x!#u?39!#wy0!sh0!sF$<p-0!s%5!wq7kQ2EQ6Jg03@4S9=g03@`S9>!y:%AIS9?Q1kQ7JO2S9@Q!s?$Q!s:&IO2S9AQ!sS'B2S9B!s1&[!s-%C<!#tS&9C!s\'GO2S9DO3!s6&4=O2S9E!,N_%9Fg03CZS9G!s}+DFS9H!s1&oQ!xe+I!sf&2\O2S9JO3S9K!tm'B!s+$!t@+KO2S9LO3S9M!sH'D!sQ96]O2S9NO3S9O!ub04<O2S9PQ!tX$Q!tK,!$/$&O3S9QO3S9R!#KE+3EXS9SO2O2S9T!w+%Q9=!tG4@O3S9U!vx1HO2S9V!t{-!sT+EO3S9W!t1%Q!vD'Q!uq,L!s/'N!sx02`O2S9XQ!ts%Y!sf'!tl&Z!tl4!vG+!xM&Q9VQ9O!tE=!u,%LO2S9[!s:1EO2S9\Q!tB4]!tB4!u1+@!vB4VO3S9^Q9N!y='_!tS7!sU+[O3S9`!u0-!sF2\O3S9a!s='E!v4$!s$'!to+b!to-F!t=7!vB+\!s/'!yJ2:O2S9c!w:&d!t/4e!t/'Z!y3=AO3S9f!s='D!vy1FO2S9g!sT-PO3S9h!wl=@!ui-!wV3i!tS4A!v_=gO3!t<$!wS%j!t:7!{8+!zG+WQ9dO3S9k!tH2l!tH-!sqAg!s/'\Q!sl'!sn+!sk'i!vt7!x-A!w}2;O2S9m!w}&n!t{2o!s|'!y5+]!t?4T!s/4Z!sS4!se+o!sJ4i!v-UWQ!#4#+!v-2l!v7=e!uBOe!uB==Q!}F9`!tv4aQ!{n6p!t1=i!u<4!v2DWQ!wz4q!uy=o!u:La!s~5r!vU=!so+!~z+m!yu'8O2S9s!so+!tX4!v~5r!sJ=!uH+!uZ+!x^Gp!u/=e!#p:&!wm'!s$~!s$@!#qb&g03FDS9t!vc$!s+3g03FbS9uQ1kf4O2S9vf7!#r;&O4!s22!s^&!sS$!x-$w!sG/S9xO4f1!t25!sI'f7!sb&5O2S9yO4S9z!s|+!sJ37O2S9{O4S9|!tJ/!sR03!sR&6O2S9}!t}1O4O4!#tL&g03G@S9~!#tQ7!s=9g03GdS:0!#u+8!#uC?TQ!#BA&:1g03HHS:2Q6U!#uS%O6S:3Q2VQ6Q!#v5Ag03HoS:4Q1kQ25O2S:5Q:2g03IRS:6!sG%J5S:7Q1kQ:1Q!sP%11Q2>O1O2S:8O3!s;'[O2S:9O3!tS'8!tP+!v4P!$'+F:1!t3&S::!t4'g03JXS:;!szWg03K<S:<!uA&20O2S:=!#yA'!sc?:=!t_0!un^!wyJQ!w^$Q:5!xt'vO2S:>O3S:?Q:2!sE'!wx23O2S:@O3S:AQ:=!wkMg03KcS:B!vtU!tu22!tu$CO3S:DQ!w0+19O2S:E!w0I!sw%E!sw&34O2S:FO3S:G!sw$5!wI+!wGC!uE\g03LGS:H!s7$!yA%FO2S:I!tb'TO2S:JO3S:KQ!s-%L!tj$!uXJ!u?%K!u?+S:M!uBxL!vO0!sSBD!tc4N!tcC!swA9Q!#4[-S:O!uZZ!~JY!wV0S:P!wYG!|x&UO2S:Q!sa+RO7!tR:g03LjS:S!sB7f9O6S:T!tEFg03MNS:UQ!#8@'1!yv$VQ10Q3OO1O3S:W!t]+!s'$Y!{d\!vl^!y_'S:Z!ybH!va,[!va<Q!v\::O6S:\!t5H!v9,]O7S:^!v9s!tp:;O6S:_!}8H!v#,`!v#T<O6S:a!t5H!v#,b!}w%c!v#D!x{W!$Qh'2!s%O1!s%Q!$dy$!s$_S:dO2S:e!#5,/S:f!w/;=O6S:gO7S:h!vUZ:P!t&;>O6S:i!zWF!t#:Z!t#;?O6S:j!t#-!~=^!#<f$@Q:QO3S:k!vP+l!z;BkQ6VQ!#4m$:VQ1<O3S:!$<N&O7O8!s$;!$<j:i2Q4__x1pB012Qi2R4__x!#g7$Ri2S4__x!#yC$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__p!t0%Xi2Y4__p!t0%Yi2Z4__p!t0%Zi2[4__p!t0%[i2\4__p!t0%\i2]4__p!t0%]i2^4__p!t0%^!#fpM8Lg03N1S:!'to%S:o!#q&$f3!#sK'f7O2f5!#s=,:pQ!#yv,f7O2S:qQ1Rf7!#s7/Q!sr'Q2sf5Q4vO2!sz,3O2f8!sz/rg03NNS:sQ!'xt$5!#CT%tf6!#s_$2sf6!#Bo%u!t]$2Q!sS'Q2if5!#AO%v!s-$f7!s[+7!s[$Q:v!sY46!sY&w!s-&x!s\0!tM%yQ:w!s_$!v4%:Q1KO3!sl$!uu':O2S:z!s]&:!tp&!&oh$O2Q1If>Q1JQ:{Q3QO2!tR+IQ!sZ-!t9%|!sZ-@!sZ$|!sZ2fB!u3,:!u'$!u0&}!sa-C!sa$}!sa,!tx%:dQ2if;!sW&~O2fE!sB+1Kf>O2S;0fG!s:%;0fI!sD-Q2sf=!#@%$;!$q[%;!$s-&4pO2S;2!xe,!s+n12Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^f0Q2xQ36Q3RQ1JQ3NQ3VO2S;3!u^&!s4%4!sB%p!+eJ$;5!sQ&!#}#'2S;6f=fJf<!$DH,!$Y0%fKfBfOfPfZf[f\fbp+02gp+03;p+03?p+03Cp+03Kp+03_O!$HC$9i2_9__sat59!$a%%_i2`!s9+!$a&$`i2a!s9+!$a'$ai2b!s9+!$a+$bi2c!s9+!$a,$ci2d!s9+!#5D$di2e!s9+!#5Q$ei2f!s9+!$c4$fi2g!s9+!$KR$gi2h!s9'5!$Kk$h!$JW&i2i2r!u5%ii2j2q!s2%ji2k3H1!u$%ki2l3H1!uH%li2m3H1!sM%mi2n3H1!sz%ni2o2H!tA%oi2p2r!s>%pi2q2q!s2%qi2r2H!tx%ri2s2H!u?%si2t2H!u^%ti2u2H!u}%ui2v2H!vD%v!s+$0i2w1q!s1$wi2x2H!tr%xi2y2H!tq%yi2z2H!tp%zi2{2H!tK%{i2|1!$M[$|O3O6O8Q1nQ6K!-/|$;7Q;7!$B_&?Q;7O1S;8g03NhS;9!$4/%iQ22Q2sg03OnS;:Q!$@s$kQ!$@ndh!s6+73!$@_6Q7>O3Q7?Q7@O4S;;Q7]O2S;<Q4yO2O1Q4=O4g03Q8S;=Q;7f0O2S;>!%&;+3QZS;?f0O1Q;:Q;;Q7eO2O3O2i2}2bspB012}O2eQ!$CN+Q7AQ7fO4eS;@Q78Q79Q7BQ7gQ8Bg03RWS;A!sQ'!uk%vQ4wp+02=!$U;6!$U5-!$UG$!$U;i5d!$F''59O!$GK%;B!$F-$;C!#3,%;BO2!$tC,!$F_+5;!sZ+D!$Lh%!#5%-S;E!$VE$!#<~%!$VK2!#a<$1O2S;F!$VP'!#Gdn!#BJ$@!#B<&;G!#Ca:3O6S;HO7S;I!#Cd';G!#Am<!#Ae$!#@a$S;J!#?V&!#9T&!yW$K!uP%L!s:&!s3$M!#8:3XS;Nf0Q2xp,1Sp+03SO!}L%!~k%_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$sb$g!s+$hi2~!#4d'!~'%~i30!s9+!~J$30i31!s9+!tC$31i32!s9+4!s9$2i33!s9+5!s9$3i34!s9+!v6$34i35!s9+!vC$35i36!s9+8!s9$6i37!s9+!uW$!$s@%LS;O!{_~!{_5;CQ!z['!$hqf:C!#[>'!$]z9!%'c%vO2!$^&/!xNZ!s+$~p!x4$!s+$!xS$!$x/$!$w{$!$wo$!$wc$!$wW$!w1,P!w17!%#=$MQ4AO1S;QO2S;R!$1++;Q!$1+'!#A>$!sH%S!~O3T!$17/;Q!$173;U!$17/!sh0!sF$V!#5E~dQ!#4W%S;W!tP'D!#53:=O!$Zr/!u_1X!#50'!#K6/!#593!#oe52!s<'wf2!#o_-f1!#qK,;Y!#5hC!#YOf4O6S;!#\PB!#Qc'CO3S;[!#Y]/!#YZS5O6S;!#\[A!t2&W!#R7+!#T|[!#W%;6O6S;]O7S;^!#m:H!tc&!#T&'0!|9$O3S;_!tv'8!#9$G!-^;$X!#Ra$!#RY$!y]3!#Lm$!#N[&0!#MH$;`!#Le,3Q1JQ;`!#Le8!#M>%;a!#R$$S;b!sp&2!sp$Q!}n3!#:-,R!#J|4f0Q3RQ;5Q2r!${t&Sp+031p+039O!uW%!#4}~!#4}9i38!#9C&6!s]%8i39!s9+!sj%!tf%LS;c!#9V~!#9V?!~u6!#@~,!#@gV:@!#\30>O3S;d!#@u'e!{/BdQ6VQ;[!}x,!zr@Q!#@h&f0!zK%4!zK$fO2S;gQ1RQ;fQ;`!#5x%12Q!$o+$O!#?]$!#;+~!#;+?O:Q1nQ!#K_-;8Q!#KR2!#IE&cO2!&#C%!$@#'4Q!#Ix+Q!#Is0!$\d%2O3S;h!$F|%!#Iu6gO4eS;i!#Iu,jQ8AQ5`!s|':!sM$!su'S;jQ;jO3eS;k!sq3j!sq$l!sq-lQ8@Q!#Jc3!}Q&2=Q;OQ;PQ!{\~!{\~!{\A!#IE+m!sVD!{NZ!#I7$nQ1Rf0!{B~!{B~!{B,k!{B<!z{@l!z0$o!z0-nQ8?Q!zY5n!sO$p!sO-rQ8>Q8!#T~'1k!t|?jQ22f1!#T3%!}&6!$Zu+!t{,!s-$MQ!$ca+p!${^1!s/+f7!tW%!$z@,!$co&!sI+!$cu,!|9~!|9]!{zD2!{z,!{HAS;q!uv+!{K$3!{<%S;rf0!w0,1S;sp!{G~!{GE!%\+/8HO2Q8I!s7/!$]Z%31Q1R!sO1S;t!#AB$!sB3yO2S;uO2Q8{Q31Q;t!s+$uQ8|Q31Q31!$]1%31!$]1A8}!y|5!$X]%!#d_+!$\t$Q!$XM0!ym~!ym,99Q9:Q9;Q9<Q;WQ!#Km&!yyB!#GzP;G!#JNJFO3S;v!#G]22m!#G]$w!#7o'x!#vSD!tCD@Q6VQ!#ub,S;y!#H\B!xO$IQ;K!#H6'34O2S;z!,KW$;{!#m4%MQ1Rf1Q!#ld$S;|!#G[-!|G-p+03AO!#dv$!|I~!|I?!%MM$!#Fs&O4!#f%%6rQ!%2n,!#92L`O2S;!$od$!#7H<!sR&qO2S;~!#7M-!#9J3rO4eS<0!#8y,sQ8=!#6u~!#6u]!$6EV!#[S%!#74'!{:+0!#@|X!$Dn/!{4HR!#b]%!#83%1!#wf%!+p~4!zw/fU!zt~!ztF2L!$xc+!#G;%qO2Q;jO3O1!y\4s!y\$1!y\-vQ8<f?!sg1u!sg&!se4v!se$2!se-xQ8;!#Gq,!#7}+34Q6tp+01i!zb~!zbA;JQ;Nf0Q36!#3m/?!#gKfp!ww_!#f'~!#f'~6VQ:F!#f'H34!#f'~!#f'H!w-6;RQ;TQ;UQ!#dY~!#>{-!#cjB!#c1r!#bnB!#?8%!#b`D!#bECv!#bES!#acK!t%$!#aP~JQ;z!#aF3z!#aF+!#a&,34!#a&Z6Q31!%Q`$!#4+,2]!#a/~!#a/E!s+$!#@x/!#`j~!#`j~!#`jD!$CH%UO2S<3O3S<4!#G\&<5!soA<4Q6VQ;v!#`uZ!tB%6O2S<7Q1RQ<6Q;z!#XY+Q!#P3~!#P3F!#XTOw!#XTXxO4eS<8!#>k,yQ8:!#Vx,!&o''Q4wfn!#Vk%4wQ!#Ve'4w!#V_~!#V_~!#V_$;dQ:2Q!#h''!yZF!#Bd$fQ;f!#V^&!#^t~!#^tL!%><%!#VM&!s1$!#VG%63Q1R!sC'S<9!#O^$!s<,yO2S<:!#V;$63Q<9!s+$:Q8|Q63Q63!#V;%63!#V;D!y@$!%0U&w!#V%~!#V%~!#V%j!#vR$!#U`+<;!$M5g!zm-!{BB!#V20!#V/O;`!#U}$<<!$D%11!#p0$<=O2S<>Q1RQ<=Q!$Cy1!{|+p+03U!#V3~!#V3[!#6[F<Q4c!#UrEb!$;5$!#6e;yO4eS<?!#6e,|Q89!#6e/!%bP,gO1!s0,f6!#6s%!sB-!#43&!$=t'!#7%~!#7%I;qQ;rf!%cG%5<O1!#5e~!#5eJ!vR-!%NW19O1S<@O2S<AO2S<B!#62$!sV,<B!%D6/!s?+O2S<CQ1R!sQ0O2S<D!|3%!sC3!tF/1dO2S<EO2S<FO2S<G!#6o$<CQ<D!s+$GQ8|!s/$C!#6o%<C!#6oD!yJ6!%B-&!u',Q<BQ<FQ!%Cx^!%C3'93Q<AQ<E!%C$_!%BO'95Q<@Q1dQ!%B?M97!|;$d!u^'dO2!%B/%<H!#9]~!#9]'!$8[$!x9%I!$8S+<E!$8S'<F!#KT0S<J!$8H/<E!$8H3<K!$8H/!sh0!sF$L!#Qw:Q!#it~!#it3@Q!$n\'1NO2!#:y'M!#i[k!#jj,1:O1O3S<N!t5+OO7S<P!#:hNf0!&=e$<Q!#if0!/zx$S<R!#am1!#4q$>O1!$Il$!#:Z~!#:Z~}Q4v!#:Z$9!#:Z>{!#:ZA|O4eS<S!$'l08Q!$'3-80Q87!#:l-!%u8$7=Q7=f5!#:^%7=!wZ$!tP$73!#:P~!#:PR!%lb%!#:S$S<T!#:X~!#:XJ7=Q!#:3&!s1$!#:+/7=O2S<UQ1R!sN'S<V!#9v%!s<+FO2S<W!#9Y%UQ<V!s+$WQ8|!s/$U!#9Y&U!#9YD!x7$!#6k%7=!#9D'!#6k~!#6k,<IQ<JQ<KQ!#5Wr<P!#4^'!#3WDS<X!#3Z,Rf0Q1VO2S<YO2S<ZQ!#3K0S<[!yo/>!yo%\p+058O2S<]pB!#3Y~!#3Y{~Q1U!#3YE~!#3Y@80O4eS<^!#3G,!%lD'!#330RQ5Qf0Q;2O2Q75!$/?+!sJ0f0!sB/!#W%~!#W%A!$LM<w!$L%/<_!#w'_!#;k%!%4:$!06u%2S<!&8m&S<a!{=,a!#emH!~Z+f0f!$l?$f1f!#O51!#dx$f0!$Oi/<O!$]v%<bQ4PO2Q<TfE!#qr~!#qrHQQ7!#QH$!#6>%;2!#DA~!#DA,4pO2S<c!#DA+4p!#DA';!$S&2<d!#DA/4p!#DA4e!$Uc02!#DA2f!#5h{!$,4H<ZQ!$+]0Q!#52~!#52S3O6!&/;%!#;y$gg03T3!s6%!#x0~!#x0~Q6VQ<3!#x0H1U!#x0~!#x0V!&eu$iQ1U!&[n,<hO2!#M\,h!$_11<hO2S<i!|L1!#Md0h!|I3!#Ma0i!|F1!x]~!x]&!#yS5!%&U8!%R{%G!%T{,!s/%cQ9JO!%Ty+!yJ%!%Qs+!$^w@uQ1kf3O2S<jf5!#9p-k!%Q@A5Q9yO4S<l!s]1mf5!sO5v!%P[0!#:j^9O!$2o1!$][Q!$]X87O6S<n!tOB9!#R++4o!#R+'!tY\!#f;E!%HS%k!t;+!u6;8O6S<o!tY~Q:I!tQ+T!t6\;GQ:\!tt~Q!#@i,pQ:_!#j``g03UG!xh$!$BP-l!#Vd$qO2!$SI/!z{G<q!#j},!%8_D!#BU-!s+$S!s+$T!s+$U!s+$!$%V0B012[!s+$\!%7%BRf0f4!$%e$6Q1Jf5!&I9%!#PH'f5O2S<rf8!#P;%rf:!sD/4O2S<sf!#l^-f6O2f>!s7'g03Uj!,0'+2lO1S<tO2S<uO1!%6W$Rf6Q<u!%1uM!%1KB!%1?;f0!tq$!#ZK&!&qX'<\Q1VO2!%1P%!&Lk3!sR$!#F2$v!$oQ$<wO2Q<w!$+1+,1S!sR-<\fGfKp+03Ap+03Up+058!#[a$!&S+$!#O-~!#O-N6Q1R!$=u%83O2S<x!s4'!xe$y!#NH56O4eg03VGS<z!#NJ$O2S<{O6!s$=g03VhS<|!sn/!&=;%fQ8CO3O4S<}eQ<}g03X5S<~!sB$!tF'iQ;;O3S=!&=p&86!s/'!&>&'!&>]'!&>o'!&?J'!&?m'!&@Z'!&A:'!&Ab'!&BE'l!sw4g!tx,!&>D'!s$;S=1O3S=2f0O4Q!ue+iQ;;Q=2O4S=3eQ=3g03YIS=4Q1!'4,,lQ54O2S=5!'_-=lQ55O2S=6Q56O3S=7!sG68O2S=8Q5!vO$9!sG6=O2S=:Q5@O3S=;!sG6BO2S=<Q5DO3S==!sG6FO2S=>Q5GO3S=?!sG6IO2S=@Q5JO3S=A!sG6LO2S=BQ5NO3S=C!sG6OO2S=DQ5PO3S=EQ5wO2S=!tF$GO2S=HO2S=!t4$JO2S=KO2S=LO2fcQ=4Q=7Q=Lf_!s1$9Q=Kf[!s1$;Q=JfW!s1$=Q=IfS!s1$?Q=HfO!s1$AQ=GfK!s1$CQ=FfG!s1$EQ5wfFQ1x!#@H$!s$/!u-,!w|$Q!%6>'l!%6>ei!&P-4iO1O1S=MQ!%6MC=NQ7`!&T12=6!ts&=NQ7d!sD48!sD-^Q7k!sJ$S=O!sO4:!sO1`Q7aQ5!%jE$=P!sT4<!sT1_Q=P!'1^$!t,%Q!sW4>!t,61N!t,%R!sT4@!sT64]!sT%S!sT4B!sT-aQ5MO1S=T!sL4D!sL-]!sD&5wO2!s$3S=UeQ=Ueg03YdQ=N!xi%2EQ6c!#>s$[2S=VO2S=WQ!&tc$=VQ4}Q7`O4Q2EQ!s=0XQ7d!s=557Q=O!s=6<Q=P!s=6AQ=Q!s=6EQ=R!s=6HQ=S!s=6KQ=T!s=51TQ7]O4Q2GQ=W!#5Z6S=XO3S=YeS=ZQ=YQ=!&[w$rQ1R!#;c$!%Y#R!s%~!s%&5VO!%Y<D=[!sKE!s$?S=\O1S=]O2S=^!#AK%!#k[&4DO2S=_Q1RQ4DQ!sJ%`O2S=a!sM&3K!v]$!#35%6jO2S=bO2S=c!sG'!$ei0!si%!|h$e!t80!#3[$!,DU$=f!$#V+j!&fT$3SO1S=gO2S=hO2S=i!sc1!#40&!'Cj$=!tU$kQ1RQ=jQ1MQ=[O1S=lO2S=mO2S=n!#7W%oO2S=pO2S=qO2S=rO2Q=4Q2rQ=^!#Y@~!#Y@35dQ!#bJ%S=!#V0'b!%3i-<w!#_N1=t!$V'1!%>K+V!$U~~!$U~~!$U~W=sQ!v&'!%D`9!#~t\HQ<;O7S=u!$OfH!#MR$!#S~$!{O%!$HV&S=w!%DFH!%DC'f1Q<<O2S=x!#}n$!sv%y!#K$3Xf0Q2r!xi~!xiQO4Q=4Q=aQ=r!s/$_Q=`!x}~!x}~!x}5!xjAJ!#Sk0;HO7S=z!yOI!#W_%HQ!$Oe-4CO2O3S={!#T9&!yWQQ1JQ3Tf0O!-[Q$=|!#3P%2if1!t&$S=}!#os5!yf$p!,^e'Z!#3R~!#3R~!#3R~!#3RY!$3HE!$G;'O7S=~!ySI={Q6VQ!#3q'!#3nT!$UT$!/?[$>0Q1RQ=}Q=]!y3:!ym$!y6$O2S>1!y@~!y@R!#4%%cQ=qQ=4Q3KQ=b!yT~!yT@!$l1+M!'1w'+03;!|\~!|\~!|\~!|\~!#ix&3L!#ix6!#=_Fm!|aa!tG$!$#^$Q6j!|]:3K!y7~!y7U!|S&eQ=p!|S$1Q=d!|S~!|SJ!$u^0B!|T~!|T~!|T~!|T];xO7S>2!{}+!#E~V;{O2S>3Q!#Et931!x+~!x+V!{I&iQ=o!s/$fQ=h!{I~!{II!#lc'?!#lc'!s5'p+05:!#O9~!#O9~!#O9~!#O9ZM!#8UQ!#O6$g!#9<+!#O0TQ!#8V&=g!#B5<!#XT&5?O1!xo~!xoY!|D&nQ5w!s/$kQ=m!|D~!|DJ!';R+!vS$1S>4!#u~$>4!#t{$!|E~!|E~!|E~!|E]O!|EXl!|E_Y!|E+l!|E@>4!xa~!xaRO4!#qB1!#c0-g03\@S>5!#q>%m!#q>ej!s6+=j!#q/D>6Q7[O2S>7!$#>$>7Q=]!$&,'!#d~&>5Q>6Q7\O2S>8!sO&8!sO>oO2S>9!sO&9Q6j!sO;pO2S>:!sO&:!sx>zO2S>!'Wj%>;!#6|$!sO8}O2S><!sO&<!z-%2!#ot1S>=eQ>=eg03]JQ>6!#oi%5]Q1kO2S>>Q6f!$e>%7[Q=]O4S>?Q2EQ!s@0\!s@&@!s@4oQ6jO4S>A!s@4p!sZ&B!s@4zQ=gO4S>C!s@4}Q=lO4S>DQ2GQ>>O1S>E!#o-/>FO2S>GeS>HQ>GQ1xQ5weQ5weg03^Y!yq&n!yqfk!#x14k!#6d$I!z$DQ>EO2S>JeS>KQ>JQ=4g03_hS>L!$#[%m!tw&o!twfl!tw5lO1O1!{vFMQ6fg03a6S>NQ2Cg03bBS>O!'CW%34O3S>PQ2IO4S>QO4S>RQ1IQ!u<-!sh$Q!sc$Q>O!'H=%1MQ11Q!-:$%>SO3S>T!sk&UO4S>V!skBkQ4UQ!s^%W!s^&XO4S>Y!s^B`Q!'kz%!#sK'1Q!-3N/>ZO3S>[!sz&\O4S>]!szBw!tZ,^!s^&_O4S>`!s^Bq!$FN%4aO1S>aO3S>b!sf&cO4S>d!#q;$>eO2S>fO2S>gO2S>h!#q;$!#t-%tO2Q1JQ4E!$Qp$!#qK~!#qK6!$5c%>i!#q=&vO2S>j!%~98@O!$6B%>k!%~<6>l!#=2a!#gtQ6Q!#aS%!#gt$cO2O3S>!#WzW!#gc+sQ=}!sr%!#gaC\!#B[~!#B[~!#B[K<cQ<dQ<eQ!$Vq15dQ!xq&S>n!#:M&kO2S>o!yP9B!yP+p!yP8q!yPc!#gqI!yJ+:FO3!y[$!yEX>0Q!&MY$=}!%Du%!yE;!#gf,^!yE~!yEF!$>w2!#?O+!%>N$>M!&CG$>r!{e&!uY&>r!uY,O2eg03cNS>sQ>MQ>PO2eQ2Cp-0g03dYS>t!#5u&QO3g03e6S>u!#6>,g03f@S>v!sL-S>wO4Q!sv&wO!'cP-101eQ>ReQ=4Q>VQ>h!#65,|!tn+4{Q>S!tn&!{wU!{q%!{}%!#6=Q>iQ!#5H,!#IM&!$g7>!s+4<jf3!$Sx+!s2<1!&~$4!$h0&!sM-O4O4S>x!|9C!$T_V!#6o%?!#xJ&!$O[A!srG!$~+-!-St&O3S>y!t23;GO8S>z!&zKD!$U}:PQ;!$Q_\:ZQ;]!$Q2-lO8O8S>{!$ORS!$OF&!yA2<!+?x+!$kB+S>!$e5%!}[+f3O2S>}!$OO%Q>}!&]g&!%<K$3!%RR%!#6T0~!#4A3!$N,-!$My%!&Wt'!$Lw/4{f<p+03Dp+03XO!&R~$!#;/~!#;/@8KQ8PQ8RQ8TQ8VQ8XQ8ZQ8[Q8]Q!'Z`5!#9l&3!#9l%!',V$?0!'Zi,!sI'4!#:7&?!'Zu0?!'X]$!'^\$!s3+O!&bG&?2Q8!s>+S?3!&cQ-Q5Q!t-,5!t-+4!sR&5!#O1$?5!'W~0?6Q8UQ!sL+7!'W}0!sx-6!sx+8!sR&9!xx%?9!'XB0?:Q8YQ!sL+;!'Wp+!#=0-7!su+<!sO$!'X[-?=Q8\Q!s?&S?>!'XZ,!t_-8!sh+?!sh%??!sh,@!vk$!s?%S?A!sb&;B!s7&B!wy&5!sH'C!wj,5?!wX0!sI+D!w[%!s6+E!w^/FQ8!sA-G!w^0?!%6g%?E!wA2HQ8U!s[,I!wA0!s[%JQ?E!v|2JQ8Y!s[,K!v:,?D!vb0LQ8\!sN,M!sN-EQ5!vH-N!s_$!s=$1kQ8jQ8lQ8mQ8nQ8oQ8pQ8qQ8rQ8sQ!'\g18JQ4g!t+&O!v\,4g!v\0!sI+P!'fo%!s6'Q!v\/RQ8!sA-S!v\1!&Kr%?Q!v\2TQ8U!s[,U!v\1Q!v\&Q!v\2VQ8Y!s[,W!v4-P!v\0XQ8\!sN,Y!sN-QQ4g!sN,Z!s_$!s=$!v2&Y!sZ&[!v2-Y!v21!sI'\!v2&!s6']!v2/^!v2$!sA'_!v21!+9E%?]!v22`!v2$!s['a!v21]!v2&]!v22b!v2$!s['c!ub-\!v20d!v2$!sN'e!sN-]Q4Y!sN,f!s_$!s=$!v2&L!sZ&g!v2-L!v21!sI'h!v2&!s6'i!v2/j!v2$!sA'k!v21i!v2&i!v22l!v2$!s['m!v21i!v2&i!v22n!v2$!s['o!ub-h!v20p!v2$!sN'!'f],?iQ4!1{%'S?r!s_$!s=$1kQ8_Q8aQ8bQ8cQ8dQ8eQ8fQ8gQ8hQ!'i^1!#E/%!#Di-!#D]9!#MJ9!$fD1!$fM<!$s#-!'RZ'!'Qk'E!s/'hQ9c!#[6%!'JE5!'VK'!'S%'mO3S?s!s='!'Iq$9O2S?t!'Vm,!'Ji&?u!tP&!s/]!$ti&!s$1!#G8C!s+&{f4!#F~,!'G^6!#G2&7Q9}O4!s?%!'GX5z!sc8<j!'H9/?vO!$u%E!#Dg:!'@[J5!'@B<:O2O3S?wQ!'E+f!'DW+!$t]c3!x{$x!$Hr&?yQ:T!'C~~!'C~&!'Ce-AQ?xO3S?z!v6L!'?1E!'<wq:\Q!';j=Q:_Q:!$yUH!tDQaQ!'9M?gQ:]!tDviQ!'7j?jQ!'6z$!#N/Z!&\I;@O6!#wGK!%s-0>SO2!#[51S?{!'1EL!#O89!$wd-V!s+$W!#OP/B!$wp3B012]!s+$^i3:4__p!t&$3:!#8lP!'/a':qf!+m='Q:r!',n/4!&]D$?|!'-I$!#P=%:uQ?|!#Z|$jQ1kf8!',a,f=!sd%f8!&=H$?}!',V2?}!'+z2@!sY+2vO2S?~!sY-A!sY$~!sY3C!tr,8!tr%@0!s-&1!sd-DQ1JQ@1!&_q89!sW$O2S@2fFO!&``&9!#[P+!v2%!s+V!#S06!'+\_pB113:!%~x%3Q;4!&a&$!&#+$Q1RfmQ4}O2fYfmfX!#T3/!'+9$nf^frfsp+01Dp!0w~%3Op+03cp+03gp+03kO!'#'$!#TOdLi3;2r!#T'$;i3<2q!s2%<i3=3H!#az%=i3>3H!#b5%>i3?3H!#T^%?i3@3H!#Tq%@i3A3H!#U+%Ai3B2r!s?%Bi3C2q!s2%Ci3D3H!#UW%Di3E3H!#Uj%Ei3F3H!#U}%Fi3G3H!#V8%Gi3H3H!ud%3Hi3I2r!t3%Ii3J2q!s2%Ji3K3H2!u$%Ki3L3H!~-%3Li3M3H!~A%3Mi3N3H2!t[%Ni3O3H2!sg%Oi3P2r!tg%Pi3Q2q!s2%Qi3R3H2!s3%Ri3S3H2!u$%Si3T3H2!u$%Ti3U3H2!u$%Ui3V3H1!u$%Vi3W2r!sY%Wi3X2q!s2%Xi3Y3H1!u$%Yi3Z3H1!u$%Zi3[3H1!u$%[i3\3H1!u$%\i3]3H1!u$%!%A{$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!+oM$!'-9$!+kB$!&$K$!+oV$u!s+$!'-b%!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!#gz8cO2S@!#]6&!~Y&@3!}`,O2e!#f}&T!#gu'Q!#gp+UO3Q!#gk/Q!#gf+UO3S@4!#gf'@4!#gf5V!#gf$YQ>g!#gf+5:!tZ+59!#gf^!#v}]!#gfM!#fT[:Z!#;w'!#dq/!#cFl;MQ!#c3'!#bO^59!#bO~!#bOT!#YvK?0Q?2Q?3Q?6Q?7Q?:Q?;Q?=Q?>Q?@Q!#^1$!#]~$?CQ?FQ?GQ?HQ?IQ?JQ?KQ?LQ?MQ!#[D2!#cuK?OQ?RQ?SQ?TQ?UQ?VQ?WQ?XQ?YQ!#Xb1?[Q?^Q?_Q?`Q?aQ?bQ?cQ?dQ?eQ!#V$1?gQ?jQ?kQ?lQ?mQ?nQ?oQ?pQ?qQ!#SF~!#SFUQ!#S=8G!#S',!#Re1cO3S@5!s='sQ9K!#RX,S@!$5P$JQ!s/]!#RVZv!%Gb/@7!s5/!%Gn'9w!sL18!#RO,<mf5Q<k!#R$~!#R$6A!#QjP!#NZ~!#NZ8<n!#NZ?<o!#NZxT!#NZ%!'_rF!'];D!'Z-+!#K~2!%D`wB!#Kn+!}-H!'T^61!'T^0!#Kb+;a!#KX$4!#I-'4!$#H%a!#K_,6!#K_-8!#L%%4UO2S@!&9?$f9!s;&3QO2S@:!#K$,;!s~&6!#K[$@;!s_&!%Ey$f<Q1JQ@;!s_&=!s_-!'S'$x!sU&!%F?$f?!s;&!sU%?!#KR37!#L'%@O2S@AfA!uM+7!#??+S@B!#KLo!'PvJ!#K:6!1rC/!#K++!#K$B!+r$$!#K$epB213;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!tL$3D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$!t:%M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!}-$!#HE~!#HE\kO2S@C!#HE1C!#HE7W!#HE6X!#HE=XO3S@D!#HE+D!#HE5Y!#HE$]Q>f!&zT1!&m1+!s9$>Z!|2+EO!%qF&!%3'$@E!#H_~!#H_>!%2S5XO!$=D~!$=D~!$=Db>nQ!$<Odu!#`HXZ!#`H3!$BvPx!#72%1!y~,!#6c3!%2@0!$}=~!$}=E!$<U3!&sl1!~H5`O2S@F!#v6%!~H'F!uf,!~H-[!~H7\!~H>\O3S@G!~H,G!~H6]!~H%`Q>e!#Sg+!-84$6t!$Ck$@H!#<A%I!tp,H!#S}~!#S}C5d!tk'!u#&6tO2S@J!$EU+@H!#a|0!#TX-!#A92!$=FJ9v!#u-/!s2/2!$=F=4!#te+4!$=F0!$=C}!+3J&<3O3S@K!$<E2!$<@a]!$<@^<n!sd\<pQ!%j;/!$<~$!#Go[!&g{?!s%&!$<R+1!#<{$!$=3-<sf!-Hq%<s!'rW$!s0$9O!$=3,4!$=35!#D^K!&hN21J!$Mi,1N!%cx'!%cM5BO1Q@Hf2p+03Ep+03Yp+05=O!,7j$!#5v~!#5vC2LQ8J!}x$}O2!$-K+6t!$-K/!sF&S@L!$-K$!s6+M!#K^,8!s>+!$-E/@MO2Q1RQ@M!$-E/Q8U!sU,!$-?,!sU%JQ@M!$-?/Q8Y!sU,!$,i&@L!$-9,Q8\!sH6MQ6t!sH+@L!s:&!#\\z!$8zL!#]-~!#]-~!#]-~!#]-5!#]1EP!s/&!$0b'?t!#\{2N!#\E&!s/\!#\{S@7f5Q<lO4f5Q!#\L/!#:%&!#\Qb!$,rC?yQ<n!$,:~!$,:%@KQ:2Q!$,+NN!#]-qo!#]-%!+?os:\!$+F@_!$+Fxa!$+F@g!$+Fd!+8M-!#^F~!#^F7!$'-O!#9@$<rf6!$&}+!+3N/1U!+3N-2!$'#$!#^j42if3!#\M%O!#^t42vO2Q@O!#]W,9Q!#^\&:Q!#^Q/<Q!#^<&=Q!#^1/?Q!#]~&@Q!#]s+@AfBO2Q!#]L~!#]L:p!$%fB!#;s$!2B5/!#]\&ufyfzp+01Lp+03Vp+03jp+03np+042O!,PU$!$%[g^2r!#?u$^i3_2q!s2%_i3`3H!+/<$3`i3a3H!+/\$3ai3b3H!+/|$3bi3c3H!,jF$3ci3d3H!#OV$3!tE$!#^Z~!#^Z~!#^Z~!#^ZpwO2S@P!#^Z1P!#^Z7^!#S86_!#S8=_O3S@Q!#S8+Q!#S85`!#S8$d!%89%@J!~L'!$}Q&>a!$#w~!$#wHQ!#[-W!+'0,!#PsE!'0E'!#ZsO!+'C&!#Zv$1!#M20!#Zs-!%LE1D!#`P~!#`P~!#`P~!#`PK!%L2,!#`POa!#`P`>3Q!#`P'a!#`P>!%Lt1FO!$v+~!$v+gqO2S@R!#Ul&!#45%R!u],!#45,b!#456c!#45=cO3S@S!#45+S!#455de!%<71g03f]!sv/2EQ6c!sy%O2S@TQ>QQ2EQ@TQ>U!s/'X!s/'\!s/'_!s/'cQ2GQ@T!#KH0S@UO4S@VeS@WQ@VQ78Q6cQ6cQ=VQ1kO2S@XQ5]O2S@YQ@YQ6cQ!s7$p-0f0!sM+p-0f1g03glS@Z!,^~%6fQ1=Q5]!'9Y+7;p+055!%5Vd52!%5V352O1O1S@[!%5YCf1O2!,@z$f!,?=$3e1si3f1kn200112N00012113e13fi3g1a!s?%3g!s?&2N12PpB013gS@\Q6f!v1%Q6f!v+%Q7]Q4yO4Q4=O4S@]!wF$Y!sN7cQ4UO4!'<[+S@^!sS=k!sS4_!sS=`Q1K!tP+`!sN=w!s{4a!sS=]Q4c!s{+b!tK?4vO4Q49O4S@c!sN=qQ1U!sN+d!z\$YO1S@eO3S@fO3S@gO3S@hO3S@iO3S@jO3S@kO3S@lg03i7S@m!z+&3VQ3T!,T'%8Fg03jHS@n!,F2&FO2S@o!%6L~!%6L6!$pa'?O!$pa%@!%/U$S@q!#]m&p!+5n:AO!+5n<@r!#um%!#9,2!#Um%!#92'!#>2@WQ:<!+xO+!#8S:!tj$!,v#%4}!+<H~!+<HI@s!x7~!x75@qQ!w6+!#=@@!#S19!#=5@!%{J&:JO3S@t!%:h6yO2O3S@u!wo+!#>-D@uQ:1!#=~%!s7%t!t0&!'LXSQ2if!$U#&w!#Rc%0!%|?$@x!tk$S@y!#;w+y!#dj$2sQ@!+^A%@!'L~,f0!%vH$!x^$!%Qj~!%QjA:Q!#:FC0!%Hvem!%Hv4m!%HvH@{!%6}$@|!+SF-O2S@}eQ!s&'78Q@YQ@\Q@^Q@kQ!#5c'5:!wn%Q4NQ2iQ2w!&e=,@~!#41$A0Q59O!3xS+2SA1Q4|!,fu'39!#8c'1SA2g03kiSA3!#6P%A2O2SA4!}?~!}?A!#5Oe6W!#5OM!vD+!#5T~!#5TGA5!,_K'!x5$6!,fi,!$|Z$SA7O1SA8!s<%!zx%!#]p$P!xa%!-\q&!sf$9!$xW,A:!,_a'!sB$;Q5t!#GP+A!%X?%A9!#:2/SA<!,_i'!s\$=Q1R!tZ&2SA>!#qK&P!sg&JQA!%-X1A?!,_t'!sg$@QA7!uI&59!$xe-AA!,_t'!sO$B!sO,A9p!,_t-AC!sa$k!t:$!${s$!-S0$Q!v6'Q!,iy+PQ4{O!,in'!t$$D!#t@0!sc'!v,0D!v,&!+Z30Q!,iP%!t:$!us/D!us&D!#t@3!sU+!uC'4{!#t@1!sH4AD!,i+,!sV$!s:$!ua%!~A+E!ud,@~!ud,A0!ud%!sN+F!xr/GQ8!sA-H!uj1F!uj&F!xq2IQ8U!s[,J!up1!$fP%AF!xe2KQ8Y!s[,L!uT-0!xd0MQ8\!sN,N!sN-FQ@~!sN,O!s_$!s=$!#s{O!#voL!#5E%!#59-!#tYE!#tM6Q!#hp1!s%5!#tP%!$~r'^!$~{6!$Rg'X!#9='!$~}5A!sX-!$SP1s!,V\7AP!tM4!,Sl'!,JQ'W!tD+!tB7f!s_4!,]k4sO3!tM9Q!tM&!s/,P!s/4!sJ~!#wP+SA!,Qo'!s$9!#wc=!#wJ&;Q9vO4!&w>+!s+%}f;!$3%,;!sZ5uQ1kf9O2O4O4SAS!&wZ9!s+&!sS$;O2!s{2!$VZ+AT!t245!s]&8O2O4SAUO4!%Jh+!t[3{!tr>:!sf%V!$4q_!$WSK!%&@$~O2SAW!%&`<1Q19!+J\$!,C{O!s=;!#djB6VQ!%Kp'SAX!#|CB:g!u[G2lO2SAY!t'0O7O8SAZ!#|{Z!+00U>y!+001SA[!wqJ!#LI$!wf$AW!+]n$A\Q6WO3!x#3>y!x#-!#Ed%]O3QAYO3SA^!x,c!wXE!$<0F!to$4@O2SA_!#NIGA_!x&6`!u:[[!#fnNAWQ:>!w-8<`O3SAaQA_O3SAb!vy~!vyN8!vn':i!vD%c!vD~!v>'!zA5@O3SAdQ:8O3SAe!v9L!,KPVA\!yj-`O2SAf!#U5MAf!+C}$AgQ:<QA!+&z+SAh!t|w!vG&!,Oe,1ZO2SAi!#VS$Aj!s-&k!t]$!u@I!u2&j!u2-l!w0xk!vB0!w]G!tc0m!tcC!vXA=!#6=/!uWD!#\1Ve!u&0Q!,A4c:k!#[~+<`!,A4$An!z]On!#84%!$K>'!yY1A]!|z$!sK$!#=3+!~W$o!$2e0!$2me!%71%i3h4__x!%6_$hi3i4__x9!s4$ii3j5__x10!s5$ji3k!s5$1!s5$k!#uV%B!$J8C!s%7!$ji'5!#N>&}f;!,>I$SAp!#O$'5t!$2&$1Rf;!#Mq1qQA7!+E2'SAr!$3}&iQ:y!#W>+!#OD'f5O2f<O2SAs!t+1!#O%$!'1N$Rf<!t42tQ!t$,sf9!,AO/Pf6O2f=O2SAu!sz8=O2fB!sr,v!sr+f;!sj,7!'2b$SAw!$5n3f;!+}J$<!$5c'<!+>V$;O2!,AU-:~!$63$=!sN+=!,A~%~!sO12if<!#b[$Ax!sY52vO2QAx!#x5$!tu$@!$n\$!$lu->!%9I%fHO!$m6&!tf$4UO2SAyQ;!2v#+;1!wN1Ay!tR&>!uH%!sB'!s$%!ur%!s+;SAz!sGA!s+2!%:>M3h!s+$i!s+$j!s+$k!#}E$!s+$!+:2/1RfX!#Sv%{!xS&JO2SA|f=fJfQfX!,?M9RfY!,?Q%VfWf]f^fnfofpfvp+03WO!-`c$!$n3j!$51~!$51~!$518!#ha?@{!+pN8O2SA}eQ!s&'!#g7+_Q@j!#g7/A1Q5:!#f\'A2QA3QA4QA5QA6QA:QA;QA<QA=QA?QA@QAAQABQ!#_,1AEQAGQAHQAIQAJQAKQALQAMQANQ!#Ys~!#Ys~!#Ys,!#X@%G!#X{3!$OB&!'Mn'@5!$OB'!$OD&A~!#V<&!s/\!$ODS!#T7&!%XR24!%XR&!$bc6!s+0y!%X]2!,x]$!%XO_!#R]E!,g&B8!#MN3!#MK~1!#Qa1i!#Qa$B0!#Qa1AaQ:8!#VJd!v>E?yQ:\!ul~!ul'Ai!uS-dQ?x!%1oN!#HXUB0!#Lb+3SO2SB1!#E'MB1!#Lb$B2Q:<QAi!y4+!#L_~!s+$5!#LL$B3!s-&4Q:<Q!u2J!t|%B3!t|~kQ!t`%!v1+!wLG!t`O!#KZ[!t3+!'Swc!#KZ&k!yGN:k!#KL@<`!#KL9!#KAr!#J_S!#J+$8Q!,cD$!#sc-!#Iu/t!#Iu6!,cJ1!#Hv/8!#Gy$!sr2f7!sd,4O2f9!$W`3:y!'UC$JQ?}f7!#H90@@!#H/$9!#H/'9!#Hb$@@!sO-@1!sG0!$X8$0O!$WE&2f@!#H4-8!#H4$B5QB5!#H4'B5!ue1B5!#H4%9!tk%!#H4N!#Gqb!#GY9Q!#wL%|fJfQ!#GF9!#GB&gfhfip+03PO!/%Q$!#G<j!#Fj~!#Fj~!#Fj/k!#Fj8B6eQ!s&'!#Fj+`Q@i!%3[0!t+7f0!$/k'!};$M!#GE'!$%Y$v!$#?$!$>=%mKSB7Q@oQ!$8|~!$8|v!,6nC!#5X$@!$8-'!,6yR;n!}\&0!$7P$!,6x~!,6x[!%040!z'B`O2SB8Q!+|o,O2SB9eQ!s&'!z%,aQ@h!#Mm+!%/<$!$7`'4PO2SB:!zw$Q!$6?-3!#4i,SB!#[#$SB<QB:!#4g-Q@I!#N^,g03nl!#N`%!-m]/!$-C/!$9++!$'c&!sz$!/fV/!t;$=!$-O0!su1!$'i-B=O2Q1RQB=!#9p0!-mY/!$-[2!s[%JQB=!$-[3!s[2!$'A&B:!$-a1!sN;!/5^,!sT'B:!s@&!$-m$!%1o&!v3+!$~u+PQ@H!$~j+!v#$>!$~j4!uy4>!uy&>!uy4!t:+!us/>!us&>!$~j7!uE0@H!$~j5!ug1>!$~j/H!s:&!ua%!yR&!ua,B!#_G+QB<!ua%!yw+?!ua1!sc'!ua0?!ua&?!ua4!t:+!ua/?!ua&?!ua4!sU+!u?+<!ua2!sH5?QB;!xD,<!s:&!$12~!$12~!$123!$/l+G!$/&3g!$/u6!#VR1B@!sf&!s/+!$-=4!sJw!$-r]!$,=54Q9{!#W4%!$-D5!$+{+!$,W/!s=-!$,-~!$,-+Af!#Rj+?w!#RjP!$&n[!#WEPAg!#W7'!$%IM!$#W~!$#W-fQ<3!tk&!$#;L!#}~~!#}~$!xE$!#}bM!#|-D!#zDD!#y%a?x!#y%8!#ur|pB013h!s+$i!s+$jp!#uPm6Q!#u?,Aq!#Qz/?}!#A6,!#t`,!#t>1:!%&?$!#t,,!#sk-<Q!#sZ,!#pN~!#pNLA{QA|fD!#p:%C!#p:;I!#p:5t!#p:~!#p:~!#p:~!#p:Qw!#PN9AeQ!s&'!#IK+bQ@gQ!$g02t!#Oq$Q@n!#Ol~!#Olz!#3g?!$a\$!&u0'!#8,F>m!#P>'!$a8U!$a-$@x!21B$BB!#Zr+!&ZW$Q!$`q~!$`qt@|!+w7-O2SBCeQ!s&'!ym,cQ@f!#Vb2!+va%<@QB7!$^I%<@O2SBD!$^I~!$^I~Q!+kN+dO2SB!-`?+!$^TEd!$^O~!$^OIBF!#[#~!#[#ue!}gG;dQBE!#[#Yg!}T&;f!wh$!#[$~!#[$\!}S;B8!+n0-O2SBGeQ!s&'!}S,dQ@e!#Zg,!#V{&34Q!+mM$<@g040NQBDQ!y7~!y7x!,?YB!y7%<4!y7,!#7xQ<7!y7&<6!y7&!,?X~!,?XU!#>[AqO2!+gi-O2SBHeQ!s&'<z!y:%O2!+?[441oSBI!t'&@{Q!%$$$@]Q@lO3SBJO3SBKeSBLQBKQ5_Q6K!%#x$BMQBJO2SBNQ1jQBMg043;SBOQ1Xg044HSBPQ2!/^[&7}O1SBQO1O1SBRQ6ZQ2EQ2CQ2I!s/&!s85!s/56ZQ2GQ2C!%0{1B!$t4$?Q=VO1Q;=Q=VQ7e!/',$!s<2!,{8'BT!sD/!s41!sR&q!sh1!sJ8b!t48{!s<8~!+Vl$!s<&!$/;4SBUg045jSBVQ1wQ=XQ>FQ3:Q!$vman!$vm4n!$vm:O2Q@UO5SBWO7Q!xh%XdQBXg047<SBYp,2fxQ1XQBPQBRQBSQBU!tw&@Up+052!ty`o!ty5o!ty;SBZQ7>!$xi$Q1w!/mc$50Q1zg048MSB[Q7aQ6~O1SB\Q2E!wI$D!#hW$!s4,!$ws&!s9']!sB,48!sP/49!s40:!s40;!s40<!s4,`!s/&=P!s/&84!sA'q!s/'{!sA'2!s/'5!ss,7J!t%/7K!s40L!s4+=O!s/'T!s/'Q!sO-P!s]0Q!s40R!s4,d!sb'R!s/'S!sA'a!#R0'!sb/W!s40X!s40Y!s40ZO!x3$!{_$3!s$aSB]Q2Gg049\SB^O1QB!ua$>>Q!'N,'!'Mt'!'Mc'!'MR'!'MA'>DQ!'MJ12\!u[$2Q=!$}v$B_!+=v$!sJ0!#o1%!sB8`!s=848!s=99!s=9:!s=9;!s=9<!s=9=!s=86]!s=87E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=%!'UZ0!s$cSB`!t7$NQ>P!s/'T!s/'W!s/'[!s/'^!s/'bQ2GQ>N!#7v2aQ2G!%HY%>!1:K$B!sP+Q2EQ6cQ@YQ=VO2SBcQ6f!s4%Q@dQ7~!ui%!s=0cQ7{!s=6bQ7b!s=6a!/qI+!sB4`Q7q!s=6_!sY>^!sB>]Q7eO4Q2GQBc!#>D6dO9SBeQ=2!$Kn&_Q6cg04:hSBfQ6K!+YT$2SBgQ6fQ!s9,Q!s[$O4SBhO2Q1jQBgg04<7SBi!#=I+6Z!#=L%!#?K4BZ!#>='jQ!+Zc&8QBhO3dQ6[g04=>SBkQ16f0O1Q16f1O!2x+$jQ16f2O1f1!0f4$jQ1kg04=\SBlf3f2O2Q!s/$!-?`$Bm!#c\%!#v/%l!3m>$!s/%0O2!sh&6f3O1!sA$!#d4%SBnQBm!sB&4O1!t$$!sB&g04>F!6=g%3f0n20!%Oo&12!s-%0i3l2b2pB013li3m2b!$]`$!/d'$PSBoQ!uR4BnpB113l!s+$mpB1!sO$pf0Q1<Q1yQ22Q1wO1SBq!,Fn&w!w@%!uM$!sK%!uO$Q1<QBqO2O3dO4pB212|SBrf6f5f4f3f2Q8EQBMQBJ!s+$!#HZ&!%;y$3!%OAe0!s6,!%OA&0!%;yHBsf0O3i3n1l!vM$nSBtf1QBO!yi7jO7f0O6ON!01v-g04>jSBuQBsg04@5SBvQBeO1SBw!yD%IQ2BQ1jQ2CQ!62K$4A?SBxg04BMQ=Xg04C[O2SByQB!-x/$2IO3SBz!w/$!0-|+5!1LB%SB!3Ps+120!tP%DdSB!+bG%51QBsQBeO4!03`95!1Nx%5!1NZ$SB}!03c-2Q;:!uA%EnSB~!uA%C0O2O1g04G6SC1QBs!se$g04HCSC2!sJ&3O3!02N%!$<|&!00]$!05C/Bu!xe&4!xef1!xe51!xeIC4Q!we0!w45!4??%SC5!w42Q!w/+2QC4!w/@!4Ap%5!4AR$SC6!w/4C4Q!vz%QC1QC4!s|&!vh9!09'E55!t@&!sf%SC7!t@-70!s@,!07:L@[O!07'B52O!%Q,-!06}:57!06}>SC8!yI,f0!yE36!yEf3!yE53!yEJ9!yEC!3&?%SC:!yE<4QC9!yE@!3+p%5!3+R$SC;!yE59!yE/9!s|&!yE3!vW07!vWf4!vW54!vWJ<QBw!0zl$!vW11}!#;v$!v]&9!v]'=!v]<5QC<!v]@7!v]&5!v]&>!v]+1!v]'<!v]/<!s|&!v]1!|tG9!t8&7!t8&?!|t47!0A0Y56O1O1SC@!}'<?8!|tB;!|tAA!|t0!y=+9!y=f6!s6+C@!y1FBQBw!1#}$!y146!y1-<!y1'C!y1<8!u;&:!u;f7!{R57!{RJD!z]@:!yK&8!yK&E!yK+4!z]'D!z]/D!sS%!z]4!vK47!vK-!2{u%SCF!vK<9!vK&;!vKf8!vK58!vKJG!vK@!3#z%5!3#\$SCH!vK+!+vb&CG!vK/G!sS%!vK0!~$G=!t6&;!t6&I!~$4;!~$[:!~$%J!#<,D:!#<,%SCK!~:B?f1O2SC!6GU;SCM!~=0!y@29!y@$CLO3SCN!y7<<!y7&>!y7f;!y75;!y7JO!y7@>!x#&<!x#&P!x#+!+z`&CO!y7/O!sS%!y72!ul-=!ul&?!ulf<!s6+<T!u`FQ!u`@!2|j%5!2|L$SCR!u`+9!u`'Q!u`/Q!sS%!u`-!{oGA!t4&?!t4&S!{o4?!{oR<\!{`9<w!{F=C!#:Z@T!#:Z0!x%'?!x%&A!x%f>!x%,\!x%FU!x%@B!vs&@!vs&V!vs+!,%F&!u/%B!u/f?!s6+>4!u/FW!yI/W!ts%!yI0!uH9!2xo%5!2xQ$SCX!uH+=Q22!#nM$CY!sH,O4SCZ!,fR+!s{-!sa3!v'+C!v'f@!#3}4@!#75$!%~%DSC\QB\!v:+\!uC%2GQB^O1O3SC]!vBB!1[8%5!1Zr$SC^!u_+>Q!v:%!1[4&!{N%ef0O1QCZQBoQ!#Ys&70QCY!#Yk%6~!#Yk170!#Yk'CY!#Yk/!#89&qQ1<Q6~Q1xg04ILSC_!s7%O2dO3QCYO3Q8EQ1=QCY!sV$!u?9F!u?&D!u?&`!u?+@f0!s?,O4i3o1bpB013oSCaf1Q70f0O6!s~;E!s~&C!s~&b!s~+?!#3r%!s@%O4g04IoSCc!#4mC!2u]%5!2u?$SCd!#4m3!2uYZ5!2uY'SCe!#=^@D!#Re0SCf!#5>:!2uo?SCg!#5>&SChf@Q=!z%1!wN/!uS&D!uS/!6k},@O3SCi!u&,1}f@Q21O2SCjQ23O3SCk!sD36O2SClQ28O3SCm!sD3:O2SCn!vE6C!|n%o!up%pO3SCq!sc3?O2SCr!vU3C!vU3sO3SCt!vX1L!vX&H!vX5SCuO2SCvO2SCwO2SCxO2SCyO2SCzf0Q=4QCiQCyQ!,Aa,f@!,A^$C{!,A^9f@!,A[$C|!,A[$C}!sD38O2SC~!,AX$D0!sD3=O2SD1!,AU$D2!sD3BO2SD3!,AR$D4!sD3FO2SD5!,AO$D6!sD3IO2SD7!,AL$D8!sD3LO2SD9!,AI$D:!sA0OO2SD;!,AC$D<O2SD!ts$>O2SD?O2SD@O2SDAO2SDBO2!~~&!w;%F!1}1$1=!sw%f0!vT-!~U%f}QC{f8Q54Q5_!#cp$Q54Q2H!{;&6!wM$}QDB!t#35!t#156!sy+yQC|f8Q55!sy-5!sy2D0QDA!sy38!sy2;!sy+uQC~f8Q58!sy-8!sy32QD@!sy3=!sy2@!sy+qQD1f8Q5=!sy-=!sy34QD?!sy3B!sy2D!sy+mQD3f8Q5B!sy-B!sy36QD>!sy3F!sy2G!sy+iQD5f8Q5F!sy-F!sy38QD=!sy3I!sy2J!sy+eQD7f8Q5I!sy-I!sy3:QD<!sy3L!sy2N!sy+aQD9f8Q5L!sy-L!sy/!sp2O!sp2P!sp+`QD;f8Q5O!sp-O!sp-!&A$-O4O4QCie!za$kQCxg04JISDCQ1=QCj!#@'/F!#@'eC!s6+Co!#?tDDDg04JgSDEQB]Q2!%$z$1Q23f<Q21!-;x%=Q23O2SDFO6QCk!vE&23!v;/23!v;'QDFQ1}fA!ss$f0O6i3p1!&VJ$p!uz$mQCwQ!uu&l!uu&DDQ!tP&6!tP'8f<Q26!tP,8O2SDGO6QCm!tP'8!tP08!tP,G!tP&6!tP%!tK-qQCv!tK'n!tK4:!tK&Cpf<Q2:!tK+Cp!y6$Cq!#@f&e!tH0!#:L3!1p,,!ta&!sn&eO2!ti&:!ti4tQCu!ti'r!ti4?!ti'sf<Q2?!ti,s!ti%t!ti'f!ti2!#;R-E!#jh2!tl1f!tl+?!tl02BQ2Jf:f1g04L1f1Q2HQ2HQ6[f0O5O2i3q2Hr!sq$qpB0120!{`,SDH!{g$!#P2$ChO2ei3r3Hms!t&$!$ZW$|i3s4__rc!s:$s!sp$ri3t4Hinv!s4$t!0]5$n211100001012!#z@%!t@$|i3u3Hf!tS%u!sSEv2HR!sR$v!sRC!s+$1!sL'0!sL-122000i3w1e!u-$wi3x5Hacc!uQ%xi3y4Hac!uK%yi3z4Hsok!s4$zi3{3Hfb!s3${i3|3Hv!s3%|i3}5Hpin!sk%}i3~4Hsc!$F&$~i404Hsc0pB2140i413HltpB0141!#|g$JQ77Q76O!-u<-!0y>'!,[k'!,[}'!,\7'!,\I'!,\['!,\m'!,]#'!,]9'!,]K'!0uN3!0u,-2IQ81Q83Q85O4SDI!$%J'3SDJO3SDKO3SDLO3SDMO3SDNO3SDOO3SDPO3SDQO3SDRO3SDSO3SDTO3SDUO3SDVQ!/dG1DUQ!/Ab1DTQ!/A%1DSQ!/:11DRQ!/9r1DQQ!/$11DPQ!-ye1DOQ!-y81DNQ!-a]1DMQ!-R01DLQ!->f1DK!->f2DJQ!-2W-!vN,!%3L$Q2sQ7!3es%Q51Q7=Q<uO2SDWQ1KQ2iQ;2!-6v$DX!1/O0O2Q1kQ1JQ4NQ7!+<i$f0!#Iw%MQ6w!sp'!13<%!s4'1JQ<u!-:r$DW!146$73!sA%!13h'=M!sR/=!'$,%!#3v,4kO!+@+,Q2sQ>I!u9%f1Q1KQ!tz5!1/D&=j!t%%!$S'%d!+9T'DYQ6H!1ea+?DO!%<E/SDZQ!1gk%!sT$[Q5f!sT-P!sT3\!$T%&!$Su4!$Si9!1cV&!t,$]!1g>/8k!t,3^!1cV&!sT$_Q63!sT-N!sT3`!1`c&!sT$aQ6>!u1-h!sT3b!1`X&!sT$cQ6A!sT-\!sT3d!-NY&tO2SDe!-#{,tO2Q!-NY%u!s\3f!-#s0t!-1>3Dg!-#v0!sh/!sF$h!&PO2<v!x{%>j!t},4NQ>!0Lp%D!-%D21!%%3$!$WX1!-8xd!,v}/Dj!$z6I!-qY,<`Q6U!$}h-!$v1E!uD&1J!-9E$SD!s2$1Q2sf2!%-|/!v]$!$sL%f0QC[QDifIO!&h'~!&h'E!#;X$!#9`&<uQ=j!}Z+DYQDZQD[Q!|b?!$]A-!|n-D]QD^QD_QD`QDaQDbQDcQDd!&h:/DeQDfQDgQ!yi5!yR&Q>o!yi1p!yi&l!yij!y<Z!%T`%mQ<!0jj$!yGV!y>0DX!y><!#EW'BO1O1QDlfKO!&hr~!&hrQ!yV,n200213o!#B'$21100!#B9$i422b!#@n$!t,%oQ5QQ<gQ;2O2g04MB!-:@+!z1w!yq2!+OV&!#6U%?O2!yy0C!12D$!yv2<XQ<[f0QCJp+054O!u?$!wH~!wH42LO2O6!}Z$yQ<x!,{e4DIO4eQ!,{U@Q!,{P9DVO3O4SDmeQDmQ!,{K$!,{;'DIQ=1O3SDn!,yT5DnO4SDoeQDoQ!,kE$!+{C$!+yS$!&kq$!$cm$!$cZ&!$@w2!$c;U2IQ!$c;6DpQBUQ!$_O+DqdQDqQ!$_J3!sN%!$_J0!$^9;Q!$^4$71O1SDrQB]!#lF&QBQQB`QBaQ!$Mj,BdO9SDsQDn!#eP%5_Q!$Js3!sF$O4SDtO!$Js%Q!$Jn1!u@&!$JR-Dt!$JR$Q!$Fc9!$Dq5!sl'!$Dq6QBuQBsQBvQDsO1SDu!$Dg7QBxQByQDuO!$DS'DvQ!$D<3Q!$D70Ds!#oP1!$Cu7QB~!tJ&w!#pH&!$Ck%QC2!s@&xO!$CfHC4Q!u80DvQ!$A{B!ts4!$Aa8!tk,!$Aa&!tc:!#{x;!$AG02p!$AG-!$?g:C9!uF5!$=|A!uF5!$=b7!uF-!$=b%!uF4!tR'<QDu!$<6,DvQ!$;qB!tR5!$;W7!tR-!$;W%!tR2!vj=?!vj4!$;='!$9]4CBQDu!$8=,DvQ!$7x?CD!u86!$627!u8-!$62%!u84!t@+!$5m>CG!t@6!$4#7!t@-!$4#%!t@0!vP=I!vP4!$3e'!$1p4DvQ!$1\?CO!t~6!$/n7!t~-!$/n%!t~2!$/n/CQ!s~6!$-47!s~-!$-4%!s~-!u|=S!u|4!$,r'!$+Q<CU!td6!$&o4CW!td/!$%O%!td0!sf/!$$R1!#9N$!$%W,O4SDz!$%5JC\QDr!tI%!$#I7!$#//D!$#I,!$#/0Dz!$#//2QDyQ!-iw%1O!$#/12!$#/'Dy!$#/<71Q1xQ!$#&$71!$#&$Dy!$#&'DyQ!#~3$2!#~33!#}q0!wq$!#}q&Q!#}l:!#}R0!sZ$!#}R'!#{`,D{!#{`B!sa$!#{`'Czf0Q!#cr/D{O!#CP$!#ck&!s2$!#cc%p!#c[Gp!#cTGp!#cNg!tl$w!s+$x!s+$y!s+$z!s+${!s+$!u8%}!s+$~p!#ba%33HgepB0143!#IO?p!#II-!1h-E!398%4!39884!398$4!398R6{O!$8D7!2NG$!39+>4!39+Iei442Hh!ue$4i453C!#Ht$45i465C59!'G{$46i472C!s2%7!s+%i483A!+G$$48i493A0!s3%9i4:3A01!s3$:i4;4Wlbs!s4$;i4<3Ww!s3%<i4=3UPB!s3$=i4>3UT8!s3$>i4?3UT!sh%?i4@3US!s@%@i4A3US!s@%Ai4B1U!s1$Bi4C2Q!uM$4Ci4D3Q19!s3$D!z$+0!z$9i4E3Q26!sS$E!z/7!sS1F3Q25!sS$F!sSEG3Q2!s3$4G!#lSC4H2Q!u%%H!t#EI3Q18!sS$I!t#EJ3Q24!sS$J!sSEK2Q!t#%K!tT?!#5l$!{}E!$Y{%4!4_m84!4_m$4!4_mZ43!#tg+!|193!|1?8!|1LL3L8!x6%Li4M2L!v@%M!wnEN4L10!wB%N!wBEO3L9!zG%O!sSEP3L6!t$%P!sSEQ3L1!t$%Q!u'ER4L!#Zv%4R!t%ES3L8!sS%S!sSET4L1!{x&T!sTEU3L7!~1%U!sSEV3L4!t$%V!sSEW3L!{y&W!sSEX3L3!tU%X!sSEY3L5!w0%Y!sSEZ3L4!vZ%Z!sSE[4L11!tV%[!}RCi4\2G!sR%\i4]2G1!s2$]!s^+!#5c5213gi4^3_H!s_%^i4_3SST!s3$_!yME`3SPB!sS$`!sSEa3_H!tb%a!sSEb3_H!xI%b!sSEc2_H!sR$c!sREd3SSS!sS$d!sSEe3RTC!sS$e!wEC!#5qE2!3l-%2!3l-82!3l-$2!3l-Z2!3l-B2!3l->2!3l-Ie!y?'f2A!{[%f!yx?!vf%g2A!#</$g!sRC!y62!sL?!y/D!y%Kh2A!zV%h!sREi2A!zU%i!y#g!$cY%28!y#97!y#%8!y#[7!y#C7!y#?<!#;rKj3HHIpB214ji4k3Hfl!s3$ki4l3HKF!s3$li4m3HIN!v[$mi4n4HOU!#3o$n!yWEo5Hstrm!sU$o!wlEp3H!#4F%p!sSEq3HHD!sS$q!sSEr3HPV!sS$r!sSEs2HW!sR$s!sREt2H!#4E$t!sREu3Hsp!sS$u!zDCi4v2H!#4q$vi4w4HGR!vd%wi4x2MF!s2$x!tAEy3_H!~M%y!sSEz3_H!~N%z!sSE{3_H!#=-${!sSC!y>E|3_H3!ss$!sSD!sL$^!syE}2Zs!sR$}!sxH!#:zC!sL$!#4je2!sL'|i4~2MP!s2$~!w6D502M!z#$50!tRH^!sLH!ul~!ul1!u:%13Hsc!u;$!#V-'1!{g;524El!0t8$52i533Eh!s3%3!xjD543Ew!sS%4!sS=i553HS!z4$55i563HRZ!s3$6!t/E72HB!sR$7!u>+0!u>;83Hao!sS$8i593Hbv!s3$9i5:3HRG!s3$:i5;4HSPL!s4$;i5<3HA!~C$5<i5=3HDI!s3$=i5>1X!s1$>!tZ$Oi5?2m1!s8$?i5@4reg!up%@o").
Qed.

(** * +0x1cc -> +0x244 (both): the shadows of strstart (address from SP + 128) and block_start, flush into a7 (from
    SP + 112), block_start (`ld`, the 64-bit long) and strstart (`lwu`); left = strstart - block_start (`sub`, then
    UBSan's signed-overflow test +0x200 and `sext.w s7`); len = MAX_STORED limited to left + avail_in (`+0x210 bltu
    65534,left`; `+0x230 bltu avail_in, 65535 - left` -> +0x65c: len = left + avail_in) and then to have' = avail_out -
    have (`+0x23c bltu` / `+0x664 bgeu`). len in s5, left in s7 and (64-bit) in a2 *)
Definition b2_l (X : deflate_state) : Z := ds_strstart X - ds_block_start X.
Definition b2_hv (X : deflate_state) : Z := cs_avail_out (ds_strm X) - hdrb X.

(* the model's slen with the wrap32 of a sum below 65535 removed *)
Lemma slen_valA : forall X, 0 <= ds_block_start X <= ds_strstart X -> 0 <= cs_avail_in (ds_strm X) ->
  slen X = (let s := (if ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) <? 65535
                       then ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) else 65535) in
            if cs_avail_out (ds_strm X) - hdrb X <? s then cs_avail_out (ds_strm X) - hdrb X else s).
Proof using .
  intros X Hb Ha. unfold slen, sL1, sleft, MAX_STORED. cbv zeta.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); [|reflexivity].
  rewrite wrap32_mod, Z.mod_small by lia. reflexivity.
Qed.

(* both: UBSan's signed-overflow test of `(long)strstart - block_start` (+0x1f4 .. +0x200: sgtz, sub, slt, bne): the two
   bits agree for 0 <= block_start <= strstart < 2^31 *)
Local Ltac ovf_side :=
  lazymatch goal with |- (if 0 <? ?b then 1 else 0) = (if szwrap 64 (?a - ?b) <? ?a then 1 else 0) =>
    rewrite (szwrap_small 64 (a - b)) by lia; destruct (Z.ltb_spec 0 b); destruct (Z.ltb_spec (a - b) a); lia end.

Local Ltac b2a_runA dirs rds X :=
  run_gen (PHA ++ [(27, ELit 1); (11, EVar 35%nat); (13, EVar 36%nat); (14, EVar 37%nat)]) 40%nat dirs rds
    [(37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
    [szwrap 32 (cs_avail_out (ds_strm X)); hdrb X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)];
  try solve [spill_rd]; try solve [ovf_side]; try u64_side.
(*             (AU speed helper): b2a_runA with run_gen_open and without its tail; the tail on side goals *)
Local Ltac b2a_runA_open dirs rds X :=
  run_gen_open (PHA ++ [(27, ELit 1); (11, EVar 35%nat); (13, EVar 36%nat); (14, EVar 37%nat)]) 40%nat dirs rds
    [(37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
    [szwrap 32 (cs_avail_out (ds_strm X)); hdrb X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)].
Local Ltac b2a_side := try solve [spill_rd]; try solve [ovf_side]; try u64_side.

Definition RDS1 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 65534)].
Definition RDS2 : list (option expr) := RDS1 ++ [RVal (ELit 0); RVal (EVar 40%nat)].

(* a register whose value nests the lw-loaded fields' sign extensions: drop the inner ones first (in range), then
   the outer ones *)
Local Ltac szreg X HR :=
  lazymatch goal with |- getr _ ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?(szwrap_small 32 (cs_avail_out (ds_strm X))) by lia;
    rewrite ?(szwrap_small 32 (ds_strstart X)) by lia;
    rewrite ?(szwrap_small 32 (ds_block_start X)) by lia;
    rewrite ?(szwrap_small 32 (cs_avail_in (ds_strm X))) by lia;
    rewrite ?szw_subA;
    repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
  end.
Local Ltac seqz_reg HR := fail.
Local Ltac b2a_fin X :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | szreg X HR | seqz_reg HR
                          | match goal with |- getr _ ?r = ?g =>
                              let A := fresh "A" in symex_reg HR r as A;
                              match type of A with ?T => idtac "REGFAIL" g "VAL" T end end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.

(*             (AU speed helper): b2aA's in-proof Ltac, moved here for its two branch lemmas *)
Local Ltac slen_by X :=
    rewrite slen_valA by lia; cbv zeta;
    destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.

Lemma b2aA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdrb X) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdrb X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdrb X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x1cc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b2_l X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b2_l X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 12; 13; 14; 15; 16; 17; 21; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRG P27 P11 P13 P14 Hbs Hss Hai Hao Hhv.
  (*             (AU speed helper): the branch lemmas of the helper module DStA6a_2h1 *)
  destruct (Z.leb_spec 65535 (ds_strstart X - ds_block_start X)) as [C1|C1].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_2h1.b2aA_1; eassumption.
  - destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535) as [C2|C2].
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_2h1.b2aA_2a; eassumption.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_2h1.b2aA_2b; eassumption.
Qed.

(** * +0x244 -> +0x708 (break) | +0x2a8 (the block) (both): zlib 1.4's `all = len >= left && len - left == avail_in`
    (`+0x244 bgeu len,left`, else all = 0; `+0x274 subw`, `+0x278 xor`, `+0x27c seqz`), then len <u min_block (SP + 80;
    `+0x254` / `+0x288`) and the break test (+0x28c: flush != 0 && all && (flush == 4 || len != 0), `+0x2a4 beqz`).
    a0 = all, a1 = flush - 4 for +0x2a8 *)
Local Abbreviation MINBA := (if ds_pending_buf_size ds - 5 <? ds_w_size ds then ds_pending_buf_size ds - 5 else ds_w_size ds).
Hypothesis HPBS : 5 <= ds_pending_buf_size ds < 2 ^ 31.

Lemma MINBA_rng : 0 <= MINBA < 2 ^ 31.
Proof using HPBS HWF. pose proof (DeflSlow6_1_free.wf_wsz _ HWF). destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) ws); lia. Qed.

Definition all_c (len lft ai : Z) : bool := (lft <=? len) && (len - lft =? ai).
Definition brk_c (len lft ai : Z) : bool :=
  (len <? MINBA) && negb (negb (flush =? 0) && all_c len lft ai && ((flush =? 4) || negb (len =? 0))).
Local Ltac b2b_runA dirs rds len lft ai :=
  run_gen (PHA ++ [(27, ELit 1); (11, EVar 35%nat); (21, EVar 36%nat); (23, EVar 37%nat); (12, EVar 37%nat);
                   (17, EVar 34%nat)]) 24%nat dirs rds
    [(36%nat, 65536); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)] [len; lft; MINBA; ai];
  try solve [spill_rd]; try u64_side.
(*             (AU speed helper): b2b_runA with run_gen_open and without its tail; the tail on side goals *)
Local Ltac b2b_runA_open dirs rds len lft ai :=
  run_gen_open (PHA ++ [(27, ELit 1); (11, EVar 35%nat); (21, EVar 36%nat); (23, EVar 37%nat); (12, EVar 37%nat);
                   (17, EVar 34%nat)]) 24%nat dirs rds
    [(36%nat, 65536); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)] [len; lft; MINBA; ai].
Local Ltac b2b_side := try solve [spill_rd]; try u64_side.

(* the all bit: seqz ((len - left) ^ avail_in), both 32-bit values sign-extended *)
Lemma allbitA : forall d ai, 0 <= d < 2 ^ 31 -> 0 <= ai < 2 ^ 32 ->
  (if Z.lxor (szwrap 32 d) (szwrap 32 ai) mod 2 ^ 64 <? 1 then 1 else 0) = (if d =? ai then 1 else 0).
Proof using .
  intros d ai Hd Ha. rewrite (szwrap_small 32 d) by lia.
  rewrite lxor_mod_pow2 by lia. rewrite (Z.mod_small d (2 ^ 64)) by lia.
  assert (Hb : (szwrap 32 ai) mod 2 ^ 64 = if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64).
  { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). destruct (Z.ltb_spec ai (2 ^ 31)) as [L|L].
    - rewrite (Z.mod_small (ai + 2 ^ 31) (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite <- (Z.mod_add (ai + 2 ^ 31) (-1) (2 ^ 32)) by lia.
      rewrite (Z.mod_small (ai + 2 ^ 31 + -1 * 2 ^ 32) (2 ^ 32)) by lia.
      rewrite <- (Z.mod_add (ai + 2 ^ 31 + -1 * 2 ^ 32 - 2 ^ 31) 1 (2 ^ 64)) by lia.
      rewrite Z.mod_small by lia. lia. }
  rewrite Hb.
  destruct (Z.eqb_spec d ai) as [E|E].
  - subst ai. rewrite (proj2 (Z.ltb_lt d (2 ^ 31)) ltac:(lia)), Z.lxor_nilpotent. reflexivity.
  - destruct (Z.ltb_spec (Z.lxor d (if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64)) 1) as [T|T]; [|reflexivity].
    exfalso.
    assert (Hn : 0 <= Z.lxor d (if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64)).
    { apply Z.lxor_nonneg. destruct (Z.ltb_spec ai (2 ^ 31)); split; intros; lia. }
    assert (E0 : Z.lxor d (if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64) = 0) by lia.
    apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. clear T Hn Hb. revert E0. destruct (Z.ltb_spec ai (2 ^ 31)) as [L|L]; intros E0; [exact (E E0) | clear - Hd L E0; lia].
Qed.

(** * +0x244 -> +0x28c (len <u min_block: the break test) | +0x2a8 (the block): the all bit in a0
    (`+0x244 bgeu len,left`: else `+0x248 li a0,0`; `+0x274 subw a1,s5,a2`, `+0x278 xor`, `+0x27c seqz`),
    a1 = flush - 4 (from a7) *)
Definition b2b1A_pc (len : Z) : word :=
  if len <? MINBA then ((waddr! (AddrAU.f_deflate_stored + 0x28c)) : word)
  else ((waddr! (AddrAU.f_deflate_stored + 0x2a8)) : word).

Lemma b2b1A : forall regs m1 m X len lft,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= len < 65536 -> 0 <= lft < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2b1A_pc len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if all_c len lft (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HPBS HWF.
  intros regs m1 m X len lft HDI HAF HSPL HRG P27 P11 P21 P23 P12 P17 Hl Hf Hai. open_m HDI HAF HSPL HRG.
  pose proof MINBA_rng as HMB.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C8.
  unfold b2b1A_pc, all_c.
  destruct (Z.leb_spec lft len) as [PL|PL]; cbn [andb].
  - rewrite <- (allbitA (len - lft) (cs_avail_in (ds_strm X))) by lia.
    destruct (Z.ltb_spec len MINBA) as [TM|TM].
    + b2b_runA_open [true; false; false] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 38%nat)]
        len lft (cs_avail_in (ds_strm X)).
        6: acc_open. 7-8: (try symexF_acc; ob_side; b2b_side). 6: (try symexF_acc; ob_side; b2b_side).
        5: rg_open. 6-7: (rg_rest; ob_side; b2b_side). 5: (rg_rest; ob_side; b2b_side).
        4: (ob_fb; ob_side; b2b_side). 3: (ob_vb; ob_side; b2b_side). 2: (ob_pins; ob_side; b2b_side).
        1: sc_open. 1-6: (symex_auto; ob_side; b2b_side).
       
      (b2a_fin X).
    + b2b_runA_open [true; false; true] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 38%nat)]
        len lft (cs_avail_in (ds_strm X)).
        6: acc_open. 7-8: (try symexF_acc; ob_side; b2b_side). 6: (try symexF_acc; ob_side; b2b_side).
        5: rg_open. 6-7: (rg_rest; ob_side; b2b_side). 5: (rg_rest; ob_side; b2b_side).
        4: (ob_fb; ob_side; b2b_side). 3: (ob_vb; ob_side; b2b_side). 2: (ob_pins; ob_side; b2b_side).
        1: sc_open. 1-6: (symex_auto; ob_side; b2b_side).
       
      (b2a_fin X).
  - destruct (Z.ltb_spec len MINBA) as [TM|TM].
    + b2b_runA_open [false; true] [RVal (EVar 38%nat)] len lft (cs_avail_in (ds_strm X)).
        6: acc_open. 6: (try symexF_acc; ob_side; b2b_side).
        5: rg_open. 5: (rg_rest; ob_side; b2b_side).
        4: (ob_fb; ob_side; b2b_side). 3: (ob_vb; ob_side; b2b_side). 2: (ob_pins; ob_side; b2b_side).
        1: sc_open. 1-3: (symex_auto; ob_side; b2b_side).
        (b2a_fin X).
    + b2b_runA_open [false; false] [RVal (EVar 38%nat)] len lft (cs_avail_in (ds_strm X)).
        6: acc_open. 6: (try symexF_acc; ob_side; b2b_side).
        5: rg_open. 5: (rg_rest; ob_side; b2b_side).
        4: (ob_fb; ob_side; b2b_side). 3: (ob_vb; ob_side; b2b_side). 2: (ob_pins; ob_side; b2b_side).
        1: sc_open. 1-3: (symex_auto; ob_side; b2b_side).
        (b2a_fin X).
Qed.

(** * +0x28c: the break test: a2 = (flush != 0) & all & ((flush == 4) | (len != 0)) (`snez a2,a7`, `seqz`, `or`, two
    `and`s); `+0x2a4 beqz a2` -> +0x708 (out, s11 = 1) : on to +0x2a8. Decided case by case on literal pins *)
Definition PHAk (k : Z) : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := PHA ++ [(17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit k)].

Definition b2b2A_pc (b : bool) (len : Z) : word :=
  if negb (negb (flush =? 0) && b && ((flush =? 4) || negb (len =? 0)))
  then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2a8)) : word).

Local Ltac b2b2_run k bv l18 pvl dirs :=
  run_gen (PHAk k ++ [(27, ELit 1); (10, ELit bv); (11, ELit (k - 4)); (21, l18)]) 12%nat dirs (@nil (option expr))
    [(36%nat, 65536)] pvl;
  try solve [zcond_close].

(*             (AU speed helper): b2b2A's two case sweeps as Ltacs taking the hypothesis P11 (one sentence per
   case goal) *)
Local Ltac b2b2_g0 P11 :=
  lazymatch goal with
         | E : flush = ?k, P10 : getr ?rg 10 = zw ?v |- _ =>
             let v11 := eval vm_compute in (k - 4) in let v10 := eval vm_compute in v in
             change (getr rg 11 = zw v11) in P11; change (getr rg 10 = zw v10) in P10;
             first [ b2b2_run k v10 (ELit 0) (@nil Z) [true]; blk_fin1
                   | b2b2_run k v10 (ELit 0) (@nil Z) [false]; blk_fin1 ]
         end.
Local Ltac b2b2_g1 P11 :=
  lazymatch goal with
         | E : flush = ?k, P10 : getr ?rg 10 = zw ?v, P21 : getr _ 21 = zw ?l |- _ =>
             let v11 := eval vm_compute in (k - 4) in let v10 := eval vm_compute in v in
             change (getr rg 11 = zw v11) in P11; change (getr rg 10 = zw v10) in P10;
             first [ b2b2_run k v10 (EVar 36%nat) [l] [true]; blk_fin1
                   | b2b2_run k v10 (EVar 36%nat) [l] [false]; blk_fin1 ]
         end.

(*             (AU speed helper): b2b2A's case len = 0, b = true *)
Lemma b2b2A_1t : forall regs m (b : bool) len lft,
  HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> 0 <= len < 65536 ->
  len = 0 -> b = true ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x28c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2b2A_pc b len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH.
  intros regs m b len lft HRG P27 P10 P11 P17 P21 P23 Hl.
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  unfold b2b2A_pc.
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  (* the pattern names only section variables (flush) and pattern variables: a proof-local name in a pattern is not
     found *)
  intros LZ Hb. subst b.
  rewrite LZ in P21 |- *.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, P17 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
    6: (b2b2_g0 P11). 5: (b2b2_g0 P11). 4: (b2b2_g0 P11). 3: (b2b2_g0 P11). 2: (b2b2_g0 P11). 1: (b2b2_g0 P11).
Qed.

(*             (AU speed helper): b2b2A's case len = 0, b = false *)
Lemma b2b2A_1f : forall regs m (b : bool) len lft,
  HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> 0 <= len < 65536 ->
  len = 0 -> b = false ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x28c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2b2A_pc b len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH.
  intros regs m b len lft HRG P27 P10 P11 P17 P21 P23 Hl.
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  unfold b2b2A_pc.
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  (* the pattern names only section variables (flush) and pattern variables: a proof-local name in a pattern is not
     found *)
  intros LZ Hb. subst b.
  rewrite LZ in P21 |- *.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, P17 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
    6: (b2b2_g0 P11). 5: (b2b2_g0 P11). 4: (b2b2_g0 P11). 3: (b2b2_g0 P11). 2: (b2b2_g0 P11). 1: (b2b2_g0 P11).
Qed.

(*             (AU speed helper): b2b2A's case len <> 0, b = true *)
Lemma b2b2A_2t : forall regs m (b : bool) len lft,
  HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> 0 <= len < 65536 ->
  len <> 0 -> b = true ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x28c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2b2A_pc b len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH.
  intros regs m b len lft HRG P27 P10 P11 P17 P21 P23 Hl.
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  unfold b2b2A_pc.
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  (* the pattern names only section variables (flush) and pattern variables: a proof-local name in a pattern is not
     found *)
  intros LZ Hb. subst b.
  destruct (Z.eqb_spec len 0) as [LZ0|LZ0]; [exfalso; exact (LZ LZ0)|].
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, P17 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
    6: (b2b2_g1 P11). 5: (b2b2_g1 P11). 4: (b2b2_g1 P11). 3: (b2b2_g1 P11). 2: (b2b2_g1 P11). 1: (b2b2_g1 P11).
Qed.

(*             (AU speed helper): b2b2A's case len <> 0, b = false *)
Lemma b2b2A_2f : forall regs m (b : bool) len lft,
  HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> 0 <= len < 65536 ->
  len <> 0 -> b = false ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x28c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2b2A_pc b len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH.
  intros regs m b len lft HRG P27 P10 P11 P17 P21 P23 Hl.
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  unfold b2b2A_pc.
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  (* the pattern names only section variables (flush) and pattern variables: a proof-local name in a pattern is not
     found *)
  intros LZ Hb. subst b.
  destruct (Z.eqb_spec len 0) as [LZ0|LZ0]; [exfalso; exact (LZ LZ0)|].
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, P17 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
    6: (b2b2_g1 P11). 5: (b2b2_g1 P11). 4: (b2b2_g1 P11). 3: (b2b2_g1 P11). 2: (b2b2_g1 P11). 1: (b2b2_g1 P11).
Qed.

Lemma b2b2A : forall regs m (b : bool) len lft,
  HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> 0 <= len < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x28c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2b2A_pc b len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH.
  intros regs m b len lft HRG P27 P10 P11 P17 P21 P23 Hl.
  destruct (Z.eqb_spec len 0) as [LZ|LZ]; destruct b.
  - exact (b2b2A_1t regs m true len lft HRG P27 P10 P11 P17 P21 P23 Hl LZ eq_refl).
  - exact (b2b2A_1f regs m false len lft HRG P27 P10 P11 P17 P21 P23 Hl LZ eq_refl).
  - exact (b2b2A_2t regs m true len lft HRG P27 P10 P11 P17 P21 P23 Hl LZ eq_refl).
  - exact (b2b2A_2f regs m false len lft HRG P27 P10 P11 P17 P21 P23 Hl LZ eq_refl).
Qed.

(** * +0x244 -> +0x708 (break) | +0x2a8 (the block), the two pieces composed *)
Definition b2bA_pc (len lft ai : Z) : word :=
  if brk_c len lft ai then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2a8)) : word).

Lemma b2bA : forall regs m1 m X len lft,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= len < 65536 -> 0 <= lft < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (b2bA_pc len lft (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if all_c len lft (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HPBS HWF.
  intros regs m1 m X len lft HDI HAF HSPL HRG P27 P11 P21 P23 P12 P17 Hl Hf Hai.
  destruct (b2b1A regs m1 m X len lft HDI HAF HSPL HRG P27 P11 P21 P23 P12 P17 Hl Hf Hai)
    as (R1 & Hms1 & HRG1 & A27 & A21 & A23 & A10 & A11 & A17 & Hfr1).
  unfold b2b1A_pc in Hms1. unfold b2bA_pc, brk_c.
  destruct (Z.ltb_spec len MINBA) as [TM|TM]; cbn [andb].
  - destruct (b2b2A R1 m (all_c len lft (cs_avail_in (ds_strm X))) len lft HRG1 A27 A10 A11 A17 A21 A23 Hl)
      as (R2 & Hms2 & HRG2 & B27 & B21 & B23 & B10 & B11 & Hfr2).
    unfold b2b2A_pc in Hms2.
    exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity). exact (Hfr1 r Hr).
  - exists R1. split; [exact Hms1|]. repeat (split; [assumption|]). exact Hfr1.
Qed.
End Walk.
End FXG.
