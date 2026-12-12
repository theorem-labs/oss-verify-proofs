(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET     (                    ,                                 +                     the range WITHOUT addr!, as the placed DeflKitF6a): 1 code place(s) where an 11-15 Both image value stood in DECIMAL -> the AU value by name; the family's forms: (the 11-15 image range -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); the 11-15 image shadow -> rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo); the .got slot / shadow variable -> AddrAU.a___asan_memcpy_2 / AddrAU.d___asan_shadow_memory_dynamic_address = ShadowA.A_SHGOT / A_SHVAR; a call return -> addr! (AddrAU.f__tr_stored_block + 0x39c)); 0 comment place(s) whose 11-15 listing addresses became symbol + offset. retarget_r5 (TOOLS         ,            ): no hex literal to retarget. *)
(*                SPEED EDITION (PROOF ONLY) over my pristine port, by                    (the pipeline of my FlushPendF6a edition): fp_hid hiding around symexF; keep_arith (Require LiaFastL, no lia override) in div_lia0, and div_lia0 first in side_closer on a shadow-division goal; the      open-assert split (the placed ASan InitBlk6a ed.2 block l.175-250 word for word + run_open_gen, each run's six asserts one sentence each); the sc / sok / acc obligations cut (       L1SymSplitE1 l1sx_cut_*, l1sx_go; obF_acc_cut) into range sentences from a per-goal       (round dsq1); PROOF-USING PINS from the PRISTINE port's Suggest lists (round dsq1); the closed statements are kernel-compared with the pristine port (                     ). *)
(*     VALUES KEPT (                   decimal-trap rule;                                     ): every decimal literal left in this text's code inside an image range is the 2^16 bound of a stored block's length (len < 2^16, MAX_STORED + 1), a VALUE, not the image floor; the shadow base SHB (and SHB + 1) is outside every image. *)
(*      DONOR (                   /       ):                                                                                                                 (byte-equal to src-bo17b); the       source is replay-refused and was never opened. Statements as the donor states them. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the trip's inline read_buf (+0x634 -> +0x19c), its first piece: n = min(avail_in, len) = len, avail_in -= n, __asan_memcpy(next_out, next_in, n) (rb0A; U: ReadBuf6u.rb_a / rb_b). Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                       's open-assert closers, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                 keep_arith (prune_arith_ctx), no lia override *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_8 () := KReplay.lz_vm "#%OrC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DStA6a_1?DSTORED_FRAME6a!t2w<!t2,!t/p:!v;&A6a4AF!u2y4SPLA!t#w6HREGSA!{825Logic2eq00C8!{0[PropExec4getrK!|dD!}y>1Z!}r/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2lt!uT@1!s`>eC!#3Rw<cs_avail_out!t1y7ds_strm!uS<3pow!uT}tota!uT%!xj^7BitsLib2BR!}5n6Segs6a8s6a_segs!#7QxFd!w@=mul!w@y>ds_lit_bufsize!uPyRZ!u3y9ds_wind!zU{7ds_prev!t+}head!v:~_!xB$!}iyds_hash!t1$!#:-9x00I!~'[4LibA5ExecF7mstepsF!#:|gmkst!~yu7s6a_romC>!t$l!#>2&83FXG4Walk8rb_tower!#FO;4bool00!#6@^9!#<+$Tac6reg_inK!t;<list!#>$3!sF31K!t{A2!#8=f6BR!#90b8DSLayout;dsl_scalars!swh:dsl_arrays!}Al9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#EG7notK!#Q=B2!vDf5cell!xyi8p!#<K%!u/<3na!~_?!sE$1!{Zl6ZIface7arr_len!s~xge!#3Kh6p!#>w$!srjhea!{_aZ!#53&z!#53q6p!#JR$!tkg9zsl_inpu!#=7n<DeflBlkApi6a:zsl_outA!#UMo!#Fh+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#LF<sub!tDx<region_facts!tM=ad!|ei6zp_out!t7<6of_natC!#8P;length!#Hxx:cs_out_!#4>b!uc'5zp_in!tzy8cs!~`t!y+,5dsh_K!t%x9dsh_flush!#c1x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!}>&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#D=d!|-'8z!#E3&!#g#mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#KK75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#pvA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T6e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#HH<di!#Ec_!#x2,6szwrap!#Efx;!#vu'in!uC=ltb!tMyCds!#\I-_!#qY{5UBT_dI!t%m7TrApi6a3UBT!$-Zo!t#'6ubt_S1!t$|8!#O3<modulo!tHv9ubt_strm1!t'~m8!t'v7ubt_pb!u-w8ubt_win1!#I]_@DeflSlow6_1_free6wf_wsz!s{ulb!#~^x8apart_ijC4!zW&9micromega;ZifyClasses;rew_iff_rev!#D52Peano2lt!siB5mkrelI!#fV?!$/d34Znat5Nat2Z6inj_lt!$1z72eq!$/f4!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!~A;>pow_po!tX'!#z}7!$4;$!$2c<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$@B=!#w<$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#|WA1!sxA=!sx0C!xo<4fin!#dc_:FillWinMem5apar!#dD,5Lists7ListDef3nth!xk=prod!$$x]!#7e'!#iy%_free:zr_!#]G%K!tGA!#u+s3arr!#9,m4DS6a9ds6a!#qUl<zsl_next!$&Ic!sx'=zsl!$?|,!syl!$>I+!#<ww!$#o$_i!#l=;3fst!zXq3ZRF!t==snd!#UB@;bv_unsigned!#[a76eq_ind!$5vd3rdn!$$wC1!$V+:?!s<26BvBase=Z_to_le_byte!#r,<7add_0_!|Vo!#u|0zrh_OK!#<tL2!#8|C5Psatz06!sOK2!tLN1!#=z?3!sD@2!#=zE8!sJF5!sJF3!#<eD!sIF2!#=0H!spF7!spI1!$@C8or00K!#:p96Forall02I!#\O^!#XI$8sidecond!$=E`!st+c_deno!#7'_!$>9+3mkE!#4]<app!t5i6NoVa!$4\`!ss,2F!$A-i3F0'K!xOo5K!#^hh4expr0:!stp2!stp1!vVp1K!$hc?5Instr;branch_!sX$2!sXT1!uvp;!stp3!uDT5!wFp3!stf6!#H^$0!#\Hn9!#hp$Sym6sh0_rd!#hXi2ed!#@gRbytes_le_to_Z!#Bx78!#Bx$_r!#4Kh=symex_read_le!#B%;9mod_small!#[qA9and_morph!sOB6eq_if!$F\88!#]E$f!t;C6mkapp2!sLB3in!#^b68ZifyInst7Inj_Z_Z!#^CDapp!#@NE7!#>G75False!#>J-!sC-3and!$g+=7div_po!#Fh<Bdiv_lt_upper_b!#UT$!#@fB5K!#@?:2!s@<1!#@YB1!#?ce9scs!#?dn=!tj%_of!$:Rb!sz,7pins_okI!#7Gn0!w{E4!#4Jjv!v#j8vb_go!#BTk8f!sup7rg!su$I!#9pl0!}]Amo!$k=<=mod_pos!}X%!sMAneg!sM25!#4e$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#PeJ4!zG>3Pol!$wTA3!t6K5!sOK7!#3]e7flat_ok!sqf6sok_ok!#=tJ>Riscv!sE+8store!tXb!{J,>!#=Y$!s{'!#9t2!#rB%e!#qXEe!#;IA7!#sQ%!#{Q<to_na!#7]i8!}r&!~i]!$lb,6acc_in!sqg<rng_acc_litZ!$kg~k4FRsd!t0~lk3FRs!u9~!u9$z!#?r6!#];:3!ue~!ue$z!z[_7!z[%F7accs!}wb!sr'8run_acc!$?6o!up&24dsCB!}Ei;entry!%92$!ung<symexF!#tZ%!#7:d9sym!%:x%!#T3p<!stp4!#?qfs!wR$!$Cb]!sr51I!wIp!#bcf3run!%@2=N00!#oL@5bv_eq!#>xfregs!#>xj_reg!#F\jchang!$tr`!st-sr_pi!$xF`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#QSd!vF+_log!#vd[7CatExec6w!#u_$!#<%~>!#vm&_sx32B!$729x!#UW`!zK,:!%+[$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*            the placed ASan twin's form (                   rule; the port had it GLOBAL) *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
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
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*           (    ): keep only the Z-arithmetic facts before a whole-context div_mod_to_equations / lia; the port's
   tactic stays the fallback *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | ~ ?A => is_arithZ A
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith := LiaFastL.prune_arith_ctx.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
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
Proof using HL.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
            (*           (    ): shadow-address divisions first, over the Z-arithmetic context *)
            | lazymatch goal with |- ex _ => fail | |- context [_ / 2 ^ 3] => div_lia0 end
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

(*           (    , after            's placed ASan TrStored6a     edition): the disjunctive facts hidden while symexF
   runs (unhidden right after) *)
Local Definition fp_hid (P : Prop) : Prop := P.
Local Ltac fp_hide :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | fp_hid _ => fail
             | context [_ \/ _] => change (fp_hid P) in H
             end
         end.
Local Ltac fp_unhide := unfold fp_hid in *.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(*           (    , proof only): the placed ASan r2 InitBlk6a ed.2's open-assert block, l.175-250 word for word *)
(*             (     /     , proof only;                   /       ): the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as       's                  (placed) does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*           (    ): obF_acc without its last step, for one access goal per range sentence *)
Local Ltac obF_acc_cut :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; pose proof (ubt_win1 _ _ U) as UW1;
  clear U;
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


(** * +0x588 (both, the trip's join): `beqz s5` (len == 0) -> +0x170 (the back edge's test). len != 0: the shadow of
    s, s->strm (UBSan: not null, aligned), the shadow of strm + 24 and next_out; read_buf(strm, next_out, len),
    ret +0x5c4. The both code CALLS read_buf (ASan inlined it: the template's rb0A / rb1A / rbt* pieces) *)
Definition rb0_pc (len : Z) : word :=
  if len =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x170)) : word) else ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf) : word).

Lemma rb0A : forall regs m1 m Y len,
  DI m1 m Y -> AF m -> SPLA m -> HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> 0 <= len < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x588)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (rb0_pc len) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len
    /\ (len <> 0 ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OUTB + Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y))))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x5c4)) : word))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros regs m1 m Y len HDI HAF HSPL HRG P21 Hl. open_m HDI HAF HSPL HRG.
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C0, Z24. rewrite Z.add_0_r in C0.
  (* no store: no apartness fact is needed, and each disjunction multiplies a failing lia; the shadow reads take the
     bounds of s and strm *)
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A01 A06 A16.
  unfold rb0_pc.
  Local Ltac rb0_fin :=
    cbn beta iota;
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
      split; [reg1 HR Hfr|];
      split; [first [intros ?; exfalso; lia | intros _; repeat split; reg1 HR Hfr]|];
      fr_weak Hfr
    end.
  destruct (Z.eqb_spec len 0) as [E|E].
  - subst len.
    run_open_gen (DStA6a_2.PHA ++ [(21, ELit 0)]) 8%nat [true] (@nil (option expr)) (@nil (nat * Z)) (@nil Z).
    (*                 the six open asserts, one sentence each *)
    (*                step 2: acc, 0 goals *)
    6: (fp_hide; obF_acc_cut).
    (*                step 2: sok, 0 goals *)
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    (*                step 2: sc, 1 goals *)
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    1: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    rb0_fin.
  - run_open_gen (DStA6a_2.PHA ++ [(21, EVar 36%nat)]) 24%nat [false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(36%nat, 65536); (37%nat, 2 ^ 64)] [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm Y)))].
    (*                 the six open asserts, one sentence each *)
    (*                step 2: acc, 4 goals *)
    6: (fp_hide; obF_acc_cut).
    6-9: (try symexF_acc; try fp_unhide; scm).
    (*                step 2: sok, 4 goals *)
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    5-8: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    (*                step 2: sc, 9 goals *)
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    1-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: match goal with H : regs_ok _ _ _ |- _ => idtac | |- ?g => idtac "LEFTGOAL" g end.
    rb0_fin.
Qed.

(** * +0x5c4 (both): read_buf's return: the shadow of s, s->strm (UBSan: not null, aligned), next_out += len (the
    shadow of strm + 24; UBSan: no wrap, next_out and the sum not null), avail_out -= len, total_out += len (len
    zero-extended, `sll` / `srl`); `j` +0x170 *)
Definition rb_tower (B : word -> option byte) (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y))) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes B (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 32)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) - len)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 40)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) + len)).

Lemma le_bytes_sx32B : forall x, Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 x) = Z_to_le_bytes 4 x.
Proof using . intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.

Lemma zext32_smallB : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(* a field's shadow byte (in the shadow band) is apart from bytes of the z_stream (in LowMem / HighMem) *)
Local Ltac sh_strm_apart :=
  lazymatch goal with |- ?a / 2 ^ 3 + 2147450881 <= _ \/ _ <= ?a / 2 ^ 3 + 2147450880 =>
    let AT := fresh "AT" in let Hd := fresh "Hd" in let Hq := fresh "Hq" in
    pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & AT & _);
    unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AT;
    assert (Hd : 0 <= a < 2 ^ 47) by (destruct AT as [AT|AT]; lia);
    assert (Hq : 0 <= a / 2 ^ 3 < 2 ^ 44)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    destruct AT as [AT|AT]; [right | left]; lia end.

Lemma rbtA : forall regs m1 M0 Y len,
  DI m1 M0 Y -> AF M0 -> SPLA M0 -> HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  0 < len < 65536 -> len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 64 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x5c4)) : word) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x170)) : word) (rb_tower M0 Y len) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HL HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  ltac2:(KReplay.run1z (kr_t_DStA6a_8 ()) [] "#:tRp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007JS1Eg008nS1Ff3f2f1O<g00:OS1G!s]:Q1EQ1Ff3O8g00;jS1H!sO%!sF$5flush!sN$f4O5g00=CS1I!sH&spf7O3g00>^S1J!uZ%?8S1Kf8g00@?S1LQ!vd$@bS1MQ11!vU$!vz$NO1S1OO1S1Pg00A@S1Qg00A\S1RQ15Q1PO2dO3O2g00B?S1Sf4O1!t9$CIS1Tg00CdS1Ug00D@S1Vf5O2S1WQ1Uf5Q1M!ws7!s%/!wd$X!wF%YO1!s$%S1Z!s,%[O1S1\O1S1]O2O2Q!t=$D^S1^f6g00E:S1_g00F]S1`f7!sZ%aO2Q1UQ1ag00H;S1b!tT'!y:&c!s6$!y1$dO2S1e!t$&Q1^Q1Vg00HXS1fQ1`f!y,&g!sw&gQ1bQ!se&!u,$hO2S1iO2O2f7Q!y-H!xO&;f:f9O<!uE%J;S1jg00KBS1k!vP:1!s/-!s%5!sA+!uX&lO1S1mO1S1n!vp'!vv'o!s71!s;%p!wn=1Q1oO1S1q!s\5r!tz=!sT6sg00L]!v5=O6S1t!vZ1g00N5S1ug00NRS1v!sV$O1!tE$!~G$wO2S1xf;f:O;!vj%P7S1y!wNM<f;g00QOS1zf:O1g00RoS1{!s2&TMS1|f:O1Q1`f:O1O?!y<$JQ!~i$UkS1}!sD%}!th&O3!sG/WKS1~!sG%~!sG-JQ1CQ1v!s?%!uJ'O3O2O2!|q$XnS20Q1>!s%$Tg00YHS21Q1kp,3RNGg00ZVS22p,2fxf?Q1LQ1<!wP-!y$+1!s24!y^57O1S23O1S24!wl$25!s,%6!x-3!x6+27Q1QO3S28f=g00[]S29O5Q!t^'0!t^42!zc4!s+'!t4?:!t4&;g00]7S2<f=f<f;O3Q29O5O4!w-$!#5Q,0O3S2=!wD'=Q1K!tY&5Q1P!sr&>O2S2?Q1Sf;!wP%6Q15O1S2@Q1Jg00^]S2Ag00_=S2Bf0g00`JS2CQ2@!sp'MQ1NO1!su$Q!s?31!#6K$2D!sG;m!s`>lO1S2E!sG;!va+!~=%2FO1S2G!su=!sG%H!sG&g00`jS2IQ2@!y~$!s$+S2J!z/$aJS2KO3S2L!v[,2f1O2S2MQ1KfAf1O2O3!#;]$i201rpB1120!zp%i211RpB0121O2f0Q1jQ1kQ1pQ1rQ1sQ!~23Q1xf=f<!}f$Q!}aO?f>Q1zf=O1Q1{!s,%|!s,%`f=!}R0Q1}!s?%!}M6Q1~!sB%!}H7=!}H7!tvS@f?Q1zf>!tv%!s,$|!s,%`f>!tv4>!tv>>!tv;>!tv5Q!#39,Q!#34,!}O+CQ28fAQ!}c22;Q2<fAf@f?!|i0!|Y/!|A%?!tQ$2@Q!y<+!y3%E!y3/!y-/!y%/!v]NBfAQ1zf@!v]%!s,$|!s,%`f@!v]4A!v]>A!v];A!v]6!s{/B!s{>B!s{;B!s{3!wXDGQ28fE!wX9EfDfC!wXBC!wX:I!wXG!ub'D!ub>E!ub;E!ub4!s]/F!s];F!s]1!v?DKQ28fI!v?9IfHfG!v?BG!v?:M!v?M~fH!uD;I!uD1g00a!#5PDKfJf=!#C~&c5S2N!sY/fK!sR'fJO8!sK%dFS2OQ1k!sB%fJ!uc$g00eVS2PfJO1!s5%g3S2Q!sM'p!sM,hBS2R!tY+fK!xQ$g00iOS2S!sz%g00jYS2T!xl%2SfKg00kgS2Up,1pO1Q1xO3!#Jn$m:S2V!uy$A!sw&0O1g00mSS2WQ1@O1S2XO3O1S2YQ!sP'!w6$1Q!s?%!#9;&21x!w@$!w>$!s$,!tP$!v21L!v2+K!v2$Q!v,%!s=$fK!xj&PfK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!{8DPQ28fN!{89NfM!tm$!{8?L!{8:R!{8F!vu2N!vu+M!vu/O!vu$N!vu+N!vu/O!sV$N!vu5O!vd+O!vu3O!vuAQ!vuG!tl+P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!xaDTQ28fR!xa9RfQ!tk$!xa?P!xa:V!xaG!vS$R!vS$Q!vS+R!vS/!xq%R!vS5S!vB+S!vS3S!vSAU!vSE!tW%S!tW/T!tW$S!tW5!tF,T!tW3T!tWAV!tWB!x&DXQ28fV!x&9VfU!ti$!x&?T!x&:Z!x&GPfU!v>/W!v>$V!v>5W!v,+W!v>3W!v>AY!v>C!tK+X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!waD\Q28fZ!wa9ZfY!tg$!wa?X!wa:^!waG!v2$Z!v2$Y!v25[!uy+[!v23[!v2A]!v2A!t62\!s}+\!t63\!t6A^!t6>!w@D`Q28f^!w@9^f]!te$!w@?\!w@:b!w@G!uu-^!ud+_!uu3_!uuAa!uu?!sh%`!sy3`!syAb!sy<!vnDdQ28fb!vn9bfaf`!vnB`!vn:f!vnGSfb!u`3c!u`Ae!u`=!sf%d!sfAf!sf:!vFDhQ28ff!vF9ffefd!vFBd!vF:j!vFIf!uMAi!uM:fV!#R\OifhQ1zfgO1Q1{!s,%|!s,%`fg!#R\%g00n5S2ZQ1kfig00o>S2[!ti'MQ13O1g010LS2\g010kS2]!s8$1JS2^Q1CQ1zfhO1O2g012bS2_!s:/O7!v\$!t''14:S2`!t''cQ2\!s%$]!#\v$aQ!sw&{!sc%Q!sr&{!sr95FS2b!sr-!se+|!se1|!se-g016RS2c!sj'7cS2d!sj%!v`&1SQ1`!sX$6!sV%8oS2e!sV$!sH$!sD'4!sD%:>S2f!sA23!sA%;aS2g!wrMjfi!sg'<g01==S2h!sK$!vk&!u~&!uF&!sQ'5O!#<N'!~{FmQ28fk!{[9kfjfi!{[Bi!{[:o!{[G!x#$kQ!ys3!xp'!x+'zfj!x+/!s5&!xk/lQ!yZ0!yM-k!yM1k!s`6!yH:!s`0|!s`0c!s`&!y>7k!y>&Q!y9%l!xv+k!y9&Q2f!s<2!#5o$!y/Nmfl!sb'<Q!y&-k!y&%!s,$!u$$!sL'!y&1!us+m!vU<l!vU1l!vU3m!vU<!s`0|!s`0c!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!|WNqQ28fo!|W9ofnfm!|WBm!|W:s!|WLo!x<<n!x<1n!x<3p!x<<o!x<1o!x<3p!x<9o!x<1p!w~+o!x<-!s<1!x<Tqf!sb+!x<0o!x<%!s,$!u$$!sL'5!{i7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<${!s,%!u$$!sL'5!{,LuQ28fs!{,9sfrfq!{,Bq!{,:w!{,Ls!wX<r!wX1r!wX3t!wX9s!wX1t!wB+s!wX-!s<1!wXTuft!sb'!wX0s!wX%!s,$|!s,%!sL%5!zI0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$|!s,%!sL%5!yeJyQ28fw!ye9wfvfu!yeBu!ye:{!yeG!vt$w!vt9v!vt1x!v^+w!vt-!s<1!vtTyfx!sb'!vt0w!vt%!s,$|!s,%!sL%5!y%-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$|!s,%!sL%5!xYH}Q28f{!xY9{fzfy!xYBy!xY9p+01@!x\G!vO${!v9+z!vO-|!s<+{!vOW}f|!sb'!vO0{!vO%!s,$|!s,%!sL%5!x4+ff}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$|!s,%!sL%5!wqEp+01BQ28!vy$!ww8!w;%~f}!wzB}!wz=D!wzGf!t7$!v@+~!v@V!uC$p+01AQ1`!su$!vI2!s:&Q1{!s0+|!s0+!sX+5!ww&!tGQC!vi%!sm%A!tG6A!tG+A!tG+A!tG+AO1O5!wtGF!wt&D!wt<D!t],!wzA!sI%!w}<H!w}G!vCQE!u0%!ui%C!vC$1Tg01>VS2i!sG$O1Q1T!sz&!s6+Q2Rg01@4S2j!t1@!t#&DO1O!vB$!tB%!#\\&!s3$g01AMS2k!s\'O2S2lQ!sK%!#Y\/p+01G!#g^A!xN0E!xN+E!xN+E!xN+E!xNKJ!xN&H!xN<H!ti$!uV$!xNEF!xN=L!xNC!s@%f0Q!wb%G!wb2H!wb'Q!w]IG!w]'I!sd%!w]-HQ!wK=J!#hwB!t`,I!t`RH!t`'J!sd%!t`-I!t`>K!#iI?!y'0I!y'+I!y'+I!y'+I!y'KN!y'&L!y'<L!tg$!uB$!y'EJ!y'=P!y'K!w<,K!w<RK!w<'!sd$L!w</L!w<>N!#jhB!tNKL!tN'N!tS$!tN/M!tN>O!#k==!xb0M!xb+M!xb+M!xb+M!xbKR!xb&P!xb<P!te$!u@$!xbEN!xb=T!~gM!w&KN!w&'!tr%!w&/P!w&>R!#l_Ap+01Q!sf>S!#l_;!wh0Q!wh+Q!wh+Q!wh+Q!whKV!wh&T!wh<T!tc$!uP$!whER!wh=X!whM!sq$S!vB>V!vBIT!vB+T!vB+T!vB+TO1O5g01AjS2m!#>AB!$[R'ra!#>N-,2HHO<!v#$!$Wu$E!sD$O2Q1^!sN&!$Wh'1Q11Q2HO1S2nO1S2oO1S2pO2S2qO2S2rO2S2s!sq-Vp,1SO2S2tQ1^g01CLS2u!#OW$!$U]1!$Py-1Q2DO1S2vO1S2w!$OO4xO2S2yQ!tB%zO2S2{!tB'UQ1V!#i4'O2S2|Q1^Q2u!#iH,u!uC$!$@N'2S2}O2!ss$O2S2~!u4/!#`M'!v'$!sm$!#`^&!s[/30!s[1b!s[3b!tJ1!$>Y'2S31!sm-2!sm1U!sm3!#t;,!s[,3!s[1d!uq+34!s^'!s:&!w:02GO1S35O1S36!vt$37O2S38!vt%39O2S3:!t%/g01CiS3;!yh$!t/%<!t/&!s;+Q2ug01E5S3=g01EUS3>Q1Cg01F5S3?Q1`!uo'!se$@O1S3AQ1_!s?/S3BO2S3CO2S3D!u[+E!tU/GVS3F!tU+Q1U!tR$!s8'!#]3$g01HaS3G!t%1HO2S3IO2S3J!t%+KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3R!#5N%sQ3R!#4?F[!#4?%Y!#4?;Yp+01Xp+01W!#4?DW!#4?<]!#J:F!u,$1TQ2{Q3Q!u6G_!u6&]!u6<]p+01\!ub$!u6E[!u6=a!u6G!u,$1TQ2~Q3P!u6Gc!u6&a!u6<ap+0!#6@$_!u6E_!u6=e!u6G!u,$1TQ30Q3O!u6Gg!u6&e!u6<ep+01d!ub$!u6Ec!u6=i!u6F!u,%1TQ32Q3N!u6Gk!u6&i!u6<ip+01h!ub$!u6Eg!u6=m!u6G!u,$1TQ33Q3M!u6Go!u6&m!u6<mp+01l!ub$!u6Ek!u6<21!u6G!u,$1TQ3:Q3L!u6F23!u6%21!u6;21p+020!ub$!u6Eo!u6=5!u6G!u,$1TQ3EQ3K!u6G7!u6&5!u6<5p+024!ub$!u6D23!u6=9!u6GEQ3Kg01J@!#B?d^Q1VQ1F!#=i$1FQ1EO2O2g01K[!t'i!sN'O2S3SQ1^!s6'Q1M!$h:$3TO2S3U!tC$M:!tC]A!tC'g01NWS3VQ2l!#Da92vO1S3WO1S3XO2S3Y!uj&P1!tMU!$sy=1Q18O1S3ZO1S3[!#Dd33\!u0,S3]!#^/$QTS3^Q!#\u&3\O2S3_!s-&`!zr$^p,1Sg01RlS3aO2S3b!s=%!#E#+2}O2S3c!s='!#DO-S3d!s='!#D1&31O2S3e!s='!#CY-S3f!s='!#C8%g01T6S3gO2S3hQ3^!#BH,!#AX$iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3p!sz$`Q3o!}1G?!}1&=!}1<=p+0!s0%;!}1E;!}1=A!}1G!u,$1TQ3bQ3n!u6GC!u6&A!u6<Ap+02@!ub$!u6E?!u6=!$i;F!u,%1TQ3cQ3m!u6GG!u6&E!u6<Ep+02D!ub$!u6EC!u6=!$fqF!u,%1TQ3dQ3l!u6GK!u6&I!u6<Ip+02H!ub$!u6EG!u6=!$ehF!u,%1TQ3eQ3k!u6GO!u6&M!u6<Mp+02L!ub$!u6EK!u6=Q!u6G!u,$1TQ3fQ3j!u6GS!u6&Q!u6<Qp+02P!ub$!u6EO!u6=U!u6G!u,$1TQ3hQ3i!u6GW!u6&U!u6<Up+02T!ub$!u6ES!u6=Y!u6GhQ3i!vu%!%6=<!#9O$+02W!$kF%1UDS3qp+02XO!$k1$1VbS3rQ1k!s;$p,1SQ3a!u,%!s=,!#9H/!sB4`!sB>!#9R,!sB4!#9W,!sB4!#Un&3g!sB%1C!s%$!#9],f1O2S3s!#U>$!$}w%3tQ3DO2S3u!#Ye$f2O2S3vg01X6S3w!t,&]f4f3O4!v}%S3x!w-+000i234len'!w<$3i242P!s2%4!vL%YIS3y!tu,!#s'&FO2S3zQ2k!w9%O2S3{O!sY&Z`S3|!w9,!uA-F!uA0}!s:$tQ3JO2S3~Q!tg1!t_%!tY/\CS40!we53Q1TQ!s?+!$OK0!s?,!#=D/3!#]3%3IO2S41!sK&Y!#W_,3I!zM'!zG%!s$7!|RG\!|R&Z!|R<Z!tI$!vM%!|RDX!|R=!$^8F!{p%Z!w]%!z<+[!{k9[!{k>[!{k>[!{k>[!{k>[!{k;3sQ3uQ3vQ!{7+`!{7042!yN>Q!z|+[Q3zQ!zd&Q!z_%[!z_/3}Q3~Q!ssA!y?%[!z>;[!z>;[!z>3!z3+\!z3S!vQ/\!x$9\!x$>\!x$>\!x$>\!x$>\!x$Ma!x$13!x$H\!x$5\!x$63!x$E\!x$;\!x$;\!x$<]!x$P!#33F`!#33%^!#33;^!tG$!uw%!#33C\!#33<!$f'F!xM+^!y|9_!y|>_!y|>_!y|>_!y|>_!y|Md!y|14!y|H_!y|5_!y|64!y|E_!y|;_!y|;_!y|<`!y|Q!vO/`!wg>`!wg>`!wg>`!wg>`!wgMe!wg15!wgH`!wg5`!wg65!wgE`!wg;`!wg;`!wg<a!wgN!~cGd!~c&b!~c<b!tE$!uu%!~cD`!~c=f!~cOb!yc>c!yc>c!yc>c!yc>c!ycMh!yc16!ycHc!yc5c!yc66!ycEc!yc;c!yc;c!yc<d!ycO!vM/d!wI>d!wI>d!wI>d!wIMi!wI17!wIHd!wI5d!wI67!wIEd!wI;d!wI;d!wI<e!wIL!~+Gh!~+&f!~+<f!tC$!us%!~+Dd!~+=j!~+Of!yE>g!yE>g!yE>g!yEMl!yE18!yEHg!yE5g!yE68!yEEg!yE;g!yE;g!yE<h!yEM!vK/h!w'>h!w'>h!w'Mm!w'19!w'Hh!w'5h!w'69!w'Eh!w';h!w';h!w'<i!w'J!}HGl!}H&j!}H<j!tA$!uq%!}HDh!}H=n!}HOj!y#>k!y#>k!y#L30!y#1:!y#Hk!y#5k!y#6:!y#Ek!y#;k!y#;k!y#<l!y#K!vI/l!ve>l!veM1!ve1;!veHl!ve5l!ve6;!veEl!ve;l!ve;l!ve<m!veH!|dF30!|d&n!|d<n!t?$!uo%!|dDl!|d<32!|dOn!xa>o!xaM4!xa1<!xaHo!xa5o!xa6<!xaEo!xa;o!xa;o!xa;30!xaI!vG-30!vGM5!vG1=!vGG30!vG430!vG6=!vGD30!vG:30!vG:30!vG<1!vGF!|$G4!|$%32!|$;32!t=$!um%!|$C30!|$=6!|$N32!xCM8!xC1>!xCH3!xC53!xC6>!xCE3!xC;3!xC;3!xC<4!xCFg01]^!~W'g01_?g01_Z!s8'!|'$g01a3!s83bH!s\-cSQ2Cg01e0S4?g01f:g01gDQ1<g01gjO2O1Q2IQ4?O1O3!vD$g01i>!sw%1g01j^!s2&!td%fIO3!uZ$g01l=S4@!t:-mES4A!%=2&!s%/aO1S4BO1S4CO1S4DO1S4EO1S4FO1S4Gg01n\S4HO5Q!sv,Q4HQ4Gg0203S4I!$l$&!sF+5Q4AQ4GQ!s\15!s\%Q4IO!$U=F39!{{&7!{{<7p+036!t&$!{{E5!{{=;!{{F!u=+7!uS88!uS-!vA%!&0e:!uQ$O5!vO0:Q2u!#v6+!$5J02HO1O1S4JO1S4K!s2%LO2S4MQ37O2S4NQ4G!$8U'!s~64M!sy-mO1S4OO1S4PO1S4QO2S4RQ4GQ!$TU6NO1S4SO1S4T!tF%UO2S4V!t3=36O1O2S4W!sx%g021FS4XQ4V!$VR0!%zB$4YO2S4ZO2S4[!$88<!s%;1!s%?2!&-A64\O1S4]!s@5!sJ/^!s,%_O2S4`!u`;dO2S4a!vU1!vt%bO2S4c!s^:!sD%d!s^%Q4XQ4cQ!uv%eQ!t@%f!vz=4TO1S4gO2S4h!}3%1cS4iQ1dg0231!$Ss14j!xyD2Q23O1S4kO1S4l!s^'m!x{44P!v1%nO2S4o!to>K!sh%p!ye81Q1O!w-+2S4q!tnGD!tH%r!s['sQ4G!td'\!sB%t!sn>X!s\%u!w7-q!w7&v!w7&w!se>9O1S4xO2S4y!tF&2FO1S4z!sZ;hO2S4{!|\;!&-T-w!u3%|!z:/O2S4}!yP;!wC$~!vx;!s+$!st450!w&GEO1S5!s[-2!vL,50!vL%53!vL%54!sw>8O1S55O2S56Q4GQ!vD$!u>5UO2S57!t1$AQ1Cg024SQ2kg0250!z~&Q3TO2S58!$`B-Q!s5/n010!s#$20000S59!%GC0!s$3!#9bF>!#9b%<!#9b;!s'$;!uB$!#9bD:!#9b<@!#9bN<Q!#8+>=Q!#7a$!#783=Q!#7$$!#4o3=Q!#4d$!#4P3=Q!#4E$!#4/3=Q4h!s?$j!s?5m!s?$o!s?5!~`$!~@4=Q!}v%!}i4=Q!}Y%!}C4=Q!}0%!}$4=Q!|u%!|>4=Q!|3%!{a4=Q!{?%!{%4=Q!zn7=Q!zc%!yrD!sq/>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV;>!wV8>!wVH!~HG!%64%3!%64;3@p+03?!tD$!~HE>!~H=D!~HO@!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR;A!yR8A!yRI!so/B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;;B!w;8B!w;F!}eG!%;}%3!%;};3Dp+03C!tB$!}eE!%;}<3H!}eOD!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y7;E!y78E!y7G!sm/F!vx;F!vx;F!vx;F!vx;F!vx;F!vx;F!vx;F!vx;F!vx;F!vx;F!vx;F!vx8F!vxD!}/G!%@^%3!%@^;3Hp+03G!t@$!}/E!%@^<3L!}/OH!xt;I!xt;I!xt;I!xt;I!xt;I!xt;I!xt;I!xt;I!xt;I!xt;I!xt;I!xt8I!xtE!sk/J!v];J!v];J!v];J!v];J!v];J!v];J!v];J!v];J!v];J!v];J!v]8J!v]B!|QG!%D+%3!%D+;3Lp+03!{k$!%D+D3!%D+<3P!|QOL!xY;M!xY;M!xY;M!xY;M!xY;M!xY;M!xY;M!xY;M!xY;M!xY;M!xY8M!xYC!si/N!vB;N!vB;N!vB;N!vB;N!vB;N!vB;N!vB;N!vB;N!vB;N!vB8N!vB@!{sG!%G=%3!%G=;3Pp+03O!t<$!{sE!%G=<3T!{sOP!x>;Q!x>;Q!x>;Q!x>;Q!x>;Q!x>;Q!x>;Q!x>;Q!x>;Q!x>8Q!x>A!sg/R!v#;R!v#;R!v#;R!v#;R!v#;R!v#;R!v#;R!v#;R!v#8R!v#>!{=G!%Jj%3!%Jj;3Tp+03!zr$!%JjD3!%Jj<3X!{=OT!w{;U!w{;U!w{;U!w{;U!w{;U!w{;U!w{;U!w{;U!w{8U!w{?!se/V!ud;V!ud;V!ud;V!ud;V!ud;V!ud;V!ud;V!ud8V!ud<!z_GZ!z_&X!z_<Xp+03W!t8$!z_EV!z_=\!z_OX!w`;Y!w`;Y!w`;Y!w`;Y!w`;Y!w`;Y!w`;Y!w`8Y!w`=!sc/Z!uI;Z!uI;Z!uI;Z!uI;Z!uI;Z!uI;Z!uI8Z!uI:!z%G^!z%&\!z%<\p+03[!t6$!z%EZ!z%=`!z%O\!wE;]!wE;]!wE;]!wE;]!wE;]!wE;]!wE8]!wE;!sa/^!u-;^!u-;^!u-;^!u-;^!u-;^!u-8^!u-8!yKGb!yK&`!yK<`p+03_!t4$!yKE^!yK=d!yKO`!w&;a!w&;a!w&;a!w&;a!w&;a!w&8a!w&9!s_/b!tk;b!tk;b!tk;b!tk;b!tk8b!tk6!xmGf!xm&d!xm<dp+03c!t2$!xmEb!xm=h!xmOd!vg;e!vg;e!vg;e!vg;e!vg8e!vg7!s]/f!tP;f!tP;f!tP;f!tP8f!tP4!x7Gj!x7&h!x7<hp+03g!t0$!x7Ef!x7=l!x7Oh!vL;i!vL;i!vL;i!vL8i!vL5!s[/j!t5;j!t5;j!t58j!t52!wYGn!wY&l!wY<lp+03!t-%!wYEj!wY<40!wYOl!v1;m!v1;m!v18m!v13!sY/n!sr;n!sr8n!sr0!v{F42!v{%40!v{;!$J'$o!t+$!v{En!v{=4!v{N40!un:41!un741!un1!sW/2!sW82!sW-!vEG6!vE&4!vE<4p+043!t&$!vED42!vE=8!vEO4!uS85!uS-!vk%!'CE,!t2$!$Oh$!tH%!tE%9!'@d%55!'CH$5:O2Q1Sp,1!%Dz$!sU:4b!sU&;!sU$Q4_O1S5<!sW=1MQ4kO1S5=!s_&>!s_%2uQ4!%DP$!$<Y$?!$<Y%@O1S5A!sv@23O1S5B!sv&C!sv'!$>],!'H9%5DO2S5EO1S5F!tpASO1S5G!sx&H!tp-Q5E!to&I!to$O1S5J!sr@1nO1S5K!sr&L!tl04x!sh%M!sh@5!u2$N!sh&O!sh1g!sh%P!v@A4O1S5Q!sh&R!sh%1MQ4]O1S5!uc$TO3!sd9c!s\&U!xO&MO1S5V!'C8&O!#AZL4;!|R&9!|R<9!z[$p+047!|RE7!|R==!|RF!uc/;Q!{UB<Q!{G$!{?7<Q!{%$!zb7<Q!zL$!z'7<Q!ym$!yR7<Q!y<$!y'7<Q!xm$!x\7<Q!xF$!x64<Q!x$$!wx6!sg2=!uY==!uY==!uY==!uY==!uY==!uY==!uY:=!uY9!zQG!%a,%4!%a,;4=!vc$p+04!%a,D4!%a,<4A!zQR?!wU=@!wU=@!wU=@!wU=@!wU=@!wU=@!wU:@!wU:!se2A!u<=A!u<=A!u<=A!u<=A!u<=A!u<:A!u<7!yiG!%e`%4!%e`;4A!vD$p+04!%e`D4!%e`<4E!yiRC!w8=D!w8=D!w8=D!w8=D!w8=D!w8:D!w88!sc2E!tw=E!tw=E!tw=E!tw=E!tw:E!tw5!y/G!%iY%4!%iY;4E!u}$p+04!%iYD4!%iY<4I!y/RG!vs=H!vs=H!vs=H!vs=H!vs:H!vs6!sa2I!tZ=I!tZ=I!tZ=I!tZ:I!tZ3!xMG!%lp%4!%lp;4I!u^$!w7$!xME!%lp<4M!xMRK!vV=L!vV=L!vV=L!vV:L!vV4!s_2M!t==M!t==M!t=:M!t=1!wkG!%oM%4!%oM;4M!u?$!vU$!wkE!%oM<4Q!wkRO!v9=P!v9=P!v9:P!v92!s]2Q!sx=Q!sx:Q!sx/!w1G!%qH%4!%qH;4Q!tx$!us$!w1E!%qH<4U!w1RS!ut=T!ut:T!ut0!s[2U!s[:U!s[,!vOG!%ra%4!%ra;4U!tY$!u9$!vOE!%ra<4Y!vORW!uW:X!uW,g026Zp!&-UR!&,r'HO<g0285!s\'O2g029!'Y-+0O!%m]%p,1S!sC$:h!sC+1!te&Cg02<BS5!'NZ$!$kJ$XQ1!tl%<b!sV+2!ss'!%']'!sx$>?!sH+3!sx'Q5W!%+&+!sx%Y!sx'?\!sV+4!sx,U!sx-A7!sH+5O3Q2|g02B!${Q&3HWF!yb&^Q1MQ1YO!'gE-!&5@$!s5'!sG$[!%$n$g02Ch!sk;3O!'dX-!+&%$!'}b+bQ1cQ4xO2S5Z!sq&E=S5[!x#^Q2]!':C&g02F[S5\g02GFS5]!sA-!tX&V!tr'O2S5^g02G^S5_g02HCS5`!w6$]Q3=Q1Ug02HbS5aQ2]Q1Vg02IDS5bQ1CQ1VO2S5c!';`'!ul'!sD&!t-,d!yj$I^S5eQ3@O1S5f!&9?%3AO2S5gg02JCS5h!$ud'5i!sG&4q!wF&V!s?&j!s4'vO!%nr/S5kg02K4S5l!y>3mQ!&PW$1V!s7&n!s4'YO2S5o!sm1pQ5l!zu-qQ2tQ!sX,XO2S5r!sX1sg02KeS5t!xB$!sz$!%z7%Q1cO2S5v!u&'Y!wD+!uC%w!si'!%xR%S5y!sQ&!s_%zg02LMS5{g02LiS5|!t0%f1O3pB0000i252HapB0125S5}Q5zQ5{Q5j!#3W,5S5~Q!tj%2pO2S60Q!t_+2p!t_+2q!vn'S6!&Zl%S62!sw'!tG$2p!tG,!tA&63!sH&!sv&q!w[-!sF$4Q5!~}$!ug%65!vl$!x2'5?!x2266Q5h!$x3'67!sN'0O2!s\-3!s\38!uV&3XO2S69!uV,3X!uV+3Y!uV,!%I,%S6;!uV03X!uV5<!uV0!sk,!uV'=!tI&1dO2S6>!tI,1d!|x,e!tI,?!s/'@!tI01d!tI5A!tI0!sk,!tI'BQ5hQ4!ya&6C!yz'V!vJ/4[!vJ3D!s\$!%'l%6E!sN'c!s\0e!s\3F!u]&4xO2S6G!u],4x!u]+5Z!u],H!s/'I!u]04x!u]5J!u]0!sk,!u]'K!w$'hO2S6L!w$-h!w$,i!tI,M!s/'N!w$1h!tI5O!w$1i!tI3P!zL$!#h5%6Q!tq'E!zL0I!vJ3Rf2Q5bg02MMS6Sg02N3S6TQ!~3&O2Q5veS6UO1S6VQ6Mf5Q!s3%WQ6Hf:!s3&XQ6?f=!s3&YQ6:fB!s3&ZQ61fE!s3&[Q5xQ2Ig02NTS6\O1g02O@S6]Q!s3'`S6^Q1C!s3$P>S6_!s3+\S6`g02Q@S6a!s;'QkS6bg02RJS6cQ6cg02RjS6dg02SJS6e!#=q$T5S6f!#8P'6gg02TXS6hQ!s<&!#8H'6iO4g02U?S6jO7g02U_Q!t;&Q6!|@$kg02VAf0!vR$Q2Ag02W3S6lO2S6mQ1J!s9&Sf0f2O2Q6lO3dg02X?!tM%f1O3O4S6ni264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5^f0i297__arith!s<$9i2:8__sat145!s8$:i2;!s8'3!s8$;i2<!s8&39!s8$<i2=!s8'7!s8$=i2>!s8'!s\%>i2?!s8'1!s8$?i2@!s8&2!sn%@i2A!sJ'0!s8$A!sP'B!s>'2!s8$B!sz'C!s>'4!s8$Ci2D!s8'!u6%Di2E!s8'6!s8$E!tp'F!s>'8!s8$F!uB'G!uf'!tR%Gi2H!s8'!u0%Hi2I!s8'!t^%I!s+$;i2J!s>'!t^%J!s+$:i2K!s>'!tR%Ki2L!s8'!vP%Li2M!s8'!t^%Mi2N4cstr!s4$NO4Q5\Q5!#@T'Q2\Q4GO1S6o!~c&!#?b&BO2S6pQ5_Q!#@U0Q5a!#@74dQ6oQ5B!#@@%!sb%qO<Q5fQ5gQ5iQ5kQ5mQ5pQ5qQ5sQ5uQ5yQ5}Q5~Q60Q62Q63Q64Q65Q66Q67Q68Q69Q6;Q6<Q6=Q6>Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6IQ6JQ6KQ6LQ6NQ6OQ6PQ6QQ6RQ!~u$Q!~n$Q!~g$Q!~`$Q!~Y$Q!~R'!~@$Q!~H&Q!~C&Q!~>&Q6`!|w,bQ!~&$Q6dQ!}x$Q6iQ!}c+!uk%rO4Q6jO7Q6kQ6n!w:$!wr%!wf%8Q6pf!y#%!zk%:!xa%!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s8-B!sJ-C!s+$D!s+$E!sh-F!sz-G!s+$H!s+$!y{&!s+$!yo&!s+$K!s+$L!s+$M!s+$NO4O@g02X^S6sg02YkS6tg02ZGS6u!%NF$O2S6vQ2]g02ZgQ3!#J]%2sp!#H=0O6S6wg02\@S6x!%O$%1VQ1VO4S6yO4S6zQ6tQ6v!yp+6wQ!s?%{O2Q!#IDc4E!{\']Q4E!#I0/lO1S6|O2S6}!{R:]Q1VQ5cQ4EQ6|!{H&!sX%~!{H~!{H~!{HPg!{H,!uk$70!{HD}!{H~!{Ht!y/&4EQ!#5X&6|!~&%71!y#9!xv%6~!#5I%!#5>~!#5>~!#5>N70!xt$!#53C71!xi~!xitS72O@Q6sQ!#4+'4E!#4#'73!#4#d!#4z%!#4++!s7+!#<Z0!|g%4!#<ZK!z@'!#<O~!#<O~!#<OR!#3zD74!#3z~!#3zs!z7+{Q73O2p+03>!'1c04bO!'1c%!s0%|!s0+`!s0&!$>C$!#`a$!'pY&p+04cO1O2!%cq'!sF0{!sF,!+HC7!'_r&!sM-~!sM2g02\`S75Q!'&-$!sO&1Q3H!so0uQ3=Q3>Q1CQ!''s$!sO'O2O1S76!''p%!s<'S77O2!&Rx%!&p%&!s9$1^Q3AQ76O!#|+'!#kpH!&/^%4!&/^;4fp+04ep+04!&/^D4!&/^<4j!#hGI!wk1e!wkBf!wkIf!wk9Q!wf/f!wfKf!wf,8!wf,!s<$S79!wf59!wf,8!wf0!uH8g!uHIg!uHFg!uHKg!uH,:!uH,!s<$S7;!uH5;!uH,:!z-Q!&+D%4!&+D;4jp+04ip+04!&+DD4!&+D<4n!z-S!wD$i!wDIj!wDFj!wDKj!wD,<!wD,!s<$S7=!wD5=!wD,<!yd>!tw$k!twFk!twKk!tw,>!tw,!s<$S7?!tw5?!tw,>!y;N5!&$s%4!&$s;4np+04mp+04!&$sD4!&$s<52!y;S!vs$m!vsFn!vsKn!vs,@!vs,!s<$S7A!vs5A!vs,@!xj2!tN/o!tNKo!tN,B!tN,!s<$S7C!tN5C!tN,B!xAM!%}4%5!%}4;52p+051!xm$!xAD5!%}4<56!xAI!vJ-!%f8$!vJF52!vJ,D!vJ+!s<%S7E!vJ5E!vJ,D!}\4!t/73!t/,F!t/,!%rI$7G!t/5G!t/,F!wQK8!wQ&6!wQ<6p+055!w}$!wQE4!wQ=:!|lM!v'75!v''!v$,!s9&!u}2!sE+!+tW$!v1'!sx5!sF&!s&$2!sf67!sfB7!sf,!w0G<!w0&:!w0<:p+059p+058!w0E8!w0=>!w0G!ub19!ubB:!ub,g02^4!uG$!#O@'+05;p+04]!$\&,5<!$Y0'VO2S7HQ4G!$&E+5g02_N!sP&=!s>+!#P2%1S!tE&<O1p+045O7!s~,=Q!'Mh-4bO2S7I!t'$!'Lv-!u95<!x]-5g02``!sw&>!tM<=!tM%6!tM/>!tM01dO2S7JQ4C!vj,=!t7$5g02b!&-+%5?!t1<>!t1%7!t1/?!uX1gO2S7KQ4GQ1f!s\,!t1&cF!#Sr^!#Sj'4EQ4GO!#Zg'5O2S7L!#ZgA4GQ55!#i2&!sX$MO<Q5e!w?3?!w?%S7NO1!z6&3=Q7N!z/$!#[I~!#[I~!#[IPf!vB,O!#TCCL!#TC~!#TCji2O5cstr!ty%O!s+$NO4O>Q2S!zJ%g02ddS7PQ!#i/$!#[q&g02eA!#ij>!#\7%QO3g02fSS7R!sh&7Q!&6K$!#5d$!'=:-2g0S7SQ1<f0O2S7T!{/%7TQ38O2O2S7Up+03_f1f2f1f0O2O2i2P2HxpB012P!s+$2Q1=Q7U!'aX-5C!'aX0!sQ$1122g02gZS7V!td$H!tm$JQ1?Q6]!+p]$7WO1S7Xg02h6S7Y!~5&CQ1Sf0O1Q4GO4g02i<S7ZQ7Wg02i^S7[!#5w/!u,$\O3i2Q1z!to$Qf5p,1Sg02j[S7]p!$b?$6Q1JQ7XQ!t4+B!$b['!t6$Q7\!vg$k<!w:$!#3'+!w@4p,2HLO8!$--&!#6H&O2Q!'c_U!$<~-!wu$!wx$3\!sD$O2S7^Q2rO2S7_Q!'Z{&!s1$!#<7FI!#<7%G!#<7;Gp+05Fp+05E!#<7DE!#<7<K!#<7E!u,%1!'Z{L5M!u6&K!u6<!tK$J!ub$!u6EI!u6=O!u6F!'Z{S5Q!u6&O!u6<Op+05N!ub$!u6EM!u6=S!u6G!'Z{R5U!u6&S!u6<!tf$R!ub$!u6EQ!u6=W!u6F!'Z{S5Y!u6&W!u6<Wp+05V!ub$!u6EU!u6=[!u6G!'Z{R5]!u6&[!u6<[p+05Z!ub$!u6EY!u6=_!u6G!'Z{R5a!u6&_!u6<_p+05^!ub$!u6E]!u6=c!u6G!'Z{R5e!u6&c!u6<cp+05b!ub$!u6Ea!u6=g!u6G!u,$!#Dd4d!#Dd&`!#Dd/`O1S7a!#Dg7!#DU-!#Ds5!#Dg~!#Dg-5xfF!$:}$7bQ61p-0!s%+!#@W%!s%52CQ6\g02lZS7cg02mFS7d!$:K$moS7eQ1CQ4DO2S7fQ!s?$Q!s:&CO2S7g!s:0!$M?'S7h!s9']O2S7iO3S7jO3S7kO3g02nXS7lO2!#F_&O3S7mQ!$<i+oDS7n!s}$!s+-!#F{%f4!s6%g02obS7oQ1Cf8O2S7pf8!sJ'O4O4f2!sd0!sO%6O2S7q!sO/!s[21!tA88!se&5O2S7rO4f3!t&67O2S7s!t&=O4!#I-&g030@S7t!#I36g030dS7u!sB:1HS7v!sB7f:O6!#J-?g031lS7w!s1%2OS7!$1N$3O2S7yQ!s?$Q!s:%24O2S7z!s4&4SO2O3S7{O3g0332S7|g033YS7}!vB$!$@G$cO2S7~Q10!&N,$3S8!#xQ&O7Q2WQ6cO1Q!ui9!#L5A!tg-1!,YJ%2S81!s9'7O2S82!tj$4<S83Q7{!#LU&!tEB!w'9!$0+C7|!v7'kO2!t9&S84Q!w^:;O6S85!t\~!t\&2EO2S86!t_+7!t_;<O6S88!t_y!wZ&1!wm+9Q7|Q8!vE'!ta;=O6!t^-!x}G!s+%yQ8!z%$:Q89O3S8;!t<$!z7'S8<O8!s$'!#RR:i2R4__x1pB012Ri2S4__x!#8s$Si2T4__x3!s4$Ti2U4__x4!s4$Ui2V4__x5!s4$Vi2W4__x6!s4$Wi2X4__x7!s4$Xi2Y4__x8!s4$Yi2Z4__p!t>%Zi2[4__p!t>%[i2\4__p!t>%\i2]4__p!t>%]!#7rG1Tf8Q!'T]$0Q2uf6f!|+$=O!++`&Q1!#cl%f2f4O2Q2uf7f8O2!#cK,!sY%>f;!#M1$8>f=!#c%&!sv%f!#p\%2uQ2uf5f6O2!sZ%?!$Wk0!s+;12R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]f0Q1U!#^6'6AO1O1S8@Q1eO2Q2zQ39Q3<Q3BQ3A!#^>,1SQ8@p+06@!#`34!sj%O2O1S8A!#Q:+fNf{p!%$~&Up+069O!#X<$9!#W@,!$-7~!$-7\!#Xi%!ws+!#c&,7aO2p+05c!y1&g034cS8BQ1TQ2t!sX$y!%=r$2S8C!y3&3!+78&8D!sH&3YO2S8EO2S8F!sa&!s4%Gp+03UQ8C!#B=5!#}{%S8HO1S8I!#B@+!s7%JO2S8K!#BCT!#B7-!#BO-!#BChf?!#B7$8L!#BJ'Q!#BC,!|d$!#`<1!#>U$!u`$M!#`A'!#6kP!#6-93O6S8N!#6#Gy!#=7%2xO2S8OO3S8PQ7|!s<&4_O2S8Q!#=@K!#:C]y!#7<'R!uM;4O6O7S8S!tT,!t=98R!t@A!uX%!#@,$!#?z$3W!#?z$T!tS+UO7O8S8V!#8h<!#8`$!#7N$!#7F$!#6|,Tf1!#6g+!vy$W!|=&!#6G+!xh$Xf3O2S8Y!s=,!|a$Z!sd&2!sd$!|V$!#69&S8[!#6&3!#5X%f0Q2zQ2tp,1SfMp+04XO!$WU$!#4;4!#33$!#4;~!#4;Wi2^1H!vm$^f0O1Q8FQ8IQ!~N~!~NZQ!~GN!~=\8NQ8UO7S8\!{Y+!zPc8W!yc&S8]Q!y`C8D!y`~!y`~!y`$!y[,n21!&g+'11000!s'$Q8GQ!#:o$!$tr$38!#:o'^!#:o'!#il,S8_!sM&!#:t$`O2S8a!sf&!s4%bp+03BQ8^!#:t5h!#:t&cO1S8d!#:t,!s7$eO2S8f!{L~!{L~!{Le!#:HN37O2S8gO3S8hQ7|Q!#:='S8i!#:@D!#94e!tD%!#8y+j!#8y$k!#8ye!uR%l!#8y&!#8e$!#8[,37!#8[3m!}y>39Q34!{%+!}~%E!}~~!}~~!#8[$aQ8dQ!|5~!|5~!|5g8!z-$n!#8[+!z2b8l!#8['oQ!y`C8_!y`~!y`~!y`7!#8`:bg035=S8pg035^S8qg036lS8!':C%5hg0388S8sp+05jg039BS8t!xU$CQ1Cp,1S!s0%Q4M!s9'!+AZ%!s=%!$/a'!sC%+05f!s@'!#N=-!#LS$u!sA&!$15'!$Ko$8v!s>'f!s>1wQ2I!yN$!-&3-O3O3g039_S8x!s0$:lS8yg03<5S8zO4S8{O3S8|g03=?S8}g03>MS8~g03?[S90Q!'7m5!s%U6oO1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FO1S9GO1S9H!%2U$9IQ4_!tZ$]O1g03@iS9JQ1VO1O4S9KQ2CQ!x[$B7S9LQ2Kg03CES9MQ!sL&Q!sT-N!sT%Q8}Q9HQ1VQ4GQ!vF/!tG%OO1S9PO1S9QO1S9RO4S9S!s`&!t1'D7S9TQ9R!t+/U!sJ/Q9Mg03DiS9VQ4YQ9RO2S9W!sU/X!t[,!wz$F7S9Y!sy&4bO1O2!uw&Z!uw-!sg/[!t>'!uM/RQ4b!uM0!u;%\O1S9]O1S9^O4S9_!uE2GEQ9VQ1hQ9YQ9^Q90Q!sX%`O2S9aO2S9bQ!s`%c!u[1T!sU$!tb,d!sE4b!sE/e!u%2g03H7S9fg03IES9gQ8~Q!u{+1d!u{-hQ4_Q1MQ11Q!'6{%9iO3S9jQ9g!ul'QO3S9kO2S9l!v0-h!v]:m!v]91dQ4C!v]&!vP%nO1S9oO4S9p!sY'fQ!tz24gO1S9qO2S9r!u$&sQ4_Q!ts%tQ!te%u!t8-s!te:v!xD:g!xD,!t`%wO1S9xO4S9yQ2IQ8qO1O3S9zO3S9{O3S9|O3S9}O3S9~O3S:0O3S:1O3S:2O3S:3O3S:4O3S:5O3S:6O3S:7O3S:8O3S:9O3S::O3S:;O3S:<O3S:=g03JQS:>!#6Q&!#63$xp,1Sp+03:!#OV~!#OVq!#=vpRQ8NO7S:?!#=v+R!#=vHS:@!#=p'!#VD%0O2S:Af1O2S:BQ8X!#=r4S:Cf0Q2z!w?&4XO!%/x$!#=e~!#=eo!y?~!y?p!$|^f8!$B:C!%DZ%xO2!$BB/!x6~!x6~!x6%!%?D%MQ4JO1S:DO2S:E!%?L+:DO!%'>'bQ1c!s7$S:F!#M2':G!s/'H!%?W/:D!%?W3:I!%?W/!sk,!|:$5S:J!yl~!ylXfI!#h?$:KQ:G!#4:[!#\H,!#daQ4JO1O3S:L!#gC&!#KPH!tw%8]!#R1%1!#cf$!w62!#4P%f0!#cR&Q!#4J/M!yf-!{@~!{@Yi2_!%;v&!t|%_i2`!s8&5!}P%`!s+$!#4t~!#4tv!yvB!#~LVy!#lh0:M!sVD6hQ8P!#nM+!z0@!#;V'f0!#;U$NQ1Uf0Q8W!#Y6%12Rf0!$Jo$!s^$!#60~!#60oO:Q20Q7WQ7W!$:T%!$M=-i!&4i$g03KmS:OQ!#Qd$kQ!#Q_agQ!#Q_6eO2S:PQ!#Q_1hO1O1S:QQ!#Q_1!s>&R!#Q_:Q8xO3Q8yQ8zO4S:SQ9IO2!&8R%!#Fe&O4Q7ZQ7W!xB%!%eE&Cg03M7S:Uf0O1Q:OQ:S!#G6'2O3S:VO2i2a2bs!y3$aO2eQ!#U,+Q8{Q9KO4eQ8pQ8qQ8|Q9NQ:<Q5c!$%I%:O!sJ$!sx'S:WQ:WO3!sk4NO4eS:X!sn-SQ:;g03N4S:Y!wA'1C!x/?jQ!,:C%4GO4Q!uY,Q!uT&!#hb'3!$?U%a!s-&Qg03NRS:Z!#H&/!$T&,!#Z`+UQ!t\$!$`},C!$+'&!sI'0O!$,@$Q!#4Q~!#4Q~!#4Q1!#3bB83!#4:+!#3`@S:[!vN+f0!vG%1!s>$\f!'tK+O1S:]!s]$!#Bi~!#Bip!%l9-!'dt%uQ55Q3=!%O;$:^O2S:_O2S:`O2g03OfS:a!sZ,:`Q5\!#pb&U!s>/O2S:b!#{E$!sB2!t6/55O2S:cO2S:dO2S:e!t3$PIS:fQ34Q:b!s+$eg03Q2S:gQ34Q34Q5bp-0Q34O2O3Q5_Q!$4\%U!we$!wy$!#DW$C!#3-$QXS:hQ1U!$^o%1i2b1y!sM$b!sS%S:i!|A5!$g5%!xL+2Q:`Q:dg03R6S:j!tC'!s%/b!tO0!s19!%kX$C!t+%g03R\S:k!ty+S?S:lQ1b!ty&4O2i2c1m!sc$ci2d1n!s1$dS:m!vc$c!%lQ&!va$nQ:_Q:cQ!tl9u!tlFu!tl/Q!tg'Q:lQ1u!tb,!t]%!tX'o!x7%Q7MQ:^Q55g03ScS:p!$k7%!s%%3=Q3=!tD:5`!t>&3=f0O1!t-&2S:q!$k_%7MO<S:rOBOBS:sO<O6!#4Q~!#4QE!#Kp$!zv%t!#Kh,c!#Kh':d!#K]+u!s/'v!#K]0c!#K]4w!#K]0d!#K]2x!#5t+:uQ6WQ6Mf8!#J7%yQ6HQ6YQ6?Q6ZQ6:!$lc%:K!#CTE!#W`R!#v0F!$An':zO7S:{!#w/b!#D=$!#KZ+<O3S:|!t3+}O7S:~!#K]B!zM$TQ:A!#ov%2qO2S;0O2S;1Q1TQ8XQ1Uf1Q!-{\$S;!#Km/!#8;,p+04GO!%_\$!#Kl-!$oJ4!#7e$!#8C~!#8CJ_!s+$!#KT/O4O3O6O8Q7HQ!$kO,!#EDD!#BQ&HO2Q1VO2!#@L<!sO&RO2S;3!#@Q-!#B&3S!#Bo0UQ::!#MD~!#MD~!#MD2!$Q_U!#[O$!#MD+;4!|O'g03THS;5!#N@W83Q6g!#Mh&6!|=HU!#b?&;6!#A:%1Q!&'v$3TlS;!+R>4!|721[!|70!#AN~!#ANj!$v9%!#I~'!z|$8Q:WO3O1!zw4U!zw1XQ:9f|!sg1WO2!#J_8X!sb1[Q:8Q!#jK+!#?t+37Q7Ip+02f!{z~!{zq:@Q:C!$#3$!#65-D!#hG~!#hGvS;9!#hJ~!#hJ~!#hJWg!#hJH37!#hJ~!#hJxS;!#9I<:EQ:HQ:IQ!#f{~!#f{XQ!#ftan!#ftIhQ7|Q!#faYo!#fa'37O2S;;!#fd<!$9[-P!#fi~!#fip!s+$!#A{5S;<!#fT~!#fT~!#fTl!$BS04bO2S;=O3S;>!#@O'?!soA;>Q6hQ8h!#fmT!$AC$!tB%@O2S;AQ1UQ;@Q8l!#fy+Q!#Z;~!#Z;v!#ftG!#H,&Z!#df6:TO3Q:V!#HA=[!#d237Q!#cT/_Q:6Q!#b?+Q!%E6$8uQ8ufZ!#b2%8!#V4$!#@}$P!#a~~!#a~|!{~6!$w3-2O2S;Bf!#<>'O4S;C!#<CH8:Q83Q8:!#bHG!s+$S!t_&!$j{'0f1O2S;DQ;D!#bY&!s+$Sf0!$hG5D!$PH%;EO1S;F!%:^-!t9$!#b|~!#b|s8uQ:`O2Q:a!s1%!#bM%!#Xn$8uO2S;GQ1U!sN'S;H!#bR$!s<,dO2S;IO2Q:fQ;GQ;H!s+$IQ:g!s/$G!#b+%;G!#b+A:i!{]%!#]B%8u!#aH&Q!#]%~!#]%K:tQ:vQ:wQ!#[j6Q!#[c?!$rg;2CQ6\Q7c!%'/0EO2S;J!s:'gQ7iO3O3Q!%&_$!sX2fQ7j!sB+!%&{&O3!|r3!%%T/!%&G1rf5!%%9,!s2-S;K!%&@;5!}n&4O2S;LO4f3!%%q-S;!#TIc7|Q81!#:x'N!$VEC<!sHC!#U5+!#_tR!$~i;7O6S;OO7S;P!t&[!$|Q;8O6S;QO7S;R!$lSy6hQ89!w$+S!tW;9O6O7S;T!#b<B!x?G!#7J&S;U!#7zC6hQ!#b['O7!$~W+!#G[GS!s+$T!s+$U!s+$V!#Gs%B012[!s+$\!}M<8XQ!${v'1!#:9$Vf3O2S;W!#cV%XQ3vQ!$|\$8O2S;!$[^$>f:O2S;ZQ1!-,s%f7O2f<O2S;[!#6S,=!#i;$8=!#d3%!#Z}1!s+;!#:3'!s+$!$|v4!$|d/f0Q1Up+06FQ1]O2S;\!$|T%!#V#'!$?L$6F!#;#5G!$|H';]!$|H,OfRftp+04Gp+04[p+06@O!#:I$!#ex~!#ex~!#ex-!#D:E;3Q4b!#ebE^O2!#e_?_!#DD0cQ:5!#~}&uQ8up+05fO2S;^!zO$^!#C{$2!#C{~!#C{t!|f0!#D%8;Bf!$|d&!|l$_O4!#p@Y!#4m<5O6S;`!%3tJ8:Q7|Q8;!#TON!#3r-Z!#3T0TQ3vf3!%0M$;VQ;W!#T^5!~,/Z!}m+C!}m&a!s3%!#E<-p+06=!$`y~!$`yvQ5WQ;^Q1iO2S;bQ:a!s4%!{3~!{30!{#/!{?/!{3+H!#CN%!$ge?!#CHD;JQ7k!#Bn3!{]+!#AMD!#@x~!#@x+!#@>D!#?\D!#>Ph!|x'!}MB;!#>M~!#>ME!#>/$;YQ;ZQ!#=b-2uQ8=!#>A$!$$%%;c!#=l~0Q;a!#=_9!#3'0fLfOfqp!'6Y&X!#3;$!#=C-!#Z?~!#Z?j3S;dO6Q1^Q8uQ;bO2eQ1^!#rP&^O2S;e!s4'bO2S;f!#<Z5c!#<Z0dQ:4!%-@~!%-@x!#3v:!%T>14BO2S;!#P@1!#44&S;h!#O}M;Lf4!#O},4!%S<E4Q;_!sQ3S;i!#5Id!#Nyu6O6S;jO7S;k!#Ny\!#Ob$l!sg+!#~pV!#]T$!#~p/!#5,]!$yP4!#4s,!#KY$1O2S;m!#4q'f5O2S;nf6O2S;oQ1TQ;n!#5#$p!#^^+4!sL%qQ1VO3Q!$#w3!#5+N!%4>/!#4u1!#4p2!#4n,O!#31$!$$o~!$$oy;e!$$d:d!#4H0eQ:3!#I|%!#Io$!si'f0!w>$O!%PR$Q!#4l~!#4lt!#<>5!%a1+!#AGg!#@}~!#@}7!~EX;!~E:!#@N~!#@N,!~O-!~H$rf7!#fF%rf9!%FC%U!sD&!%Ua$!z{$8?!~QL!#@]~!~k2!#@[$!}h%!~p~!~pr;bQ;dO6!~x-b!~6&e!s:-f!#34:e!#sP32!#sP0lQ:1Q3]Q!-CK-8B!#]`%4XQ7J!'&|$;sQ9iO2S;tQ7IO2S;u!#^+&!$4y&4QO2S;vQ2uQ;s!%PB$;wO2S;xO2S;yf!-BJ3!s:%!-@N0!s:%!->R0!s:%!-<V0!s:%!-:Z0!s:%!-8^0!s:%!s1$8BQ!%CY'1!,8Io!s%6ZO1!s$aS;z!$Q[-8`O2S;{!#Jb+7JO2S;|Q1UQ7J!%7f&;}f1!%EN76F!s|$2S;~O1S<!&AT&3=Q;~!s>$<1!#FW~!#FWr!$0:_!sH;S!#QPe!$&N11dO2S<2O3S<3!#i;&<4!soA<3Q6h!%E/+!#Ql$!$1hG!#CK18oQ!%VO,!%Dh$!t_%5O2S<6Q1UQ<5!%Dv/!#773!%Ds;lp+04cO5S<!tX%!$8y~!$8yp<8i2e2A!#;]$ef0O1Q;{Q<8!s6,n2111!%>U4;}g03UIS<9!vp&;sO2S<:Q1UQ;s!,ED+4rO1S<;O2S<<O2S<=g03UdS<>!#6J$!}S6E!}S&<?O1S<@!}S,!s7%AO2S<B!#f:~!#f:o!}SU!%/R,<4!%/RI<C!t=&:B!{G,!&Ku%<DO2S<E!{45S<F!$F74bO3S<!yj%!#>U~!#>Up<@Q!y%8!xo0!y54!y%~!y%,fC!$]P$<HQ61Q7bQ!',Bh!%$D-1!,O7&O3S<I!$19AQ5w!$FN5J!wE-!#4S~!#4SYJO4g03VES<K!#3=%<<Q<J!xfZ!$c_$!#4B$!'Ho,<;!$c_'<<!$c_'<!'Ho&<!'Ho0<;!$c_3<!'Ho0!sk,!|}$5S<P!#44~!#440<M!$G{+5xp!$G{~!#=='g03W1S<Q!s7$I!%0#0r!z\%RO3S<SO!$HIYUQ<DQ1u!xn%O2S<T!$HJEnO3S<U!s~$!$HM~!$HM~12N!&=%&<:Q<=O2!#I5%;{Q;yf3Q8^g03WTS<VQ;uQ;x!#<D5H!#<D&WO1S<X!#<D,W!s>%Y!|VT<LQ<NQ<OQ!{?n5h!#Mz'<ZQ;|Q5jQ<!,zV/S<[!{e%f3!#6X%\Q6Mf6!s3&]Q6Hf;!s3&^Q6?f@!s3&_Q6:Q<HQ<MfG!s9&`Q61fJ!s3&a!|7%!#UV2!#fp3!#|`$!#f:53Q;_O4S<b!$7/1<c!#}$C!s=9<!#Z4C!#HSE!#8`'S<d!#Yu+NO8S<eO8!#f7Y;`Q!%h#F!$ok<;!&8zE!#g<,!u^@!$NU2QO2S<fO3S<!#KL,81Q8QO3S<!$N9'8O8O8S<i!$$/U!#[xA!#B_&0!#B_%j!'Yx,f3O2S<k!{2'l!s/%Q1Tf4Q1^Q;;!%{Y,8Zf6O2Q;p!#V[$f4!uR$Q2uf5!sL&!#\-4S<m!#\7?!#\'2!&1n%4!#gb$s!#66+9fQp!'&k%5=!#ga/_!#4_,!#4w$!#51$!#5O$!#5m$!#6#$!#6?~!#6?Ei2f!%?K&!%:k$!'Yf$!#up'!#Lc/g03WnS<n!#6@%<XQ!#5i~!#5iM<ZQ!#5I&Q<\Q6MQ<]Q6HQ<^Q6?Q!#5,,Q<`Q61Q!#4w0!#4z:!#4CE!~Y<!}DAyQ6hQ<R!#T`'!#3'Y!#51@!~H$;zO2!$E{/!#3]G!uN;NQ;O!#4CER!#4CW9iO2O3S<o!#4@/;=O3!#4=/!#4:aB012]S<p!xl91Tf3!%Ct$<<!&0D,;zf2O2f!+We%<k!#iL'n!#iL$!#4%%9iO2S<q!#4+%b!$&}A!#4%C!s+$]S<r!#42'8`Q<:!%Bc$!#ds&;sfS!#45/!~[%!#45~!#45u!s+$!#4%;!#YV'1!#YV-i2g2Hq!sT$gi2h2Hd!s2$hi2i3_H!&G$$i!sk&1f0O2n20!%qt$1012!s/$!#K^%^i2j3_H!&FQ$j!sSEk3_H!tm%k!sSEl3_H!$AJ$l!sS+1!sS;m3_H!#v~$m!sSEn3_H!s3%n!sSEo2_!&56$o!sR?212^Q;ye!#l@+!$-v%hO2S<!#l@$Q2uQ;8!$e=$<t!{e'!s9$QO2S<uQ2uQ<!#l?$O2!$/Q5l!#my0mQ:0!${1;J!${1$;9Q;:Q!$j~~!$j~~!$j~m!#g=,v!#g=G!$jeV<jO2S<wQ1UQ<j!$j[~!$j[~!$j[Uh!$j[Xm!#v129~!#v10pQ9}!$j[/JQ4CQ8vQ8vfY!$j[&v!wH$!$Nd$Q!$j[~!$j[y:[Q:\f0!&R[+!-%O$<x!%Xt~!%XtvQ5W!wT$!%L51CO1S<yO2S<zO2S<{!$h[%vQ<{!$h[0vO2S<|Q1U!sC%O2S<}!#>w%!s<'!t&/1wO2S<~O2S=0O2S=1!$hq$<|Q<}Q<|Q=1Q:g!s5$|!$hq%<|!$hqEvQ8v!$hq&vO2Q<{Q=0Q!%K6^!%JI':nQ<zQ<~!%J>_!%Ie-<yQ1wQ!%I`M:qQ4CQ1w!%K|&wO2S=2O<S=3OBOB!$kM~!$kM1!#dW%~O2!#dT,~!#dT'=0!#dT'=!-Dg%!#dQ0~!#dQ2!#dN/!se,pB1125!}]N:yQ=4!$lX=Q!#csX!$fdZ!&BKCy!#ky3:O1!#Iq'S=5O7S=6!#|`B8RQ=5!#{HM!#rp%AQ1Tf2!%I$%!1FE'8ZQ1Uf2!s8&!#I49Zf0Q1^!$cI%_!$bx-S=7O2S=8Q=7f}p+06?O!+%|$!$bd~!$bd~!$bdT1d!$bd$C!$bd>o!$bdAp!#<M0uQ9|!$3F?K!#dJ$=9!#NN$=:!$3F$=;Q1^Q!$35$=9!$35$=<O2S==O2S=>!$354!s:%!$350!s:%!$350!s:%!$350!s:%!$350!s:%!$350!s:%!$35,!$1%/KO2S=?Q1UQ7K!$1%&=@!$1%$<0Q!$0R~!$0R~!$0R~!$0Rd4gO2S=AO3S=B!#4,'C!soA=B!$0R}!t_%DO2S=EQ1UQ=D!$0RGQ!$08~!$08w=F!v,$!$02'!s6/!$029=@Q!$0,'=9O2S=G!vA$9!#uU$=HQ<>!~q%!#{P;!$/;~!$/;~!$/;==C!$/;I=I!$/;7!z0%JO2S=K!yu5S=LQ!$-~~!$-~xJO4Q<K!xz'!$%R]!#i7v!$$;~!$$;V!#4~$!$#m^=JQ!$#b8Q!$#P~!$#P~!$#P4=GQ=H!$#P-=>f3Q8^Q<VQ=;Q==!#p1~!#p1Q5h!#AP+MQ=?Q5jQ=G!#um/=N!#pQ[Q!#Nu'!#pNP!s=9=C!zd+!#|o/!#z#~0!#5K%OO2Q!#yi'!#xw^=9!#xw~!#xw~!#xw7!s+$!#xk>Q<n!{[~!{[Y=MQ!{;UQ<pQ!#q&0=G!#q&0=9!#q&~!#q&~!#q&b!sN$g!s+$h!sR$!#poI!s+$j!sLHk!sLH!#pZC!s+$m!sLHn!sLH!#pFD=>!#pF4sO2S=P!#pF$!#p;&!#p0$=P!#p0<u!#RQ0vQ9{!#p0;K!#p0~!#p0~!#p0y!#Ns,Q!#NsG!#p0V=OO2S=RQ1UQ=O!#p0~!#p0~!#p0Us!#p0Xv!#p03z!#p00!&a;'!#p5/KQ4GQ8wQ8wfX!#p5&w!wM$!#\5$R!#p5~!#p5~f0!&Er'!#p5%=S!#p5~!#p5{w!%YL+w!%YL3wO2S=TQ1U!sN'S=U!#e0$!s<,dO2S=V!#oY$=TQ=U!s+$VQ:g!s/$T!#oY%=T!#oYEwQ8!#m$&8w!%YL~!%YL~!%YL3Q!#UcX~!#G\'!&4;OUf0!%@L$=WO2Q!&3}3!zt+!#iX%Xp+06>O!&4-~!&4-~!&4-4!%M4Ig!%M4Ex!#iNAyO4eg03XHS=Y!#5^$O2O6!s$Ig03XiS=Z!sw/!&q0%KQ:=O3O4S=[eQ=[g03Z6!t,$!tL'iQ:SO3!sU'y!&qh2!&qz+!&rO&!&s@+!sJ+!&t,'l!sA4!&u|'!&vL'!&vt'_!sS4!&xT'!&yF&!&y~+S!sS4K!#8s&!&Tm2!s$;S=\f0O4Q!vF+iQ:SQ=\O4S=]eQ=]Q<9!x%$!,;;%5lQ5:O2S=^!'~0'!+?Y+!sJ-;O2S=_Q5<O3S=`!sG6>O2S=aQ5AO3S=b!sG6CO2S=cQ5FO3S=d!sG6HO2S=eQ5JO3S=f!sG6LO2S=gQ5MO3S=h!sG6OO2S=iQ5PO3S=j!sG6RO2S=kQ5TO3S=l!sG6UO2S=mQ5VO3S=n!sG52!u]$o!'ns%hO1O3S=pQ5{O2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2p+01aQ<9Q=`Q=xp+01!wZ$=bQ=wp+01Y!s4$dQ=vp+01U!s4$fQ=up+01Q!s4$hQ=tp+01M!s4$jQ=sp+01I!s4$lQ=rp+01E!s4$nQ=qp+01D!s4$pQ5{p+05cQ1Q!'i=$!s$1!ue,!x|$Q!&]g'l!&]gb!s@+!+;c@i!$\<$O1!%j,$1!&]},!sA$Q!&]z1!s;&!&]wF=yQ9H!t%$!{D-=_!u]&=yQ9JQ4_O1S=z!sL4a!sL-YQ9IQ=zO2S={!sO4c!sO1HQ9JQ5DO1O2S=|!sT4e!sT08~Q=|!,:{$!t,%}!sW4g!t,64x!t,%~!sT4i!sT4qO2S>0!sO4k!u{05SO1S>1!sL4m!sL-0Q9OO1S>2!sL4o!sL-`!sD&5{!#OY$!s$1S>3eQ>3eg03[JQ=y!|n&CQ6u!&T>$\XS>4O2S>5Q!+yn$>4Q55Q9HO4Q2CQ!s=/4bQ=z!s=55=Q={!s=6BQ=|!s=6GQ=}!s=6KQ=~!s=6NQ>0!s=6QQ>1!s=51cQ>2!s=6PQ9`O4Q2IQ>5!#828S>6O3S>7eQ>7Q<9Q!'`c%U!&cb$!%00R!s%~!s%$\O1!s$AS>8!sIC!s$AS>9O1S>:O2S>!'iN%1!#HL&4MO2S><Q1UQ4MQ!sJ%=O2S>>!sM&3S!vX$!#4[%6|O2S>?O2S>@!sG'!&^m0!si%AO2S>B!t8/!#4&$2S>C!%`b$5i!%`b$>DO2S>E!tc0!#5IA!+_O%S>FO1S>GO2S>HO2S>IQ1UQ>H!xQ&>9!ur%JO2S>KO2S>L!t30!#5}'!+`0$>!v#$N!si$MQ1MQ>8O1S>OO2S>PO2S>Q!sd1f!sd1RO2S>S!sd$RQ!tB%TO2S>U!#;-$>VO2S>WO2S>XO2S>YO2S>ZO2S>[O2Q<9Q2tQ>;Q5eQ!uK%\!t5&!uT%]!#Qg~!#Qgj!&Gd%!'1$+[!&G_~!&G_vQ>\Q!w2~!w2l!#w}[!$;{Y!'&<$!+$`,S>^!$_aIyQ!+M['!~w%_!#_\&>`!#x|O!'`o,!0yt%>a!$<7$!s~%b!$;x7!'&~$!zK~!zK}O4Q<9Q>>Q>[!s/$<Q>=!z_~!z_~!z_e!$hOE3\!$hO$!&uy+8N!%u=J6gQ7|g03]fS>cQ!$7J/LO2O3S>d!$$oV!#8z$3\f0O2f!+`1%1VQ2kf1!t#$S>e!%%k92r!-<U'_!#6C~!#6C~!#6C~!#6C~!#6Cz!#n4$!+7}6!s]@>dQ6hQ!#65'!#62Vf0!+-}'UQ>eQ>:!z5:7^!z5~!z5~!#6,,@Q>ZQ<9Q3SQ>?!zI~!zIp!&bX+!#H7'p+04@!~Y~!~Y~!~Y~!~Y~!~Y~!~Y&!#:F%T!+A+'!+=JK!$WZ$0!~aa!tG$!$Vz%6|!~`:3S!z?~!z?~!z?&!~c&BQ>Y!~c$4Q>A!~c~!~cz!%O+0G!~d~!~d~!~d~!~d~!~db:zO7S>f!~5+!#LRV;0O2S>gQ!#L@9!%G6,!y4~!y4}!}Y&EQ>X!s/$CQ>D!yH~!yH~!yHe;4!#Kk0!'d>J!#J~+;6f1O2!'d-7f0Q;\p+06Fp+06!#?2~!#?2~!#?2~!#?2~!#?2~!,uE+]!+Y8+>h!y_->h!#>cUUf0Q!36t&Uf1!s2$!$nE8U!#fM$6FO2!yw~!yw~!#47,LQ>W!s/$IQ>K!z3~!z3s!$Pl0!$Rn/!&8r~!&8r+!&88D!&7q-U!&7-|;mQ;o!%Mp%1VQ;!+Y;@!$Sf6!&6IF!&ZX-L!&ZV-!&6I~!&6Iw!{J~!{Ju!x^31!&C:-k!&P#\!&O]E!&5<p!#k#@:!#jE,JO2S>i!#OS'!&5+~!&5+,!%AS%Df2!+]i%!|c'TQ1Wf:!#\'$;q!tm$!|mX!&4_9!&dw<!}%0Rp!&dW1!{p%!#9d~!#9dvQQ>V!s/$NQ>Pf`!#@s~!#@s~!#@sK!%/p,!#s-LO!#Xp+!#@TYe!#@T+>O!#@T9=8Q=7!%/U$!#@H~!#@H|UQ5{!s/$SQ>T!#X4~!#X4w1UQ=XQ1iO2Q!$IT&!#X6~!#X6~!#X6~!#X6~!#X6]}!#cBP!#:m,!~/S=W!~$+J!#KV:!%&t$X!ya~!ya~!~0&!$DL4!$35-g03^IS>j!$DJ%m!$DJbi!s@&>H!s/'!s`&Q>!'z[I>kQ9GO2S>l!#s^%lQ>:O2!$8l1>jQ>kQ9OO2S>m!sO&m!sO>PO2S>n!sO&nQ6|!sO;QO2S>!-3F%>o!sx>\O2S>!-V'%>p!#R?'!sO5]O2S>q!sO&!#@v$!sO9nO2S>r!sO&r!#:M$!sO8wO2S>s!sO&s!sx'!$Bx4S>teQ>teg03_SQ>kQ!$Bo$5`Q1CO2S>uQ6x!%K9%9GQ>:O4S>vQ2CQ!s@0O!s@&w!s@4PQ6|O4S>x!s@4Q!sZ&y!s@4\Q1]O4S>z!s@4]Q>JO4S>{!s@4nQ>OO4S>|!s@4w!sZ&}Q2IQ>uO1S>~!$BS3?0O2S?1eQ?1Q1QQ5{eQ5{eg03`b!{]&n!{]cjQ!$M%G!,u6'!$M%4!,uz$!$M%1!s;&!|EFQ>~O2S?2eQ?2Q<9g03b1S?!,ab&m!u^&o!u^ck!u^I!0\W&?4O1S?5!ud5l!ud7l!udLS?6Q6xg03c?S?7Q2AQ9gQ!+Vi$9iO3S?8Q2KO4S?9O4S?:Q1TQ!v&-!sc$Q!s^,HQ!-d5$3S?;!s^&<O4S?=!s^BZ!t>,>!s^&?O4S?@!s^?k!sP&AO4S?B!sP?j!sP&CO4S?D!sP?t!sP&EO4S?F!u+BRQ4bQ1dO3S?GQ6lO4S?HO4S?I!s^D1dQ1MQ4lO1S?JO3S?K!sf&LO4S?M!tFEg!+U;$?N!s^&OO4S?P!$E^$?QO2S?RO2S?SO2S?TO2S?UO2S?VO2S?W!$Ec$!#5]$5@O!%k;&5?!$z9$1iO2S?XQ5eQ!z3%Y!sR&?5O2S?Z!#B+5!#Ar/!#B83!#Ax%!#B2-!#B+nf>Q6UO1Q!%'F$!&C<&!#SH2!#B92!'CV/!&2v2B!'B|0S?[f!sX7;_!sL/!s2;O4S?\!%4lY!$:qD!,?6&mO2S?]!#h8&?^!#XEB!&3d,8RO8S?_!&3d[!tsL3ZO2S?`!$=S&!'3j/!tAQ?^!&#b0!tQG!,AF'!|G$a!#Z[,S?b!%8[[!y}28XQ5jQ8Z!#G'$S?c!s/%Q!%~%$4O2S?d!s3&6O!$>l'uf3!&3$5S?e!#ZR?!#d;?5?fCp!/3S&]O!-^6$!#H;-!#Fs$!#G9$!#H;~!#H;Wg03dKS?f!uA$4!yM$g!&gX+4ZQ1VO3S?hO1S?i!s<%!#<r$u!&EG%5?O2Q!-~`%!sf%j!,X:+S?kg03dlS?l!sG-mQ5w!#DN+?j!#DC$?j!sE$!w`'S?ng03eSS?o!sa-pQ1U!td&2S?q!sl$!s7$!sl%^Q?j!+#x$!sl+rg03f:S?s!sl-tQ?h!uX&5!&nC$!sT'ug03f`S?v!sT-w!sT,?jp,1S!sU,x!sf$C!tD$CQ?f!#?d+55O2S?y!vi,55!vi&zO1S?{!s<&!#@<+u!%mp%4X!sk3|O2Q5Y!vs/}Q?!-{d2?~!#t8$!s4%@!{n$5oQ1UQ5Y!s:$!v0+@1Q?o!sd2@!wH$!tq%2S@!$d~$!s7$5Y!vv%!/'+$!sl-4Q?s!sl35Q?z!vH'|!vv/@6Q?v!sT37!sT,5Y!sC+!sZ,8!sk$!sC$!v{$!||%!sa$9Q!v`'!zK-!v[$!sK-:O2Q5X!vV-@;Q?!-~R,@<Q!vF&r!uc$X!vF2=Q!z9&!sT%>Q!v60X!v6&X!v62?Q!z%&!s\%@!u[,@:!v10AQ!y|&!sO%B!v+-X!y|0@!sa%C!t:$Cf5Q5bQ6SQ!-t:$!u%%Q@0eS@DO1S@EQ!%#;,!sD%S@Ff=Q!sE%G!}/+f8!}-$f8!sL+HfE!t&0!}E%Q5weS@IO1S@J!sc,@!sc%@!sK&S@KQ5eQ;EO1S@L!~8&;FO2S@M!#@U&!#@I9!#@=/!#@7-!#?w-!#@7+!#?U3!'@s1!'3{%g03gFS@N!s1&o!s-%hP!,Uc&@O!,aJ&aO2S@PO3!'4[&hg03hnS@Q!sY%iWQ!-$B&@RQ7iO3S@S!#IU%!#q#9!#@B$!#@Y,!#A#+!s63<bO!,_t/!#>Oz2nO2S@!,3M'@U!#>RH!#r#9!'$2U<I!'$21S@V!#?;H?]Q83!#?;%!&Y:+yO3S@WQ@TO3S@X!#_7+!#@tX;j!#`GAw!tX'OO3Q!,78-!#AQJ!&@o$!+?X+@Y!&@e_!&@P3Q8Zf3O2Q?h!'&-'S@Z!#3W$f3!#=E'f!}b$[f4!#5m+Q1Tf6!#K`$f3!,Ix-!s:+!#Ks'!sW%!s+2!#AgAtQ1UfP!#<9$@\!3o'%Qf?fVf!#Ac'i2p7!+d5%!s7$pi2q!s7&!'PY$qi2r!s7&!vD%ri2s!s7&!vO%si2t!s7&!s{%ti2u!s7&!#Bk$ui2v!s7%2!%Ir$vi2w!s7&!%=\$wi2x!s7&!%5r$xi2y!s7&!#dr$yi2z!s7&!tx%zi2{!s7&!tx%{!s+$!#B;%i2|2H!t;%|i2}2H!sJ%}i2~3H1!s?%~i302r!tO$30i312q!s2%1i323H1!tF$32i333H1!td$33i343H1!sM%4!sk'52H!u^$35i362!-3V$36i372q!s2%7i382H!v;$38i392H!vX$39i3:2H!vu$3!#D[$}i3;2H!t$$3!#Dy$0i3<1q!s7$<i3=2H!te%=i3>2H!td%>i3?2H!tc%!#FF$|!s+$^Q?Xe!#f>%!#HR%Q:OQ?6Q9IO2S@]!&U-'^Q2uQ@]!z,,O2eg03j@S@^Q?6Q?8O2eQ2Ap-0Q7R!#TT%?9O3g03kKS@_!#Tu-7P!sG-S@`O4Q!sl%@`O2!10v,101eQ?:eQ<9Q?=Q?WQ!+__/!+Id'!-Bb%55!#Tf&@!+_-'Q!$sw$@aQ?YQ!#Td7!#s}~!#s}^!$sd+]!#sv~!#svw!w2~!w2/!#?k8!w2-!'Z;DQ!#svW!$rsK!#St&7OO3S@b!#9]/!#shO>a!#8@%1!{M,!#843!$rf0]!#sb~!#sby!+Qc0!#4E5HO2S@c!#IM%!#4E&c!v2,O2e!#3R%?;!#4@6<O3Q!#4;:<O3S@d!#4;+d!#4;5=!#4;$@Q?V!#au+!&/M%I!#<7%!1G}%@f!tp,e!#b3,@g!|-<!#ax@!+1[%ZO!#Y$&7IO2S@h!/@w+@!/DC1!#4m~!#4m+fD!&nK$@iQ61Q<`!#bVE!#aA~!#D>%`Q;=O3S@j!#_O&!}h'!#`r/!#^2l!#]['2!&\W%Q!#^5'!#]X^@efDp+04Jp+04^!#]X/L!|c-!~1~!~1X!%Ox$!#8^'f!|+,kQ!#]B&Q7I!#]A+@eO2Q5W!sN,l!#Us-mQ?l!sA,n!#]:/@!#}n%@l!#]:0@oQ?o!s[,pQ!#]%-!s[%^Q@l!#Uy1qQ?s!s[,r!#\M+@e!#Ux/sQ?v!sN,!#]K,@lQ7!1`N'S@!~[$!s=%1CQ?yQ?}Q?~Q@1Q@2Q@4Q@5Q@6Q@7Q!#YI1@9Q@;Q@<Q@=Q@>Q@?Q@@Q@AQ@BQ!#Vr0Q@EQ@FQ@GQ@HQ@JQ@KQ@LQ!#U0x!$B+2!'b3:@N!s+$OQ;gO3S@v!s='PQ!#TM9S@w!#TP1!#T5&!#n09!'bA9!-7Z&Q;B!s1+!'bD,L!$-0&S@x!#U+Y@UQ;jO7S@y!#TOY!#SaJ@jQ83Q!#SEeO!#SEG`Q8g!#SE<!tAR!%m=A!#XE%D!&oo%!t>6!#T0$S@z!$SOcB!$J&<?dQ!#T4&!&zG%b!&dz$@[f5O2S@{!#T5-7!#B_%4!,eR-Q1Tf9Q1^f4!#TF,<q!#T?3S@|!#THE!$TL/!s+$\!$8C$;zQ3_O2Q34Q@\fP!#8p,2sp!#T_%\p+04KO;S@}!v=$!#8r$!/Sa$!&kZ$!/Nf$s!s+$!/Sj$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#S;/!s+$!#PJ$!t4%~pB2!/Rj%!/S<$!/R^$!/SZ$!#R_&!s2$5!s+$!#R%$!#R;$!#RM$!#Rw$:!sz,!#R5&!s2$<!s+$=!s+$>p!#Qv4@g!#Qv9ZO2S@~!#Qv1~!#Qv/!#DW&>!#DW6?!#DW=?O3SA0!#DW'A0!#DW5@!#DW$BQ?UQ<9Q@h!x6$v!#D1$A1!#QE~!#QEn!#M9[!&A2,!#C:E!+VJ+A2!#M-O!&A\1bO2SA3O2SA4!#M47!$yh1IO3SA!+/7~!+/7uSA6!#Sf~!#Sf~!#SfLf!#f7Ig!#f70A!#S[Qg!#7z%!'c@$!}R&8!yP94!yP5!yJ%!$HJ~!$HJs!#6#4RO2SA:!|I&;O2SA!3GW&A:!v5/=!#60+9k!#606A!#60=AO3SA>!#60+>!#605B!#60$DQ?T!#Sa+;w!#7d$;t!tU&?!#SCY!#68j!'4GF!#Rg~!#RgV<2O3SA@!#Rg~!#Rg,<6!#RXh;sf8!#RXE!{m%!|3%!|Q%!|c%!#RX~!#RXP!'IQ%AA!#RX,J!#RX+;s!#RX%!sN'B!#RX,ACQ?l!sA,D!#RX/AB!#RX$AB!#RX0AEQ?o!s[,F!#RX/!s[%^QAB!#RX0AGQ?s!s[,H!#R0+;s!#RX-AIQ?v!sN,J!sN,ABQ7J!sN,K!s_$!s=$!#RX~!#RX~!#RX<!#Qf,!#PYD!#P:~!~N$A@!#P::!#MX~!#MX51dO2Q!#MN,!#LeZQ!#L3~!#L3~!#L3WA?!#L39hO2SAL!#L30AL!#L369j!#=%6C!#=%=CO3SAM!#=%+M!#=%5D!#=%$FQ?S!#=%+=<!tZ%=:!#=%%N!#=%~!#=%E!&PbF!#=%~!#=%V=AO3SAO!#=%~!#=%,=E!#=%h=9!#=%~!#=%~!#=%1!&_^%AP!#=%,K!#=%+=9!#=%%!sN'Q!#=%-RQ?l!sA,S!#=%0Q!#=%%Q!#=%1TQ?o!s[,U!#=%0Q!#=%%Q!#=%1VQ?s!s[,W!#<Y+=9!#=%/XQ?v!sN,Y!#=%,QQ7K!sN,Z!s_$!s=$!#=%~!#=%~!#=%~!#=%oO!#=%~!#=%M4g!#=%~!#=%~!#=%~!#=%CN!#=%9sO2SA[!#=%1[!#=%7t!#=%6E!#=%=EO3SA\!#=%+\!#=%5F!#=%$IQ?RQ!&1#$!#b9$7J!tM&!u'&!$e&$2SA]Q!0<P%3lUSA^!tH+1SQ7IO1SA_!&G\$6lO3SA`O2!#\L~!#\LnQ!#bvX!,\\CA2!#\cA3!$1=0!#\bCQ1CQ!,\2$A4Q1^Q<D!wq&!}9/f!,\00IO2SAa!sl$!$7]~!$7]p<9QA]QA`!$;r~!$;ro!yU3!+,jO;=Q7|Q<!/#Y'!xr:QA]!,Lz~!,Lzvg03mUSAb!#32'!,=r$!#hG~!#hG~!#hGu!#I>$;>!$=/$Ac!$=/]!#hR%QA3!$=0>Q!#h;~!#h;vQ5\g03njSAd!-Ju'!/^|$!0di+55O2SAe!/_%+AdQ3=Q1^g03oDSAf!s`+!03h-!,rW'!#3m~!#3m~!#3mP6iQ7|Q!/^QDAe!#3m~!#3mpSA!&zP$NO4SAhQ!/]D'7IQ!/]/,2uQ7IQ:^O2SA!5ma$]f1g03ofSAj!sX-SQ1<f1O2SAkO2SAlQ1UQAkQAiO2SAm!#AH$!s<+!s{%!$dD$O2SAnQ:fQAlQAm!sJ3!,y~-5O1SAoO2SApO2Q:hQAlO1!&is@AkQAk!&is%!tg%qQAiQAp!'Y[82!'Y[E2!,|s<2!,|s:Ar!vB$I!sZ&7IO2Q:^QAoQ:r!'YN$f0O4QAn!-sp5!/{/%SAsO1SAt!#G2%3=Q!s7%uO2SAv!}6~!}6k!w$&!}<2!,Ne,!$4MP!#>T@>Q!'}3/!sS@81Q6hQAc!$6/5!tIV!&5N%!tIO!&|Y,SAw!#QLH!zr'!}6$;@!&<^$Uf1Q2uQ;@!#7{%x!#KQ+!,?p$!'Yo$;;!}+%y!#Q44f0!~$&OO!2}X+fMO3SA!#P?$!#;A~!#;Aoi3@3Hx!#Pv$@!}E&!/j^%O8!%F-,!#|W-!#Nj${!#O&,!#Nw&Q!#Nr0A;O1g040MSA|Q2kQ1d!,=p%!#O%%!#Q8%!#Pp/?GO4!#Q@4H!#Q@=HO3SA}!#Q@+}!#Q@5I!#Q@$MQ?Q!#Q@%;!4KM'!$x[&?J!#Ru'!#SS&d!s;$SA~!uU87JO1SB0!'\O$6lO3SB1!#QI~!#QI~!#QIl!+a#B!'X>1!w#$B2O!#Q_\<EQ!$/@&!x1-!}k/Q!#QT~!#QT{~QB1!#De~!#De~!#DeP<2Q7|QB!#QTD~!#QT~!#QTvQ!#QO-JQ4C!x?~!x?q<CQ<FQ!$>o~!$>ov!#UK~!#UK~!#UKy<3!&,&&wO2SB3O3SB4!#UVe<D!sx$!#UV~!#UV~!#UV5Q!#UQ-C!#UQ0!v[%5!#UQ4Q!#UL9CQ1wQ=2!#UL~!#UL~!#ULXB3!#7eBB5!#UL~!#ULqB!u2%NO4!#UI,J!#UI2JQ<yO2SB7!#UI&Q!#UD+J!#SQ$B8!#TX%B7O2SB!,2f%!s<+!sl%1w!#U:%B:Q:fQB8QB9!sJ4!#Sn,wO1SB;O2SB<!#U:$B8!#U:HAqQB7QB<!#U/_Ar!v%$J!#TV&JO2Q<yQB;Q=3!#TV,B:QAtQ!#S|~!#S|~!#S|{!#qJ$!#RYOB4!#S|4!#RaW<j!#Ra/<j!#53%=O2O2Q!#RI6Q!#R0~!#R0vp!#R%B!$-{%{O!#{Y':!#Ob2!#OW9A{O1Q!#R%$?J!+,5%!#R%>K!#R%6L!#R%=LO3SB!$PI+B!$PI6M!#R%$P!%~f%1TQ=?QA1!#Qk'!%`w$2SB?!#Qk8KO1SB@!#|6,BA!#Qk~!#Qk~!#Qkl=CQA!#Q'O=KQA8!#Pt~!#Pt~!#Pt,B?QBA!#@5~!#@5~!#@5P=AQ7|Q<f!#@5C?!#Pt~!#Pt~05m!']M%!x?~!x?p=IQ=L!#Pt~!#Pt~!#Pt~!#Pt~!#Ptr=B!$#A$BB!#Pie=J!$#A~!$#A~!$#A8!#y%/K!#J^2K!#y%$BC!#J^5K!#J^%D!#J^&CO2SBE!#J^%D!#J:,K!#xr+BFQ:fQBDQBE!sJ3AoO2SBG!#JN%D!#JNLCQBG!#JNcK!tu$!#JN$K!#w~8BF!#JN~!#JN~!#JN~!|m$!#JNRB!#JNi=O!#JN/=O!#v1$BH!#JN~!#JN~!#JN[!$s&%gO2SBIO2QA!07#%!#H59BI!#JI'4Q!'f0%!#JI>N!#JI6O!#JI=OO3SBJ!#JI+J!#JI5Pe!'\M7g040m!s|/!&9P$!t#$O2SBKQ?9Q2CQBKQ?<!s/'?!s/'A!s/'C!s/'E!s/'H!s/'L!s/'OQ2IQBK!'SW6SBLO4SBMeQBMQ8pQ6uQ6uQ>4Q1CO2SBNQ5`O2SBOQBOQ6uQ!s7$p-0f0!sM+p-0f1g042<SBP!0R5%6xQ1=Q5`Q!'y/'8sp+065!&6;a6!&5G&!&6;@62!&8s+SB!/=`'_!sD/SBRQ!&6;0!s>'SQ!&6>Ff1O2f0O2O1f!//B$3A1si3B1kn200112b00012113A13Bi3C1a!s?%3C!s?&2b12dpB013CSBTQ6x!v|%Q6x!vw%!&74$O4!'|T+SBU!xA$O!sS7HQ1VO4Q4GO4SBV!sN=Z!s{4W!sS=RQ4b!s{+X!sN&!sW+!s8+!s`6h!t54Y!t5?1dO4Q4CO4SBZ!t+'Z!sW=s!t+4[!u;@g!u;+\!t+'\!{{$OO1SB]O3SB^O3SB_O3SB`O3SBaO3SBbO3SBcO3SBdO3SBeO3SBfO3SBgO3SBhg043GSBi!{\&5@Q2uQ2kQ4XQ2kQ2yQ!1i&+B!&#u$SBk!&$q$!s@+!s\$!#i4%3=!uH+1SBlg044X!#=D%BlO2SBm!$615m!$61%BnO1SBoQ!$61'!s7%pO2SBq!#is~!#is~!#isP6i!#PdB!#mf-!wH'!#Pv~!#PvvSBrQ?gQ?kQ?mQ?nQ?pQ?rQ?tQ?uQ?wQ!&+t4!z:&!$hG+BjQ!$hG'Bk!$hG$!z_+s!%r&,?l!sc+!$hA-B!&MO%Bs!$hA/Q?o!t:,!$h;,!sU%^QBs!$h;/Q?s!sU,!$ge&Bk!$h5,Q?v!sH6sQBj!sH+Bk!s:&!$h+~!$h+-fMQ@IO1SBt!v-+fH!#B{$H!v+&SBu!,O@5M!}^'v!0dh-Bv!~c%!}U%!}7/!}U-!}C0!}7/!}'9!$ez51!%RX<!&$q&Q@P!%Rj27hO3SBw!%Ra'!&$2B!s+;;L!-^v:!s202!s2-!sy1;Kf5!-60$!sV-O!-Lp[!%PnB!0ZH'9!wx%xQ6h!,N_+!&$w[!$l7J!'WN%!,?d$6!%~c$6iO3!&$G581O3SByQBx!,@0,!tmD!&++a1:O2SBz!#6j&;Q!v0~!v0%86!ur,@WQBz!ud8!uMV?aQ7|Q!&DC'!#Y^F?a!wS%!$|J+a!s/&!w~%81Q7y!wx&!tu,!&x{n!~=81Tf5Q1Uf4!#43%!$qJ,k!$qM$2x!#?^/!&'J'3O2f6!#8C,;p!sb+f6!sM,4!0]b$!%V_,Q!%V]&4_O2SB{QB!#r++B{!t91B{!#AR$f5f4!tU/!s$%!#Qw'!s+5!$s2<!&zS/f0Q1UfX!#8z$!#7<$QO2fQ!6j&$fRfYf@fWf?f^!+So/!$s=Gi3D!&&s%!wx$3Di3E!s7&!x'$3Ei3F!s7&!$rh$Fi3G!s7&!t6$3Gi3H!s7%!$sh%!#>:$!$t:;i3I3H!&-+$3Ii3J2r!$t;$Ji3K2q!s2%Ki3L3H!&,v$3Li3M3H!&-<$3Mi3N3H!&-Z$3N!sk'O3H!&/7$3!tE$!$uA~!$uA@O:Q!#P8C0!&_MblQ!#P85Bp!&_-4m!&_-6m!&_-LB|!/fh8O2SB}eQ!s&'8pQBOQBTQBVQBg!&+E0!v+7f!19I&!#Xb%QQ!#K-&!v+%x!s,$4GQ:^g046:!$Z@&^O2SB~QBoQBqQ!$^3&SC0!s8&!#`c~!#`ck!#jI>!#838!/q5B!&$W$!/q5R:!0gF%!&F9%!/q4~!/q4~!/q40!&$?0!}?>B|!/Rq3O2SC1eQ!s&'!{:,WQBf!z_+Q!&#D$!}J+4ZO2SC!|0%SC3!#S'/38!#S',C!#:[$SC5QC2!#8t-SC6Q@!$=<+Blg047[SC7QBmQBr!&RI/!sh%8!#L\+!~z,!#Lb&!t'$!/gU-!sZ%9!%61,C:!&R3/!sG%;!#Lt/C9!#Lt$C9!#Lt/SC<!&R0/!sa%=!#M$/!sa%^QC9!%6=0C>!&Q}/!sa%?!#Lj+C2!%6C-C@!&Q}/!sT%A!sT-!%;R+!sZ,B!sk$!sC$1CQ@kQ@mQ@nQ@oQ@pQ@qQ@rQ@sQ@tQ!%xV2fQ!we+C!v{,C4!vu-5!vu%!sN+D!vo/EQ?l!sA,F!vi1!0/5%CD!vi2GQ?o!s[,H!vc1D!vc&D!vc2IQ?s!s[,!%OU,C5!v]0KQ?v!sN,L!sN-DQC4!sN,M!s_$!s=$!%9z~!%9z/BtQBufU!#Pz$CN!#Pz+PO2Q@\O2SCO!#Ps5U!#Ps%CPO1SCQ!#Pv+CP!s>%R!#Py~!#Py&!s%/!15Z%49=!#Pl3!#Jw$oO2!&RL+!15^'gQBw!#Q%&!#Qi&@S!-`P/91O2!%}]3!%}O-Q!s/$RQ7h!#=T/7lO2O!/2=4!sz$4G!sz,!s7%F!s7+!/3-'!u8,gO3!#R{<O3SCS!#S$=!%}|&9!sB1oQ1Cf9O2f9!#Rm,9Q7rO!16x5!s+%s!sR2!s28!#S[3!s+0q!siG!17B2!s+%p!&$]/!tL<O4SCT!#T`C!s=9!/aVWO!&U91!$&'Iz!#Sm27O!14C&l!zi%!&o:$5O2SCU!#Q?,SCV!#T$Y85!#W7F3[O2SCW!#W21SCX!#W5~!#W517z!&&S$!#W5:9O3QCW!v30Y!#W5~Q1CQ12Q3Z!#54$Z!#TvGCZ!vb4[!vb~!v\0;=!vW/ByQCZO3SC\!#Z[~!#Z[%Bx!v<'!1:AG!ugbz!#ZP0!#]6N!x'AU!~50!#[De!-,A'!x1G<h!#[DA9!#[D=SC]O!-cRfW!s+$X!s+$Yi3P4__x9pB013P!#[oE!s%-?z!&`,'!#[7%!#CU&55f9!,yd$!#A>+^Q1Tf:!&kk$!#C,$SC_!#\V26!&33$!#\V55O2f:!sv/`!#@d+!#Gq$f!#Gp&SCa!%Oz/8!&4W'!sq%!-eP%SCb!#\}11Vf:!1<5%!#]Z':!s^,!/>b%!s[,!sG$;Q1V!+Yk%^!t<&_O2SCcQ2uf!,TT%Cd!#]q'Cd!uT1!sN$Q2kf:!&o&$!#]qBSCe!s;5!s+2!#^4B!1=_33P!#^L4`!vl$!v5&RO2fLfRfYf`fK!%$|+SfZfafQfAfXf@f_f?ffp+02:OCSC!,1N$!#R:$!%R`,3D!s+$E!s+$F!s+$G!s+$Hi3Q!#]{%!#\D$Qi3R!s7&!#\O$Ri3S!s7&!#\Z$Si3T!s7&!#]1$Ti3U!s7&!#\j$!,C/$!#^g;!sJ$Ii3V3H!#\k%Vi3W2r!t,%Wi3X2q!s2%Xi3Y3H!&dh$3Yi3Z3H!&e-$3Zi3[3H!&eL$3[!sk'\3H!&f%$3\!s+$J!s+$K!s+$L!s+$M!s+$!#_F%!s+$!#_?~!#_?cB|!/_A8O2SCgeQ!s&&SCh!#U-,XQBe!#U-,!#Py&37!%H/%:^g049iSCiQB~Q!#\T~!#\T~!#\TJ!/ftB!%G|$!,2'R;AQ1^QAx!,1y~!,1y~!,1y'!z:BRO2SCj!/IL-O2SCkeQ!s&&SCl!#\@0dQ!zJ3cQ!sJ0YQBb!z\,C3QC6Q;w!#[m,Q!#[h'C8QC:QC;QC<QC=QC>QC?QC@QCAQ!#Xa1AAQACQADQAEQAFQAGQAHQAIQAJQ!%~_1CCQCEQCFQCGQCHQCIQCJQCKQCLQ!#V2~!#V2@QCNQCOQCQQ!#UB~!#UB8!#RM,!#OQD!#MDD!#LHD!#J{D!#IP~!#IP0<2!#IP$!#IB6!#C~v!#CvVC^QC_QC`Q!#B>31dO2Q!#B,,!#@2~!#@2$Q!#?FT!s+$Q!s+$R!s+$S!s+$T!s+$!#>gG!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sJ-!#>8~!#>8~!#>85h!#>89meQ!s&'!#6W+ZQBa!#>59JQ4CQ<yQCi!#sx%<yO2!#>5%!$|\&!#>D~!#>D~!#>DH!-:SB!%0j$!#>DR<wQ1^QB=!#>D~!#>D~!#>DCCj!,|y-O2SCneQ!s&&SCo!z<1`Q!s80[QB_!#>#2=<!#>#bPQARQASQATQAUQAVQAWQAXQAYQ!&#]1!#>#~!#>#~!#>#~!#>#~!#>#~!#>#d=A!#>#~!#>#~uf8!&&;$!#>#~!#>#~!#>#~!#>#~!#>#~!#>#2s!#>#9peQ!s&'!#6W+\QB^!#>#9K!#U6$Q!#U1~!#U1~!#U1P!,`6B!$ul$!#=kR=RQ1^QBH!#=k~!#=k~!#=kF!,Q>,O2SCqeQ!s&&SCr!z$1]QCrQ=Y!s8%!,Pv<g04;JSCs!t@&B|!$_X&UQBhO3SCtO3SCueQCuQ5bQ6]!$_l$CvQCtO2Q1JQCvg04<VSCwQ1kg04=cSCx!{t$!s%:9wO1SCyO!,:z2CzQ6lQ2CQ2AQ2K!s/vIQ2A!,?N9C{Q2CQ1?Q>4O1Q7ZQ>4!0|r,C|!sD6R!$@+%!s<&!sJ8^!sJFo!sJFx!$$y$!s<&!u:5SC}g04?<SC~Q27Q>6Q?0!$-+%!$Br[mQ!$Br5!'{A4!2p<'!$C34n!$C36n!$C3>O2QBLO5O7Q!z6$D0dQD0g04@Np,2fxQ1kQCxQCzQC{QC}!u^&BLp+062!u`]n!u`7Au!uG5o!uG7o!uG?SD1Q8x!$EU$Q!6wy&60Q29g04A_Q9JQ2:O1SD!t:$>4Q90!#H4$!s4,!$h2&!s9&>!sP-4B!sP/4C!s40D!s40E!s40F!s4,H!s/&=|!s8'r!s/'YQ9xQ9`O2SD3!s:'`!s/%g04BnQ1dg04D<Q9o!,L^$2SD4!sO'a!s/'^!tF,97!tT/98!s4+=!+/&$4Q>!s8+}!t@2!sX$=!sf0>!sf,z!s/'~!so'0!sO-!vE09!vE09!vE09!vE09!vE$I!}&%3!s$aQ2Cg04EJSD5g04FVSD6!1RF+D3!,M4$D5Q!s=%!1TD$D4!s=2!1X:%a!,MK$D!,MK'SD7QC!+3A&!+4@'!+4/'!+3v'!+3e'!+3T'!+3C'!+32'>!w?%!+3;,2!+3o$!s=4!#Ov%!sB8a!s=84B!s=9C!s=9D!s=9E!s=9F!s=9G!s=86o!s=89!uE992!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9!y>99!y>99!y>99!y>99!y>&!+;>4!s$cQ2CQ?7Q?8!s/';!s/'>!s/&9k!s/'j!s/'t!sJ'G!s/'K!s/'NQ2IQ?7!~C,8!t<3!%,X$?7O2SD9Q!+3D$!s{%9k!up%!s=0j!s=&IQD9!s|%QD8!sn&BOQ>4O2SD:Q6x!s4%QB\Q9x!sn&!s=/[!1`O+!sB4ZQ9o!s=6Y!sY>XQ9^!s=6W!sY>VQ9R!s=6U!sY/IQD:!#7^59SD;Q=\!#Fn%5bQ6ug04GbSD<Q6]!,n+$2SD=Q6xQ!s9,Q!s[$O4SD>!#Ft$D=g04I1!#?x+6l!#?{%!#Ba4D1!#@f%SD?Q!,o8&8QD>O3dQ6mg04J8SD@Q16f0O1Q16f1O!6'w$JQ16f2O1f1!4%k$JQ1CQ7Sf3f2O2!s/%!1Dd$D!9/b%!sI,!,F#$!s/$0O2!sc&6f3O1!sA$!$26&DBQDA!sB&4O1!t$$!sB&g04JV!2qd%3f0!-6^'0012!s-%0i3]2b2pB013]i3^2b1!s2$!-5V$dSDCQ!uM4DBpB113]!s+$^pB1!sO$Df0Q1<Q28Q1SQ27O1SDE!#ii%27O!/ql&7S!sK%!uO$Q1<QDEO2O3d!-dU%^f6f5f4f3f2Q:YQCvQCt!s+$!#LL&!$c4$3!$c4boQ!#G@F60!#G@;!sA%Q!#Dw0!s;'!$cMFDFf0O3i3_1l!w7$_f1QCw!zK6D?O7f0O6O!2iL/g04K:SDGQDFg04LEQD;O1SDH!y{%TQ2@Q!%<O$!8||$4MOg04N]Q>6g04OkO2QD!%?t$2KO3SDI!we$!2bR+6!7@_5!tD%Q4SDJ!%;M$61QDFQD;O4!2dR96!7B_%6!7B_3!,k'$!u2$R>!u2&KO2O1g04SFSDLQDF!s_$g04TS!sG&!2ol+!$89&012!wa$!2f+,D!y:'4!%:Zb0!y:I1!y:=1!y:71!y:NNQ!x@0!wm56!wm8Q!wh+2QDN!wh@!3>B%62!wh:NQ!w^%QDLQDN!sy&!wO9!2jSE65!t=&3!2jS4g04U\SDOQ!s%$!sK%A_Q!2}g%uQBQ!v\%2O2O3QB0!s@$CQ2kQBR!s@0@!sZ-S!s@/!2kH@!w_$!2kH867!w,5!zA1f0!z=36!z=c2!z=I3!z==3!z=73!z=NP!z=C8!z=B4QDP!z=@!4q=%64!z=:P!z=/P!sy&!z=3!w>07!w>c3!w>I4!w>=4!w>74!w>NQQDH!4A<$!w>11K!#>l$!wD&9!wDB5QDQ!wD@!#Ws&!7Pn11!wD'Q!wD/Q!sy&!wD1!~SG!6@?%6!6@?6!~N/7!~N0!wFB!3De,SD!~_$5!~y6!wZ+!7fZ$DS!sO0!#30,!wn+!sO&T!sO/!#3?A!6Ax<6!6AxF!zy+9!zyc5!s@&D!%MA&D!si'DT!z9HQDH!4GR$!z646!z6-<!z6B8!uF&:!uFc6!}AI7!}A=7!}A77!}ANU!|O@:!{@&8!{@14!|O'U!|O/U!sP%!|O3!w257!w2-=!w2B9!w2&;!w2c7!w2I8!w2=8!w278!w2NV!w2@!4yd%6!4yd15!w2'V!w2/V!sP%!w20!#4YF=!t3&;!#4YA;!#4YN!3Nt,!te$!#4V>!sR$!sL0!#4S6!sL4!#4PA9!#4P<?f1O2SDW!#4SA!za29!za$!s\3!zX0<!zX&>!zXc:!zXI;!zX=;!zX7;!zXNX!zX@!6A[%6!6A[18!zX'X!zX/X!sP%!zX1!vV/=!vV&?!vVc;!vVI<!vV=<!vV7<!vVNY!vV@!4}C%6!4}C19!vV'Y!vV/Y!sP%!vV-!~-GA!t1&?!~-B?!~-O>!vP,SDZ!tf$!~1?!sU$SD[!sO0!~47!sO&\!sO/!~7B=!~7=C!#?aF!z3'?!z3&A!z3c=!s@&DZ!s/'[!s/'\!#?iI!yH>!6@3%6!6@31<!yH&!u:%B!u:c>!|GI?!|G=?!|G7?!|GN]!{a/]!ui%!{a0!v>9!5$:%6!5$:$SD^!vA+=Q1S!#zF%_!{`0A!{`O@!{`/!uK&!{`24iQ1d!{f0!s[$SDa!sU,!{h<!sQ&b!t$/!uh%SDc!%{b+!us-!uY3!xt+C!xtc?!zv'`!s/'a!s/'b!x4JdQD2!x4+d!w4%D7!x4DD!x4&B!{L1>Q!x%2B!x%=8A!#?R$@!we<!3+k%!wVAA!#?N&@!wS0!#3Z$!-~C$DcQDCQ!#f|';QD_!#ft&:!#ft2;!#ft+_O!#ft-!#??&L!sM$:Q1QQ1R!s2%O2dO3QD_O!0aw$=QD_Q1=!vY;!6AM%6!6AM$SDe!v\+@f0!v[0D!{^OCO!#CH/!3vb$3SDf!{^?C!v['BO2SDgO2O2SDh!w1;!sT/O2SD!9$++i3`1bpB013`f1Q2;f0O6!uv;E!uv&C!yQ1?!#;62C!utOB!ut1A!~QEB!uC'A!yvA!sN2!|#+7VQ7WQDhQ7W!u`;!50L%6!50L$SDj!uc+A!uc3E!uc=;!,de%C!x@'kQB0f0!t~2=S!sJ+SD!4$k+!#k~%!u}'DgO2SDmg04VdQDg!1t{$!#4Y-!zK-!tq-!yZ$Dm!tA%!xe-g04XP!#@oCH!u}&F!#@oAF!uz=<!#32%D!xF3!x@/E!wp'D!x>?!sL4!#@MAD!#@M<J!#@M@fAQ<9!v}1!xp9k!uF0<x!x\-!w7$!4-&0!9o=-AO3SD!-d1/fA!-d-$D!-d-%!}k$3SDp!u901KfC!#Tp,!56{5SDqO2SDrO2f0Q<9QDnQDrQ!-hf,fA!-hc$Ds!-hc9fA!-h`$Dt!-h`$Du!sD3!tv$v!-h]$Dw!sD3CO2SDx!-hZ$Dy!sD3HO2SDz!-hW$D{!sD3LO2SD|!-hT$D}!sD3OO2SD~!-hQ$E0!sD3RO2SE1!-hN$E2!sA0UO2SE3!-hH$E4O2SE5O2SE6O2SE7O2SE8O2SE9O2SE:O2!#8[%!w%%G!5Nm%=!sw%f0!vT-!#67$p+02<QDsf9Q5:Q5b!#up$Q5:Q2J!#4Q%6!wP$uQE:!t&3;!t&15<!s|/8QDtf9Q5;!s|-;!s|3wQE9!s|3>!s|2A!s|/4QDvf9Q5>!s|->!s|3yQE8!s|3C!s|2F!s|/0QDxf9Q5C!s|-C!s|3{QE7!s|3H!s|2J!s|-1lQDzf9Q5H!s|-H!s|3}QE6!s|3L!s|2M!s|/hQD|f9Q5L!s|-L!s|2E0QE5!s|3O!s|2P!s|/dQD~f9Q5O!s|-O!s|32QE4!s|3R!s|2T!s|/`QE1f9Q5R!s|-R!s|/!ss2U!ss2V!ss/_QE3f9Q5U!ss-U!ss-!&9N2QDne!w%$pQDq!t822>!{}4!#6t&!t?+6>QDof9Q2!z&-2!z&02@Q2Lf;f1g04Xjf1Q2JQ2JQ6mf0O5O2i3a2Hr!sv$!5#&$0!ti'i3b3HmspB213b!s+,2^i3c4__rc!s:$c!sa$bi3d4Hinv!s4$d!/<#&1!0,s:3e3Hf!tD%e!sSEf2HR!sR$f!sRC!s+$1!/=N6122000i3g1e!u-$gi3h5Hacc!uW%hi3i4Hac!uK%ii3j4Hsok!s4$ji3k3Hf!uz%ki3l3Hv!s3%li3m5Hpin!sk%mi3n4Hsc!$^$$ni3o4Hsc!$]@$!89nF5!8JQ%5!8JQ;5ip+05hp+05!8JQD5!8JQ<5!8JQCei3p2B!$az$pi3q2B!$b4$qi3r3HN!$`g$ri3s3_H6!wc$si3t5HOUT'!s5$t!/C\Gi!/BhGj!sLHk!sLH!/Dv~!/DvYi3u3H!%iS$3ui3v2C!yJ%vi3w3MZm!s3$wi3x2T!$dO$xi3y3Z!4wE$3yi3z3Z!$e/%zi3{3Z!+z?$3{!sl'|3Ho!$3o$|i3}3Hao!s3$}!wiCi3~4Eout!sT$~!sTD403EinpB0140!v8Ci412Lh!sR$1!sRE22Lp!sR$2!sRE32Lw!sR$3!w>D443A!%w_$44i453A0!s3%5i463A0!wX$46i474Wlb!~B$47i483Ww!s3%8i493UW!sN%9i4:3UPB!s3$:i4;3UT8!s3$;i4<3UT!sM%<i4=3US!s@%=i4>3US!s@%>i4?1U!s1$?i4@2Q!}C$4@i4A3Q19!s3$A!#5X'!wK<B3Q2!}H$4B!vKEC3Q25!sS$C!sSED3Q2!s3$4D!tU+!sS<E2Q!u%%E!t#EF3Q18!sS$F!t#EG3Q24!sS$G!sSEH2Q!t#%H!x{C!#7FE4!$%B%4!7B[;47p+046p+04!7B[D4!$#a<4!$#aCei4I3L8!wU%Ii4J2L!u_%J!w5EK4L10!va%K!vaEL3L9!yf%L!sSEM3L6!t$%M!sSEN3L1!t$%N!u'EO4L!$mG%4O!t%EP3L8!sS%P!sSEQ4L1!{?&Q!sTER3L7!}P%R!sSES3L4!t$%S!sSET3L!{@&T!sSEU3L3!tU%U!sSEV3L5!w0%V!sSEW3L4!vZ%W!sSEX4L11!tV%X!|qCi4Y2G!sR%Yi4Z2G1!s2$Z!s^+!#5&5213C!t:$li4[3SST!sY$[!yFE\3SPB!sS$\!sSC!s+$!#>0~!#>0/!tm%]3SSS!tm$]!sSE^3RT!u|$4^!w&C!#4uE2!6SD%2!6SD;2Xp+02Wp+02!6SDD2V!#4u;2!6SDCe!xJ'_2A!z_%_!x|?!v,%`2A!#:R$`!sRC!xH20!xH~!xH+a2A!{>%a!sREb2A!s2$4b!xFg!$-~%2;!xF<;p+02:p+029!xFE!$,N<2?!#:=Ec3HHIpB214ci4d3Hfl!s3$di4e3HKF!s3$ei4f3HIN!uz$fi4g4HOU!~A%g!xvEh5Hstrm!sU$h!w3Ei3H!~p&!#K<Ci4j3HHD!sS$!#KCCi4k3HPV!sS$!#KJCi4l2HW!sR$!0Z|D4m2H!#3'$!0Z{D4n3Hs!#GK$n!ycCi4o2H!#3W$oi4p4HGR!vd%pi4q2MF!s2$q!{wG3s!|EH!#OMi!y%C!s+$!/meR!yu<r2Zs!v$$r!sxH!#PA~!#PA3!u`%i4s2MP!tr$!wNDi4t2M!yc%t!tRH!#S/~!#S/U!u:%u3Hsc!u;$!'u#%!#@&8!{K%v4El!3&e$4vi4w3Eh!s3%w!xjEx3Ew!sS%x!sS=i4y3HS3!sM$yi4z3HRZ!s3$z!t/E{2H!#4:${!u>+0!u>;|4Htot!sT$|i4}3Hav!s3$}i4~2Hl!s2$~i503P21pB0150i513HRG!s3$1i524HSPL!s4$2i533HA!~A$53i543HDI!s3$4i553len!s3$5i561Y!s1$6i572M!u/$57i582m!t3%8i594reg!vE$59o").
Qed.
End Walk.
End FXG.
