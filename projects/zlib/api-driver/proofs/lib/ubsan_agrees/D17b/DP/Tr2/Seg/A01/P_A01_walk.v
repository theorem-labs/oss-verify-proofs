(*                      (api r2          PLAIN, pin            , lps         ): the MACHINE WALK of target_run segment P_A01 =
   ARM 1 (OP_COMPRESS), INLINED in target_run, entry target_run+0xae0 (P_ARM_ENTRY 1), the one exit into the shared
   accounting tail target_run+0x3acc (P_ACCT; row P_H1_ACCT walks it to P_ARM_EXIT) with s11 = 2 (skip) or s11 = (rc <> 0).
   PORT of the 11-15 D17b/DP/Sp/P_compressO_head.v (      , 156 instructions there) by symbol plus offset. The r2 arm is the
   same instruction sequence (                180 instructions with the tail), with these r2 changes only:
     - the statics register s6 -> s8 (r2 loop register file, Tr2/PSpFrame.plregs): ld a1,8(s8) / ld a0,16(s8);
     - V at SPF+536 -> SPF+520 (pc V+16 = sp+536, fe V+32 = sp+552, bits V+576 = sp+1096, nbits V+580 = sp+1100);
     - the dlen word SPF+296 -> SPF+280 (the r2 line buffer, Tr2 P_S_OFF);
     - frame 1344 -> 1328; the shared tail target_run+0x3c88 -> target_run+0x3acc;
     - offsets: 11-15 -> r2  +0xabc -> +0xae0 (entry), +0xae8 -> +0xb0c (ra stage_bytes), +0xaf0 -> +0xb14 (ra compressBound),
       +0x25a8 -> +0x2508 (refill), +0x25cc -> +0x252c, +0x25e0 -> +0x2540 (inline u16), +0x2604 -> +0x2564, +0x260c -> +0x256c,
       +0x2fc4 -> +0x2cdc (no byte), +0x2fd8 -> +0x2cf0, +0x2fe0 -> +0x2cf8, +0x2ff8 -> +0x2d10, +0x2ffc -> +0x2d14 (mod),
       +0x3028 -> +0x2d40 (MID), +0x307c -> +0x2d94, +0x3084 -> +0x2d9c, +0x308c -> +0x2da4, +0x30ac -> +0x2dc4, +0x30b0 -> +0x2dc8,
       +0x30d8 -> +0x2df0 (ra compress), +0x30f0 -> +0x2e08 (ra compress2), +0x30f4 -> +0x2e0c, +0x310c -> +0x2e24 (ra note 1),
       +0x3134 -> +0x2e4c (ra report), +0x3148 -> +0x2e60 (ra keep), +0x314c -> +0x2e64, +0x3164 -> +0x2e7c (ra note 2);
     - the three strings by content (                 +               on the pin): "compress lvl=%d in=%lu\n" = a_target_run_66,
       "  rc=%d dlen=%lu\n" = a_target_run_67, "  out" = a_target_run_54 (11-15: _69, _70, _55).
   The callee walk of compressBound is the shared SITE compressBound_seg_r2 (        R3; statement in
                                       ), a Section hypothesis here.
   KIT: obyte, u16_fun, u16_bounds and the u8 / flag definitions come from       's Tr2/Sp/P_u16_u64 and Tr2/Sp/P_aflag;
   VERBATIM local copies (           ) remain of PA_mut.v:56-72 (u16_val, u16_pc), P_frame_hdr.v:85-90 (u16_of_bytes64), P_uncompressO_head.v:101-106,
   181-216, 319-325 (u16_of_bytes64U, flag1_zeroU, flag1_resU, land1_cases, mod16385U, land64_nz2), P_zmisc.v:122-128
   (compressBound_small). They are to be replaced by the       imports of the same names when       is built.
   Closed proofs only (no open goal, no assumed constant). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Cells Step MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag.   (*         P_u16_u64 8b9f59b7, P_aflag aefd9439 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import compressBound_seg_r2.   (*      the shared site root *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A01_walk () := KReplay.lz_vm "#%J6I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc!t6/4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!ty=N02!sD=8positive!sKI3!ty<6option00C!wB:5!w2$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC!yGgVATC:!snU4D17b2DP5DPImg5psegs!t^W3Lib3Arr4u8ro!uGg7mv_prog!t[\Mem7mem_invC<!v7]3Tr22Sp7P_aflag6u8_pre!uXg;!uX&_len!tpn7flag_ok!tqg5mv_pc!spg<mv_frame_end!xB[4Step8rw_cellsK!#5t@2I!t4Z5!u#$4cell00K!skf1C!#7N?7Z_to_bv!uFB1!~=e<PDSL_STATICS!wK[5Frame5munch!#:?<pro!#5j/!sF81!tRbwmono!#7972eq00!|cn8!|c$val!{rg6set_pc!tmn5u8!swq!uf&mc!}a\Exec3evt!sg[6MState2M!zgb3mkRC=!v7a3Seg3A01:P_A01_walk:P_C1_RET_C!#>o<sub!sC<6modulo!#:9qvalK!#BhB2!vo[8PropExec7seg_rom!vvv;!vv,2K!~8;1C!s@78eq_ind_r!#HOf6vmc_wf00!#<5gVSIZE!xy=of_natC!x#<length!#5?8or!tri7mv_bits!srg8mv_n!ssk5wf!#?ji4zu64!#@[gwf!#@[`!wC4wf!#Fkc>bytes_at_bound!#3_m<!#3_$_range!#3C[StepFast;sf_evt_stepK!#QwC!#ArAD!#Ar%_obligation_1K!#Px?5Instr5instr05!sRG;branch_cond06K!#Q~G4tree02!sSO1!#7`C1!#BN<bool00!#3I;4negb!#T0H6bv_ltuC!#XyX:fetch_wordK!t{A2!t0Z8is_ecallI!xUM!#V{BDecodeC:d!s-$_any!{Md8sf_cong!zL<!u]B>!#\b&result!{oC6bv_add!xQI4sext!uXd<sf_!|$&pc!x[B!#=H89False_ind!sE86!#=g$!uoA;bv_unsigne!#ZY=ltb!uf[7ZBridgeBinr64!t:+_lit!syc6zr!sm$!us75proj1C4!uH&4Bool!s'$=negb_true_iff!#?;<ltb_ge!sF34Znat5Nat2Z9is_nonneg!sk<>pow_po!sN'!#?h74True00!sj<:pow!t6'!uD'9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!w?$00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#8P<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr02!stD3Op203K!uOA1!smI5!uVF3!w%<8B!sJ&C!z6@CZ!sT$Checker_sound!sXA=!sX0C!yf<4f!xQ5!~m&False!y5-!~o,>!~o$f!#6I$!~pClt!#\5V2DU2Sp6USpTac<nth_error_in!w6F5!y;E!xL7!~G;!ygE5Psatz06!sOK2!z:<3nat!sEC1!t5K4!u~>3Pol!#D/-!#mY53!vBN!|<J1!#^z9x!y~-5Lists4List9!xg+!yz=to_na!yze8zbyte_at!#>W;sym!#I^M6!sRHmsize04!#APc?sf_install_loa!#@PA:bv_extract!xo>N01!#GWJ6BvBase@le_!#Oz$to_word!#GW@3Sem4core00K!sOJ1!#EEH9bvmap_set!vxhload8_direc!#v9g9mv_op_off!stg6mv_cfg!sqg:!sq%_len!#nEf2!tbkrepea!#[plters!#vOkstep_max!y/kbudget!uakstep!vVh7mv_n!#x3i;!sr$liberr!vUkn_skip!stg=mv_saw!tnn:mv_last_rc!xFkn_chk!vZmfail!stkfailed!wPkalloc_ba!}gi<mv_out!#:D$!swg>!sw&written!vbkdiges!~ch6mv_rng!z6karena!#3Vjlive!#9^f5!vGhh!y'l4mv_h!#3?jscratc!suX!#@W/=sf_addr_ztobv!#t~;tran!$6N[!#wV'9b_add!#a'^4StepD!#^:'!#k<&add!v$d6!v$$1!snd7sf_refl!vLd5!uN`!vH$F!vH7_rC!#G~C5alu64!#KsGaluop!$/i\!#}c+alu_add!#MdM:!wsd!#j<&T!tDN8!uad8!ua&i!tDN7!#neY<write_to_mem!u0[3Mem2wa!se_3le8!wud@!#R/,store!#QAQ=!{m$!#QF&!t]h!tU$!#Om&I!#Z@?0!~&`>!$>n&!#|F%!srZ!#;h$:!sp%size!#71`!$Ep%!u}%_c!vv$K!#ke<1!t<`A!uy+!t=%!#K>X!u|,5c!uw_!sj%7cell_at!sla6c!zP`!y72!~Q$!t_a8!uM$up!y~\3TacA!wm%lb_of!zta!st-u!st-!#a5:9add_assoc!t?_5dfact!#jD5;ZifyClasses7rew_iff!sMB5mkrel!#B>8if!#>p%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq_iff!#kkE6!#kkD3!#9}^:!$9z$_!#:+]3Tac?!#5F%tx_introK!sr^4ib!#uh$!y263and!$$C97f_equal!{H`ib!#6C]3Tac9!v#+!sl_B!#4i'!$:,$!$$b]3Tac@!su2h!ss_<u8ro!sog=munch!#7C$!sp]!$J+$6inside!ska;wmono!#8|`3Arr9!v@$read!#EzY=ov!se$!#Bua!#H,&6v_addi!#oT@9bv_!$0|%!$3rHz!#Qm]3Mem3zxb!sf_Azext!#qW&!vH$!#;E;7add_0_r!vh\!$5q-load_goal!#tiM!$@|B!$5B,_in!$Bo%!#tKCmodulus!#QtD2w!#H9[!$T]%6w0!$5$5!#IF,fs!sC>s!#@w\!#UT-mul!$8X<mu!#8H[!$7]&5zr_bv!#Kz;:comparison!$^@=!sL/2!sLH3!uK,N!uK+Nat1N2le!xKE7mul_div!zMIul!#WCg5m_mul!#T]MB!#4tfsrli!$$q<shiftr!$&lM3!#B:D7!sIE5!#[\M7!u|d8alu!u~$!wBN9!wBhubw!#4A@8bv_swrap!}>c9zr_!x;%!#`#H32!wIN2!szFlow3!$_4d6w!vS$!woN=!wohl!|3D!#6E<4la!#7R\!x-'A!$Gr-_land!wfN3!|1jlli!u>c;zr!u4$!#HM^!#Bc/n!#BcB7bv_wrap!vNN:!vNi!tj$!$8+b=zforallb_spec!#=B<eqb!$9@e!t:&!{R=eqb_eq!vjG!$[P/1!$YFLeq!tM@_dec!#?516Specif7sum!$Zy7!#RE%not!$kKvflag1_zeroU!yMW!#{13set!$h'$!u{;8lt!x{%!#B4;8Boo!s{$!$:=B!#6$/!#3+\!#IA&:sf!#wl$MR!srd7sf_btg!$;Md!#vr$4!$_$Z!#g+b!#nV%4C3!#4S$7tactics<!#YQ%_hel!#=t[4Step=wa_of!#v|&!sq`D!#is3!#hD]!#gW$!so%!$B:$4'!x<d=!#ou&!#P=R!#``i4!#5QS2!#3{vland1_case!#3-<7eqb_neq!sG=div_mo!$aA=div!sC<=mod_pos!#jEA!sM$neg!sM25!#gX$PreOmega1Z;div_0_r_ext!sL>mod!sL+!x?Z9LiaTuning9zify_done!#g\E!#K-[!#UE%;lit_add!#UJ@app!%&`v!#:C$resU!#N;D4!tOv9P_C1_MID4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** KIT: verbatim 11-15 pure definitions and lemmas (see the header)   *)
(* ===================================================================== *)
(* the 11-15 P_u16_u64 / P_aflag definitions and lemmas: from       's Tr2/Sp/P_u16_u64 and Tr2/Sp/P_aflag (imports) *)

(** PA_mut.v:56-57 *)
Definition u16_val (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (mv_pc v)).
Definition u16_pc (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (mv_pc v)).

(** PA_mut.v:59-72 (pure; the core lemma uses u16_pre_next; u16_bounds from Tr2/Sp/P_u16_u64) *)
Lemma u16_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u16_pc v payload)).
Proof.
  intros v payload WF LE. pose proof (wf_frame_end v WF) as R. unfold zu64 in R.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B]. unfold u16_pc.
  set (q := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  destruct WF; split; vmcbn; try assumption; unfold zu64 in *; lia.
Qed.
Lemma u16_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u16_pc v payload)) payload.
Proof.
  intros vA v payload PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B].
  split; [apply u16_wf; assumption|]. cbn. unfold u16_pc in *. repeat split; try assumption; lia.
Qed.

(** P_frame_hdr.v:85-90 *)
Lemma u16_of_bytes64 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.shiftl hi 8 mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

(** P_uncompressO_head.v:101-106, 181-216, 319-325 *)
Lemma u16_of_bytes64U : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply u16_of_bytes64; assumption.
Qed.

Lemma flag1_zeroU : forall v P, mv_nbits v = 0 ->
  flag_val v P = Z.land (u8_val v P) 1 /\ flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P N0. rewrite (u8_val_obyte v P), (u8_pc_obyte v P).
  unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite N0. cbn [Z.eqb]. split; reflexivity.
Qed.
Lemma flag1_resU : forall v P, mv_nbits v <> 0 ->
  flag_val v P = Z.land (mv_bits v) 1 /\ flag_vmc v P = set_bits (set_pc v (mv_pc v)) (Z.shiftr (mv_bits v) 1) (mv_nbits v - 1).
Proof.
  intros v P NZ. unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc.
  replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). split; reflexivity.
Qed.

Lemma land1_cases : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

Ltac mod16385U X :=
  match goal with |- context [Z_to_bv 64 (X + - ?e)] =>
    let Fb := (eval pattern X in (X + - e)) in
    lazymatch Fb with ?f _ =>
      let E16 := fresh "E16" in
      pose proof (zforallb_spec 65536 0 (fun x => Z.eqb (f x) (x mod 16385)) ltac:(vm_compute; reflexivity) X
                    ltac:(change (0 + Z.of_nat 65536) with 65536; lia)) as E16;
      cbv beta in E16; apply Z.eqb_eq in E16; rewrite E16; clear E16
    end
  end.

(**     (no sentence over 2 s): the reciprocal of 16385 SYMBOLICALLY, in place of mod16385U's 65536-value enumeration
    (3.7 s + a 3.3 s Qed). The term is the one zstep leaves after the nine instructions at target_run+0x2d14 (lui a5,0xfffd ;
    sll a6,a0,48 ; sll a5,a5,4 ; mulhu ; srl 30 ; sll 14 ; or ; lui ; sub): with 4294770688 = 65533 * 2^16 the high product
    word is exactly 65533 * X, q = 65533 * X / 2^30 is X / 16385 on each of the four ranges, and (q << 14) | q = 16385 * q. *)
Lemma mod16385_recip : forall X, 0 <= X < 65536 ->
  X + - Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl X 48) 18446744073709551615 * 4294770688) 64)
                                              18446744073709551615) 30) 14) 18446744073709551615)
              (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl X 48) 18446744073709551615 * 4294770688) 64)
                                18446744073709551615) 30)
  = X mod 16385.
Proof.
  intros X HX.
  rewrite (Z.shiftl_mul_pow2 X 48) by lia. change (2 ^ 48) with 281474976710656.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mod_small (X * 281474976710656)) by lia.
  replace (X * 281474976710656 * 4294770688) with (X * 65533 * 18446744073709551616) by lia.
  rewrite (Z.shiftr_div_pow2 _ 64) by lia. change (2 ^ 64) with 18446744073709551616.
  rewrite Z.div_mul by lia. rewrite (Z.mod_small (X * 65533)) by lia.
  rewrite (Z.shiftr_div_pow2 _ 30) by lia. change (2 ^ 30) with 1073741824.
  destruct (Z.lt_ge_cases X 16385) as [R0|R0]; [| destruct (Z.lt_ge_cases X 32770) as [R1|R1];
    [| destruct (Z.lt_ge_cases X 49155) as [R2|R2]]].
  - assert (Q : X * 65533 / 1073741824 = 0) by (apply Z.div_small; lia). rewrite Q.
    change (Z.lor (Z.shiftl 0 14 mod 18446744073709551616) 0) with 0.
    rewrite (Z.mod_small X 16385) by lia. lia.
  - assert (Q : X * 65533 / 1073741824 = 1) by (symmetry; apply Z.div_unique with (X * 65533 - 1073741824); lia). rewrite Q.
    change (Z.lor (Z.shiftl 1 14 mod 18446744073709551616) 1) with 16385.
    apply Z.mod_unique with 1; lia.
  - assert (Q : X * 65533 / 1073741824 = 2) by (symmetry; apply Z.div_unique with (X * 65533 - 2147483648); lia). rewrite Q.
    change (Z.lor (Z.shiftl 2 14 mod 18446744073709551616) 2) with 32770.
    apply Z.mod_unique with 2; lia.
  - assert (Q : X * 65533 / 1073741824 = 3) by (symmetry; apply Z.div_unique with (X * 65533 - 3221225472); lia). rewrite Q.
    change (Z.lor (Z.shiftl 3 14 mod 18446744073709551616) 3) with 49155.
    apply Z.mod_unique with 3; lia.
Qed.

Lemma land64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

(** P_zmisc.v:122-128 *)
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold Deflate.compressBound_m, ZIface.wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

(* ===================================================================== *)
(** ** ARM 1 on r2: the cut points (symbol plus offset)                    *)
(* ===================================================================== *)
Definition P_C1_ENTRY : Z := (addr! (AddrP.f_target_run + 0xae0)).        (** = P_ARM_ENTRY 1 *)
Definition P_C1_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xb0c)).    (** ra of the jal stage_bytes *)
Definition P_C1_RET_CB : Z := (addr! (AddrP.f_target_run + 0xb14)).       (** ra of the jal compressBound *)
Definition P_C1_U16 : Z := (addr! (AddrP.f_target_run + 0x2540)).         (** the inline u16's first load *)
Definition P_C1_MOD : Z := (addr! (AddrP.f_target_run + 0x2d14)).         (** after `or a0,a5,a0`: the u16 in a0 *)
Definition P_C1_MID : Z := (addr! (AddrP.f_target_run + 0x2d40)).         (** `sd a0,280(sp)`: dlen in a0 *)
Definition P_C1_MID4 : Z := (addr! (AddrP.f_target_run + 0x2d44)).        (** the bgeu after the dlen store *)
Definition P_C1_RET_C : Z := (addr! (AddrP.f_target_run + 0x2df0)).       (** ra of the jal compress *)
Definition P_C1_RET_C2 : Z := (addr! (AddrP.f_target_run + 0x2e08)).      (** ra of the jal compress2 *)
Definition P_C1_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x2e24)).    (** ra of the first jal dsl_note *)
Definition P_C1_RET_REP : Z := (addr! (AddrP.f_target_run + 0x2e4c)).     (** ra of the jal dsl_report *)
Definition P_C1_RET_KEEP : Z := (addr! (AddrP.f_target_run + 0x2e60)).    (** ra of the jal keep = `j + 0x2e7c` *)
Definition P_C1_RET_NOTE2 : Z := (addr! (AddrP.f_target_run + 0x2e7c)).   (** ra of the second jal dsl_note = the snez *)
Definition P_C1_FMT : Z := AddrP.a_target_run_66.                          (** "compress lvl=%d in=%lu\n" *)
Definition P_C1_FMT2 : Z := AddrP.a_target_run_67.                         (** "  rc=%d dlen=%lu\n" *)
Definition P_C1_OUT : Z := AddrP.a_target_run_54.                          (** "  out" *)

Lemma P_C1_ENTRY_arm : P_C1_ENTRY = P_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** the cursor model's cases (P_compressO_head.v:69-90, unchanged)     *)
(* ===================================================================== *)
Lemma u16_noneC : forall v P, mv_frame_end v <= mv_pc v -> u16_val v P = 0 /\ u16_pc v P = mv_pc v.
Proof.
  intros v P H.
  assert (E : (mv_pc v <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
  unfold u16_val, u16_pc, u16_fun, obyte. repeat first [ rewrite E | progress cbn [fst snd] ]. split; lia.
Qed.
Lemma u16_oneC : forall v P, mv_pc v < mv_frame_end v -> mv_frame_end v <= mv_pc v + 1 ->
  u16_val v P = zbyte_at P (mv_pc v) /\ u16_pc v P = mv_pc v + 1.
Proof.
  intros v P H1 H2.
  assert (E1 : (mv_pc v <? mv_frame_end v) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (mv_pc v + 1 <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
  unfold u16_val, u16_pc, u16_fun, obyte. repeat first [ rewrite E1 | rewrite E2 | progress cbn [fst snd] ]. split; lia.
Qed.
Lemma u16_twoC : forall v P, mv_pc v + 1 < mv_frame_end v ->
  u16_val v P = zbyte_at P (mv_pc v) + 256 * zbyte_at P (mv_pc v + 1) /\ u16_pc v P = mv_pc v + 2.
Proof.
  intros v P H.
  assert (E1 : (mv_pc v <? mv_frame_end v) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (mv_pc v + 1 <? mv_frame_end v) = true) by (apply Z.ltb_lt; lia).
  unfold u16_val, u16_pc, u16_fun, obyte. repeat first [ rewrite E1 | rewrite E2 | progress cbn [fst snd] ]. split; lia.
Qed.

(* ===================================================================== *)
(** ** the 8-byte store over V's two 4-byte reservoir cells (unchanged)   *)
(* ===================================================================== *)
Lemma rw_cells_recast_midC : forall segs (m : word -> option byte) A pre mid mid' post,
  rw_cells segs m A (pre ++ mid ++ post) -> Cells.cells_wf mid' -> Cells.cells_bytes mid' = Cells.cells_bytes mid ->
  Cells.cells_size mid' = Cells.cells_size mid ->
  rw_cells segs m A (pre ++ mid' ++ post).
Proof.
  intros segs m A pre mid mid' post [[Hwf Hb] Hw] W B S.
  apply Cells.cells_wf_app in Hwf. destruct Hwf as [H1 H23]. apply Cells.cells_wf_app in H23. destruct H23 as [H2 H3].
  split; [split|].
  - apply Cells.cells_wf_app. split; [exact H1|]. apply Cells.cells_wf_app. split; [exact W| exact H3].
  - rewrite !Cells.cells_bytes_app in *. rewrite B. exact Hb.
  - rewrite !Cells.cells_size_app in *. rewrite S. exact Hw.
Qed.

Ltac pre_bitsC cs :=
  lazymatch cs with
  | C4 _ :: C4 _ :: (CB 64 _ :: nil) => let T := type of cs in lazymatch T with list ?X => constr:(@nil X) end
  | ?c :: ?rest => let p := pre_bitsC rest in constr:(c :: p)
  end.
Ltac pre_wordC cs :=
  lazymatch cs with
  | C8 _ :: (CB 64 _ :: nil) => let T := type of cs in lazymatch T with list ?X => constr:(@nil X) end
  | ?c :: ?rest => let p := pre_wordC rest in constr:(c :: p)
  end.
Ltac bits_to_cbC V :=
  lazymatch type of V with
  | rw_cells ?s ?m ?A ?cs =>
      let pre := pre_bitsC cs in
      lazymatch cs with
      | context [C4 ?a :: C4 ?b :: (CB 64 ?scr :: nil)] =>
          let V2 := fresh "V2" in
          pose proof (rw_cells_merge s m A pre (C4 a :: C4 b :: nil) (CB 64 scr :: nil) V) as V2;
          cbn [app Cells.cells_size Cells.csize Nat.add] in V2;
          clear V; rename V2 into V
      end
  end.
Ltac word_to_bitsC V :=
  lazymatch type of V with
  | rw_cells ?s ?m ?A ?cs =>
      let pre := pre_wordC cs in
      lazymatch cs with
      | context [C8 ?w :: (CB 64 ?scr :: nil)] =>
          let V2 := fresh "V2" in
          pose proof (rw_cells_recast_midC s m A pre (C8 w :: nil) (C4 (Z_to_bv 64 0) :: C4 (Z_to_bv 64 7) :: nil)
                        (CB 64 scr :: nil) V (conj I (conj I I))
                        ltac:(vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]) ltac:(reflexivity)) as V2;
          cbn [app] in V2; clear V; rename V2 into V
      end
  end.

Section A01Walk.
  (** the shared site (        R3): the callee walk of compressBound (11-15 P_zmisc.compressBound_seg, P_zmisc.v:131) *)
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.

(* ===================================================================== *)
(** ** + 0x0ae0: the two NULL tests, stage_bytes(V, sc_in, 8192, K_RAW)   *)
(* ===================================================================== *)
Lemma oc1_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold P_C1_ENTRY, P_C1_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s11,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j + 0x3acc *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j + 0x3acc *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,520 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(* ===================================================================== *)
(** ** + 0x2d14: the u16 bounded by SC_OUT (the reciprocal of 16385)      *)
(* ===================================================================== *)
Lemma oc1_mod : forall (Q : machine_state -> Prop) (X : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= X < 65536 ->
  (forall (z15 z16 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (X mod 16385)) x11 x12 x13 x14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 X) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MOD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros XR K. unfold P_C1_MOD, P_C1_MID in *.
  (* lui a5 ; sll a6,a0,0x30 ; sll a5 ; mulhu ; srl ; sll ; or ; lui a6 ; sub a0,a0,a5 *)
  do 9 zstep.
  rewrite (mod16385_recip X XR).   (*      symbolic, was mod16385U's enumeration *)
  pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as XM.
  (* addw a6,a6,-1 ; and a0,a0,a6 *)
  do 2 zstep.
  replace (Z.land (X mod 16385) 65535) with (X mod 16385)
    by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; change (2^16) with 65536; symmetry; apply Z.mod_small; lia).
  exact (K _ _).
Qed.

(* ===================================================================== *)
(** ** + 0x2540: dsl_bounded(SC_OUT)'s u16 inline, then the mod           *)
(* ===================================================================== *)
Lemma oc1_u16 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m0 m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m0 m -> wmono psegs m0 m ->
  (forall (m' : word -> option byte) (z13 z14 z15 z16 : word),
     z13 = Z_to_bv 64 (mv_frame_end v) -> z14 = Z_to_bv 64 (u16_pc v P) ->
     VAT psegs m' (SP + 520) (set_pc v (u16_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m0 m' -> wmono psegs m0 m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u16_val v P mod 16385)) x11 x12 z13 z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_U16) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO MU WM K.
  unfold P_C1_U16 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
  (* ld a4 = pc ; ld a3 = fe ; bgeu a4,a3 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: the u16 is 0, the cursor unchanged ===== *)
    br_t B1. try clear B1.
    pose proof (u16_noneC v P GE1) as (UV & UP). rewrite UV, UP in K.
    (* + 0x2cf0: li a0,0 ; bgeu a4,a3 (taken) ; + 0x2564: li a5,0 ; j + 0x2d10 ; or a0,a5,a0 *)
    zstep. zstep. br_t B2. try clear B2. zstep. zstep. zstep.
    rewrite ?Z.lor_0_l.
    eapply (oc1_mod _ 0); [lia|]. intros z15 z16.
    eapply K; [reflexivity | first [reflexivity | f_equal; lia] | | exact PB | eassumption | exact MU | exact WM].
    vat_close. eassumption. }
  (* ===== the low byte ===== *)
  br_f B1. try clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* ld a0 = prog ; add a0,a0,a4 ; add a4,a4,1 ; sd a4,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a0 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  (* bltu a4,a3 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== no high byte: the u16 = the low byte, the cursor pc + 1 ===== *)
    br_f B2. try clear B2.
    pose proof (u16_oneC v P LT1 GE2) as (UV & UP). rewrite UV, UP, ZB1 in K.
    (* li a5,0 ; j + 0x2d10 ; or a0,a5,a0 *)
    zstep. zstep. zstep.
    rewrite ?Z.lor_0_l.
    eapply (oc1_mod _ (bv_unsigned b1)); [lia|]. intros z15 z16.
    eapply K; [reflexivity | first [reflexivity | f_equal; lia] | | exact PB | eassumption | exact MU | exact WM].
    vat_close. eassumption. }
  (* ===== the high byte ===== *)
  br_t B2. try clear B2.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u16_twoC v P LT2) as (UV & UP). rewrite UV, UP, ZB1, ZB2 in K.
  (* + 0x2cf8: ld a5 = prog ; add a5,a5,a4 ; add a4,a4,1 ; sd a4,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
  (* lbu a5 ; sll a5,a5,8 ; or a0,a5,a0 *)
  zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
  zstep. zstep.
  rewrite (u16_of_bytes64U (bv_unsigned b1) (bv_unsigned b2)) by lia.
  eapply (oc1_mod _ (bv_unsigned b1 + 256 * bv_unsigned b2)); [lia|]. intros z15 z16.
  eapply K; [reflexivity | first [reflexivity | f_equal; lia] | | exact PB | eassumption | exact MU | exact WM].
  vat_close.
  first [ eassumption
        | repeat match goal with |- context [?a + 2] => replace (a + 2) with (a + 1 + 1) by lia end; eassumption ].
Qed.

(* ===================================================================== *)
(** ** + 0x0b0c: compressBound, the first flag, the bound or the bounded  *)
(* ===================================================================== *)
(** the first flag's last steps (from + 0x252c: srlw a1,a3,1 ; and a3,a3,1 ; sw a1,1096(sp) ; sw a2,1100(sp) ; bnez a3),
    then: flag clear: the inline u16 (oc1_u16) ; flag set: a0 = min(bound, 16384) ; ld a4 = pc ; ld a3 = fe ; j + 0x2d40 *)
Ltac flag1_headC byte :=
  zstep; rewrite ?(srliw1_small byte) by lia; zstep; zstep; zstep; zstep.
Ltac flag1_0C K0 MU WM PB PRE1 PLO SP0 SPB F0 :=
  let BT := fresh "BT" in
  br_f BT; try clear BT;
  lazymatch type of K0 with
  | context [VAT _ _ _ (set_pc ?v1 _)] =>
      eapply (oc1_u16 _ _ v1);
        [ exact SP0 | exact SPB | vat_close; eassumption | exact PB | eassumption | exact PRE1 | vmcbn; exact PLO
        | exact MU | exact WM | ];
      let m' := fresh "m'" in let z13 := fresh "z13" in let z14 := fresh "z14" in let z15 := fresh "z15" in
      let z16 := fresh "z16" in let E13 := fresh "E13" in let E14 := fresh "E14" in let V' := fresh "V'" in
      let PB' := fresh "PB'" in let MI' := fresh "MI'" in let MU' := fresh "MU'" in let WM' := fresh "WM'" in
      intros m' z13 z14 z15 z16 E13 E14 V' PB' MI' MU' WM';
      eapply K0; [ exact F0 | reflexivity | first [reflexivity | f_equal; lia] | exact E13 | exact E14 | exact V'
                 | exact PB' | exact MI' | exact MU' | exact WM' ]
  end.
Ltac flag1_1C cb K1 MU WM PB F1 :=
  let BT := fresh "BT" in
  br_t_by BT ltac:(first [ lia | rewrite F1 in *; cbn in *; lia | rewrite F1 in *; discriminate ]); try clear BT;
  (* + 0x256c: lui a3,0x4 ; bltu a0,a3 *)
  zstep; zstep;
  let CL := fresh "CL" in let B5 := fresh "B5" in
  destruct (Z.lt_ge_cases cb 16384) as [CL|CL];
  [ br_t B5; try clear B5;
    (* ld a4 = pc ; ld a3 = fe ; j + 0x2d40 *)
    zstep; zstep; zstep;
    replace (Z_to_bv 64 cb) with (Z_to_bv 64 (if 16384 <? cb then 16384 else cb))
      by (destruct (Z.ltb_spec 16384 cb); [exfalso; lia| reflexivity])
  | br_f B5; try clear B5;
    (* lui a0,0x4 ; ld a4 = pc ; ld a3 = fe ; j + 0x2d40 *)
    zstep; zstep; zstep; zstep;
    replace (Z_to_bv 64 16384) with (Z_to_bv 64 (if 16384 <? cb then 16384 else cb))
      by (destruct (Z.ltb_spec 16384 cb); [reflexivity| f_equal; lia]) ];
  (eapply K1; [ exact F1 | reflexivity | first [reflexivity | f_equal; lia] | reflexivity | first [reflexivity | f_equal; lia]
              | | exact PB | eassumption | exact MU | exact WM ];
   vat_close; eassumption).

Lemma oc1_s1 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= n < 2^20 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v ->
  (* the flag set: dlen = min(compressBound(n), SC_OUT) *)
  (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 z16 : word),
     flag_val v P = 1 ->
     z11 = Z_to_bv 64 (mv_bits (flag_vmc v P)) -> z12 = Z_to_bv 64 (mv_nbits (flag_vmc v P)) ->
     z13 = Z_to_bv 64 (mv_frame_end v) -> z14 = Z_to_bv 64 (mv_pc (flag_vmc v P)) ->
     VAT psegs m' (SP + 520) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9
                      (Z_to_bv 64 (if 16384 <? Deflate.compressBound_m n then 16384 else Deflate.compressBound_m n))
                      z11 z12 z13 z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m' (seg_rom psegs))) ->
  (* the flag clear: dlen = the u16 at the cursor mod 16385 *)
  (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 z16 : word),
     flag_val v P = 0 ->
     z11 = Z_to_bv 64 (mv_bits (flag_vmc v P)) -> z12 = Z_to_bv 64 (mv_nbits (flag_vmc v P)) ->
     z13 = Z_to_bv 64 (mv_frame_end v) -> z14 = Z_to_bv 64 (u16_pc (flag_vmc v P) P) ->
     VAT psegs m' (SP + 520) (set_pc (flag_vmc v P) (u16_pc (flag_vmc v P) P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9
                      (Z_to_bv 64 (u16_val (flag_vmc v P) P mod 16385))
                      z11 z12 z13 z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR V PB MI PRE PLO FOK K1 K0.
  unfold P_C1_RET_STAGE, P_C1_RET_CB, P_C1_MID in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (u8_val_range v P) as BR.
  pose proof (flag_pre_next (SP + 520) v P PRE) as PRE1.
  pose proof (compressBound_small n NR) as [CBE CBR]. clear CBE.
  (* mv s0,a0 ; jal compressBound ; the callee (the site compressBound_seg_r2) ; back at + 0xb14 *)
  zstep. zstep.
  eapply compressBound_seg_r2; [exact NR|]. intros y11 y12 y13.
  rewrite MState.ret_pc_even by (cbn; lia).
  set (cb := Deflate.compressBound_m n) in *.
  vat_open V.
  (* lw a2,1100(sp) ; bnez a2 *)
  zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep.
  destruct (Z.eq_dec (mv_nbits v) 0) as [N0|NN0].
  - (* ===== the reservoir empty: refill (+ 0x2508) ===== *)
    rewrite N0. br_f B0. try clear B0.
    pose proof (flag1_zeroU v P N0) as (FV & FM). rewrite FV, FM in K0, K1. rewrite FM in PRE1.
    (* j + 0x2508 ; ld a4 = pc ; ld a3 = fe ; bgeu a4,a3 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    + br_f B1. try clear B1.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      assert (EU : u8_val v P = bv_unsigned b)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB).
      assert (EPC : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC in K0, K1, PRE1.
      (* ld a1 = prog ; add a2,a4,1 ; sd a2,536(sp) ; add a1,a1,a4 ; lbu a3 ; li a2,7 *)
      zstep. zstep. zstep. zstep.
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
      zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB. zstep.
      flag1_headC (bv_unsigned b). destruct (land1_cases (bv_unsigned b)) as [FH0|FH1].
      { flag1_0C K0 MU WM PB PRE1 PLO SP0 SPB FH0. }
      { flag1_1C cb K1 MU WM PB FH1. }
    + (* ===== no byte: the flag is 0, bits = 0, nbits = 7 by ONE 8-byte store; then the u16 is 0 ===== *)
      br_t B1. try clear B1.
      assert (EU0 : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EP0 : u8_pc v = mv_pc v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rewrite EU0, EP0 in K0, K1. rewrite ?Z.shiftr_0_l, ?Z.land_0_l in K0, K1.
      (* + 0x2cdc: li a1,0 ; li a2,7 ; sll a0,a2,0x20 *)
      zstep. zstep. zstep.
      bits_to_cbC V.
      (* sd a0,1096(sp) *)
      zstep.
      word_to_bitsC V.
      (* bltu a4,a3 (not taken) ; + 0x2cf0: li a0,0 ; bgeu a4,a3 (taken) ; + 0x2564: li a5,0 ; j + 0x2d10 ; or a0,a5,a0 *)
      zstep. br_f B2. try clear B2. zstep. zstep. br_t B3. try clear B3. zstep. zstep. zstep.
      rewrite ?Z.lor_0_l.
      eapply (oc1_mod _ 0); [lia|]. intros z15 z16.
      lazymatch type of K0 with
      | context [u16_val ?v1 P] =>
          let UV := fresh "UV" in let UP := fresh "UP" in
          pose proof (u16_noneC v1 P ltac:(vmcbn; lia)) as (UV & UP); vmcbn_in UP; rewrite UV, UP in K0
      end.
      eapply K0; [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | exact PB | eassumption | exact MU | exact WM ].
      vat_close. eassumption.
  - (* ===== the reservoir holds bits (+ 0xb20) ===== *)
    br_t B0. try clear B0.
    pose proof (flag1_resU v P NN0) as (FV & FM). rewrite FV, FM in K0, K1. rewrite FM in PRE1.
    (* lw a3,1096(sp) ; addw a2,a2,-1 ; j + 0x252c *)
    zstep. rewrite (sx32_small (mv_bits v)) by lia. zstep. rewrite ?(swrap32_id (mv_nbits v + -1)) by lia. zstep.
    replace (mv_nbits v - 1) with (mv_nbits v + -1) in K0, K1, PRE1 by lia.
    flag1_headC (mv_bits v). destruct (land1_cases (mv_bits v)) as [FH0|FH1].
      { flag1_0C K0 MU WM PB PRE1 PLO SP0 SPB FH0. }
      { flag1_1C cb K1 MU WM PB FH1. }
Qed.

(* ===================================================================== *)
(** ** + 0x2d40: dlen stored, dsl_choice(11), the second flag, the call   *)
(* ===================================================================== *)
Ltac mod11C X :=
  lazymatch goal with
  | |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
      let Fb := (eval pattern X in (Z.land e 255 + -1)) in
      lazymatch Fb with
      | ?f _ =>
          let E11 := fresh "E11" in
          pose proof (zforallb_spec 256 0 (fun x => Z.eqb (f x) (x mod 11 - 1)) ltac:(vm_compute; reflexivity) X
                        ltac:(change (0 + Z.of_nat 256) with 256; lia)) as E11;
          cbv beta in E11; apply Z.eqb_eq in E11; rewrite E11; clear E11
      end
  end.

(** the second flag's last steps and the call (from + 0x2dc8: and a3,a1,1 ; ld a2 = sc_in ; ld a0 = sc_out ; srl a1,a1,1 ;
    sw a1,1096(sp) ; sw a5,1100(sp) ; add a1,sp,280 ; bnez a3 ; then mv a3,s0 ; jal compress, or mv a3,s0 ; mv a4,s1 ;
    jal compress2) *)
Ltac vat_doneC :=
  vat_close;
  first [ eassumption
        | repeat match goal with |- context [?a + 2] => replace (a + 2) with (a + 1 + 1) by lia end; eassumption ].
Ltac flag_tail0C K0 MU WM PB F0 :=
  let BT := fresh "BT" in
  br_f BT; try clear BT; zstep; zstep;
  eapply K0; [exact F0| | exact PB| eassumption| eassumption| exact MU| exact WM];
  vat_doneC.
Ltac flag_tail1C K1 MU WM PB F1 :=
  let BT := fresh "BT" in
  br_t_by BT ltac:(first [ lia | rewrite F1 in *; cbn in *; lia | rewrite F1 in *; discriminate ]); try clear BT;
  zstep; zstep; zstep;
  eapply K1; [exact F1| | exact PB| eassumption| eassumption| exact MU| exact WM];
  vat_doneC.

(** + 0x2d44 (after the dlen store), a byte for dsl_choice(11): oc1_s1b's first branch *)
Lemma oc1_s1b_b : forall (Q : machine_state -> Prop) (SP D n sin sout : Z) (v : vmc) (P : list byte)
    (m m1 : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m1 (SP + 520) v -> u8ro psegs m1 (mv_prog v) P -> mem_inv psegs m1 -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v -> mv_pc v < mv_frame_end v ->
  rw_cells psegs m1 (SP + 280) [C8 (Z_to_bv 64 D)] ->
  rw_cells psegs m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m1 -> wmono psegs m m1 ->
  (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 0 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress) fc None m' (seg_rom psegs))) ->
  (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (forall (m' : word -> option byte) (z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 1 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n)
                      (Z_to_bv 64 (u8_val v P mod 11 - 1)) z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 D) (Z_to_bv 64 (mv_bits v))
                   (Z_to_bv 64 (mv_nbits v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MID4) fc None m1 (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_A01_walk ()) [] "#J8&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp%gp%hp%ip'2p'3p'4g0000S10p-0pB1000g0017S11Q!s%-g001US12g002_S13g003?S14g003bS15g004@S16Q!s%$g004eS17O1O1S18O1S19O1S1:O1S1;O1S1<Q14Q15Q!sX'Q!sG%=O1S1>O1S1?O1S1@O1S1Ag005JS1BQ!sa%C!tt%S1DQ1Dg005lQ!tN$6XS1E!sq$!tF&FO1S1GQ1AO2!t<'!t%$HO1S1IQ1A!s%eg007=S1Jg007YS1K!uF-!s%>E!s+'!s/+!u$&LO1S1MO1S1NO1!s$?S1OfQO2Q!tH$87S1PfRQ!tM3!t/+6Q!v&%QO1S1R!sp3SO2g008TS1T!si'!t]&U!s6$!wP$VO2S1W!sP$91S1X!tH%9LS1YfR!s=%jS1ZfRQ1WO2O2S1[Q!s%'g00:FS1\g00;NS1]fOQ1PfW!t~1E!wc&^O1S1_!tN%`O1S1aO2fRO4g00<VS1bQ1]fPg00=WS1cfSO1!sC&>cS1dQ1]fQ!t\$?gS1eQ1PfZQ!sh$UfTO3Q1JQ1PQ1cfVO1g00A9S1ffVO1O2f[!s]$BIfWO1Q1Zg00C\S1gfX!sP$DfS1hfXO1!sL$F7S1iQ1]fVQ1Pf^!u?4E!{4&j!w',kO1S1l!sd$G=S1mg00G]S1ng00HbS1og00IgS1pQ1@f]O2!tC$JMS1qQ1nO1O3O4Q!tA%WQ1Pg00JmS1r!tG$!t8$sO2Q1mQ1nQ1oQ!sl%\O2O1Q!sg+S1t!sj+X!u|$!se%!}$$uO2Q1t!vf$L<S1vQ!to$M@S1w!~]%O2S1xg00M`S1y!~s'PQ1Pfa!v~$S1zQ!sl%PQ1z!v/-!{8${O1S1|O1S1}O2O4!tx$xQ!so0zQ!|K9EQ!#3E$~O1S20O1S21O1S22O1S23O1S24!v~$25!tJ6!se$2!{R/26!tN9faQ1l!sh$faQ1KQ24O1S27!sS%qQ1xO1S28O3O3O3fZfYO3g00N@S29Q1]f[fZO3Q1D!~t/ODS2:!#66$O^S2;g00Q2S2<fbg00R=S2=fb!z6$aO2S2>Q1YO3Q1\Q1]f4Q1Pfh!vu%2?g00SNS2@Q2<fcQ2=fc!s]$bO2S2AO4Q!{x%5Q1cfdO1fcO4Q!{n%6O2S2B!x`&7Q1Pfk!u[$S2C!yA3jO2S2D!yD02EO4Q!xw$!wq4Pfl!tk&F!xb+2FQ!xJ<2FQ!we'2FQ!wI<l!wI+lQ!wA&!w9'S2Gfef8O3Q!w7%ff9!wH$TbS2HQ1]fog00UcS2Ig00VeS2J!uO%g00WgO2!u\&nO2S2Kfbfaf`f_f^!s=&!v1$L!sW+YES2Mg00YbS2Ng00ZBS2OfifhO2!yq$E!#6J$2PO1S2Q!s;&7O1O2O2S2RQ2D!sq%Q1Pfn!uI$O2S2S!t;&kO2S2TQ2Lf9f8f7fZfYfXfWfVfUfT!s_'rO2S2UfSfRfQfPfOfNfMOOfe!sF'K!|'-6!#82,E!s;:!#9V'2VO1S2WO1S2XO1S2Y!{}'ZO1!s$3S2[O2S2\fdg00[TS2]Q1AO1S2^f:g00\6S2_Q1]O1O7O3!#=$$!s+Gi203z16pB1120i213z15!s3$1i223z14!s3$2i232m'!s2$!|h-!|`$Q2>!w:+!|A'3Q2?Q!{u-4!{u55O2S2`!{u&6Q2CQ!{I'!ys$7!ys-!z#$!yn%Q2IQ!yd-]?O2Q!yZ02LQ!xc%2SQ!xG$Q2R!xH6!x=K!#>R-6Q2ZO1S2a!wa5!~\$cfdQ2^f9Q!wOX!wH%!wA%!w-%g00^^S2d!~F'!#76:!#?@1!s2$20!yX7eO1S2f!s8/gQ1sO2S2hO2!x<&!#7U2!sU0iQ2h!~H$_8S2j!xk$h!s[$!x4$_f0!#4x2dO2S2k!#4x0lO4i241zpB0124f6Q2if0O6!sk&^Q2i!sl3cO2S2m!sl/O4Q!v7+2gQ1uO2S2n!u;9!u>%!ur$o!uC/pQ2nO3Q!u>&n!u>,a!u>5eO2S2q!tP1!u6&7Q2p!u6-`Q2pQ2lO4f>Q!#A$$i!#A$$dfcO3Q1Xg00_VS2rfeO1Q1X!|S'NQ1Pfj!#7o%s!w]$!#9{%XQ1ZQ1YQ2!s9$X!#Ak%2sg00`cS2tO2S2uQ1W!sD%!#;+&amS2vg00bMS2wQ1;fd!#?f$ffe!}_%!so%g!tU%h!s<$!t,+!s5$!sR'2!tQ,1c!s8%g00bmS2x!#CG+!sV0!tx%JQ2u!sX+!s$3!~/&l!~/%f`Q2Tf_f^f]f\f[!w;&iO2fZ!#7g'g00cGS2yff!tb%!s:&dSS2z!s:/Q1h!s51g!s5%!~^/!~[%!sG&2gO2S2{!~i'fLfKfJOOfb!~o:!s/5!s%+{O1S2|!yy,}!s/'~O!}?/30O2S31faQ2^fc!#36-f0Q2rfg!y05m!y0%32!y0732!y0/32Q!y'$33!y'1Q2vQ!xy%g!xy'h!xy1h!xy%h!xy1h!sR,!xy1!s8%!xt/!sQ0!td%JQ33!sS+!xt4!u\2n!u\&4!u\84!u\04!u\&5!u\;h!u\'i!u\1i!u\%i!u\1i!sR,!u\1i!u\4!sQ0!td%JQ35!sS+!{P8p!{P&d!{C&oO2fc!#:W&!s:&mO2f^Q2K!zW'yfj!{/-2z!s501h!s51g!s5%!|P%!#;5-Q2{!{X'!{J%OOffQ31feQ2^fg!z=3!wU-p!wU$!wR71Pfq!wr&6!w\06!w\&7!w\;k!w\'l!w\1l!w\%l!w\1l!sR,!w\1l!w\4!sQ0!td%JQ37!sS+!z85!uA+r!uA&8!uA08!uA&9!uA;l!uA'm!uA1m!uA%m!uA1m!sR,!uA1m!uA4!sQ0!td%JQ39!sS+!yu6t!yu&h!ya&sO2fgfffefdfc!s:&qO2!#5'&fr!ym,yfn!y|1n!y|1!s50g!s5%!#BN&!z+,Q2{!#6^0OOfjQ31fiQ2^fk!y|2!wA+t!wA$!w>/1Pfu!wV&:!wH&;!wH;o!wH'p!wH1p!wH%p!wH1p!sR,!wH1p!wH4!sQ03:!wH&;!sS+!ya4!u1'v!u1&<!u1&=!u1;p!u1'q!u11q!u1%q!u11q!sR,!u11q!u14!sQ03<!u1&=!sS+!yQ4x!yQ&l!y1&wO2fkfjfifhfg!s:&uO2ff!s2&v!yQ/r!yQ1r!yQ1!s50g!s5%!zQ%!#I%+f]Q2{!#4b0OOfnQ31fmQ2^fo!yQ3!w1'x!#4L$2tO2!w';s!w''t!w'1t!w'%t!w'1t!sR,!w'1t!w'4!sQ1Pfy!xe&>!w5%1PQ3>!th&!se&!yF1!tv2t!tv'u!tv1u!tv%u!tv1u!sR,!tv1u!tv4!sQ1Pfz!tv&?!tv,?!tv+u!tv/!y3&|!y3&p!xk&{O2fofnfmflfk!s:&yO2fj!s2&z!x|,yfv!y31v!y31!s50g!s5%!z3%!#4f&fbfaQ2{!#3q0OOfrQ31fqQ2^fs!#:\8!vv'v!vv'w!vv1x!vv%x!vv1!s<$f!s<-!vv'x!vv4!sQ1Pf}!vv&@!vv,@!vv+x!vv0!tS+y!tS%y!tS1!s<$f!s<-!tS'y!tS4!sQ1Pf~!tS&A!tS,A!tS+y!tS,!xI%p+01A!xL&t!wM%p+01@O2fsfrfqfpf!#Ll&}O2fn!s2&~!xO/z!xO1z!xO1!s50g!s5%!yO%!#3d&fffeQ2{!~o1OOfvQ31fuQ2^fw!~\6gf{!vY%{!vY1|!v-%|!vY4|!vY4!sQ1Pp+01B!v\&B!v\,B!v\+|!v\-!t>+}!sk%}!t>4}!t>4!sQ1!t>$C!t>&C!t>,C!t>+}!t>'!wr,E!wr&x!wr,DO2fwfvfuftfs!s=,BO2fr!s5,C!wx/~!wx1~!wx1!s50g!s5%!xx%!~Q'fjfiQ2{!}\1OOfzQ31fyQ2^f{!wx6h!yp%1Q1f!s0&!vP1!zJ$!vS3!s;&!sZ&A!vY-F!vY&D!vY,D!vY'!sR+O2!t25B!t27B!t2+B!t2-G!t2&E!t2,E!t2/!sR$!wf/I!wf&|!w@,HO2f{fzfyfxfw!s=,FO2fv!s5,G!wf-p!wv$!wi/!s83!vj%!s80g!s8+!xx%!}t'fnfmQ2{!}#1OOf~Q31f}Q2^p+01@!#Bx8!uZ$D!vM7E!vM+E!vM-J!vM&F!vM,F!vM/E!vM&1X!|N'Y!ue&F!sl%Z!s5,!#Sx,?O1S3GO1S3HO1S3I!}7/Y!v<&!sg&J!s5,Q1s!wb1M!wb%p+01A!w?,LO2!ux$f~f}f|f{!s@,JO2S3Jfz!s8,KO2S3K!wn0G!wn4G!wn4G!wn4!s8$!y$%!}p'frfqQ2{!|u1OOp+01CQ31p+01B!wt&D!wt0]!vj3H!vj1HO1Q!vR9I!vR1I!vR+g00e`!uy$!#w_%fjS3L!u2&JO1O1g00h3!v1$fRO2Q3L!ua&K!sC&iDp+01LfS!sC&!xm$L!sC&jP!wX&J!s?&MO!uV$LfhO5!ts,!sB+!yd+!s8+!#=s'!s}%2!sJ%W!u2&k[p+01N!sR%!ul/O!s>/S3!sC$ZQ3M!v>&g00m3S3N!tl&U!yC&I!xo,TO2S3!sl$Hp+01Gp+01Fp+01Ep!w^$!sO+RO2S3!#80&!s;'SO2S3Q!yU0OO1O2S3R!yX0!s;&S!y[0!s;&T!y^0!s;&Up+01Bp+01Ap!{2/fzfyQ2{!y}1!yj%K!yj&J!yj&L!yj'g00n@S3VQ1H!#pi&E!#ds/!s56E!#^K6!#hf-!#^8%S3W!#^?-X!#^N-!s$7S3Yg00ncS3ZQ1HQ3YO2O3S3[g00oVS3\g010BS3]Q3VQ1GQ1KQ2WO1S3^Q3Z!s7&!t3$2O3!sI,1MO1S3_!sI-W!sI-5!sF&`!#ge/2P!t]%aO1S3bO1S3cQ3ZQ3`Q3c!tb%dO4S3e!s[$8O1S3fQ2Ig0114S3gQ1AQ!s+@g011a!#r$$3hg012NS3iQ1AfrO2Q3hO4Q!s5$!xT$O2S3j!s;2DO2S3k!sx'h!s?%fy!sc&S3l!sS/HO2S3m!tS1!sY'}!sY+n!s8%Q3!~=$!sL1v!sL+oO4!t%/IO2S3p!u\7h!sK,@!sd+q!s;,CO2S3r!t73x!sQ+s!t5/FO2S3t!u89{!sY+u!u8'T!u85t!sL+vO4!u:$2^!wi=!u3-A!s_+w!t,'P!t,4Q2!tT,x!u//GO2S3y!u/9|!sY+z!t$'S!u/5u!sL+{!wA,Q3OO2S3|!u2>f~!s_+}!s['QO2S3~!sO3w!sO'40!u1/EO2S41!t&9z!sY+2!t&'U!u15s!sL+3!w:%O4p+01Kg0130S44!{n%3PS45g013nS46Q1@Q3UQ3TO3O1S47!#5R&!#|Z1!#uI-}O1S48O1S49O1S4:O1S4;O1S4<!#3['4=O2S4>!ss4!#s+'~O1S4?O1S4@!s[,AO2S4Bn010!s#$20000S4C!#6B7O7Q2dQ1BQ1IO1S4D!ux$IQ3[O2S4EO2Q2:Q4Dg014[S4FQ1]Q31O2Q4EO3dQ2dQ44g015]S4GO2S4H!sU$4g016=S4!sm$1Q4G!sR&1BQ1wg017=S4J!$23$4KO1S4LQ3iQ4KQ1yQ!s?$Q3eQ3fO4O2S4M!tR&Lg017iS4N!s{&MO3dg018ZS4O!wV%9dS4PQ10Q2I!|/=!s+$43Q3r!#4G$41Q42O4Q!~j,!z3'!#;B-PO!#D<$40!#3L0JO2S4Q!t01wQ3kQ!#4v$!|N+z!sz0!#;l$!sz$S4RO2Q!|0%!~9E!#6K$S4SQ3~Q!}f%!#5t'n!u,1z!u,/!#5S-!#=z+UO2O2S4T!t51qQ3|Q!#4s$!#4f'u!u51g!u5-!|L$v!|4/Lf0!|;$!z$&M!#D0,2i251ypB0125Q!|U$Q47g01:lS4V!|P$1g01;QS4WQ3`!s7$dO3O3Q!sD'!tP&3fO2S4XO3!{J-101Q4Cg01<<S4YQ47Q30Q4=Q4AQ3fQ3`Q!zB&1Q4=O2!s1'AO2O9O4Q47Q44!{6%f0O2S4Z!{0%Q45Q!~;%4UQ4RO3O1f0O3!sS$!sF1!v:/R!v:%[!x^0!s;&\!sj+!#Id'Y!zpE3o!wU$h!xa&n!zC/LO2S4]!sO&4S!z}6S!z}'2!z}1MO2S4^!z':k!z'&_!{-$zO4Q!{P,q!{66!t3$S4`O2!yU$!{6F41!t1&a!zY3V!zY%bQ!#:30KO2S4c!sg'w!{X6!u`'3l!{X7X!sB%!ue8!~n%S4d!s[3!$D}$4eQ3u!#3-=!xg%S!#3-/!{x'O!{R%f1Q4>Q!#7?2p+01N!|:&P!#MD-i262B!$0/$6f1!z,?QO!#O,2!s8$!#:$$fg01=JS4gO3g01=jS4h!z8,X!z8F{!wn'!xv,!wI;!z'$R!wI1!zX+!s+%4d!{/$!vi94\!vZ-!yS94_Q4T!y,%!zM;!xx%!tU+!zJ$Q4e!sm1SQ4b!#8H%!#6A34[!#62'!x1'NQ4>p!#4|$!wp$O!wp/g01>IS4iQ11g01>eS4jQ1@!sm$S4kQ1!x',g01?OS4lf0Q!sJ&`O2S4mO2O1S4nQ4gO3!$0u%0!#3R+g01?lS4o!s80A?S4p!s8,f7!ze%qO6!yA-l!sG,!t?'\O2!t<%r!t<$Q!u,$Q4m!tu/!s_,TO1f0!sV%s!tl2!~S'Q4o!s3/p!s3,!tb't!tb8SO1!#3@-O1S4uQ!ze&BFS4v!t]9!sZ&T!#3t$wO1S4x!u@%!sU&!sR'U!sR+U!sR%yQ4G!$:@&!sS'w!s:$S4z!t;-yO1S4{!ud&1000g01BaS4|Q4w!v,$4Q4zQ!$Df%X!tE+f!vH$S4}!sy$Q1Jf1f!uu$~!sl%S50Q1Jf0f1!#@`%!s[$2f1O2S5!#A\$S52!sR'3Q52Q1Jf2f3O2!tU+CB!t4&54f1n20!#3P&12!s-%0!#<J$i271x!s1$7S55!ty&5!#3R$!$@|$7S56!yy+V!vH+VO1f1O3S57!#d5+!sD$!sN'O2g01CbS58!#W{+VO2S59O1S5:!#Wd&vQ59!w;$5;g01DGS5<Q1UQ!sQ%=!#`B&UO2S5>!#Y9&V!#X1$1YQ1W!ui'!v+'?!sK'!sY$@g01DoS5Ag01EKS5B!t&%f1!z]$000i282Ha!uw$8S5CQ5@Q5A!si'!t'/!sF$Dg01EoS5E!#aQ%_!#aQ$5F!$>j$5G!s`&5!#ab&Y!s?&H!ue'N!s`&!$QB$!#]0%!u81Ip-0!yJ'qg01F`S5JO1Q13Q5J!~/$GLS5K!wo$K!#3O$GjS5LQ11O1f2!s;+HHS5MQ11!yM%Nf2Q!sJ&O4O4!sN'Q!s^2Q!sY%2O2S5O!sY1S5PO4S5Qg01HfS5R!s?$g01IDS5Sg01IhS5T!s;'JSS5Ug01K2S5VQ5Vg01KRS5Wg01L2S5XQ!sQ&Q5UQ!sG$Q!sB%VS5Y!u5%MAS5ZQ11Q2PO2S5[g01MdS5\Q!s<%1QO2S5]O4g01NKS5^O7Q2]Q5VO1Q5S!t,7Q!tD9Q!t?$Q5]g01NkS5_Q5[O4Q5^O7S5`!sz'g01ORS5a!sh7f4O6S5bO8O8g01P6!sJ,WO2S5cg01PXf0f2!#Dd$Q4gO2S5d!#Lo'QJf0f2O2Q4g!#Kp$R6!uX$Yf1O3O4S5ei294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!{=$<i2=4__x2!s4$=i2>4__p!sB%>!z%-J!#36&fQ1Z!#4?%5gf4!$HX3<!s+$=!s+$>f0g01RUS5h!~b&\!~b+\O1f5frO5i2?7__arith!tn$?i2@7__sat32!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C4cstr!s4$C!s+$6i2D1H!s1$D!s7%!s+/O!uf%!#9E'f!#6j$!#:b%!#<Y-n!#8;%!#<:2Q!#;h-r!se0!#;I-s!se2!#:~+!#:k,u!se&!#:H'x!s7%!s4&y!#99,!#9f,gO3S5i!s7'{!#:3,g01S2S5j!#9^+5iQ!#9^2}!#;3$1Z!#91&k!#3i&l!xQ%0!#9U'51!t<&m!sI'nQ5mQ1Zf3f2!#9L,ST!y<'o!#9L8i2E1m!v'$Ei2F1n!s1$FS5p!tl&5l!yN$E!s+$FS5qQ57Q1Z!#9U6O2g01T4S5r!s7$!sI&WO1Q5:Q5;Q5=Q5?Q5CQ5DQ5GQ!#66+qQ!#6--Q5NQ!#4[%!~w:g01UBS5s!#3;Sg01UfS5t!}d%O2S5uQ!#4O+7O2S5v!#3Q'wQ!#3D93O6S5xO7S5y!#4p+wO8Q5cQ5e!~Q%!~E%!~<%!~4%!}v%S5z!ul'!#l~%!wd%{!x_%|!s:&!s3$}!}z4>S5~!#un%!}h'!$35%!}w+AO!}H%?!}_%!}T%!}I%!}A%!wS;!zL'!s%+mQ5Jg01VIS60g01W5S61!vb%W^S62!s1%XGS63Q!s%'g01XfS6!$df$65O1S66O1S67O2S68Q!sf'YES69!s1&n!s-%ZOS6:!$^'%S6;Q!t-$Q66O2S6<O3!sa%!s<'5O2S6=!s4'4O2S6>O3S6?O3O3g01ZmS6@O2!yo'O3!yq,!#<t+!#<=15!#<7%!t&$A!#<^$!#<9&f!sY2!sO$!tE$Bf5!sM,S6Cf3!#<o/6D!{0B!#;%A!zV%{O2S6E!zg-~O2S6F!zg'6G!#<6`!sz%6!wC+Hg01[YS6IQ!t2-J!t2avQ5_Q6E!su&!sra!}t%OO2S6K!v3-E!u7+L!u++M!t8,!tmFH!s^+NO8!s$%!~1F=i2G4__x!#9H$Gi2H4__x!$YH$Hi2I4__x5!s4$!|q5Jf4f3!#7z$11f2f4!#8L&!$Ii%1O!zN%OQ1Zf4f5!#EP0!#>#?G!s+$H!s+$I!#;,'\!$%g'\!#{3$a!#zb/[!$9Z$!#3S'KfSfrf~O9!#3Y@O4g01\@S6PQ1;!s%$!$>T$Cg01\ZS6Q!t,&Wg01]8S6R!t1&!#vx$3Q3iQ1;f0O2S6S!#<R$!~r$]XS6T!s^$!sV-2Q4jQ1:!sT%UO3O2i2J1b!w#$JO2Q!tR4Q!tM+XQ!tH+!$hl$3Q!t>,Q!t9%X!sG-2Q!t/%!t&%!#YP+_!#YPEzQ4]!#YP%!#]x&NO2S6VQ4_!s;/RO2S6W!sb1hQ3m!#]H$6X!#Y{5Y!#XL&wO!#a$/SO2S6Y!t[7hQ4Q!sw&ZQ4^Q4d!s^/PO2S6[!tQ4!#bq$S6\!#^J0h!tQ0}O!#aCGc!sr&]!#_g2\!sm%!#a@/QO2S6^!t^4y!sj&_!#[W5!t^+qO!#aQ5^!#aQ=p!s|&`!s[3]!#`{$S!th/OO2S6a!sd&!#c`0!yM/O2Q3n!#\P-UQ4Bp+01T!#\P%V!$4V2!zl7Z!zl,[!zl;Z!sG-!zl'!sq6[!sq,\!}%01O2S6b!s{2[!sQ-!||'!sO$c!#iO-c!{kFwQ6[!{k%6WQ6X!vi/VO2S6d!y?4!|B%S6e!{^6]!vz&4a!{^1WO2S6f!xN96V!sw&gQ6^Q6!}10TO2S6h!sR&6Z!{M6!t@+d!{MH6a!t;&i!yc3`!{M6UO2S6j!tM']!{<6!tM+_!{<7b!{<=4^!tW&k!s[3!$WF$6\O4Q!#31'!{b1!xk&!tJ+S!{//Y!{/&X!{/&Z!$Ky5!z6-]!z6,^!z603O2S6l!z62^!sQ&_!z6-4O2S6mO3g01^bS6nQ!#a<-`!#KC'`!#>7$oQ4g!#<I&XQ5lQ5nQ5k!#Mt&l!#M1$S6p!#N{-5of0!#_T;E!#L|%6q!s}&5n!#L|/6r!#Q6'a!t[+aO1Q!#_&-`O2S6sO1!#_#+6s!uY$!#HQ/!#]8&!$pp$S6t!$c1%!sZ$6tO2Q!#]&4k!sR&u!#],5!u~'!#Mr2!#F@$Of1!#F6-v!#E}B6N!#B$'6N!#AMHS6!%1V%Q1Z!#dH%5g!#@;4S6x!#@+'f!#?c'fO1f|!#L8B!sF&DO!#wW'gQ6o!#UK$!s4%!#wq$11Q44Q11f0!z$&a!t4&b!wM$1Y!#ql0!z9&7O2S6y!#V#%Jf1!z6,!xY0O2S6zf0O!#Wl$D!t>&!$=:$`!{5%!{3'5O2S6{O3S6|eQ6|Q!{5%6z!u-$qQ!yc-b!t0+b!yc2!x^$}!yc0}!yc=!$w&%6~!yc0~!yc8!%0G%70!yc76wQ!wn-g!wn+gO1f}!wnXz!wn@1P!t/&cO1!%&p'2S71!s=,!w{271!wq'!$|<+!vk-!%/o+!x6,!w+0O2!x35=!x\+P!xi/!sr+3S72eQ72!#\T%!xc%b!wm&!tR$!%6v+!sz';Q2<!vX$!t,&g!uO%3p!{\$2S74!%6n2p+01!$v1%75Q2@!sg&h!sg&hO1!$Ir$gO2S76!%6u/p+01i!#I_$hO4Q!%6q/p+020!%6t$77!$~b1p+01oO2S78O!%$}-79!%6w<p+021!tt&:!%6z'7:!%6z<7:!%6z'7:!%6z;!s~&!tu$;!s6+!%7'27!v1$j!%7-+p+01kf9!#@@,24!%0?-!%+J2!$7&/!s%2MO1S7=O1S7>!$6G&O1S7?O1S7@O1S7A!s=,O2S7B!vc+23O2S7C!wd$!xO$p+01ep+01dp+01c!sO,!s_$!%7E&2MQ2Nf;Q!%7j2Q78!u4'!u~$3!v6&EO2S7F!ss,0O2S7GQ7D!%7p$p+01_p+01^p+0!v9%\p+01[p+01Zp!$,|${p+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01R!$HB$jQ2!se$iQ2^f:!#>@-!#QS=!#Qe6!s+%!%2@$2!s+$!#el&rQ6yf1O6!|O?f!{f&f!{f'eO2S7H!|L170Q2@Q!|l-I!|-4h!|-%g!|-61o!w#&J!|-6nO2S7K!|-1L!|-A0!|-&M!|-,M!|->M!|-,M!|-:7!~$,!{y4N!wk$!{y1j!{y13!{y&!zq/2O2S7!xW$!zl3p+01bQ7G!zd/!#:y%BO2!zl4S7PQ7K!zo02!vn&QO2S7RQ78Q7G!zb,!z]=p!#EJ$!zb$!z]=p+01Q!zb%i!zb&h!zbv!#8</!v3%!#8<1!zh%74!v++!%>J+75Q!#7J,4!#7J5!%>F+77Q!#6p&!#56&7!#5608!#56I!#59&!#4b$S!#4],1O2S7TQ!#4R>!#4E1:!xW6U!x9$FQ7GQ7DQ7U!#3|x!vI%!%?>o!#3v'!{,%8O2S7Vf2!#4$-!x;&H!x;70Q!#3W,4!#3W5!x;-JQ!~}'!}P'!x;0j!x;1!}P+TQ!}CB!|t%!|\'Q7P!|]y!uQ%!wCp!|W'=p+01dO1Q!#Ah@if4!#87$hO2!#AZ6o!#6\%W!#AZ+jf5!sY%i!#6;$!#8G/k!wn%j!#8G07Q!#8:+7!%Q-07X!#8,@3!tO&Y!%Bb$7ZQ1PQ7Y!#80=Y!#80+Y!#80:E!t++!#803!xA$l!#800m!#8006!#8055O2S7!#=Y$!vm$p!~Y1Q7C!#805E!#807]!~|,!tt%5!%Pe&7^Q7OQ7C!#8,+ap!#M%'p!z]6!zN&!z`-p!z]6!zN%l!#8,%k!#?i|!#Ik,d!#Ik-!~{1!zd5h!s^,h!#L&0_!#Hu,`!{#7!%>0%7a!{#,i!st,i!st1b!{r+S7c!{B4j!{B%i!{B2;!{B-G!{B1d!{BA2!tj&e!#@I+e!{?>e!{?,e!{?;Q!t%+!{?4!zG$k!{?1l!{?15!{?64O2S7!wA%p!#:m5Q7O!{?6D!{?8h!#@v+!tt%4!{?+iQ7DQ7O!{?,!{:=p!#^b$!{?$!{:=p+01S!{?%k!{?&j!#@F}=p+01e!#6m1!#6j33!#6j,!#;?4!#6b/4!#6b44!#6b5!#;R,QQ!#6J&!#4r&!#;R/m!#;R06!#;R,!#4e@!#4>$!#4%&Q7]!#4&x!uQ%!#?ov!#3|,e!#3|/3!#?y5`!w`7aQ!~m-4!~m6!wM-;Q!~U'!}$'!wM0l!wM15!wM-!|sA!|L%!|7'Q7h!|8y!uQ%!#?yp!$v5'l!#lX<!#mG/!u#$O2S7!$o42[O2S7!$o4,6!#k[%7!$o,/_O2S7!$o,36!$`\%7n!#on5f!#8O$oO2Q6g!#oq0`O2S7!$nx96f!sz&!$nn,ZO2S7!$nn,!#qe%S7!$ng/]O2S7!$ng36Y!sR&u!#pH5!tr&vO2Q6e!#mV$S7w!$n]JXO!$k&%7x!#o#2i!#pX5^O2S7!$nN36h!sj&z!#pi5!tn&{O2Q6k!tl%|!t93kO2S7}O2S7~!vp:d!t0%80!sa3jO2O2S81Q6i!tw/\O2S82!sm4W!sm&3!vg1g!tw,84O2Q6]O4S85!#qD+b!#qD%a!#qD%!%Y4'Q!${>;!#Ou-!s+/E!s>1!s%%`!#^+,86!#PC/!s9$7!s958Q!${&$88O2O3S89g01_>S8:g01_jS8;Q4g!$zb,QO1S8<!$zb+8!#e-&8=!sL'U!sD-6!sD%!${$&{O1S8>Q1aQ3ZQ!s/$!sb%?O5S8@Q3f!#zA+!z:/7|Q!x@2!x/1!#62%!w@&AO2!x4%82Q!wC1!#Sn2EQ!$pw+O2S8!wb9O7S8CQ2dQ!$p^'89O2S8DO2S8EQ2:Q4DQ!$p\$4BO2Q8DO3dQ!$pL&Q4!sV$!$pG%S8F!sp$!$p23!ut$O4O2S8G!$p2&Q4N!sa%8!sa%Hg01`VS8IQ1]!tk'!tx%!$jp$7}Q4W!vu$@Q8?O3S8JO3S8KQ!$=F,Q67O1S8LO1S8MO1S8NO1S8OQ1<g01agS8PQ1@g01bPS8Q!s1&nS8Rf0O1O4i2K2bspB012KS8SQ8AQ1AQ4P!$rh$cnS8TQ1!v6$UQ1yQ!s4$g01dWS8Vg01e@S8W!y1$AQ8=f0!#3a<!s+$6]Q7!$r7%82Q83O4Q!#6%'!xo2!#6f$!#k`$8X!xo&!~#/aO2S8!$0907xQ7kQ7lO4Q!#4:'7!$r:6!s}&Z!#4%'O4S8[!#5qA!#9T%S8\Q81!#5U$!#9+'7!$r=6!t4&]!#8s'S8^!#4T2lO2S8_O2S8`!uA1qQ7~Q7sO4Q!#8E'7!$rF6!t3&a!#84%S8b!#~k%5!y_/4BQ4XO3!|C%2^!sC%dO4!$5o%7!x`$0Q8CO2S8cg01f0S8d!#<u%cQ6u!#K{+8AO1S8e!#ed1!$:0%!}g$O1!sT-4!s4/!sQ$g01gAS8!sV97v!sV7hOS8g!sV8!sH'iZS8h!sH4g01jiS8i!sM+knS8j!so5!sH-m=S8k!t9@nJS8l!sH@oZS8m!sH?20hS8n!sH@25S8o!sH@3AS8p!sH@4QS8q!ud?25_S8r!sH@71S8s!t4@8@S8t!sH@9MS8u!t4@:[S8v!sH@;iS8w!t4@=;S8x!sH@>LS8y!sH@?_S8z!sH@@mS8{!sH@B8S8|!sH@CES8}!sH4g02DQS8~!#8'0!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:8O!#J[39!&0v5!s$qS9!sKF!s$~!s$~!s$~!s$pS92!sKE!s$~!s$~!s$KS93g02EVS94g02FaS95!#<~&1O2!#?d+7o!#?r-7{!s4,~Q91g02GjS96!#=a'!&6M,!s$^Q64Q8AQ8Kp+01C!%B8&nO1Q3i!tJ$eO2O2g02I9S97Q8KQ6uQ1PQ6uQ2vQ64O1!sD$JHS98Q1AQ8!$+/+!%,<%7}O!#mc$O!%3^&6u!sZ%fS99Q7}Q8>Q8?O3g02L1S9:p!$F$'O6g02MCS9;!s:'Q1aQ6!&:^'aO2S9<O5O5O:g02NKS9=Q8cO1O;Q2jQ1Ag02OTS9>!uY$4O2S9?Q!#d~%Af0!tx,!#UX$!$@5/O2O2S9@!$>c&S9A!sy%!s[3f!%/u'!t/%B!s_%CQ!sW?!#[2,O2S9D!sS$dQ1AQ9DO2Q9Cg02P[S9E!sP,!#WL-O6!w'38AO2Q!tJ'FQ9:!t;-!s=$6!uk%Q9FQ9DO3e!s5'?!s5%g02QoS9Gg02RWS9H!vO&3S9Ig02SCS9J!vb'!sq,IQ9DQ1AeO!#du,!#Q[&!#R@-8^Q!#Q$4!#Yw4!#Pl$9KO2!#QB'!#Po&p+01cQ!#YX$b!#YX%d!#^<A!#]|4!#^&,!&E_2S9L!}m5M!#]s%9MO2O3S9Ng02TLS9OQ9H!#]E%!#]c-!si$!%Yj+!sA/2Z!sA0!%ZH'3^O2O3O4S9P!#]U/!v\J9@!vJ&S9Q!vM/S9Rp!$>m+Q!$29/EQ4?O1S9!$23+2S9T!vw8!%O6$!#]N'9NO2S9UO2S9V!#]N/8BO2Q9U!#]N29N!#]N'9W!#]N8!um$O!|F$X!#]N-!sa$9X!sa$Yg02U8S9Z!yF$!#[v$!%NVE6eQ7!%EM$Q7tQ7uO4Q!#Z`'!z=2!#[E$h!v%%[!vq&!#[E-bO2S9\!t,08\!#\D+!#Z79!#[E$!s}&!#Z7+O4S9^!#[EB!#]O%7!%NY%!#]O;z!t1-_!#]O'S9!$b}3m!~y%a!y_1!#k5%f0O2S9b!#]dAg!t:-c!#]d,!}U%dQ!y\%c!y\&e!#qY,2i2L1tpB012LQ9GQ9HQ9KQ8aO3Q9@f0O5!#3F-!zz'!zS:!~L=6!~X1!#i}4EQ2PO1S9dO1S9e!~H/f!s/'g!~d5h!~d'h!~d%ig02VBS9j!~d,!%eP-!si$!~I61KQ!tB$!sj$kQ3VQ8!&UR'!#iF&!$P7,9lO4S9m!~tH!~[%!w{&!#`F1P!#:p+!t--2S9n!#qa,O4S9op!#387EQ!#300pp!#30FiO2S9q!%[8&!#3,%9TO2Q9q!#3,3i!%Zv-!#3&5m!#3&'r!#3&/iO1Q9rO3dQ!~z;!|v/9`Q!{d:!#=72h!#=7'!&HF'!|$$S9s!|'09b!{i5p!{i<!{d08a!#k2+9lO3S9tO3S9uQ9nQ!#A~$9u!#=y3a!$-20Q9ng02VnS9vQ8aQ8>!sp$Q9:!x`86!|s2!x]&!x>:Q!%oo>6!|y7E!sG@^!|['w!|h/x!|{3!s$3S9y!}3'y!{|%zg02X8S9{Q8;!#s85!sy$!}3:w!sA,!|z&!ts2=!tA%!&Q9%S9}O1S9~!}R&9~!tO$:0O4S:1!}M&!|C;!s%148O1S:2O1S:3O1S:4O1S:5!u\+2S:6!wK'g02XdS:7!wS$g02YhS:8Q1PQ70Q2vQ90O1S:9O2S::O1g02ZgS:;Q9!$79$:<!#sz,:=!}H1zO2S:>!}H3pO2Q:>!}H4z!}HA!uv$!}H$:?!}H0zO1Q:?O3dg02[gS:@!#sq1d!#m8%8_!{e,:0O3S:AO3S:BQ8Og02]9S:CQ8O!{^&9n!{T$:<Q1DQ4PQ!#r{,Q8V!~HB!}i2!~N/7_O2S:D!#:g5!ts%9p!#o,'cQ2^O5f0!#o&3:=O2S:Eg02^6S:F!|m&dQ7!&^C,9K!#em3!#o#%!#8x$!sC-8aO1S:G!sT38!sT:Z!t#58g!sQ8!sC&h!sC5!#il&Q!#ni$!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6~Q93Q94Q!#X#$g!#5,$!u^,8X!ul/8]!s_01Q!#Wz$!sy$!#WzhS:HQ90Q:GQ:BQ9!yz$D!#X$4:GO2O2Q2dg02_HS:IQ8OO2S:JQ97Q:B!$H2%lQ9~O2S:KQ::!#=1%:!$Dp%!#=1,_O2!#8p$!#X1&:KO2Q99Q8_Q8>Q:0O3Q!#X#$!sv%O6Q!#Wz$lQ9~Q1aQ90!#Wz%!t<%LO5O5O<Q9=Q:EO1O;g02_gS:M!#3h-:H!uP$!&2Z-70O!&2S&70Q2vg02a3S:NQ:H!w['!&2L%2b<S:O!su&eQ!#9\%5Q:9O2O1S:PQ1oQ:DO1S:Qp+01Cg02cNS:Rg02cjS:S!sa+75!y:3!#A}'!yW7!#5Q$!sC49cO1S:T!z,4!sT:]!zX6g!tD>8h!sC5!#5Q1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#5Q0h!#5Q29[!ul/9_!s_0!#5Q&!sy$!#5QjUQ90Q:Tg02e9S:VQ:Q!#BZ$E!#5X5TO2S:W!%D>%!sA%g02f=S:XQ!so$O2Q:WO3eQ2dQ:IQ:VQ:T!uv$:O7!'#r$Q!#F'$eQ:Pg02gCS:Y!tA$O3O2g02hHS:Z!#31%fQ7a!vr3!$iE'!w77!#31$!sC;g!sC-S:[!wt4!sc@h!sC>8g!sC?!s`6!#3O1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3O0i!#3O2!s`%2y!u{>2z!s}9!#3m&!s@$!#3mj\Q90Q:[!uK,7bO!}?$!~I$F!#3s5[O2S:^!#3s/Q:XQ!sp$O2Q:^!#3n0!%E9$:RO;!$V~$!#3o%f!#@9&a!#@9%Q:YQ:]O1O3Q7ag02iTS:_!s|%Q:]O3O4g02j[S:`Q7WQ2vQ!$$KU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%093O1!s$~!s$~!s$~!s$~!s$5S:!#z4'S:bO1!s$~!s$NS:cO1S:dQ:9!%`J'Q:Y!#8H+!#mz'jO!#mz/!se$2!%~x$dO6!&$}&PQ7W!#7b$2g02kiS:eQ7MQ!t/Gk!t/9S:ff3!t2,P!t2$M!t2$Q:f!#RS%Q6!'?L$!%=w&PQ1!#99$S:gO!%>S&!s6%hg02m7S:i!sQ&!sN$!#9?$mZS:jQ!$jn$:h!st+!#gD$!#;2%!$tb,2i!#h72!'A=/:k!#dt$lQ1B!'S_$:mQ2jQ:IQ8OQ:I!&ge,P!$s]+aO2S:n!tz&oQ2vf0O1O2Q2i!#US$:kQ:oO2S:p!#c4%Fg02n\S:q!v=-Y!sf&r!w9Bn!w91S:s!w<,tO2S:!'A4&!#Vs$ZQ:!'#9&S:vg02oCS:!%NV'JQ11f!%RH$!&23$1Q11g02ohQ5fO!&#X$!%i1$7S:xQ:u!t|,!s_/uO1S:yO2S:z!s>/:tO1S:{O2g030FS:|!tE'!s%/P!sp0!s19P!x+'d!tm$30l!tx'31OQ1P!%{$$!#g3'!%Tc&:}Q:rQ:zQ!tH_:}Q7YQ7Y!#[U%7YO2Q:9Q:yg0323S:~Q:!%lE,2vQ2v!ss::I!sj&!y7'!vw&;0Q90Q1u!sD&1uO2O<S;1OBQ:tQ:{!s>&:{!%m>&!s=%O3eOBQ1WQ1W!s`'!#PH&1!s=%O3eS;2O<f2O4Q:vQ!z-&Y!zL$!~\,:n!tB%2S;3Q!y2=:x!sV$!v#'1YO2S;4Q:o!sj&:yO2!w0c:nQ:n!uf'n!w0'Q;1OBO<f4O4Q;3!u=$!&jz'!%-2&aO2S;5O2S;!#3z&;5Q:dO2S;!'<l$S;!':o%!sG/!#s{26Q1RO1S;9!~r-;:!#`4'S;;g032XS;<Q;6Q;8!ss1!uD,;:O1S;=O2S;>!sb$g033AS;?!s]$6Q2dp-0Q;6!wv$!s1%Q;6O3eO!wHB;7Q;>!w+c;5Q;5!w+&;5O2Q:dQ;=Q!{1N;0Q:cQ;:!sk':!zq%@!zO+;2O<O6f8O4Q;;!%Wf-20O2S;AO!%Wf,;!&{T$!sK'!#5M722!#5M1;B!wc%CO2S;D!su0DO1S;E!%X`92:!yB&F!%X`-;FO2S;G!%Xc42<!sU&H!%Xc5!&-<Z!%z&@!%zr%!&,]';I!&:0+33gS;J!sc9x!%{|F:kO2S;KQ5\g034KS;L!x-$!s+$5v!%|I&!uh$MO3S;N!s9'uO2S;OO3S;P!tg&O7!&-oI;Q!vG'JQ1Of!xo$RQ2xf!#;c&1PQ1Pf!tF'S!#4<%!&Bh/!&-|&;Tf!';;+Q;H!%4;%s!#<\%!wx$p+01Z!%]%<i2M5cstr0!s5$M!%]8$i2N3HB!s9%Ni2O4dHa!s4%Oi2P4dHl!s4%P!#>@+!#=@$8OO1S;U!#>+1rO2S;VO2e!{9';Q:sO1!~f$4nS;W!s5%6!st&:u!sd%;VO2S;XeQ:jQ;XO1S;YeQ;Yg0365S;ZQ:o!#>[Ao!#Bn9;[p+024g037AS;!%ww$!#A[$!s1&!$%a5jO1S;]O1S;^!#5b+_O2Q2]!yz%!s-':lO5S;`f4f3g038DS;a!#:F&o!#A['9~O2S;b!'9n$!#:B%PQ:oQ;[O2S;c!sO+;_O2O3S;dQ1XQ5A!s+&!vF%;c!vF%:pO2S;eO2S;fO2S;gO2f2Q;aQ;dQ;gQ98!t,,!~C%PQ;b!&Hf$;h!#C>+PQ9!%dF$S;iO2S;jg038_S;kQ!#6S,f!%d=$!{2$LS;l!u&$bf2O6!#F?%;jQ;hQ!#Er$4!sx&3O4O6Q;aQ5AQ;fQ:R!s2'eQ:Rf!&[F'g039<S;m!sa%:oQ;cQ;`O4eO7g03:>S;n!vA%!v9&`!sY$;DS;o!$2W'!#;0%9O2S;p!#6:80!y+5S;q!#<#$;`Q2pQ7Xf0f{Q5d!#Z{1mQ:8Q;pO1Q;qO3!sP%O4Q!tM+nQ!#G-'6!}u$!tW&r!tW91!tW7s!sd%;`!'cr/7CO!%@+-;tf1f~!to5n!to$rO1Q;sO3Q2iQ;t!vC$<SS;u!tt&o!tt,7!#3k%v!tw&wQ;C!s>%;`!sI,lO2S;x!#a\1!tu$!#`X$!te,yf2p+01H!#JC:p+028!sw&zQ;U!zK%!s>+!tZ${!tZ&|!#I+';|!#Jc+;z!#5a$012F!#CH&PQ;wQ;EO2S;}!#Id-1PQ;v!#5i$;E!#Il&;~!#?9A}!sa,:yO2S<0!#>%/EO1S<1!#Cbd;wQ<0!skdvQ;v!#?\&v!#DO/Q;EQ<!#JB%Q!u#$!#3m$!s=$!#GS-;2O<f6O4Q;~!#G9+!wD+Y!v%${!#;8$<2O2S<!#G<G;4Q;|!sb&!ve%4!ucd{Q;!#It&;{!uc0S<5O<f8O4Q<!#G769!yq%<6O2S<!#O@$PQ<6!#G7$<8!y/%<9!#G7$!sG/!#Fk-<:Q;<Q<7Q<9!sJ1=O2S<!'W,%;?!sH$7!#FQ%<7!#FQ'!s=$!#FQE<8Q<;!vIc<6Q<6!xj'!ul$<!#FT%!#Ek4<O4Q<:!#Ek/4O2S<=!#Dt-<=!#EkE6!#4~5<>O2S<?!sr0?!sr%!#Ee6!%4c$S<@!#Ee-<@!%wG62@!sR&A!%~+:!#E_<!#Dc:!#D`>!#DJ8lO2O3S<B!s6'sO2S<CO3S<DQ5\Q!#DM'!t&HPQ!sa%EQ5\Q<B!#E0'!#E-@S<FQ11!#6e-f!%tv%<G!t_&H!s>,!vQ$I!~-&J!#6&'<J!sQ&KQ<G!vl&!t&$!&zA$2@O1!#Dp:!#Dg-!#D`$!#DX$!#DP2;x!#8@$;w!#8$+w!s9&xO2!#DM/;!'H=$;W!s0%6!sl02vQ:NQ;y!#CV$!sv+;}!sn'!#;\1oQ:8Q;wO1Q;CO3!tV$yO4g03=`S<!$3y%20Q;|!{=93!#N&1<N!{@%O!#:T$;`!#~d$23O1p+022f3p!&o\$!#;J7!sQ$4!'@:023O!'@:%!#4E$9O2S<P!wb,P!#;F+!sf+!#;M7|!#G7+<OO2O1S<QO2S<R!#;]-<2Q<Q!#;U&<S!#4=AR!sY$4!s@/<QO1S<T!#;Je|Q<4Q<5Q<QQ<T!#4^&T!#:J'!s=$!#:J37O4Q<S!#:J+!vH+Y!v^&!{B%UO2S<V!#:JI<P!wB'yO2S<W!#7#h<<!#:B/XO<f9O4Q<V!#:B%;G!x#'F!#:&%!&k:$S<Z!#:&$!sG/!#:&/[Q;<Q;GQ<Z!sJ1=O2S<\!#:&';GQ;G!#YU&G!#YU+GQ;G!#:&FYQ<\!xSdFQ;F!#=M&FO2S<]!#:&;=O4Q<[!#:&/5O2S<^!#96/^!#:&E7!#:&6_O2S<`!sr0`!#:&<?!#6'%a!#:&/a!#:&7A!sR&b!#Xf=!s%+mQ5JQ60!&Yz&<Q6?O3S<cQ!&Y[0S<d!&Y^=6Bf4!&YH,!&YT1MQ11f3O2O4S<e!#Yv`HQ6I!&Uj&9O2S<f!#Z%&<g!&Vw_!#<9'<fO3Q5\Q!&Vg+<h!t$C!&W1,!#=c\5vQ6HO3S<iQ5\!#=w/6LQ;MO3S<jQ;OO3!#=['!&cG86O6S<kO7!&X2L!s+$G!s+$H!s+$>S<l!y?32:Q11f1f3O3S<m!~D%f1f4O2f3O2S<n!s9$Of4O2S<o!#9Z'f3!s8%p!{t$Pf!#g5%<q!#\8%f7O!&XE8!&X?<>S<r!#\X-<b!#\X,!#:1$<!#:=$f!s2&!{{%!#;&-;!#P;$!sS'fsp!%]]&_O8!#?Bb!#<p'!tA0!~W%2Q;|O2S<s!#5~&|!#Q0%!sZ'!#?b1<N!#?b&!s0$6Q2xQ!sc%<R!s[2O;!%b7$!#?O$20Q:8Q;|O1Q<OO3!#>U1O4g03>iS<tQ1!%lh0<U!#:W&}O2S<u!%mY7<6Q!#5b$v!s4'6O2S<wO!&8299!#D1%x!s6+27O2S<y!%mo-<z!ti$p+021Q<P!#6I84!#A62{!#6L$|!s}%;`f4p+01G!#A#3X!#:7+!#=%$}!#;2&9O2S<~!#?x+~!#@o'S=0!sY'}O!'i\%!sq125O2Q!sc'!sT+26!sT5p!#iV$l!sV3!s>%27!sX&5h!s/%!}>$!#B+,<P!#B+,|O2O1S=!tp$2!#B+/UQ=1!#B+&=!#<?A=!#Ci$W!s@/=1O1S=4!#B+d<!t$$<XQ=1Q=!%+r&!t#$!#B+$!s=$!#B+38O4Q=3!#B+,~!#;2+}O2S=5!#AyJ~!xL'!#uPe!#>s$<]!#uH0:O4Q=5!#U75;!#59$=6O2S=!#TJ&=!#U7%=!#U7%=!#U7%!sG/!#B3-=:Q;<Q=7Q=9!sJ1=O2S=!#U7+=7Q=!#U7&=!#U7+!s=$!#B3E=8Q=!#U7c=6Q=!#U7&=6!#tb'!#B04>O4Q=!#U40!vC$<!#A<-=<!#B0E8!#jk6S=!#U}/==!#B,6!#TP%S=!'4-&<A!#A{7!'vd$!#Ax5S=?!#scD!#>E:!&ztTQ;P!#TjM!#T\$!#>{%!#s#'}O2O3S=@!#Tr+!tno!t;125O2S=AO3S=B!u/c26!u/%C!u/x<!tn[!#Yg'27!tn%D!#Xk,xO7!#XtD!#BD%=E!y`&!#8v'<JQ!#XV&<KQ1PQ<I!#<w$=F!#9u3<I!w3&G!sZ5!|f%H!sZ1<!sO2f!&E-$S=IO2O2f1!#9p&!#wz,=Jf0Q5h!{w$O2!#AO]!tO%UQ<PO2S=K!u9'PQ;UO2S=LQ<u!t{2v!sR&MQ1JQ=LQ<w!sG2x!sG&N!sG'y!#<0/!#A{-{!#A{'{!#Z_'XQ!tU%=2!tJ1!t?&2!t?1!t4&2!t44g03@3S=OQ<zQ<PQ=1O3eO:Q1vQ!#@^%!#Bm%1Q:8Q<PO1Q<|O3O3g03A8S=!'sm%23!sR&8Q<~O1S=Q!#5N85!#PX5=Rp+01GO6!%~['23!tC&2Q=QQ=RO3O!s8'3!$O9%=6!$O9&<>O3Q!$kz%Df0O2S=SQ2:!s3$!s[&4!s[&;H!s[+_!u:&BBS=TQ1]f!#Gt&8!#E8$7!#7O+fM!se&!sG+!sB,!#@W$Uf4fI!#8e/!zU$V!#7t/V!#7t3=>Q=?Q5zQ!'/^/2=O!'/^-2=O1fb!&]\B!ut$AQ=UO2O;!$S;&<O1S=Wg03CHS=X!u[%=UQ63!%Gq$!%9j$<Q1mQ1;fMQ1q!+xv$=YO3O2S=ZO3!%FW&3DMS=[!x;-!v$$9!v$+!'GZ$=\O2S=]g03EUS=^Q8>!%%v&Y!%3{&!'sd$=_O2S=`O2S=aQ!%GI%B!'qR$=b!u1%Q=bQ!u&%3f0!u%2Ag03F=S=cQ1:Q1@Q8P!s+$QQ1:Q!%r]&O3S=dO2S=eQ2^n10112700021112K0!%:w0!&6i$OO2S=fO2O2S=!'P>&JS=h!%H#2=\Q=!&pA$!sB&1Q=\Q!#Pp$!u46!s_%!zV%i!u?-!tg;!tJ+4Q2jQ=W!wk0NQ=YO3S=jO2S=kQ=W!tC2f0!s~@i2Q1o!t'$QS=l!xK+FhS=mfNO1!wR&=bQ9b!tW,JQ2dQ=b!vQ6N!#3J$S=!+`_%!sK+!su%O2Q=nO3eQ!wp:Q=j!wq%g03Gh!sX$6S=o!vX&2Q=]!vN,!+`G$!wD$1YO2g03I6S=pQ=\O1!%Kh4=]O2!wl&S=qQ9:!w|+6!wm92Q=q!wcGn!%L<%!sh8a!shL!%+c$=]!%-X+=_O3S=rO3S=sQ99Q=]Q8>!s<$!u%'g03IWS=t!t;&s!t;'!tT$d!wp$KS=uO5S=v!tw0!s5$Q=beS=w!%MT,2@!%:?/!s+<hQ7y!&3D1mO2S=x!s;2oO2S=!&/O'!&0?,e!&0?&=z!sV-23O2S={!t:3!s\+i!s\+!&/b/!$c\$2:!#96$!s^,9\!sT&}O!%Gt-24O2S=!&019!t:+k!t:'>0!s;,nO2S>1!sT6d!sT+2!t8/1O2S>3!t2<g!s\+!&{s/!$mt$!uF57!'+&%>!&+D%S>6!&4OJl!t8+7!t8/!#9B$2!&4O222O2S>8!st<h!st+9!wN1z!u-88!&6w%>:!u+%;!tQ3?!}K$><!u;Bj!tE+=!vM1!#9s&:!#9s'!tR&S>>O2!sp6c!sp+?!um/0O2S>@!tN<f!s\+A!tN4!tD'!#@X/!x&/!'57%>BO4S>C!%8<'26Q:6p!&@;$^f3!&5gY!s8+QO1S>DO1S>E!$;I%>F!s,%GO1S>H!$;`&!s$'S>I!%@o%>IO2O3S>JQ8:g03JeS>KQ4G!%VJ5!sl$!sR$L!sD38<!s?%MQ=_O5S>N!%J]/!zm/>;Q!x^2!xC,;!vv&6U!#[z%JS>OfOO1S>PO2S>QQ!w}$>@Q!vg1!wT&!%JY,!%@t/>R!w-5O7S>SQ!%@7->JO2S>!#uy%!%@7':6O2Q>T!%@72>J!%@7@!uw$O4O2S>UO!%@7,!s^$>UO3dQ!&4}/f!'xl&>>Q=rO3!#7v'=uQ>PQ!%K#$!%?f1!&3Y'>L!&3YC>BQ>!'of%>@Q>AO4Q!#5_'!|c2!#6R$;!~&&>?!#6A05O2S>V!t&17Q=yQ=zO4Q!#3A'!~~2!#5-$!sz+!~m$!'3kC!#9K%S>W!#3=2>!#4h+!#9''!#8h2z!t@/!#8W-!sm,@!#30$X!uD10!#3i8;!#3i';!~C+>2O4Q!#85'!#7r2P!sV,!~{2!#7n&!&4-%27!xk&:6!%D#&26!%D#$4!%D#3>SO2S>Yf0Q9=Q>Y!%7I$3KQ!#F4&>Z!#`Q+=fO2Q1ZQ=fg03LDQ1!#5t'[!#FG%=[g03LmS>\Q!#Hr/K!#3m+2!+>A%S>]O1S>^!#I4%>^!~P%_O2S>`O2Q!#I1%w!ux$AO2S>aQ1y!s4%!%ih'!#DY$QO2S>bO2S>cO4!sK+!sI&>^O2S>dQ>cO4S>e!#HK'>f!#HK0YO2S>g!tE&!t:-Q=[f0Q!ta$!t,$!si,!%j43Y!sM$O2Q>fQ2d!sk0>d!u$0P!vU%!zM$iO!'zE'!#E9&>gO2S>j!su&S>kQ9:!t,+6!to3>kQ>!}@$i!#Bv%!u41Q>g!u5&!sK,>\g03MRS>lO6!%Tx%>\!#D_+>_O3O3S>mQ9vQ>\!wf$!#D\'!tI0m!s|'Q>a!%j]-2B!}A=!{D%5Q=!#D%%>3Q>4O4Q!~f+>!&?{5!#te$!|3&S>!+'r-26O2S>o!t,1W!#4G+!~1:!#3K$<!~10S>p!#3NC!#5O%S>qQ><!#3<%!#5R:z!u00?!t1%r!#3?2A!xT%s!u81!#B?&>OfQ!#9n$t!#5lA!#3$&<!#3$4:O4S>u!#;'+8Q!#:d$7Q2^f5!%bqJ!%Xs4!s%7>]!#>V-v!#>i4w!s95x!#>|&x!~e%yQ!%bu-!t_%2VO1S>zO1S>{!#?+,!%X],1G!#Ue%!sA&v!sA&>_O4S>|!#?'/!s+;>5!w>'dO2S>}!zb4!z:$>oQ!yA1>rQ!x/<cO2S>~!x'+!wN1!x&&!$eg0:4O1S?!&,,+2S?1!wu5!%c31>yO2S?2!#?X1>RO2Q?2!#?X3y!#?XA|!#?X&?3!#?X/yO1Q?3!%c3%>aQ>a!%o/J>:!v/%g03NXQ!#7o%O3!#G3%!v8$9!vy%!v_2!~e/=!}f'zO4S?!#?2/7O2S?5!tA1q!x$+!}Z;!~e%=!}Z1?6!#?5D!'S]%?7Q>X!~e%!#4o;z!t102!t1%8!~e3!%{;$?9!u81W!vS+O5!vS0!#53@P!#a#-!~j0=}O4S?:!zB,9Q!ys%8Q2^f6!%fi5!#8=/!#;J$f0O5!#[&'ORS?;Q>c!|A%?<Q!&$$2g03PYS?=!#;D%RO2S?!#>1$S??O2S?@!#<B/1Q>b!#^3%!uG+?=f0!sX&AO2Q!sX+!#|,$!sL,Q>b!#?2$2S?B!'Do%@!}9%?CQ4oQ>bg03Q6S?DQ1:fQQ2:g03R<S?Eg03RbS?Fg03SHS?GO3S?Hf0Q?HQ4iQ?EQ?F!s+$Ep-0f0Q5hQ5AQ5hi2R1cn0112R0003!'B9$i2S1e!to$SQ:RQ?Gf0O6Q5hQ4hQ5hf0O2S?IpB212Di2T3Heq!s3$T!#Bz$g03Sn!#]m$O2dS?JO3O2S?K!&$@'!ud+?C!ud&Q?B!&%C+!sE/!uw&d!xl&!sM/?<!s5%g03TJS?L!wp%U4S?M!x<&4S?Ng03U`S?O!xO'!tS+?NQ?B!&%m12C!|B=!{6%:Q!#6R'!~O,!~#$?5Q!}-1?8Q!{t:!uX'>O2S?PO2S?Q!{v+!{A%S?R!{D?Q!&&IA!#;0=!#S6-EQ9dO1S?!'2w,S?T!#:}3?U!s95V!#;8%?VO2O3S?Wg03VgS?XQ?M!#:j%!#;,-!si$!&&r8!t?$!sA,!s\0!+8T$3O4S?Y!#;EH!#7K%Q?@!#7?5!wn3!w',!#:e2EQ!#:]0Z!#3h6!#:]/?WO2S?[!#:]1?1O2Q?[!#:]2?W!#:]@!ud$!#:]$\!#:]-!s^$?\!%vj>!s+;=}Q9b!v0%={Q=|!v$%!zV8!#:I$>!#8?&AO4S?]!#:I-8O2S?!#9U0?7!w/,!#9>9!#:I$>!#9>1_!#F0D@!#:I%`Q>s!#:I%!#<S:z!t1/=z!#RF6C!#6\$!%yz0>!&,`0!#87$SO2S?bO2S?cO2S?d!#<xA!#:R&>!#F>4?!#:M$S?e!z/%:Q!yh%9Q2^f7!#:R5?LQ1@Q?MQ?PQ>dO4Q?@!#:R/WSS?fQ?!tx%5!,cY$?gQ3VQ?gQ1sQ3Z!s/%!}S%hO2S?iO2S?jQ!#:{5X[S?kQ?=Q?!#9s$S?l!$/o$?mO2S?n!#:|1??!#:|3k!$p}%O2Q!sU+!#:y1k!s^$!sJ$S?o!#:y'?@O2S?pQ4oQ??Q4pQ??!#x|/<O2S?q!#x|-?!,7|$!+>|%!tu$rQ5>Q5H!+>i&T!s@,s!$1W1?t!+>7%!+>_%s!+>_+!u'$8S?u!+>Y/!sh0!sF$v!$ND8!+|Z%?w!$ND-?w!$3G7I!$3G:Q!$6^%!+&a$3Y;S?xQ6>!$NC,>Q68O3Q6@!w3$!$Na$!sJ6<!sJ-!$Nf&!+%E,!'a/D!$0D:w!'|@Eg03YgS?yQ!'}L+UO2S?zQ1:!$Kj'O7S?{!$NV_!%&P$!'}T+?|!su,!$2RU5u!%&=$ZJQ!$2#-!#Zx%?}!$2jG?}Q5_Q!uq%?zQ1@O3S?~!%&Y,!'drI@!xy+XQ5{Q1Zf0!zI$O2S@!{r%Of!s3$!+xn,?=f2!}v%@3!#^$$@!,R\$!$M]3!'e[+@4!$de$I!#5I%YO2S@5f9!#qM$4!$&8:i2U!+=L%5!s7$Ui2V!s7&!'_1$V!$&Z$O2!#BO,!~g,p!#33'o!#C|3!sE$?i!sE4?j!s5&9Gg03ZmS@6Q?@Q=cQ?g!s_$hO3S@7O3S@8g03[YS@9Q?!s>$!tQ,@8Q?o!#Cz2D!#9s<!s+$=!+Zt0?lO2S@:!#?E&!#<;,?]O4Q?^Q!#:r&!#8<@!#WTQ!#C_0!&/D$S@;!#Bx3@<!s95=!#C3%@=!{2$@>g03\cS@?Q@6!#BU5!si$!#Bp8!t?$2O3Q?hO4S@@!#BsG!v_+?n!vTP!#Bs2!#V]'3O1S@AO1S@B!u]+2S@C!#<A6!#C'/@>O2S@D!#C'2ZO2Q@!&}F3@>!#C'@@!&}C'@E!#C'-!s^$@E!#C'V>?!#C'+~Q>=!v8%!sB&!&Fk52?!#B+&4O4S@F!#C'-9O2S@G!t,0?`!w?+!#Ax:!#C'$?!#Ax/S@H!#C'D3!#C'$@IQ?9!#C'$!#E5;z!u00AO4S@J!#C-4D!#5D$K!u817!#C-5TO2S@LO2S@MO2!#EZA!#C'&?!#C'4!#Eg$@NO4S@O!zB%;Q!yk%:Q2^f8!&>E8@6Q@:Q@7O3Q?n!#C'/]OS@PQ?c!{^$S@QQ!#BZ5^WS@RQ1HQ2MQ@LQ!#Bf$@LQ>^!#>_%S@S!v#%!u\$U!#Bj2!#Vh3!st'!+b,'!s=&SO2S@V!ub%O2Q!sp+4!sp'm!sp;Q@Lf0!s]6d!sQ6?bQ?m!sR%S@W!#Cl+!uw$XQ4oQ?mg03_>S@YQ?lQ1sQ4pQ?l!#Cz/=O2S@ZO1S@[!#C}+@Z!~C%\Q?rQ?tQ?uQ!#Bi:H!#Bi$@]!v_&^!sl&@]!#Bl7J!$O5;@_Q@0Q!#;j&J!z,&ZO2S@`f:!$+1$!#;j;!#;_$!#;T0Q@[Q!u8>@^Q@_!$PJ4!$jO$!#C8+!#@TCQ<!$M,&!#?S:Q5Hf0!u0N!&[v$!x;&cO2S@a!x;$bQ!#\w$SQ!#[+$!#>'1!yY,aQ@X!yZ'WO3S@beQ@b!#=s&@Q!s<$eQ4WQ1H!|$%`HS@cg03a0S@dg03a\S@eQ?cO1Q@eQ?!%pJ%S@fg03bDS@g!|x'!#>++fQ@W!#>+2E!#4t<!#37$?!#37%@V!#:K'!#71+@FO4Q@GQ@HO4S@hQ2^Q!#32@!#=|6!#Z9@!#ZH9!s%,?!#=o+i!#=|-!-7@%S@k!s</l!s3,!s9'm!#>M&m!#>M$ng03cLS@oQ@d!#nF&u!#>2,lO!#ZZ:!tB$!sj$p!#>k6i!sD'qO4S@r!#>k/!v[%!#9H=!wL&U!wL'!#9M,@JO4Q@KQ@N!#g'&;!#>k3EQ!#>[0s!#7n6!#>[0nO2S@t!#>[1@!}m$t!#>[3n!#>[Ar!#>['u!#>[/nO1Q@u!#>[W2!#E^0kQ!#ha'UO2S@v!#9'-!$QW$!#^?$VQ>0!zu%!so%?!#nX6@!#<~&9O!#nU/:O2S@x!tW0@I!{y,!#=z9!#?,$@!#=z,!#<K$y!xcB!#A4%S@zQ?a!x^&!#A7:z!t10!t,${!#?,4E!#:&$!,8l0?!+:Y0@v!sj$!#AO@!#>x&@!#nQ4!#A\%}!zL'<Q!z,%;!'QZ2!#>u&!#5=&Q@cQ@dQ@eQ@M!#5-$@V!#TY%@U!#?2/d8Q@UQ4jQ!#[++!{Q$2XO1S@~O1SA0!#[<%A0!}'$A1O2SA2O2SA3Q!#?`5e@SA4g03e`SA5!#7P,vQ!yS%SA6!#4e,!s%~!s%u>zO1SA7!#5F%A8!#5Q'A9!#5d2!s$}SA:O2!wS$SA;O2SA<!#CB1A5Q@TQA:O2SA=!#B[2A4f0!x8%2Q!s`+!#BS0A4QA=!sJ&SA>!#BK'@UO2SA?g03f>SA@Q@T!$]o$!t+0QA?!t,+>!#T32!sE&2!sE4A3!s5&9Gg03gPSAAQ@U!#T3+A1O3SABO3SACg03h<Q@UQA1!#=&,ACQA>!#=&2F!#3_&y!#8bG!ts&6O2SAD!#8m'!#35+!~e$@|Q!}GC!#T0B!#<{1!s>:@!--V,SAE!xu5F!s95G!#<p%AG!}a%HQ@?QAA!#<k5!sd$!$+N,!sA/!,\>$3QA1O4SAI!#<M0!viIA<!v^J!#<M2!uq%AO1SAJ!uP+2SAK!#5N6!#<U/AHO2SAL!#<U2sO2QAL!#<U2AH!#<U@!ul$O4O2SAM!#<U-!s^$AM!#p7Wz!#<U;VO2SAN!#<U,AOO2SAP!#<X'oQ>7O4Q!#;v'!#9^1!#<X$!,ep%Q=|!#<X0;O2SAQ!wt9>8!#;^$AR!#=e'!#;^:!#<i$A!#;^,O4O4SAS!y#9@zQ@K!xi%!#>_;z!sx09O4SAT!#<X4F!#47$U!t,1I!}k1N!sj%!#>z?!#<X&A!#TR4A!uB%V!zW'=Q!z0%<Q!'pF1!#TO,AAQADQABO3QA<!#<C+Q?fQA<!#<A22YO1SAW!#<9&W!}V%XO2SAYO2SA!yc$!#<9/Q?kQA5QA4Q!#<5-ANQAO!#6>$!#8U+[!s3&WO2SA\O2SA]!#8b4A;!#8b%^Q!#pu6!ta$2Q!s`+!#pu3A^!sJ&SA!+Ja&@!~F$SA`QA@QA;!#8]3?kQA`!t$+_!#ej5A`QAY!sE4AZ!s5&!#XU$A<!#8X,XO3SAaO3SAbQ@9QA<QAX!#8V-bQA_!#8V2!z>'!zj;!{u+!yi0[O2SA!$W1&!{3/!zc$AUQ!yEC!#8VW!#Nk3!-Q0&!#80$d!#8C4e!s95f!#8V&f!y~%gQ!#ej-!#8;/e!#8V<d!#8V&XO4SAh!#8V/!viJA]!v^J!#8V2EQ!#8N0i!}D7!#8N0gO2SAj!#8N1AKO2QAj!#8N3g!#8NAh!#8N'k!#8N/gO1QAk!#M}WA!#8N;!}n$l!#8N-mO2SA!#iL'?5Q>WO4Q!#7l'!#5T1!#8N$!,v4&>=O4SAo!#8Q-!}\$!'q~9={!#8Q%q!#9^+!#7W9!#8Q$B!#O8/SArO4SAs!#8T<|!xg&!#:[:z!s{/=|O4SAt!#8T4G!#4%$u!t,0AR!}i1l!tg%!#:e?!#8T&B!#8T4!#:p%v!zU'>Q!z6%=Q2^f;!#e};AcQAaO3QA]!#8T,9>QA]QAPO2SAwQ!'>S6!#8-8lQAm!#8-0!#8'-x!sD$SAyO2SAz!$S|'A{!$S<2A\!#7H&!tP$|!v\%}Q!sP8!#9H$SA~!sE$d!vx$~!{]%!s1$QA~O3eQA}Q9EQAOQA\!'>b6!~J$!t8&B0Q9:!t%$|!#7C,B0!sp&!t#&w!s5&!$S1$!vM%3SB1Q9J!v['!sb,1QA~!#8#2H!xv's!#8#NxO2SB2!#4G'!z^,!z6$AuQAvO4SB3!xs?!#8&<!#_?46!s%9!#PW&O1SB4!#7j3B5!s956!#7}%B!%3k$B7Q!'>j-!#^a-!sd$!#7}8!t:$!#w+5>{O!$:q$B8!$:qH!#4~&Az!#4V5AoO4QApQAr!#rA$!vl,!#882!#;1,:2O1SB9O1SB:O1SB!#y|+2SB<!}@7!#8P/B7O2SB=!#8P2iO2QB=!#8P2B7!#8P@!u|$O4O2SB>!#8P-!s^$B>!#8PW4!#w+'?^Q>q!v@%!{$&R!#7x5C!#6h&0O4SB!$or/=O2SB!$x]7hQ=~!#7x$BA!wX+!#6{:!#7x$C!#JX/SBB!#w=C!#:h1!#4v4!#:w$XO2SBC!#;2%BC!#;$,BD!#5;;BEO!}S+AU!}S%!#;@;z!vF0=O!$<G5H!#4@$F!u:0A!#8d0BC!sg%!#;D?!#90&C!#9049!#L|%BG!{M%?Q!zn%>Q2^f<!#9089HQB2QAnO3QAz!#J^1z!#_y3!-nW'BH!#Jc%BH!~d%IO2SBJO2SBKQ!#Jc91PQBEQBDO2SBL!w1%B!v5&M!#JH5y!#JH$BN!#JH7!s`%Q!s`+!#JH3BN!t++O!#JH+zO2SBPQA@QAy!#JH6BP!t$+O!#JH5BPQBJ!sE4BK!s5&!#<x%z!#JH+BIO3SBQO3SBRQ@9QAzQBI!#9G-RQBO!#9G2!}yF!yM0LO2SBS!#5V'!~4,!}d$B@Q!|Z'!y/A!#JHB!#9D1!#9Y1!%p^$B!$M74B!$M74B!$M7&B!$M7$BWQ!$0}:BU!#8w81KQB!$M2&BIO4SBX!#9#H!vZ'BM!vOP!#9#2EQ!#8g0Y!|w7!#8g0WO2SBZ!#8g1B<O2QBZ!#8g3!$LrA!ud$!#8g$[!#8g/WO1QB[!#8gW9!#8g'@GQ?7!v$%!sB%A!$0m6D!#5G&7O4SB\!#8g->O2SB]!t97hQ>!,,T%B^!w@,!#6W9!#8g$D!#6W/SB_!#8gd@5!$,c&5!#8]-`!#8]<a!#8],u!#8]%!#;}:z!u+00O4SBb!#8`4I!#4K$c!u30B!#N^0@5!sj%!#<+?!#8`&D!#qr4!#<9%dO4SB!$90%@Q!zj%?Q2^f=!#Jm;BSQBQO3QBM!#8c,=[Q!$xL12QQ!$x2$2Q!~$%fO2SBg!$x2+!#8S+2QO2SBh!#JM'Bi!s|&!$w@'!$w7&!sf$!sP,!#JJ21Y!sH$O2QBi!#8D%Bh!$vg->j!sG&SBj!$v\%!s6$!#6s'j!t+$!#7e&!$vE$!tC+eQ>\Q!$v;9BfO3O3SBk!$v;+!s9$!t$+kQBh!#7u2J!zi=!s+$!$rI1!#;s+aQB`O2SBl!#;P%mQBHO2SBnO2SBo!#JY'!}c,!};$B]QB_O4SBpQ2^Q!xeA!#[cQ!s813b!#7s$q!#8-4r!s95s!#8A&!$S}$Bt!$rd0!#J:-r!#JU0!$rT,!t:$2O3QBfO4SBu!#8A/!ug%!~uDB!%9P'Bv!~&/!}Z$BcQBd!#T$&@!#8D3!#8G$:O1SB!$u?+2SBx!|`7!#8L0tO2SBy!#8L2YO2QBy!#8L3t!#8LAu!#8L'z!#8L/tO1QBz!#m/W|!zC9!#6=8`!#6=&`!#6=-{!#6=:QB{!s5'!{$%|O2SB!-?7&Q@xQ?`!zx%!x8&A!#9e5!-P/&>WO4SB~!#9e-?O2SC!%4F7hQ>o!x[%C1!|8+!#7_:!#9e$E!#7_,O4SC2O4SC3!#\H;BF!yX%!#;r;z!s{07O4SC!#J>5JO2O2SC!$u90B!+@+/Q@`O2SC6O2!#;|A!#8_&E!#JA4!#<1$C7!{I'AQ!zz%@Q2^f>!#8\5BkQBh!#J6-;QBo!|R$SC8Q!#I`4=QB|!#89$C9O2SC:!#IP1BnQ!$r\62Q!tn$!sU+!$rY3Bn!sJ&SC;!#IE'BoO2SC<Q4oQBnQ@YQBmQBHg03iFSC=QBlQA!%jT0CO2SC>O1SC?!$As+C>!}{$C@!$AsDN!$As$C!%j&%CB!sl&C!%j&8P!$As;CC!$@XD!$ZEZ!$Z:%A:O2SCD!$Z8GCDQ5_Q!$Z&,!$AQ;!$YG'!~+$1ZQA:!$Y=%!$AiO3QC?Q!w8>CBQ!vAG!v&KBHO2!$C{B!uM%BH!u@R4!$Zc4=QC<!{8+;!#PU3!sE$!{#&!%d<%!sM0C8!s5&!$i^'!}$%4SCEQ?O!}6'!tD+CEQC;!#?[2!$P$&!#4h:Bv!#4h-C4O4QC5QC7O4SCF!~z?!#bRZ!s>5|O1SCGO1SCHO1SCI!#>h%CJ!#>{3CK!s95L!#?6%CLO2O3SCMQ!$v]:!sd$!#PQ8!t:$!#c$8!th%N!#bm%CO!$ZkH!#<4&C:!#:{5B~O4QC0QC2!#L0$!w/,!#?N2EQ!#?F/CP!#7J6!#?F/CMO2SCQ!#?F2xO2QCQ!#?F2CM!#?F@!ud$O4O2SCR!#?F-!s^$CR!#PlW=!#Pl'AQQ@I!v$%!#;,7!#>,$F!#;x&qO4SC!,[x-2@O2SCT!t97hQ?5!#>,%U!w@,!#=09!#>,$F!#=0,O4SCV!#Pl:BvQBc!|@&!#@7:z!sx0W!sx%!%Jr3K!#:f$!%J'0C1!sq0!#cA$[O2SCYO2SCZO2!#@KA!#>4&F!#>440O4SC[!t\%\!z2%BQ!yk%AQ2^f?!#>75!#4'+}QBhO4QC:!#>E,@PQC6!{L$SC]Q!#>E3!#DX'CYQA5Q?=!#E#ACY!#E#%CY!#E#,C!%-|$!#E#6C^!#E#-!#?W%_!s8$!v{%`O2SCa!#?c1@`Q!$[WHC_O2SCbO!$[W&!sp+4!#c#+C9!#<Q%c!s{;QCY!$[b'!sh/!$[b6@`QCc!u3'd!#@p'!w$%eQA@QC9O1!$Ve'C6O2SCfQ4oQ@`!$Ve%Z!$VeACfQCe!t]'dO3SCgeQCg!#9m']!s<$e!$HN5C6!$HN$C:!$VV%ChQ@g!xp'!#:#+hQCd!#:#2L!~q<!s+%!$~g'Cb!#YW'!#3#+!~W$CTQCVO4SCiQ2^Q!{$A!#:=6E!#:I3!s+'!$Ud/Cj!#9\4k!#9\&k!#9\$lQ!$U_-!$UD-C!$UD%Q@pQ@qO4SC!+$f0!u3%!s2&WQ!~\;Ca!~G-!}j%!ue'!#8s2!#8y'9O1SCnO1SCo!#9'-p!~>7!#9'0lO2SC!+$Q2CPO2QC!+$Q3Cl!#9'A!+$Q'C!+$Q/!s^$Cr!#9'W!$hn0!#3MC!#63$\O2SCs!#3W&s!#3W-t!#3W<t!#3W5!&$m$!zR%pQAR!zJ%!#7V7!#:S$G!#8I%?!#9C%v!#:S+AO2SCw!ua7hQ?!+{L%Cx!{b+!#9Y:!#:S$G!#Rj-Cy!t;%z!#:V;C5!#:V$!#<`;z!s{0q!sv%{!#:V2L!#4L$!$V+0CUQ9b!#<WA!#:9&G!#:947O4SC}!{M,CQ!zv%BQ2^f@!#:65!#4L5Z!#4L%b!$Ut%Ca!$Ut/jRSC~QCa!%\e2A8O1SD0!#cG%D!$Uo$D1O2SD2O2SD!$Uo4!z1$!#:U-sQA5QCu!#9n+D4!y[%D0O2SD5O2SD6!#u24C`!#91$D7!#912A5f0!tY%2Q!s`+!$R815QD7!sJ&SD8!#8y+aO2SD9QA@QC`!$R345QD9!t$+8!#K[2!sE$g03kZSD:Q1@QD!#;A&!sR/D3!s5&9Gg03l@SD;QC!+1\,D1O3SD<O3SD=g03llSD>QCa!v}$1!#dU,D=QD8!#8w2M!yg'!{--C{Q!z,5!yq/D4O2SD?O2!z@+!yc%SD@!yf?!#uAE!#8z1!#9C-!s+'!$Y2+O1SDA!#943DB!s95C!#9G%DC!z,%DQ9jQD!+1]'KQ1~O1SDE!#9O+!sl$!$h08!tB$2O3QD1O4SDF!#Kj5CvQ!#3|1C!+7x&D6O2!#3s'!#3K$Q2^QD@O4SDG!v[%!#9j2EQ!#9Z/DH!}b7!#9Z/DDO2SDI!#9Z2pO2QDI!#9Z2DD!#9Z@!uY$O!xb$J!#9Z-!s^$DJ!#9ZW7!#9ZV]O2SDK!#9Z%DK!#9Z,DL!#9Z;DL!#9Z4DM!#9Z+B@QAqO4!ww,!{S2!#9Z$H!#9Z&`O!$S$/BO2SDN!u^7hQ@G!#9W$DOQ9b!#:g%!#8Z9!#9W$H!#8Z/!#M%=C!%X-%!#;^;z!u&07O!#d&5!uy$SDP!ze9!sn%!wF+DKQA5QDM!#6r'!t#$!#;z@!#9v&H!#9v4WO!$UZ&DQp+02DQ!{:%CQ2^fA!#uu8D;QD?QD<O3QD6!+Hh/2MQ!|H'!|%7!#3}Q6!s>9!$e~$SD!01N%SDS!#3m4!$&e4DU!#4$&U!#4$$V!#q7/!#3x/!%PC0!sA0S!sA,!#<4%9O1SDW!#<4&!$Uj$DXO4SDY!#4>P!ws+D5Q!-EM'O2SDZ!#4V;!#4S8!#4V$nO1SD[!uv,\O2SD]!#4^DVO2SD^!#4^1DHO2QD^!#4^3V!#4^A!%Py'D_!#4^/VO1QD_!#4^8!zG+]!zGC9HQD6!#<m,XO3SD`O3SDaQDZ!+1@%Da!vx,!#>h$D6O2!w$/!sR$vQD6!x0$X!+GF$!wK06O5g03n6Q92Q1Y!'U|$oESDbQ!&WW$!#AN0f0Q!#UKEf0Q?kQ?!#ji%Dc!#65<c!#653!~[+!#BL+!t|,!#Aj$f0O1Q!,e3$0!,QA3!sI$7SDdQ!-\/+3ob!uU&DdO3!-\4$QCs!#mV/FO2SDe!%MG-D!/t?$!#mPCQ!#mP$Df!ue$!sf&Df!#mM7S!%L0?!'M0S!%J$-!%K?]!#ji%3I!#ji'O7SDg!%HBBQ11Q@!%H9$}Q1Zf!/D_&!%GV-!#Yt%:fcO2SDhfCO2!#kHM6!}F&DdQCsO!-Yy$Q!%IW'!sB&b!-Yh%Di!-nz'11f2f1O3SDj!#qL%Dk!s>&1f0O3SDl!sd,!-[B$Dm!-[#$Dn!wW&Dn!sX&3f2O3SDo!s>%g040!-n^%!-mM=!'_:&D!-Zu&Dk!v-$!-4w&Dqf0!|l5!vI&^O2SDr!|wGQDr!#@7&r!#@7-s!}$=s!}$QSDt!|y%QDr!|z2SDuf1!w6'QDtQDuO!0%I'!,[w,_O2SDv!sc4w!sN$!,S3&Q!#CUD?!#CUW`O2SDx!vD'x!vD/y!vD=y!vD4SDzO!#CU'CTQC1!#C$-DO2SD!&Dh3@!&3B%D!&D^6!#ny$2QA!#TB$D}!st,EO2SD!&DP9A!&Bd%E!#Y7&=iO2QB^O4SE1Q!#DT'!#<i2h!tA/@IO4SE2!#D+?!#CO1!$n~$3x!uk/CO2SE!&3~&DO!#DK5!uZ+R!#DK6P!sz%!u\8!-MV%E4!#DY9xQA5QDz!#DY0BA!#H1=!#DY'K!#DY3!#H>$O4SE5!#?_$G!#=8%FQ2^f!/S>/!#Td%!#DD'P!u67!s+-!$`l1!~/Ev!zi'!%4E-E6!zi<E6!zi5E7!zi-0!y3$Q!wo<!zK$J!wo1!{12!wL2Dw!w4Fh!s}/!w#'!z+<DP!yr%!z~;!ye%!su$SE8!{%&!yh5!$a^$E!%sD0!}42!w1/A5QE7!yZ+SE!s/$!#Nh%!#Ld9!y]+J!y]57!#K8'E!#?:$!y]&EQ2^fC!#JIA6!#JX5!#|$&!s$5SE!#V'$HQE!&Fs$E=Q3\g041L!#Vo,{O1SE>!#IZ%E>O!$<%6!&^>$E?Q3VQ!/Qv%RO1SE@Q!/Qa$E@!sG%AO4SEB!#In%!uV'!/HN%42>SECQ1@QE8Q>gO3SE!,u='K!uT04!%Yp,SEEO2SEF!sP6!#IT,EGO2SEH!/Gi1EI!vw5!#Ie1E=O2SEJ!#Ie2]O2QEJ!#Ie2E=!#Ie@!up$O4O2SEK!#Ie-!s^$EK!su$OQ!#WB:D}Q!#7v1E!&+Z1!#<Q$x!#FM3!#8&%QDNQ!#7W+!#4U'!%Mw$!#4T3!#G'$!/C]&!w_,\!/CE'D]Q!/C^'EAO3!s?0!/CS4EIQ4YQEDQD\QEEQEGQ!/CN$E!,'=$1QEEO!/CN&EG!/CN$g042k!}o,!&^b%43KSEL!#>r%!sC03SEMg043kSENQE!/`N$!sP2K!sP+OQENQEOO!#?$,R!#?$E`!#73P!#?$$aO2SEP!#7=%EP!#7=-Q!#7=<Q!#7=5R!#7=,wQCUO4!y,,!#6b1!#7=$!,&0$!#6i$!#<h-FO2SES!u^7hQB!%xE%ET!yx6EP!yx7C1!#8o=!#7p$L!#8o/!#7p=E!%K5%!#99'D!&M%6!su$SEU!#A6'!#7p2!$=g$EV!|C?!wn+EPQA5QER!#>L1^!#9G=!#7m'L!#7m3!#9Q$O!#nt%H!|T1UQ>gO3QEFQ!#4A2!}G$Q2^fE!#>n-!0#>+!un'!{$&W!#GP%1Y!#G-/T!{+E!$+L1!#?9Dh!#?9&h!zz/X!zz=X!zz6Y!zz,E3QDO!zM/GO2SEZ!wk'T!{/6N!yU&C1!{/1HO2SE[!ua7hQC0!{/&\!#6%6h!{/8x!|a>!{/%N!|a0!{/?V!{/%ESQE1!z_5!%b<$E!$]`9B!-e/%E^!zp9Dh!zp$Y!zp1!~p%!|G:!zp+N!zp4!|Q%!zp'J!zp0=i!zp@IQ2^fG!#F`5!sd%>g!#=e%_Q44Q!/T8'E_f0O3SE`!s3$`!z},W!z}E!#hc1!#7'IfO2SEa!#7'&a!{//b!{/=b!{/6c!{/-SQE!/c5-2JO2SE!-jD3CT!x;&!-jD52!/OE$2!{x$!sq/KO2SE!-jD9DN!sw&g!{@6Ea!{@7E4O4Q!|8+E!#lG6!tX'CU!xz%SEh!#ODJT!v2%xO4SEi!u:,IO2SE!-jQ&!}=+>gO2SEk!|{$!{~5!/V,$E!,~M7hQCw!up&m!{~9Ea!{~$c!{~1D|O4Q!#3g:!{~+Q!{~4!#3t$SEn!|%'MQ!/UT&!{u6SEop+02LQ2^fJ!{x/i2W2B!'1;$W!/UT'E_!#\\$;!-_1&1YQ>jO3SEpdSEqQEp!#8/%>!#X_$!#\\&0f0O2SEr!/O$-1!/3]$!#^+'bQ1Y!&\I$E!/OP$SEtQDpQ!#[|$Y!/@G%SEu!tI,!#9K$vf7!#9e'!-35$2T!v?,T!v?2!#:%&weQEwg044D!sZ&U!sZ,U!sZ1SEx!sp$f0!+$%-2;Q!s>&O2QA5Q2O!s6,SEy!sg-!#[t$2Q2@!sH,g045cSEzQ2<QExQ2=QE!0:z$?kQ!sc/Q1K!&T{$E{O3!-vx-!-6F+2V!u0,V!u03|!uF%2SE}!ts'!s9,~!ts:!sH+F0Q!tq&|!tq$|!tq+!sa-Q!ti%!#5f+]!#5fD!#:D1!#5fIlO2SF1!#5f%F1!#5f,F!#8b%!#5f5F2!#5f4F3O!#5f'!~W+LO2SF4QEg!s;/PO2SF5!~03ES!~0%F6!#5s5!/{i$2QE\!#5s0!tG$7!#3%8E!-/z%F8!#5s5F1!#5s7m!t'/NO2SF9!s}3D!%>E%F:!#695!tv+T!#>SA!#5C1ZO2!#^T3OO2SF;!tM4!%-r%F<QEkQE^!#696!/&{%!v38Z!se&=!#668F1QA5QF3!#660Ee!tg/MO2SF>!t$4!&#g%F?!#6T8W!|U/SF!&:z$E!/e&-2SQEFp!#N@$^fP!#F|8!}W'X!t$,X!t$1AO2SFB!tA%!#3L&!s6,!}T8!sy%Y!sy,Y!~R2FC!t7%2!}r&FCQ2=QFC!}r'2OQ!sI,!}|4!-CF%!u1'Z!t6,Z!t63D!tL%!-nC8f!-my$SFE!-KG02e!#s@$FF!uC,`!t3,`!v>1GO2SFHp+02_O2SF!-e/32a!'=}$`O!-n75h!'[4$F!-e/52gO2SF!-e/0F!-e/A!-{{%F!-e/+F!-e/=F!-e/+FM!-n7?i!tu&!#v,&i!-Kq3FOp+02b!-Kq/2c!-Kq0!0lG%!-Kq/kO2SF!sz$_p+02^p+02!sS$\p+02[!sO,iO2SFQ!#3{/!#6p${O2SFR!#63%S!xm1TQF!-eO0!1&=%FUO2SFV!t+,hO2SFWQFQ!-L<'2Wp+02Vp+02Up+02Tp+02Sp+02Rp!#o~${p+02!s|$!ur$Np+02Mp+02Lp+02Kp+02JO!v5%!-L<$2aQ!-L<VSFX!#w`,!s+%!-TX6e!}S'!{[,!v&'!-mZ9!sV%!{G%^!{G,^!|T3Yp+02]!sw/SFZ!-Th52d!z>&[!|G,_!s~,_!|G1\O2SF!xZ$^O2SF^!|G4`!|G%_!|G7g!x7&_!|G6fO2SF`!|G1a!|GA!11A%Fb!|G,b!|G>b!|G,b!|G:F!'cP&h!|:5!~u%!|:1b!|:1k!|:6jO2SFdp!|56p+02ZQFW!|,6zO2SFe!|,&f!xF1gQF`!|,0j!vt&!{u$iQFKQFW!{x,!{s=p+02P!{x&!{s=p+02I!{x%a!{x&`Q!-U6|!#8n&[!z@,[!{@3jp!#>l$SFk!#8q/!$#H%!sS+3SFl!-Pj'FFQF!-ie3!#85/!-Pj+FJQ!#7[&!#5y&7!#5y08!#5y7TQ!#5l>FQQ!#52$FVQFW!s5%!#4fx!uQ%Q!-PjVSFm!wo:!#4`3!wM'!#4`,2!-U?4FZ!wV,!wS,[Q!#3A,4!#3A5!wS-_Q!~g'!}:'!wS0b!wS1k!wS-!},A!|X%!|@'QFg!|Ay!uQ%Q!-n:s!#C;,\!|;,\!|;3np!|Q$2Q12!#9CAa!sl,!/2H/SFoO2SFp!u>$O2SFq!sB/r!#9I6g!#7@%sf5!#8o3c!xT%b!#8o0Fh!#8b+FQ!#8U0t!#8U@!/>G%Fu!#8U+u!#8U=u!#8U+u!#8U:U!t%+!#8U3vp+02d!#8U0e!#8U0n!#8U5mO2SFw!vz$!vf$p!#3,0QFP!#8U5}O2SF!#tu4SFyQ!#B4'!tw%m!#8R%zO2SF{QFdQFP!#8R+Yp+02Xp!#3n:!{7&!{I-p!{F6!{7%d!#8R%c!#8RQSF|!{:@!#8U%i2X1vpB012Xf1!#K-&nQ2=QFn!#K--!{<,!v5'QE{O3!-oF9!#4_%!#If&!z}/}!z}7f!yh&~!tP'p!tP$p!tP'!{h/!tF$SG0!{N4b!{N%a!{N2N!{N-W!{N0G1!{NA!/@^%G2!{N+G2!{N=G2!{N+G2!{N;!+\?&j!{N4G3p!#;/+!{N'd!{N1m!{N6lO2SG4p!{I6p+02\QFd!{N6|O2SG5!{N5G6!#AU+!tw%!1KR$SG7O2SG8QFQQFd!{N,!{I=p!#SX$!{N$!{I=p+02K!{N%c!{N&b!{NSG9!{NG!#7h2]!#6z+]!#7h1G:p!#Wu$SG;!#7k/!#<N%r!#<N6sf4!#<M3!#6w-!#<M,hQ!#6_&!#52&!#<M/e!#<M0n!#<M,!#4}@!#4S$!#4;&QFy!#4<x!uQ%!#<MQSG<!wl@3!#411G:Q2=QG:!#41,!w]+!#412!-oS5F}!wj7~Q!#3<,4!#3<5!wk-NQ!~|'!}O'!wk0d!wk1!}O+TQ!}BB!|p%!|X'QG6!|Yy!uQ%!wkT=!wkA!%RL;E{!$Xu%E{O2O3SG>O2SG?O!%RL5E{O2SG!-5p+GA!%RL:!sf$G!'5<0!#`o-Y!sH$O2QG!-5U&G@O!%RL0!sG%SGB!%RL%!s6$!$ks&GB!t+$!%RL0!tC+!%RL>G>!#7Y$C!%RL+!s9$!t$+CQG@!$lu2e!#dJ6!s+-!#cI1!#jhItO2SGD!#jh%GD!#jh,G!%ko$!#jh6GE!#jh4G!'~N$!#jh0TO2SGG!#eE,!-o&%GH!sL/XO2SG!#m?1hQF9!sR&J!#jy5_!#6j$QF=O4SGK!st/YO2SG!%&;7hQF!%4s%GM!#j|5GD!#j|6!u2,!-dC%GN!t</VO2SGO!t644!sR&P!#k55!u2$SGQO2QF<O4O4SGR!#k;L!/dw%!#k;/WO2SGS!tS4>!tS&TQEkQF6!#k;6dO2SGUO2SGV!vP:;!sk&W!#kA8GDQA5QGF!#kA0F8!tm/!t-$X!t$3E!-xp%GY!t$0F\O2SGZO2QF!'Ae%SG[!#k0$[!#k0%ZQ2^fX!$D?AE!$DE0!$DZ1!s%'!&Gm$SG\!$DP3G]!s95!,~O$HQG!&}4$G_!$gP/!%A6-!sd$!%Ya8!t:$2O3QG>O4SG`!%A6G!~;+G@O2SG!/l%$QGGQ!|X$GIQ!{j$GLQ!ya'G[O4SGbp!#f]+!v@$!ut/EQ4:O1SGcO1SG!&90'SGeO2SGf!w/5!$DO1G_O2SGg!$DO1EFO2QGg!$DO2G_!$DO@!u}$O4O2SGh!$DO-!s^$Gh!$tnVF:!%AO'GXQGY!v>%!sB%G!'916`!#3Z&8O4SG!-|9-2ZO2SGj!|0:7!{-&k!#3Z5!#6c$uO2SGl!#3d6!x,%!}q'GT!#355!te+!}w$SGm!#32Lc!#32+!#6^'GJ!~l$!%|:7!xh$nO2SG!'Zw0!#6,1!~[,lQ!$_MFGl!#9V&!&:d-Gp!#9V<p!#9V3!#3f0GNO4Q!#6u'!#6d1F!,wA$!#6Z$O4SGq!#3E$\Q!{<%[Q2^fY!$Ig3L!#<e$!$te0eQ!|R'!{x7!$QBKE!#453!s2'7=!}/,!%f[3!s$3SG!%fk&G!%fk$GtQ3\Q!0|z'!-3x-G!%fk0!0|j'3!,-q$Gu!$Qh+2XO1SGv!$Qh%Gv!sG%wO4SGx!#4L%!u|'!0ia%!0`J&GZQGQO3O1SGy!#3l3!ub-49O1SGzO1SG{O1SG!1_O+G}O2SG~!sc6!#4A,H0O2SH!/jb1SH2!#4RDtO2SH3!#4R1GfO2QH3!#4R3!%gCA!v'$O4O2SH4!#4R/tO1QH4!$Q{A!s+5F:Q!#7o'!#4O+GiO4QGjQ!~F'!z|+!$Qd$!z{:!$Qd&Gy!$Q@%Gf!$QY+Gw!$QY,Gf!$QY6H2Q4YQGyQGeQG}QH0!$QY%Gw!$QN%G}!$QY'H0!$QY'70QF\!#@e-g047RSH5Q1Z!s@2Q1J!s5,QF\!/oA$!sJ1O3!s:$G!#5P-Q44Q!sv&!0`+%2a!sv1aO1QFoO!19'+2i!wCF=!wC,IQGJ!#8<-\O2SH6!s[1!+#0+2RO2SH!#8C%H8!#9?5cO1O2SH9O2!xD$SH:!t+/]O2SH;!tg7hQG!%,e%H<!#9B;xO2SH=!#HB$H>!#9E2TO4SH?Q!#:J'!#7`1!vO%!tn&@!#6G%O4SHA!#9KCF`O2SHB!$@u$HC!uF,[O2SH!':+&GkQEkQGH!#9T,FWO2SH!&{G7!vs-!&04&SHF!#9b8H=!#9bGH=!#9b%H=!#9b,HG!#9b;HG!#9bBP!#>x=!#[K'c!#[K1HH!#?0&HIO4SHJ!$2M&_!#6B2HHQH@O3O1SHKQG~Q!#5>2p+02^Q2^f\!$2z/1Q1!$0a,!/y+/SH!1=p%2!/~q$HK!$KE/!0q02!sj'd!u93M!yL0d!t%%N!0xD&SHOQ!0y3;!sz'f!tf1PO2SHQ!s}0f!s@%R!0yC3!#Xc$!yL6!s+-GY!}|+H6QH!#K</!zn$!#M'3GO!y}&!$Sn6g!tZ%UO2QGWO!$<b/aO2SH!#M:9GI!sz&!y2'G6O2QGk!sf/^O2SH!#Lr&!~=2!v#%!tK&Y!}}&O!$<7DFdO2SHZ!#Os1_O2SH!0@o3GX!tr&\!}W$J!}W-G4!$;~:G!$@+%H]!}J9G5!#D-H!&23&G!&23-H!%\s<H^!}JCMO4Q!#6C'!#391!z;+!-Q:/SH!v7$`!~0&O!$<n'c!$LD'!}3:bQ2^f`!}3/i2Y2B3pB112YSHa!0zr;!tW'!/R{/SHbO2SHc!xk0e!s@%d!~f%e!$K}$HfQ!0{%,!$$D$!wn6!s+-GH!{v,D!z@%!xy+H\!{X6!}4&gO2!y&'!|A2!xi+FT!w>&SHh!wA6HR!vw-!zvCQO2SHi!#9A%jQ!{~/Ek!{d&!sR'PO2SHk!tb1T!zM9FR!zMHFR!zM&FR!zM/l!zM=l!zMCW!#4/$!tm&!#>R&HQ!#>@'m!#KR%Hn!yh%G~p!$'x&_!yp/!0f@&jQ1@!sf$SHoQ1!yv/!0|`+HYO2SHpO2O1SHq!$Rp,SHrf0QHPQ4o!s+$pQHP!%6l/eO2SHsO1SHt!%6o+Hs!xz%u!%6rC3!,:G%Hv!vY&w!sl&Hv!%6u63!/ed%Hx!%6x5SHy!,'H3!,'K42Q11Q8NO2SHz!s:1LO2SH{!s:'8Q<cO3O3SH|!'\9%Q!0^T@6C!0^88!s8%f5!sM'A!0^%-SH!%Ri$H~!,+&_!,@;2!#3#'I0O3SI1Q!0rJ-!'\bC!%9w<!,&487O6O7SI2!0]4`u!ts$!0u^$VO2SI!'^g&SI4!t$a[Q5\Q!,/4+I5!,/4eI3!,/4+H!vwK!s}E6H!x1'SO2!t,%!&'x'!t,C!'a5fQI1!vE+6!sVA!yl%!'`j1O8SI7!0a:N!s+$!,0--I!s+$>!~$7Z!,FX%!{D,8f4O2SI9!%@I$!0a3$ZQ1Yf!20^$f7!0aF'Pf6f7O2f5O2SI:!s9'!w,$!+~c+Of7O!'b-,1Pf7!t</;!t,%I;!'b38000SI<!#u-=!0bF=!s+$>f!+f$,mO!+f$$SI=!#=o%!2+?$!s0+c!s0&!#5m%!s['!'NU$Sp!/gu&]p+02Fp!#wM&PO=!%C=M2O2SI>!$d>'!13<$H!%Kj&HRO2O2O1SI?!#?L$I@!#9k%HpQ!#9`0!#@O+!/xj0IAf!15`$IB!$e^-0!#FG+!15`'!s3%p!s3,p!1a2%2SICO6SID!tt1_!#G3-O1SIE!ts&FQ!15]1IA!sQ&h!tb%GO1SIH!%EZ'44!u70!/z,/!s_&i!s_%IQ4!15c2IG!s:$SIJ!tA,IIO1SIK!0SS-4|QIG!0z~$SILQIJQ55Q!13T$!tF'!--S/SIM!tI&j!13d%IN!#Wm+jO1QIMO2SIO!#=C/jO2SIPO1SIQ!#=C+I!1K;$IR!#=CD!,9W%IS!#=C$IT!sl&IS!#=C7!,bS%IU!#=C6IV!~A-!%MF2Q!0r\`[!+z-,]Q!#;J$W!#5-'X!#7N_IW!#<;/SIY!su,b!#5LO!1,i1QI8!#4m%Pf!xX0Zf!{J$[!1,wDQ!1,r&32O!+Pm%32O1f7f?O5SI\!~XM!s+$Y!s+$D!s2-!s+&!#a`%Y!{9&He!{J&]!~]'!#E?,Hq!{{&0124SI^!#D}$!#3[,I?!sd&_!#3C5IB!sd-!~u0!~R%`!sN'E!sk&a!~;,IH!s:$!s4'I!|~/!}S,!~q$b!s7'K!}x/5j!}K-cQIbQ5pQ5qQINQ1ZQ!}8/O2SIdQ5r!s5$!}i,!-85/SIeQIQQ!|v>ITQ!{|,!,|KT!1&2+I6!,zAIIf!t=&!1%v&QIZ!%UM0!yq%SIg!#::,!yt%WO2!s5,p+01XO3!ywM!v%GQ1!#IA@8!,Mo,!s/%9!s+$;Q6=O3Q6>!$?v$!#I3:!1#Ja!#A6$!0}1K!1#SD!0~iD!0},J!ti&!'~W'Ih!#Bq`!wO3I9Q1Jf5f!,?Y'f3f5O3Q6O!#4n%!0I7+2!0|jd!z,%f!z$,37!,Is-3!#=u%i!#5G,?p!0\>&jp+02U!0|vA!&Id1!0{Q=2kQ6R!~?,l!~?1jO!0ss62kQIjO!0{Z0O!0|^>2l!t30m!t31k!t39lQIkO2SIl!0|j833!#[9Ek!#[9'!#a9'bO2SImQHW!s;/fO2SIn!sh1hQH6!#`q$Io!#[d5!2K9%QH!$yw1gO2SI!'8?9H!#bG%I!&Yd1!#o%+p!1sA%Ir!$%H6H!+<b/dO2SIs!t23G!$6I%It!#a/0h!u'0FO!$z+N30O2SIu!$5r3eO2SIv!u\4D!tP&wQEkQH<O!$&+43!uF%!vC9!$5l%I!%w29I!%b^HI!%b^&I!%b^-I!%_@<Iy!#]`AHT!ur/cO2SIz!wD4L!u3&!&46/!{0$O2QH8!#e3-iQH1p!$j}$^ff!#o#/!0~G82n!|U0!-2B/SI|!|U9nQI|O!0~P<2o!sz/3!-,8/SI}!sz%!0~V12oQI}O2Q!0~E/37!}FEH\!}F+InQI!'A_/jO2SI~!x{4!#k+%J!+dp531!{4&I{!}91kO2SJ1!yt9I!+ye%J2!}9?GO2SJ3!}97Iw!t8/hO2SJ4!t+&I!&Nh5!tr+H]!}$Q4O2SJ5O2SJ6!}'2iO2SJ7!vG4!%-Z%J8!}'$W!}'76O2O2SJ9!v89H!&{%%J:!}-9J3!}-HJ3!}-&J3!}--J;!}-<J;!}-BItO4Q!#6Q'I!%MD831!zx/!}f+!||,m!||&lQ2^fj!||2!{z131!{z0!-EH/SJ<!{z%!1$B132!sW,!,vu/SJ=O2Q6mO3Q!1$C+!sP'!,]7/SJ>!yK&4!s5%?!0x]/!sZ'!,C\/SJ!z#'5O!0xm/!yW%AO1SJB!#Ry+JA!s[%C!#RyD!,mZ%JD!x/&E!sl&JDO2SJF!#R|5!,m`%JG!#R|6JHQ!#Ry8!+EODI!,jq+Ih!+AdIJ!#Ci'ZQI8f!uk$JQI[!#C,4SJK!#Bv'<!#Ps'<O1fI!#IuNO!0zx5J?!1#hD35!xH,!-,\/SJLO!1#x5!1#n2!xn/O2SJM!0zZ3!t=$!0{1$!$_F$34QJ>O2SJNO1SJOQ1hQJ!,?#$!t`%3QJO!tI8{!$T?&1Q2OQJN!{R%2!s?$SJPeQJP!{J&JM!zy/J!$&Q%!uW$!zb/5O2SJQO1SJR!zb-!+r{$JS!zbE!-/n%JT!zb&U!zb'T!#Z]7!2R&%JV!z_8WQJIQ!x{-=!x{+=O1fJ!x{dM!1$uC!xv'!,xP/SJX!s3,QJX!w[2!s[1UO2!$Z1'JRQ!vb>JUQJWQ!#TFA!#mLE1QI0O3Q6I!#qi+?z!,s},!&'+B!u|%1PQI8!u]-!#j5$!uD&!&'3%!wR+!-1FA!#TD04l!z=0!1'b5!|-55QJ@O2SJYO1SJZ!|-$!1I;$1PQJZ!wT/Z!wT;5!wT&SJ[!|C-=!so$QJ[O3SJ\eQJ\!0sH'!tI&6QJ!2N>$35O!1+f9A5!#QD-!%=V$J]!$qk'JG!$e}%!sw%<!tb,!+|4/SJ^O2SJ_!tc$!$Y+$J`Q?kf5!sJ/a!%?W$!$r+13=!#Ql$<O!%4E43D!$nS$Jb!%4E43CO2SJcO!$rF-J!0bL@3E!}j&!0bL+J!0bL=J!0bL$SJf!s4'!%=i<3E!tx&g!s6+!$rV2J!yM$>!$rV/3?!$rV/3H!$rV43GO2SJip+03;p+03:p+039p+038p!#gl$!sO'EO2SJj!#EZ8X!#AC&!#@d,SJkQJ!$/D'!u+$G!u<&!s'$m!t%,DO2SJnQJj!$rp'33p+03!ys$!x,$0p+02op+02n!#AW$!$i=$lp+02kp+02jp+02ip+02!#c'$p+02fOO!v2$!$rp$3=Q!0k={I!1+$<A5!$C7%;!v=/SJo!$z^0JT!{q0;!{q,!,9%/SJpO2SJq!{q$!+b%$?k!t/&<O!$o92SJr!{v4!,~t$3;!{v7C!wf&s!{v6BO2SJt!{v1u!{vAD!{v&v!{v,v!{v>v!${>'Jv!{s:Jb!t%+!{f4w!xR$!{f1>!{f1G!{f6FO2SJxp!{a6p!#5:$n!{Y9WO2SJy!{\6zQJt!{\0F!vt&{O2SJ|QJcQJn!{O,!{J=!#Ix%{!{JAp+02e!{O%=!{O&<Q!1+m}!z_&7QJX!#8K$6O!1+u6A5!%<~,!v@,3SJ}!$vG'!#8M$!#7q$!#8u,SJ~!#7q04!#7q5!$va+JbQ!#7?&!#5Z&7!#5Z08!#5Z7TQ!#5M>JjQ!#4n$JmQJn!s5%!#4Jx!uQ%Q!0k]uIQ!1+D8Jo!wV,!wS,TQ!#34,4!#345!w9-sQ!~Z'!},'!w90>!w91G!w9-!|xA!|K%!|3'QJz!|4y!uQ%Q!1+Dw!|-&8!#7g+!,}i/SK0!%gZ$1!#8z>>O2SK!s\0!1+j63!2t/%K3!#92/>!tI,!+ws1SK4f5!#9%-?!#:2/K5!#Ay8?!xs%>!#9%0J{!#8t+Jj!#8g/K6!#8g@!+st%K7!-3x$K!vK$K7!,x_$K9!#8m7K7!#Ae$K:!s4'6O2SK;!#8s5l!t5+27O2SK<!#8v-K=p+03@!#8v0A!#8v0J!#8v5IO2SK>!yW$!yT$p!#3A0QJi!#8v8Z!#AQ6K?Q!#B%'!tz%I!#8s$K@O2SKAQJxQJi!#8s+5p+034p!#4&:!{e&!{w-!{t7!{e%@!#8s%?Q!1,[~!1,[%!{b%U!1,V;!{W+=!zG1B!#AS1V!{G0=!t-,!,;h1!s?2UO2SKC!{W%!|]/!#AS$KD!{P4>!{P%=!{P2g!{P-n!{P1E!{PA!2{-%K!-<J%KG!z{$!3`%=K!-<%$SKH!s4'!#A?8{!t/+!#A?2KIp!#;<+!{G'@!{G1I!{G6HO2SKJp!{B6!x7$QJx!{G9Y!{G8K!#Ao+!tw%H!{G&LO2SKMQJjQJx!{G,!{B=!{?$!{G&!{B=p+02g!{G%?!{G&>!#A<}!#84&9!z/,9!#840N!#843!{X%K2!#<j5!#7g'K4f4O2Q!#7/24!#7/5!#<|,{Q!#6o&!#53&!#<|/A!#<|0!#53'TQ!#4~A!#4T$!#4<&QK?!#4=x!uQ%Q!1,n~!we&U!1,i8KB!#AF6VQ!#3#,4!#3#5!wH-gQ!~g'!}4'!wH0@!wH1I!wH-!}#A!|U%!|='QKK!|>y!uQ%Q!1,iw3!,yDBIq!$%/4oO2SKO!#u`,v!#rN$KPO4SKQ!sO+33O2SKR!#r}2J!$qL%K!2a153:!}W%TO2QJ!2a4034O2SKU!#sy8J!,\$%KV!#w3>PO2SKW!#5f5X!%8Q-Is!sr&Y!tL/!te$Z!tF3I!&\X%K[!#wX5!uB&\O2QJ!'^L$K]O4SK^!#waJ=O2SK_O2SK`!#wa03!u+$a!u|4!%:/%KbQEkQJ!,H|$Kc!s}3?O2SKdO2SK!%?T7hQI!%}_%Kf!#wg8KW!#wgGKW!#wg%KW!#wg,Kg!#wg;Kg!#wgA!tp,z!tp&!zW/30O2SKi!uD4n!sR&j!#x>8!,xa/SKkO2SKlO2QJ8O4SKm!#xG'36!#xG$35Q!3FX-Q89Q!1+H1!xP/KcQ!w,2!vt2!#4i$!yB&nO2Q!uJ$KiQ!tI%SKoO4SKp!tO%!sY&!&x:0GcO1SK!'m^+2SKr!tv5O7SKsQ!1+=1H1!1+='8FQ8H!,uB1s!%#u%KdQ8JO3SKtQ8OQ8SQKnQ1!,u@?!1%sEJ8!#3a'KiQKjO4SKuQ!~@+!vE2!~}%;!uU%v!vE&!xk/5O2SK!'>`9!#4i'lO2SK!&h@%Ky!#32>QO2SKz!#325{O2QKPO4Q!}6+Kb!~[6!tx&|O2!}?+}!$';L>O2SK~!$5=&!#6B'KS!~7$!,+|$L!18123@O2SL1O2SL!$5$0!#5l1!}W,z!}~Iz!}~'z!}~-L3!}~<L3!}~BKYO4Q!#6L'!#6;1JpO2SL4!#64%SL!,w%&5p+03!,w#&H1!,w#&3!,w#%tO!,w#2K!tu$6Q8dQ1]fsQJD!#JH+KnO1SL!1sj2!$AB%!,v{$!/qJ,KlO1SL8!sT38!sT:\O!/r-4g!sQ8!sC&h!sC5!/y#0!sC<k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!/y#/!sC$1O!/y#,KT!ul52z!sn9!/xp%!s@%Q!/xphL9Q64QKnQKtp!3X<$!/x`2L!&q\$97QKt!}v$PQJDQ!0m+'!'1Z%K!#lA+!$dn%KdO2SL!/S_$O!%[4&JD!0;w$KdQ!0l}%!0;w$!$3h%!0;w&!s5$!0ls%!0lh&Q9=QL6O1O;!#Ga-!#=+&!#<]6!%QgH6Q!0[^'L!,GV4L!&n~&L!&n~$L=!%QA/!+2\$!%D7$L!,F{&9kQ9lO4SL>!%Q%;KQ!#9H/!#AK<!30@$L?!#H[+KUQK]!#:e$KoO4SL!$=e$!sd'!%C_,!#?v/LA!v?5!%CK1L=O2SLB!%CK1KrO2QLB!%CK2L!&nHA!us$O4O2SLC!%CK-!s^$LC!%PwJ!#?u19b!#?[&KwQ!#=d0L0Q!#<b@!#Cl$!#>S$LD!#;I,!#:}$SLE!#E:$7Q!vJ%6Q2^ft!#OV,!':V0KlQ9tO3SLFQL?!{l&L!&s''PQKk!#FQ,LGO2SLH!sP9!|>&l!#@u0QLHQ9vQKlQ!0[:,!s{/O6Q!/QK%!uX&O1SLIQLG!yY2P!sY'!#A{/LJ!/Q`%LJQLGQ:i!#HY4!#UK+O4O6!0\J/3@Q!z6'!yo7!%Nn?!%Xi01E!}T:!sD+!4M0$L!'v@,SL!0q}3!s$3SL!0r5&L!0r5$LNQ!0\=:L!0r00!~20!'vx&:0O4SL!'vB&!}&;!s%$G{O1SLP!tZ+2SLQ!vA'Q:7fs!-]k%JD!-y8$LRO1Q:;QL?O1O3SLS!#JM,LT!}X1NO2SLU!}X2LAO2QL!0qO3LN!}XB!'uz'LV!}X0NO1QLVO3dQ!0Zy/!#KQ-:AO3SLWQ8OQ!0Zc-L!%lV$LSQ!0Zc=!~=>!#5^7;!#5^,X!#K<+!~_-!}p,!to%LA!#Ep2!0Zr4LTO2SLYQ:F!#Ep'L9Q90QL8QLWQL?!#;U:8!uY$!0PN$LW!#f;%?!/]a$LZQLR!~@'!%}6+QL:!0PF0LZ!#;M-!0PF+!sn&!#;M,!0PF'!0P;-LYO1O;Q:M!u1-!t}$!0P3$JF!$~@$!#=>%:NQL!,5/$!-xr&Q:OQ1]ft!zG'T!-es%SL[Q1oQLXO1SL\p+01CQ:RQ:S!sT%J!0Nv,LD!#A64!#I0$;O!#AS1L4O1SL]!#Ad3!sT9K|!#B75g!sQ8!sC&h!sC5!#I01!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#I00;!|P'!u^'Kv!ul52z!sn9!#I0&!s@$!#I0j^Q90QL]Q:VQL!2k=%B!#4^5]O2SL!'Tj%!0Bo,!se$O2QL!,'w$!0Bo&L]!u3$!0O_-ftQL[Q:Y!t4$O3O2Q:ZQ1]fuQJ!0i:3!$/;'!w+7!~~%!sC:J^O2O1SL`!wb4!s\?!$TY'!xD8g!sC?!s`6!#3=1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3=0<!#3=2!s`%2y!u{>2z!s}9!#3L&!s@$!#3LjaQ90QL`!uK,1!$P1/UO2O!}N$bp!1D$8L`O2SLc!#3f4a!#3f%c!#3f0!%h:$!0OW/fu!#?o&G!-~d&:YQLbO1O3!s:$_!st%QLbO3O4Q:`QJV!0?0>KCO!0?}<JV!t3%2Q:eQK3!0?xF!$85$!v%&!s}%SLd!0?s3K3!t$$QLdO!0?s43DQ!0?h&J!/sn%Le!/xo$3D!0?c+Q!0?^'Le!s_+!0?^':lQ!0>y=K7!s~&f!0>l7LfO2SLg!#G-%!/Ch,!$/n$!sa%h!v$BA!v$+SLi!v',jO2SLk!/D?-KGQLj!u~&SLl!/>K@Lk!tV-yO2SLm!sK/LjO1SLn!/B-dLhQLm!skcKFQK!/Zh&KFO2SLo!/sw-LjQL!09d&L!4^n+!s=$!/EM32O4QLl!/EM+Lf!v_&YQK8O2SLp!/EMILf!xp'!/EMeK7QK7!uX'7O2SLq!0;z4Lp!/EX43!,pj%LrO2SL!/Px&Lr!/EX$Lt!x|&uO2SLvQ1XQ!sJ/!/E[-LwQ;<QLsQLu!sJ1=O2SLx!/E['LsQLs!/E[%Ls!w3$!s1%QLs!/E[ELtQLx!ykdrQLr!x_'!uo$y!/E^:SLzf8O4QLw!$iq/CO2SL{O1SL!%9_&2vQ!s7%}O2SL~!/Ej@3E!}K,M0O1O1SM1O2SM2O!'lV,M2O1SM3!'lYE3O!x4%M!4[j$SM5!sl&M4!$ji7!'m0%M6!$ji6M7Q;QQ!06`0M6!06`43Q!$-V$!$jxL!/X^ELhQ!06D2LhO2SM8!/=</L!0db$;W!s0%!/pu&Lk!s_%M8O2SM9eQ:jQM9O1SM:eQM:Q;ZQLf!#6-AB!#904M!xb$GQ!053$Q!05-'!}y$!sA%9~O2SM<O!05-0LfQM;O2SM=!sO+!05-%M>Q!05-4M=!u5%LgO2SM?O2SM@O2SMA!05-&M>QMA!05-+L!'r8&PQM<!xh&B!t8,iO2SMC!#bQ&1Q;l!t_$<!04c,MCQMB!#:r%G!04c5M@!04c+M?!04c/Q;m!s\%LfQM=!04^&Q;n!ul%!vP'!03,&f|!#3_&9O2SMD!wC9C!wC0SME!#4Q$!04L$KE!3s<$C!02^0f|Q:8QMDO1QMEO3!sP%!tE+!0/<%p!$Jo$!{\$!#<$%MG!tR9D!tR2H!sb%!04G1JxO!$Ft-MIf1!tj7}!tj$GO1QMHO3Q2iQMIO4Q;uQ1]f~!tj,!4>i%MJ!tj&KQM1!s>%!04?&3J!$D]$ML!tS,K>!tS1M!045$CQ!045<3K!sm&N!04503K!tP&O!tP&!/wm+M!/wm,MNO!/\`5MKQM3O2SMQ!#?7-1PQMJ!$I\$MR!sG$!#9D$M!/waAMQ!sd,:yO2SMT!sK/M3O1SMU!#;{dMKQMT!skdJQM!2y`&MJO2SMV!#?B-M3QMU!sE'U!#?B'!s=$!04;7M!/xo,M!/xo/MO!vj&!vb$X!#?MIM!vh%O!vh&Y!ufdOQMO!uG'OO2SMZ!/xz-M[!/`%%MX!#?S5L!yz&\O2SM]!yS'\!#?S$M^!y5&_O2Q1XQ!sG/!#?P-M`Q;<QM]QM_!sJ1=O2SMa!#?P'M]QM]!#?P%M]!#?P'!s=$!#?PEM^QMa!vLd\QM\!vL'!ul$b!04>?M`!#?M/GO2SMc!#>R/c!}=$!#?D@I!#4p1!v|$!++q/M!++qH3!++E$SM!++q/M!++q73U!sR&g!#?;5Q<FQ!00`%3U!$~@M!#>pEML!#4w$MK!#4_+K!s9&LO!/U30M!0B&%W!s0%6!sl0!#k?$MM!#UV%!sv'MQ!sn'!#7~-~Q:8QMKO1QM1O3QMLQMMO4Q!00d&1@QM!/nT83F!#D%,h!wf%i!#6~$!00_&3F!$Mi$E!00_$!#7t:!sQ$G!/s@03FO2SMjO1SMk!#>W%\!#7v%l!v=,l!00e13!+SM%!zy$!#7}-!/m_,Mi!#AA$mO2SMn!#85-MWQMm!#8&'o!|dBn!sY$Y!#7w/mO1SMp!#7we!t$$M[QMmQMp!},'p!#6t+mQMp!00e7Mo!#6t,l!#6t/\!#6t%qO2SMr!#6tJl!wB'yO2SMs!#3NhMb!#6i/t!00e%Mr!#6i5M!}D&!u2$v!wq'u!#6i%w!wt&x!#6i%!sG-!#6i/yQ;<QMvQMx!sJ1=O2SMz!#6i+vQMv!#6i&v!#6i+vQMv!#6iFwQM!0kdcMuQM!0jZ&!ul%{!00}?My!#6i/HO2SM|!#5z/|!#6iEJ!#6i1}O2SM~!sm0~!#6iHT!ww%N0!#6i-N0!#6i7V!sR&1!#6i7lQ!0%'0N1!0%'23!42+%f!s2&!sz%!#3N-PO2SN2O1SN3!sY,p+02I!$Y,&34!0%4A!#7nQ!#5Q'!tV0EO2SN4O1SN5O2QM!te$!#`O&MP!0%F,3!+tq%!#8<-h!#8<'h!#8<&!sc%Mn!s[2!0%F01@Q:8QMPO1QMiO3!#7<1O4Q!0%A4Mq!#33&}O2SN7!$i@7M\!$i@$N8!s4'6O2SN!$r<7p!#Ae$lO2SN:!s6+27O2SN;!$iS-N<!td$!$%3$Ml!ze9G!#9k+N!1d=$N>!sx%!0%<&!#9\4X!~N,1uO2SN?!#3I&9O2SN!4r4+N@!0%<+NA!sY'!0%<6M!'37%!sc'!sT+!0%<93M!ux&B!sY1!sA%!0%?CMl!#:^+N>O!{5$CO2SND!#:^/qQNC!#:^&NE!#4Y@ND!sY$s!s@/NCO1SNF!#:^elQMsQMtQNCQN!#c7&!t#$!#:^$!s=$!0%?7NE!#:^+!w`+YQN?O2SNG!#:SIN@!xO'!#bpe!#75$M{!0%?4NG!#:M5!,9\%NHO2SNI!yo'H!#:M$NJ!wc&K!#:M$!sG/!#:M-NLQ;<QNIQNK!sJ1=O2SNM!#:M'NIQNI!#:M%NI!#:M'!s=$!#:MENJQNM!v>cNHQNH!xQ'H!0%?ANL!#:J/IO2SNN!#9[-NN!#:JEK!#]p1SNO!sj0O!#:GB!#IQ%!sY&MgO2SNP!#:=5W!x;&Q!#:=6=EQ!/xx+3WO2!#9;i!yf$MqQMlO2SN!%P`$!~a$;UO2SNSQN7!#3h0N8!sR&T!s4$SQN9!sG2:!sG&U!sG';!#3u/!#9a,N=!#9a&!s0$!/y+&!tU%ND!tJ1!t?&D!t?1!t4&D!t45=OQN<QMlQNC!/y#'!#8D%!#:N%AQ:!uC$1QN>O3O3Q!/xz&3F!$,;$:8QN@O1SNV!y19H!#@U0NWp+01CO!/xu+3F!t9&BQNVQNWO!/xu'1C!#xZ%N!/x@'MdO3Q1DQ!/xk21D!sQ&M4!sQ+}!sp$2!,}Q&!tf&c!zn&O2SNX!{-8!$H7'NYO2SNZO2SN[Q!'-R3!#??'LO1!sh,!+0&/SN\O2SN]O2SN^!%SF&SN_!'-T3!tc'!$A1%!tB%!/QI$NaQ!sW?NY!sL%b!sL$dQ1AQNbO2QNaQ9EQNY!ug/!,}v4NXO2Q!t7'c!2=Z'!t$%`!'/],NcQNb!'/]+N[!s5&!$L,$NXQNZO3SNdQ9J!s4&!sb-dQNb!'/?13R!$CG5!s+6hQKi!$f]$Ne!$th33AO2SN!+#W'!$g>+37!&bw&N!'r,-!#Cy$h!t03!sE+;!s\+i!$Dl8L!{2,!$n{,KU!s\&j!$i80FO2SNk!uL9!sK+=O2SNl!sg&!'~`0!$i81bO2!%mN6!sy56!u=+!/Tj-3CO2SNo!tW<9!s\+p!us1h!up&!uk2!3m_%N!+0V%SNr!$j'J!+K8$Ns!$uZ1DO2SNt!tn<:!tn+uQE!3%&,KR!s=&v!tU%w!t=3QO2SNxO2SNy!wRB<O2SN!$t8%N!%vf0!~H+O2SN|!v#0!+'e%N}!uC/BO2SN~!t8<8!uC'O!%t,0N\O2SO1!t-0!'u]%O2O4SO!4l?%p+03HQ!$Oq$GQ2^f2!$S4'9NQ!2C`1!w`/NwQ!u}2!u_+N^O2Q!u<$N~Q!t71!uz&!$[U,!$QI/!sM%!tV1O7Q!2C91LQ!2C9'9WQ9Y!'+JSO2!~`+N~QO0O4Q!|m+!wu3!}h'M!}h/N!/yL03GO2SO5!t>7!wq->O2SO!&'6%O!-Ks1!}W1c!}W9NgO4Q!{?+N!3-I53M!|l&N!4uz?!|X5!/cc$O8!|X%!#50'NiQEkQ!#4=-!sY,RO2SO9O2SO:!xu1mQ9bQNnO4Q!#3''!~h3!vs0!#;&'O!#?;$N!+<?-3IQ!yR'!/qr0!$^61N|QO1O3QN^f0O5Q!07&$2!||,p+03KQN\!06{$N]O1SO<f5!06e03KO2SO!0G[/O=O1SO>!#EJ@!#X2%!s\&N1!#X^7X!#EG$O?!#EG6IfQ!&=E0SO!&=E/S!#X#$9!%lQN!#=[%O<!07j&=W!0,r'O<!0,r-!07@'Q!07;3!wi$O;O2SO@O2SOAQ=`O2SOBQ!#@U$!0-w44!06^/!04ECJSOC!#?{2O@!05i&!sB&1QO@Q!%kQ$!t?6Q!05_X=kQ=lQ!02~'3QOA!02~4O!/m}$Q=pQO@!02y6OA!02y+ODQ9:!u4+6!t}93QOD!02y`3QOB!02yQOAQ=rO3SOEQ99QOAQ!02k1Q!02f$3QOE!/yn,O5SOF!tX0OFQ!02S/3T!#6c;!~X&!%85+NoQNpO4SOGQ!#6&'!#@71!~w+N!#6l/n!#6l0HO2SOH!tA7!#6l,?O2SO!&w@%OJ!#6l>d!#6l8O0O4SOK!#5c/!#6o4!+L@&!#5z$SOL!#6r=Ny!&oZ$OM!#9e/Ek!#9F/!#6`+SO2SONO2SO!'J@0O!-914c!vS+!v`0!#6Y+!#8/%Q!#9=B!sO%QNvO4SOR!uJ%!#=,%J!#70%IQ2^f4!$jsD!#=x&>GO1SO!,/`4O!,/`&OUO2O3SOVQ8:Q!0,P-!$ij-O!,/c%SOWQ!0,:&O!-2z<!y{2>Q!y\'OHQ!wk'!uO,!#?}26Q!'9Z,OYO2SOZ!uq5O7SO[Q!$j$-OVO2SO!/Wd&!#@>&O4O2QO\!$j$2OV!$j$@O!-2j'O!#~X$!$j$%!s^$O]O!0+o34!~K'Q!0+oTOW!%6UCNv!~%,tQNu!vk%!zQ<!zD$O!}~0!3I703IO2SO!|:7!}~/@O2SO_!}~&`!}~?e!#Al9pO4SOa!#Ch<h!tw&O!#C`+!}{>O:!}{&b!yw0Ek!#4U/!}{,T!}/%!-2m0!#4?1!}x+O!}x/O!}x1d!#4F,!#4C;!sL%QNjO4SO!2Xo&5p+03K!y3'4!$nD'J!$nD$5!$nD3O[O2SOf!0,7$OfO1O;Q>ZQ>[!#?9%>!6+d&AQ>hQ>!-0$23V!yZ<!u'&j!y`,hQNiO4SOgQ!xy+OJQ>t!u^$!yD/JO2SOh!sz7hQN!'Uc%Oi!y7?f!y7:!{0$!#:0:!y4$!52^&!xQ%SOj!y7?O!#Gk$!|&/Ek!{c0!y4,!#oU$O!#U20O`!y49P!y4/P!y41l!{T-!{Q<!sL%!{J+SOmO4SOnp+03LQ!#58$KQ!/k9?!'KG16!s%93!0>j4Oo!s95p!#8N&p!#8#$qg0486SOr!'XE5!sf$!${T&5Q>DO1SOs!/a+%!s/$!sj%tO2SOu!#8e<!y}2~!y}'OhQ!xD'!v4%v!v4%!#8h4!ut%GzO1SOwO1SO!2[P'SOyO2SOz!vf5O7SO{!#8x0qO2SO|!#8x2ZO2QO|!#8x3q!#8xA!-3>'O}!#8x/qO1QO}O3dg048bSO~!#S$+!xe'!~t&ZQ4W!vf$@QOtO3O3SP0!u>7O2!si-!vB&!sPBO{O2!#TQSN}!#3%+kQN{O4SP1Q!~^+O`Q9b!{S$!#3%-KO2SP!&Sz9N!%Q1%P3!#3%>g!#3%9iO4SP!#;6=hp!$$?&!#;-'SP5!#3+>!,ta$SP6!zO0Ek!#5N/!#3/+VO2SP7O2SP!0Mq0Oi!#328Q!#32-!+`'/SP9!#5OF!sL%QNnO4SP:O4SP;O4SP<!#Ai$M!xc&LQ!/l:9>cQ>cf0O5!'R3D!xF2?Q!xF&SP=QP2Q!ve'P<O4SP>!tL$f!tK?5QP0QOzg049nSP?QOYQOyQOsQOt!#tz%!}^$P@O5O4!,v8'C~Q>c!'s\%9lO2SPAO2SP!#RF&!,bK0?!'MP/SPCO!'s+-!0%B6A5f0!sZ1DQ!s]+!,b#3>b!sR1EO2Q?CQ!0#43A5Q?C!sQ/QPE!,ay5?CQ!,at$!uJ%F!sP4PB!s5&!,SL$>c!%8S$PGQD>Q>c!%7R&!tL+PGQPE!#>42WQ!wd&Q!#5Y$!we1!%@EE6!#9V3!s%$>DO1SPHO1SP!,0`1SP!-,j4PK!#9L%PKO2O3SPL!,`X/!5[K-P!-,<0!#K4-P!0Q^&PM!%A+$PN!#9J5!z_%!s2&!~|7PC!~m+O4SPO!{-,!$+h&!#9U1EQ!#9E+O2SPQ!{N7!#9?/PLO2SPR!#9?2zO2QPRO3dSPS!#9B/PL!#9B&SPT!#9E8P!0Q0'P!0Q0/!sa$PU!sa$V!#7xTn!#7x'O5QNmO4SPW!v^,OiQ?dQNu!vH%X!#7{+!uV$!4f$9N!-D3%PZ!#7{>h!#7{9{O4SP[!#6~/9b!#6~%!#7a>k!#7a%\!#4f/Ek!#:-/!#7a+WO2SP]O2SP!sw1!#:$1!#7a'R!#7a-R!#7a0_!#:/,!#:+;!sL%!z6$SP`O4SPaO4SPb!#7a$NQ!yl%MQ!/`m<D;Q?P!~b$QPC!'iI/3WQ!zz'!z[7!#UdB6!~D76Q1kO1SPc!~%3!/,f4Pe!~<'e!}U%fQ8:Q!3k0-!,;x'1KQP!/,;%SP!3kN'}!sD'lO!,^m,sQ!0sV%!#Dt$PhO5SPi!~P0!}s%!x-0!#=Q0OO!yQ&SPjQP8QP;!s3%k!~H9!~K%wO1SPl!~P/m!~P7SPn!~S1fO2SPo!~S2PQO2QPo!}V$p!~S1f!~S,q!~S:i!~S+!,~e/!sa$Pr!sa$s!#Vo1!%@$&2{!+,s+Ph!#Dl$!%fO&ONQ!#Vx@Pg!#Vx1PXQ!~N+!}U2!{L/A5Q?b!~12!wG'uO4SPvQ2^QPb!#R_&N!t{&PQQ4XO3SPw!{l'O5f8!#Rb3PnO2SPx!%`r%7!$dF/ONO1SPy!$bt,PzQ64QONQPtf<Q2!%#u2P!&qJ$97QPt!sp$PQ2iQ!%Vl2P!%Vl32{O2SP{!#mH%!#54&h!%BE$2{Q8>!w6$Q9:Q!6Z0%O6g04;7SP|Q2iQ64Q;4O3O5SP}!%Vj$Px!%Vj0WQ!z_'!z87!~,FE!s+1!s/$9}!}o5~!s94Q0!~&&Q!,}y$Q1!~&3!,vR-!sg$!sM$2!~&3!%#o$!~&'u!~&'u!sU%3O5SQ4!~&<!}c%!z>/OiQO:!#GC'P!0G\+!#=F7!}t0Q5!}t8Q6!}t0Q!sQ$7!}t3mO2QQ7O3dSQ8!}t0Q1!}t+Q9!}t9!uW$!}t$Q:!}t/!sa$Q:!sa$;!}tFQ!$H>$Q<!}t'9!}tBQ2!}t+!}#%!~$0!#;h0Oc!#IP&Q=QP^QPaO4!}T4m!}T%Q>!}T@Q6O2SQ?!}T,p!}T-9O1SQ@!}T,!}Q$9QQ<f=!}Q5Q@!}Q'Q<!sm$PQ2p!}Q4Q!/Os'PQP!1v/$!}F,n!}F/Q3!}F,uO2O6QP|Q2p!}A-QA!}A%Q?!3Nj+Q?fQ?!~T$!-}-/!3;e%!s4,!{9%BO2SQCO2SQDQ!#Ke3?k!#5n1SQE!#Ke1?>!#Ke2!0:'$!sZ/FQ!s]+!0:34!#Lm0QG!/uJ+PO2SQHQ4oQ?>!-@N%R!-@N8?kQQH!sn/QQG!#L&2!sJ%QC!sE4QD!s5&!-o<$?P!-}1+QBO3SQIO3SQJQ@9Q?PQQ!3Ok-QJQQG!#L&2X!{&6!zc%!{603QOO!#BZ'P`!{2%K!#B6&!~\%!#B60!#LeE!#6@16Q!#LU3Q!3N^4Q!%[O&Q!%[O$QN!-|Y/!#L:-Q!%[O&PMQQBO4SQ!-RS<!#H`1!#<^$QE!#V'%O4QPYQPu!#GC$!uo,!#@j5!s%$7@O1SQPO1SQQ!#5|-R!vF5!#LD1QNO2SQS!#5y1Q5O2QQSO3dSQT!#5y0!3N,+QU!#5y9!%[_'Q!%[_/!sa$QV!sa$W!#LDTg!#LD+HQO7O4SQ!#@N-3Q9b!#\,$Q!&1l/MO2SQZ!s}7hQN!52l%Q[!#LD>i!#LD9m!#cT$!x2&`!#Aj2@L!sW3!#79%\!#La=P!$27%!y2/Ok!y&'!#L^1XO2SQ]O2SQ!|L2ZQOcQN{O4!#CZ;!#Le'S!#Le-!#Ca,O4SQ_!z5%OQ!y^%NQ!/n-9!~y&cQQIO3QQE!-{70P]!0t]3!#@b,;^O1SQ`O1SQ!2]m%SQb!#??%Qb!}$%cO2SQdO2SQeQ!#7+%BQ1DO1SQfQ44QQfg04<?SQgQ1]f9f0Q67!vL&DQ:7!s8$:CQ67!xB$HQ@e!#5L+!wl1SQh!s/'iO3O!2?=$!t7$j!+0W/0!t'-!$KL%O?Q2vQ:aO1SQkO2O1g04=?SQlQQhO1SQmO3SQnO2SQo!$0_'Qp!$0_1p+03WQQ!#sb$!sD&<QQlQQEO1SQqQ1<Q2:Q!um'Q!uh&!sf0X!vV%2SQr!u~3QQr!0cf%!uF4QoO3i2Z1l!ti$ZQ2j!&yT/!t@'f!up0QrQ!uN%s!sy;!u_%g04>?SQtQ1<!sb&8!$OM&QQQkO2SQuO1SQvO2!sC%!v-2bO2SQwO2SQxO2QQq!s%$t!vW$<Q1D!%8y%Qy!sc$O1!s,'QvQQx!#<A%Qy!sL'z!sE&!%H-%AQQxQQvg04>\SQ{QQuQQw!%5+%!s2%Qw!%HW/W!|K$a!u-&|O2QQu!%4c%W!s>&3O4SQ}!s\&!sh%!#d>$!u;%~O4O6O3O4O8!s>$<QQqO2O8!{@$!v=&QvQQqO3SR0!s6&x!s6$!'t$%DQQnQ1D!w`&!wX$f0O2SR1!we,:!1L'&!u+$Y!$:s$R2!u-$O1SR3QQl!{n-v!{n0R4!%ZJ$!x0&QQ2d!z-$oO2QQs!&{>,!z@%!tn$67O4g04?gSR5!s;%NQ!%RQ2!#Yo'O!%Rn5!$mX$!sC;!#ZG/!$V\%!%SX3!sh@h!sC>8g!sC?!s`6!%[31!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!%[30R!#C=$!u^32!t|/SR6!sF4z!t$9!%[6&!s@$!%[6iR7Q:aQR6Q67QQxf!38=5R6O2SR8!$-6%!%Zo+!s`$O2QR8!%Zo+67O2SR9Q2:!s4%Q:VQR6O1O3e!#7B&vQQxQQ{QQwQQu!#7=&w!s5&Q~!#6b&!#7O$}!#6W'<O6!#>12Q!/+q%SR:g04A9SR;!s:%!$DX3P]O2SR<!#<v%SR=!%v\%!#=0%6!#<q58QR=!#<\1!s9$R:!#<]8!sL%R0O2SR!0%8&!sy4Qe!sy4Qe!sy<!sn%!#U3%!1Po,QcO3SR?O3SR@Q99QP]Q8>!s<$!u@'g04BESRA!u?&@Q67QR:O5SRBQ!tl/!s5$QQf!#O7/!#mG6!#Hg1!#EO$Qh!#jm%O4QQZQ!#G,&Q_O4SRCp!#E?;!#^Y<!#^e1E!s/=!#Of&!#E:$SRD!#OG,R!0&33!s$3SRF!#Oj%RFO2O3SRGQ9{g04CTSR!/</'!&+@,R!0%r&!#P24!tI$2O3QQcO4SR!0&5&!uw'!zH&!#^5,!#O7/RJ!v>'QQn!#^6,RK!#O;/RGO2SR!0%;2QRO2QRLO3dSRM!#O;/RG!#O;'RN!#O;8R!0%A'RO!#O;-!sa$RO!sa$P!&'w19!zL&Q]QR?O3Q67QQi!#@H%!&'dF!s+/O0!#Oe+^QOJ!y[%!#L^'!yy%R4!#st%!#Og-NO2SR!0%/9N!4_t%R!/J_1!#Og0j!#Og3SRSO2SRTO2SRU!#QC$RV!#U#5!su%A5!#B=1!#U<'!#Op>^!#Op%!|W-P8!|O&SR!-{Z23!$m'$R!+kE0Q[QOk!#xQ$RY!#Qc;!#B9'!,d%2!#Qj&O4SRZ!#Os$P!xB'R!#au$R[!zw%!&/M9RKO2SR\!$@/$R\!&,N,9QO?!#;j2!#DL$S!#</8!#DL$!sC;!#R-/!#DL?!sh;h!sC>8g!sC?!s`6!#DL1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#DL0S!#8R$!u^32y!u{>2z!s}9!#DI&!s@$!#DIj]fF!3a\-O!7-@+!#Xj%NQR]!u;'!&8W-:QR3Q8iQR4O1SR^fH!&8D+:QR!7e=2!#3+%T!vg9!#3+$!sC;!#5?/!#3+?!sh;h!sC>8g!sC?!s`6!#3+1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3+0T!#3+>!s`&SR_!sF4z!t$9!#3/&!s@$!#3/j`Q:aQR_Q:VQR^O1fG!#PT5_O2SRa!#PT4`!#PT%aO!&+E-R!+mm$!&9,/:QR3Q:Y!t1$!&9,,!5Yd%3!7tT$SR!'Ur2!#3e%U!wH9!#3e$!sC;!#3e&UO!#3eB!sh;h!sC>8g!sC?!s`6!#3e1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3e0U!#3e>!s`&SRc!sF4z!t$9!#3e&!s@$!#3ejdQ:aQRc!tL,?kQAN!#LG/1SRefH!#3}5cO2SRf!#3}4d!#3}%f!#3}0!%iv$!&9D0;!#k>%Rb!#k1%Q:YQR!7ei$RbQ:_!st%QRe!&9D&!#4?$[!#4?%gQ:dQQkQ!%~W-!uA0l!uA1!vs%!&9^3Rg!tM%2Q:!&7p&\!t0&h!t0BBC!t07SRi!&9i3Rh!t3$QRiO!&9i5]QQ|O!%w{,]!tN$!#pG$Rj!#pB%]!#pB+!&9s+Rj!si,bO!&9s467Q!3Qn63`!uX&k!t3&l!&:$7RlO2SRmO!&:$6!sn%!6X_%Rn!sn&o!vJ<CY!#pF0p!vM,qO2SRr!%U3-1PQRn!%Vs$Rq!vP&SRs!%OG@Rr!sa,!sC-25O1SRtO2SRu!s>/RqO1SRv!%S:dRoQRu!skdn!uh$d!xC$n!xk$QRt!3HdRaQ2!3IQ&25O2O<SRwOBQRqQR!30F&!uh$!yS&qQRv!&;17Rs!%W?+R!%jw/Rk!t$%2SRx!%WGIRl!s_&Rt!w3fk!tQ$!uA%k!vF+Rw!&;6'Rx!%WO5!82%%RyO2SRz!y|&Ry!%WO$R{!yw&!};$XQ!sG/!%WO-R}Q;<QRzQR|!sJ1=O2SR~!%WO'RzQRz!%WO%R!/uM$!s1%QRz!%WOER{QR~!vFdyQRy!vF'y!%WO=8O4QR}!%8B/\O2SS0O!%8B,S!~y%!%WO-!~:/D!#{Z0S!#g3$S!s2$3!sn03O1SS4!%jwF!-$i%S5!%9?-S5!%9?7!,g>%S!&:w6!+Q@[!3N8+Q!3N3Y;KQ5\Q=!3/?+!+R-IS7!u'&!3M?3;S!}4&O!+R=6S8!%mV-S!2kH$Q3fO!&=S+jp+03H!&=Sp!#8C$67O1SS9!#971oO2SS:!%Yk+QlQRpO!,:v$D@SS;!s5%!%}i&Rr!sd%S:O2SS<eQ:jQS<O1SS=eQS=Q;ZQRl!#9Y<s!#<}7S>!#;8$!3Lh'QbO!3Lh4EQQ`O1SS!10e%SS@O2SSAQ!3L^7SB!&>Q0R!'_P&`!$0R$SC!&>Q1RlQS>O2SSD!sO+S!-o/$SEQ!&>Q4SD!u~%RmO2SSFO2SSGO2SSH!&>Q&SEQSH!&>Q+Rl!xU%1PQSC!s1$SSI!#>%+PQQb!s<&JO2SSKQ!3LT33f!$9\&SSL!t}$C!&>o,SKQSI!#?n%`!ss&!&>o-SG!&>o+SF!&>o6`!sz$DQSB!&>o'!v2$!v&&B!&=P'B!#6S%QkO2SSM!#3q3K!xR3SSN!#80$SB!$MK/!sY$p+03]O2SSOO!&;y-SPf0fH!&=K1BQ:8QSMO1QSN!&?7$SP!te+CQ!#A&'b!#3t%!$6P%SR!tr4r!tr5S!s`%SB!81J4p+03_O2SST!tr1Uf1!tr4C!tr$RO1QSS!&??$SU!&??'D!tr,c!tr&V!tr&WQS!~^$cQSB!sI,lO2SSX!t]6!{&$Y!t]1Zf2fH!#E,:p+03d!sw&[!&?I1!-;d%S\!tZ&]!#Cm'S]!#EM+S[O!%rj5SWQS4O2SS^!#DM1SV!#54$S4!#DM&S_!#<E@S^!sa,RtO2SS`!sK/S4O1SSa!#@0dSWQS`!skdV!uX$d!}3$V!#@u/QS4QSa!sB'!#[@&1!s=%!&?C7S_!#CT+!wD+Y!v%$!%zy%S!x_$c!#CWIS]!sb&!ve%d!ucd\!tW$!uG%\!uc0SSe!%v&%Sc!#C]5!-Kx%SfO2SSg!yJ'f!#C]$Sh!y/&i!#C]$!sG/!#C]-SjQ;<QSgQSi!sJ1=O2SSk!#C]'SgQSg!#C]%Sg!#C]'!s=$!#C]EShQSk!vIdfQSf!vI'!ul$l!&?@?Sj!#C`/`O2SSm!#Bp/m!#C`@h!#4y4nO2SSo!sk0o!sk$!#CZC!6DR%Sp!#CZ/p!#CZ7!5ud%Sq!%Us61!#CW?!35xV!3L-$!#C2'!+A=F=!3Lt&!#<H$rO3SSsQ!3L9OS!2s'$xQ1JQ<HQ=G!#59'=G!s}&u!3Kg0Sv!%+X$n!&B,pSX!#7[$S!#6c+SWQS9O2QSXO2!#CG/S!#]p$S;!s0%6!sl0!#tm$S!8N4$!sv,S^!sn'!#:l-DQ:8QSWO1QS2O3QSXQSZ!&B,&fEQS]!zM4x!#K/0w!zP%x!#9]$SB!#hb%_!%]t$^f3!#:P;!sN$`!&3}1_!{I$!#A}$f!#:L%y!v/,y!&Aw2!,gp%!x;$!#:S-]!#Ey+Sx!#EZ$zO2SS{!#:c-SbQSz!#:['|!#3CA{!sY$d!#:P/zO1SS}!#:Pe]QSdQSeQSzQS}!#3d&}!#9P+zQS}!&Aw7S|!#9P,y!#9P/f!#9P%~O2ST0!#9PJy!sb&RtO2ST1!#6,hSl!#9H-T2!&Aw%T0!#9H5!-:W%T3O2ST4!wq&T3!#9H$T!8AW$ST!8=?%!sG/!#9H-T7Q;<QT4QT6!sJ1=O2ST8!#9H'T4QT4!#9H%T4!#9H'!s=$!#9HET5QT8!vAcT3QT3!xb&!ul%9!&Aw?T7!#9H/!vK$:!#8[-T:!#9H?4jQ1:fdO2!#9O3T;O2ST!31`/T<!#9OH!6R>%T=Q1sO2ST!310&T=!#9R7!689%T!%hG$ST@!#9U0STAp!,<g1!3Kb,!3K#D!3JGD!3Ig~!#:m$!3IY,<jQ=AO!+TL'!3I0cTB!v<4mQ<nQ!3Hb'!3HY$<q!#WR%!3HOWTC!#Wr-T?!#Wr,!#6z$!8I#%f!s2&!xE%!#7s-i!#pQ$c!sG,2bp+03Cp+03M!&FDv_!#9E1^!#9E%S]O2STD!sR&S]!#<F$!sZ+!#<M2w!#<M'w!#<M&!sc%S{!s[2!&F>,fEQ:8QS]O1QSx!&F;'!#;O&!&F;7!#6h$1uO2STE!s4'}O2STF!&Eq4S~!#7|&6O2STG!&F;:e!#Ok$TH!s6+27O2STI!&F;-TJ!td$fFQSy!~~3EP!#=y/TK!~z%L!ss%SBf4!#=j5X!#6b+!+M8&T3!#=W$TM!#<`'TM!&F0+TN!sV'!&F06T3!#:\$TOQ!sf'!sW+!&F3:f!up$!sV1!s>%!&F0CSy!#>o+TLO2O1STPO2ST!&jw/S~QTP!#>o&TR!#8jAQ!t}$1!s@/TPO1STS!#>oeyQT1QT2QTPQTS!#93&S!#>o'!s=$!&F07TR!#>o+!w`+YQTOO2STT!#>dITM!wQ&!#mgf!#;F$T9!#m_0:O4QTT!#>^5!-Z6%TUO2STV!yE'U!#>^%W!wc&X!#>^%!sG-!#>^/YQ;<QTVQT!sJ2=O2STZ!#>^+VQTV!#>^&V!#>^+VQTV!#>^FWQTZ!v>dUQT!&o1&TU!&F0ATY!#>[/bO2ST[O1ST\!vc&2vQT[!}7%]!#>aAeO2ST^!$#t1T!+c<$T!3c\/T`!#>dB!#PT%!sY&Sq!#>T64!,_k%T!3d/$ST!u4$c!#mbP!3Hds!#QHI!#Q/$!3HNy!3H5$!tXQ!3Gw~!tXQ!3GaZTdp!3Ga4!#TP&SuQ!3GV2=G!sD0!3G@4!sD/!3G6<Te!&M<&40O!&M<oTEQSyO2STfQ!#9m'S9O2STgQT!uC2S~!sR&h!s`$gQTG!sG1TH!sG&i!sG'I!#;%/!#@_,TK!#@_&!s0$!&M<&!tU%TQ!tJ1!t?&Q!t?1!t4&Q!t45=OQTJQSyQTP!&M<'!#?E%Q:7fFQ:8QSyO1QTLO!&M9/_fGQ:8QTMO1STj!#418bO!#Kl5kfH!&M8-_Q:7fGQTjQTk!t0$:7fH!$4H%TU!$4H&Sn!&M25fI!sN&S5!sN'T;O3!&3A3p!#FL$STl!%'g/S@!%'E%!#sP%TmO2STnO2SToQ!%'E$!$i`12!%'8%STp!$ib+2!%';4G!1vM%STq!$iy7STr!sf-!u;'6Q2vQ:bO1STs!uC$Ql!sp$STtO3STuO2STv!%&q'Tw!%&q5iQT!5Ce$!sD&<QTt!%&i82!s^0j!uz%2STx!$l812QTx!%&i:!t\+!%&dG2QTxQ!uA%y!st@JQ!%&_-1!$~\/!/3p%TzQTsO2ST{O1ST|!%&l$1!v%2S@O2ST}O2ST~O2QTtQTt!%&l%!%&`$1!%&`$1O1QT|QT~Q2dQ!%&T$!$i;$U0!$r;%T~QT|QQ{QT{QT}!#y,%!s2%T}!$9@/!6[w$a!tl%U1O2QT{!#xF%i!s>&3O4SU!$9v&!sh%!#>\%}O2SU3!%&R3TtO2SU4!%&U-!u#%tO3SU5!s6&~!s6$!%&U'Tu!%&U+!%&K-3!vm0!-tg%U6!u#$O1SU7!sm%!%&-2TvO2QTy!%&-3!tG$!yH$!%&%$1QTz!$C42!#Ma$!%Y/$!$CQ3!#Q7$!sC;!$Kn&dO!$KnB!sh;h!sC>8g!sC?!s`6!#58'!$Kn$!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!$Kn0d!$Kn/T!$X>9!si&SU8!sl-!$KZ&!sC$!$KZiU9Q:bQU8Q67QT~f>Q!$K@3U8O2SU!%Ui%!$K@,!s`$O2QU:O3eQ!%%b1U8!%%b-!#6k$Q!#6>${!#6M&}!s5&U3!#5r&!sG$U2!%%b/TqQR;!#;]$U;!%%H4TlO2!#;J%SU<!%%E%!#;\%!%%E61QU<!#;81!s9$!#=O9!sL&U5O2SU=!%%E81QTo!sy4To!sy<!sn%!$t[$Tl!%%E+TmO3SU>O3SU?Q99QTlQ8>!s<$!u@+!%%@$1QU?!wv$qO5SU@Q!tg/!s5$!%%@2k!$z[;!$yl1O!0bL%UA!&b~4ZO2SU!36^'!&;e,PO2SUC!s_&DO4SUE!sC,^O2SUF!t63!sE+TO2SU!-JQ%UH!s>%!xQ&?kQEa!#]q/UI!&\:-Q!&\:%UJ!$|D0_O2SUK!uV9!sK+VO2SU!,VD%U!-ji6!$|Q&2;O2SUNQ2QO2SUO!#F\/2SUP!t&6OO2SU!04-%URO4SUS!sC,\O2SUT!tf<RO2SU!&eY%U!+6d0A5!v-2!v'/P!&_i%UWO!&YkOh!u=%X!&cE1]O2SUY!tt<SO2SU!wE'[!sz3!1GF$U\!tl-!3SH%U]O4O4SU!6Rx23jO2SU!x#$`!x#BUO2SU!&f,%Ub!sn3fO2SUcO2SU!/l3'hQR!wR'eO4SUf!sr,[O2SUg!t9<!x`$!%&e%U!&jc9!-AN/!wY1O!sa'j!%$7%UkO4SUlp+03aQ!%/V$`Q!&cu/!%2nGE!%2nG!$B5$SUm!$B<$!s3%n!s3,!s$9SUo!%2n%UoO2O3SUpQ9{Q!%2i7!st$!%2i+!-mR-!tD$2O3QTmO4SUq!%2i%!ur'!vb&!%S50QPO1SU!-aw+2SUs!vA'QTu!%2q,UtQ!%2q-UpO2SU!2Ic&!%2q&RJO2QUuO3dSUv!%2q/Up!%2q'UwQ!%2q7!u$$O4O2SUxO!%2q,!sa$Ux!sa$y!%2q12!#7x%U_QU>!%2q$Tq!#Hd%!%2qRU!&Es+UgQUiO4Q!#5$'!{[1!#T%+gO2SUz!#6-0{O2QUe!#5u0`O2SU|!|tBWO2SU}!#8O,!#5r8<O!%\-7UDO4Q!#3E'!#3#0QA5Q!tu1O2QU!,`EHTlO2SU!6'Y%!#9K'UHQUXQ!#8T-!~n,k!}I/!sT%MQU\QURO4Q!#7,'!#6g1!~;+f!~;4!#6]&!%38$b!xa&RJ!%38$V0!{F%!%389UtO2SV1!%38$V1!%38,2QS6!#Dy2!#M[$e!#E>8!#M[$!sC;!#4K/!#M[?!sh;h!sC>8g!sC?!s`6!#M[1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#M[0e!#8q$!u^,UI!ul52z!sn9!#M]&!s@$!#M]iV2f?!%3%-S!-D/'!#`u&NQV!$Xp%!#u'%!%3%%3QU7Q8i!#LP$V3fA!%3%+3QU!~u:!6bL8!~u&!sC;!#5,/!~u@!sh;h!sC>8g!sC?!s`6!~u2!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!~u1f!~u4{!ul52!tm/SV4!sq-!~x'!sC$!~xk5Q:bQV4Q:VQV3O1SV6f@!#Y\4V4O2SV7!#Y\3!se$O2QV7!$}v/V!24S$!%2u/3QU7Q:Y!t4&8!%2x,4QS!$`62!#3O%!6$49!#3O$!sC;!#3O&gO!#3OB!sh;h!sC>8g!sC?!s`6!#3O1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3O0g!#3O2!s`%!#N''h!#{-2!sP32!u1/SV9!t5-!#3k&!sC$!#3kj:Q:bQV9QV3f!+_A5V9O2SV;!#3c4:!#3c%;!#3c09!ti$!%2[0!4D_&Sp!#sA%QV8O3QSpQ:_!so%QV3!%2V&T=Q:dQTs!$<T+V8O2SV<O1SV=!%203T=!sz%2Q:eQSq!sb&V=!%1L3Sq!sO$QV=O!%1L5oQU!vq$PQT?!#w7$V>!#w2%o!#w2+!%1B+V>!s_+!#~P$!%1BH4!-l|%V!t3'@!%1B7V@O2SVA!%1B<4!5Gi%VB!sn&C!uN$SV!'^u/1PQVB!#X{,EQ22!#ZM'VE!v'/SVF!$:>@VD!sx-!sC,VEO1SVGO2SVH!s>0=O1SVI!$>1dVCQVH!skdBQV!+Y}$1QVBO2!y9$G!%1#RbQVE!sk'EO2O<SVJOBQV=QV!5[6&VI!$B6'!s=$O3eSVK!%1&4V!xB+Y!x[$!{6,V?!t'%2SVL!$BAIV@!s_'G!w6f?QV?!uD'?!vI+VJ!%1&'VL!$BI44!7d>%VMO2SV!-`f$PQVM!$BI$VO!yz&PO2Q1XQ!sG/!$BI-VQQ;<QVNQVP!sJ1!{A$R!$BI'VNQVN!$BI%VN!$BI'!s=$!$BIEVOQVR!vFdMQVM!vF'M!%1&AVQ!$BI/nO2SVSO!$AL,V!%\b$58Q!#5>$!-c,&!~3%U!$YKC4!5X:%VV!$Ar-VV!$Ar7!5X7%VW!%0P~!%0PZ!4a&1VEO2SVXO3SVY!%0iRVZ!%0i=!|s%!%0i7V[!$Wu-VW!sR$!%0i/4<p+03Z!%0ipVCQ!%0a2VCO2SV\!$=8+TtO2SV]QS!#zu%V^!$lA'V!%,]%V\O2SV_eQ:jQV_O1SV`eQV`Q;ZQV@QV=!#9|$;\QS!1Ee$1!#jl0!&>~$]!#lH/VaO!5Ub9Vb!%0&0V@!#;-'S@O2SVc!%0&1!tQ$O2SVd!sO+V!7O1$VeQ!%0&4Vd!uK&AO2SVfO2SVgO2SVh!%0&&VeQVh!%0&+V@!%0&'Vc!$qK$Vi!#<i+PQS!98D%VjO2SVk!%0&+SL!tj$c!%/o,VkQVi!#>C$!uF$!%/o2Vg!%/o+Vf!%/o542!sz$dQVb!%/o'!wJ-Vb!%-0';!#5@%!#=c$lQV8!#6S$Vb!%/M8oO2SV!:8$/SVnf0fA!%,Y1;Q:8QVl!#BP&2pQVn!tC+!-3@$!v:$!5u1$!tM&o!tM&4!tM$!%/$541O2SVp!tM1qf1!tM4<!tM$o!tM+iQVq!%/$'=!tM,!-q\%Vr!tP&s!tP&5QVb!sI,lO2SVt!t]64O2SVu!t]1vf2fA!%/$=46!sw&w!%/$04!5X+$SVx!tZ&!$sZ+V!$sZ,VwO!$[b5Vs!{D&z!#Be2rQ!#BN2{!#:CAz!sa-GO2SV|Q!#B-gsQV|!skdrQV!+YT&Vr!#>c/!#AE%!#A'26O4QV{!#A',!$t//Vx!#87%}O2SV~!#A-Jy!sb'GO2SW!5VpcVxQVx!uL'x!uL0SW1!$^S%V~!#A45!-y,%W2O2SW!:Z=&W2!#A4$W4!x`%W5!#A4$!sG/!#A4-W6Q;<QW3QW5!sJ1=O2SW7!#A4'W3QW3!#A4%W3!#A4'!s=$!#A4EW4QW7!vIcW2QW!/Wx&!ul%8!%-Y?W6!#A7-4!sX$9!#A7-W!#PF$VTQ!#@|F!5SQ%W:!#@|-W:!#@|7!-Ja%W;!%,r~!%,r2!#@;'!%,rFVYQSrO3SW<!%,gPW!3?$$!%,g&!4x9$!|V$W!:&n+W>!#;7$W?!%,r0W@f0!v=$!%,rpVt!#6M$Vs!#65+s!#@f$VtO2O2eQV]Q!#@E,!sZ%!#oL%!4Ap$!sd,Vz!s\'!#9L-=Q:8QVs!#9L&VtQVv!%,`'>QVy!#94%6QVb!#c2$41O1p+040f3!#8c;!sN$2!$rt041O!%,;'W!#;e%W!:#M+WA!%,;14!sT$!#8f5y!#8f$WB!#8f-V}!#8^,WC!}mBB!t@$0!#8ShyQW0QW1!#7S97O4QWC!#7S+!ui+Y!v#&!y{%DO2SWE!#7SIWA!sb'GO2SWF!#40hW8!#7K/G!%+\%WE!#7K5!5kK%WHO2SW!+3A&W!+4-%W!+4-%W!+4-%!sG/!#7K/LQ;<QWIQWK!sJ1!xM$!+4-+WIQW!+4-&W!+4-+!s=$!#7KFJQW!+4-cWHQW!+4-&!ul%N!%+\?W!+41/43O2SW!+3E/WO!#7KN!-b>%WP!#7K/P!#7K7!-b8%WQ!#QI=!s%'!%'e~!%'e~!%'e%VX!%'emWR!%'eJ!#RN$!%'eWWS!#Rn-WQ!#Rn,!#5L$!,-z%f!s2&!x?%!#6E-!5M6,!sG&!,}b$Up+03_!%'eu41!#7o10!#7o%VyO2SW!#YU$PQVy!%'e,41!#7c$!#:@/!sQ%WB!sI2!%'S->Q:8QVy!#:,&!#9g0!%'S:W!0K]$SWU!s4'}O2SWV!+Js7W!0Kc$SWW!s4'6O2SWX!%'^94!5zv%W!#Eu+27O2SWZ!%'^-W[!to$f?QWA!#;w%7QVbf4!#;h5X!#5?+!%'9&WH!#;U%\!#;U+\!%'9+W]!sV'!%'96WH!%2A$!sc'!sT+!%'694!5|G$!sV1!s>%!%'6CWA!#<j%!%VT/WD!#<j-!%VLAW^!sY$F!#<jgWAQWFQWG!#<j98O4QW!%Tr,!v~+!#<j$H!#gD&W`!#<gJ\!s_'!#gDe!#9I$WN!#g<0:O4QW`!#<a5!5z;%W!s'$b!wA'a!#<a%c!wD&d!#<a%!sG-!#<a/eQ;<QWbQWd!sJ1!xD$f!#<a+bQWb!#<a&b!#<a+bQWb!#<aFcQWf!v>daQW!%ZM&Wa!%&_AWe!#<^/4O2SWg!#<^/g!#<^H!#LJ%!yH';!#<Q7!5KH;!%%_~!%%_9!#M5I!#M#$!%%_~!tXR!%%_~!tXQ!%%_ZWh!%%_5!#P=&W?!%%_6!sD/!%%_4!sD/!%%_<Wi!%%_'B!%%_pWUQWAO2SWj!~x'A!%%_$WkQWV!t}1WW!sR&l!s4$kQWX!sG2!#LZ$SWm!sG'Z!#9R/!#Qs0XQ!tC%W^!t81!t,&^!t,1!sz&^!sz5=OQW[!#:F%!%%M&!#=4%Q:7f?Q:8QWA!#?F%!%%M,41f@!sB$\O1SWnQV8fA!%$|,41Q:7f@Q!s@$O!%$|%A!$&i%Wa!$&i/!%$|3B!sN&VV!sN/!$fW,4<!$VA;!$U01UB!$T{$!$fT3kO2SWo!$UY5a!+Bt&WpO4SWq!s@,oO2SWr!t03!sE+!5:z'Ws!$WP8wO2SWt!$^u:UF!sd&u!$W^/40O2SWv!uT9!tJ+!59H'Ww!$W^>LO!+J\@U|!sl&!$dC/mO2SWy!tJ<!56S'W!3i?0A5Q!ud/SW{O2SW!+G]/U!1P/%W!/qL$W~!$f?K49O2O2SX0!$f?1nO2SX1!tz<!5=F'X2!sw38!sw%3!tl-!$f<%X4!$YY54;O2SX5O2SX6!wcB!596'X7!sk37!wF2K!sO&!0/5-3lO2SX9!t,<!2[&&SX!1C$1!$@=%4!68M2!t?/g!sa&;!$f&%X!'m{$42QUs!}}%2^f1!'B0Y!#w~0!s/%!'\X+SX=!#x7-!s9%>!s95?!$ep%X?O2O3SX@!-%f;!sd$!$ep+!$f3-!t:$!'Q`,l!'Q`&!68v$XAO4SXB!'Bz;WqQ!~X+!~=2!#@o$;!sp%2SXCO2Q!}z&WvQ!{9'X<O4SXD!vy%!s_&!$51,!$f~+SXEO2SXF!wC5!'C,1X@O2SX!8G\&!$f}&UsO2QXGO3dSXH!$f}/X@!$f}'XI!$f}8X!1qb'X!2J%/!sa$XJ!sa$K!'C,SX;!#6|'X9QX:O4SXLQ!#5%'X7Q9bQX8!#5L01O2SXM!sz7!{`-!33<'XN!wY0!#5L1M!#5L8WpO4Q!#32'!~o1QA5QH=!#4k,X!3pj$!~i%SXP!#4WL:!y,%Q!#4W$!y\/X0QW!'CL64<!}[/!sT%wQX3QW!sh$!#70&!#6m1!~M+!60p22QW!+,K&X!4mV$43Q!yw%2!$q=/!+NW3X5!$};+XAO3SXSO3SXTQXC!'TJ%X!:R>'!%#~&X5O!9%s$O2!sM$vQX5Q8>!sf$!%$4$!|:'!-++-4<Q!|''!{a7!$s#?!s55EQ7!#3N3!#3Z0!+@M&X!+@M$XV!1~B$EGQGuQ!1}i+}Q!0Rw$!5n4%XWO4SX!+@G&!u#'!0C['!1fx$W|Q>gO3O1SXY!~H6!s/%7SO1SX!;Cx,SX[O2SX\!sX4!sU%AO1SX!$/>'SX^O2SX_!/8,0SX`!#3;DVO2SXa!#3;1XFO2QXa!~>$b!#3;0!+@v'SXc!#3;9!+@y'Xd!#3;/VO1QXd!sa$e!+#pD!~q2!#6`4<!yl&O2!#33&XMQ!}?'!{?+!#s^$!{>:5!wr7\O3O1!$o7%XF!0SA+XWO3O3SXf!sB-XO3SXg!%-U/1QX`Q4YQXYQXEQX[QX^!0SG%X!6uF&!xI%h!s4'!x&$i!0SM%F9SXjQWtO1Q2x!$3p%W{!-pZ$!s4,!~+&3!#IF$!s>%XO!sL/X!%'$+!-c=+4>!#7DDW!+1c+WyQWz!vv%!#3|'!wN5=!wN,Wx!#7[02O2SX!+ibBi!#7['l!#7[>N!#7[8X:!#6C1!#7[1!#H8$yO2SXm!#7e-nO2SXo!#=1'!#7e=X!/Wx%!zL/XQ!#:?/!#7P+=!#8'$!/e#0XNQX0!#9U@!#7S'!5~;2!#9Y&O!$vi$44!zq3Xo!#3e%QX\Q!~a3!{i$Q!+_S1!1\;+Xn!yI%!ss+!vU+Fe!tT/!#4o'q!~e$!0PL,!s]3R!s]6f0O3SXrQ!0P0-!s^3!&&<0Xs!sa-!z|,C!z|Fp!#?B+kQX!0wF-46O2SX!+ma3X!0yR%Xu!{B6B!{B-!8&i047O2SX!#NE9X!-h7%X!#N;?S!#?m9!/`A-44O2SXx!t/3!|K+!5^I'Xy!{`9~O2SX!%%D0X{O2!~7$O!%56L4!'k`$!#Mr/45O2SX!%%x1hQW!++6%X}!sj3!1%x$X~QX2!|J7BO!#@t2!sz,!5=C%Y!-]d24>!sz$Y1QX7!ti/3O2SY!ss'!#3_1!|z+!5<J4X:!|z/9Q!0Ou&!|i6SY3!}f$!'dh1O3i2[2BTpB112[SY4!0Ox-!{\2G5!|s7Y5!0%K$Y6!0OY-4B!{cFx!{c,M!y^%!we+!wT1!#{/+!#<1'!wY%!|-2Y0!{#?R!#7997O4Q!wC5Xs!w#-!#6l<!%-T%!{Z+XyQY1!zm&!xk3A!yH4XuQXp!}b$Q!#9o'!#J'1!xm+!5M}4W!':i%O4SY7!xL%X\!~K$!'y<1O3Q!1z8:45QDb!#Fz%!}B1p!:j[$SY!/V9,SY!#W^$Y:!0<6%Y;!1zn6SY<!t,6!~#$1Y!s^%=!yL&>!/$o%Y:!tb2f0!1{P$Y?O1SY@!0P3-YAf0QY9Q4oQY9QC=Q!tq,!#m'/=O2SYB!#m'-Y!6a5$!$&]C!,w\%YC!#m2-YC!#m27!4iE;Q!3NM|I0!#ifGI0!3NBS!xY+Q1!/Z&'!#sS%f!3L2%SYD!#hMECO3O2SYEO6SYF!x|0Y9!xt+!05g%YH!0AZ/Db!zC0AO2SYI!th/!y-$JO1SYK!0Am-!s^2BO2SYL!s^4M!06r-!s_%YJ!07u$YN!tS,YMO1SYO!0Al1YJ!07G%YPQYNQ!#u9%!2b1'i!08Q$ENQDjO1!s]%SYQ!s7$lO!2+<'m!t=&R!t#&YR!sH$o!sY'g04GX!2abC!7Cx&YS!tV&YQpB!:P+,YT!2k<$I!&Xt,SYU!2+t&YVQEN!#B8%!s<$O3SYWO1SYX!|T0!wE$YO1SYZ!|W-Y!st%[!|ZE!,hc%Y\!%x|$Y]!|]'\!|]8!,F$%Y^!sU&_!|c1SY`g04H9SYa!sW&M!}6,!uG,1s!uG&bO1SYc!u]'^Q1PQ?=Q1sg04HZSYdQ!t7&O2QY_!%d<$!wH&I7SYe!sE'!0ON$!ta&f!|=,!u,+!,~`%Y!;hk%Yh!sZ%Yh!~w0g04I^SYiQ!sN&!s}$s!zW&j!s}$!s7$!s}+!3[5$SYk!s}&!&s%%Yl!|Q%!s},JESYmQ!sN&QYb!uh'!$[1&!-#y%Yn!tF&Y!u`-JkSYoQ!sA'!sb+!tS+R!sb&!&P\%Yp!{x+:Rg04KQSYqQ!sD&SYreQYrQYa!#<g+!+u<'!we+2Q!we&sO1SYt!s<&!sW+eO2SYu!wr&2QQYdQYu!si$O2Q2N!s3,!tW+Ye!s;'!wp&2QO2SYv!wp0!t-+fO2SYw!sJ&x!wp&!1]S$!vq'QYiQ!sI&Q1Z!u#&2SYy!wk&2Q!sx0gO2SY!-|H$SY{!wk&{!wk0QYmQ!sI&QYs!wf,!sj+hO2SY!3cp$!wf-QYoQ!s<'!s]+!tI/iO2SY}!sG&}!wa-QYqQ!s?&SY~eQY~p-!6g[4!s%%!0c<7MO2SZ0!0@u+H!2%U$!:BQF!0bd%6!6g{+!:X30!:C$>6!6h5%6O2SZ1O4f6!0cn,6Q!0cI$!$?bAg04L]SZ2!#<OU!0aI$|O2SZ3Q6IQ5u!#<,%SZ4O6!$@>BZ!0asC!0O$-S!$%>k!3by%]!tz+5!0dm:8O6!0ara!0RO$!0d_+Z6!su`!/u1%!6lx$LO2QI3!0bi$!7H'+Z!u#D!$oi,!un:9O6SZ!0En%!0Ev`i2\4__x6!s4$\!$+K$i2]4__p!#`7$]!|w<!}u$f5!#Wn$5h!#:r%Z9!s?&6!#5m$Z:!0FW%!#N0,!0b9$!#4|%f6O2f9O2Q1Jf8!s@$!0bC%O!s@$>!#;x-!s+D!0G:=!s+$\!$,^$!s+$]!0UL%!,8:%4U!#DL%QA5QJ!2BR/h!sE+!sO,f!s0+c!s0&p+04ZfCfLp+!9dZ$!/E'$Ep+03np+048O!$-j$?Q5hei2^3H1!#E]$^i2_2H!w|%_i2`2H!$FH$`i2a2H7!s2$ai2b2H!%zg$bi2c2H!5F}$ci2d2H!52h$di2e2H!$sS$ei2f2H!$01$fi2g2H!$Z>$gi2h2H!tF%!:^h$!#G$G!s+$[!sV-[!s+4D!#fY%[!#E`&5!#DI$Z;!#Np;Y;!#F?%!#N10Z!#N1&Y=!si&=!#Mq5Y@!sc-SZ>!#M_$YEO6SZ?!sJ'!0az%Z@!#Hd+Y!0WP$!s4'M!0X'4YJ!#IB$ZA!s7'O!#H7-5j!#Gb+ZBQZA!2K^$QYVQYW!#pV+H!#V2AX7!#V2+vQY!2T3-4;O2SZ!5g71hQXM!#Z&$ZD!#VP5G!#VP,!3RQ$Z!%o&+4<O2SZF!tZ7hQY!#]_%ZG!#Vq>!/y\4SZHO2SZIO2SZJQXuO4SZK!tA,9O2SZ!1Za1hQW!;$g%Z!%np0!#L[-DO!#W~3N!#^qPEO2SZNO2SZO!#^w1:O2SZP!tc4!/LP%ZQ!sp3!5D8$ZRQXl!vr%S!sH3!4]K$Z!3k79X!;-5%ZU!s^3!+H\$X}O4SZV!to,8O2SZ!:Ms&!#cL1!#Y6'!4]n4Ww!#Y4%ZXO4SZYp+04>QX_p+04=Q!44CN!$+d'EQ3G!#u='Z!<:q3SZ[!#w`%Z[O2O3SZ\!$+</!+m9-Z!8nz0!+a_$1!0=U%3Q=_O4SZ]!$'y5ZEQ!zt+ZKQ!ye+ZMQZO!y,+SZ^Q2^Q!uq%!ui$!4W%4EQ!#w[,Z`O2SZa!v;5!#wJ1Z\O2SZbO2SZc!~i$!#wM'_O2QZbO3dSZ!,#K0Z\!#wM'Ze!#wM8!u`$O4O2SZf!#wM-!sa$Zf!sa$g!$'bSWw!#3U'ZWQXwO4!vY-U!#375H!#37,!$7[$Z!#iU+4=O2SZi!{;:!/H0%Zj!#37>!/by6O2SZkQY0O4SZlQ!}?+ZQQ9b!|q&!~DM!4y'$Zm!~A%!#6,'ZD!y2$!#5Z%n!s\3!4Ql$Z!,^w0ZGQZR!#4q%p!y}0!}68!4Ut/SZqO2SZr!#4V,SZsO4SZtp+04?Q!z#%>Q!42b9!$'g$ZN!,J9$ZuQZN!$'Y%Zu!ww0E!#Nv$ZvO2SZw!sM8!#b}%ZN!#N6$2O2QZwQ9vQZNQ!,K2%!$+$%!ss%!/2E-LIQZv!sA%=p!s-$O1O6O6SZx!+Ih'!t6+Z`Q3f!t-$!+Y0,7BO!+Xp'dQ1AQ7BO!%sZ&Za!#}J$Zyg04MASZz!sj+6SZ{!sj%QZyQ7!5{_%SZ|!#<:+!~t2hQ!zY+!y]2Zm!#7P'}O4SZ~!~w$s!#ml$!wQ9!#5g3!$;A-!$-S1!#6&1!s;:;!589ES[0!s951!#6P%[1O2O3S[2Q!,7++!#cF%!#6R'!sf$!#6R%Os!#5@,!tf4>!+/j5S[3Q!,7Y$[3!t:%4O2S[5!#7&6!~t&!x<$S[6QZ!/0$%!{K$[7!vx%2\!{K7S[8!#6O/[2O2S[9!$-s1ZaO2Q[9O3dS[:!#6L/[2!#6L'[;!#6L8!u&$O!u4$<!#6L-!sa$[<!sa$=Q!,6r-!uS8ZyO2S[>!uS0!uP%!z~,!,7A&[4O3O3S[?!~69!t8,!v;'!sPB[8!,7AUXN!#8>+LQZMO4!{{-G!#8>5I!#8>,!+~^$[@Q9b!t/7hQX!$J]$!#8->Z!#8-8[A!#9s%!#76-T!#76&[BO4S[C!#81;Z!;AC%!#:Y-Zm!#:?&[D!#7t2!4U=$[!1W?0ZjQZO!#9\$[F!~}0!#7t7!4U04!#:$&S[!4]8$4@!x1&?Q!4+>9ZyQ7B!,6gB[@Q[6Q[!4^<%!t&+!$5?$!t%:5Q[?Q2\QP?QZ`Q2[!}i$!74$&2[O2O5S[HO4O5fzf>QZrQG@QBhf:fK!/p0%>QYCg04NLS[IQ1n!%\921c!/}u-4CQZqO2!#;11U!v4$!$R\&p!;]'$!#S$,E{O3S[!,1~$!%]B31fQ!sA<g!sA<8!s\>h!s\=!sw>!s\4!%eK,!sA=k!sw=l!sA=m!sA=n!sA=o!sA=p!sA=q!u3=r!sA=s!sw=t!sA=u!sw=v!sA=w!sw=x!sA=y!sA=z!sA={!sA=|!sA=}!sA-!%cT^!uq'!%ea+!t#%1O!'qL5!vO<2!uV4!%eK&!s>&!ts64e!/|'%>QYCQ[JO4eS[KfAfLfBf@f?O;OBi2i3sfEpB212iOB!#ZrF!#Zp$n0112J01!$A]$f0!%7R%[i2j2b!#\:$ji2k3FT!#wu$k!3b=$!$:H'!#3/%3Q!$9}'!$9K$Y4f1QY6!#[f%Y<QY>QYFQYHQ!#z2$YSQYTQYVQYX!#YN-!#R='\p!#R=4Z\Q!#PY'!#Os:!#Ov$ZO1S[!+rr+2S[Mp!#Ox6!#Ob2\!#Ob'[NQZeQ!#Nk7!#Is&!sz%!#Is;!#Ie$Zx!$MW-H!u-+!t_7!#TnB!#F6,2!8NM'S[!9XJ4[P!#ED&P!#D0$QQ!99G:!sd$!#Tn+!3oY'DE!#Tn+[R!#Dj/Z!/uz,ZSQ!#Xn'ZVQ!#X,-ZJ!#Wa'!#;T$!#Th6!wk,S[SO2S[Tp!#ThB[QO2S[!/R'2[MO2Q[U!x%$V!#E?0Q!#E?+!9DW9!uW$!#E?$!9DW/!sa$[X!sa$!-%;<!#KP$!s2&nQ!#Q6'!#P}19b!#PS'!#EV&!ud%!#PMBI!#PM$[ZQZI!#O~%[Z!vj'PQZH!#PK$[[O2S[\!sK9!#PK%I!#PK+[\Q9vQZI!#PK,!sq'!#PI1[[QZHQ=pQZH!#PE$!#PB4[S!#PB6T!#PB2T!#PB'[T!#PB$[]QZz!se+6S[^!#P=%[]Q7T!#P=%[_!#P=4!w;JZk!#Th+[`!w>?!#P:lk!}F3!}R1!<nc4[b!}e'!+v7$[c!#P'>a!}g,!#P'5EQ>!5[`/S[d!#Ot&d!t'%eO2S[f!#Ot?TO2S[g!#MG'[`O4S[h!vZ%2c!zr7S[i!}[1cO2S[!5H]2[TO2Q[j!|^$k!}[1c!}[,l!}[:f!}[+m!}[0cO1Q[m!sa$n!#OtD[]O2S[o!uS0p!#Ot,[T!#Ot,eO3O3S[pp!#OtB!v;&!sPB[i!#Ot=!#MQ-[DQ!#Lg'!#LV1[A!#L2,q!#L2'pp!#L2>!|\$!#L2Fg!#L2+q!#L2IpQ2cQP?Q[SQ2b!z#$e!#L2&b!#L2$rO4O5fyf>!#L/&Q!#@M/:!#@>%iOB!#@HNQZ;!$HZ4!$DP'_p!$DP>Z<QZ=QZ?QZ@Q!#rF4YZQ!$8A=Y]QY`!#{~,!$,k1=!1GW,!;IH$!-+v%2O!$,m4S[s!$,p2!$,5%!$,Q>2Q5O!7ns1!$-6/!%F0BZ!1fy`!$,G$!$B{+!$%&MbO8S[t!1U#Z!$#d$!3Bv%[!3Ce%f!#Qd+3Q@2f5!#~|E>S[v!#~a$!#tK-KO2S[w!#RZ+p+04Nf7f@!$x,$!#}7$!-8#G!{'G!#|A&!#HO:!s+$ji2l3FT!8^:$lf0O!$A^+10211000!s'$!sS$QOBOBi2m4Heqm!s8$mi2n2m!#~t$ni2o2W!%/U$oi2p2M!u%%pi2q2P!u;%qi2r2W!tO%ri2s2S!6d}$si2t2S!%0#$ti2u3dS!uZ%ui2v4dHPQ!s4$vi2w9diet_hull!s9$wi2x3dHd!s3$xi2y3dH!s@%yi2z3dHa!s3$zi2{2C!;_3${i2|2M!tG%|i2}2H!tk%}!#3,&!s+$mi2~2m!$%;$~!s+$o!s+$!;bp$!6fw$!;`<$s!s+$!;by$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$!tB+!#4Q-!s:3i303RB!tY$30!s;,13RD!s;%1!u02322m!w'$!;b^%!u0z!x}$332K!t:%3i342K!yA$!;c\$!;cs$34i354EPC!tz%5i363EU!s3%6i373ZB!zh$37i383N!s3&8!$I-$!zL-121!$I+,Di392b!sR%9!sR+1!sR,!-;Q$!ty$S!s+$!1^V;!sv$Y!|5:!sJ%ji3:3LT!t=%:f!+32&hp!268%HL!25|-!25-$Haf1QHf!1_C+!1}'6HtQ!1|^=HwQ!1{dFZ0Q!1{5>!1zDD!1xSD!1wsD!1wFa!44w%!1{43!1tF|XQ5{f5O!1t&&3O2Q1Jf6!s9&f3f7O2Q!1rxc!1rfQp!1rd4Dp!1ria[xO6QI@QIDQIFQ!1nf,QINQIOQ!1C8'Ie!tz&k!#Wy$yQ4G!vL-0Q53Q4~!#Gz%6p!$4F/4!;DE=!$Sh&[!;~i&53!v>$!$Sh&[{f0QIj!tK&lO!$\m/2kO2S[!/%%/[!3US%!'e<B!%{M%[}!$Nk%!sf$[}!'e97!%e0%[~!$Pw/!uT&!uz&!1C[S!{XD\!2##+I0!%_:'S\0!{f+\0!1D;I\!{?+Jf0QIZ!{5%1Q1Pf!#pu/!z|5S\2!19p'3O!;=z%33O1f@O!1>N_GQ[y!1>N+GQ!1>N3Il!1B_4!$Nq$012JQ;!zT%!y/-O2S\3!1:{D2kQIeO2S\4O1S\5Q1hQ\!,[R$!1U1$jQ\!~D$!tJ7!1D',\4!sS$!#Wy$3S\6eQ\6!|=&\3!uV$zQ!z{%k!~D-!z{/lO2S\7!z{/\7!z{C!1vx%!sY&IUO2S\8!zq6!%W@%\9!zq7\1Q!xE-4!xE+4!;oZE!xED\3!xE@!%e;$!#5&$nO!$-m-\:!#rX,\:!wE2\:!#Zn/1QIk!2U;$!v}/!1@kF2lQIjO2S\;O1S\<!xn$!/{%%PQ\<!tR/<!tR2Ij!xq-=!s]$!s:$S\=eQ\=!1/412m!tr$!xX&!}4$!0uA,!1@?,[~!0tw/3QJ=O2S\>!t2$!5:D$\?Q!1?q:4!#8v$3O!16y5!%5]$S\@!#nW1p!-i^$S\A!#nW-S\B!0tf@!&AO%\C!%dT'\C!0tc<\C!%fT$\D!s4'!1?q=!%11$S\!#7E&<!0tp3\Fp+035!0tp06!0tp0?Q!0tp'K~p!0i~;!uz+<O2S\!;<r5p!;c#$!$#m3S\HQ\!$%4/3!%Cf$S\IO2S\J!t%,;O2S\KQ\!;=&+!1,Z=p!3-;${p+0!3%S%p!3/r:!0ke$5!0t}%4Q!0}F{@!$i;$!0}79!$o,-S\L!#5[%M!{:+IU!{:02QJ!w2$N!{:$!/'p$?k!sl2O!#~-$\P!{J4!8<6$32!{J7!884$S\Q!{J69O2S\R!{J1S!{JA!83U%\T!{J,T!{J>T!%lW$!s1&!{G8\!yA';!{:5U!x3$!{:15!{:1>!{:-_p!18m;\K!{,9!%5;6S\VQ\R!{,0!%6q$S\WO2S\XQ\AQ\K!zx,!zs=!zp$!zx&!zs=p+02\!zx%4!zx&3Q!1?5~!#7#$nQ\:!#7#$m!#7#1!1>n,!#6|$\?Q!1>_:!#6_-!0x++\@Q!#6,&!#4H&!0x+/6!0x+0!#4H'T!#4H?\GQ!#3i$\JQ\K!s5%!#3Ex!uQ%Q!0|Nu@Q1Y!1>_6\!$xv+3S\Y!wG+IUQ!~Q-4!~Q6!w<-QQ!}w'!|J'!w<05!w<1>!w<-!|JA!{x%!{`'Q\V!{ay!uQ%Q!1>b}2oQI|!$'h$!#?W0!#7C,!#67'aO2S\Z!#7P%JYf5O2Q!#7,%!#7&36!wW%5!#7&0\W!#6u+\!;;M0\[!#6h@!&@3%\\!#6h+\!#6h=\!#6h+\!#6h:!+[,&>!#6h4!x~$7!#6h08!#6h0A!#6h+L!&'J+!1&-2QK~QK{Q\!;:q/3@!%Z;&\^QK_QK~!#6;+!1&I<p+02f!yX&!yj-p!yg6!yX%7!#6;%6!#>5|1QI|!1<F3!yR-\9!yE'NQJ>!yF,S\_!yI45!&/1%!yI2E!yI-!3u20\`!yIA=!yI&a!yI,a!yI>a!yI,a!yI;!0R'&=!yI5bp!#7n+!yI'7!yI1@!#=3,dp!14i;K_QKX!#=9+!t@%?!yI+cQ\GQK_!yI,!yD=!yA$!yI&!yD=p+02^!yI%6!yI&5Q!1:W~!1:W$0QI}!#4%3!#88,!#3q-4!#3q54!#3q5!#8J,WQ!#3Y&!~+'!#8J/8!#8J0!~++T!~+I!}o'QK{!}py!uQ%!#<`v1QI}!19y0!w;/9Q!}Q-4!}Q6!w%-EQ!}9'!{d'!w%07!w%1@!#<M,!{dG!{O'QKX!{Py!uQ%!#<Mp2!3O|-!7t5,Af0Q>!/,}+\d!sP&!3OP3!s[$!sP,!$4+21Y!/-L&\d!$3q%>gO2S\!=y/'PQ>j!/+r&\f!3OS%=!/Ft-\f!t/$!3OS0!tF+!3OS5=rO3S\g!3OH+!/'t+1AQ\g!u<%eS\h!'c2-!81,1!s+4HT!$UQ'IpQIxO4S\iQ!23O'!2/~1!,7e$!&Ox%QItO4O4QK!%QO0Kh!$U@=1HO2S\j!$UC5!25p$!22B'J!3/n0!#^'$!tG'!22H$S\kO!$f_J35O2S\lO2S\!$fb%!26u'J0QEkQI{O4S\n!%J|337!x2%!$fb0!26G1!1-}'\jQ!1/LF\jQ!1/L$\j!1/L,\!3@N<\!3@NBIwO4Q!27;:J!%mP$!274&S\!38P%n!2s|%mQ!=em-!$DC;3!$9?/S\r!$9;%\rO2O3S\s!%w$82QO2O3QE?!$Cb$\t!%vM;!z72Ek!yx$S\u!y{%!x]'!u5,Oz!u55!$CC1\!vx$v!$8f1G~O2Q\v!-qL2\s!-qL@!u2$O4O2S\w!$8`-!s^$\wO!3JsUH]!}6+J4QIqO4S\x!|a,J2Q9b!xL$!$yp,2mO2S\!&&Y0KY!}+?IO2S\z!}+8!~P${!{u0!}/5!8pO%!2?[%S\|!}/>J!4bP$S\}QJ1Q!x'$!|a2!&&2$\!/L10!#3=1!|:,!19/H\!19/&\!19/-]0!|a<]0!|aC!#4>>J!8@v$HWO4S]1O4S]2O4S]!6Q+%o!zX&nQ2^fl!$;e5\gQ>g!-:\,C~Q>g!-l:$]4Q\dQ\!-l`3>jQ!-lU%!#9,-]4!s5&!-lU%g!-lU$]5QD>Q>gQ!-lU2]5Q!#8n0!2AN6!z?2Ek!z?$S]6O4S]7Q\yQ!xo'!ugAQPLQ!-k+7!sk%!t;&!z:$\!/&e$]8!s|'S]9!t#%PQ!vh7QPSQPTQ!-i'UHW!}#,7QJ8O4!tZ,Kh!uc$oO4S]:O4S];!}&,nO2S]!&8o0KP!}&?JO2S]=!}&8qO4S]>!#5C/9b!#<=%!|h>\o!|h%]?QKxQ]6!|h+\RO2S]!1Sf0!~o2!|7+]!3A,H]!3A,&]!3A,-]A!|^=A!|^C!#<d2!|^0>O2S]B!#3i%S]CO4S]DO4S]!0{y%0!xw&oQ2^fm!|a6]5!|a'!{B-!y[?QPfQ!-g81!z=%!vd/!#4s$!wl+\m!wl&S]FQ\~Q]!1GE$]G!t5&m!zj7S]HQPpQPqQ!-eE3lQ!-e+'\lQ1!-e+P];Q!zO+!yd%\!$qB$]I!|T$E!-Z$&0QPw!vZ'O5fm!'ji3]HO2S]J!-Yr%l!'%W/\lO1S]K!#UH+Q64Q\lQPtfqQ2!'GA2]K!xZ$!-bz&]J!-bz09Q!vI?QQ!-^5%!wX9!w9%!{J0hQJ6!#7O']1O!$X9&2o!-Ti$!wR6LQQ8QQ9Q!-^{3lQ!-^b'J5!wRB!-^b,!w3%!w^0?!#6=/J9!#=V%S]MQ]@Q]D!tu$!w`&Q>!w`ALO2S]N!w`,!'/`,J5O1S]O!#Z&,]PQ64QJ5QQ<fr!wc6!&3t$!-]D&]N!-]D0>gQQCO2S]Q!#9x5?kQ>j!-ZV&!#9x/Q!#9x+@6!sk$IO3S]RQ@9!s4$!-ZH-]R!#9u1:!vd6!vE%!xV0Y!}0$!#3G%]!8Ne%S]S!vb&5!~x5QQNQ!-Xd'!sO+R!#3I6QQTQQUQ!-V%UI{!#MS+~!1PQ$]T!}K,KYQ9b!u,$O4QK!/Np0K!%4^6[w!#8}6J8!#F~$!#<n$U!#8o>!%pE%!#:o-\o!|/$!#8z+AO2S]!'{y0KP!zd$qO4!#O`;J@O2S]W!#O\'O4S]X!#7A$1!-6L%0Q2^fn!#7A6R!#@|0=[Q\RQQdO2S]YQ!+OP7n!-Sb3n!+OM4>!'Ug$2S]Z!+8|>:7fn!&Oa%\Z!-K\&][QQl!sh$S]\O3S]]O2S]!/vG+]!/un2!#4m$!-S8%!sD&<Q]\!+OE8!1uI0:!-S0&]`!uL3Q]`!+OE:!t\+!+OEGnQ]`Q!uA%a!st@!+OE0m!v8'9!+n,$]bO1S]c!+O8$m!ut3bO2S]!w~$eO2Q]\Q]\!+O8/m!+O8$mO1Q]cQ]eQ!+O8'!,6e$!+?f$]eQ]cQQ{Q]bQ]d!'@8%!s2%]d!'W%/9!,aO$]b!'Vv%9!-RV,]f!sQ&!s]%!$3$$!tk%g!+O&3]\!-RV0m!tn$!vL$h!s6&e!s6$!+O#']]Q!+O#7o!vO'T!ya+i!s`%!+Nr2]^O2Q]a!+Nr3!t:$!+Nr,mQ\9!$%?1!#ze+!$yY6!'gu$!sC4]B!sQ58f!sn?h!sC>8g!sC?!s`6!'g^1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!'g^04O1O!%$}7!s`-S]j!sF4z!t$9!'gQ&!s@$Q!'gQh]kQ:aQ]jQ67Q]efz!#BT5jO2S]l!#[v$!'gT,!s`$O2Q]l!+No5]jO!+No,!#6J$Q{Q]dQ]b!#6/&d!s5&]g!#5_&!#6A$f!+No/]ZQR;!#;q$!+Nl3\RO2!-Q3&]m!+Nl%9!-Q3<mQ]m!#:_1!s9$!#<n@]hO2S]n!+Nl8mQ]Y!sy5Y!sy<]!/o%,\RQR?O3S]oQ99Q\R!-P}2!+N^%mQ]o!we$ZO5S]pQ!tY/!s5$!+N^2!3pZ6!#C^1Ek!#C^,!#Br&]XO4S]qp!#AJ;QRGQ!-NH'!sO'!+EQ$0!sg$]!#Kp-rQRMQRNQ!-L]3n!uv'A!-L]']Z!#:O%!+@jRIt!#X]+1QJ:!#F$-KP!u^$!5CW$!1{31K!-tx?!&g89J0!#Es$]:!#X6?]@!#FE$!w7/\~!w7'!#FE%KO2S]!3+70KjQ\o!#GU'!s:%!#kp1JLO2S]t!#jP%!#P>'32Q!-J~$1!+>l:]rO2S]u!+>l$]u!+>l,nQ\Z!#522!#wW'!#5O6!#=U$!sC4]W!#5z5f!sn?h!sC>!#=U$!sC;!s`6!#=U1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#=U05!#=U>!u{:2z!s}9!#=R&!s@$!#=Rjvf{!+>d-\ZO2S]!3hJ$PQ\Z!'NA%]!'NA&1!+>g-oQ]iQ8i!#PQ%xf}!+>g+oQ\!;+$3!$/L'O2O1S]y!sF4f!sF0!+q{,]tO1S]{!wF4!sW1|!sw4h!sF0}!sf4g!sF0~!sF4!sf0^0!wo3!#3,$!sF+!{45k!sF0!-Ms3!#33$!sF+3!sF4m!sF04!sF4n!sF0!;1+3!#3<$!sF+!+C@3!#3?$!sF+!2&}3!#3B$!sF+8!uV4r!sF09!sF4s!sF0:!t-4t!sF0;!sF4u!sF0<!t-4v!sF0=!sF4w!sF0>!t-4x!sF0!-^a3!#3Z$!sF+!$\=2!#3]%!sF+A!sF4{!sF0B!sF4|!sF0!?4#2!#3f%!sF+!2/v&!#3i16!}Q%S^E!uv32!u61F!sF4!u61G!t--!#3r&!sC$!#3r-S^HO3!s$[S^IQ:aQ^FQ:VQ]xO1f|!#JK4^FO2S^J!#JK3!sb$O2Q^J!+2y/^!0l8$!+?^/oQ]iQ:Y!t1$S^K!+?^,pQ\!w,4!#4F$7!u}'L!sF4f!sF0M!sF3JXO2S^NO1S^O!x14!sb1P!t&4h!sF0!/'J3!#4Q$!sF+R!sF4!sf1S!xQ3!#4Q$!sF+T!sF4k!sF0U!t-4l!sF0V!sF4m!sF0W!sF4n!sF0!,y_2!#4Q%!sF+Y!sF4p!sF0!#E<3!#4Q$!sF+[!uV4r!sF0\!sF4s!sF0!1nx4t!sF0^!sF4u!sF0!+|&3!#4Q$!sF+`!sF4w!sF0!;5d3!#4Q$!sF+!-SG3!#4Q$!sF+c!sF4z!sF0d!sF4{!sF0!<AN3!#4Q$!sF+f!sF4}!sF0!2`k&!#4Q17!#4Q&h!uv32!u61i!sF4!u6/!t'-!#4N&!s@$!#4N0jO3!s$[S^kQ:aQ^iQ]xf}!#4I5iO2S^!#Wn4^!#Wn%^l!#4I0!1K2$!+@D0p!#dk&C!,>/&^KO3Q\CQ:_!so%Q]x!+@D&\a!-J]2^KO2S^mO1S^n!+@D3\!/;0$!+@D$\\!sb&^n!+@D3\!-&g$Q^nO!+@D5?!-Jj'JD!#j1$^o!#hL%?!-J`6^o!s_,!-J`HJ!-,k%^p!+@77^pO2S^q!#Q6%!+@70JG!sa&r!u4$S^s!'To-!sG%25O2S^t!uU,S^u!'OM@^s!sd,RtO2S^!+=I/^nO1S^w!'S0d^rQ^v!skcJG!u[$dQ11QJG!-+H0^nQ^!/@P&^!$<P%11!s=%O3eS^x!+>u4^u!'VW+^pO!'VW,JV!-Hy&^y!'VWI^p!s_&!,Z8fJV!tQ$!u`%V!-Hy6^y!'V_/K3O2S^!-H#&K!,qk%^!-Hl%^!-Hl%!sG/!'VR-^}Q;<Q^zQ^|!sJ1=O2S^!-Hl+^zQ^!-Hl&^!-Hl+!s=$!'VRE^{Q^!-HlcK3QK!,qk&!ul$_0!+>k?^!-Ho0>O2S_1O!%&d,_!#OH$58Q^mO1S_!xu'!|t$_3!0xm?J!%&}-MJO2S_4!%&}/M\!%&p6S7Q!-EG,N8Q!+;T-3Lp+02jO!+;To^r!+;T3^rO2S_5!+;T+]\O2S_6QS!#gZ$S_7!'z5'^s!s`%_5O2S_8eQ:jQ_8O1S_9eQ_9Q;ZQ^pQ^np+03BQ!-Ci2!|%$!sA%QbO2S_:!+:e1!sb$O2S_!-jW&B!,O?&_<Q!+:e4_;!t\%^qO2S_=O2S_!xE$?!+:e&_<Q_?!+:e+^p!'ke%PQ_:!'~>$_@!t8,!w}$A!+:Z/^pQ_:!+:Z,_AQ_@!#8Y%B!-CK5_>!+:Z+_=!-CK6B!sz$;!-CK-!vP0!+9='w!}2&QkO2S_BQ^Kp+03C!-C%2KdO!$dy-_Cf0f}!+8~1wQ:8Q_B!#<Y&2pQ_C!t6+xQ!1q]$!t6%D!t6&D!-BE;A!#?p$!t@,Ef1!t@4x!t@$D!t@+iQ_E!+:@'y!t@$e!t@&F!t@&EQSB!2oc$f2f}!#<$8J{!+9L'KF!sf&!-2N+_G!#<;+J{O!'ik5_F!yv&H!#;z-Jf!#;o,_I!#4j@_!:Xg%QJe!#;o$_JQ!#;_f_FQ_J!#8}ceQJ!%]_&JeO2S_K!#;b4!#;H26O4Q_I!#;H+!vp+YQKHO2S_!+S7J_!3#w&!v6%!'}?c!1t'$Lo!--8-_N!'l{%_!+S50K7O2S_O!x@&K7!#;>$_P!xC&Q!#;>$!sG/!#;>-_RQ;<Q_OQ_Q!sJ1=O2S_S!#;>'_OQ_O!#;>%_O!#;>'!s=$!#;>E_PQ_S!v4d7QK7QLq!+8g?_R!#;3/BO2S_T!#;3/TO1S_UO2Q_2Q!#:{@N!;'@$QNI!%>o5!&ol%_!3[a6QStQ!-<Z&P!+5fpJg!~g%_!>~_+_F!#:x$JgO2O2eQ_6Q!#:W,!sZ%!#fK$K!&?#$!sd,_H!s\'!#4r-yQ:8Q_F!#4r&!2}-&!+5f$zQ_G!#4g%F!-;{+A!$j}$@f3!#4p:!sN%B!-%\1AO!+5f'K7!#5-%!#4N+_W!-;{2!83A%!#553G!#55%X!#55-KH!#55-Y!zaBX!so$M!#5&hGQ_MQ_N!#4#97O4Q_Y!#4#,W!#4#+:O2S_Z!#4#JW!vX&!#4#$[!|ql!#4#-\!+5[%_ZQ:qQLvQLwQLzf=!1{%$L|QL~!|ZBM5QM7QTBQ!-1O0M6!-1O3L!xZ%fp!0y]+QQO>!sD,p!%Ts&ep+02o!-1@vA!zb2@O2S_]O1S_^O2Q_GO2S__!z7,!-1F,!8LM%!}90!sQ%_X!sI2!++_-z!|~$G!|~'!|`1!++_$!33Y&{Q_W!}4&G!#E<$!|}5!+&3&Lr!$~t'Lr!|j&`!|j,`!+&{+_a!sV'!+&{6Lr!#S]$_bQ!sf'!sW+!+&~4KL!sL1p!1#S$!+&tB_W!}x&c!}x0:!}x/d!}xBc!so$[!}xiWQ_[Q_\!}x:8O4Q_d!}x-!vw'YQ_bO2S_e!}xK`!vh&!#S;f!2,{$Ly!--M4_e!#>s/MFO2S_!,xY&M!:jp%_g!w/&hO2S_iQ1XQ!sJ/!#>v/jQ;<Q_fQ_h!sJ1=O2S_!-XE+_fQ_f!#>v&f!#>v+fQ_f!#>vFgQ_!-XEcMFQM!1Rx&!uo%!-XE;S_mf>O4Q_!-XH0DO2S_nO1S_o!v_&2vQ_n!|J%p!#?/D!#>c%S_!yE+!+jg73!'-S%_r!#?:5S_sQTdQ!,~`+3RO!'|#oK8Q_!xl$!4hT$!}I$S9O2S_uQK!1LU1K:!sR&vQ1JQ_uQK;!sG1Jl!sG&w!sG'<!~]0!#@40XQ!tC%_c!t81!t,&c!t,1!sz&c!sz5=OQK=!#3Q%!'|#&!#68%Q:7f{Q:!uZ$!#6f$!,~N-A!2+?$_`O1S_xQ^Kf}!'|#,3AQ:7f|Q!s@$O!'|#%}!#fL%MF!#fL/!'|#3~!sN'J!sN/O!,}}6KO2S_yQTnO2S_zQ!$U2'!,|_6M\!,uL&_{!,vK$_|O2S_}!$T3'_~!$T35K!,|R&!sD&!,|RJL!,|R&`!$VY22Q`0!$T3:!t\+!,|RI`0!uA%`1!st@!,|R8MO!+?#$`2O1S`3O!,|E5K!+m[$`4O2S`5!,|EB`3Q`5Q!,|6'`5Q`3QQ{Q`2Q`4!#YR%!s2%`4!#jd/K!,+&$`2!#X~%K!,|',`!#YG&!s]%!#4D$!t_%7!$T#,!,{x2`3!v8&8!s6&5!,{x0_|Q!,{x?Mu!yE'`9!,{k8_}O2Q`1!,{k5`5!,{k0M!#{23!#@@$F!#qb/!sC,f!sC?!,<n&!7_u2!$614!sm@h!sC>8g!sC?!s`6!#|21!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#{N0F!$=d/]x!ug32!th/S`:!sl-!#{7&!sC$!$=Si`;Q:bQ`:Q67Q`5!,{p6`:O2S`<!#{73!s`$O2Q`<!$T#5`:!$T#-!#6>$Q{Q`4Q`2!#6/&4!s5&`7!#5_&!#6A$6!,{p2!,{h6_y!,{h+`!/~/&K!,{h>`!/~/2!s9$!,{h@`8O2S`!/~/91Q_z!sy4_z!sy<`!/~/,_yQU>O3S`?Q99Q_y!,{Z;`!,{Z+`@Q!tY/!s5$!$Sz2M!$Q^AKV!$Q^'NzQNqO4QO_!sB&Nn!1Yl0!5<@%`!6pt$N!6`D0O!'bk>1]O!$Qo7O2O4QO!+6P&Nj!t>0\!'g}%`BO!%'F@3!%4u0!82#$`C!$RK$O!$ss&N!'e:&K>O2S`!9YM'hQ]<!t7&E!$Rg,!su+LO2S`FO2S`!9Qd0N!6bt&KJO2QNeO4QN!6`]&N!tc0!#:i+!7`M1S`HO2QKy!#ou&S`Ip+03C!$Wb%BQ!,v5/UpQ!,sj'!sO'!,sC$BQ2^Q_|!$X3,`JQUvQUwQ!,qw;`F!,qw-!#>c$!$X3RKy!yS,lQNv!y+/NgQEk!v5$O4Q!1^U1!1Vc1!yB2^!yB9NqO4S`K!x?0EkQ!w{%!y4D_yO2S`L!y&&!{H-`CQ`A!xf7MO2S`!s'$!7Ui0O0Q`D!zx5!x^8!7S51S`OO2Q!{6'S`P!$Xs$DQ!,pa$C!$Xs:`JO2S`Q!$Xs$`Q!,pa/M\!#9j2!#BQ$G!#:/8!#BQ$!sC4`H!#:Z5f!sn?h!sC>8g!sC?!s`6!#B51!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#B50G!#B5G!si5!#B2&!s@$!#B2jR!,pE&!2P0-!#q/$`R!$XT63Q`!,X4%!,p5,Mu!u~3!~I%H!vC9!~I%!sC4`O!vn6f!sn?h!sC>8g!sC?!s`6!~I2!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!~I1H!~IH!si&S`S!sl-!~L'!sC$!~LkTQ:bQ`SQ!,oi8`SO2S`U!#MU4T!#MU%U!$If/`!01s$!,oi1`9Q!,oa1NH!vX3!~{%I!vu9!~{%!sC;!#@N&IO!#@N1V!wg6!sp@h!sC>8g!sC?!s`6!#3B1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3B0I!#3BG!si&S`W!sl-!#3B&!sC$!#3BjXQ:bQ`W!,oH9`WO2S`Y!#3B4X!#3B%Y!#3B0W!ti$!,oH8NH!+k]/NHQ:_!so%!,oH,M4!,nd+!$Uo2M4!sg%2Q:eQ_V!,o5<_!+lG$!,o59Q!,o5'M!-eE$S`Z!#j<%Q!,o56`Z!s_+!,o5IN0!s~&[!$Uo7`[O2S`\!$Uo7Mf!sa&]!,'`$`!/[62Mf!,?H$`_!,'k,`!,%gA`^!sd-GO2S`a!,'vg`]Q`!2m;dfQM!/Ty&Mf!,S7F2O4Q``!$%$+`[!v@&Y!wD&!,+v%`b!$%0I`[!s_'!,+veN0QN!=%,&N0!,m<6`b!$%8%NP!#Hl&g!$%,$`!,+f%`!,+f%!sG/!$%&-`eQ;<QNPQ`d!sJ1!yJ$!,+f+NPQNP!2OQ&P!$%&'!s=$!$%&E`cQ`!,+fcMgQMg!xN'gO!,l|@`eQ58QN2O!$@u&N3!,+TFRh!$Tj-Rh!$$a7^!$$a$`!2qX7VZQ!,iR0`g!,iR43^p+03<!$T|p`]!$T|3`]O2S`h!,Ox4`^!sM%`hO2S`ieQ:jQ`iO1S`jeQ`jQ;ZQ`[!,ds$3TQ!,hP2!{M$!sA%!#ys$k!$Ti1!sb$O2S`!/q}&T!,hP&`mQ!$Ti4`l!t\&\O2S`nO2S`oO2S`p!$Ti&`mQ`p!$Ti+`[!$Ti'`k!$Ti$`q!t8,jO2S`r!$Ti/`[Q`k!$Ti,`rQ`q!#7S%T!,hE5`o!$Ti+`n!$Ti6T!sz$l!,hE-!vP0!,hE0Mg!#75%!,eL%3U!,hE2N!3//0`t!,h8:`s!,h8,`t!,h80N1!t6&u!t6&V!,h-%Pz!,ga:`u!,ga,Pz!,ga0NQ!sv&v!sv&W!,gT'3W!&OU$`w!u;,P7!u;1x!,gGA3X!sj&y!$Ty'O!-'<%`z!#:L'`z!#;E+`yO!$;p5`v!z-&{!#;+1NQ!,g:2`!/[_A`{!sa-GO2S`}!#;%hvQ`}!#8acQQNQ!#8a&Q!,g:J`!/\C,!vu+Y!w3&!#>C$~O2Sa!/\CJ`z!sb'GO2Sa!/\CcO?QO!-%E&O!-%E0Sa!$?@&a!/\K0R2O2Sa!,f@&R!,g,%a!,g,%a!,g,%!sG/!#;=-a6Q;<Qa3Qa5!sJ1=O2Sa!,g,+a3Qa!,g,&a!,g,+!s=$!#;=Ea4Qa!,g,cR2QR!,g,&!ul%!,g,@a!,g,/3TO2Sa!,g,/a!,g,IRk!#;R/k!#;R1S!,VF$Sa:!#;H1W=Q!,d#%3b!$U?p`!,sN%`v!~z,v!#;;$`wO!,d#8`w!#c6&!1il$!sd,`{!s\'!,d#3`v!#5j&`wQ`x!,d#,`z!#5_%X!,d#'3!2Fx$3R!,d#A3T!$M[1SO2Sa;O1Sa<!#5R$R!,d,%a=!uV+a=!$UE2!0X9$!#5Y4z!#5Y$a>!#5Y-`~!#5Q,a?!zmB>!t@$1!#5FhzQa1Qa2!,d,=a?!#4F+!ui+Y!v#&VEO2Sa@O2SaA!#4FIa=!sb'GO2SaB!}0ia!,d,/aC!$UP%aA!#4>0bO2Sa!/]%&Rb!#4>%E!w@&F!#4>%!sG-!#4>/GQ;<QaDQaF!sJ1!x@$H!#4>+DQaD!#4>&D!#4>+DQaD!#4>FEQa!-=>cRbQRb!#4>&!ul$I!,cx?aG!#4>/UO2SaJ!#4>/J!#4>Iy!#4>$Rz!#460!$bL7WRQ!,_90SV!,_923!<7n$!#b/$^!}z%c!}W0]!#Yu$c!sG,2Vp+!4xe%A!$Y^vS!#3%1RO!$aB$`zO2Sa!;kJ&`z!$YX-!#e>$!#5R0!sQ%a>!sI2!,_93`z!,_9/!#4y'!,_9:R!,_9%aL!s4'}O2SaM!&Y27R!,_9%aN!s4'6O2SaOO!&wf9Y!#D;$a!#DK&Y!,_9$aQ!&YH-aR!to$f?Qa=!#71%Y!,_9BR!7Gu+Rb!#6a%S!#6a+S!$[<+aT!sV'!$[<6R!7H>%!sc'!sT+!/cI:Z!uH&U!sY1!sA%!$[FCa=!#7y%V!#7y-a@!#7y-W!~PBV!sY$B!#7yga=QaBQaC!,_<=aW!#7y,S!#7y/b!#YD&a!3MJJaS!s_'!#YDe!#4e$aI!,_<4a!3M90RgO2SaY!xa'!#YG%a!/a{$Sa[!#7p%!sG-!#7p/\Q;<QaYQa[!sJ1!x7$]!#7p+YQaY!#7p&Y!#7p+YQaY!#7pFZQa]!v1dgQR!#YG&R!#YG>>O4Qa\!#7m/VO2Sa!<G=/a^!#7mH!#Df%!s_&SQ!#E,2!+gf%a!+g71QWhQ!,X0+3d!$[/paLQa!wh$`Q!}2+S9O2SaaQaM!~91aN!sR&b!s4$aQaO!sG2P!sG&c!sG'Q!~F0!,X02!tC%aV!t81!t,&V!t,1!sz&V!sz5=OQaR!#3:%!$[/&!#6'%Q!,X0&a=!,X043S!,X0$aSO1Sad!,X023SQ:7f@Q!s@$O!,X01Rg!#kQ/!,X0;Rh!sN/!$C,-^!$<XAN!&5$+QZQPZO4SaeQU!2zv3O!7%-%afQEkQO`O4SagO4QU!4pC0UA!$<o>n!$<o8P3O4QU!1<7&RR!t0$!8}=$ah!$B}L[!#3#$!6O|$QU!+Qx3N!+L}%aj!s`3Z!s`%kQO!//+-SOO2Sa!7|79OH!ss&mQRXQOiO4Q!1>I'!1fs11!#{{&!7k7/!up$N!6O<&an!$=H$T!$BW%SQ!,F6/X@Q!,Pd=!ww/a!4EB2p!0jh$!&o+$aoO2!x'$!x$%!v|'anO4Sap!tO%XF!tO5O7QXHQXIQ!,NvUNm!yx+RQQQ[O4Saq!yN,amQ9b!v_$O4QU!1jm0U!+IZ>1o!yd:Z!xl/aj!yd$!xF$Sar!ydM\!vO%!3#?%!v~/ai!va'!sY2!?v64UAQak!{F5!y48Y!y44!{j%O4Sat!y4%U!wc&TQ!,N-?SOQXSO3SauQao!'wQ%a!+Hv3SOO!,Mx'aoQ9vQSO!,Mx0!yN'!4R~/^Q!y??QXVQ!,LH'!sO'!,?a+_O1Sav!,5n7aw!z59bQXcQ!,IpF!yk2!{l5^!+?j+!z,,!y%'!w%+!#YO$!w$:!,Ip3>g!,Ip&XfQ!,II3awQ4YQav!,II5XhQ!,I3$QXjQ1Y!,I-$\MQ\Y!#:%$!s1$!&q|+`!|vEO!+`a+UQQRR!|]/!#7=1!v-%_!v-,P3!v-%!$Q?0UW!}5>20!}59Q[!|=%a!2^'$!||;al!|g&!wy-as!w_'!#7#%TO2Sa!&n'0UjQai!~B5!|`8Z!|`5!~f$O!&#&%VQ!z3%UQ!,Fi5\MQavQ4!,F6,avf0O3Say!s3$y!wc,e!wcEPZ!wc,GQUj!uZ'p!1vk%a!6&B&U!8:B0!0[k$Qaf!v5,p!1NQ$Sa!8[&0UD!ws?5!ws9UAO4QU!+$\&U]QEk!yP$O!$RVDSY!,C_&U}!sf'J!#5h2a!#6C$|Qa!3+n7!&47$a}!u?1R!sM3!&vT$a~QamO4QU!4{a&U!6vG83_!xe4Q[!xe/[QY3!y5$Q!,Bb2pB112[Sb0!,B\'av!+kT$b1!'xX-3d!x`F3!x`,Z!w/&!vG9!0P7%!vB'az!v,>!xF34!xF9!vG4Ek!u{+!}I=!:?O%!x~/a~!x~&!wZ3!78#%!tw/eQax!zh$!#3N+U!}P:^!wi4PZ!wi'Sb2!wd%X\!{Q$Q!,AzNErO1Sb3!,AC7b!,PW-sO1Sb!,GY%b6Q4vQb6!sE&E!@Qg$Sb7!#M0%b7Qb6!s2&4|!sb$f0O4Sb8Qb7!+>f%EuQENQEvO1Sb9QT\QT]!#Nc;T>QTAQYa!01\'!,5o'T?Q!,5o&QYdQ!0H~%O2QT@O!,0s/!s@&Q!,5Z$TcQ1ZQT!<n[0QYiQ!029%Q!,5&1VB!#Oj$b:!#P6$b:!,003!sI&!,4p/V!tC&!,/{0!s<'!,4^-VM!s:%VMO!,/n0!s?&Sb;eQb;!,4L/EO2Sb!9e3$Q!,494FO2Sb=Q!,49-b!&k2$O2Q2N!s3'Sb>!vG1!s>&Q!,41:GO2Sb?!sb&@O2Q1ZQb!:$`$!vg/!sI&Q!,3~:HO2SbA!sm&!AOl%bB!vt4!sI&!,3~8IO2SbC!~,&!w%0!s<'!,3~7JO2Sb!7PG%bD!w62!s?&SbEeQb!<Ry$!,G3B!+'X9!,1yVu!,1n/O6!,,1B2O!6QxB>p-0QEv!,'y'f1!#Wj'!6XY&!9$1+Q5heSbF!s3$^!s+$_!s+$`!s+$!'~V$b!s+$c!s+$!+#&$!tI%!@b$$g!s+$!,$9j!,$32av!#3o%G!#5%;b3!,$37b!'$R&b!,$v%bIQ4vQbIQEt!xn&EtQbI!s2&5j!#4c,JQ!8KS&QEuQEv!#IQ+i!#:qAaf!#:q'azQUeO!/Zb>p!1-Q$!#E8&!/ZX$SbKQ!/iN1!/n41!#:~19O2SbL!{&&M!#9&+SbNO2SbOO2SbPQUJO4SbQQ!/p,'UDQEkQU!8[iBUd!#;8%!/hS&U!@?023eO2O2SbRQ!/gm$SbSQU!1j$0U[Qa}QU]O4SbTQ!#Bt'U!#OM9c!#;A3a!#U[&bUO4SbVp+03_!+8n$3^Q!:Be/!+Pn-!tR/!vu/!u~2Ud!u~+SbWQ2^Q!t5%X!t5%Za!t55O7QZd!+Pk;!vh5!s+/a!#UD+a{!/`v%!/bh9!y:%i!y:-!/n]$bYQ!/t`1!/eJ1!y:2:O2SbZ!#A=5Sb[!zd$Sb\!xQ09b!x<&!y1?\!y1&!{G-Ud!{,+]QU!$t$0UHQbR!zG&^!wG0!xt8!7;0/Sb_O2Sb`!#H_%!t0%aO4Sbbp+03`!wk&_Q!:=,<9HQUc!'>0$bcQUc!#UL%b!6%|0f!+NF$bdO2Sbe!sM8!#Us%UcO!+NF'beQ9vQUc!+wk0!ss&!+NH1bd!sA%=pp!/O-%6O6SbfO5QZ{Q!+vT,3!7Wr0!xb/!wt2U\!}2+gO4Sbh!{&$a!#IB$!v:9Q[2Q!+sU7bYQ[6Qbg!xg%!w&%i!sn%!'MX$!w&3SbjQ[:Q[;Q!+q~=bYQ[>!s|0!sy%[?!w}9!sl,!tK'!sPBbj!+qZIUE!/k^/!||5j!||-!#^R$bk!+q>+US!{V1X!{V+lO4SbmQ2^QUk!uU%a!u'&`Q!+\L:!+nTFbk!wW$l!vY%!t&+!#Y{$!t%:!+nT&!+n8%df=Qb`!+I/%9fJ!'LW%=QTzQ!+n3E3dQb_O2!s'%!'X6&bnO1!$[>61fQ!sA<g!sA<8!s\>h!s\=!sw>!s\4!$cG,!sA=k!sw=l!sA=m!sA=n!sA=o!sA=p!sA=q!u3=r!sA=s!sw=t!sA=u!sw=v!sA=w!sw=x!sA=y!sA=z!sA={!sA=|!sA=}!sA-!$aq^!uq'!+me,!t#$!$c[+!$cR+y!vO<2!uV4!$ch&!s>&!ts6!+me'!}z$bnO4eSbof@fKfAf?f>O;!+F_1!#H?;!#H=$!+L/@!sJ$!+mK$\Y!#a&+!#`u$b0f1Qb1!#Hn%b4Qb6Q!#UM1b9!#Gh-!#CE'\p!#CE@!#B_&[Mp!#B_6!+lL=!#>T&!s`%!#>T;!#>F$bf!#l'-i!tE@Q[QQ!+jh1!#D`$!s2&!#Fy,!#Fh1bP!#FD'!#7h$_!+cH$!uN6VQ[WQ!+hz=b!8uK,!#BE-!#B419b!#Ab'!#<]'Tp!#A\DbO!#A\%pQbO!#A5&!B,w%Q1PQbN!#AZ%qO2Sbr!sK9!#AZ$bO!#AZ,rQ9vQbO!+hz-!sq&!#AX2qQbNQ=pQbN!+hz'[^Q!+gh,!#AQ'!v%Jb[!#De,s!v+?Q[cQ!+e/7bYQ[g!#@P+sO4Sbt!sn%!'_V$!#AN4uQ[kQ[lQ!+cX=bYQ[o!s|0!ti&pp!#ANBt!sPHbu!#AN=!#@=$!vD&^Q!0:8'Uf!#E50P!#J''Sbv!#@j'pp!#@j>!+c4Gbk!vs$!#@j%!t&+!#@jBpQ2cQ!+bp%cf=!#@g&Q!#5X/!+bpL!+bj&bG!#i84!#e@'_p!#e@>bHQbIQ!#V74!'m0$\L!{C$!'hd&!8XN,T=!#BG/!@7P+3!7=d0bwO2Q!s'$!'mC:!@H~$3hO!'i@/1Pp!0o+$lO2Sbx!/He$!'s`7VB!$?G'VB!'sS<VB!'sS'VB!+:%>4!@Xp%by!s6+!'s`1p+03!@J]03!@J]04!@J]&7!-L&%p!-3F%bzp+03!vE$fp+03e!wu$p+03cQV!#43&!#Ra1!@6R7b{QV!'77/4!@Wf%b|O2!tB,0O2Sb}QVpQb!'o{&3!#Vz$p+03!u0$\p+03[p+03Zp!y?%{p+03Xp+03Wp+03Vp!/$W&Tp+03Sp+03!@Jf$3!@Jf%3!@Jfw!2{''f8!+,b4!sA&!v2+!6'$+Sp!zW0g!zW,!7`?0b~O2Q!s'$!zW;!@KB$3g!zW63!@Ws$!#B~1p!-aS%c0!#B~/!zv:T!'{K+T!'{K=T!'{K+T!'{K:bx!|>+!zi6!@M303!@M3043!zi62O2Sc!us$!zd3p+03bQb}!zi9C!zi7c2Qc0!zi0!@W`%c3O2QVmQb}Qc2!z\'!zW=p+03!@N#%!zW>p+03!@N#$3!@N#%3!@N#w!#5p11AQ!8y8,T?!zB0!7>=+3!7I$0c4O2Qc4!+1'=!@>2$3!@Mn1c3!/U~$!#5f8!8xG+V!8xG=V!8xG+V!8xG:b|!#3c'!yn6!@MC03!@MC04!@MC54!@PO$3i!w\$p!#5`0Qbz!yk,b!3,X/!#5q+VtO2Qc1Qbz!6={+ap+03`p!#50:!yH&!yZ-p!yW6!yH%!@Ly%3!@Ly}d!#5+'9!+H%7!#5/'!6F$-Sq!yf0!@L7+3!@L70c5O2Qc!+7k>!1>[%!@L:1b!&z`,b}!#4kFV?!y{,?!y{>?!y{,?!y{:c3!~u+!y{6!@L#03!@L#04!@L#,Vup!yl6p+03dQc1!#4^/!#z$&!yy/!#5%'!tZ%!@Kh&QVpQc1!z',!y~=p!$,L$!z'$!y~=p+03!@BS$3!@Ke%3!@Ke}!#4S%1!<]4%AQ5hQ5hn01124!<]/$100!s'&!z^$SQ:!-Su'f:!<]5$!<]'&p!+qq1!#uaD!#TJE!+yLG!s0$!+yJ$!+vk~!+vk%!s+$!t<$!+uw~!+x%Fp!+u},!s245!s+$!%{b$!+tlAQI]!7x94!7s2&!722$!7s2;HoQ!7TO&!+mA$_QI`QIaQ!7R\1Id!7R$N!/6L5!7Z~C!-1JD!7Ze-!7Yn[JJQ1Jf2QIZO2!7YUBQ!7Y6t!+y`B;3GE!sQ$3;!|I'212J!|L4i3<2b!+|i$<!sb%!yv,p!yn:i3=2FM!t'$=i3>2FV!s2$>!+|06!$FI$!uD%i3?3N0'!sk$!v%%W!u]-!s2+012W!$6E&_!-$y$!zT/VQ!#ywC!:=w1!'tfCT^!'tf%T^!'tf,c6O2!'tf9c!9vo5c!/%w%h!9\m$!9T[$!9S?3!#9V%yp+02!3~M&!9SK%!9Vs1E!4SC6T^!#{&5!9RzAh!t:0!'oV%Sc8!#{>;E]!'y%$c9!9Vl/Ek!9VU%!$%V12!4#d$c!4HN0!9Xw1!w2/A5Qc7!'x60DO!9Z%$!sb&0!#{x72!4$;/!s^$B^!uC%;!#a9%2LQEHp+02KQ2^fI!#Wo5!$0-4Er!$0-6!#f^2!+qG-SO2Sc!1_Z/c!1_ZH2!%?=%c=!$e6-c!1_W72!2D]%c!3b-$Sc?O!$eC0!-ML&2!2D>%c@!$>H1c>Q!$>H-!so&O2Qc?!$;#0!s@&Q!-L|62!2=\%c!:<x%cBO2ScCQ1ZQcB!$>k3!sL&Q!-Lo62!2+2%c!7@w%cE!ux%cE!$;&3!sI&!-Lj42!2'&%cF!$?,6!s<'!$?,-F[!s:%F[!$:u1!s?&ScGeQcGQYaQ!8X'&!$>x0fvO2ScHQ!$>u-cH!$=t%Q2N!s3,!vq0!s;%!$>r2Wt!#33%IO2!va$I!sb&!va,!sI&!$>e/H!/DK%H>!vI4!8Gl%!$>M/Xm!#3+%!v<0!s<'!sP+FfQFe!v43!9=U%cJeQcJQ!$;@~!$;@9!#8b5!#;;%W!#;;9!sL%j!%X]$2MO1f0O6i3@2N0pB013@f0O1QENQEWO1!-j$/!sX+!'z>%!$TZ/!sO5N!sO+!B>s0!sP5!7uo$cK!sS,!#:^'!9j=,!9es4Ei!#9&<!t#$!7C9$cL!#9,,lQ!9cc-!9cG:pB!9cA0!u%4O!uS+Sc!->R$!#<e:!#914!#8x1!u,%cK!9hW'Qc:Q!#7J/Fp!#7JP!-iN1!u$%R!#\$&Nf0O2ScO!$Nq6!sg3!vY$1YO2ScP!u\&iQ11QcN!t<,Y?!sp/0!t=,Q4o!s3/p!s3-!#8n-!|O$Q!#8n/Q!#8nH!2XS%cR!#8n/R!#8n1!#95%!#8^11!/Vz?!-QVQ!:IiE!<RI,!,M6-!:Jb^!-iU,ScS!:JZF!<kj%Jf!<u['!:Ji,!$~-%cT!#Hg-!x>+YO1p!-o~$!s{$!,:jLcU!ym/!xq,!yl%V!yl%!9kq&!sE%T!sE$f1O3ScW!#:;&!s@-O3Sc!-f%/2TO2ScY!yZ0Y!yZCc!>Wy/c!>Wy%cC!#>u2!#>-'!#>h'A!#>h0!>X=&QcB!#:u1A!#>h4!#=^$ZQcE!#>M4D!#>M7!#=>%Sc!,8o$QcZ!#>@4F!#>@4!#=a&!#:u0!s<'!#>3/!sd&FF!#:}2!tH'[eQc[!v&$H!#>31Wt!#>%/!#<}%O2QcI!v&1!#=?'!#=y,!#=?$ZQH>!#=n3!#=?'!$UU0!#=+%Sc!/hn%c\!v&4!#=O3Yd!#=>&!v&3e!#=y2SQFR!uz3!9]W%c]eQc!-X,-!#3C2!,ZI>N!A\{-!s2/!,Z7D!~f@6F!-`60c^!#T|B!$VT9c^O6Sc_!,J-C!-`-[!A|W+c`Q5x!#5Y-b!,JKK>!s+$!wK-!w}$!-{v$3Q[u!$WK'!yy+f2!>Hi$!,[IA!-[%0!Bvf%!8;H$sO2!s5,fCfK!,44$!,[@%Q5h!u%%!#Cz~!#CzD!#D$1!#6m%c!-x?$!#>e;cO!#O17!sC&P!#VK%!#>-7G!#>-7!#89,cV!se%!#O{$cWQENQcXO1f8!-or,zQEx!#7w%O1ScaeQcag04Ni!9y<&!9{{0!9y|%yQE|O1Sc!3vn-!9oI&!9yj-1g!9yj,!sT/Q2M!tJ$|!#S#/3O3!#;V$!tk&!9];&WQF@O2Sccp!91q$!tR&ccO1Scd!tR62@Q!sS,!t\%ccQ1g!sY$!t\&d!t\4cc!t\3!#D|+^!#ZcD!#U[1!97pImO2Sce!#Zm%ce!#Zm-!,wa$!#Zm7f!#Zm5!6wm$3hO4QF>QF?O4Q!9zM'F!=h76!Bx=$!9vp$O4QH!7s@0G!/U-6c!#7l&!#W{/EgO4Q!9y5'F!8e=6!t:+^O!$W&@!#ZI1!$xY$3xO4Q!9}]'!9}L2z!t/0\!#[86!A|W$!t9/!9}@1!w\+ceQA5Qcg!#[50EmO4Q!9}6'!9|}1F!+UF$E!7s[/T!#Zv%SQ2^fQ!#JR-!9yV-!9wo+!{9%F!<$U0!{6-!9nw+!{6%FDQ1gQFD!{6'2y!s3$!{;4!s;1O!&hX&1Q!9fS1!#~#0F~!tB$pp!8l@%chO4Q!9N1H!#4C%f!uH'!#~X/!9pz=yQF]!sQ/Sci!#9K$!9r@B!+}C&;!9WU-!$7C8F~Q!u@%!9FpA!u:3!,NN/!,7i6ci!sF+3Q!9fY<!ty$2Q!9Po1!u}2!#5J$bQHLO2ScjO1Sc!6as-cl!#|20Fb!9a35d!%Uo$c!#{U0F!'f{,F!'G|0cmO!,,w>2!2TC%cn!#{e'cn!#{e<cn!#{e'cn!#{e9G7!t%+!,,w2cop+!9Rp'!#{h%2f!9Xc0o!$&e42nO2Sc!zr$!+|<7QG4!#4{/X!7#45cq!9Y1+!tm%!Czb$ScrO2ScsQFPQG4!,-O+Zp!9Sp?!+}}%!9iQ2p!9O00O!s2$e!9XY%d!$''z!9Sn/1g!9Sn-y!s3$!#3C3!s;1!9a-?yQFp!}u1t!zf2s!#<x&jQ1gQcj!tK'!{D/!#<x&!?\D03ScuO4Q!9caH!|r&2@Q!9}1,!9Zm3c!31m+!9V%,b!9Zm5!|Y/!9V$,UQ!|A'!zl'7!zl18!zl8TQ!z_B!z?%!z#'Qcq!z$y!uQ%!$@,t!9gu,YQ1gQFY!#:?-Y!#:?6!%CJ0!9Zw7ct!wt7sQ!y,$!9\RB!#WL/^O2ScvO!#WL-!CXe$!#WL=FM!#WL-FM!#]s1F!B/@;!7|-_!8n`'!;-5+3Q6Ig04PG!sF&!,it,!#\gD!vh%1Pf0!sx,!;-5$!wC-!vP$!#\`+fO!7|AP!t2'!se&_O1!t:0!s=-!tB-!#M,%!sE+!:8Q/Q1!7`H9!#FA$!8}y0cw!#3y1u!$8m-2fQHPO2!s'$Scx!zR%!u\&!sk/yf5!$8o4!8ds%2f!$?W1r!#<@,w!#<@0z!#<@@!2V]%c{!#<@+{!#<@={!#<@+{!$Nd>2!$HP&!s3&!#<J3|p+02h!#<J0i!,CC02!#<J43!v9$}p!,=m:!#<s+oO2Sc~!#<W/YL!#<W4d0QFw!#<W-3!?8G%2Sd1QcpQc!,JH,!ts$\p!:#='p!#5a0!#5R%!:#6A!#5R$h!#<T%g!$@Y|2!{h,`!{h/!5@j$!{3=!${f0d2!{31G2!{30eQHbO2!s'%!{0+!{u1d3!tW,e!tW/Sd4O3Sd!#De4f!{K%e!#De1!+<V,G4!{K0d!7hI@2!2qV%d7!{K+d7!{K=d7!{K+d7!$AL:r!t%+!{A3d8!xG$!{A1h!{A11!{A,Iup!,Ax:Qc!$Vr0YI!{#69!#D~+!{#%0!{#+:QFwQcp!{#,!zz=p!#tY$!{#$!zz=p+02O!{#%g!{#&f!$AUv!#711a!#71;!#=-%w!#=-6uQEzQcxQcyf4!$V=4!#6H/!#B/+crQ!#60&!#4Q&!#B//i!,H002!#B/,!#4D=c~Q!#3o$!#3Z&Qd0!#3[x!uQ%!$[6v!#3U,a!#3U/1!#A_4d2!wW6G2Q!~J-4!~J6!#FV,zQ!~2'!|]'!wM0h!wM1!|]+T!|]C!|=%!|$'Qd!|%z!uQ%Q!7_Bw2h!#a8A!#]/1!#a8CWt!#a-%Wt!#a-,d!8R/<d!8R/4Sd!03x%h!9bq$GT!9?+$!#`S%k!#a-5b!#8R$=O!9cO$Sd>!9;N-!s+%!9B{12MQc!/cL,!t@$!9Mx@h!t8+!9Mh%O4Sd?!#a/=G!,6v$!9Rc;!{h%!u2&!9Rc+!sJ&FKO2Sd!s{1H!#`q9WtQA5Qd<!#`q0!9Zh$!#fc&!9tm1H!;]\$!9eV$O4SdB!#`t$^!#`t%]Q2^f[!z0'Q!0BIGE!-\Z;!;Wq'dC!s/%!s$,SdD!s95!-f\$HQdEO2O3SdF!9oG;d!44^&!sA%!4xC-!t:$2O3QDXO4SdG!%pH;!{X>!#4W'b!#4W-O2SdH!za6!z6'!y,'dBO4SdI!vv%!sw&!-^F,!CVU,dJO2SdK!w@5!,K^1dFO2Sd!4682EHO2Qd!=8M3dF!,K^@!v1$O4O2Sd!=8M/!s^$d!=8MWF!<1|+!9]e&H6QH:!9M=$!9Z}6HC!~;=!w@$c!}%&!9Zk%HEQHJO4SdN!zo%_Q!vU%!9WA3!$~p0d@QD`O3SdOQd!3Ix$AQd!4:n'!$~K&!}=$!;Y/-dHQ9vQd@Q!;Y/,!y#7!%p'-2hQ!xb'!x@7!-f?B6!s%ECH!|A3!y_,P!s95Q!|\'Q!|\%RQ!5G@7!sa$!-f0+CN!-eg%!<;&$SdSO2SdT!|T&!uX'!,I7$!zrARO2Sd!-oo2dKO2Qd!7Bt3dR!zrBT!zr+!4f;/!s^$dVO!9isS=!~N9c!~N1!~K+!{;1SdW!{>/dNO4SdX!zU$!9jE$!zT:5!'@t%dK!-fC+dSO3O3QOzQP?QdJ!5?Q%dSQ!5?F$Q!,OY'd=!,OY$d!,5[&!5?90!#;Y$!9a>2dZ!#|L%!4rY&!#<$'Q!#YA%AQPDQ!sM+!5?03!sV-!s}/[!4rP'd=O2Sd\Q4o!sR-4p!s3-!#]M-aO2Sd]!#]M-d]O!#]MAcn!#]M-cn!#]M1d7!#]MU!$,j8D!1%b+!$:cDSd^!t4$!>#R+!C{x%!$:T0Sd_f0!v+&!BK@%Q!$:WRO!,AH&!w]+d\!wV/Qd!8Y9'!sJ1!,UZ%!sE/dY!s5&!,UZ$d=!,UZ$d`QD>Qd=!,UZ3d`Qd[!:7s2iQ!{U&!~g&!{V1!,Tx;!|E%!#8O%!9m=6dZ!#AF'O4Sda!|l,b!t=%!,NY$!|m3!,U6\!#|+1!~f+d!~f:LQGWO4Sdc!9a5;!#XQ'O2Sdd!9]+'Sde!9\W+!s_&!;:y3c\!#Eq2JO4Sdf!#;q/9b!#;Z%!#EZ=dA!$[O$dg!9[^5!#<T-!tv&h!#Df%O4QH!%a?0!9gR1!#ER'XmQ!,UoFXm!#J8%Xm!#J8-!>-$$!#J87iO!,Uo@GT!#H&7HM!yP&SdjO4SdkO4Sdl!#>j$`!yM&_Q2^f]!#>j8D;QH9!5@@$dZ!:&c0iQ!z<?!,Uo5!zv%!vd0!#@|0Go!x1&Sdm!#@h&O4Sdn!t5&m!{K7Sdo!,Uo:\!,Uo+G!7{FB!,Uo3!zW/!z%2!xh/d!wE&!u-&pO4Sdq!}V$l!>mZ&`!,V8%_!'P@$]!'P@3doO2Sdr!,QV%\!+EL/GnO1Sds!#_z+Q64QGnQPtfa!'-14d!$Fd$!,V8&dr!,V8/2iQ!vj?!,V85!wy/!wZ%!x,0FQGV!#P6'HI!$/D+_!,P]%!ws5t!,V8:\!,V8+GU!wsB!,V8,!w3%!x#0!~;1HB!}y&SduQHiQd!A7?$!w`&!,V8$!w`=tO2Sdv!w`,!&uS,GUO1Sdw!w`2UQQ<fb!w`6!;aV$!,V5&dv!,V50H9!,V5$dxQ!#@T3!#f}'!9xY2dy!#@T7c!#@T-QFQ!sM+!53w3!#AS9z!#@T'H9O2Sd{!#@T+c!#@T-c!#@T1bO2Sd!-b3/d!-b3H2!3HI%d!-b3/d!-b32c{!#@a6d^Q!#?2,!BE<%R!#?2a?kQd{!#?20z!#?22!sJ%!,Zl%!sE/dx!s5&!,Zl$H9!,Zl$d~Q@9!s4$!,Zl-d~Qdz!#?/2j!{D6!z}%!}60<QGo!#8H'd!%g7$e0!#8+&!}9%!#8+0!,Zp/!sr/!t2&!#=W6dy!#=E'QHXQd!>ks%!t7-R!t75!,[X^!$?A1d4O!#?P+j!9uD$e1!9tN/9b!9tN&!9|R1!9tC'Fg!9rp<!t5%c!}X%!#33%e2!#?-=HE!#]b$!vJ/dA!vB+!&H?0H\QHB!#M>%!#9;3Hc!#93'O4Se!,rh%a!vq&`Q2^f^!#=08@6Qdd!51:$dy!,[^0FQ!,[^$e4Q!,[^7^!,[^3^!50B:d3O2Se!,3P$2Se6!,[iA^!&SB%G!5$G&QQlQe5O1Se7O3Se8O2Se9!#4d&Se:Q!+-Y32i!,[f&!sD&<QQlQdyO1Se;!+-a8^!sf0j!,[n&e!2o{2^Qe<!+-a:!td+!+-aG^Qe<Q!uI%=!st@!+-a0]!v=&FM!+Be$e>O1Se?!+-a$]!u|3bO2Se@O2SeAO2Qe;Qe;!+-a/]!+-a$]O1Qe?QeAQ!,[n'!#PJ$!'wd$eAQe?QQ{Qe>Qe@!'3V%!s2%e@!'Cb-2i!+rS$e!23f%2i!,[n,eB!sQ&!s]%!&_f$!tk%C!,[n3e;!,[n0]!tn$;O3Se!s6'A!s6$!+-u'e8Q!+-u7_!vO'u!yf&SeE!5//+cyO2SeFO1!+/,5e9O2Qe=!+/,3!tJ$!+/,,]QF!,'U3!$8#'!%gr6!-ye$!sC4HM!sQ58!sQ:N!sQ6g!tA>8h!sC5!'Sd0!sC<k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!'Sd/!sC$1O!%o/,ddO1SeG!s7-h!sb0!'SZ%!s|%Q!'SZheHQ:aQeGQ67QeAfj!#Gp4eGO2Se!2:n&!'S]+!s`$O2QeI!+-P5eGO!+-P,!#6,$Q{Qe@Qe>!#5j&@!s5&eC!#5B&!#5|$B!5,~>d!Dl6%SeJQR;!s5%!+-m3FQ!,[i+eK!&+Z$!#;-&!+-m6]QeK!#:Z1!s9$eJ!#<n>eDO2SeL!+-m8]Qe4!sy54!sy<!sn%!#en$FQ!,[i$eMQ99QFQ!,[i9]QeM!w}$JO5SeNQ!tY/!s5$!+-m12!0z,6!#C_1!#A\$e5!#X0%!#Cg$!#Bz&e3O4SeOp!#Ah;!,[q/!sO'RJ!sO'Qe!&Q`,SeP!,[q:^!u~'d!,[q'e6!#:R%!+&dRG!&,X2!$B%+!#_@6!:>-<eFO!:=t4!:=[7!t8%!#i''!2r`4!:=w:!:=[1HE!wJ+!:=P3dA!#H''H!8Y8+2b!,[X$2!2sF;ePO2Se!+%c%e!+%c-^QG!,L]3!#=/$!2k%9!#=/$!sC4Hc!#5c5!sQ:d!sQ6g!tA>!#=/$!2n_:j!sC?k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#=/0e!#=/2!s`%2y!u{>2z!s}9!#=J&!s@$!#=JjRfk!,[I-G2!#Zb%!;:R$vQ:NQe!+%p7_QeEQ8iQeFO1SeSfm!+%x+_QF!+%x82!2jj9!~^%!sC4HQ!w:6!sQ:R!sQ6g!tA>!~^%f!wH9!~^%!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!~^1f!~^3HgO1Se!,T932z!sq9!~R'!s@$!~RkUQ:aQeTQ:VQeSO1fl!#Hx5TO2SeV!#Hx4U!#Hx%V!'uW/e!'OL$!+%s/_QeEQ:Y!t1$!+%x,`Qc!&EY5p+!:?I'!sC4f!sC8H`!wW6!sQ:Y!sQ6g!tA>!~{%g!zb:j!sC?k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!~{1g!~{4UO1SeW!uo32z!sq9!~{'!s@$!~{kX!~{$W!tL,!#ss'!B>21O1SeYfm!#3B5WO2SeZ!#3B4X!#3B%Z!#3B0!+%s6`!#at%cn!#h\&:YQeYO1O3QcnQ:_!st%QeY!+%x&d}Q!4|[@!u;%h!u;3!vt%!+&S3d}!tG%2Q:eQd7!t&Hi!t&9Se[!+'13d!,5@$Qe[O!+'142o!,Yz'c{!#h=%\!#fX%o!,Yz6e\!s_,!,YzHHx!s~&]!+'17e]O2Se^!#OX%!2s353!2s3%e_!sn&`!v:B!:82/O2Sea!v=,bO2Se!,+c/1PQe_!$ah$eb!v@&Se!,+kAec!sa,RtO2See!sK/ebO1Sef!'NYde`Qee!skd_!uX$!#kS$_!,Ze0ebQe!++H&e!0b5%11!s=%O!4|]6e!,-E,e!4`//Hx!,Zb&eg!'Q}Ie]!s_&!,-MfHx!tQ$!uA$Hx!,Zb6eg!'R,/!yt%!2rY%ehO2Sei!y'&eh!'R:$ej!x~&kO2Q1XQ!sG/!'R:-elQ;<QeiQek!sJ1=O2Sem!'R:'eiQei!'R:%eiO!'R:&!s=$!'R:EejQe!8>jcehQe!1\y&eh!++[Ae!?-f+!|{9!ABg5SenO2Se!4_]/e!4_]$!$+6-oO2Sep!sK0!;eJ%!$+6<\Z!$+%$]w!$'y/\C!$'y6!,[<0\D!+,>0<p+02!2ojqe`!+,>3e`O2SeqO!4,|-e!;43$S;!s0%!'qI&e!AC{%eqO2SereQ:jQerO1SeseQesQ;ZQe]!#5RAm!#8f:t!$if$!,[q2e!2?q%32!#y@%u!+--1e]QetO2Sev!sO+!,[q%ewQ!+--4ev!u:&^O2SexO2SeyO2Sez!+--&ewQez!+--+e]!+--'eu!+--$e{!t8,JO2Se|!+--/e]Qeu!+--,e|Qe!3~v&2!,[q5ey!+--+ex!+--62!sz$v!,[q-!ul$!vP'!++v'g!~4&!#9}$}!wH9n!{w7~!#3p$!,\B1c~O!$u]-f0f0fm!+,_1gQ:8Qe}O1Qe~O3Q2pQf0!t_+!&O>$!vK$!2oi%!ti$f1Qen!s;%!,\L1c!&95/Sf2f1!t@4hQ:8Qf1O1QenO3Q2iQf2!+-y'iQ1PQIS!t6&3!uy8!:BC0O2Sf4!u|$f!-9`$!4w}+!2o{%f6Q]Pf2f!#?%;p+03!2oV%f7!+/5'[!#Am$Sf8!#=b'f8!#?I+!Dvu$pB!#?;0f3!|O,f5!|%$f9O2Sf:!#>R1I!5-=$Q!13&$WO2Sf;!#7C@f:!sa,RtO2Sf<!sK/f9O1Sf=!#;-df3Qf<!skcIS!uX$dQ11!:g3$!#>R,f9Qf!6N&$1Q!u#$!~k%!s=$O!4w[6f;!#>R+!wT+Y!wj&25O2Sf>O2Sf?!#>UIf8!sb&!ve%@!ucc[!s%$!uG%[}!uc0SfA!'kf%f!'|a$XQ\8!xt&I!4MA%fB!xo&C!#>C$!sG/!#>C-fDQ;<Q\8QfC!sJ1=O2SfE!#>C'\8Q\8!#>C%\8!#>C'!s=$!#>CEfBQfE!xndUQI!4MA&IUO2SfF!+/a?fD!#>F@!:DB0!#5M%fGO2SfH!#=y-fH!#>F233O2SfI!sK0I!#>FC\!$CI-\!1Rf2!:;w%!#>N2!,^e+!2mMqf6!#4D$!0,`%!s9$3!#>I$f6O2!#>;/f4!#>;&!s0$6!sl0!-FD%!$gv$!sv,f:!sn'!#7O-iQ:8Qf3O1Qf5O3Qf6Q]P!+0^'jQf8!wp91!#7D2J!ws%K!#6e$!,_K'!2[J$30f3!#7@;!sN$2O1QIi!#7:$I!4Dt$SfL!v#,L!+0u2!2m|9f8!#7A,K!#7A$MO2SfN!#7A-f>QfM!#79'O!|9BN!sY$@!#7-/MO1SfP!#7-e8Qf@QfAQfMQfP!#6-&P!#6-+MQfPO!4t96fO!#6-,L!#6--IU!#6-%QO2SfR!#6-JL!sb&!#6-$S!~{ifF!#5~/T!+1T%fR!#M[/[~O2Sf!:Eo$PQ[~!#61%!'}-$Sf!x#$XQ!sG/!#61/XQ;<QfUQfW!sJ1=O2SfY!#61'fUQfU!#61%fU!#61'!s=$!#61FVQf!8J6c[~Q[~!#9<&!ul$Z!+1T?fX!#61A4!#616[O2Sf\!#5d/!D\L$JBQ!:R5=JEQJH!,cz1^t!+1I-!2i\,3!2i;%!2i\/3!2i\,!sG&24p!%/[&!2i\v31!+1I1!2i\&f8O2Sf!+{]&f8!+1I-!#L?$!#6O/J!#6O'J!#6O&!sc%fN!s[2!+1[-jQ:8Qf8O1Qf!,d5+!#5J&!+1[:IU!+1[$f^!s4'}O2Sf_!%>`4fQ!~-'6O2Sf`!%GO93!2ic%f!,cC&!2ic%fb!%?:-f!tk$0fkQfL!yb92!#7{2d!ye%e!sz%SBf4!#7l5X!}$,!%AP&[~!#7h%f!#6q+!8qr+S!#Lr$[~!+1|8[~!#4m%hQ!sf'!sW+!+2#:!2j:%!sV0!s>%!+1|CfL!#9$,e!#9$$iO2Sfj!#9$/QQfi!#9$'k!#30Aj!sY$S!#9$/iO1Sfl!#9$eLQfSQfTQfiQ!#u`%1Qfl!#9$+iQflO!4nJ6fk!#9$,!w`'YQfhO2Sfm!#8uJf!wQ&!#_Tf!#5d$fZ!,f{4fm!#8o/\9O2Sf!AFO$PQ\9!#8o%o!wV&p!#8o%!sG-!#8o/qQ;<QfnQfp!sJ1=O2Sfr!#8o+nQfn!#8o&n!#8o+nQfn!#8oFoQfr!v1c\9Q\9!xD&\9!+2SAfq!#8lA!A$k6fsO2S!F9<$!#8l'!F9C$!:X[F!,fN0!2cOqf^QfLO2Sfu!}S,S!xi$vQf_!~W1fQ!sR&w!s4$vQf`!sG2a!sG&x!sG'b!~g0!#8L-d!#8L'd!4f0,!tU%fj!tJ1!t?&j!t?1!t4&j!t45=OQfc!}m$i!+2W'!#72%Q:7fkQ:8QfLO1QfeO!+2W/1fl!sB$fO1SfyQfGfm!+2W-1Q:7flQ!s@$O!+2W%mQ]cQf[!+2J6nQ][QfsO!,fF/\!,Q?$Sf!,f9,!$HY$!4d`A!y~%!$DA&37!%;k1!F5u$O2Sf|!$_mA!,gC&\C!+41&QlQf{O1Sf}O3Sf~O2Sg0!$_m'g1!$_m43;!,gH&!sD&<!$Yn+!tp+6!tp2g2O1Sg3!,goF<!,go&g!$K]22Qg4!$`4:!u'+!,goIg4Q!uh$g5!st@!,go8\T!+G]$g6O1Sg7O!,go5;!+lz$g8O2Sg9O2Qg3Qg3!,go:g7Qg9!,go+g9Qg7QQ{Qg6Qg8!#eP%!s2%g8!+|d/;!+|d$g6!#d|%;!,go,g:!sQ&!s]%!#5;$!t_%;!$`$3g3!$`$0!tb%3O3Sg<!s6&9!s6$!$`$'f~Q!,gw?\!2l^&Sg=!y868!y83>!$`<7g0O2Qg5!,hC5g9!,hC0!-rs'!-r\'!-rE'!-r='!-q~'!-qg'!-qP'!-q9'!-pz'!-pc'!-pL'!-p5'!-ov'!-o_'!-oH'!-o1'!-nr'!-n['!-nD'!-n,'!-mn'!-mW'!-m@'!-m%'!-lj'!-lS'!-l<'!-k}'!-kf4!#:2'!AxU3Q!-k+_g?Q:bQ^GQ67Qg9!,aN6^GO2Sg@O!$'f2!s`$O2Qg@!$Y|5^!$Y|/!{u%Q{!zx$6!{f'8!s5&g;!{>'!{x%:!$Y|>g!#W`%SgAQR;!s5%!/6g4K!,ak+gB!'_X%;!,ak>gB!,`p3gBQgA!#6}>g<O2SgC!$Y|81Qf!,ak4fz!sy<!sn%!/3o%K!,ak$gDQ99Q\K!,ak;gD!w}$AO5SgEQ!tY/!s5$!,ak2=!$WXAI!1hB&!F'W'QKxQJ2!/4=-!/SO1!zU+!9g-2gF!/SQ%!9~M-!si&!'h^>1!2ff9J:!/4P1!$X@63!2dd4!/4t$!$x0=]!=Ko%!/7,-]@!/7,&!t4%\G!&8B1K[Q\~!/6^'!s:&!/p`&^N!/o5%!s$%SgGp+033!,a4%!2]l0!,a4/!sO'!+E[$2Q2^Qf~!$]N,gH!,a4B\G!,a4'f|!#7x%!/:AS!;?0&g>!xt'\y!:4%%!:'^9!xt+!2XW1SgI!:;$'Q!::31!9tM'\V!9t3%!wI0!xM8!2Y^4I!>6EB]!+Dq%!{#/]V!zX+!4_W0KbQ]@!z%AK0O2SgJ!yp-!'K_$4!,`{%3!$^>:gHO2SgK!$^>$gK!,`{/!-y^'!-yG'!-y0'!-xu'!-x^'!-xG'!-x0'!-wq'!-wZ'!-wC'!-w+'!-vm'!-vV'!-v?'!-v$'!-ui'!-uR'!-u;'!-t|'!-te'!-tN'!-t7'!-sx'!-sa'!-sJ'!-s3'!-rt'!-r]'!-rF-gFO1Q!-qK_gL!4KP0\!FTR+\C!#lI%gL!$WG63Qg=!tR$>O1SgM!,ZA0\!C,Q83!AOW%!sC4f!sC8gJ!sQ58f!sn?h!sC>!,M}$!sC;!s`6!$G@+j!sC?k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!,M}08!$KY2g!4W0;!sn&SgN!sq-!,N&&!sC$!$KYigOQ:bQgNQ:VQgMO1!,ZK6gNO2SgP!#FR4O!#FR%P!$K:/g!8>c$!,ZK1g=Q:Y!t1$!,ZP/\!,qp99!w+9!#32$!sC:!:\}&!w_2!sY?!#3:$!sC:!#3:$!sC;!s`6!#3:1!sC;k!s}?l!sC?m!sC?n!sC?o!sC?p!sC?q!uA?r!sC?s!s}?t!sC?u!s}?v!sC?w!s}?x!sC?y!sC?z!sC?{!sC?|!sC?}!uA6!#3:09O!$oJ7!#Dr'!:eg/!v072!u1/SgQ!t5-!#3V&!sC$!#3VjRQ:bQgQ!tO,!#XB'9!$}a11SgS!,Z~6gQO2SgT!#3u4R!#3u%T!#3u0!&{y$!,Z~8\!-I=&Q:YQgSO1O3Q\\Q:_!st%QgS!$X1&JDQ!4KM1!#i[-!u;+:!u;3!vw%!9iW4D!tG%2Q:eQJT!t&H;!t&9SgU!$X13J!#_j$QgUO!$X143A!,\<'JG!#`:%V!#^a%A!,\<6gV!s_+!,\<IJv!s~&W!$X17gWO2SgX!$X17K3!sa&Y!v,B>!#^b2Z!v0,[O2Sg\!#v3-!t$%VEO2Qg!$[>&Sg]!#pT@g\!sa-GO2Sg^!sK/g[O1Sg_!#t&dgYQg^!skc!/,n$_0!,Hw-g[Qg!$X8&g!:#F&1!s=%!$Wt7g]!#w>+g!v\'!zp%v!,&s&g!3c1JgW!s_'!,&seJvQJ!6Wn&Jv!,]96g!3c90JeO2Sga!xn&Je!#wN$gb!xi&c!#wN$!sG/!#wN-gdQ;<QgaQgc!sJ1=O2Sge!#wN'gaQga!#wN%ga!#wN'!s=$!#wNEgbQg!$]fc!-|l$_K!$W_?gdQ58Q_!%uD+_^O!5~$9!|q+B!|q3fO1O1SggO2SghO!#w\,ghO1Sgi!$@3@!/3R%QM]!$@'/N!B|P6!,]s4NH!,]s5N!$cf$!$W[ogY!$W[3gYO2Sgj!#wO/gZO!#wO%!s0$!$@F&g\!s_%gjO2SgkeQ:jQgkO1SgleQglQ;ZQgW!#51A?!#88:mp!-:i$!,^c1g!0m+&D!#pg%n!$W[1gWQgmO2Sg!/Cw&D!,^c&gpQ!$W[4go!u:&XO2SgqO2SgrO2Sgs!$W[&gpQgs!$W[+gW!$W['gn!$W[$gt!t8,!v$$u!$W[/gWQgn!$W[,guQgt!#9z%D!,^c5gr!$W[+gq!$W[6D!sz$o!,^c-!ul$!vP'!,^c0Je!#9\%v!wH9@!wH5Sgwp+03E!,_4%_E!,^t:gvO1Qgw!$WC$_E!,^t0KF!tG&x!tG9A!tG7yp+03F!,_E%Jd!,_E:gxO1Qgy!$WJ$Jd!,_E0K7!tG&zQggp+03GQVbQJlQMI!,^x<KL!$V\'L!4H[%g{!#<B'g{!#=t+KLO!$4?5gzQgiO2Sg|!#<z27!#<z%!$47'g}!#6$A|!sa-GO2Sg~!#<z/iO1Sh0!#<zezQg!/Cjd!-}_&!#<z-iQh!,pr&!tw$!}r&iQh0!$VD7g}!#<z,{!#<z-L!4J]$Sh1O2Sh2!#<}J{!sb'GO2Sh3!u[c!-uE'!,Qj,h4!$7G%h2Q:qQ_iQ_jQ_m!/2:$jQ_oQ_p!#9kAF!{h6h5O2Sh6!#9h-h!/ch$!#9e:_qQ_s!,[f-R!/2#q!9?L$Qg!,gb+g!,MA%JlO!$1I0gf!#8x'f!$R@0Jl!#du%M!-&B&!sv'g|!sn'!,[x3gzO1QggO3!}t%!,[x,g{!vq9C!#=^1h7!vt%8p+03H!,\L+C!$Ct$B!,\LBDO1QL}!~v%M!#5#%h9!v#+h9!$R@2!?s,%!~}4{!#;O+h8O2O1Sh:O2Sh;!#35-h1Qh!#Bx&Sh<!{TAh;!sY$3!s@/h:O1Sh!$bHeg{Qh3Qh4Qh:Qh!$aH&h!$aH+!s=$!$R@7h<!~&,!vH+!-+P$F!~&&>O2Sh!$aHJh9!sb'!~&$!$aHc!-};$_l!~&0A!$R@%h!$a@&_!6FN&MJ!#Gt$h!$a@%h!$a@%!sG/!#Gt-hDQ;<Q_4QhC!sJ1=O2Sh!$a@+_4Q_!6G;&_!6G;+!s=$!#GtEhBQh!$a@c!9x,$MV!$R&?hDQ58QN4!#4@'N5!#GtCG!#5/6FO2ShG!#5//G!#5/?5EQ!:1;%!sY&M6!$`{1!9qq%!#Gv1!,]<0`_!$Ri-!'\?$!#dk$N!~b%S!$Q?/M!#\%$c!sG,!1e\$gp+031!$RivCO1Q_UO2Qg{O2Sh!uU%PQg{!$RZ-!@9C%!#6i,h7!#6i&!s0$6Q2xQ!sc%h;!s[2!,]73g{O1Qh!,]7+!#5d&!$RZ:M!;KV%hI!s4'}O2ShJ!&jc7M!;KY%hK!s4'6O2ShL!sS5K!$;+&I!$RX$hM!$RX-hN!#7H$?Qh9!y}9D!#8;2O!z$%!sz&!,]V>MR!}N&!#7x$Q!#7%+Q!$RP+h!sK'!$RP7MJ!$s,$!sc'!sT+!$RM4ML!sL1p!8w'$!$RCBh!:I?,hP!#9'$SO2ShT!#9'/>Qh!<c`&ShU!#3>AT!sY$!$dE/hSO1ShV!#9'dh9Qh@QhAQhSQh!/dB&hV!#9'+SQhV!$RC7hU!#9',Q!#9'/J!#Z'&hW!#9$JQ!s_'!#Z'e!#5z'!,]x3hW!#Y{/MOO2Sh!y3+O!#9,%!B~:%h!B~:%!sG/!#9,/[Q;<QhXQhZ!sJ1=O2Sh!B~:+h!si$!#9,$hX!#9,'!s=$!#9,FYQh!B~:c!:/L$MZ!$RC?h[Q58QMj!#8>'Mk!#9,CH!~-3]!#DY$Sh!,^R/h^!#9,B!/:6%!sY&_r!#9,1N!F147!,^I0T!$S&phIQh9O2Sh!/H^&h9!$S&$h`QhJ!#340hK!sR&a!s4$`QhL!sG1K@!sG&b!sG'MO!$S&9hO!#8t'O!$S&,!tU%hT!tJ1!t?&T!t?1!t4&T!t45=OQhN!~T$S!$S&'!#7\%Q!,^[&h9O1QhPO!$S&/C!,^[$hQO1Shc!x{9E!#?&6d!,_+0CQ:7f@QhcQh!G4U$:7fAQ`3Qh5!$SS6BQ_{QhFO!,^j/N!$:6A!;Bs'h!@g\'!-tL%She!-tO/!$:97!?Ey4!-ts2!-t31!$9x7!sl0ShfO2ShgO2!-t]%Shh!$:%$!-ra+!$=b$CQ!,\?M!uD>NBO2Shi!u30!tB/Shj!tE%!,Ut$!tE1!,\5^`B!tV0!y3+I!y32!w_&O6!94p$hk!v},O0Q9bQO!3c9$!9\l1!9@R1!$DA1_O!-y08v!-xB1!wx8!-^&/Sh!+EJ$!-xi$Sh!=YB>`G!$>x$!wR/`L!w?'!t:-!z{$!ur%!uI/pQ`C!/&X%!yl4`V!yJ+O4Sh!,b]%E!w}&DQ!,\O?`M!,\O$hoQhi!&kY%ho!w`,!$Lr$`MO!,\O'hiQ9vQ`M!,\O1!9{>$!,\O0NQ!yY?!,\O/!sO'!,Z31h!>ik$O1Shp!,\Z7hq!zZ9!,\ZK!yl2!zW1!u;%1!,\Z'!z-+!x['!w4+!#ZC$!w3:5!uM7!,\Z<hqQ4YQhp!,\ZB!#3L'!3~i-hf!'7G$!s4,!zn&3!#8J$!s>&l!sL0!'K=-!'&d'P!~$FE!~$9J!~$:I!9a?%!9[P;p!8-_$!w7'!9[C$Q!9f=1N!9=n?`!~?:j!}52!~?8J!~?1rO2Shs!#5x'!~??N!~?&!yb-`G!yH+!0^'0Nu!~[$!#3y>1!+V1&J!#9a3`!+vk/F!yr4!3|%&!3~M93EQ!3~M;h!><~%!3tX4!v=%!?<^1!}R+tQ4!3~T?!sd%L!sd8f0O3ShuQ!3~[=!se%!>vk1Shv!sh-!zu,U!zuE!/694!zu%O!zu9!9LNDp+03T!zu-!,d_$!8Xf+!9K6<!uT+O!uT3wO!9KF<!9K51Ny!9R-'!9Jx3O8!9JB'!9Iy&!x8$!,^x%JQ!,^x9hx!3zV=!u%%M!x|:!G'h$Shz!+u=/!?&,ENq!w^9N!w^:!9\1$!9\-=p+03S!w^-!9UK'!v=&!9Zn6hv!#34%!w?8!9ZK0O8!9ZK&!9Z34Ns!9YR'!9Y1$O4Sh{!w:%!,,i$IQ!3yJ`!wL%!9Iq0h!@{[$h}!3yD%h~!,_#7i0!t#6!z1$1Y!s^$i!G/K%i!FTP&h}QYAf0Qh|Q4oQh|QC=!tO5!%CN/OO2Si!7XQ/i3O!#OJAR!,^7$QaD!#OB/Rh!#OB6!3v3Mi4O6Si5!uk0h|!uc+6!uc&7!3v35!u[%!9Ak/!s^$Si8O1Si9!3v,4!sX%R!sX6:!2GN-!sY%i8!,UM$i;!tG,i:O1Si<!3v#1i8!,UN%i=Qi;!'|/$!3t=$!t?%!8e</Si>!+5@&i?!'|H+!s<$O3Si@O1SiAQ58Qa;O1Si!<db&a<O2Si!<d]?!-ec%Si!-Gd$YQ`g!#T91!-R,%SiE!wx1SiFQYaQR!3o}&!+5N&RkQ!+5N-!se&O2QiEO!+2J/!-S-&!+M81!-F,%SiGO2Q1ZQi!<eh0QYi!-FP'!+5Y-a:!#VL$a!,db4!-68&!+5N-!-F|%Q!+2J0!s<'!sP+a_QS\O!+2J0!-6h&iHeQiH!,dZ/6!#@=&!,dW47O2SiIQ!+5]-i!+Ko&Q2N!s3,!vA/!s;&!,dT;8O2SiJ!'C'$iK!vN&K!so&!vN,!sI&!+5}/b!6{;%bM!vN4!,Zw%!+5r/!,Tw'!,d/0Z!sP2UOQUN!vN2!6I\&iLeQiL!+1M$p!3pu81Q!3px8OO2!3pu,zO3!3puP7!=T[+!3pu>6B!sP+!3pp$7O2f7!sW0!sF'Z1!G4P0!2jYE!3pz[>DO2!+7g0iMO!3miCiM!sHC!+7o[Z5QZ8!2l,D!3o]E`!tPZc`!,hy::!3qtF!3p=f;O6!3p:0!2]aa\i3A4__x7pB013A!s:$!+:h%i3B4__p3!s@$B!|OBZ:!+:~+!}J$f7!#I}$Z9!#3J'!{?$!#6-$f9!=Sm%f9!s8%!sI'9O2f!5H8'f8!s6$7!s6&Of8O2fB!#8\-!s+P!3p`G3A!s2$!+<c%!s8$B!+<i0!,2t$s!#5M$!,3-,W!+-j&p!,3@2!$^B%!EX_'!s0$!sr-f!s0+c!s0&p+03l!3q7&Kp!>LC&Wp+03>p!'uK%3@p+03JO!#h-$!+>,~!+>,<!+x`:!,oI8h!G`w$SiN!#E|;h~!,oI7iO!#@z&!'DD$SiP!#E'+Z>!#E'$!#C$$Q!sP'6!sP&R!#Bp+i9!+>8$!s4&:!3p?4i8!#CN%S!s7'<!#BO-5j!#Az,TQiS!,A9%i?Qi@!#]L+Z!#KlA!#[l3!x}&T!#XC9!8\8;!sf%a!9|R%!1pm$iU!-Dk+!8[4@!zj%!8YD5!4W5,RZO4SiVp+03P!,DI%OQ!3@5;!u[/!tV>P^!t2+SiW!t5,X!t5%!,fD$!t51!,nE^!:8<4!w5%U!w5/SiYO2SiZ!w;+hQO`!-HW=a!3PY$!-HC$Si[!-Br+!s+%a!-EE?k!#\Q7Si\!xX$Si]QPYQQYO!#[w>Q!8_a%!y,/P^!xu+^Qa!&^+0RRQP8!8a<$i_!y-<!#[}'!?Cs/Si`O2Sia!y4-SibO4Sicp+03Q!wz&PQ!3=r?P]!,Sv$idQP]!#gQ%i!+3\/3W!#LV%eO2Sif!sM8QR<!#Dl%QifQ9v!8mA%!,nL,!sk%!,Sr1ie!sA%!,nL$W!,nL%ig!,nL4!'&h0!xI/!w^%!w4&3QQ^!8co&ihO4SiiQ2^Qi!9Xf%!v29!,nL;i[Q[6Qi!#pL%!vz%j!sn%!,2U$!vz3Sik!,nLDi[Q[>!s|0!sy%!,ku$!wu5!sl,!tK'!sPBik!9qCVu!}G9V!#5V8P!-H2$!-Ld=!w|%!#k++!-UF$il!3aL2!-R/1!}K2l!}K:m!~h%!|v/RX!|v+nO4Sio!}\<R!6kU%!#3N-Q^!#3>'pQa!'520ajQP!#8>$Siq!8tN5!}\2V!#7d4i!}V'r!x\%R!x2&QQ!3a%^il!z^$n!y`&!t&'!#nt$!t%:!,qS3>QiaQiZ!3`e2Rb!,qSGUQi`O2!s'%!#|7'!#4U/QiYO3Sis!v'$!$rl31fQ!sA<g!sA<8!s\>h!s\=!sw>!s\4!$$t'8j!sA=k!sw=l!sA=m!sA=n!sA=o!sA=p!sA=q!u3=r!sA=s!sw=t!sA=u!sw=v!sA=w!sw=x!sA=y!sA=z!sA={!sA=|!sA=}!sA-!$x~^!uq'!,qg,!t#$1O!,qg6!vO;2!uV4!,qg'!s>%!ts6!3`N,RbQisO4eSit!3`N0pB2!3`Gi!s+$!,qm-!#t5+!~s&3Q!#sc'!#s&$hxf1Qhz!#KJ%i0Qi2Qi5Qi7Q!#dE,Qi?QiA!#II-!#G''\p!#G'@!#FE&!,pd$!#FE3!,r'=!#B'&!s`%!#B';!#Au$ig!$%_-Z!tE@!,r'5i!,r',RWQ!8}$'!8|o1RU!8|K'!#8@$P!,mc%!uN5!,r'Bi!@o@,!#Et-!#Ec19b!#E9'!#@<'Tp!#E3DRT!#E3%uQRT!#Dd&!-c/,RS!#E1%vO2Siw!sK9!#o,$RTO!,r''iwQ9vQRT!,r'-!sq&!#E72vQRSQ=pQRS!,r':[!v%Qi\!#H<,x!v+?!,r';i[Q[g!#D/+xO4Si!#nM$!,^'%!#E,4z!,r'Di[Q[o!s|0!ti&pp!#E,By!sPHiz!#E,=!#BL-!#Aw-!#Af1im!#AB,{!#AB'pp!#AB>!,r'Gil!vs$!#AB&{!#ABI!,r'0>!#A?&Q!#5t/!3UuZiN!#{r4!#x{'_p!#x{>iOQiPQiQQiRQ!#W|4iBQ!#r+=iDQiF!#aN+!3U74!s+%P!>?~2!s2'!3:S`!4V]$RO2Si|!#h|/!#faC!s}?!sr%!3UH4!3TyRQ!3S},!#F'$!?Oq/p+03`!3Sw&>!3Sw~!3Sw<!sJ$!,YJ~!,YJ~!,YJ~!}5+!,RV-!w4%!,YX8013!xe$!,R\FC3NN!,R\$!+{|A!we$!,@|Ai3D3N!,@o%Df0O1i3E1s!x=$13E!x=%12S1112F!tB$EOBQ!@V+'E:!'pl$!@TW0!,An$F3E1!,Uh$F!ut-F!,\f4!s-si3G2R!wD%G!s:,H2R!tP%!3Y/$mi3I2m!3U7$!,bP$!3VW}!s2$i!y$5!,XX+J3EP!x<$3Ji3K2E!}g$3Ki3L2ZB!wc$Li3M2N!s2%M!3VOB!s+$J!3VIG!%t$%!s2-!s++0126!yT:!sJ%JOBi3N2BR!t|$Ni3O3PB!u\%Oi3P2R!uV%Pi3Q2R!3Xt$Qi3R2R!y-%Ri3S2Rn!uI$Si3T2Rb!s2$T!uU=!#:A'1LQ2I!Hz}%@Q3K!Hy#+!#Bm$p!2\$$fyQ!:d?'2yp!I&E+!#Kg%!s831h!s84g!s8+!I${2fpQ2{!I2r0OOp+01B!Hz9%A!F1C%!@J5,O3ei3U3SEP!ua$Ui3V2P!s2%V!~Y?!3[m$W4FEPL!sT$W!sTEX4PCFE!sT$X!sTEY2!t$&Y!sREZ2V!zH%Z!sRE[2V!uV%[!sRE\2A!tR%\!sRE]2WF!sR$]!#61B!s+$t!s2-!~1%D!yc%ff!y`%fZQ2q!IV,-mfTQ2k!yS+f`!yP0!s501h!s51g!s5%!Ij{0fLfKQ2UfJfIfHfGfFfEfDOOf!5R@%g04PjO2f[Q!+#>13e!u]$!#|:$!H2{$!D,}$p!s+$!FBk$!F|z$ri3^2LT!sP$^i3_3FOK!s3$_i3`3PLO!s3$`i3a3PR!y0%!HRn$|!s+$qi3b1!,e\$bi3c3SOR!s3$ci3d3SI!s3%di3e2N!s2%ei3f2D!s2%fi3g3SP!y-%gi3h3SP!#9N$hi3i3x31!s3$ii3j3x3!s@%ji3k3x29!s3$ki3l3x28!s3$li3m3x2!$#A$mi3n3x!#4A$3ni3o3x!3Z#$3oi3p3x!+U'$3pi3q3x22!s3$qi3r3x2!tC%ri3s3x2!tC%si3t3x1!tC%ti3u3x1!tC%ui3v3x1!tC%vi3w3x1!tC%wi3x3x1!tC%xi3y2x!sf%yi3z2!$%8%zi3{2!4rb$3{i3|2!H7c$3|i3}2!H7}$3}i3~2!H8?$3~i402!HNx$40i412fc!s2$1i421!{B$4!uB%!#Bk$Ei431!|Y$4!#{%$Xi444sou!xp$44i453sin!s3$!3]=$Fi461D!s7$6i472S!sd%7i481Q!s1$8o").
Qed.

(** + 0x2d44 (after the dlen store), no byte for dsl_choice(11): s1 = -1; oc1_s1b's second branch *)
Lemma oc1_s1b_nb : forall (Q : machine_state -> Prop) (SP D n sin sout : Z) (v : vmc) (P : list byte)
    (m m1 : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m1 (SP + 520) v -> u8ro psegs m1 (mv_prog v) P -> mem_inv psegs m1 -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v -> mv_frame_end v <= mv_pc v ->
  rw_cells psegs m1 (SP + 280) [C8 (Z_to_bv 64 D)] ->
  rw_cells psegs m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m1 -> wmono psegs m m1 ->
  (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 0 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress) fc None m' (seg_rom psegs))) ->
  (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (forall (m' : word -> option byte) (z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 1 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n)
                      (Z_to_bv 64 (u8_val v P mod 11 - 1)) z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 D) (Z_to_bv 64 (mv_bits v))
                   (Z_to_bv 64 (mv_nbits v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MID4) fc None m1 (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR NR SIR SOR V PB MI PRE PLO FOK GE W1 SI SO MU WM K0 K1.
  unfold P_C1_MID4, P_C1_RET_C, P_C1_RET_C2, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
  (* bgeu a4,a3 *)
  zstep.
  br_t B0. try clear B0.
  assert (EU0 : u8_val v P = 0)
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  assert (EP0 : u8_pc v = mv_pc v)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  rewrite EU0, EP0 in K0, K1. change (0 mod 11 - 1) with (-1) in K0, K1.
  (* li s1,-1 ; bnez a2 *)
  zstep. zstep.
  destruct (Z.eq_dec (mv_nbits v) 0) as [N0|NN0].
  + (* the reservoir empty: + 0x2da4 ; no byte for the flag either *)
    rewrite N0. br_f B2. try clear B2.
    assert (N0' : mv_nbits (set_pc v (mv_pc v)) = 0) by (vmcbn; exact N0).
    pose proof (flag1_zeroU _ P N0') as (FV & FM). rewrite FV, FM in K0, K1.
    assert (EU2 : u8_val (set_pc v (mv_pc v)) P = 0)
      by (unfold u8_val; vmcbn; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EPC2 : u8_pc (set_pc v (mv_pc v)) = mv_pc v)
      by (unfold u8_pc; vmcbn; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU2, EPC2 in K0, K1.
    (* li a5,7 ; bgeu a4,a3 (taken) ; + 0x2dc4: li a1,0 *)
    zstep. zstep. br_t B3. try clear B3. zstep.
    do 8 zstep. destruct (land1_cases 0) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
  + (* the reservoir holds bits: + 0x2d94 *)
    br_t B2. try clear B2.
    assert (NN' : mv_nbits (set_pc v (mv_pc v)) <> 0) by (vmcbn; exact NN0).
    pose proof (flag1_resU _ P NN') as (FV & FM). rewrite FV, FM in K0, K1. vmcbn_in K0. vmcbn_in K1.
    replace (mv_nbits v - 1) with (mv_nbits v + -1) in K0, K1 by lia.
    (* add a5,a2,-1 ; j + 0x2dc8 *)
    zstep. zstep.
    do 8 zstep. destruct (land1_cases (mv_bits v)) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
Qed.

Lemma oc1_s1b : forall (Q : machine_state -> Prop) (SP D n sin sout : Z) (v : vmc) (P : list byte) (w1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v ->
  rw_cells psegs m (SP + 280) [C8 w1] ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 0 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress) fc None m' (seg_rom psegs))) ->
  (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (forall (m' : word -> option byte) (z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 1 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n)
                      (Z_to_bv 64 (u8_val v P mod 11 - 1)) z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 D) (Z_to_bv 64 (mv_bits v))
                   (Z_to_bv 64 (mv_nbits v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MID) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR NR SIR SOR V PB MI PRE PLO FOK W1 SI SO K0 K1.
  unfold P_C1_MID in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold PDSL_STATICS in SI, SO.   (* numeric addresses, so the store's transport sees them apart *)
  vat_open V.
  (* sd a0,280(sp) ; then the two branches (     one lemma each) *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - eapply (oc1_s1b_b Q SP D n sin sout v P m). all: first [ eassumption | (vat_close; eassumption) | lia | (match goal with |- ?g => idtac "UNSOLVED-S1B"; idtac g end; fail 1) ].
  - eapply (oc1_s1b_nb Q SP D n sin sout v P m). all: first [ eassumption | (vat_close; eassumption) | lia | (match goal with |- ?g => idtac "UNSOLVED-S1B"; idtac g end; fail 1) ].
Qed.

(* ===================================================================== *)
(** ** back from the library call: the note                               *)
(* ===================================================================== *)
(** + 0x2df0: back from compress (a0 = rc): s2 = rc ; s1 = -1 ; j + 0x2e0c ; the fmt ; a0 = V ; a2 = s1 ; a3 = n ;
    jal dsl_note *)
Lemma oc1_s2c : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n (Z_to_bv 64 (-1)) (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 P_C1_FMT) (Z_to_bv 64 (-1)) n x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_C1_RET_C, P_C1_RET_NOTE, P_C1_FMT in *.
  (* mv s2,a0 ; li s1,-1 ; j ; auipc ; add a1 ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** + 0x2e08: back from compress2 (a0 = rc; s1 = the level): s2 = rc ; the fmt ; a0 = V ; a2 = s1 ; a3 = n ; jal dsl_note *)
Lemma oc1_s2c2 : forall (Q : machine_state -> Prop) (SP : Z) (n lvw rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n lvw (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 P_C1_FMT) lvw n x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n lvw rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_C2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_C1_RET_C2, P_C1_RET_NOTE, P_C1_FMT in *.
  (* mv s2,a0 ; auipc ; add a1 ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2e24: the rc and dlen' tests: the report, or the second note   *)
(* ===================================================================== *)
Lemma oc1_s3 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* rc <> Z_OK or dlen' > SC_OUT: the second note *)
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_C1_FMT2) (Z_to_bv 64 rcz) (Z_to_bv 64 dl) (Z_to_bv 64 dl) x15 x16 x17
                      (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs))) ->
  (* rc = Z_OK and dlen' <= SC_OUT: the report *)
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_C1_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold P_C1_RET_NOTE, P_C1_RET_REP, P_C1_RET_NOTE2, P_C1_OUT, P_C1_FMT2, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a4,280(sp) ; bnez s2 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1.
      (* + 0x2e64: auipc ; add a1 ; add a0,sp,520 ; mv a2,s2 ; mv a3,a4 ; jal dsl_note *)
      do 6 zstep. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; add a1,"  out" ; add a0,sp,520 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(apply (land64_nz2 rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    (* + 0x2e64: auipc ; add a1 ; add a0,sp,520 ; mv a2,s2 ; mv a3,a4 ; jal dsl_note *)
    do 6 zstep. apply KF. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x2e4c: keep(V, K_ZBUF, sc_out, dlen')                           *)
(* ===================================================================== *)
Lemma oc1_s4 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold P_C1_RET_REP, P_C1_RET_KEEP, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,280(sp) ; add a0,sp,520 ; li a1,2 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2e7c: snez s11,s2 ; j + 0x3acc (and + 0x2e60: j + 0x2e7c)       *)
(* ===================================================================== *)
Lemma oc1_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_NOTE2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_C1_RET_NOTE2, P_ACCT in *.
  (* snez s11,s2 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j + 0x3acc *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz2 rcz ltac:(lia) NE) as L.
    change 18446744073709551615 with (Z.ones 64) in *. rewrite Z.land_ones in * by lia.
    pose proof (Z.mod_pos_bound rcz (2^64) ltac:(lia)).
    replace (0 <? rcz mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma oc1_s5k : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_C1_RET_KEEP in *.
  (* j + 0x2e7c *)
  zstep.
  eapply (oc1_s5 _ rcz); [exact RC| exact K].
Qed.

End A01Walk.
