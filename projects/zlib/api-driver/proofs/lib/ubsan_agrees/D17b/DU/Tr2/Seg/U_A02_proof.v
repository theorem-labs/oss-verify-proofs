(*                       U_A02_proof.v = segment U_A02 (UBSan arm 2, uncompress; api r2          UBSAN pin            ,
   lps         ): PART 1 the machine walk (uu2_s0 .. uu2_s5), PART 2 the top (uncompress_U, U_A02_stmt_proof), the
   second =         's U_A02_c14t3.v (        ) =             's     text U_A02_c14t2.v (                   's
   rw_cells_merge3 for the sc_out merges, the uncompress2 tail as Lemma uncompress2_tailU) +         's Lemma uncompress_tailU
   (the uncompress tail, same generator), all over my core c14 (        ). *)
(*                      (api r2          UBSAN, pin                     , lps         ): segment U_A02 = ARM 2
   (uncompress) of target_run on the r2 UBSan pin, the proof of                's U_A02_stmt. Route (       , UBSan
   section): dsl_step is inlined in the r2 UBSan target_run, so the walk has the PLAIN shape;                 11-15 plain
   proof (w2 sources D17b/DP/Sp/P_uncompressO.v, P_uncompressO_head.v: ou2_s0 .. ou2_s5) with the r2 UBSan values.
   PART 1: the machine pieces, read off the r2 UBSan target_run listing (symbol + offset):
     +0xbe4  ld a1,8(s8) (sc_in) ; li s10,2 ; bnez ; [j +0x2944] ; ld a0,16(s8) (sc_out) ; bnez ; [j +0x2944] ;
             add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                     (uu2_s0)
     +0xc10  mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 ; mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 ; the u16 and its mod 16385
             (mul by 65533, the quotient's two halves) ; sd dlen at sp+264 ; sd slen at sp+1152 ; add a0,sp,504 ;
             jal dsl_flag                                                                               (uu2_s1)
     +0xc68  ld a2 = sc_in ; ld a4 = sc_out ; mv s2,a0 (two) ; add a1,sp,264 ; bnez a0 ;
             two = 0: [j +0x2228] mv a0,a4 ; mv a3,s0 ; jal uncompress ;
             two = 1: add a3,sp,1152 ; mv a0,a4 ; jal uncompress2                                       (uu2_s1b)
     +0x2234 back from uncompress: mv s1,a0 ; mv a4,s0 ; the note's arguments ; jal dsl_note           (uu2_s2u)
     +0xc8c  back from uncompress2: ld a4,1152(sp) ; mv s1,a0 ; j +0x223c ; the note's arguments ; jal dsl_note (uu2_s2u2)
     +0x2258 back from the note: rc <> 0 or dlen' > 16384: +0x23d8 ; else dsl_report(V, "  out", 0, sc_out, dlen')
                                                                                                        (uu2_s3)
     +0x2280 back from the report: ld a2 = sc_out ; ld a3 = dlen' ; add a0,sp,504 ; li a1,1 ; j +0x23b8 ; jal keep
                                                                                                        (uu2_s4)
     +0x23bc back from keep: j +0x23d8                                                                  (uu2_s4r)
     +0x23d8 snez s10,s1 ; j +0x2944 (P_ACCT)                                                          (uu2_s5)
   r2 UBSan changes from the 11-15 plain route: V at SPF+504 (was 536), dlen at SPF+264 = P_S_OFF (was 296), slen at
   SPF+1152 = P_LOCALS_OFF (was 1184), the statics base in s8 = x24 (was s6), the rc flag in s10 = x26 (was s11), the
   accounting tail P_ACCT = target_run+0x2944 (was +0x3c88); dsl_u8 is CALLED twice (the plain pin inlines the u16) and
   dsl_flag is CALLED (the plain pin inlines it); the mod 16385 is clang's multiply-by-65533 form. *)
(* Modified by Theorem Labs, 2026-12. Share the output cells and reported lengths. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Output.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A02_proof () := KReplay.lz_vm "#%>8I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc!t6/4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!ty=N02!sD=8positive!sKI3!ty<6option00C!wB:5!w2$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC!yGgVATC:!snU4D17b2DU5DUImg5psegs!t^W3Lib3Arr4u8ro!uGg7mv_prog!t[\Mem7mem_invC;!v7]2Sp4U_u86u8_pre!uQg;!uQ&_len!uU[4Step8rw_cellsK!#3/@2I!t4Z5!t~$4cell00K!skf1!txB1!v~g6set_pc!xdb5H_u166u16_pcC!#6h?7Z_to_bv!~C<6modulo!t`h7u16_val!yP[5Frame5munch!#9W<pro!#5&/!sF81!tRbwmono!{h\Exec3evt!sg[6MState2MS!u=a3mkRC<!xH]3Tr23Seg;U_A02_proof=P_UU_RET_FLAGK!#<KB2!u8[8PropExec7seg_rom!#@Kf6vmc_wf!#@N3!#;t$2eq00!~Eg5VSIZE!}&=of_natC!vZ<length!tXhmv_pc!spg<mv_frame_end!v]9or!v]jwf!u'j4zu64!uthwf!ut,!swg7wf!#?'c>bytes_at_bou!teY!#32+:munch_ref!#7fa:wmono!so`8StepFast;sf_evt_stepK!#JqC1!#;R@D!#;R%_obligation_1K!#Ir?5Instr5instr08!sRHaluop0!s~B!#Jr&4tree02!sSO1!#6qC!sH3!#53+1C!#PtX:fetch_word!#=-<bool!#=->!sF$2!tPZ8is_ecallI!wvM!#O>BDecodeC:d!s-$_any!znd8sf_congTK!u]Y>!#T}&result!ww=!u9%3Sem5alu64!#QyH4sex!#9m2!y4%8eq_trans!|QA;bv_unsigned!#=oc8alu_addi!sp[4StepD!t^'_!~='add!uZ87f_equal!#=-;7add_0_r!v@<ind_r!v@A6!tO&!uIZ!#D$%;lit_add_lit!#4PM3!{#d:sf!xv%MR!{sl1!spd7sf_btg!#Gv[4Exec7evt_cut!#Syf;dsl_u8_pos!svpspec!yQ\ExElim9ex_elim_4!#VZj!#O8]!{5&6r!#RUf!t_$5u8!#DJY3Lib3Tac>call_ctx_introI!sq^4ibnd!#V}\!si,!#=I83and01!#H:74True!#<\3!sB/1!vB_6ibs_ok!si_8!w,'!#D|`B!#\7&!#4E$port!#7f24Znat5Nat2Z9is_nonnegI4!sK&9micromega:ZM!s1';!s`%!t\$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#B\=uni!t\?4ki!y}%!t|D6!sJF4K!uHL!tA77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!vaA!vAG1!wl<8B!sJ&C!z=@CZ!sT$Checker_sound!#G_A1!sxA=!sx0C!zq<4fi!t9>3nat!#pd-!sE7!#_@\Cells:!~'%size!~wa=disjoint_from!#4X[Arr>u8ro!#3e+K!w/@!#3@/2!z2D5Psatz!|c8!sO82!tLN1!#4f?3!sD@!{MG8!|`I!sqG3!xZa;!#WB$!#Kg$!sp`<!sp%weaken!#I^73not!|N69SatDivModCZ_mod!#9]%!s,&!#Jq;>pow_pos!sNC:pow!sJC7div_mo!#xU=mu!#LK<3di!#lt<=mod!tu$!#\7$!sM@neg!sM25!v@$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!xDZ9LiaTuning9zify_done!zNF7!{AI5!#BZ75False!#cqX!zH,7outsid!#5\a6sub_fp!|mb!#`@$!|m$!$+o=N00!#RZ@5bv_eq!|d86!#SD$!#ii;3f!#M_c5U_u325obyte!t6=snd!t6h;u8_pc_!t<%!swh!sq$_rang!#}ag9mv_op_off!stg6mv_cfg!sqg:!sq%!$#IZ!#lQ532!tfkrepeats!tfii3!#~rg8mv_ters!$'gkstep_max!y|kbudget!uakstep!wGh7mv_n!#Q{Y!vU7n_liberr!vUkn_skip!stg=mv_saw!tnn:mv_last_rc!xFkn_chk!vZmfail!stkfailed!wPkalloc_ba!}gi<mv_out_byte!{}h>!sw&writt!#7%h9mv_diges!~ch6mv_rng!z6karena!#3VjliveI!#R}?!$%7g4mv_!$+,g8NHANDLES!u',5Lists7ListDef6Forall!u,jh_wf!w1kbi!#<vh8mv_n!ssk:mv_scratchK!{Qg!$3U%!#Z{6;ZifyClasses7rew_iff!sMB5mkrel!#uR8iff_sym!#dj=7inj_iff!#_QD7!viW3!$7:/v_slliw!#Jn@8bv_swrap!$5`<shift!#n][7ZBridgeBinr64!#zx'_lit!syc6zr!sm$!#}VG32!$,1M3!szFlow32!#~RIz!#T,]!x?,w!x?%!#zKM<!tCd5v_lui!yZA9bv_!$$>%!sNDconca!v&e5b_lui!v$N1!tAd4v_or!#[A<lor!t1[!#wh%A!|&/_wrap!zpN9!uVd6alu_or!vrN:!#4Rfaddiw!|&g!so$!u4N;!|&gmul!#4tg!yS]!sm':zr_mod_any!#4kD7mul_div!vMHmulop!|Of5m_mul!whNB!#;Jgrliw!#:{A!$36A7bv!}ES7!#8<g!u1$!~6d!uz%!snd8alu!sp$!x0N9!u4hl!u4]!|+'9zr_!xY&!u~il!vpf6v_sub!z[=3sub!z2N!$Tud6w!t_$!xON=!#4edb_shl_shr!$XTr>mod16385_clang!uLN7!#5nHsize04!$GTY<write_to_me!#|I\Mem2wa!se_3le8!yO\!$>;&@sf_install_store!v3K6BvBase=Z_to_le!#Yy$I!#:^C4core00K!sOJ1!uWh!uO$8_direct!sxd=sf_addr_ztobv!}qd9b_adds!#K-^!th'6!th$!$D@h!$V`^4Step>!$9R'!$Y6_!$KM$!$r/%!x8%_c!#`~[!sx+A!tl+!sy%!$<}\!$10$5c!$1'_!#Zw$cell_!#Mz\!sl%6!v<f!x&,writ!uMb8!uM$up!xq\3TacA!wm%lb_of!yga!st-u!st-!#}-:!#[]5!#=}'9add_asso!$GY_5dfa!#4E\3Tac?!{}&!$HD&!t\`ib!$Era9!t\+!sl_@!zA+!$g@$h!$y}f2!skg5!uMW!#cc3h!}\%!z578if!#6~%!#cX@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#dmDapp!sKB9and_morph!u1Ceq_i!$&[X3!#A5%:!$q~$_!#A<]3Tac<u8ro!yz'!so_6wds_ok!$RP^5wdesc!$RQ`!sj&!$QW_>!$=^%rite_w!$oaa!$5V%!#9?$!$2&f<!$Y+$!$2|%!#KAr!$|o'STAGE".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_UU_ENTRY : Z := (addr! (AddrU.f_target_run + 0xbe4)).       (** = P_ARM_ENTRY 2 *)
Definition P_UU_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0xc10)).   (** ra of the jal stage_bytes *)
Definition P_UU_RET_U8A : Z := (addr! (AddrU.f_target_run + 0xc1c)).     (** ra of the first jal dsl_u8 *)
Definition P_UU_RET_U8B : Z := (addr! (AddrU.f_target_run + 0xc28)).     (** ra of the second jal dsl_u8 *)
Definition P_UU_RET_FLAG : Z := (addr! (AddrU.f_target_run + 0xc68)).    (** ra of the jal dsl_flag *)
Definition P_UU_RET_UNC2 : Z := (addr! (AddrU.f_target_run + 0xc8c)).    (** ra of the jal uncompress2 *)
Definition P_UU_RET_UNC : Z := (addr! (AddrU.f_target_run + 0x2234)).    (** ra of the jal uncompress *)
Definition P_UU_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2258)).   (** ra of the jal dsl_note *)
Definition P_UU_RET_REP : Z := (addr! (AddrU.f_target_run + 0x2280)).    (** ra of the jal dsl_report *)
Definition P_UU_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x23bc)).   (** ra of the jal keep: j +0x23d8 *)
Definition P_UU_TAIL : Z := (addr! (AddrU.f_target_run + 0x23d8)).       (** snez s10,s1 ; j P_ACCT *)
Definition P_UU_FMT : Z := AddrU.a_target_run_68.                         (** "uncompress two=%d in=%lu used=%lu rc=%d\n" *)
Definition P_UU_OUT : Z := AddrU.a_target_run_20.                         (** "  out" *)

Lemma P_UU_ENTRY_arm : P_UU_ENTRY = P_ARM_ENTRY 2.
Proof. vm_compute. reflexivity. Qed.

(** +0xbe4: the two NULL tests (sc_in, sc_out: the statics' cells +8 / +16), stage_bytes(V, sc_in, 8192, K_ZBUF)
    (11-15 ou2_s0, P_uncompressO_head.v l.49) *)
Lemma uu2_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold P_UU_ENTRY, P_UU_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s10,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j +0x2944 *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j +0x2944 *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(** the u16 bounded by SC_OUT, clang's form: x = lo + 256 hi ; q = (x * 65533) >> 30 ; x - (q << 14 | q mod 4), as a 32-bit
    word, zero-extended from 16 bits = x mod 16385, on all 65536 byte pairs *)
Lemma two_bytes_mod16385 : forall g : Z -> Z -> Z,
  zforallb 256 0 (fun x => zforallb 256 0 (fun y => Z.eqb (g x y) ((x + 256 * y) mod 16385))) = true ->
  forall x y, 0 <= x < 256 -> 0 <= y < 256 -> g x y = (x + 256 * y) mod 16385.
Proof.
  intros g H x y Hx Hy.
  pose proof (zforallb_spec 256 0 _ H x ltac:(change (0 + Z.of_nat 256) with 256; lia)) as Hx'. cbv beta in Hx'.
  pose proof (zforallb_spec 256 0 _ Hx' y ltac:(change (0 + Z.of_nat 256) with 256; lia)) as Hy'. cbv beta in Hy'.
  apply Z.eqb_eq in Hy'. exact Hy'.
Qed.

Lemma bv_wrap32_smallU : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof.
  intros z H. unfold bv_wrap. replace (bv_modulus 32) with (2^32) by reflexivity. apply Z.mod_small; exact H.
Qed.

(** the same identity in the exact form the walk leaves in a0 after +0xc28 .. +0xc54 (x = lo | (hi << 8) as a 32-bit
    word; q = (x * 65533 mod 2^64) >> 30; a0 = zext16 (sext32 (x - ((q << 14) | sext32 (wrap32 (x * 65533) >> 30))))),
    proved symbolically: q = x / 16385 <= 3, so (q << 14) | q = 16385 q *)
Lemma mod16385_clang : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  (bv_swrap 32
     (Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a -
      Z.lor (Z.shiftl (Z.shiftr ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                   mod 18446744073709551616) 30) 14 mod 18446744073709551616)
            (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                                  mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb.
  pose proof (byte_cases (fun c => Z.eqb (bv_swrap 32 (Z.shiftl c 8) mod 18446744073709551616) (c * 256))
                ltac:(vm_compute; reflexivity) b Hb) as E1.
  cbv beta in E1. apply Z.eqb_eq in E1. rewrite E1. clear E1.
  rewrite (lor_bytes a b) by lia.
  set (X := a + 256 * b). assert (XR : 0 <= X < 65536) by (subst X; lia). clearbody X.
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia.
  rewrite (bv_wrap32_smallU (X * 65533)) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824.
  assert (Q : (X * 65533) / 1073741824 = X / 16385 /\ 0 <= X / 16385 <= 3).
  { pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as M1.
    pose proof (Z.div_mod X 16385 ltac:(lia)) as D2.
    pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
    set (q1 := (X * 65533) / 1073741824) in *. set (r1 := (X * 65533) mod 1073741824) in *.
    set (q2 := X / 16385) in *. set (r2 := X mod 16385) in *.
    clearbody q1 r1 q2 r2. lia. }
  destruct Q as [Q QR]. rewrite Q.
  set (q := X / 16385) in *.
  rewrite (swrap32_id q) by lia. rewrite (Z.mod_small q 18446744073709551616) by lia.
  rewrite (Z.shiftl_mul_pow2 q 14) by lia. rewrite (Z.mod_small (q * 2 ^ 14) 18446744073709551616) by lia.
  rewrite (lor_pow2 14 q q) by lia.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
  fold q in D2. change (2 ^ 14) with 16384 in *.
  rewrite (swrap32_id (X - (q + q * 16384))) by lia.
  rewrite (Z.mod_small (X - (q + q * 16384)) 18446744073709551616) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** the value in a0 (a function of the two bytes [a] [b]) is [(a + 256 * b) mod 16385]: EQ, by [mod16385_clang], else by
    the 65536 cases *)
Ltac a0_mod16385 a b Ra Rb EQ :=
  match goal with
  | |- context [Z_to_bv 64 (?E0 mod 65536)] =>
      let E := constr:(E0 mod 65536) in
      lazymatch E with context [a] => idtac end;
      lazymatch E with context [b] => idtac end;
      first [ assert (EQ : E = (a + 256 * b) mod 16385) by exact (mod16385_clang a b Ra Rb)
            | idtac "a0_mod16385: mod16385_clang did not match, 65536 cases";
              let f := eval pattern a, b in E in
              lazymatch f with
              | ?g _ _ =>
                  pose proof (two_bytes_mod16385 g ltac:(vm_compute; reflexivity) a b Ra Rb) as EQ;
                  cbv beta in EQ
              end ]
  end.

(** +0xc10: back from stage_bytes (a0 = n): s0 = n ; the two dsl_u8 calls (U_u8.dsl_u8_spec, built for r2 in w2) ; the
    u16 mod 16385 ; dlen := it at sp+264 ; slen := n at sp+1152 ; a0 = V ; at dsl_flag's entry
    (11-15 ou2_s1 + the first half of ou2_s1b, P_uncompressO_head.v l.110 / l.228) *)
Lemma uu2_s1 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (P : list byte) (w1 w2 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= n < 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegs m (SP + 264) [C8 w1] -> rw_cells psegs m (SP + 1152) [C8 w2] ->
  (forall (m' : word -> option byte) (z9 z11 z12 z13 : word),
     VAT psegs m' (SP + 504) (set_pc v (u16_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 (u16_val v P mod 16385))] -> rw_cells psegs m' (SP + 1152) [C8 (Z_to_bv 64 n)] ->
     munch [(SP + 504 + 16, SP + 504 + 24); (SP + 264, SP + 272); (SP + 1152, SP + 1160)] m m' ->
     wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) z9 (Z_to_bv 64 (SP + 504))
                      z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A02_proof ()) [] "#4;mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4g0000S10p-0pB1000g0017S11Q11g001US12g002_S13g003?S14g003bS15g004@S16Q!s%$g004eS17O1O1S18O1S19!s2%:O1Q14Q15Q!sR'Q19O1S1;O1S1<O1S1=O1S1>O1S1?Q!s%$g005JS1@Q1:O1!th%S1Ag005lQ!tH$6XS1B!sq$!t@&CO1S1DQ1?O2!t<'!t%$EO1S1FQ!t#'!s%qg007=S1Gg007YS1H!uX-!s%JB!s%$!u:&IO1S1JO1S1KO1!s$?S1LfUO2Q!tH$87S1MfVQ!tM6B!s/'!v<$NO1S1O!sp3PO2g008TS1Q!si'!t]&R!s6$!wb$SO2S1T!sP$91S1U!tH%9LS1VfV!s=%jS1WfVQ1TO2!s7$:FS1Xg00;NS1YfRQ1MfX!tr1B!s%'!un$Z!tC%[!tf'\O1S1]O2fVO4g00<VS1^Q1YfSg00=WS1_fWO1!sC&>cS1`Q1Yf!tq%?gS1aQ1Mf[Q!sh$YfXO3Q1GQ1MQ1_fZO1g00A2S1bfZO1O2f\!s]$BBS1cQ1YfWQ1Mf]!t{4;!tg%d!tp'e!s\$CHS1fg00ChS1gg00DmS1hfY!t2$F2S1iQ1gO1O3S1jO4Q!t/%XQ1Mf^Q!yG<BQ!|P%kO1S1l!t<%m!w{/nO2Q!sv%A!zQ1XQ1Yf4Q1Mfd!ur$S1og00FRS1pfbg00G]S1qfbfaO2O2O4Q!vr%5Q1_fcO1fbO4Q!vh%6O2S1r!t~&7Q1MfgQ1eO2Q1fQ1gQ1hg00HiS1sQ1>g00IOS1tg00IoS1ufefdO2!uU$B!uX:=!u>%v!uK/w!s,%x!ti$1Q!vX+!vU+8Q1MfhQ!ut%!tU&Q!tP$fg!sY3g00K<S1yQ!wc$L@S1zQ11Q11O2S1{g00L`S1|!s9%!y-$Mfi!vP&}!u0$;O1S1~O2!sC$}!x{4!|2%20O1S2!s0$2O1S23!vs%fQ1{Q!t+-fi!vZ&!s0$H!x[49!uy&24!s/'5!so=n!so8BQ!y8,S26O1S27!sj%iQ1{O1S28O3O3O3fcf9O3g00M@S29Q1Yfdf:!s7$NDS2:Q1Yflg00OES2;g00PGS2<Q!xU'QIO2!w8&kO2faf`f_f^f]!s:&jO2S2=f:!s5%Q1Mfk!vr%2>O2f9f8f7fWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFOOfd!si'H!uW-!#3:'!v]2!sA'20!ut%?!yl,!s$3S2@O2S2Afcg00RgS2BQ1?O1S2Cf;g00SIS2DQ1YO1O7O3!#9o$!s+Gi203z13pB1120i213z12!s3$1i223z11!s3$2i232z9!s2$3i242m'!s2$4f4Q!#4_$`!#4_$^f]O3Q1Ug00TRS2Ef_O1!s5%U_S2F!xz$tQ1Mfa!v}&G!vG$9O1S2HO2Q1V!se$Q1WQ1VQ2GO2!s4$GQ1MQ2Gg00V9S2IO2S2JQ1T!sD%!s}$g00WCS2Kg00WcS2LQ1:f^!|i%bf_O1!s}&Gg00XCS2Mf_O1g00YMS2N!sF$!t7'!s5%!s\'2!t[,1_!s8%g00Z^S2O!#7=+!sV0!u&%GQ2J!sX+!s$3Q!zk%cQ2;Q2<fY!zB&bO2fX!y|/!s>&aO2!z-;fEfDfCfBfAf@f?f>f=OOf[!z@4!z42!#<N-6Q!~^%PO1S2Q!z#%R!s,%SO1S2TO1S2UO1S2V!zJ+2S2WfZQ2Cf\Q!z3-f0Q2Efa!x_$Q!xZ,oQ!xH61o!xH/1oQ!xC%X!xC1Q2KQ!x9%a!x9'b!x9,Q2MfbO1Q2N!s<$!x/-b!sR,!x/1!s8%!x&/!sQ1o!x&&X!sS+!x&4!uR0Mfe!{-&Y!u\72Y!z~0Y!u\&Z!u\;b!u\'c!u\1c!u\%c!u\1c!sR,!u\1c!u\4!sQ0!td%GQ2Z!sS+!z^8g!z^&!#5z&fO2f\f[fZfY!zf%!s>&eO2S2[!#5qB!zi,OOf_Q2Wf^Q2Cf`!yX3!vz-g!vz$!yU8Mfh!w?&\!w%0\!w%&]!w%;e!w%'f!w%1f!w%%f!w%1f!sR,!w%1f!w%4!sQ0!td%GQ2]!sS+!y]5!ss&}!u7/1}!u7&^!u7;f!u7'g!u71g!u7%g!u71g!sR,!u71g!u74!sQ1}!u7&^!sS+!y86k!y8&aQ2=!#<?&!y9%!y1&i!#FB$!#<%FfEOOfcQ2WfbQ2Cfd!y-2!|_&>!vK0Mfl!xt&_!vU&`!vU;i!vU'j!vU1j!vU%j!vU1j!sR,!vU1j!vU4!sQ02_!vU&`!sS+!xd4!u1'm!u1&a!u1&b!u1;j!u1'k!u11k!u1%k!u11k!sR,!u11k!u14!sQ02a!u1&b!sS+!x^4o!x^&e!xM&nO2fdfcfb!#B-&!s>&mO2!xw'!xmEOOfgQ2WffQ2Cfh!xe3!vL'o!~j&IO2!vF;m!vF'n!vF1n!vF%n!vF1n!sR,!vF1n!vF4!sQ1Mfp!x$&c!vP%1MQ2c!th&!se&!xa1!tv2n!tv'o!tv1o!tv%o!tv1o!sR,!tv1o!tv4!sQ1Mfq!tv&d!tv,d!tv+o!tv/!xN&s!xN&i!x6&rO2S2efhfgfffe!xY%!sA&qO2S2f!#Gn+!x\COOfkQ2WfjQ2Cfl!#8C7!v?+p!v?'q!v?1r!v?%r!v?1r!sR%r!v?4r!v?4!sQ1Mft!v?&g!v?,g!v?+r!v?0!tS+s!tS%s!tS1s!t$%s!tS4s!tS4!sQ1Mfu!tS&h!tS,h!tS+s!tS,!wj&w!wj&m!wO&vO2S2iflfkfjfi!wr%!sA&uO2S2j!x#'!wrEOOfoQ2WfnQ2Cfp!}@52Mfu!ut%u!ut1v!uI%v!ut4v!ut4!sQ1Mfx!ut&k!ut,k!ut+v!ut-!t;+w!sh%w!t;4w!t;4!sQ1Mfy!t;&l!t;,l!t;+w!t;'!w/&{!w/&q!vl&zO2S2mfpfofnfm!w7%!sA&yO2S2n!wD'!w7EOOfsQ2WfrQ2Cft!w/6Nfy!u1%y!u\4z!u\4z!sQ%z!u\'|!u\&o!u\,o!u\+z!u\+!s{/{!s{4{!s{%{!s{'}!s{&p!s{,p!s{+!sL$!vW'p+01@!vZ&u!v?&~O2ftfsfrfq!v_%!s>&}O2S2q!vl'!v_EOOfwQ2WfvQ2Cfx!#>a71_f}!uD4~!uD%~!uD&p+01A!uG&r!uG,r!uG+!sO$O2g00[8!uF$fM!s4$\BS2sQ2!sg$@O1O1g00]K!su$fNO2Q2sQ2N!s5$!sC&^\p+01BfO!sC%1_!s5$!sC&_hQ1Yf~!s<&CO1!sR%ZO5!{T&!uE$!sB&!tu+!s8+!#6/'!sz%2!sJ%!#cL&a3!#Y{4!uq&F!uq&tQ!#[m&2tQ!#[H:!sW&e!vW+FQ!#[&:!sQ&n!sQ/!#Zi$!#Za&S2u!vY%2Q1yQ!s3&!s8%3g00b<!yV&AO2Q29!s3'!s8%3g00cES2v!s=&IQ2<f~!y_%p+01HO2S2wf}f|f{fzfyfxfw!sD,GO2S2xfvfu!zG1!z:;OO!tD$Q2W!tm$Q2Cp+01B!z1'g00dRS2yQ1E!#ad&B!#Sh0!#Sz4!s%%OO1S2z!#Zv-{O1S2|O!#[63}g00e5S2~Q1EQ2}O2O3S30g00ehS31g00fTS32Q2yQ1DQ2HQ2~Q1DQ1HQ!ss$2O3!sA&1HQ1NO1S33!sI&33!sr%4!sG$5Q21O1S35Q1VQ2~Q!s/$!sG%6O4S37!sg$8O1S38Q2;g00g@S39Q1?Q!s+@g00gm!#]:$3:g00hZS3;Q1?fbO2S3<Q3:O4Q!s8%rO2S3=!s8/yO2S3>!su':!s<&jO2S3?!sN$S3@!sS+}O2S3A!tP1!sY'nO2!s~/vO2!sH3fO2S3B!sK$O4S3C!sR+~O2S3D!uU7!sa'p!t'&S3E!s8&wO2S3F!sN3hO2S3G!sQ&H!t/+{O2S3I!t%9lO2S3J!sY&K!s;&tO2S3L!sQ3dO2S3M!sQ&NO4S3O!uA%PQ2C!wj=!se'q!u;+Q!s8%Q2xO2S3R!sO3iO2S3S!sR&T!u<+|O2S3U!t&9m!wD1u!wD5eO2S3V!wD+WO4S3X!tV'!vl$Y!u3?o!u3+ZQ!u$5gO2S3[!sG&\!tU+zO2S3]!sw9kO2S3^!sY&_!s;&sO2S3`!sQ3cO2S3a!sQ&bO4S3cO4!u=%d!#3C$!#_n2BQ!#_+/3e!#3b7O7g00i<S3fQ1@Q1FO1S3g!tB$FQ30O2S3hO2Q2FQ3gg00iVS3iQ1YQ2WO2Q3hO3dQ3fg00jXS3jg00k8S3!uL$l!sZ$!s9$XS3mQ30O1Q3k!sW%!t9$zg00lXS3n!#n+$3oO1S3pQ3;Q3oQ1|Q!s?$Q37Q38O4O2S3q!tW&pg00mDS3r!s{&qO3dg00n5S3sQ!#yg&o?S3tQ10Q2;!zT=!s+%bQ3`!yO&]Q3_O4Q!}?,ZQ3FQ3\O4S3uO4S3v!wU%!#9N%S3w!sq1!{;&f!{:$xQ!zw%UQ!z$%yO4S3z!|5C!#4H$S3{!sq&!wJ$|Q!#40$AQ!#39+!#9e+IO2S3}O2S3~!su1EQ3YQ!~b%IQ!}_%O4!xm%!x}%A!x}&C!#@l,2i251tpB0125g010GS40Q32Q2xg010oS41Q35Q1>Q36O3S42O3S43!sD%1ZS44Q1?Q43!zM'Mp+01GQ1VO2S45O2S46Q2xQ!sM4g0128S47Q1>!~q$!#8e$2Q46g012bS48Q2xQ35!tD$g013lS49!t&,O6g015>S4:Q11!v;+O1S4;Q45!sN$g015[S4<!#=7$1O6O6O5Q!#=x,!|W'!|8:Q!#<oDB!#=%E\!#<d,4=!#<w34>!s95?Q!#=,$4?O!w4$@Q31Q!#<{'!#<X'1HQ!sd$!#<{,R!sA-=!sA,35Q1]!#<m&]!s{%AO4S4BQ38!|@-!#7z-XQ!#5s2Z!zF/!xX&H!sv%2S4CO2!|G$!|c$c!z9,!#4W4!#4Z$UO1S4D!uk,EO2S4F!wP8O7Q3fQ!#4U'4@O2S4GO2S4H!#4X$Q!#4S$3eO2Q4GO3dQ!#4>&Q3mQ4@!#49&S4I!sp$!#3|3!v#$O4O2S4J!#3|&Q3r!sa%4J!sa$KQ!#3u&Q!#3p2!~C;{!vb$!~$-S4LQ!}k6|!}k:!v-%!}k8!}f%Q!}a&wQ!}\+4AO3S4MO3S4NQ4C!}0'N!w}+Q!}'&wO2!x'&!sM$8Q2wQ35!sf$Q!|y%!xK&6O5g016<S4O!xm/Q4EQ38!#OT$?Q2FQ1?f0!#:45!xS/PO2S4QO3i261b!u9$6Q3f!to$QO2g016ZS4R!u=$F!sq&38O2S4SO3S4Tg017?S4U!tI+6!tF%Q4TQ4QQ1?eO3!~@,J!we6!wF9!{=4I!#L3$4!#4B$!wc1S4W!wfB!#3@3!#|{,1B!#37B!s%8BQ!$-o%4X!#362!s$3S4Y!s95Z!#3Y&Z!~\%[g018JS4\!#I=,7O1!#3E,Y!#3`,5!tO$NO1S4]O1S4!$0r4!$#R'4!t>%_!tM1`Q2~Q4^Q4`!tM%aO2S4b!#4'0!s+%!#<_%!x~$S4cQ3yO4Q2CQ4WO4S4d!w>%!#3X71B!s21!s5'!$%-?4eO2S4f!|u:S4g!#4$0[O2S4!#AW'!#3}%4FO2Q4h!#3}3[!#A8-!#3z5b!#3z'i!#3z/[O1Q4iO3dg0196S4jQ!#@h8!vI+TO2!vF0!z[&!|V'41Q4^!s2$aO3O3S4k!#3\;!t8,!w1'!sSE4gO2!#5q<!s+;NQ3L!#Bc%IQ3KO4Q!#B:+EQ3x!}'$O4S4lQ3|!sa1{Q3>!#6T1m!us%!t<<:!#Cy+~!#Cy+u!#B94JO2S4n!#Jh+!s+%Q!#3%5J!#3%%o!#3%$!#D$,O4S4p!wL%C!v^&B!v^&D!#7i6TQ4Qf0O5g01:BS4qQ!ve;4lQ4cQ!uc'!t2+f0!t1<i271y!t6$7Q4kQ4fg01;LS4rQ4EQ4e!}I$aQ3f!zN$!{q$sO5O4!tZ$<US4tQ1Yg01=ZS4uQ4QQ3}f~!#XS&Q2wfx!#X>F!tl$!y\%4Vp+01Gp+01F!u2$OQ!vj%4gg01>jS4v!sJ5!sf/!tQ7w!#YoK!#`}%OX!zv$!uH$4np+01@!sz'Q3}fy!stG!th,Q4op+01H!u++Df0ORg01@:S4wQ!$?'+A!s21!#qq$0f5!#cU$Q4Q!zE,OO2S4xp+01E!sx$!u~3!sO+NO2S4y!#]@&g01ACS4zp+0!zc%LO2O2f3f2f1!#]L&!vK?!#]-$Hg01BNS4{Q4QO1S4|!uP$Q2Cf0!#dC-Q1UQ1y!#a>;O!|-&}!#a>'4}!#a>&28O3p+01If0!sn%!#_u'!s8+!$Ae$0O2S4~!s6$X!s6$Q4}Q1p!uV$g01CTS5!{c$MO1!$BV,0!#cM%M!#c{$LO4O!#pz'S51!{v$4i283x13!s3$8i293x1!}H%9i2:3x1!sM%:!#hE+Lf1!#g0$!x3-5!$3U'0f6!x66PO2p!{-'!x83Q!xO%@!#3\%!w|%N!u-%2O2f4!w~${!w~E!w|%IQ!wo%HQ2Cf1!woNP!wo%52!wo+52!wo3Jf1!wo2!s8+!wo%1O2S53!wo,1Q52!wo&NQ!wj%N!wj01!wj&N!wj%M!wj,!w8,Rf!#wh+0f8!v~6R!v~%!}2,!w0-!sL,Q!sL%B!w00Pp!|v%O2f6f5f4!#fZ0!w49!w0%K!w0&JQ2Cf3!w0NS!w0&4!w0,4!w03Mf4!w02!s8+!w0%4O2S55!w0,4Q54!w0&Q!w0&Q!w004!w0&Q!w0%P!w0-!t}AT!t}&6!t},6!t}3Nf5!t}2!s8+!t}%5O2S57!t},5Q56!t}&R!t}&R!t}05!t}&R!t}%Q!t}'!y,,Vf;!}?%!u1=V!u1&8!u1,8!u13Pf7!u12Qf8!u1/8O2S59!u1,8!t'&W!t'$!u;&U!u;&U!u;08!u;&U!u;%T!u;+!t=/Rf9!t=/9O2S5:!t=,9!t=&X!t=/V!t=&V!t=09!t=&V!t=%U!t=%!vP,Zf?!|W%!tI'Tf;!tI/<O2S5;!tI,<!tI&[!tI/Y!tI&Y!tI0<!tI&Y!tI%X!tI&!t%+=O2S5<!t%,=!t%&\!t%/Z!t%&Z!t%0=!t%&Z!t%%YO4!uJ/^fC!xt%!t5$?O2S5=!t5,@!t5&_!t5/]!t5&]!t50@!t5&]!t5%\!t5$4O!#B^%!#3w1`!#3Q$Vp+01Up+01Tp+01Sp!{5$!sL+_O2S5!#8O$!#3z/^!t6%2O2!$?U$p+01Lp+01Kp+01Jp+01Ip!#4~:p!#>B0p!#@E-fz!#4I$Y!#4I%XQ2CfA!#Y6,10!vX,bf0O3i2;3ms'pB012;Q2B!$R+$5?Q1@!s1&@g01D^S5AQ1Y!|w<!$M@%5B!|w,B!|w/S5!u%$[!ub%aQ1fg01EiS5Dg01FlS5E!tJ$1O1!s-<5?O5Q1iQ5DO1O3S5Ff:f6g01GoS5GQ1Ug01HJS5HQ1UQ!s+25HO2S5IO2S5JO2S5KO2!s=$G!s+$Kg01HfS5L!s7'JQ!s2,I!s2-H!s2$LO4S5MO4S5NO4S5OO4!s:&Pg01IBS5Q!uY%5CQ5FO3eO9g01JES5R!w>&!u{+5FO5g01KJS5S!v{?b!v{&T!v{$S5U!v~$T!v~$S5V!w%+Wp+01\fC!s],nO2S5X!$Zl'p!{E%!$Zg+S5Yfrf;f7g01L[S5Z!#~&+!zz$[O1!#~a%2KQ5[!#~;$1Q1ig01M@S5\O1Q13Q5\O1g01MlS5]Q11!#>D$^g01NJS5_!x,$g01NhS5`g01OLS5a!s;'P7S5bg01PVS5cQ5cg01Q6S5dg01QVS5eQ!sQ&Q5bQ!sG$Q!sB$R:S5f!sB;^S5gQ11g01SIS5hQ11Q!s+$g01SlS5i!u9$7O2S5jg01TOS5k!s9$!vL$lO3S5mQ!s9%2!yO$nO3S5og01U2S5pQ!sx-Q5j!sP&!wh%qO3S5r!s9'!ws$sO3S5tO4g01UYS5uO7Q!u09Q!u'$!s~'!sk'!|R$3S5vQ5pQ5mO4Q5uO7O7g01V9!sm7O5S5w!sF%]!sF,dO2S5xg01W?f0f2Q3fQ3jg01X1S5yO2S5z!#qn&1XQf0f2O2Q5y!#Vz$Y=!uD$Vf1O3O4S5{i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!#Go$?S5!{F%U!$/b,Mf0!wD&}!w9&~!s>,]O2S60!vl%6!$,x+60!{f%62Q5}O!t~$HO!$[\$?S63!#Rk$dO1i2@7__arith!t]$@i2A4cstr!s4$A!tW05XQ2Kg01Y\S64Q!s%7g01Z;S65O1O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O2Q5!$mc$Q5VQ5XO2S6>!t|&e!tL8ZZS6?Q5Y!t2%@!sg'!s\,g01[cS6AQ5WQ5XQ6@O3eO:!$fD%CQ5XQ5YO4Q!#3[@c!vx&!#7X$S6C!vs$!#7[$S6D!#3[&6Ep+01]fD!s],eO2S6F!#3[/_!#3[/6Gftf<f8Q!#3V-`O2S6H!#3V-6H!#3V+Q!#3Q-Q5^Q!#3=%Q5`!|:9!~w8!|hH!}n2!uD$IO3S6JQ!~H$6K!|y$t!|y&!szB!}N$6J!}N+Q5wO7Q5xQ5{!|,%!{y%!{p%!{h&6L!{h9!tY$M!{h%6NQ!{S'62Q6M!{H4O!{H%eO1!{=%!{566FQ!z>$6C!so&DQ6FO2S6P!z>86F!w\$?Q6G!z9%Q!sb'!sW-6AQ6E!t$$Q!z4/D!s9$GO4g01\oS6R!z9?!$pJ%6S!z9&T!tL$S!z9&U!z9+Vp+01^fE!#Bw%b!#Bw$afyf=!yq0aO2S6W!yq0WO1S6XO2p-0!tL'!s%%fQ5\g01^:S6Yg01^fS6Z!#8i$_OS6[Q11Q66O2Q!s<$Q!s7&4Q!~P$2!s6'5O2S6\O3O3S6]g01`8S6^O2!{-'O3S6_!#;^,`dS6`!s_$!s+$!#;j$4O2S6af2g01aBS6b!yx$O4f!sF'!v&$cO4S6dQ!#<2+a`S6!{aW!#;:$!$ys%2S6fg01bDS6g!sA'8O2S6h!{,&S6iQ2BQ5cO1Q6!|x]jQ6hO3!|\$!t3%B!tN+j!t8+k!t8+!~IujQ6fO3S6lQ!#=M16jQ5qO3Q5sO3!tX&g01bkS6m!s|7f6O6S6n!~<&O8O8!~@Ai2B4__x!#\6$Bi2C4__x!#\Q$Ci2D4__x4!s4$Di2E4__p!#;b$ES6o!zo32FQ11f1f!z&$p!}`%f!yT$!y8%q!}y/f!s;&r!#3Z%4!#Ld%~!#X,$!#3H+!$pn-12?!s+$B!s+$C!s+$D!s+$ES6s!$X,,p+01f!}q&!$Bi$S6u!}R&d!#7q$b!s2&!sQ%!$D%-c!$S5$!sS'fafxO7!#4h;!~O+Q6XO2Q6T!#4o%U!s@,!#5g'S6veQ!s&$AQ6V!sa13eO9!#OE%!#3L2O4g01cOS6w!#4V;!$jU%6x!#LC'6x!#LC%S6y!$E18e!$E\-e!$E\?e!$E\-e!$E\36zp+0!u&%_fFfNg01dYS6{!ss&6y!#5|%|Q!sP&f!$hd$Ug01edS6}Q1!$`W&6!$Gk$S6~f0O2Q1Wf0Q6uO2!wZ%UQ!sR-!x$%1eO2S70!sT,!s?'25O2S71!sa?nO2S72!sa67O2S73!sa&5H!#XX%!#7o-dO2S74!#7o-74O1O2g01f=S75!sr&!$jt%76!$k<%!sS$76!s1+2HO2S77!s4&1t!s]&j!{t%2!tH$!{k/g01fnQ1RQ1SO2S78!$Nc&R!sx+1S!uD$!s1$T!sc1S79!sK'RO2S7:Q5Hg01gV!sw%f1O3pB0000i2F2Ha!~G$FS7;Q!sP$!sa'!s{/!sF$<g01h:S7!#Xv&k!u3,Q6}!~u%Q2HQ1VO3S7>O1S7!$&[$!yt'!$hC%7@!$5{$h[S7AQ2Hg01i8S7BQ7@!v$&Q1t!s3,!$}+&g01iUS7C!s@'!$iQ&!vx$D!xa'!v{-!$gO%7E!sJ&F!sZ%7F!w60g01j<S7GQ!sN&Q1W!u;&2S7H!s}$!s7%!s}'n!s}&I!s}&J!wY%7J!$86%!s},cS7KQ!sN&Q7>!v&&7B!so&!$eq$S7L!tF&V!u`-kIS7MQ!sA'!sb+!tS'2!#KK%7N!sG&N!sb'Q5Lg01koS7OQ!sD&S7PeQ7PQ7=Q1u!tG$!u=$O2Q1x!x%/1x!x%&QO1S7R!s<'u!t>$!s^$O2S7SQ1MQ7AQ1xQ7BQ7S!sk$!wy&!s3'!t[+7C!s;'!zi'xO2S7T!wt1!t0$1!t5$O2S7U!sL&V!wv&!s\%!vw'Q7GQ!sI&!sz$x!wq&W!wq&1x!sz,2!t#$O2S7X!sz&!$wi%7Y!ws0Q7KQ!sI&Q7Q!wn-!sl$3!sq$O2S7Z!tE&!wp+Q7MQ!s<'!s_+!tM+4!sd$O2S7[!sI&[!wm-Q7OQ!s?&S7\eQ7\!#<W,!#KD1!#C+-!tX$]f1Q!#C#'S7!#Kc+!#AR:!#@W7g01m;!sVN!#@pAtQ5pQ6f!#KlG6fg01m_S7_Q5v!#Kq'O6S7`Q!#A$94O6S7aO7!#B|B7`!#AJ%!#AH@!#A@$!#@t%7b!wC-U!z]&61f1!y|$f1Q62O2O2g01nFS7c!x3%f!#gu&!#:s&1Mf!#Ym%7dQ1~O2!sH%Wf2!|C$d!#=@$2O2Q!si'!#A40!#A-0ES7ef0!#:p428Q1eO2fB!t&%B!s<+25!t+%!#;M628Q1n!s[87!s[+!#;G$fB!s?$fAO4!#AC$!ss2!s`&7!u_&f!u_%A!s~%A!u_$f!u_+!s|&ei2G3H1!#O~$Gi2H3H10!s3$Hi2I2H9!s2$Ii2J2H8!s2$Ji2K2H!#Bm$Ki2L2H6!s2$Li2M2H5!s2$Mi2N2H!tt%Ni2O2H3!s2$Oi2P2H2!s2$Pi2Q2H!tG%Qi2R2H!tF%Ri2S7__sat3!s[%Si2T!s7&!sx%Ti2U!s7&!t=%U!s+$A!#<%&V1x!yS$V!#Nj$ncS7g!#B426~Q6u!#BK470Q71!s=62Q73!#BN,f0O2Q!s{5!#D;'!%'n$S7h!#D;'7h!#iX-f1!yr0Veg01oiS7iQ6|Q6zO2ef>O6O6Q1y!#C7+O3g020nS7j!#gB%`!s'$fGfNf;O6!#q_+`fGO!#|E,HQ7h!#o3%e!#o3%e!#o3/H!#Fl%e!#Fl$dO4!#lf+i!#o65h!#o6$!#nW$p+01\p+01[p+01Z!sL,g!sL%X!#o3/f!t6%2O2!${s$p!#ot0p+01Qp!#|W'p!$$k'p!#o[S!#oB$a!#oB%`Q2CfI!#|e-f7!v=&J!wz&!%Da$!vG&g!vG&g!vG0K!vG&h!vG%gO4g0228S7kQ14f0O1Q14f1O!$'f'4f2O1f1f0O3!#9x%47f3f2O2!s/%1O2O3S7l!#3x%!sI+2f1!sI%2f0!$AF$!ss$3O1!sA$!#:H%S7mQ7l!sB&4O1!t$$!#@7'22Vf2!tJ%f0n20010!s#$12!s-%0i2W2b!#Q+$Wi2X2b!#Pf$Xi2Y1n!s1$YS7nQ!uR47m!zr$W!s+$X!s+$YS7of0!xT$QQ4|!$8&&P!$?H$!uJ$!sC%!uL$!s1$|O2O3dO4i2Z1H!}u$Z!sR$?!si%!{R$3:S7p!s9&1?!zR,n!zR6mO2S7qp+01cp+0!#Pj$ap!|3'_!sO,lO2S7rp+01]!zX0kp+01j!zX$QfPf!#up$p+01Xp+01Wp!#wg:p!zqT!zX%f!#_y%Q2CfN!zW/!wA$6Q4OQ11g023VS7s!#3f$g0243S7t!$qH%j!zD%i!$qt%jO1O3S7uO3Q11!vK8!v>?!v10f0O2S7v!v#~!v#/Q4!s]$!v$5i2[1z!v,$[Q7pQ11!}K&jO!#6l$!}u$NQ7E!}k&k!|<$!#X{$[f2g025>S7w!#7j&uO3S7xg025[S7y!so$p+01iO2O6!ss&MQ7@!ss&jQ7x!~Y$!w6+k!w6%j!w6&!%4&%{!{T${!vQ%z!{&${!sZ,l!sZ%k!sZ&lO1O3!$9d$!%Qy%!sW3n!sW%m!sW&n!sW,!to$R!#=z%1!#4[-oQ!u['f!xq${!#9^$!xp&23!|=522!#7C$hp+01gp!#7?'p!#eG$!sL'1!sL%!%/H%Q!zF'f2O3O2S7|!%&I$p!#8Z:p!yPc!y7%k!y7&jQ2CfS!y71\2P!#\s$\!s+$Qf1!vu821!vu$20!vu%21!x&%!#=N%f1f0O4S7}!w,+U!w,&4!w,-22!w,+!s`,2f1O4O3S7~O2O4g026lS80!tC&3!tC%2!tC&3O1!#Wg-22O2S81!#Wg-81!#oK'!#K04!#JiE!#Iz?j!#Iz/S82!#H|'82!#H`H!tg'Gf0f1O2S83Q1Gf!#Lf$84!#GR4f!v#'5O1!uz&5O1fnO!#C^$!#`Z%O4!#Hx,V!y{+!x&,!ve5O3S85O3S86!#Py$86Q1HQ1vO1S87O!#Ir&G!w>-!x$+!s^%8!#P{$88!t1,O!$6&'!tY>4!tY%3!t$&4!tY%9O3S8:!tY&:Q!tQ64!tQ0!sV$;!tQ&;!t%,O!$6>-2!$?a527!}G%mp+01lp!#:T'p!#@M$!sL'6!sL%g!#7s%5O2S8<!%,E$p!#8O:p!}{c!}b$20!}b&oQ2CfX!#BN/0!vw?6!vw%5!vN&6O1O3O3S8=!vt&=!vt77!vt/!sq+7!sq%6!sK,!sq%>!w7&>!sN,!#OW$p!#30/8!se%7!se&8!#84&!u34f0O3S8?!to&?!to&i2]1p!|=$]S8@f!#31,8f7O4S8Af6O6!v%68AO3S8!#Ok$Q8B!su&S8C!to39!to%8!to&9!to1!s;%:!v8-!tv%D!ut&D!sl&:!ut%!tx%!tu/9f8O4S8Ef7!tu+!t7+!{&-EO3S8F!s{&F!ti,!{&%!$d<%2=!{#3<O2S8Gp!#[H'p!#]X'p!#`O$!sO';O2S8Hp!#bz$!{,$:O2S8I!%5V$p!#:Z:p!{Fc!{,%5!{,%24Q2Cf]!$e9;!$be-!$bh${O1S8J!$a$38K!$d9%8KO2O3S8L!$pl/1HQ1kO1S8M!$d:+!sl$2O3Q34Q36O4S8N!$cA6!$\k=!$y:&W!%$A/p!#NY$S8O!s;2n!%$Y3!vW$!%#u&8P!sS-!#:Z$Q!tA<c!%%\0`O2S8R!sN6[!sN&O4S8SO4Q4c!uBBe!t]+T!$^]%8IO2S8U!sR6]!sR+V!u1/0O2S8W!t0<a!s\+!%';%f^!v78Y!sN+Y!%%Z%8Z!%,tFp+01f!sb+[!u<'H!t38^!sO+\!u9/1O2S8]!t,<b!s\+^!u9&_O2S8_!sQ6Z!sQ+`O4S8aO4S8b!tb'GO2S8!wXCd!sh+dQ!wM8\!sG+e!z,/oO2S8f!s}<`!s\+g!s;,hO2S8h!sT6X!sT+iO4S8j!wX'k!~'%!#F=$!$mU42TO1S8lO1S8!%w9+2S8n!~Z5!$x]18LO2S8o!$k[2QO2Q8o!$k[28L!$k[@!~8$O4O2S8p!$k[-!s^$8p!s^$!$iaQ8iQ8h!}9%8fQ8g!yT/3O2S8q!sO'd!y9&aO2S8rQ8eO4S8sO4S8t!}E38[Q3|Q!zI$8]Q8aO4!$ixC!#3l%S8uQ8cQ8PO4Q8QQ8SO4S8!$ma&!#8B'=O2S8wO2S8x!tF1T!sP/f;O2S8yO2S8zQ!~9$!~++!}i'p!#O=$S8{Q8YO4S8|!${#'26Q!xM%5Q2Cf^!$j960Q32Q8IQ42O3S8}!s1$4!t,$}!y`'Mf:!#oC$8~O2S90!sJ8!#X9%8IO2S91!%,B&90Q48Q8I!%,=&Q49!ss&O6Q!%,0'4;Q8~f:Q4<f:!%+u32=Q!{@'!zi7Q4@Q!%&C1!#4I-8bQ!~32!xr'!u0+p+02<Q1!%&C$92O2!y,$!y`$j!vh,!|f5BQ!|V,S93O2S94!|Y8!%%z18n!%%z'4IQ!%%'>!t~%!zX78z!zX0S95O4S96!un-vQ!yn6|!yY+!y;1!u/%!y;CGQ4MO3S97Q92!xo&97!xo4GO!%%''92!xl$G!%%'0!w3'6O5Q!%$~193!%$~E!wA%lO1S98!wF,9O2S9:!#\?'!%%%$9:O2!$wL%94Q4SO3S9;Q4U!t7+!%$l&9;Q9:!%$l12!%EV&!vvE!yf4=!uy&O2!w82S9<!w;?!%$fe26!v1'!%4y3O1S9!%4{49!%4{&9!%4{$9@Q!%$C<9!%4},!%$3/!tV'!%#~19A!%#~%9A!t'%BO2S9C!#Cc58t!vf&9:O2S9DQ95!#6o$9<O4S9E!vS%4f!zh7S9F!#:O/9@O2S9G!#:O194O2Q9!%4'39@!#:O@!t|$O4O2S9H!#:O-!s^$9H!}~$j!}r<!uJ&;O2!uG0!uD&!zY+!%##&9BO3O3S9I!}G9!t5,!v/'!sPB9FO!$~yT8YQ8{!#<>%WQ8X!#<>-4!#CA'8TQ3<!{E$O4S9J!%#'28u!#:f/<O2S9KO2!#;]09L!#<CD!#=p&x!#=p$8qQ8s!%#=32>O2S9MO!%#=0!#EH'!}R/>!#t]$9N!}U%!#6E%!sW&^!#<B+jO2Q8`!#B;%9O!wz%7!w7&6Q2Cf_!#6&59;Q9:f0O5Q!%#M=9JQ9DQ!us'9OO4S9P!t,$f0!t+>7Q9IQ4fQ4rQ93!%#C%9BQ!%#8&!#`H%;f:O2Q12Q4tQ1YQ4uQ9:Q9!#Z8$p!$+v'p!#QG'Q8wQ9Kp!#YQ'p!#P}t27!zk&N!uV%;f_OQp+02?!{1$!uq%!~:&!ur3Q4v!s^/!st/!uMF!%a|$p!uS|f9fIfOQ1UQ2!}G$<O!&-}09N!$5l+Q1!%eI&9N!#Z{'1M!sJ$IO2S9Q!%u19!uq$!%o{%!t3&!st&!#WU&<O1!#W<%<!#e'$!sB%!s8'!s^-!%fw/!s;,!$DN0!sZ4!u#%GQ9Q!s\/!s$3!&7r$p!xF$!|r%R!zR&=f<O!wb$<!$rx$R!vM&>!vM2!sd%!%er%9S!vZ8S!vZ0S!vZ&T!vZ>>!vZ-?!vZ4?!vZ+?!vZ4?!s^0!vZ4?!vZ7!sZ3!u#%GQ9T!s\/!vZ5!u}4B!u}&U!u}8U!u}0U!u}&V!u}>?!u}-@!u}4@!u}+@!u}4@!s^0!u}4@!u}7!sZ3!u#%GQ9!s\0!yW;C!#nJ-Af@!yT%@O!&2B1p+02D!vE&W!vE7!sI%E!sI&X!vR0X!vR&Y!vR>B!vR-C!vR4C!vR+C!vR4C!s^0!vR4C!vR7!sZ3!u#%GQ9Y!s\/!yO5!ub/!%lL%9Z!ub0Z!ub&[!ub>C!ub-D!ub4D!ub+D!ub4D!s^0!ub4D!ub7!sZ3!u#%GQ9[!s\/!y49G!y4/EfD!y4%D!%re-!sN$!%M5$S9!&83/!sA%!%J^%9]!v7&^!v7>F!v7-G!v74G!v7+G!v74G!s^0!v74G!v77!sZ39]!v7&^!s\/!xq4!uR-!%A/%9!&5+%9`!uR>G!uR-H!uR4H!uR+H!uR4H!s^0!uR4H!uR7!sZ39!&5G%9`!s\/!xa7K!uJ&a!xd&IfH!xd%HO3!$Y@02L!sQ&b!%wv%!ur<J!ur-K!ur4K!ur+K!ur4K!s^0!ur4K!ur7!sZ4!t4$M!t{&!&2k+9!&2k'!sR+!xY1!u?5K!u?-L!u?4L!u?+L!u?4L!s^0!u?4L!u?7!sZ4!t4$N!u?&!&34+9d!u?/L!u?/!xF,O!~%/MfL!xC%LO!&264!sG$!u_-N!u_4O!u_+O!u_4O!s^+O!u_7O!u_7!sZ4!t4$Q!u_&e!u_,e!u_/O!u_1!tn-P!tn+P!tn4P!t:+P!tn7P!tn7!sZ4!t4$R!tn&f!tn,f!tn/P!tn,!wM,S!wM/Qf!%AL$2P!&,h'!t$%!u6+R!u64S!tZ+S!u67S!u67!sZ4!t4$U!u6&!&6T+9g!u6/S!u6/!tP-T!st+T!tP7T!tP7!sZ4!tP$!%::%9!&6Q+9h!tP/T!tP'!v^,!%9h$S9i!va&UfT!va%T!va+!ts$V!t?+V!ts7W!ts7W!sZ+W!ts-Y!t@&j!ts,j!ts/W!ts,!t21X!t27X!t2+X!t2-Z!t2&!&6\+9k!t2/!sR$!u}/!%:,$S9l!u}&YfX!u}%X!#=2-!sb$Z!tU7[!tU+[!tU-]!s|&m!tU,m!tU/[!tU&5GQ2!$:}%2\f[O2S9nO!#K#6^!sw&!&VZ,S9p!vG,9oO2S9q!yu&1MQ9!&V`%9rQ1TO2S9sQ!#7/7!tB$tO1S9uQ1bQ9nO1S9v!#4U,!s9$Q2N!sA&w!we&GQ9wQ9v!ws1!sJ&x!vE/9x!sM%9!&7D%9rQ9x!#3u+!s$'S9y!#Mx%\!v1,]f\O2O1fM!&3Q'3<O1O1!s5$bp+03=!s5'!~N$3>!s5&g028=S9zp+03?!sI+Np+03@!sI,9KS9{p+03A!s:,:VS9|p+03!&4b%2;eS9}g02<nS9~p+03C!s?&>=S:0g02?FS:1p+03D!sl,@SS:2p+03E!s:,AcS:3p+03F!s:,C1S:4p+03G!s:,D>S:5p+03H!s:,EJS:6p+03I!s:,FZS:7p+03J!s:$!tZ$GhS:8p+03K!s:,I:S:9p+03L!sb,JIS::p+03M!s:,KVS:;p+03N!sb,LdS:<p+03O!s:$!v#$N2S:=p+03P!sb,ODS:>p+03Q!s:,PUS:?p+03R!s:,QhS:@p+03S!s:,S6S:Ap+03T!s:,TAS:Bp+03U!s:,UNS:Cp+03V!s:%Fg02VZS:D!{3$zQ1{Q11O2S:Eg02W9S:Fp+03WO1O2g02XBS:GO3g02YOS:HQ!sL$Z0S:IQ!sO%XO1O3!uX%[9S:Jp+03Y!ul,\ES:Kp+03Z!tL&Q!tG&:g02]RS:Lp+03!~b%!%2N9!s%~!s%Z!|[$!s$~!s$4S:M!wJ$^!#G;%3\p!$#i$S:NfO!~D%Q:!z?$efN!~E%!s6'g02_nS:O!wB/Q!w=%\O!xg$PQ:M!$T9'2KQ:PO1S:QQ1SO3S:Rg02`US:SQ:D!sG$FQ:DO!#5d$F!$B5$:DQ:Dg02a:!sk+f!x\$Kf0!y5$!sZ$!$S|$g02aW!s1$2!#qz%7!s+$VS:TQ:PQ:Q!$S-%:QO2Q:MQ1S!s7&1SO2O<f0O4Q:RQ!uG/:E!zK&]!uG%UQ:G!uG0UO1S:V!s1$GO1O3S:WQ!uG@TQ:UQ:V!tY'VO2Q:G!sf'!s<&!st'2O<f5O4Q:W!$FF%!t]+^!t]%XO!$FK,:!#<e$5Z!sq%!s>,G!s>'!wh/`!sh%Y!sP0Y!sP0!sM%2S:Z!sK0ZO1!%115!s%%fQ5\Q6Y!%0o0;!%1$29O2Q!%0p$Q!%0h$!s]8:!s]38!s737O2Q6]!$aX$Q!%1Z0O3!$mH1!%1Z45O2f6!$mQ+f2Q6cO4f!sQ76!sQ26Q6!$'S$!$n&W!%2+GIO2S:[Q5pQ5j!%:KHj!%1B,9O2S:\!%:V+!%2NB!tvW!%<P$VO2S:]Q5pQ:[!tv'!$nt98O6!tYF!tB?:]Q7_!uZ'kO2S:^!tB'!s}`\!vY,20O2S:_!s}g!%4<$:^Q:_!%6#$!$ro+!s}e6f!wH'PO2!t,$g02b:!w`-RO2Q1>O3S:`!tE3!x^W!xS%!zK+S:a!zND7_Q!tJ+O7S:bO8!s$,!$tAKC!s+$Di2^4__x5!s4$^i2_4__x6!s4$_!s+$E!#4B9UQ1Gf!$mX$1Gf0f!%]R+GQ1Vf4O2f7O!$}+%!s0%Gf7f5!#JG&f9!~]$!s6,6!w9$!#[Z'!sl%!$Rw$f6!&R\%!$TJ'!s+A!%7D<^!s+$_!$uT$!#Le$!#Gw$cO1!tI&_!s5'!#Gm$!s0$!sI,b!s0&p+0!&:Y$c!#sx&2Sp+02Up+02Yp+038p+03>O!wE%@i2`5cstr!$s:$`i2a!s5$!$s=$ai2b!s5$!$s@$b!$VO$i2c9wf_h_len!s?%ci2d;wf_scratch!s;%dQ2s!#?C$1e!#J?$!#??'LQ2sQ9z!s6+K!#J<$!s6+J!sF${!s6+I!s6$|!s6+HQ9}Q9~!s6+GQ:0Q:1!s6+FQ2sQ:2!s6+E!s6$3!s6+D!s6$4!s6+C!s6$5!s6+B!s6$6!s6+A!s6$7!s6+@!t>$8!s6+?!s6$9!s6+>!sV$:!s6+=!s6$;!s6+<!sV$<!s6+;Q9}Q:=!s6+:!sV$>!s6+9!s6$?!s6+8!s6$@!s6+7!s6$A!s6+6!s6$B!s6+5!s6$C!s6+4!#A$1!s?$S:cO2Q:GO3ef3Q:H!sA$IQ:cO3ef2!tp$J!sh+1!s6$K!s6+0!#DC1!s?%2Q:MO3eOQi2e:!y6,!}u$ei2f8wf_nbits!s8$fi2g7wf_!s7+gi2h4wf_!sW%hi2i8!z6'!s8$ii2j7wf_live!s7$ji2k8wf_aren!%7C$ki2l6wf_rng!s6$li2m9wf_diges!&F^$mi2n>wf_out_writt!t+&ni2o<!s>&byte!tb%oi2p=wf_alloc_bas!tH%pi2q9wf_failed!s9$qi2r9wf_n!s;$!s9$ri2s!uj$_chk!s8$si2t:wf_last_rc!s:$ti2u=wf_saw_liberr!s=$ui2v!sv%ski!$XQ$vi2w;!s9$!sN-wi2x7!s;$o!t2%xi2y8wf_step!u;%yi2z9wf_budge!u|%zi2{;!sK&_ma!$}w${i2|8wf_ter!u^&|i2}:wf_repea!wm&}i2~:wf_cfg!wa+~i306!s:%pB0130i31<wf_frame_en!vA$31i329wf_op_off!s9$2i335wf_p!v&$33i34;wf_pro!t'+34i357!s;&!s7$5!'3pHf<f;f:!';b%!%xn$!&%|$0OPn1!$wg'P113513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12eQ5GQ!#\'$!#[x1!&G62!&`D-:dO2S:e!#\<$:f!#\<+9u!#^?%!%Qd$:g!#;J%[!#aw%!#N[%hQ!#d%-\!#^u'!sE&i!#a'2!s>&j!#_W2!s`2!#^8$:kQ1GQ:e!sb/O2S:lO2S:mO2S:nO2S:!sQ$pO2S:q!$dr$f!v%$qQ:qp+01bQ5GQ:fQ:pp+01^!s4$gQ:op!%sU$GQ:hQ:nQ5ZQ9t!#Kj'9u!#Ke/!$lDT!%5b9aQ82!#Az,!$l3J!s+$ES:r!%5m-f2Q83O2Q!$l46!#>2$S:s!#jV-^O1f]O2!ws&!s4$fT!%3]&!#<u$!v-$iQ:m!$/D$5GQ:jQ:lp!$r<+4!s$/!z+$!z2-!#bn$!yC%!y2%!xq%!x_%!x>%9r!x>1!s$1eQ9yeO4i362A9!}>$6i372A8!s2$7!#TI$n201!%%P'!s/&!vA$Zi382A7!sR$8!sRE92A6!sR$9!sRE:2A5!sR$:!sRE;2A4!sR$;!sRE<2A3!sR$<!sRE=2A2!sR$=!sRE>2A1!sR$>!sR=!&:='9:!$?h+?!#jH$5p!$:05Q9M!$A>%=!|y%!$o1,p!$:1o28p!$@5$Rf1p+02<f`f0ORQ!&;-N!uL/DO2S:tp+02:p+029!t1,p+026!sO,CO!'M7&B!s0'Q4zf6p+02AO!&;''p!$iz0p!$r?:p!v4T!$iC$=Q4{Q9:O1S:u!uv$Q!&;\K9W!%9w'9W!%9w/e!&;L/!s5,!&;?09WQ1pf6Q50f6!}Y$!&;4-f!$rS%A!&;1/:v!z5$!%'L$!}a$2!}s$!&:t,2A!&:t5:v!w|,6!w|6E!zJ%;!w~7Q:t!wo&C!wo/!x>$BO!&:v'p!$np5p!wth!wo%>Q!wg%=Q!&;TK9X!wg,X!wg0f!&;D/!s5,!&;709XQ1pf7Q50f7!wg01Q1_f!$vI%B!&;-52G!&;-7!w8/G!w8%=p+02<!wB2!sL,F!|3+E!wB/!wd$DO!&;0'p!$FN5!wLi!wB%@!wB&?Q!&;fK9\!wB,\!wB0i!&;V/!s5,!&;I09\Q1pf:Q50f:!wB04Q1_f:!wB%E!&;@E9]!tW,]!tW0j!&;0/!s5,!&:{09]Q1pf;Q50f;!tW05Q1_f;!tW%F!&:r32K!&:r>9a!tc,a!tc0l!&:b/fm!&:_&!&:U09bQ1pf>Q50f>!tc08Q1_f>!tc%I!&:B3fn!&:?&!&:509cQ1pf?Q50f?!su09Q1_f?!su%J!&9z12O!&9z-fp!&9w&!&9m52P!$,E&fBQ50fB!t30<Q1_fB!t3%M!&9d+!&9Z09eQ1pfCQ50fC!sd0=Q1_f!'/3$2N!&9G/2S!&9G%!&9=52T!t`+FQ50fF!sz0@Q1_fF!sz%Q!&943!}}/U!}}%K!v?$!w;$p+02Hp!$?[$!sL'T!}}+S!}}/Gp+02RO!&93-2Ap+02@p+02?p+02!$li$p!#3'5p!#<G0p!#?1:p+020!}}%N!}}&MQ!&9B<2Wf0!#qH%;Q5?Q5@Q!&8~:9!%N?+9!%N?/S:wfw!uE%VQ!&8+$Q5PQ5Q!s8%:w!&6M&Q5RQ1Y!sR/O5!&%c;9i!%jY$:x!s4&23O2S:y!tC+zfx!&60&2W!%it$:!%kj$!&%S%2RO!&%S-:|fdf;f7!%9-/TO2S:}!#pR/!'8-$5|Q!&-J%2Y!%~$=:{!%~$$:xO2Q1GQ:yQ:{O2S:~!%~$7:{Q!%~$$:|O1O1S;0!sb'!sW-6AQ:zQ:{Q;0!&,60:{Q:|O!&,6A2!&EE$S;!&4v%;!wx$;!&4?$S;!%T$&S;4fy!&,3&2X!%n7$;5!v^0T!v^0;6fd!&,322UO2S;7!v^/;7!v^$6LQ!&%`%2Z!v^>;5!v^%;!~d$GQ;3Q;5O2S;8!v^8;5!v^&;6!v^%9!sb'!sW-6AQ;4Q;5Q;9!&%`0;5Q;6O4Q!&%[:9j!vQ&:!s4&!vQ%;!vQ+<fz!%t}&2W!#36$Vfd!&%K02VO2S;=!v10=O1S;>O2Q6oQ!%x$,9l!t0&?!sz&!#x2$!#T_$!&H^$2[Q!$3G-X!$@o$_!sG,!%9<$n!%wyB2WO1Q!tQ$;:!w0&;!s@,O2!%wy&;@eQ;@!vb%<!sa1!%wy4!uz+O4Q!%wt79k!#39+k!%wg&;A!sP5!y=$!%wg,2Z!%wg>2Z!%wg,2Z!%wg3;Bp+02Tf{fFfdQ!%w_';A!x5&CQ;Bf{!%w\&!%a+/9l!xq&D!%vF+;?O2!%bM9[!|F&Ef!%vt02[!%wW$;F!sa?nO2S;G!sa67O2S;!%ru$!%wW82YO2S;I!y{0I!yS$75Q9m!$:V%!#Yi$mO2Q!%w:32!&Mn%2!%w:3Q78Q79Q7;Q7<Q!%u\&2`!sU,Q!%uF02!&J`%;JQ!%pA$2HQ7BQ;J!t&&Q1t!s3,!%pA-!s;&Q!%u+62!&G`%;K!%r:$;L!vB$Q;L!u$0Q7GQ!sI&Q!%tt62!&;r%;!&7B%;!$c-%;N!%p#3!sI&!%to42!&5K%;O!$>L+!s]'MQ!s<'!%tj4!&$R%;P!sG%;P!%o{1!s?&S;QeQ;Q!%te'2d!u-$O!%te%!%tO1e!sH$O2S;RQ!%tO-;R!%tO,!s3+!w40!s;%Q!%tD7f!t&$O2S;!%tu$S;T!w6&T!%tD3!sI&Q!%t97g!st$O2S;!%u5%;V!w8&V!w85U!%t9:h!sq$O2S;W!%t96!s<'!%t94i!sd$O2S;!%u=%;X!w<3!%uy%;YeQ;YQ7bQ!%n<9m!%n<7m!%n<@m!%n<7m!%n<:m!%n<B!&#1%;Z!%n<4;Z!%n<43?3H12pB213?!s}$G!s+$!%aI$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Ri3@!%m/%7!sy$@i3A!s7&8!s7$Ai3B!s7&9!s7$B!s_$!%mQ%pB!%mL%!%lJ5;DQ;?!#8'4;EQ;F!s=6GQ;HO!%mGK2!&]0$S;[!#9s';[!%mG?Q7iQ;CQ;B!%mB/!#9<&FO3Q!%m=&2Uf|fGfd!%m:/2U!%m:2;[Q1pfNQ50fN!#K0/HQ1_f!&jP$2YO!%\F,^!#K35]!#K3$Sp+02Rp+02Qp+02Pp!$Xe$!sL'\O!#K3&[O!#K3,Op+02ZO!%m3-!#Ks-p+02Fp+0!$I|$Dp+02Cp+02!#K[U!#K3$V!#K3%UQ!%m3=9oQ1pfPQ50fP!v60KQ1_f!&iV$2\O4Q7nQ!%i|&9:Q:u!$<'%99O!%i|0!%18$!s1$:u!%i|%!zC$!%iw&!sd$O3Q!%ir$9:Q!%ir,2c!w;6bO2S;\p+02Xp+02W!uR$p!$&s&T!sO,aO2S;!%fb&`O2S;^!wD,Tp+02_O!%iw-!#m4$!z_$Lp!#PR:p!w]T!wD%[!#H8%Q!%iw>!%V%1!$O]%_f^O2S;_!wC%^Q2MQ;_!#Ig$`O!%iu/!vN/!vA?;]Q;^Q!%ii,!uq~02[Q9!zK$!ur:!%id+!uM$!uw$!%ib%;KQ1p!u|&`f_O2S;a!%il0!%TR+;`O3S;bQ7yQ;_p+02^!%i`/;JQ1pQ;_Q;b!{<$!%V_'`!vu%_f_O3Q1{Q!%iL32a!sH%`f`!%iD@2!$2O$2bfb!%i<7f!#X0&!uH&dfcO2Q!%i62h!{Y6!%yS$2]p+02!xE$[!vn$p!$\4$!sL'fO2Q2[Q!%hw,!#4H8p!x^c!xE%`!xE&_Q!%hw2!%hq,P!%hq:f!vJ%efeO3Q!%hZ5i!vK2gffO2Q!%hG$Q!%hB'!%z9$2gfg!#HJ/gO2S;c!#HJ/!+-y$:rQ!#xh0jO1fi!#xh'!s4$f`!#xh0!%f0C!tS,O3S;dO3S;e!#B{%e!%`W/fg!zm-!sN$!$fa%;f!sq,O!#dl+!tA=i!tA%hfhO3S;!tF$h!tA&h!tA1h!tA-!sN$i!tA&i!sq,O!#a|/m!z?6l!z?%bp+02ap+02`p+02!|u%!sL,kO2Q2=Q!%eT,!#4-8p!zXc!z?%e!z?&dQ!%eTP!%u0$2jfj!#QB$j!vX&j!vX1k!%eD5!%u7$2kfk!sa%!$e-%;k!sF,!sh$!%cK1m!s]%lflO3Q8@f1Q!%dG%!%cv4!%uh$2mfmO!%cn+fnQ!%cY3!'}V%pB!%cY%!%cJ-fmQ!%c43!+#~%!%H@$g02b]Q8IQ47Q1D!'gi22HO2O3S;lO2S;mO2S;nQ!%H^2g02cfS;oQ1Eg02dMS;pf;!#PR&2S;q!#:x0f:!~b'!%<z&!sa$Q;pf0!s\+Q!s\+[!%I6%!sQ2:!t/-rO2Q91g02dmS;sf:g02f@S;tf:!~i0nO2S;u!~i0!'z[%!&dJ?!$-\P!$H\H!$J8$!yz$!$P%3:b!$/6BS;v!u&$!{>&!#W:+!%mA/1Vf1O2S;w!&>+$!$G61!sm$xf0f<f3O2!#5;/2!%L{,!w<1Q91!wh-rO3e!sM<;m!sM6;n!s5&41Q1E!yQ%gGS;yg02goS;zg02h[S;{Q8IO1g02iCS;|Q1D!s~$lO3S;}!||%~g02inQ8IQ;l!t}-;~Q;r!%Nz133!#4q132O2S<0p!#Qs'p!#S\'p!#VA$!sO'1O2S<1!#De%pO2S<2Q8y!'z&$p+02^p!#<y:p!#5G]!#5%$k!#5%%j!%O{@6!%Or3B!s+4!s>+dO1O1S<3!s,%4O!$b^-<5O!$bq2<6!%Ot%<6!~d$<7g02k7S<8Q;z!']v5!si$!']v+!sA0!%y_$3S<9Q;lO4S<:!%lCX2MO!%lC12]O2S<;!s;2dO2S<<!sf6U!%d`&<=!sV/hO2S<>!tD<!%ik'<?Q8r!sG6Q!sG+@O4S<AO4Q9D!uAB!%ls&S<B!%Kb%<2O!%j+52S!sO+C!u&/fO2S<D!t,<!%oe&S<EQ!%iz62O!sG+F!$:%%!%l5H2!%iP'<G!u/'1!u/8T!sO+H!u//gO2S<I!t,<!%iK'<JQ!%pL62P!sG+KO4S<L!%Oi'<0O2S<M!u5B!%lj'<N!s^&;q!u58R!sO+O!u5/eO2S<P!t,<V!s\+Q!s;,^O2S<!uB7N!sT+S!$>P&p!~]$!#6R$!%YL-!%]z+O2S<Tp!~|4!%kr1<7O2S<UO!%XI1:O2Q<U!%XI2<7!%XI@!}g$O4O2S<VO!%XI,!s^$<V!%krV<SQ<R!}n%<PQ<QO4S<W!v8,iO2S<X!sR'NQ3<Q<OO4S<Y!|k5!zG+2fO2Q!z+$<IQ<LO4S<ZO4S<[!{BB!#3G%S<\Q<MQ!~z$<>Q<AO4S<]!t&&!#8f'3O2O2S<^!tQ1BQ3|Q<CO4S<_Q!}N+<E!uH,_O2S<`Q<FO4S<a!x[,lQ!x<%k!%VH:!#;v&Q;yQ;zQ;{Q8yO1Q!#;T$Q;q!%Vc$!#CU%kcQ;pg02ljS<bQ15!+,?$<cQ2yQ<cQ1~Q2~!s/%!#78$!+hu%21O1S<!{B$fO1S<gQ!%eO@w!#8t&hO1S<!ws$j!%eJ1<j!#[I%!#>`&<!wd$j!#>P+<g!s5&!#>P,mRQ1EQ<cQ35Q<dQ1s!+,^'5O3S<kg02n:Q<dO1!#>6'<kQ<j!#>624!wH'!xj-<]Q!w}6!xL,!#E7+<!#@x%S<lO2S<mO2!xJ$Q<DQ!x%%S<n!x+?!%f=66!s/:!$yd'S<o!#<t4p!#<t&p!wv%qg02oA!%el,BQ1C!sQ%r!#<`,!#J4$3Q<dO2S<s!#<];<WQ!|t0;!x$'S<t!}#$!||%<Z!#8n$!ul,!y&6!$R~'SO1S<uO1S<vO1S<w!#4g-x!{Q7!#4g0qO2S<y!#4g1<TO2Q<y!#4g3q!#4gAs!#4g'z!#4g/qO1Q<z!#4gWFQ<!'c$%<DQ<EO4S<{!~E,!vZ$|Q<_!#4V5\!#4V&eO2!#3m1}!#<oC!#6+%S<~Q<^Q<QO4Q<XQ<YO4S=0!#4S24!z|$=1!tN1G!{T9=!{T'=!s'$3!#6C,!s_&J!uV,`O2S=4Q<KO4S=5!{r$=6!y+%mQ!xM%lQ!+_w1!#4x&!}`$!#4]/omS=7Q<mQ2fO2S=8Q!#Pn4313S=9Q1tQ=2!z/7!s%~!s%H<h!}l3!s$uS=:O2fr!wk%;!#gS11tQ<l!$nM%!#Sb0=9f0!'y:&e!#NQ%!se+[!#T@%q!s\5!w3'TO!&YA$!s\0!#T@-!sQ%<lQ!tn$q!tn%<!#lX'!xC%=Q;sfqQ;tfq!%$d/0O2S=>!#TA-=>O1O2Q;vQ;xf0fsfj!#QT7!t'%<mO2S=?g031PS=@Q<l!#8b,!tm+=?Q==!u9%<O3S=AeQ=A!#9w&=8!s<$eQ40g032aS=B!zJ&3S=Cg033MS=D!z]'!t'+=CQ=<!#9g25!#316{Q<!%os&<BQ<tQ<C!#6Q'}O4S=EQ2CQ!|NA!&<-<!&<:1!sA5BQ!'yz$S=F!yh5G!s95!#[?$EQ=!#[?$=Ig034US=JQ=B!#O>5!si$!#OY8!t?$!sA,!&=9'8MO2O3O4S=K!#:2/!v#%!s2&0Q!#4g:=;!#4J,!#4+$!vY'!#GX4!#9o/=L!#4H6!#9o/=IO2S=M!#9o2xO2Q=M!#9o2=I!#9o@!uV$O4O2S=N!#9o-!s^$=N!#9oWKQ=4!#9o%IQ<JO4S=O!#7?+kO2S=P!vP,<t!vH$!#9}5~!#8U-fs!|+$!#9F0QO4S=R!#:/B!#;L$S=SQ=1Q<EO4!{T03a!#G6$=TO4S=U!#:@25!#33$V!ti1\Q3|Q<=O4S=WQ!#TA'<?!u],aO2S=XQ<@O4S=Y!xp,nQ!xQ%mQ2Cfa!#Gm60Q=BQ=3Q2eO3Q=;!#9~-35AQ<jQ<bQ35Q!+6D%H!#C30!s%%[!|;,!,6m$=[O1S=\Q!+6p$=\!|G%]O2S=^O2S=_Q!#Go7!t$4!su%!}C/`O2S=a!#G{1=a!#G{1!#=[$!&0D'<jO2Q=^!#8:&a!#H;+=_!s5&!#Jm-32Q;{Q<jO1!+3\&EQ=!%72%S=bg036JQ<jQ=]!#5U-bQ=a!#5U26!wq&!yL/=UQ!xN6!#?h,!#95$!#?n'>!#?n'cQ=:O2S=dfsO2S=eO2S=f!#Aj,!xg%S=g!xj?!#^mB!s;/!#=i-!s>1=[!w[/!#>&3S=i!s95j!#6F&j!x}%kg037S!#5b%!#Hv-!sc$!#5}+!sA0!#rb$3!wV$S=l!#I9;=OQ!~U/!#6#%!|5$m!~`-=Q!#E8$!vR,!#I95BQ<vO1S=n!uD+2S=o!|e7!#680kO2S=p!#681=LO2Q=p!#683k!#68Al!#68'q!#68/kO1Q=q!#68W@Q=X!#68%>Q<?O4S=r!#3Y+lO2S=sQ=W!#6&4=S!#6&/t!#6&$!#5A%!#50$t!#I0C!#7\%S=uQ=VQ<JO4!wx1M!wm$S=v!&-L336!{v%!+KR0!#7g0!|T3?!|T&!#Br$tO2S=xO2S=y!#84,!sn&N!uz,bO2S=z!#OY%O4S={!y=%oQ!xn%nQ2Cfb!#6U5!~l$!#6J/8?Q=f!z@&|Q!#5U37AQ=xQ!#55$}O2S=~!#FN1=e!#Eh27Af0!sX$O2Q!sU+!#E`07AQ=e!sJ&S>0!#EY'=fO2S>1Q;sQ=eg039FS>2Q=dfsg03:MS>3Q=cQ=!#s3/3!sj$4O1S>5!#Es+>4!{u$>6!'4<4!%E%$!'X_C!%AKEk!uw$:O2S>7!%=:&>8!saA>7Q5p!%=:-!#sG:Q1!%#2&!t0%9Q1GQ=:!#r|%f!%8/$@S>:!#H<%3Q;tfsQ>5Q>6!#Hc'ufl!#Hc34!#s;37AQ>1!wy'>0!#s32!sE%!wh&!,Gp$!sM1=|!s5%g03;XS>;!#Op$<BS><!ys&4S>=g03<n!z''!tP+>=Q>0!#:>27!}Q6=rQ=s!{r'\Q=mQ<=!#6,'!~5&!{nA!#HjB!#9Y:!#I&1BQ4]O1S>!&B2,S>!+@Z3S>@!s95A!#9a%>!&AM$>Bg03>5Q><!#9I5!sf$!#H~8!t<$!#:#8>!&C0%O4S>C!#9|<!vj1!#9|%~!#=J%!vr;!#I'4!#9q/>D!#4%6!#9q/>BO2S>E!#9q2oO2Q>E!#9q2>B!#9q@>!&C$'>F!#9q-!s^$>F!#9qWOQ=z!#9q%XQ<NO4S>G!#6u+mO2S>H!#7~,|!#j%$>I!#:&5!&A?&2jO2!#9='=vO4S>J!#9{D!#;G$S>KQ=w!#;J$>L!wz1V!#HH$>M!#9~4!&ju$>N!t_1S!#9~>@!#9~/uO2S>O!#<,/!tG&B!v+,cO2S>P!#S'%S>!v#$R!yB$30Q!x{%oQ2Cfc!#9~5>;Q1>Q><Q=y!~}$Q=~!#:4/>aQ=~!$-f/!z5&ZO1S>SO1S>T!{[&>T!|Z%UO2S>VO2S>WQ!#:e3!$-q%3?jS>Xg03@JS>Y!~k$tQ7AQ>O!#;%$>Z!#6k%[O2!t#%!vg$\!#Zb4=}!#Zb7!vn%>XQ!t+$f0!sm-Q!sm+!$/N6!sY'!t&&=:!sY%!tQ+]!#;j+~O2S>^Q=@Q=}!#Y;3!st2>^O2S>_!tS-]!$+98>XQ>_Q>V!sM6>W!s5&!#KR,g03A0S>`Q;{Q=~O1Q!$+&'>UO3S>!+L?$>bg03A\Q=~Q>U!#8B-bQ>]!#8B28!{p6>GQ!|~0!z~->ZO2S>c!#A]%!}6%>JO4S>dQ2CQ!zHA!#K3B!#K97B!s83>S!#8&-e!s3/f!s/'gO!#8S3h!#8S&h!zw%iQ<8Q>`!#7s&e!#7s,g!#86<!'@,$3S>jQ>UO4S>k!#8</!u|%!vj0L!#8B5>\!#8B+>NQ>Q!#TO%3!#sN7!#K:$uO1S>lO1S>!&gw->n!~O7!#8L0iO2S>!&gw2>DO2Q>!&gw3>i!#8LAk!#8L'!&gw/!s^$>!&gwW<CQ>P!#8L%|Q<BO4S>q!#5F+nO2S>r!#6L87A!#6O2A!#6O/vO2S>s!#3k%tO2S>u!#6Z%!#904>!+xG%Q2iO2Q<?O4Q=sQ>MO4S>vO4S>w!#93B!#:a$S>xQ>N!#:d%yQ>HQ>I!#8z48!#3f$z!sk0=!&Tt/Q>!#\d%!#Lz2<<!#Qi%S>{!yO'1Q!xx$30Q!,H^1!#{g6!#3G$>cO1Q!#39$Q>\!#8V/BeS>|Q>cQ47Q15Q20O1S>}Q2yQ>}Q!#8Q$!s/$!{q%~O2S?0O2S?1Q!#8Q3>XQ1tQ>t!#80$?!#6[$S?3O2S?4!#8/4>Z!#8/7>Xf0!#6L%Q!s]+!#7w0>XQ>[!sJ&S?5!#7_'>cO2S?6Q=@Q>Z!#7_3>XQ?6!t$+5!#7L2!sE%?0!sE4?1!s5&40Q>`Q>cQ;|Q>}!sZ$~O3S?7O3S?8g03CmS?9Q>cQ>~!#72,?8Q?5!#7229!zI'!z%4!y_%!xp&!#780!#9q1?!#:_-!#7M+>zQ>{O4S?:!yF?!#Hy<!#7A0!#6g'?;!#6g3?<!#6g%?<!y5$?=g03E7S?>!#6l,!#6Q,!si$2O3Q>jQ>~O4S??!#Gg;>qQ!~i5?4!~20>v!#Cm$!u`,!#6Q2BQ!#6A/?@!|G7!#6A/?=O2S?A!#6A2nO2Q?A!#6A2?=!#6A@!uV$O4O2S?B!#6A-!s^$?B!#6AWHQ<!,1[%=PQ<GO4S?C!#6A+oO2S?D!#3k,|Q<J!#5Z7x!yq/fw!yX%NO4!z<1B!yl&S?E!#GyC!#8%%S?FQ>zQ<BO4Q!#7t:!#Bq4!#8-4B!#8-/wO2S?GQ=`!s7&S?H!{d+S?IO2S?J!y3,!#7%19!sL%K!ux1K!ta0?G!uy%!#8\%!uy&\Q<P!#=U%O4S?L!z#%2Q!y`%1Q2Cfe!#j{8>`Q>uQ?7O3Q?4!#6q/EcS?MQ?4Q47Q!#6i'1HQ1JO1S?N!#6q%?N!|b%OO2S?PO2S?!'Q6$!#HD0pQ>XQ?H!#6i%R!s\$S?SO2S?T!#6q1?3!#Gr3pf0!t6%2Q!sU+!#Gb1pQ?3!sJ&S?U!#6i'?!{;$VQ;sQ?3g03FkQ?2Q>TQ>3!#8P$!#\//5O2S?WO1S?X!#\/+?W!}J%YQ!#YX,?XQ?Y!#\@D!%r2EkQ11!y6%!%y_&!#[L:!t_$>T!#[9+!t\&!#Ze4;pQ?V!vP+U!#I_3!sE%P!sE4?Q!s5&40Q;zQ?4!#99+?OO3S?ZO3S?[g03H5S?\Q?4Q?O!#99-[Q?U!#992:!}<6?CQ!~\0!{F/RO2S?]!#?L%!~o%!~3'!{>A!#8yJ1B!s>=!-,V'S?^!#9>4_!s95`!#9Q&!+v6$?aQ?>!$M@+!#9L/_!#I:;!t:$2O3Q?OO4S?b!#9d;!vV8?T!vKB!#9d2!#9g$lO1S?c!uB+2S?d!#326!#9l0aO2S?e!#9l1?@O2Q?e!#9l3a!#9lA!+v]'?f!#9l/aO1Q?f!#9lW=Q<!#I/%=sQ<\O4S?!'5i+30O2S?h!#6V,|Q<?!#9l6?F!#9l/!%'@$!#8x4[!#7n%S?i!$7nD!#;T$S?jQ?KQ<GO4!{i<!#9lFC!#vs&?k!#9^%lfxO2S?m!#9r-n!#9r,oO2S?p!yA,!#9r1:!sL%q!u-0!#<l0Q?mO2S?r!#<p6<D!#<p%O4S?s!z8%3Q!yi%2Q2Cff!#9u8;zQ?]Q?ZO3Q?T!#9u+Q=7Q?TQ?JO2S?tQ!#9G3!v+&!#9M$n!uZ$!#9J%u!uq&vQ1tQ?o!s4&wO2S?!v>$y!#IX4?S!$6EB?p!#F:%!se+[!se-I!se:!sC$u!$6N-!se-!$6N4?S!t{$!sy&!#[?$O2S?z!#:l+!v,${Q=@Q?IO1!$5j'?TO2S?|!s>$S!$5e6?|Q?{!tP%zO3S?}eQ?}!#8D't!s<$e!$&I%!w=%3S?~Q=D!wK'!#81+~Q?z!#812!#4Y7gQ!|y0!y]/uO2S@0!#@T%!#4d%!|P&!yRA!#l#TB!s%-!s5$22!#7c'@1!#7v3@2!s95!#k6$EQ@!+UG$@4Q!$5p-!#7n-!sd$!#818!t:$!sA-!#Z{&<e!#kk%@5!#8D<!vi7?y!v^B!#8D2BQ!#8</@6!}Q7!#8</@4O2S@7!#8<2dO2Q@7!#8<2@4!#8<@!uV$O!sx$8!#8<-!s^$@8!#8<WQQ<D!#8<$>HQ<~O4S@9!#8<+!u\$:!#4x,|Q<N!#8<7j!vr&2nO2!#7A5G!#61%S@;!#85D!#J{%@<Q?qQ<\O4!{m<!#85FD!#J{/yO2S@=!#8/,@>!#8/+@?O!#J7&O4S@@!#8/2;!sL%!,X70!#;/0Q@=O2S@B!#;36<I!$Lc$@!#lT$@D!y~%4Q!y_%3Q2Cfg!#828=BQ@0Q?pO3Q?y!#K%/I?Q?r!{1$S@EQ!#ks;JGS@FQ@=!#8E/@>!#8E+!#67'@?!#67%S@G!s,%HO2S@I!#K&2m!#kv8@F!#8A'!v/&GO2S@JO!#Wb&!sp+!#8N&?x!sp;Q@=!#8D$!s]1!#l`4@FQ?mQ?!&Ze%S@K!#8>+!v7$LQ;sQ?xQ>2Q?vQ?wQ>3Q?u!#L&27O2S@MO1S@N!#L&+@M!~J%O!#L&'S@PO3!sh$oQ=:Q@PO3!#J_%!tA&rO2S@Q!tA$m!tA$lfx!sV$k!sV'Q;tfxQ@NQ@O!$#E'zfq!$#EE!v9,QQ@L!v:'KO3S@ReQ@R!#:0&@E!s<$!#n#2JdS@SQ;{Q?rO1!s-$y!&JM$S@Tg03KP!yc'!tE+@TQ@K!#:L2<!}p6@9Q!#31/!{z$@J!#@x%!#39$@;O4S@UQ2CQ!{dA!#mk<!#K[1B!#H`,!s>5!sb/!'Bj'S@V!#::-WO!#:M3!,Dm3S@Y!#:`&Y!#:`$Zg03LXQ@!$::&!$#9-!sf$!$#T8!t<$!#:}9!+{5$3O4S@[!#:g/!vO%!s2&@Q!#4-:@I!#3{,!#3j$!w%'!#:g2!vQ4!->p$O1S@\O1S@]O1S@!#N|+2S@_!#4P6!#;10ZO2S@`!#;11@6O2Q@`!#;13Z!#;1A[!#;1'a!#;1/ZO1Q@a!#;1WEQ<I!#;1%rQ=S!$nY,32O2S@b!#7w8!#6/-!#9W7E!#9W/zO2S@c!#9W-d!#6c5!#:W1@d!#9{,e!#6~'fO!#MK&!#<`4@<!#<`&mO2!#;l5S!#:e%O4S@g!#<`B!#>A$S@hQ@AQ<~O4!~%6!#7t%e!tb%!~1$S@i!#;i2<!u0%j!za1jQ3|!#>T4<>!$NJ$@k!zj,5Q!z%%4Q!-3R1!#oY6!#4y$@B!#4y$@J!&XH%@I!#Lt,?MQ@I!#_f22PO1S@l!#_f%@l!~2%mO2S@nO2S@oQ!#_f6!w~+@FQ@cQ!we%S@p!xV&q!so$S@rO2S@s!#M:4@H!$$u8pf0!tQ%2Q!s]+!#`%3!sf%!yU$!sR%S@t!#;''@IO2S@uQ=@Q@H!$$U4pQ@u!t0+t!#]a5@uQ@n!sE4@o!s5&!#Pr$@I!#]a+@mO3S@vO3S@wQ?\Q@IQ@m!#9'-wQ@t!#9'2=!zx'!zM-@iQ!yB6!z-/pO2S@x!#E',!yDE!#]\B!#8s4!s>4!-M_$!#5h$y!#8\4z!s95{!#8o&{!yc%|!#]\/!#8R/z!#8m<y!sA%S@}Q@mO4S@~!#8X0!vYI@s!vN<!#8X2BQ!#86/A0!}37!#860|O2SA1!#862_O2QA1!#863|!#86A~!#86&A2!#86/|O1QA2!#86WJQ<>!#86$?DQ=u!#86-3O2SA3!z$9!#86CF!#86/{O2SA4!#86,A5!#86DA5!#86+A6!#86&A!%96$<G!#867h!tt/f!#W%$!#7I4?!#79%O4SA8!#8=B!#;M$SA9Q@j!#;P$!#;C:A6!#9y,SA:!#8=2=!u7%!wZ1@<Q3|!#:14<X!$<'$A<!zO,6Q!z0%5Q2Cfi!#]v;@xQ@vO3Q@s!#8$,>|Q@sQ@nO2SA=Q!$[s4t!#7W/A4Q!w-&!wt%>Q<iO2SA?O2SA@!#7T5!'$6%AAQ!$$E6!#6M%!s`+!#]c,@qQ1QQ1RQ@FQ1S!sP&!#8F-7v!s^/!#87-!sd%<i!vt%BO2Q>XQAA!sj$g03MDQ@qQ@l!#K|/9O2SACO1SAD!#K|+AC!~,%EQ!+h#&3!'d?$SA!{,%!sQ&AF!%o`63?!%o`<5!|1?G!|10|O2SA!#wo-AH!#bE,A!#`/$!tW'I!s1+!sQ%J!tb,!t?>I!#fB&AK!tB%~O2SAL!tB/M!}M2SAN!uJ5!t$5H!uA0}O2SA!$@#%AP!u/0PO2Q!t|/!sq5J!sq/p!,{l%AQ!ts/R!ta5!uH&!t5'K!t52!t++K!t+/SASO!%tY=5!#4?2!t~8L!t~3BO2!t{,!#4p,T!tp0T!tp8!t9AN!t93DO2SAU!v9/V!t?+!s7&W!zQ6!~D'!t,2M!t,3CO2SAX!#8:5AX!tB/Y!#7qEY!tf1!s$%SAZ!v20Z!v28!tw5O!tw3EO2SA[!tw7[!tw/\!twF\!tw9]!si&^!vm3=!#63,U!tP0AV!t=3AW!su'_!s7%!+lr'=:!'7{$A`O1SAa!s<&A]!%w:%=:Q7BQ!tS&O2QA^O!%w2/!s@&Q>9!%VG+!v^>P!v^3FO2SAb!v^7b!v^/c!v^Fc!v^9d!si&!%\X%A!#Nu&!u:'GQ!sI&Q1W!v+&2SAf!$\9%=:!uE?Q!uE3GO2SAg!uE7g!uE/h!uEFh!uE9i!si&!'@[%Aj!%z'3!sI&QA`!x;&7B!u7<R!u73HO2SAk!u77k!u7/l!u7Fl!u79m!sW&!%{N/!s<'!u&+!w;>S!u&3IO2SAn!u&7n!u&/o!u&Fo!u&9!#PI%AqQApO!%|t0!sB+reQAr!}L,;pfT!#;;'s!uT&!|m'!sI+U!sI+t!}#1!$BQ$!ts%!s3&SAu!}22!s>%!}29;pfV!t'+v!sg&w!{j&w!t+&!{j-!sI%Q!{_8;pfW!sr+x!sr&y!z?&y!z?5x!x;2!z?+;pfX!so+z!wL&!xw1z!sb2!tS/Y!sb+{!sL&{!wT3!s?%SA|eQA|!wT$!#?{<Z!y_3PO!#<-,!#6A3!x'+!sx=[!sx3Q!sx9SA}!x]1!$Wd'1t!s3,!xZ0!s;%!xZ4!tZ=\!tZ3R!tZ;~!vR%B!%^g$QB0!tN&!y4-!sI%!y44!tL=]!tL3S!tL:B!$l|%B!ut$GQB2!yf4!sI&!yf1!tI=^!tI3T!tI;3!s8%!z@1!s<'!z@0!t<=_!t<3UO2SB!#Q#-B!#Q#,SB!#P\$SB7QB6!z{2!sB+8eQB8Q7=!t=6`!t=3V!uS0!zc+!s`5a!s`3W!s`&SB9!zK0B9!sI$!zK%!s3+!zK/!s;&!zK3!tB5b!tB3X!tB+:!ub&;!z3&;!t6&!z3,!sI&!z33!t45c!t43Y!t4+<!t4&=!ys&=!ys5!sI%!ys0!t15d!t13Z!t1+>!sf%!y[2>!s|2!u/8e!s|3[!s|+!#x'$QB?!y:3!s?%SB@eQB@!#9e+!#I5@f!t73\O!#JH6!u&&!#:D0!t$Ag!t$3]O2SBA!{e/B!t-+SBC!z$1C!tN'1t!s3'SBD!z'2!s>%!#;+8!tkAh!tk3^O2SBE!tk/F!tk-G!s:&H!zQ&!#fF$!zQ0!sI%!#;l8!tZAi!tZ3_!wI/SBI!tW-J!s:&K!zt&K!zt5!sI%!#<Q5!tTAj!tT3`!xw8SBL!t-%!{<2L!tD2!urJk!tD3a!tD:M!t-%BM!{\3!s?%SBNeQBN!&HY'3c!&HY;3!&F%%BO!&HY/B!#O#'1t!s3,!z,0!&FD&!&HY53!&FG%B!&F-%BQ!y@&!#I~&!y@-!&Fj%!&HY63!,KG%B!#HL$SB!+%,%BS!xV5!sI%!&HY43!,+9%B!#E;$!wo3T!s]2!tI+!,EM%B!+%`%BU!w03!s?%SBVeQBV!'$-^!s=:>8!'B}B:aQ7aO7O8!'Dm`!'DL$LO2!'Ei8:a!'B|O!'BT,!#47$;w!%xh$!vZ$1GQ1L!,7a$GQ1Vf!#_t1!'%m4f!'f`$!|2'!#LS4s!|A3iO2SBW!sM'!#?v,BW!#3M-X!#LSDBX!#LS6!sf&Y!t?'3jQBYfSp+03DO!,4}$@!#U6Dr!u,3hO2SBZ!u,7Z!u,/[!u,F[!u,<O2ei3C3H36pB213Ci3D3H!,7&$3Di3E3H!,7H$3Ei3F3H!,7f$3Fi3G3H3!&JC$Gi3H3H31!s3$Hi3I3H30!s3$Ii3J3H2!&IM$Ji3K3H2!&Ik$Ki3L3H2!&J1$Li3M3H2!tP%Mi3N3H2!tP%Ni3O3H2!tP%Oi3P3H2!tP%Pi3Q3H2!tP%Qi3R3H2!tP%Ri3S3H2!tP%Si3T3H1!tP%Ti3U3H1!tP%Ui3V3H1!tP%Vi3W3H1!tP%Wi3X3H1!tP%Xi3Y3H1!tP%Yi3Z3H1!tP%Z!s+$!&M8^R!s+$Zi3[!&Ln%!tN%[!s+$@!s+$A!s+$Bi3\!sI%4!uM%\i3]!s7&!uk%]i3^!s7&!v1%^i3_!s7&!t}%_!t;$AQADQAE!%9\~kQ11!#~e$B\!'W=GB\!s^,1S!&-7-!%9aC@l!#9<$@l!s`%!$]K4!$9h&@sO2SB]Q=@Q@r!$ot6B]!#oW'B!$ot5B]!#~~&!sE/A=!s5&!$ci$@sQ@vO3SB^Q?9!s4$!#~p-B^QAB!#~p2!%Q<&!#u$-A:Q!#su5!#ta,;pQA>!$%[&B_!$/C,!#t#D!#~xWBQ!#~a5B`!s95a!#~a%BaO2O3SBbQ!$oe-!#~F-!sd$2O3Q!#~F&Bc!#~F/!v/JA@!ut<!#~F2!u>%]O1SBd!u&+2SBe!#wD6!#~N/BbO2SBf!#~N1A0O2QBf!#~N2Bb!#~N@!u^$O4O2SBg!#~N-!s^$Bg!#~NW?Q<!%KI%?hQ>K!#~N-!t7$h!y^9!#9Q$!#tT'!#9-3A!$ml,B!#dI$O2SBj!{n$<\!#}b6A9!#}b/|!#9_$!#|n3^!#|^%O4SBk!#}bB!$$y$SBlQA;!$$|$!$$o:Bi!ti%G!t$%m!#}b2>O2SBnO2SBo!ye1hQ3|!$#Y4<!$O2$SBp!yn,7Q!yG%6Q2Cfj!$oT;B_!#}e$A@!-TA$3NOf{fFfrf=O4!#E0%A?!#E3$f{Q7AQ87fF!u4$1x!$/a$!#3%&!ts'!vG/BmQ!u96!v$-!#~Y2GQ!w}&!xY$!#|m%Bq!$&G,!u['SBr!u^=!#3D9!#3G1!#3D-!#3h0!&8%&SBs!#3C2!s$3SBt!#3S&t!#3S$ug03OnSBvg03PZSBw!#3]%!-nm-!s~$2O3Q<9Q!%_R%eQ!-np%e!sm%xO4SBy!#3s%!uc'!#332BQ!#3'0z!v&'g03QFSB{fjg03RJSB|!&ai'3>!&q~$B}Q2K!,y%%SB~O1g03SISC0QBqO1O3SC!'9@,SC2!#3r0uO2SC3!#3r1BeO2QC3!#3r3u!#3rAy!#3r&C4!#3r/uO1QC4O3dg03TISC5Q1Y!tb'fj!+a%%Bn!-l}+BxO3O3SC6Q6<g03U[SC7Q6<!#<L%Bq!yr$C1Q1AQ3tQ1zg03VXSC8Q1AO2SC9Q1|Q!s4$g03WASC:!~P=!s+$<NQ<|!#5%$@:Q>x!#5%-5O2SC;!{^9!#GT1!$$W%SC<!#GLDC<!#5D+C=!#5D&C>!#3Y$~!#5D6Bl!tK&2qO2!#4I5J!#49%!$ZoD!%Gg%C?QBo!#7h$!#7[:C=!#6}-!#571!$Z<$!t'/!#770!~v4OQ!uW&!~v/C@!#7[6=P!#7['!#5a$8!y>'eQ4SO3!|W%2CO5f0O4!#5f%V!#:b%C!s~$!xl$jSCBQ1YfjQB}!'+W-3:O!'+W-CCQ65!s@-C6QBqfUQ3!/+5$gO1!uO$!sc-!ur%fQ:DQ6<O2SCDg03Y<SCE!sc$}QB~!+rp%C!#>\'!%iR&BnO2!#3$$!$tx&B}O2g03ZKSCFQBnQ35!{k$!+r}$!~I&O6g03[VSCG!s:'Q1eQ65!ts$!-2{$O5O5O<g03\^SCHQCAO1O;g03]gSCI!u}+CCfU!/AH-B!/]1%1MQ!#3T%?QCC!#4;$!%YI%g03_3SCJQ1YfkQ!#45-?!#45$CK!#45+O1SCLQ1hQC@O1SCMf[Q5Lg03`ESCN!sh%CK!wS0;!wS1O!wS,;O1g03aTSCPQCMO1fV!wZ;;O1O2SCQ!#4%$!sH&g03bXSCRQ!sz$O2QCQO3e!w~&CP!sa-1O2O:O7!-NY$QB{fkQCLg03c^SCS!tI$O3!u~$dcSCTQ1Yfl!ux&@!ux&U!uI0<!uI1V!uI,!s@$h!|1:LQ=9QAN!#AV6M!#S^;!|Y&O1SCWfW!v?;<!v?%X!v?0QCRQ!tk$O2QCX!v:6!&7;$2Q5LO;!'3\$QB{fl!xr&CU!xe/QCSQCWO1O3QCUg03eoSCY!t,%QCW!/|y$3g6SCZ!vY&A!vY&[Q6=!so'!'2['QCS!vF=Q!#6{/AR!#6pDAR!v^E!u=%f2Q5zO6!#Y<&MQC[!u\-2g03hDSC\!u:&B!u:&]!u:S=9QASp+0!#:S$^!#Yr5C^!#Yr,C_!#9LE_!uZKSC`f3!u],M!u]$]!u],QC`!~[&g03iRSCaQ!#f1'C!sV$e!v2/!~n,C!v,&b!#?},Ccg03inSCd!sH'!sC+!y&%jQSC!#RE$1QCcQCbO3O1!'Bz$g03kSSCf!t0,E!t0&g!t0/h!w9?!$5c&!uy3i!su%5!&Er$!-B>%C!#I\$1!'4|$CkQ!-U26SClf3f!+H-$!u+%hQCg!'LE%!#iT%!s:$iO2SCm!u0+25O2O3SCnQ5JO2f1Q5GQ!s3$Q44!s\,!#gP$MQC!#ql$SCo!uq,!w@%HO2O2SCp!,2P&!'#4%!&aq%!#J;$SCq!te%f1O6Q!x/%CpQCoQ!wN%E!sp&3O4O6Q5NO4!wR$l_SCr!sF%ChQCmQClO4eO7g03maSCs!uM%!sG&l!sY$ngSCtQ1Yfr!wl,!/R@$SCu!wl/v!wc3A^!#>E'!01i$Cx!sc%Cl!sn,]O2SCy!#6\'!sd'_p!+G:%2O1!sC4b!sC=fN!sX7!+IB$!su:2N!sC>!+IY$!sC;|!sC4g0404SCz!sH'~!se5!sC+!+Io+!t&6!+Ix$!sC;3!sC?4!sC?5!sC?6!sC?7!uA?8!sC?9!s}?:!sC?;!s}?<!sC?=!s}?>!sC??!sC?@!sC?A!sC?B!sC?C!sC4g0419SC{!+HfT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~Q:MO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~1SC|g042>SC}!+TA%D!s?$2!#;{3J!#<@>K!sC6{Q:M!+TS%!s@$!#Rt+!s$_SC~f0fLQ4O!#Yx$Q:D!'[E,Mp+03!,%I$SD0Q2KQ!}LV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%0C|!~yC!s$~!s$~!s$~!s$~!s$~!s$NSD1!#Zp-G!#Tx$D2!#Tx,D3!#gY'D3!+i5&2QD0O!'<0&YQ:!#75&Cv!#Z;,xO2O1SD4O2SD5!%0O%!#\o'uQ1VO2QD4!#\j%SD6Q:S!#X,&GQ11f!'Y['G!s=%g043I!-+v$0O2O!-?'$!+jH&D7QD5!t'-!se-VO1SD8O2SD9!s>/D4O1SD:O2g043gSD;!#YU,!#Y^+!sp0!s19M!sS&3f!ts%4M!t~+50!-j6$0!%D@$i3`1mpB013`!vX%SD<QCvQD9Q!tM_D<QCuQC!'VF&CuO!x/+QD8g045TSD=!+lI%!s%%2KQ2K!sx::D!so&!x['!w%'>Q65Q1!+lp&1VO2SD?O<SD@OBQD4QD:!sA&D:!#hH%1!s=%O3eOBQ1TQ1T!sc'T!sH+!s=$O3eSDAO<f3O4QD6!yh'VQ!z=+!u`%!$\9$SDBO2SDC!yH>D7!sY$VQD?QD3!sb&!xt%D!w3cD2QD2!ua'2!w30QD@OBSDE!+of%DC!u@$!$K<'!|t$H!|t&FO2SDG!|j'!-{[$SD!%9a$SDIO2Q1UQ!sG/!#ac$!#y@$DJg0469SDKQDGQDI!sO0!u$-2HO1SDLO2SDM!#fc%46bSDN!s]$GQ3fp-0QD!,`}$!s1%QDGO3eO3!v|ADHQDM!vhdFQDF!vh'!v-$OQ6=QDLQ!znND>Q6<Q2H!zt'HO2O<SDP!z1+DAO<O6f9O4QDJ!+sU+!#gd5m!#gd4SDQO!&qe,DQO1!+sp1GO2SDR!sK0!,81%!/+q@!-y7\!/6D&:dO2O3SDS!-y?+6JQ:]O3SDT!$@sG!s[%DT!/,:$DU!so$r!$@yC!w@$?!w4$!#8I&60!t]$SD!xJ$6M!}_&W!#94+!$n/$SDXQ6!#93%112?f0p!,,#$!$AX,!+eu&3a3HB!$E1$ai3b4dHa!s4%bi3c4dHl!s4%c!tT,CyQD1O2QCv!tF+Cv!+&c$CyO2O2e!xk'0QCwO1!{v$7HSDY!s5%6!sq0!#{g%~!xx%!s{+D5!ss'!#v#-rQB|QCvO1QCxO3QCyQC~O4Q!#jM$sQD3!#j03e!#j0&D!&jv$D[!#<s$!#j0'G!'|4$D\!#aY'p!,2m$!#yf,D]f1f_!#M4>H!sl&^!u~%!#3R%!#=w+_!wi,_!#=w,^!#=w6D3!#=w+D[!#=w$`O2SDa!#=w-DBQD!#s[&SDb!#3OAa!sY$D!~10`O1SDcO2!#3gc3QDDQDEQD`QDc!#3p&c!#:=+`QDc!#:=-DAO<f4O4QDb!#9{,_!#9{/F!{B&!{U$e!#9{J_!sb&!#9{$f!#69hDO!#9s4gO<f6O4QDe!#9s5I!#9s%hO2SDi!wv'h!#9s%j!wy&k!#9s%!sG-!#9s/lQDKQDiQDk!sJ0!#9^$m!xy%DN!sH$i!#9Y&i!#9Y+iQDi!#9YFjQDm!vFdhQDh!xg'!ul$n!#9Y&!#8p3:O4QDl!#8p;Aq!#8h,SDoO2SDp!#8F/p!#8k3HO2SDq!sK0q!#8kzoQ5pQ!#8GI!#89%m!#89S5~Q!#7{&DX!/Ez%!#7p-M!#7p6!#7i$!#7a$!#7Y2D\!#4F$!#K/0!s9%\!#7Y1D!,Fw$DY!s0%6!sl0!#7T$D]!#7T%!sv'Da!sn'!#7T-sQB|QD3O1QD[O3QD\QD]O4g048OSDrQ1YftQD_!xp4j!#7Y's!xs%t!#6`$Cl!#zD%!+GO$3Ef2f^!#7;9!sN$GO!,F{/3FO!0PR%!|{%!#7D+u!v4,u!#7D+!sk+!#7K7_!#7K,t!#7K$vO2SDw!#7K/dQDv!#7K'x!}ABw!sY$f!#7K/vO1SDy!#7Ke_QDfQDgQDvQDy!}b'y!#7K+vQDy!#7K35O4QDx!#7K,u!#7K/h!$k@%SDz!#7HJu!#4u&8!uJfh!s%$n!#7E2O<f7O4QDz!#7B5J!#7B%{O2SD|!wm'!+Gj$SD!&^i$SD~!#7B%!sG-!#7B-E0QDKQD|QD~!sJ0DLO2SE1!#7B+|QD|!#7B&|!#7B+|QD|!#7BF}QE1!vCd{QD{!x^'{O2!#7?;;O4QE0!#I1>!$i51!%6^%p!0%&%E2!$625E!$wT-E3!$62DE3!$62FSE4O2SE5!#8B-E5!#8g3IO2SE6!sK06O!,?F5!/HA+Q!/GY+!$qX;!/F_C!/Eo-!#9ZU!/EJ76IO3Q:]!/EJ'Q6n!/D}F!s+$!,5@/!s+$!,4|36pQ6q!#6>%!/D2-eO!%2w&f6!$qTA!/D,/f!,ih+!}/&N!ss,!|Z&_p!,Q\%!+K7%3L!#7~$N!#7[/!,ga%_!sG,!'vm$a!+K7/!#;JE!#92'!t,0E!#8b%D_O2SE7!~&'_!#I>%!sZ'!#;j2s!#;j's!#;j&!sc%Dw!s[2O;!+3h$QB{ftQB|QD_O1QDtO3!#:l1O4Q5GQ5KQ1U!$:V+DhQDhO3SE8!$:j-!{B$!$;X$E9QE9O3SE:Q5!{U$;O2SE<!sk0!#El'nO2SE=QE=O3SE>!sx67O2SE?QE?O3SE@!sx&AO2SEB!+N\$ECO2Q5OQ5GQE<QEC!s/$8QE;QDn!s2$:Q5I!#3t%E9O2Q5MO4!uP%!si$!s/$>QEA!sJ'=O2!s:$@!s^-?!s^-L!$Q&$g049XSED!u?&!+<f83!,v2%EE!+<f'EE!+<f&!sZ2DhQE9!s=5E=QE?O!+>$+Q1fg04:[SEFg04;_SEGQ!/n+A!s{%EFQEGQCjQ!$@A4!sG/!$@x%!w_$H!$@x&!wL$I!s]7iQEF!#x:&SEJO3SEKeQEKg04<cSEL!v8<!,vp%EM!v8,M!v8;{!sZ+!+R`=3J!+R`,3J!+R`3E!$=:$fv!#<,&!#BL'EOQDo!s[%ClQEJf4f0f_Q5zO<Q1yQ!s_&QB{fvQB|QEOO1QDoO3O3g04=nSEP!$dK%Efw!$RZ/K!#3h$!$G-+1SEQQE4f_O!+Aa+3EQB{fwQ!s@$!xP$B{fx!sn0L!sn4!$JVBup+01KO2SER!#;J6R!#;J-S!#;JES!$JVG3Q1!|U%Af0O2SET!~+$Af0QB{fy!uI0M!uITwp!07b$SEU!uI7!%\r-EV!uIFV!uII!$is-O!$^t<!s+$C!'HL+39O2SEW!$ak$!s;+@O2SEX!$_P+@:!$_P$EY!sL/DO2SEZ!$_|2C!'kA%E[!$bB>!%6s$Ayp!061$SE\!v6/]!v6F]!$bW+E^!v9&SE_!v<$!t[+>H!t[&`!$bh6!sM+!uI+7!'qu&Ea!$a\1!08#$!sY,?!&$j%Eb!v1/BO2SE!-aa1:QA3!sR&dQ!0lD+:Q=!&?7%Ee!$cuG!t3+8!ts+f!ts23!vi$g!tv0!-GK$SEh!tv/CO2SEi!t03B!sR'!$s#0E^!uq1=s!sM&k!$d|6NO2SElO2SEm!u>B6!u>+n!t>0!|c2E\Q!xE&!{[/!xS/r!sm&o!uY/AO2SEp!tK3@b!sR&!&xC+3!z1$!'~D,!$jb%SEs!$f7&SEtp+03GQ!$o9$FQ!,$g-!$r=K6!$r=5!-T9$SEuO1!s$ASEv!$r8%EvO2O3SEwQBvQ!$r-7!st$!%~H+!+7e+7!s<'35Q1n!$rA&n!sv%xO4SE!$rA&!ug'!wX&!&~`3@\O1SEzO1SE{!ts+2SE|!v>'QB{f1!#6I/N!#=D%!$rG-E~O1QC0QE!#gU$F!,1E,SF1Q!$rB-EwO2SF2O!$rB1zO2QF2!$rB2Ew!$rB@E!$rB'F!$s<&pQ3r!s^%F3O3dQ!$r=01!$k}%El!$r=+E!$r=$F4Q6<Q!$r8-Eg!z_$F0!$r8%!$r$,Q!$q{CEsQE!{7%QEpQEq!{:/EO2SF!'bv&!|D2!#6_71t!%]8&p!0K7%F6!#6g,F7!#6gDF7!#6g+F8!#6g&F9!uY$Eo!#6V6!#4F'4yO2QEhO4Q!#3s'EjQ3UQ!#3A$!#5IC!#:7%SF:QEmQEYO4Q!#9g'!#9V1F!-aT$!#87%!#4B1OO2SF;!$rC1!#810!#3|2F6Q!uZ&!#3|0EbO4Q!#81'Ed!wc,;O2SF<Q!#7t&!$rM$H!$rM&z!$rM'G!$rM:F1O2SF=Q!$rH$1QE!$rH0I!#ph/F>!$kP+IO1QF4QEgf!'\D$!$jS5I!#Mk$QCDQCE!sS$}QE!$r8&F!&Bh'!$r8&ElO2!~w%!$r8&E}O2QCFQElQ35!{a$!$r3%!~5%O6Q!$r-$NQ1nQ1n!$r-,n!$r-&QCHQF=O1O;Q!$q|$!uY$F>f6!$q|-E!$q|+!#31%?QF!'Gn$!#\5&Q!$qw$2!#3e/O!#3e$F?!#FF/F@Q1hQElO1SFAf?Q5LQ!$qr$2QF?!v}0J!v}1B!v},JO1QCPQFAO1f7!w#;JO!x+$C!$nT3!sp$O2QFC!$nT5!/%Y$!$qh12QF@QCS!t?$O3O2Q!$q^$3!u_&P!u_&D!u50K!u51E!u5,!s@$hQF;O1SFFf8!u8;K!u8%G!u85E!u8&G!u86!&pe$!$pf23!wa&FD!#Ga2FFO1O3QFDQCY!t$%QFFO3O4Q!$p\'Q!uW&H!$nHB!v+$O!$oV<FH!tL-2Q!$oQ'R!t/&I!t/GQ!t/,SFJ!$n'3FI!t2,QFJ!zb&Q!$m~-S!sQ$n!tZ0!zu+S!tZ&!$yn,SFL!$iQ%S!s]/!vB$!$mt&FLQFK!$mt+Q!$mo-U!sy&M!sy/N!uW<T!uW/O!sg%5EQEHQ!#SQ4!$mK$FP!$mK0FNQFM!$mK1FNQFOO2SFQ!td+!#?e$SFR!$mK,!s3$!$mK+F!-^S&MQF!+xG%FS!uM,!ve%!$mK$FT!$mK+Cq!tR%!$m8,FTQFS!ve&U!s]&!$m8-Q!$m3$U!s_$QQFPO4eO7QCs!u0%!sB&P!$%Z'9!v~,V!v~&!$y&,SFV!vu3UO2SFWO1O1SFX!s]%FP!sh,eO2SFYQ!$dL1!#9{1B4Q=9QB7!#=,5B5!#O~D!~o/Zf0fE!$&g>W!tb&[!$&g'!s>+!ud$\!ud/]!#7J'F]!#rV+F[O!#rO5FV!z9,FX!y}%^O2SF_!#rO-1MQFU!#ck$F^!|T&SF`!#lV@F_!sa,D8O2SFa!sK/F^O1SFb!#p>dFVQFa!skdUQF!%0X$1QFU!$<G4QF^QFb!sG'b!#sg'!s=$!#sg33O4QF`!#sg+!wY+!#5P$\!$+4$FcO2SFd!#sjIF]!sb&!vj%e!uhd\QF\!uG'\!$?15Ff!#v%%Fd!#sx5X!z8&gO2SFh!yd'g!#sx$Fi!y9&jO2Q1UQ!sG/!#sx-FkQDKQFhQFj!sJ0DLO2SFl!#sx'FhQFh!#sx%Fh!#sx'!s=$!#sxEFiQFl!vNdgQFg!vN'!ul$m!#s{;9O4QFk!#qk/!x_$n!#qk-FnO1SFo!#r;,!#4T2Y!#8K$SFpO2SF!$+9/F!$+9z!0C3%!#q]$m!$=h$Fr!$=hMFr!$=h$FsQ!0CO2!$+UH6NQ1MQ5}!|3&t!#4|+t!#9k%u!0CE%!$+k-\!$+kRFY!#6J$FV!t/,V!s9&YO!#p#0F!-O$$DY!s0%6!sl0!#G+%!+#8$!sv,F_!sn'!#BZ-9QB|QFVO1QFXO3QFYQFZ!#:e':QF]!xr3!uz$v!xu%w!#8A$!#:H'!-Qt%Fx!#:H3_!#;'$!#C_$!sC3b!sC=f_O2SFy!s[5!%$H$!sx:!%$H$!sC:!%$H$!sC;|!sC5!%$C1!sC:!%$C$!s}:!%$C$!sC;3!sC?4!sC?5!sC?6!sC?7!uA?8!sC?9!s}?:!sC?;!s}?<!sC?=!s}?>!sC??!sC?@!sC?A!sC?B!sC?C!uA6{QC|Q!$m~'U!#QX&!u^2J!u{?K!s}8!$m~'!s@$!$m~iFzf1f@!#D/>!,PK%F{Q!$^v&F!%9Q-F|!#4s+|!#Cz,{!#Cz7]!#Cz,wO2O1SF}O2SF~!#Cz-FcQF}!#Cr&G0!#<PA~!sY$e!#Cg/}O1SG1!#Cge]QFeQFfQF}QG!-H~&!t#$!#Bb%}QG1!$Gp7G0!#Bb,|!#Bb/g!#9U$G2O2SG3!#BbJ!#S>$g!#Bb$G4!#?:hFm!#BZ3G5!$Gp%G3!#BZ5Y!#BZ$G6O2SG!$'c&G6!#BZ$G8!wy&9!#BZ$!sG/!#BZ-G:QDKQG7QG9!sJ0DLO2SG;!#BZ'G7QG7!#BZ%G7!#BZ'!s=$!#BZEG8QG;!vFcG6QG6!xg'!ul$<!$Gp?G!''&0WO2SG!,UP/G=!|-$!#BW:ZO!#BW$G>O2SG?!s`0!/,$%!#BWs!$YA$!#BII!#B;$!$X}UDVQ!#B0&Fu!$X\5]!#A}Sx!#4@$!#Q+0!#A}$x!#A}2!1xN$DY!s0%!#A}-x!#A}&z!#A}&!sv&F~!sn'!#A}-:QB|QF]O1QFwO3QFxQFzO4Q!$Ge$;QF|!x@3!xq$@!xC%A!#6O$FP!#A^%!0}s$3Uf2f?!$G_>WO1QFo!#6|$G6!#6|,GB!ur+GB!$GP2!,Ze%!#7'3|!#7'+GAO2O1SGCO2SGD!#7'-G2QGC!#7''E!|yBD!sY$4!s@/GCO1SGF!#7'e|QG4QG5QGCQG!$dg&GF!#7''!s=$!$GP7GE!#7'+!vH+V!vc&!$GP%GG!#7$IGB!#4U&!$GPe!#3]$G<!#6}2!$GP%GG!#6z5!,]y$SGHO2SGI!wm'H!#6z%!2J}$SGK!#6z%!sG-!#6z/LQDKQGIQGK!sJ0!#6z$M!#6z+IQGI!#6z&I!#6z+IQGI!#6zFJQG!$jGcGHQG!$iW&GH!$GPAGL!#6w/XO2SGN!#6=/N!#6w?[!#6w&OO2SGP!s`0PO!$EzA`Q11Q!0Jz$!-\<$af3!-\/+O4!0#A_6fQ!0fZ+!}_$Q!&7l2!-VW\5jQGQ!-WV%j!s}3!$GSk5l!$GS~!$GS;nO!$GSj^!ss,!$GS-!-A9$!#R5$\!#7r$^Q!$FL-!yl$!sS,p!,1q%31!$GSXV!$GS1U!zs$2QF|O2SGRQ!#8/'!$GS,!'<V$!#;S-G@!#;S&!s0$6Q2OQ!sc%GD!s[2!$GS-;QB|QF|O1QGA!$GS'!#:`&!$GS7!#Db'eO2SGSQGSO3SGT!sG525O2SGUQGUO3SGV!$Ff$GWO2SGX!sx0G6QG6O3SGY!sk67O2SGZQGZO3SG[!sk&\O2SG]!$GS$G^!$GS'GXQG^!s/$TQGW!#3k&S!$F{$!tP$!s:'U!$G[/!sq$!s/$YQG\QG<!s2$[!sV-Z!$GS4Q!$GN$!,wG;3!/&y%G_!$D<'G_!$D<9GSQGU!s=66QGZ!$GN-EJO3SG`eQG`Q!$E^=!/'7%G!-,e+Ga!tH:!sW+!,qJ'3!,qJ:GH!sG,!$E^1G!|;$Tf=!#:;&!#@Z+cQFp!s[%FP!$E^&?!$E^'!s_&QB{f=QB|QGcO1QFp!uc%!$EY&Uf>!#~</!,pa$!t3,O1SGdQG>f?!$EY-UQB{f>Q!s@$O!$EY%?!sn0\!sn4QGO!$Cw$!$Cm0@!s]0]!s]5!#9m1\O!$BG5_!$-{<!s+$F!$;4,!{K$e!$27$!s;+P!$:f-Ep!$/T$Gf!sI/TO2SGg!$0$2F5!sR&!%}`<BB!$2;2BDO2SGiO2!,5563=!$<}&GjO!$AcGG!sW+k!$1#11]!t2:?!sY+l!uZ/RO2SG!$>m1:QEi!sR&n!sP+1L!s}/F!'k?%Go!$==%Gp!$AzJH!tW+q!u223!u22E!&#L%Gr!u$/SO2SGs!u$4Z!sR&t!w\0BC!v,:<!tT+u!u6%!/xZ23^O2SGwO2SGx!uHBF!sr+y!tK0!#z12AQ!xp&!$B+9!sw+>!sw+z!up/QO2SG{!up4c!sR&|!sP,JO2SG}!sJ-!$C-%G~O4SH0!$5{+WQ!$>v$V!$B60!/wf4!xN/GvQ!v22!uo3!#>O&!/wf$H1O2Q!uA$G{Q!tL1!sV&!&46,!$@c+SH!sc$3!tn5!/wf4E|!/wfO!s+5G~QG}!#3%$G{QG|!w>/UO2SH4!ua9!~U0F!~U4HO2SH5!xU$Gz!z#$H6!~=3!{n41!$Il$!{]$!{P+!{?'!$M#%Q!zv&H7O4SH!'=vB!#5T%SH9QGxQGfO4Q!#5/'!#4v1B!+/1$!#48$SH!'=v3_!xA%!vn1GkQ3|QGlO4Q!#3S'!#3B,3KO2SH<QGoO4SH=!xo,XQ!xM%WQ2Cf2!&?D832QGw!/{+$H>QH1!$<$%H!'b+&!$<$'G!1}1,H1Q48QG!1}11!zQ'!/{+5H2Q!/{+IE!'Ia-2SH?O!'>h&3f!tg$?!/z~'H3!/z~$H@Q4U!t1+!&M7&H@QH?!&M72!2:0&!xA/H:Q!w66!|~4!-,s$!x+%!wP&!w2%SHA!w5?!$M\3!'_F:!$MtC!s5-4]O1SHB!vI-!s$:SHC!s95D!$N/%HDO2O3SHE!/{D=!sf$!$Ms%4!3-E7!uC'!t]7SHFQ!/{S$HF!t:%GO2SHH!'s>5H6!w;&H?O2SHIQH7!$Gm$HAO4SHJ!w$%2A!{77SHKQ!$Mi-HEO2SHL!$Mi1H3O2QHL!$Mi2HE!$Mi@!t|$O4O2SHM!$Mi-!s^$HMO!/{S=!uJ,@O2!uG0!uD%!{-,!/{S&HGO3O3SHN!}n9!t5,!v/'!sPBHKO!/{STGoQH!+@W%GmQGn!#7T-V!#<A'!|42!#7Q/I!#7Q3K!|J-O4SHO!/|'2H!&?A&5>O2!#6C9!$OR%!#6='P!$N#C!#9l&H;!#9l$!#9_:BJ!#9<,!#7;2`!#?/-!sd%q!#3$5`!#3$,!#9S:3L!#9S'O4SHQ!xx%Y!x5&XQ!-WC1!#7O&H@QH?!/|QBHOQHIQ!v3'!t&+!#iS$!t%:7QHNQ2AQ4rQH2Q2@!}a$G!#PX%2@O2!/|V%!,zO$!#BQ2EQ!#<l%!#BQ'!sL$c!$IL-`!#Nm%!#zW&7vO!$=V,!,zv'8!t'$Mp+01^!&Qw%h!#9#$xO2SHRfQO6!t$&2!#78+!t$0!wR%HR!#X@$!t0,Q4O!#P&-p!-gv'O4Q1{!#Tr%!,pC'!,{1'1{f0!s4/!,np'3!,{e$3`!,{8$!#QT+f3!u0&1O2SHSO2f0O4SHTi3d3pc2n200112V!0ps$12613di3e1ai3f3pc1!sF23e13fO!ve&1`!t%&j!#>_$U!#;]%]!uS2fifh!uMG!#SY/1bQ!t|'!tr7O3Q!t>-!$R[%!s^$_!tc&!%6[$HVO2!vC,^!vC%]!w0%3fgO6!sC5!/2`%^O1!/{k$]!#=U%!->Z%3^!sL$O2QHVO3SHWeQHW!x=6!-j+%!un/w!un9!x=7!1Bc$3a!x=$HT!uy7!wa9fj!wL;jfi!t\G!wL1c!wLB!t=-!wK$fi!w6/!-/S$!vP$1_O3fh!w6/!sC'!w6&_!w6'^!w6,q!s?$!wT%2fiO3SHXeQHX!~Y'!wV$`!sd%!~E%!3D}8BU!/NX%f!sz&fp+03!,Hb$!-bV-p+03g!te%fO4SHYQ!3Dq/p+03k!#`F$HZ!~B31tf8!-D>&!~I1!3D'+p+03l!#no$H[!sg2!t'$!sb5!1wa;3!1?7%H!-g8+H\!#];?m!#];-m!${}?!-B?$SH]!sT,!#]H0!vH$f9O3!#[v+hf:O3!-$O'40Q!-$O$H!#:S,oO2SH!|N$ep+03dp+03cp+03bp+03a!sO,!tK$_!3Bg,!sd$!#:j%!/-'$p+03[p+03Zp+03!tP$Xp+03Wp+03Vp+03Up+03Tp+03Sp+03Rp+03Qp+03Pp+03Op+03!zG$!t'$Lp+03Kp+03JO!sA$h!#C^%gQ2Cf;!#:C,3!#jQ1000SH`!s;5!#jr,!s+%!3A{%!s+$3!s+$!#9_%p!+J=$!}#$a!#4m%k!u`$1O6!{:<T!{:&e!{:&!vq%!{:8!-1]$3eO4!{75j!#:P7!#;?'i!t^&s!#;?'!{FBk!#m'%!{C4j!{CO!-H`%H!#eX+H!#eX@l!}N&b!s6+!{F9H[!sG,!{95f!{91g!{903o!{9,H!vv$!{#3p!#?B$!uh'mO2!{%2!1H|%Hc!{+/!{#tp+03I!{+%g!{+&f!{+F!{%Y!#72&!zB$!ux%!#72?!v#%!14#-3gf5!zs6!-77$3g!zs1Hb!zi<k!zi&u!ziEH]!z_6l!z_IHc!zR,c!zR@n!#6o-n!#6o?n!|D&!sQ'!zY5h!zY1i!#6l01!#6l440!'0z$!#;2$p!zm1QH^!zY140!#6\3\p!#6av!zV%i!zV&h!zV|!#I:%0fk!#6D?!#>X'fp!w9$!#>20!#=}6!z+&j!z+&t!z+=!#8dZf0f7!x5+1cO!$ru&!$yl:!#Lk$;pf!-bo$!#Lj%!sb'!$yx+H!+3LEH!+3L,H!'cU&!tP+He!s~%Rf<f;fDf4fCf9f8O<i3g1KpB213g!s+%i3h2EP!s2$hi3i2EU!s2$ii3j2W!'1I$jOBi3k3sfE!s5$kOBi3l4Heqm!s6$li3m2m!sQ%mi3n2WM!s2$ni3o2M!su%oi3p3dWD!s3$pi3q2PB!s2$qi3r1V!s1$r!t;%i3s3dSC!s3$si3t9diet_hull!s9$ti3u3dHd!s3$ui3v3dH!s@%vi3w3dH!$#i$wi3x2CH!s2$xi3y2MI!s2$yi3z2H!tJ%zOB!u7'{2m!%mo${!u1%!u'%!t|%!tv'|2W!'4@$|!s+$!t}%s!tc%!t\%!tU%!tN%!tH%!tB%!t<'i3}2EQ!s4$}!tJ&k!s-{i3~2P!t~%~i402R!s2$40pB013~pB0140!/<`'!/Iu$1!/=4-!-V2$!-E|&!3JY%!-E|/j!yy$!-Er-p!-7Q'!sL,i!zR'fh!z\+!#Pg+!#Lb&3f2O4O3O2SHf!36w$p!-FCqp!-Mu'!-8J$c!-8J%bQ2CfV!#5/-!/OS$\!s+$P!vM$!/R2$6!vM-12]!vM%12[!#4l$2O!1PH%!s+$]!-U{Y!v>27tQ2NQ;!-Rq%_Q2M!s3$O3O3!-Y@~!-Y@/!-VM;e!u`$\Q4z!-UY+g04?8SHg!-Uk/:uf0O!1T6$Zi414POST!z?$!&1F$\!zEA!}C0q!s+$j!s+$|i423dCC!{>$!{P%tfFf=O6!t'%i433MI!{W$43!t22!/E_141i443WMc!s3$4!sSA2Zi453MU!sS%5!sS'1!sS<61E!sQ$!yW+11!tS;73x35!s3$7i483x34!s3$8i493x33!s3$9i4:3x32!s3$:O8!vi-;O6i4;2v1!v2$;!~r,OBi4<2P!s>%<i4=2R!s2%=!sd$<!s+$=!~nM!2U1525!#9i$!/;g7!sL,4!sL%eQ!~G-!18:op!1C7'!{#$1n!18D%m!~G@QpB013!/Y}$e!~GHQ!~G%!{k+p!1I&,QHgp!1I904|!{j,p!{bf!{[;p!{THp!{MHp!{FHp!{AJ>3x1!s3%>i4?2!2#:$4?i4@2x!s>%@!sw$V!{83!{+/!v3/i4A3PB!s9$4Ai4B3Rpg!s3$Bi4C3Rfe!s3$Ci4D3Rpc!s3$D!{$+1C!{$%fx!#CG+BO2!2X60!sA,AO2!3?g@!3F{-OOfzQ2WfyQ2Cf{!z00i4E3SEP!uW$Ei4F2P!s2%F!wR+1!xv5!#3L$G4FEPL!sT$G!sTEH4PCF!#3}$H!sTEI2!t$&I!sREJ2VB!sR$J!sREK2V!uV%K!sREL2A!tR%L!sREM2WF!sR$M!sR?!#4a+fa!x\&WQ;^!3X>0QFy!/doLOO!3r]&g04@JO2fXQ2CfZ!#3\33!/er$|!s+$ji4N3PLO!u$$Ni4O3PR!wa%!s9$3y!s+$q!s+$ri4P2NR!sD$Pi4Q3SP!w4%Qi4R3SP!|8%Ri4S3x3!}~%Si4T3x3!s@%Ti4U3x!/R4$4Ui4V3x!/RG$4Vi4W3x!&F|$4Wi4X3x2!#3;$Xi4Y3x2!#9n$Yi4Z3x!#NU$4Zi4[3x2!#9n$[i4\3x2!}n%\i4]3x2!tP%]i4^3x2!tP%^i4_3x1!tP%_i4`3x1!tP%`i4a3x1!tP%ai4b3x1!tP%bi4c3x1!tP%ci4d3x1!tP%!#BY$!/TY/i4e2x!t,%ei4f2x!t+%fi4g2x!t'%gi4h2!/{w$4hi4i2!/|9$4ii4j2!23x$4ji4k2!24:$4ki4l2!2Hf$4li4m2f!#=s$mi4n1!z$%!/kD$`i4o2w!uy%oi4p2w!s[%pi4q1!{Q%qi4r1v!s1$!/nR$Yi4s2S!sC%si4t1Q!s1$to").
Qed.

(** +0xc68: back from dsl_flag (a0 = two, 0 or 1): the call's arguments (a0 = sc_out, a1 = sp+264, a2 = sc_in), then
    uncompress (a3 = n, by value) or uncompress2 (a3 = sp+1152) (11-15 the second half of ou2_s1b) *)
Lemma uu2_s1b : forall (Q : machine_state -> Prop) (SP tw sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> (tw = 0 \/ tw = 1) -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* two = 0: uncompress(sc_out, &dlen, sc_in, n) *)
  (tw = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_UNC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) x8 (Z_to_bv 64 sout) x15 x16 x17
                      (Z_to_bv 64 tw) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_uncompress) fc None m (seg_rom psegs))) ->
  (* two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) *)
  (tw = 1 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_UNC2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 sout) x15 x16 x17
                      (Z_to_bv 64 tw) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_uncompress2) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 tw) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_FLAG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB TW SIR SOR MI SI SO K0 K1.
  unfold P_UU_RET_FLAG, P_UU_RET_UNC, P_UU_RET_UNC2, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,8(s8) ; ld a4,16(s8) ; mv s2,a0 ; add a1,sp,264 ; bnez a0 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct TW as [T0|T1].
  - subst tw. br_f B0. try clear B0.
    (* j +0x2228 ; mv a0,a4 ; mv a3,s0 ; jal uncompress *)
    zstep. zstep. zstep. zstep. exact (K0 eq_refl).
  - subst tw. br_t B0. try clear B0.
    (* add a3,sp,1152 ; mv a0,a4 ; jal uncompress2 *)
    zstep. zstep. zstep. exact (K1 eq_refl).
Qed.

(** +0x2234: back from uncompress (a0 = rc): s1 = rc ; a4 = n ; the fmt ; a0 = V ; a2 = two ; a3 = n ; a5 = rc ;
    jal dsl_note (11-15 ou2_s2u) *)
Lemma uu2_s2u : forall (Q : machine_state -> Prop) (SP : Z) (n two rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_UU_FMT)
                   two n n rc x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_UNC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_UU_RET_UNC, P_UU_RET_NOTE, P_UU_FMT in *.
  (* mv s1,a0 ; mv a4,s0 ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; mv a5,s1 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** +0xc8c: back from uncompress2 (a0 = rc): a4 = slen' (sp+1152) ; s1 = rc ; j +0x223c ; the fmt ; a0 = V ; a2 = two ;
    a3 = n ; a5 = rc ; jal dsl_note (11-15 ou2_s2u2) *)
Lemma uu2_s2u2 : forall (Q : machine_state -> Prop) (SP sl : Z) (n two rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sl < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1152) [C8 (Z_to_bv 64 sl)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_UU_FMT)
                   two n (Z_to_bv 64 sl) rc x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_UNC2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SLR MI SLC K. unfold P_UU_RET_UNC2, P_UU_RET_NOTE, P_UU_FMT in *.
  (* ld a4,1152(sp) ; mv s1,a0 ; j +0x223c ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; mv a5,s1 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** (11-15 P_uncompressO_head.land64_nz2, restated) *)
Lemma land64_nz2U : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

(** the same in the [mod 2^64] form zstep leaves for [bnez] on the r2 pin *)
Lemma mod64_nzU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r R NZ. change 18446744073709551616 with (2^64). destruct (Z.lt_ge_cases r 0) as [L|G].
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

(** +0x2258: back from the note: rc <> 0 or dlen' > 16384 -> +0x23d8 (the snez) ; else dsl_report(V, "  out", 0, sc_out,
    dlen') (11-15 ou2_s3) *)
Lemma uu2_s3 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^31 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 16384 else bv_unsigned x10))
                      x11 x12 x13 (Z_to_bv 64 (if rcz =? 0 then dl else bv_unsigned x14)) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_UU_TAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 P_UU_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold P_UU_RET_NOTE, P_UU_RET_REP, P_UU_TAIL, P_UU_OUT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* bnez s1 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* ld a4,264(sp) ; lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; add a1,"  out" ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(first [ apply (land64_nz2U rcz); [lia| exact RNZ| exact B0]
                           | apply (mod64_nzU rcz); [lia| exact RNZ| exact B0] ]). all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    try rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

(** +0x2280: back from the report: keep(V, K_RAW, sc_out, dlen') (keep returns to +0x23bc) (11-15 ou2_s4) *)
Lemma uu2_s4 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^31 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 1)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold P_UU_RET_REP, P_UU_RET_KEEP, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,264(sp) ; add a0,sp,504 ; li a1,1 ; j +0x23b8 ; jal keep *)
  do 6 zstep. exact K.
Qed.

(** +0x23bc: back from keep: j +0x23d8 *)
Lemma uu2_s4r : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_TAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_UU_RET_KEEP, P_UU_TAIL in *.
  zstep. exact K.
Qed.

(** +0x23d8: snez s10,s1 ; j +0x2944 (11-15 ou2_s5, the flag now in s10) *)
Lemma uu2_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_UU_TAIL, P_ACCT in *.
  (* snez s10,s1 *)
  zstep.
  lazymatch goal with |- context [Z.b2z (0 <? ?E)] =>
    replace (Z.b2z (0 <? E)) with (if rcz =? 0 then 0 else 1);
    [ (* j +0x2944 *) zstep; exact K
    | destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|];
      assert (EE : E = rcz mod 18446744073709551616)
        by first [ reflexivity
                 | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ];
      try rewrite EE;
      pose proof (mod64_nzU rcz ltac:(lia) NE) as L;
      pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as MB;
      replace (0 <? rcz mod 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity ]
  end.
Qed.

(* ===================== PART 2: the top ===================== *)
(*                              segment U_A02 (UBSan arm 2, uncompress) CORE = the port of the 11-15 D17b/DP/Sp/P_uncompressO.v
   uncompress_O (l.113-1012, the same steps in the same order) to the r2 UBSan pin, over the walk of SegUA02.U_A02_proof
   (uu2_s0 .. uu2_s5) and the sites of src/U_A02_top.v's Section. DRAFT: it needs the DU Tr2/Sp twins of       's layer
   (PA_lib, PA_minvR, PA_minvRS, PA_model, P_aflag;      same names as the DP twins) and is compiled when they are built.
   r2 UBSan changes (each marked (* U: *) in place):
   - frame: V @SPF+504, dlen word @SPF+264 = the head of the line band (CB 240 @P_S_OFF; 11-15: hn+S band CB 248 @288, dlen
     @296), slen word @SPF+1152 = the head of the locals band (11-15: 1184), saves @1208, frame 1312; DU pscratch has five
     bands (scr CB 48 @SPF, CB 32 @SPF+64, CB 8 @SPF+144, line, locals);
   - the u16 is read by two CALLED dsl_u8 (uu2_s1, over the built U_u8.dsl_u8_spec) and dsl_flag is CALLED
     (dsl_flag_spec_r2) where the plain pin inlines both (11-15 ou2_s1 / ou2_s1b); the walk window W45 gains dsl_flag's 16
     stack bytes below SPF;
   - the rc flag is s10 (11-15 s11); the tail is acct_from_tailK_r2 / tail_generic_r2 (      's DU sites);
   - the sites: zc_libDP_r2 (zc_libDU: zc_uncompress / zc_uncompress2, ZC_STACK_U), stage_siteP_stmt_r2, keep_siteO_stmt_r2,
     note_siteG_r2 / report_siteGP_r2 (called with librep hp LR_FRAME LR_VM TW as 11-15 called note_siteG LIB hpP ...). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D A12D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_minvR PA_hnO P_infO_lib PA_minvRS.   (* PA_hnO: presP_weakenO (         's DU twin) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zc_libDP_r2 stage_consts_r2 stage_siteP_stmt_r2
     keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2 dsl_flag_spec_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A02.   (* the fixed statement U_A02_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** an arena block's two header cells (11-15 P_uncompressO.v:67-75, restated there from P_infpush) *)
Lemma arena_chain_cellU {rc : runConstT} : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
  exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin; cbn in CH, Hin;
    try contradiction.
  destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
  - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
  - exact (IH nx LA b A sz CH' Hin).
Qed.

(** U: the DU P_aflag exports sites/du/dsl_flag_spec_r2: one flag_val / flag_vmc for the model and the site *)

(** (11-15 P_uncompressO_head.land1_cases, restated) *)
Lemma land1_casesU : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

(** small pure lemmas restated locally (           ), copied from          's                  (lines 126-231), which cites
    their 11-15 sources (P_infO_lib.v:85-139, P_arm_lib.v:75-77, PA_mut.v:135-156 / 217-234, PA_a26.v:40-43 / 66-80 /
    194-195); image-free; switched to the built twins when        builds them *)
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** stated over       's note_siteG_r2.vnote_d_r2 (the 11-15 PA_model.vnote_d body word for word), whose post the arm reads *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
(** 11-15 D17b/DP/Sp/P_arm_lib.v:75-77 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
(** 11-15 D17b/DP/Sp/PA_mut.v:217-227, 230-234 (A26_model) and :135-156 (u16_two_u8, u16_sim); 11-15 D17b/DP/Sp/PA_a26.v:40-43,
    66-80, 194-195 (H_bounded / A26_sim): the bounded u16 of the flag-clear branch. Local (   ) until       's Tr2/Sp/PA_mut and
    Tr2/Sp/PA_a26 are built; the same names and texts. *)
Lemma upd_pr_upd : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans : forall (d1 d2 d3 : DS), prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma u16D_prstep : forall (d : DS), prstep d (snd (u16D d)).
Proof.
  intros d. unfold u16D. pose proof (u8D_prstep d) as A. destruct (u8D d) as [a d1]. cbn [snd] in A.
  pose proof (u8D_prstep d1) as B. destruct (u8D d1) as [b d2]. cbn [snd] in B |- *. eapply prstep_trans; eauto.
Qed.
Definition DSL_BUF_MAX : Z := 65536.
Definition cap_clamp (cap : Z) : Z := if DSL_BUF_MAX <? cap then DSL_BUF_MAX else cap.
Definition bounded_val (v : vmc) (payload : list byte) (cap : Z) : Z := (u16_val v payload) mod (cap_clamp cap + 1).
Lemma boundedD_prstep : forall cap (d : DS), prstep d (snd (boundedD cap d)).
Proof. intros cap d. unfold boundedD. pose proof (u16D_prstep d) as A. destruct (u16D d) as [x d1]. exact A. Qed.
Section SimU02.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).
  Lemma u16_two_u8 : forall c P,
    u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P /\ u16_pc c P = u8_pc (set_pc c (u8_pc c)).
  Proof.
    intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
    destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.
  Lemma u16_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u16D d) = u16_val c (to_bytes (d_prog d)) /\ REL (snd (u16D d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (u16D d)) /\ dkeep d (snd (u16D d)).
  Proof.
    intros d c R WF. unfold u16D.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) by reflexivity.
    exact R2.
  Qed.
  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedD cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (boundedD cap d)) /\ dkeep d (snd (boundedD cap d)).
  Proof.
    intros cap d c R WF. unfold boundedD, bounded_val, cap_clamp.
    pose proof (u16_sim d c R WF) as (A & R1 & W1 & K1). destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    unfold DSL_BUF_MAX. change (DslState.DSL_BUF_MAX Lz) with 65536%N.
    destruct (N.ltb_spec 65536 cap); [replace (65536 <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (65536 <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia)];
      rewrite N2Z.inj_mod, Z2N.id, ?N2Z.inj_add by lia; cbn [Z.of_N]; reflexivity.
  Qed.
End SimU02.

(** the note line's length and byte facts (11-15 D17b/DP/Sp/PA_a26.v:470-490, image-free;    ) *)
(* (the hex8 cases of the 11-15 tactics are dropped: arm 2's note line has no %x) *)
Ltac line_bytes := unfold nl; repeat first [apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                            | apply bytes_ok_app| apply bytes_ok_cons; [Lia.lia|]].
Ltac line_len :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; Lia.lia.

(** a closed side goal in its own constant (abstract), unless it has an evar *)
Tactic Notation "ab" tactic3(tac) := first [ abstract tac | tac ].

(** three adjacent byte cells as one (         's local helper rw_cells_merge3, P_A02_proof.v l.116-125, RULING       stated
    over variable sizes so the arm's Qed never checks a cbn cast over the concrete 16384-byte sc_out terms) *)
Lemma rw_cells_merge3 : forall m A (a b c : nat) (x y z : list byte),
  rw_cells psegs m A [CB a x; CB b y; CB c z] -> rw_cells psegs m A [CB (a + (b + c)) (x ++ y ++ z)].
Proof.
  intros m A a b c x y z H.
  pose proof (rw_cells_merge psegs m A [] [CB a x; CB b y; CB c z] [] H) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes app Nat.add] in X.
  rewrite !app_nil_r, !Nat.add_0_r in X. exact X.
Qed.

Section ArmU2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : LR_VM_law librep.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  Hypothesis TW : towrite_stmt.
  Hypothesis zc_libDP_r2 : zc_libDU.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z2 : zstepD 2%N = ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps.
  (**      the budget lift's two model facts *)
  Hypothesis BK2 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  Hypothesis BKK2 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.

  (** the accounting at the end of either branch (11-15 l.553-558 / l.650-656 / l.908-913 / l.1005-1011, factored):
      from the arm's last memory m4, D-state d4 and rc, the tail runs to arm_postP *)
  Lemma tailU : forall F d d4 m m4 st4 c4 rcv (FR4 : bvmap 5 word) (fc4 : bv 32) rcz
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    rcv = rc_okZ rcz -> -2^31 <= rcz < 2^31 -> 0 <= rcv <= 2 ->
    MINVC F d4 st4 m4 c4 -> pscratch F m4 -> presP F (winArmP F) m m4 -> dinv d4 -> arm_frame d d4 -> frm0 fc4 ->
    x21 = Z_to_bv 64 2 -> rcv = (if rcz =? 0 then 0 else 1) ->
    evt psegs (arm_postP librep hp F 2%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 2%N) rcv d4) st4)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END))
               x26 (Z_to_bv 64 1) x28 x29 x30 x31)
          FR4 (Z_to_bv 64 P_UU_TAIL) fc4 None m4 (seg_rom psegs)).
  Proof.
    intros F d d4 m m4 st4 c4 rcv FR4 fc4 rcz x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31
           AOK NOK NLE NSK ERC RC RCB MC4 PSCR4 PRA4 DI4 AF4 FRM4 -> E01.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 2%N d d4 m m4 st4 c4 rcv AOK NOK NLE NSK RCB MC4 PSCR4 PRA4 DI4 AF4)
      as (WFC & V4 & MEMI4 & SP0 & SPB & PRIME & TK).
    unfold wz in *.
    eapply (uu2_s5 _ rcz m4 FR4 fc4); [exact RC|].
    rewrite <- E01.
    (* U: at P_ACCT the register file is the loop's (plregs), op 2 in s5, rc in s10 *)
    unfold wz.
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c4 FR4 fc4 WFC m4 2 rcv); [lia| exact RCB| exact V4| exact PRIME| exact MEMI4|].
    exact (TK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR4 fc4 FRM4).
  Qed.

  (** uncompress2_tailU: the tail of core c14 (U_A02_core.v          l.853-1163) as a named lemma (             for          ,
                 ; form agreed with           the hypotheses the tail uses, in context order, with their context names; a
      let-bound name is a variable and its equation). Generated by                                      from a Show dump. *)
  Lemma uncompress2_tailU :
    forall (F : actxP)
      (d : DS)
      (st : PState)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB0b : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (sc3 : list byte)
      (SB0c : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
      (hl : list byte)
      (loc : list byte)
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (LA : list block)
      (LBL : list block)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (P : list byte)
      (EP : P = to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (T1 : zt_in_ok (d_t d) = true)
      (T2 : zt_out_ok (d_t d) = true)
      (T3 : zt_dict_ok (d_t d) = true)
      (T4 : zt_win_ok (d_t d) = true)
      (p1 : bptr)
      (p2 : bptr)
      (A1 : Z)
      (A2 : Z)
      (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      (inb : list Z)
      (d3 : DS)
      (m3 : mem)
      (c3 : vmc)
      (MF03 : mf 0 d d3)
      (n : Z)
      (En : n = zlength inb)
      (ILEN : n <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3)
      (WM3 : wmono psegs m m3)
      (PR03 : presP F (winVP F) m m3)
      (NR : 0 <= n <= 8192)
      (J3P : d_prog d3 = d_prog d)
      (J3C : d_cfg d3 = d_cfg d)
      (J3F : d_fe d3 = d_fe d)
      (J3H : d_h d3 = d_h d)
      (J3T : d_t d3 = d_t d)
      (J3A : d_arena d3 = d_arena d)
      (J3B : d_blocks d3 = d_blocks d)
      (J3S : d_sched32 d3 = d_sched32 d)
      (J3N : d_alloc_n d3 = d_alloc_n d)
      (J3OB : d_out_bytes d3 = d_out_bytes d)
      (J3OW : d_out_written d3 = d_out_written d)
      (J3DG : d_digest d3 = d_digest d)
      (J3TE : d_terse d3 = d_terse d)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (BAND3 : PCONSTS_any F m3)
      (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (F31 : mv_prog c3 = ac_pay F)
      (F32 : mv_prog_len c3 = zlength (d_prog d3))
      (F33 : mv_pc c3 = d_pc d3)
      (F34 : mv_op_off c3 = d_op_off d3)
      (F35 : mv_frame_end c3 = d_fe d3)
      (F3rest : mv_cfg c3 = ac_cfg F /\ mv_cfg_len c3 = zlength (d_cfg d3) /\ mv_repeats c3 = d_repeats d3 /\ mv_terse c3 = zb (d_terse d3) /\ mv_step_max c3 = d_step_max d3 /\ mv_budget c3 = d_budget d3 /\ mv_steps c3 = d_steps d3 /\ mv_n_ok c3 = d_n_ok d3 /\ mv_n_liberr c3 = d_n_liberr d3 /\ mv_n_skip c3 = d_n_skip d3 /\ mv_saw_liberr c3 = zb (d_saw_liberr d3) /\ mv_last_rc c3 = d_last_rc d3 /\ mv_n_chk c3 = d_n_chk d3 /\ mv_n_fail c3 = d_n_fail d3 /\ mv_failed c3 = zb (d_failed d3) /\ mv_alloc_base c3 = d_alloc_base d3 /\ mv_out_bytes c3 = d_out_bytes d3 /\ mv_out_written c3 = d_out_written d3 /\ mv_digest c3 = d_digest d3 /\ mv_rng c3 = d_rng d3 /\ mv_live c3 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c3) /\ mv_bits c3 = d_bits d3 /\ mv_nbits c3 = d_nbits d3)
      (PC3 : d_pc d3 <= d_fe d3)
      (d4 : DS)
      (c4 : vmc)
      (Ec4 : c4 = set_pc c3 (u16_pc c3 P))
      (MF34 : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (d5 : DS)
      (KF5 : Z.b2z true = flag_val c4 P)
      (EF5 : flagD d4 = (true, d5))
      (c5 : vmc)
      (Ec5 : c5 = flag_vmc c4 P)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K4P : d_prog d4 = d_prog d3)
      (MF45 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (dl : Z)
      (Edl : dl = u16_val c3 P mod 16385)
      (h2 : list byte)
      (Eh2 : h2 = firstn 232 (skipn 8 hl))
      (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (l1 : list byte)
      (El1 : l1 = firstn 48 (skipn 8 loc))
      (SL1 : rw_cells psegs m (ac_sp F + 1160) [CB 48 l1])
      (T13 : zt_in_ok (d_t d3) = true)
      (T23 : zt_out_ok (d_t d3) = true)
      (T33 : zt_dict_ok (d_t d3) = true)
      (T43 : zt_win_ok (d_t d3) = true)
      (LA03 : list block)
      (p1' : bptr)
      (p2' : bptr)
      (p3' : bptr)
      (p4' : bptr)
      (A3' : Z)
      (A4' : Z)
      (j1' : list byte)
      (j2' : list byte)
      (j3' : list byte)
      (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1'])
      (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
      (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))])
      (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3'])
      (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3))
      (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3))
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (UB : 0 <= u16_val c3 P < 2 ^ 16)
      (z9 : word)
      (m5 : mem)
      (V5 : VAT psegs m5 (ac_sp F + 504) c5)
      (W45 : list (Z * Z))
      (EW45 : W45 = [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 1152, ac_sp F + 1160); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); ( ac_sp F - 16, ac_sp F)])
      (MU35 : munch W45 m3 m5)
      (WM35 : wmono psegs m3 m5)
      (TWC : Z.land (flag_bits c4 P) 1 = 0 \/ Z.land (flag_bits c4 P) 1 = 1)
      (TWR : flag_val c4 P = 0 \/ flag_val c4 P = 1)
      (FV1 : flag_val c4 P = 1)
      (E5P : d_prog d5 = d_prog d3)
      (E5C : d_cfg d5 = d_cfg d3)
      (E5F : d_fe d5 = d_fe d3)
      (E5H : d_h d5 = d_h d3)
      (E5T : d_t d5 = d_t d3)
      (E5A : d_arena d5 = d_arena d3)
      (E5B : d_blocks d5 = d_blocks d3)
      (E5S : d_sched32 d5 = d_sched32 d3)
      (E5N : d_alloc_n d5 = d_alloc_n d3)
      (E5OB : d_out_bytes d5 = d_out_bytes d3)
      (E5OW : d_out_written d5 = d_out_written d3)
      (E5DG : d_digest d5 = d_digest d3)
      (E5TE : d_terse d5 = d_terse d3)
      (DLR : 0 <= dl <= 16384)
      (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil)))))))
      (DSThi : rw_cells psegs m5 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')])) [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))])
      (ALN5 : 0 <= d_alloc_n d5 < 2 ^ 31)
      (rcv : Z)
      (out : list Z)
      (dlen' : Z)
      (slen' : Z)
      (d6 : DS)
      (st6 : PState)
      (ms6 : machine_state)
      (PO : zc_postu d5 st (ac_lb F ++ LA3 ++ LBL3) m5 (ac_lo F) (ac_ab F) (A2 + 16) dl (ac_sp F + 264) (ac_sp F + 1152) (Z_to_bv 64 P_UU_RET_UNC2) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 n) z9 (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 2)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) rcv out dlen' slen' d6 st6 ms6),
    implM psegs ((znote ps_so set_so_ps (s "uncompress two=" ++ sdecZ 1 ++ s " in=" ++ udecZ n ++ s " used=" ++ udecZ slen' ++ s " rc=" ++ sdecZ rcv ++ nl);;; (if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s "  out") rcv out;;; keepD raw_malloc raw_free K_RAW out else ret ());;; ret (rc_okZ rcv)) d6) st6 (fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 2) r.1 r.2) st' (arm_postP librep hp F 2 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms6.
  Proof.
    intros F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P EP IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n En ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 Ec4 MF34 PC4 d5 KF5 EF5 c5 Ec5 REL5 WF5 K4P MF45 DI5 dl Edl h2 Eh2 SH2 l1 El1 SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 EW45 MU35 WM35 TWC TWR FV1 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO.
    unfold zc_postu in PO. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
        destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                        & Answer).
        apply Output.receive in Answer.
        destruct Answer as (OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
        cbn [Output.length_fact] in EDL6.
        fold (zlength out) in OL, EDL6.
        rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
        specialize (SLC6 ltac:(clear - CE AL ALO AH; lia)).
        (* ---- the D-state after the call: the tick counter only ---- *)
        pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
        destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
        assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
        assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45) as Xa; pose proof (mf_fe _ _ _ MF45) as Xb; clear - Xa Xb PC4; lia).
        assert (MF6 : mf 5 d d6).
        { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
          eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                            rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
        assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4; unfold flag_vmc; vmcbn; split; reflexivity).
        destruct EAR5 as [EAR5 EHV5].
        set (S2 := [(A2 + 16, A2 + 16400)]).
        assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
        { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by (clear - A16; lia);
          rewrite skipn_app, skipn_all2 by (clear - A16; lia); replace (length LA03 + 1 - length LA03)%nat with 1%nat by (clear - A16; lia); inlst). }
        assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
        assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold P_SAVES_OFF. repeat constructor; cbn; lia.
          - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
            unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X ALO; lia.
            + right. clear - X ALO; unfold P_SAVES_OFF; lia.
            + left. right. right. exact X. }
        Ltac zcx_outU2 := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]].
        assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
        { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V5| left; unfold P_V_OFF; clear - ALO; lia|].
          rewrite vcells_size. unfold P_V_OFF, VSIZE.
          zcx_outU2; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
        { unfold PDSL_STATICS in *.
          assert (SCC5 : rw_cells psegs m5 (AddrU.d_dsl_alloc_armed + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| subst W45; cbn; clear - CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
          cbn. zcx_outU2; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
        assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
        { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
          { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35| rewrite cs8192O; subst W45; cbn; clear - B1 B4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192O; cbn; lia]|].
          rewrite cs8192O. zcx_outU2; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
        assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                           [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
        { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
          cbn [cells_size csize Nat.add]. zcx_outU2; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
        assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
        { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
          { rewrite ELA3 in ND. replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]) with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
            rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
            exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
          assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
          { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35| rewrite cs32768U; subst W45; cbn; clear - Y1 Y4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
          rewrite cs32768U. zcx_outU2; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
        assert (SCR6 : scratch_ok m6 d6 LA3).
        { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
          exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
          split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
          split; [| exact J36].
          cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
          assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                              CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
            replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl)) by (zlen; clear - OL OB DLR; lia).
            exact DSThi6. }
          cbn [app] in DST6'.
          pose proof (rw_cells_merge3 m6 (A2 + 16) _ _ _ _ _ _ DST6') as X.
          assert (E16384' : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat)
            by (transitivity (Z.to_nat 16384); [clear - OL OB DLR; zlen; lia| vm_compute; reflexivity]).
          rewrite E16384' in X. exact X. }
        (* U: the DU constant band has three pieces (bands C, A, B): one disjointness fact each (DU PA_minv.pconsts_transport) *)
        assert (BAND6 : PCONSTS_any F m6).
        { pose proof (pconsts_transport F m3 m5 W45 BAND3 MU35 WM35 ltac:(subst W45; unfold P_BANDC_OFF; cbn; lia)
                        ltac:(subst W45; unfold P_BAND_OFF; cbn; lia) ltac:(subst W45; unfold P_BANDB_OFF; cbn; lia)) as (af5 & rp5 & PCC5 & PCA5 & PCB5).
          exists af5, rp5. unfold PCONSTS in *. split; [| split].
          - eapply rpres_rw_cells; [exact PR6| exact PCC5| left; unfold P_BANDC_OFF; clear - ALO; lia|].
            zcx_outU2; cbn in HaZ; unfold P_BANDC_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCA5| left; unfold P_BAND_OFF; clear - ALO; lia|].
            zcx_outU2; cbn in HaZ; unfold P_BAND_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCB5| left; unfold P_BANDB_OFF; clear - ALO; lia|].
            rewrite const_cellsB_size. zcx_outU2; cbn in HaZ; unfold P_BANDB_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (MC6 : MINVC F d6 st6 m6 c5).
        { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
            first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                  | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                  | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                  | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                  | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
        assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold armXW, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
            repeat (apply Forall_cons;
              [ first [ (right; cbn; clear - ALO; lia)
                      | (left; cbn; intros aZ HaZ; first [ (right; clear - HaZ; lia) | (left; unfold armX; left; clear - HaZ ALO; lia) ]) ] |]).
            apply Forall_nil.
          - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
            unfold zcX, armXW, armX, S2. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X; unfold P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; lia.
            + right. clear - X; unfold P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; lia.
            + left. right. right. exact X. }
        assert (PR06 : presP F (W2u F) m m6).
        { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
          exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
        (* U: the line band's tail (the 232 bytes after the dlen word), the rest of the locals, the slen word, sc_out's cell, at m6 *)
        assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SC36 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SB0c| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SL16 : rw_cells psegs m6 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SL1| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        pose proof SLC6 as SLW6.
        assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
        (* ==== +0x2234: back from uncompress: the note's arguments; the note ==== *)
        rewrite (ret_pc_even P_UU_RET_UNC2) by (unfold P_UU_RET_UNC2; cbn; lia).
        apply implM_prefix'.
        eapply (uu2_s2u2 _ (ac_sp F) slen' (Z_to_bv 64 n) (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 rcv) m6 FR6 fc6);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact SLR| exact MI6| exact SLW6|].
        apply evt_done.
        rewrite FV1.
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
        assert (NR64 : 0 <= n < 2^64) by lia.
        assert (R00 : -2^31 <= 1 < 2^31) by lia.
        unfold P_UU_FMT.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_uncompress_two _ [PA_i 1; PA_lu n; PA_lu slen'; PA_i rcv] AddrU.a_target_run_68 [] []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
            | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [args_static_r2 arg_static_r2 app]; split; [li17 R00|]; split; [luU NR64|]; split; [luU SLR|]; split; [li17 RCR| exact I]
            | unfold nl; apply zline_uncompress; lia
            | vm_compute; reflexivity
            | clear - A16; line_len
            | clear - A16; line_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - A16; lia
            | clear - OB6; lia
            | exact FC6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
        set (ln1 := s"uncompress two=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - A16; line_len).
        pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7).
        assert (DI7 : dinv (vnote_d_r2 true ln1 d6)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
        assert (MF7 : mf 6 d (vnote_d_r2 true ln1 d6)).
        { replace 6 with (5 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
        set (d7 := vnote_d_r2 true ln1 d6) in *.
        assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
        rewrite (ret_pc_even P_UU_RET_NOTE) by (unfold P_UU_RET_NOTE; cbn; lia).
        (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
        { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SC37 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rw_cells_transport; [exact SC36| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SL17 : rw_cells psegs m7 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rw_cells_transport; [exact SL16| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SLW7 : rw_cells psegs m7 (ac_sp F + 1152) [C8 (Z_to_bv 64 slen')]).
        { eapply rw_cells_transport; [exact SLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
        assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
        { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
          clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
        assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (subst d7; rewrite O7; clear - OB6 LL1; lia).
        assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
        (* ==== +0x2258: rc != 0 or dlen' > 16384: the snez at +0x23d8 | else the report ==== *)
        apply implM_prefix'. unfold wz.
        eapply (uu2_s3 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact RCR| exact DLR'| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
        * (* ===== no report: DSL_LIBERR (rc != 0) or DSL_OK with an over-long output ===== *)
          intros NRZ.
          destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
            apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
          apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
          destruct (hn_band_of_partsU F m7 (Z_to_bv 64 dlen') h2 DL7 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH27)) as [hl7 HN7].
          destruct (loc_band_of_partsU F m7 (Z_to_bv 64 slen') l1 SLW7 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL17)) as [loc7 LC7].
          pose proof (pscratch_W2u F m m7 scr sc2 AOK SB0 SB0b PR07 (ex_intro _ sc3 SC37) (ex_intro _ hl7 HN7) (ex_intro _ loc7 LC7)) as PSCR7.
          assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR07]).
          assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          eapply (tailU F d d7 m m7 st7 _ (rc_okZ rcv) FR7 fc7 rcv); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | exact RCR
                | exact RCB | exact MC7 | exact PSCR7 | exact PRA7 | exact DI7 | exact AF7 | exact FRM7 | idtac ].
        * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_RAW, sc_out, dlen'), DSL_OK ===== *)
          intros R0 DLE. subst rcv.
          destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
              change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
          apply evt_done. unfold P_UU_OUT.
          apply implMD_bind_assoc17.
          specialize (EDL6 eq_refl). subst dlen'.
          assert (OLR : 0 <= zlength out <= 16384) by lia.
          eapply implMD_bind.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrU.a_target_run_20 (A2 + 16) 0 []);
              [ exact AOK | exact MC7 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
              | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
              | vm_compute; reflexivity
              | cbn; lia
              | lia
              | exact OB | exact OUTB7 | clear - G1; lia | clear - G1 G4 G5 AH OLR; zlen; lia
              | exact OB7
              | exact FRM7 ]. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
          cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
          rewrite (ret_pc_even P_UU_RET_REP) by (unfold P_UU_RET_REP; cbn; lia).
          set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
          assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
          set (d8 := vnote_d_r2 true ln2 d7) in *.
          pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
          assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
          assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
          assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
          assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
          { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SC38 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
          { eapply rw_cells_transport; [exact SC37| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SL18 : rw_cells psegs m8 (ac_sp F + 1160) [CB 48 l1]).
          { eapply rw_cells_transport; [exact SL17| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SLW8 : rw_cells psegs m8 (ac_sp F + 1152) [C8 (Z_to_bv 64 slen')]).
          { eapply rw_cells_transport; [exact SLW7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OLR. lia. }
          pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
          (* ==== +0x2280: keep(V, K_RAW, sc_out, dlen') ==== *)
          apply implM_prefix'. unfold wz.
          eapply (uu2_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact DLR'| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
          apply evt_done. unfold P_UU_RET_KEEP.
          pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
          assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
          assert (EA2 : A2'' = A2).
          { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
            rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
          subst A2''. clear X5.
          change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
          eapply implMD_bind.
          { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_RAW out (A2 + 16) (pp2, A2, 16400));
              [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
              | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
              | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
              | left; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
              | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
              | cbn [blk_addr fst snd]; lia
              | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
              | vm_compute; reflexivity
              | exact FRM8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
          cbn [snd] in MC9, DI9, MF9.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
          destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH28)) as [hl8 HN8].
          destruct (loc_band_of_partsU F m8 (Z_to_bv 64 slen') l1 SLW8 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL18)) as [loc8 LC8].
          assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
          assert (SC39 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SC38| exact PR9| clear - A16; lia| cbn; clear - AAB AB47; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
          assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
          pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB0b PR09 (ex_intro _ sc3 SC39) (ex_intro _ hl8 HN9) (ex_intro _ loc8 LC9)) as PSCR9.
          assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
          assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
          assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
          assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          rewrite (ret_pc_even P_UU_RET_KEEP) by (unfold P_UU_RET_KEEP; cbn; lia).
          eapply (uu2_s4r _ m9 FR9 fc9).
          eapply (tailU F d d9 m m9 st9 c9 (rc_okZ 0) FR9 fc9 0); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | (clear - A16; lia)
                | exact RCB0 | exact MC9 | exact PSCR9 | exact PRA9 | exact DI9 | exact AF9 | exact FRM9 | idtac ].
  Qed.

  (** uncompress_tailU: the tail of core c14 (U_A02_core.v          l.1010-1320) as a named lemma (             for          ,
                 ; form agreed with           the hypotheses the tail uses, in context order, with their context names; a
      let-bound name is a variable and its equation). Generated by                                      from a Show dump. *)
  Lemma uncompress_tailU :
    forall (F : actxP)
      (d : DS)
      (st : PState)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB0b : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (sc3 : list byte)
      (SB0c : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
      (hl : list byte)
      (loc : list byte)
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (LA : list block)
      (LBL : list block)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (P : list byte)
      (EP : P = to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (T1 : zt_in_ok (d_t d) = true)
      (T2 : zt_out_ok (d_t d) = true)
      (T3 : zt_dict_ok (d_t d) = true)
      (T4 : zt_win_ok (d_t d) = true)
      (p1 : bptr)
      (p2 : bptr)
      (A1 : Z)
      (A2 : Z)
      (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      (inb : list Z)
      (d3 : DS)
      (m3 : mem)
      (c3 : vmc)
      (MF03 : mf 0 d d3)
      (n : Z)
      (En : n = zlength inb)
      (ILEN : n <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3)
      (WM3 : wmono psegs m m3)
      (PR03 : presP F (winVP F) m m3)
      (NR : 0 <= n <= 8192)
      (J3P : d_prog d3 = d_prog d)
      (J3C : d_cfg d3 = d_cfg d)
      (J3F : d_fe d3 = d_fe d)
      (J3H : d_h d3 = d_h d)
      (J3T : d_t d3 = d_t d)
      (J3A : d_arena d3 = d_arena d)
      (J3B : d_blocks d3 = d_blocks d)
      (J3S : d_sched32 d3 = d_sched32 d)
      (J3N : d_alloc_n d3 = d_alloc_n d)
      (J3OB : d_out_bytes d3 = d_out_bytes d)
      (J3OW : d_out_written d3 = d_out_written d)
      (J3DG : d_digest d3 = d_digest d)
      (J3TE : d_terse d3 = d_terse d)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (BAND3 : PCONSTS_any F m3)
      (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (F31 : mv_prog c3 = ac_pay F)
      (F32 : mv_prog_len c3 = zlength (d_prog d3))
      (F33 : mv_pc c3 = d_pc d3)
      (F34 : mv_op_off c3 = d_op_off d3)
      (F35 : mv_frame_end c3 = d_fe d3)
      (F3rest : mv_cfg c3 = ac_cfg F /\ mv_cfg_len c3 = zlength (d_cfg d3) /\ mv_repeats c3 = d_repeats d3 /\ mv_terse c3 = zb (d_terse d3) /\ mv_step_max c3 = d_step_max d3 /\ mv_budget c3 = d_budget d3 /\ mv_steps c3 = d_steps d3 /\ mv_n_ok c3 = d_n_ok d3 /\ mv_n_liberr c3 = d_n_liberr d3 /\ mv_n_skip c3 = d_n_skip d3 /\ mv_saw_liberr c3 = zb (d_saw_liberr d3) /\ mv_last_rc c3 = d_last_rc d3 /\ mv_n_chk c3 = d_n_chk d3 /\ mv_n_fail c3 = d_n_fail d3 /\ mv_failed c3 = zb (d_failed d3) /\ mv_alloc_base c3 = d_alloc_base d3 /\ mv_out_bytes c3 = d_out_bytes d3 /\ mv_out_written c3 = d_out_written d3 /\ mv_digest c3 = d_digest d3 /\ mv_rng c3 = d_rng d3 /\ mv_live c3 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c3) /\ mv_bits c3 = d_bits d3 /\ mv_nbits c3 = d_nbits d3)
      (PC3 : d_pc d3 <= d_fe d3)
      (d4 : DS)
      (c4 : vmc)
      (Ec4 : c4 = set_pc c3 (u16_pc c3 P))
      (MF34 : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (d5 : DS)
      (KF5 : Z.b2z false = flag_val c4 P)
      (EF5 : flagD d4 = (false, d5))
      (c5 : vmc)
      (Ec5 : c5 = flag_vmc c4 P)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K4P : d_prog d4 = d_prog d3)
      (MF45 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (dl : Z)
      (Edl : dl = u16_val c3 P mod 16385)
      (h2 : list byte)
      (Eh2 : h2 = firstn 232 (skipn 8 hl))
      (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (l1 : list byte)
      (El1 : l1 = firstn 48 (skipn 8 loc))
      (SL1 : rw_cells psegs m (ac_sp F + 1160) [CB 48 l1])
      (T13 : zt_in_ok (d_t d3) = true)
      (T23 : zt_out_ok (d_t d3) = true)
      (T33 : zt_dict_ok (d_t d3) = true)
      (T43 : zt_win_ok (d_t d3) = true)
      (LA03 : list block)
      (p1' : bptr)
      (p2' : bptr)
      (p3' : bptr)
      (p4' : bptr)
      (A3' : Z)
      (A4' : Z)
      (j1' : list byte)
      (j2' : list byte)
      (j3' : list byte)
      (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1'])
      (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
      (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))])
      (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3'])
      (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3))
      (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3))
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (UB : 0 <= u16_val c3 P < 2 ^ 16)
      (z9 : word)
      (m5 : mem)
      (V5 : VAT psegs m5 (ac_sp F + 504) c5)
      (W45 : list (Z * Z))
      (EW45 : W45 = [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 1152, ac_sp F + 1160); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); ( ac_sp F - 16, ac_sp F)])
      (MU35 : munch W45 m3 m5)
      (WM35 : wmono psegs m3 m5)
      (SLW5 : rw_cells psegs m5 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)])
      (TWC : Z.land (flag_bits c4 P) 1 = 0 \/ Z.land (flag_bits c4 P) 1 = 1)
      (TWR : flag_val c4 P = 0 \/ flag_val c4 P = 1)
      (FV0 : flag_val c4 P = 0)
      (E5P : d_prog d5 = d_prog d3)
      (E5C : d_cfg d5 = d_cfg d3)
      (E5F : d_fe d5 = d_fe d3)
      (E5H : d_h d5 = d_h d3)
      (E5T : d_t d5 = d_t d3)
      (E5A : d_arena d5 = d_arena d3)
      (E5B : d_blocks d5 = d_blocks d3)
      (E5S : d_sched32 d5 = d_sched32 d3)
      (E5N : d_alloc_n d5 = d_alloc_n d3)
      (E5OB : d_out_bytes d5 = d_out_bytes d3)
      (E5OW : d_out_written d5 = d_out_written d3)
      (E5DG : d_digest d5 = d_digest d3)
      (E5TE : d_terse d5 = d_terse d3)
      (DLR : 0 <= dl <= 16384)
      (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil)))))))
      (DSThi : rw_cells psegs m5 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')])) [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))])
      (ALN5 : 0 <= d_alloc_n d5 < 2 ^ 31)
      (rcv : Z)
      (out : list Z)
      (dlen' : Z)
      (slen' : Z)
      (d6 : DS)
      (st6 : PState)
      (ms6 : machine_state)
      (PO : zc_postu d5 st (ac_lb F ++ LA3 ++ LBL3) m5 (ac_lo F) (ac_ab F) (A2 + 16) dl (ac_sp F + 264) 0 (Z_to_bv 64 P_UU_RET_UNC) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 n) z9 (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 2)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) rcv out dlen' slen' d6 st6 ms6),
    implM psegs ((znote ps_so set_so_ps (s "uncompress two=" ++ sdecZ 0 ++ s " in=" ++ udecZ n ++ s " used=" ++ udecZ n ++ s " rc=" ++ sdecZ rcv ++ nl);;; (if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s "  out") rcv out;;; keepD raw_malloc raw_free K_RAW out else ret ());;; ret (rc_okZ rcv)) d6) st6 (fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 2) r.1 r.2) st' (arm_postP librep hp F 2 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms6.
  Proof.
    intros F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P EP IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n En ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 Ec4 MF34 PC4 d5 KF5 EF5 c5 Ec5 REL5 WF5 K4P MF45 DI5 dl Edl h2 Eh2 SH2 l1 El1 SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 EW45 MU35 WM35 SLW5 TWC TWR FV0 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO.
    unfold zc_postu in PO. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
        destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                        & Answer).
        apply Output.receive in Answer.
        destruct Answer as (OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
        cbn [Output.length_fact] in EDL6.
        fold (zlength out) in OL, EDL6.
        rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
        (* ---- the D-state after the call: the tick counter only ---- *)
        pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
        destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
        assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
        assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45) as Xa; pose proof (mf_fe _ _ _ MF45) as Xb; clear - Xa Xb PC4; lia).
        assert (MF6 : mf 5 d d6).
        { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
          eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                            rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
        assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4; unfold flag_vmc; vmcbn; split; reflexivity).
        destruct EAR5 as [EAR5 EHV5].
        set (S2 := [(A2 + 16, A2 + 16400)]).
        assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
        { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by (clear - A16; lia);
          rewrite skipn_app, skipn_all2 by (clear - A16; lia); replace (length LA03 + 1 - length LA03)%nat with 1%nat by (clear - A16; lia); inlst). }
        assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
        assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold P_SAVES_OFF. repeat constructor; cbn; lia.
          - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
            unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X ALO; lia.
            + exfalso. exact (X0 eq_refl).
            + left. right. right. exact X. }
        Ltac zcx_outU := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
          [ | | exfalso; exact (HXZ0 eq_refl) | ].
        assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
        { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V5| left; unfold P_V_OFF; clear - ALO; lia|].
          rewrite vcells_size. unfold P_V_OFF, VSIZE.
          zcx_outU; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
        { unfold PDSL_STATICS in *.
          assert (SCC5 : rw_cells psegs m5 (AddrU.d_dsl_alloc_armed + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| subst W45; cbn; clear - CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
          cbn. zcx_outU; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
        assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
        { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
          { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35| rewrite cs8192O; subst W45; cbn; clear - B1 B4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192O; cbn; lia]|].
          rewrite cs8192O. zcx_outU; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
        assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                           [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
        { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
          cbn [cells_size csize Nat.add]. zcx_outU; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
        assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
        { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
          { rewrite ELA3 in ND. replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]) with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
            rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
            exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
          assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
          { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35| rewrite cs32768U; subst W45; cbn; clear - Y1 Y4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
          rewrite cs32768U. zcx_outU; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
        assert (SCR6 : scratch_ok m6 d6 LA3).
        { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
          exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
          split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
          split; [| exact J36].
          cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
          assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                              CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
            replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl)) by (zlen; clear - OL OB DLR; lia).
            exact DSThi6. }
          cbn [app] in DST6'.
          pose proof (rw_cells_merge3 m6 (A2 + 16) _ _ _ _ _ _ DST6') as X.
          assert (E16384' : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat)
            by (transitivity (Z.to_nat 16384); [clear - OL OB DLR; zlen; lia| vm_compute; reflexivity]).
          rewrite E16384' in X. exact X. }
        (* U: the DU constant band has three pieces (bands C, A, B): one disjointness fact each (DU PA_minv.pconsts_transport) *)
        assert (BAND6 : PCONSTS_any F m6).
        { pose proof (pconsts_transport F m3 m5 W45 BAND3 MU35 WM35 ltac:(subst W45; unfold P_BANDC_OFF; cbn; lia)
                        ltac:(subst W45; unfold P_BAND_OFF; cbn; lia) ltac:(subst W45; unfold P_BANDB_OFF; cbn; lia)) as (af5 & rp5 & PCC5 & PCA5 & PCB5).
          exists af5, rp5. unfold PCONSTS in *. split; [| split].
          - eapply rpres_rw_cells; [exact PR6| exact PCC5| left; unfold P_BANDC_OFF; clear - ALO; lia|].
            zcx_outU; cbn in HaZ; unfold P_BANDC_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCA5| left; unfold P_BAND_OFF; clear - ALO; lia|].
            zcx_outU; cbn in HaZ; unfold P_BAND_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCB5| left; unfold P_BANDB_OFF; clear - ALO; lia|].
            rewrite const_cellsB_size. zcx_outU; cbn in HaZ; unfold P_BANDB_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (MC6 : MINVC F d6 st6 m6 c5).
        { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
            first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                  | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                  | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                  | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                  | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
        assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold armXW, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
            repeat (apply Forall_cons;
              [ first [ (right; cbn; clear - ALO; lia)
                      | (left; cbn; intros aZ HaZ; first [ (right; clear - HaZ; lia) | (left; unfold armX; left; clear - HaZ ALO; lia) ]) ] |]).
            apply Forall_nil.
          - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
            unfold zcX, armXW, armX, S2. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X; unfold P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; lia.
            + exfalso. exact (X0 eq_refl).
            + left. right. right. exact X. }
        assert (PR06 : presP F (W2u F) m m6).
        { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
          exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
        (* U: the line band's tail (the 232 bytes after the dlen word), the rest of the locals, the slen word, sc_out's cell, at m6 *)
        assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SC36 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SB0c| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SL16 : rw_cells psegs m6 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SL1| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SLW6 : rw_cells psegs m6 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
        { eapply rpres_rw_cells; [exact PR6| exact SLW5| left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia]. }
        assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
        (* ==== +0x2234: back from uncompress: the note's arguments; the note ==== *)
        rewrite (ret_pc_even P_UU_RET_UNC) by (unfold P_UU_RET_UNC; cbn; lia).
        apply implM_prefix'.
        eapply (uu2_s2u _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 rcv) m6 FR6 fc6).
        apply evt_done.
        rewrite FV0.
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
        assert (NR64 : 0 <= n < 2^64) by lia.
        assert (R00 : -2^31 <= 0 < 2^31) by lia.
        unfold P_UU_FMT.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_uncompress_two _ [PA_i 0; PA_lu n; PA_lu n; PA_i rcv] AddrU.a_target_run_68 [] []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
            | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [args_static_r2 arg_static_r2 app]; split; [li17 R00|]; split; [luU NR64|]; split; [luU NR64|]; split; [li17 RCR| exact I]
            | unfold nl; apply zline_uncompress; lia
            | vm_compute; reflexivity
            | clear - A16; line_len
            | clear - A16; line_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - A16; lia
            | clear - OB6; lia
            | exact FC6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
        set (ln1 := s"uncompress two=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - A16; line_len).
        pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7).
        assert (DI7 : dinv (vnote_d_r2 true ln1 d6)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
        assert (MF7 : mf 6 d (vnote_d_r2 true ln1 d6)).
        { replace 6 with (5 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
        set (d7 := vnote_d_r2 true ln1 d6) in *.
        assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
        rewrite (ret_pc_even P_UU_RET_NOTE) by (unfold P_UU_RET_NOTE; cbn; lia).
        (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
        { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SC37 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rw_cells_transport; [exact SC36| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SL17 : rw_cells psegs m7 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rw_cells_transport; [exact SL16| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SLW7 : rw_cells psegs m7 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
        { eapply rw_cells_transport; [exact SLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
        assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
        { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
          clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
        assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (subst d7; rewrite O7; clear - OB6 LL1; lia).
        assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
        (* ==== +0x2258: rc != 0 or dlen' > 16384: the snez at +0x23d8 | else the report ==== *)
        apply implM_prefix'. unfold wz.
        eapply (uu2_s3 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact RCR| exact DLR'| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
        * (* ===== no report: DSL_LIBERR (rc != 0) or DSL_OK with an over-long output ===== *)
          intros NRZ.
          destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
            apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
          apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
          destruct (hn_band_of_partsU F m7 (Z_to_bv 64 dlen') h2 DL7 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH27)) as [hl7 HN7].
          destruct (loc_band_of_partsU F m7 (Z_to_bv 64 n) l1 SLW7 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL17)) as [loc7 LC7].
          pose proof (pscratch_W2u F m m7 scr sc2 AOK SB0 SB0b PR07 (ex_intro _ sc3 SC37) (ex_intro _ hl7 HN7) (ex_intro _ loc7 LC7)) as PSCR7.
          assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR07]).
          assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          eapply (tailU F d d7 m m7 st7 _ (rc_okZ rcv) FR7 fc7 rcv); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | exact RCR
                | exact RCB | exact MC7 | exact PSCR7 | exact PRA7 | exact DI7 | exact AF7 | exact FRM7 | idtac ].
        * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_RAW, sc_out, dlen'), DSL_OK ===== *)
          intros R0 DLE. subst rcv.
          destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
              change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
          apply evt_done. unfold P_UU_OUT.
          apply implMD_bind_assoc17.
          specialize (EDL6 eq_refl). subst dlen'.
          assert (OLR : 0 <= zlength out <= 16384) by lia.
          eapply implMD_bind.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrU.a_target_run_20 (A2 + 16) 0 []);
              [ exact AOK | exact MC7 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
              | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
              | vm_compute; reflexivity
              | cbn; lia
              | lia
              | exact OB | exact OUTB7 | clear - G1; lia | clear - G1 G4 G5 AH OLR; zlen; lia
              | exact OB7
              | exact FRM7 ]. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
          cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
          rewrite (ret_pc_even P_UU_RET_REP) by (unfold P_UU_RET_REP; cbn; lia).
          set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
          assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
          set (d8 := vnote_d_r2 true ln2 d7) in *.
          pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
          assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
          assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
          assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
          assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
          { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SC38 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
          { eapply rw_cells_transport; [exact SC37| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SL18 : rw_cells psegs m8 (ac_sp F + 1160) [CB 48 l1]).
          { eapply rw_cells_transport; [exact SL17| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SLW8 : rw_cells psegs m8 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
          { eapply rw_cells_transport; [exact SLW7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OLR. lia. }
          pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
          (* ==== +0x2280: keep(V, K_RAW, sc_out, dlen') ==== *)
          apply implM_prefix'. unfold wz.
          eapply (uu2_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact DLR'| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
          apply evt_done. unfold P_UU_RET_KEEP.
          pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
          assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
          assert (EA2 : A2'' = A2).
          { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
            rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
          subst A2''. clear X5.
          change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
          eapply implMD_bind.
          { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_RAW out (A2 + 16) (pp2, A2, 16400));
              [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
              | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
              | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
              | left; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
              | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
              | cbn [blk_addr fst snd]; lia
              | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
              | vm_compute; reflexivity
              | exact FRM8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
          cbn [snd] in MC9, DI9, MF9.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
          destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH28)) as [hl8 HN8].
          destruct (loc_band_of_partsU F m8 (Z_to_bv 64 n) l1 SLW8 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL18)) as [loc8 LC8].
          assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
          assert (SC39 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SC38| exact PR9| clear - A16; lia| cbn; clear - AAB AB47; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
          assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
          pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB0b PR09 (ex_intro _ sc3 SC39) (ex_intro _ hl8 HN9) (ex_intro _ loc8 LC9)) as PSCR9.
          assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
          assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
          assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
          assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          rewrite (ret_pc_even P_UU_RET_KEEP) by (unfold P_UU_RET_KEEP; cbn; lia).
          eapply (uu2_s4r _ m9 FR9 fc9).
          eapply (tailU F d d9 m m9 st9 c9 (rc_okZ 0) FR9 fc9 0); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | (clear - A16; lia)
                | exact RCB0 | exact MC9 | exact PSCR9 | exact PRA9 | exact DI9 | exact AF9 | exact FRM9 | idtac ].
  Qed.



  Theorem uncompress_U : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    (* U: five scratch bands *)
    destruct PSCR as ((scr & SB0) & (sc2 & SB0b) & (sc3 & SB0c) & (hl & SB1) & (loc & SB2)). unfold P_S_OFF, P_LOCALS_OFF in SB1, SB2.
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI0 SCCr]. cbn [cells_size csize Nat.add] in SCCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCCr) as [SO0 _]. cbn [cells_size csize Nat.add] in SO0.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO0 by lia.
    clear SCCr.
    (* ---- the model: split off the accounting; the arm's own step is op_uncompress ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 2%N d) with (zstepD 2%N d).
    rewrite Z2. unfold ZArmsGen.op_uncompress.
    unfold arm_regsP. rewrite <- P_UU_ENTRY_arm. unfold wz in *.
    (* ==== t <- zget: both scratch buffers present ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.implMD_pure_bind.
    cbn [fst snd]. rewrite T1, T2. cbn [negb andb].
    (* ==== +0xbe4: the two NULL tests (never taken), stage_bytes's call ==== *)
    apply implM_prefix'.
    eapply (uu2_s0 _ (ac_sp F) (A1 + 16) (A2 + 16) m FR fc);
      [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| clear - B1 B4 AH; lia| clear - G1 G4 AH; lia| exact MEMI| exact SI0| exact SO0| | |].
    - intros Z0. exfalso. clear - Z0 B1. lia.
    - intros _ Z0. exfalso. clear - Z0 G1. lia.
    - intros _ _. apply evt_done.
      (* ==== inb <- stage SC_IN K_ZBUF (the DU stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d st m c (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR fc);
          [ exact AOK | exact MI | exact DI | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI0
          | clear - B1 B4 AH; lia | right; reflexivity
          | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K03 & MF03 & DI3
                       & ILEN & IBY & SRCB3 & MU3 & WM3 & PR03).
      rewrite (ret_pc_even P_UU_RET_STAGE) by (unfold P_UU_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); zlen; lia).
      pose proof K03 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (F31 & F32 & F33 & F34 & F35 & F3rest).
      set (P := to_bytes (d_prog d)) in *.
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P).
      { rewrite F31. unfold u8ro. subst P. rewrite <- J3P. exact PAY3. }
      assert (PRE3' : u8_pre (ac_sp F + 504) c3 P) by (subst P; rewrite <- J3P; exact PRE3).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF03); pose proof (mf_fe _ _ _ MF03); lia).
      assert (FOK3 : flag_ok c3).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      (* ==== dl <- dsl_bounded Lz SC_OUT ;; two <- dsl_flag (the model) ==== *)
      eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
      pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c3 REL3 WF3) as (BB & REL4 & WF4 & K34).
      rewrite J3P in BB, REL4. fold P in BB, REL4.
      destruct (boundedD SC_OUT d3) as [dlN d4] eqn:EB4. cbn [fst snd] in BB, REL4, WF4, K34 |- *.
      set (c4 := set_pc c3 (u16_pc c3 P)) in *.
      pose proof (boundedD_prstep SC_OUT d3) as PS4. rewrite EB4 in PS4. cbn [snd] in PS4.
      pose proof (prstep_mf _ _ PS4 PC3) as MF34.
      assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
      pose proof (prstep_dinv _ _ PS4 PC3 DI3) as DI4.
      eapply (implMD_run_bind OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_flag OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.flagD);
        [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.dsl_flag_run|].
      pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (KF5 & REL5 & WF5 & K45).
      pose proof K34 as (K4P & _). rewrite K4P, J3P in KF5, REL5. fold P in KF5, REL5.
      pose proof (flagD_mf d4 PC4) as MF45. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.flagD_dinv d4 DI4) as DI5.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.flagD d4) as [two d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K45, MF45, DI5 |- *.
      set (c5 := flag_vmc c4 P) in *.
      assert (EDL : Z.of_N dlN = u16_val c3 P mod 16385) by (rewrite BB; unfold bounded_val, cap_clamp; reflexivity).
      assert (FOK4 : flag_ok c4) by (subst c4; unfold flag_ok in *; vmcbn; exact FOK3).
      pose proof (u16_pre_next (ac_sp F + 504) c3 P PRE3') as PRE4. fold c4 in PRE4.
      (* U: the dlen word SPF+264 (the head of the line band) and the slen word SPF+1152 (the head of the locals band) *)
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
      cbn [mk_CB_cells app] in SBs.
      lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h0 [CB 232 h2] SBs) as SBw.
      cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
      set (w264 := zjunk _) in SBw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [DLW SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
      replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
      clear SBw.
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 1152) [] 56 loc [] [8; 48]%nat SB2 ltac:(reflexivity)) as SLs.
      cbn [mk_CB_cells app] in SLs.
      lazymatch type of SLs with rw_cells _ _ _ (CB 8 ?a :: CB 48 ?b :: _) => set (l0 := a) in SLs; set (l1 := b) in SLs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 1152) [] 1 l0 [CB 48 l1] SLs) as SLw.
      cbn [zcells zjunks app map firstn skipn] in SLw. clear SLs.
      set (w1152 := zjunk _) in SLw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SLw) as [SLW SL1]. cbn [cells_size csize Nat.add] in SL1. change (Z.of_nat 8) with 8 in SL1.
      replace (ac_sp F + 1152 + 8) with (ac_sp F + 1160) in SL1 by lia.
      clear SLw.
      assert (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]).
      { eapply rw_cells_transport; [exact DLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SLW3 : rw_cells psegs m3 (ac_sp F + 1152) [C8 (Z_to_bv 64 w1152)]).
      { eapply rw_cells_transport; [exact SLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      assert (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      (* the scratch blocks as m3's invariant names them: the same sc_in / sc_out payloads (the statics' cells) *)
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI3' SCC3r]. cbn [cells_size csize Nat.add] in SCC3r.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3r) as [SO3' _]. cbn [cells_size csize Nat.add] in SO3'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO3' by lia. clear SCC3r.
      assert (IN1L3 : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      assert (IN2L3 : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (B1' & B2' & B3' & B4' & B5'). cbn in B1', B2', B3', B4', B5'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (G1' & G2' & G3' & G4' & G5'). cbn in G1', G2', G3', G4', G5'.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_eqO _ _ _ _ SIN3 SI3') as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - B1 B4 B1' B4' AH; lia). clear - E; lia. }
      assert (A2E : A2' = A2).
      { pose proof (rw_cells_C8_eqO _ _ _ _ SOU3 SO3') as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - G1 G4 G1' G4' AH; lia). clear - E; lia. }
      subst A1' A2'. clear SI3' SO3'.
      pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ _ HP3 ELA3 ltac:(apply in_or_app; right; right; right; left; reflexivity)) as D12. cbn in D12.
      pose proof (u16_bounds (mv_frame_end c3) P (mv_pc c3) ltac:(destruct PRE3' as (_ & _ & _ & _ & _ & X & _); exact X)) as [UB _].
      fold (u16_val c3 P) in UB.
      (* ==== +0xc10: U: the two dsl_u8 calls, the mod, dlen and slen stored, at dsl_flag's entry (uu2_s1) ==== *)
      apply implM_prefix'. unfold wz.
      eapply (uu2_s1 _ (ac_sp F) n c3 P (Z_to_bv 64 w264) (Z_to_bv 64 w1152) m3 FR fc);
        [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| clear - NR; lia| unfold P_V_OFF in V3; exact V3| exact PB3| exact MEMI3| exact PRE3'
        | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | exact DLW3 | exact SLW3 |].
      intros m4 z9 z11' z12' z13' V4 PB4 MI4 DLW4 SLW4 MU34 WM34. fold c4 in V4.
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU34| exact WM34| cbn; lia]).
      (* ==== U: two <- dsl_flag: the site dsl_flag_spec_r2 at sp = SPF (writes V's cursor / bits / nbits and 16 bytes below sp) ==== *)
      eapply evt_cut.
      { eapply (dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) c4 P (ac_lo F) m4 FR fc);
          [ exact V4 | subst c4; vmcbn; exact PB4 | exact MI4 | exact PRE4 | exact FOK4 | exact ST4 | lia | lia
          | subst c4; vmcbn; rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia ]. }
      intros ms5 PO5. unfold dsl_flag_post in PO5.
      destruct PO5 as (x1f & x11f & x12f & x13f & m5 & -> & MU45f & WM45f & MI5 & V5 & PB5 & ST5f).
      fold c5 in V5.
      rewrite (ret_pc_even P_UU_RET_FLAG) by (unfold P_UU_RET_FLAG; cbn; lia).
      set (W45 := [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 1152, ac_sp F + 1160);
                   (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)]).
      assert (MU45 : munch W45 m4 m5) by (eapply munch_weaken; [| exact MU45f]; unfold sub_fp, W45; cbn [outside]; intros; lia).
      assert (MU35 : munch W45 m3 m5).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, W45. cbn [outside]. intros; lia. }
      assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45f]).
      assert (DLW5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (u16_val c3 P mod 16385))])
        by (eapply rw_cells_transport; [exact DLW4| exact MU45f| exact WM45f| cbn; lia]).
      assert (SLW5 : rw_cells psegs m5 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)])
        by (eapply rw_cells_transport; [exact SLW4| exact MU45f| exact WM45f| cbn; lia]).
      assert (SIN5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIN3| exact MU35| exact WM35|]. unfold PDSL_STATICS, W45. cbn. clear - CE ALO AL AH. lia. }
      assert (SOU5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOU3| exact MU35| exact WM35|]. unfold PDSL_STATICS, W45. cbn. clear - CE ALO AL AH. lia. }
      (* ---- the facts the library call needs at m5 (11-15 l.259-295, the window W45 of the UBSan walk) ---- *)
      assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
      assert (PAD0 : bytes_at psegs m3 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])).
      { destruct (arena_chain_cellU _ _ _ _ _ _ _ CH3 IN1) as (nx & CC).
        pose proof (proj1 (rw_cells_app psegs m3 A1 [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
        change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
        pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
        replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
          by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
        apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
        replace (A1 + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A1 + 16 - 4) in ZB2 by (cbn; clear; lia).
        exact ZB2. }
      assert (SI0' : scr_ivs LA3 []) by (intros iv []).
      assert (WA35 : warm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) []).
      { subst W45. unfold P_SAVES_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
        apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
      pose proof (RHEAP_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35) as HP5.
      pose proof (allocinj_cells_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3) as AEF5.
      pose proof (errno_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3) as ERR5.
      pose proof (rauxv_ok_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(unfold P_SAVES_OFF; lia) AUX3) as AUX5.
      pose proof (prelro_cells0_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3) as UR5.
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by exact ST5f.
      assert (SRC5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact SRCB3| exact MU35|]; subst W45; rewrite to_bytes_length; cbn; zlen;
          repeat split; try exact I; clear - B1 B4 CE ALO AL AH ILEN; lia. }
      assert (PAD5 : bytes_at psegs m5 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])).
      { eapply bytes_at_transport; [exact PAD0| exact MU35|]. subst W45; cbn; repeat split; try exact I; clear - B1 B4 CE ALO AL AH; lia. }
      assert (DST5 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
      { eapply rw_cells_transport; [exact J23| exact MU35| exact WM35| rewrite cs16384O; subst W45; cbn; clear - G1 G4 CE ALO AL AH; lia]. }
      (* ==== +0xc68: U: the call's arguments, then uncompress (two = 0) or uncompress2 (two = 1) (uu2_s1b) ==== *)
      pose proof (land1_casesU (flag_bits c4 P)) as TWC.
      assert (TWR : flag_val c4 P = 0 \/ flag_val c4 P = 1) by (unfold flag_val; exact TWC).
      eapply (uu2_s1b _ (ac_sp F) (flag_val c4 P) (A1 + 16) (A2 + 16) m5 FR fc);
        [ clear - CE AL ALO AH; lia | clear - AAB AB47; lia | exact TWR | clear - B1 B4 AH; lia | clear - G1 G4 AH; lia | exact MI5 | exact SIN5 | exact SOU5 | | ].
      + (* ===== two = 0: uncompress(sc_out, &dlen, sc_in, n) ===== *)
        intros FV0.
        assert (TW0 : two = false) by (rewrite FV0 in KF5; destruct two; [cbv [Z.b2z] in KF5; discriminate KF5| reflexivity]).
        subst two. cbv beta iota.
        apply evt_done.
        rewrite EDL.
        assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
        pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
        assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
        set (dl := u16_val c3 P mod 16385) in *.
        assert (DLR : 0 <= dl <= 16384) by (subst dl; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
        assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
          by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
        pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
        pose proof (vw_alloc_n _ WF5) as ALN5.
        (* ==== uncompress (the DU zc site, callee level, sp = SPF, &dlen = SPF+264) ==== *)
        eapply implMD_bind.
        { eapply ((zc_uncompress zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (ac_sp F + 264) (A1 + 16) dl inb (firstn (Z.to_nat dl) j2') errv3);
            rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
            first [ exact UR5 | exact PAD5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                  | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
          all: try (unfold ZC_STACK_U; clear - ALO; lia).
          all: try (clear - AAB AB47; lia).
          all: try (clear - A16; Z.div_mod_to_equations; lia).
          all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
          all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
          all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
          all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO CE AL; lia).
          all: try (clear - D12 NR DLR; lia).
          all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
          all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
          all: try (clear - G4 DLR CE AL ALO AAB; lia).
          all: try (clear - B4 NR CE AL ALO AAB; lia).
          all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
          all: fail "zside". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO.
        exact (uncompress_tailU F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P eq_refl IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n eq_refl ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 eq_refl MF34 PC4 d5 KF5 EF5 c5 eq_refl REL5 WF5 K4P MF45 DI5 dl eq_refl h2 eq_refl SH2 l1 eq_refl SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 eq_refl MU35 WM35 SLW5 TWC TWR FV0 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO).
      + (* ===== two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) ===== *)
        intros FV1.
        assert (TW1 : two = true) by (rewrite FV1 in KF5; destruct two; [reflexivity| cbv [Z.b2z] in KF5; discriminate KF5]).
        subst two. cbv beta iota.
        apply evt_done.
        rewrite EDL.
        assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
        pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
        assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
        set (dl := u16_val c3 P mod 16385) in *.
        assert (DLR : 0 <= dl <= 16384) by (subst dl; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
        assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
          by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
        pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
        pose proof (vw_alloc_n _ WF5) as ALN5.
        (* ==== uncompress2 (the DU zc site, callee level, sp = SPF, &dlen = SPF+264, &slen = SPF+1152) ==== *)
        eapply implMD_bind.
        { eapply ((zc_uncompress2 zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (ac_sp F + 264) (A1 + 16) (ac_sp F + 1152) dl inb (firstn (Z.to_nat dl) j2') errv3);
            rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
            first [ exact UR5 | exact PAD5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                  | exact DSTlo | exact DLW5 | exact SLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
          all: try (unfold ZC_STACK_U; clear - ALO; lia).
          all: try (clear - AAB AB47; lia).
          all: try (clear - A16; Z.div_mod_to_equations; lia).
          all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
          all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
          all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
          all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO CE AL; lia).
          all: try (clear - D12 NR DLR; lia).
          all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
          all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
          all: try (clear - G4 DLR CE AL ALO AAB; lia).
          all: try (clear - B4 NR CE AL ALO AAB; lia).
          all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
          all: fail "zside". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO.
        exact (uncompress2_tailU F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P eq_refl IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n eq_refl ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 eq_refl MF34 PC4 d5 KF5 EF5 c5 eq_refl REL5 WF5 K4P MF45 DI5 dl eq_refl h2 eq_refl SH2 l1 eq_refl SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 eq_refl MU35 WM35 TWC TWR FV1 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO).
  Qed.

  (** THE SEGMENT:                's U_A02_stmt (= arm_stmtPxB 2), from uncompress_U by the x form and the budget lift
      (sites/du/ArmBud_r2.arm_stmtPxB_of0,    ) *)
  Theorem U_A02_stmt_proof : U_A02.U_A02_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A02.U_A02_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N); [| exact BK2| exact BKK2].
    apply arm_stmtPx_of. exact uncompress_U.
  Qed.
End ArmU2.
