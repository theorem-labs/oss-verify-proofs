(*                       target_run segment U_A18 = ARM 18 (inf_header) on the frozen r2 build          (UBSAN pin            
           , lps         ): proof of D17b/DU/Tr2/Seg/U_A18.U_A18_stmt (arm_stmtPxB 18 over D17b/DU/Tr2/ArmStmtP).
   Route: the 11-15 plain proof w2 D17b/DP/Sp/P_infhdrO.v (Section Arm18O, infhdr_O; plain-tactic source), with the r2 UBSan
   offsets, frame (V = SPF + 504, hn @264, the op index saved @144) and register roles (op in s5, rc in s10); the machine
   pieces are SegUA18.U_A18_walk (uih_s0 .. uih_s16, uih_x). Composition after the published UBSan arms U_A23 (want_inf with
   the hn word, a zalloc grant, the exit helper) and U_A19 (the dsl_u8 reads, the note).
   Step map 11-15 -> here: WI -> want_inf_site_stmtO_r2; ZIH/ZIE/ZIN/ZIC (inlined zallocs) -> zalloc_siteA_r2 (dsl_zalloc is
   called on UBSan) with LR_ARENA; the six inline operand bytes -> six dsl_u8 calls (U_u8.dsl_u8_spec); HDNEW + IBPUT + ZI_GH +
   HEAD_PUT_SYNC + the PINX note + SETIHDR -> igethdr_siteO_r2 (sites/du,        form) and its two closes; note_siteG ->
   note_siteG_r2 at the site's representation; ACCT -> acct_post_generic_r2. *)
(* ======================================================================================================= *)
(** ** PART 1: the machine pieces (         's walk, built alone as src/U_A18_walk.v), under ITS OWN imports  *)
(**    only (first in the file: the arm's later imports add rewrite hints that change what zstep leaves)       *)
(* ======================================================================================================= *)
(*                       the machine pieces of ARM 18 (OP_INF_HEADER) INLINED in target_run on the r2 UBSAN pin (           
   ubsan         , driver         , lps         ), entry P_ARM_ENTRY 18 = target_run+0x1388. Port by symbol + offset of the
   11-15 plain pieces (w2 D17b/DP/Sp/P_infhdrO_head.v oih_s0, P_infhdrO_grant.v, P_infhdrO_rd.v, P_infhdrO_opt.v oih_s4 ..,
   P_infhdrO_tl.v oih_s11 .. oih_s13) to the r2 UBSan frame (D17b/DU/Tr2/PSpFrame: frame 1312, V @504, hn @264, band A
   statics @136, band B FNV basis @224, the op index saved at @144). In the r2 UBSan pin dsl_u8 and dsl_zalloc are CALLED
   (the 11-15 plain image inlined them), dsl_bounded is inlined as two dsl_u8 calls and the mod; the gz_header is the
   payload dsl_zalloc returns. Read off              ubsan target_run (dis/target_run.dis), 161 own instructions
   (                     ), exits target_run+0x2944 (P_ACCT, the shared accounting tail) and the UBSan trap target_run+0x2c80
   (shown not taken):
     +0x1388 sd zero,264(sp) ; a0 = V ; a1 = &hn ; jal want_inf                                              (uih_s0)
     +0x1398 li s10,2 ; bnez a0 ; [j +0x256c] ; mv s7,a0 ; a0 = V ; li a1,80 ; jal dsl_zalloc                (uih_s1)
     +0x13b4 bnez a0 ; [j +0x256c] ; mv s4,a0 ; sd s5,144(sp) ; a0 = V ; jal dsl_u8                          (uih_s2)
     +0x13cc mv s0,a0 ; a0 = V ; jal dsl_u8                                                                  (uih_s3)
     +0x13d8 s1 := (b0 + 256 b1) % 257 (C257 = a_target_run_40) ; a0 = V ; jal dsl_u8                         (uih_s4)
     +0x1408 mv s2,a0 ; +0x1414 mv s6,a0 ; +0x1420 mv s3,a0 (each then a0 = V ; jal dsl_u8)                  (uih_s5 .. s7)
     +0x142c mv s8,a0 ; bnez s1 ; [j +0x23f8: li s0,0] ; a0 = V ; mv a1,s1 ; jal dsl_zalloc                  (uih_s8)
     +0x1444 mv s0,a0 ; j +0x23fc                                                                             (uih_s9)
     +0x23fc s6 := (b2 + 256 b3) % 129 (C129 = a_target_run_71 into s5) ; beqz s6 ; [+0x243c li s2,0] ;
             a0 = V ; mv a1,s6 ; jal dsl_zalloc                                                               (uih_s10)
     +0x2434 mv s2,a0 ; j +0x2440                                                                             (uih_s11)
     +0x2440 s8 := (b4 + 256 b5) % 129 ; beqz s8 ; [+0x2478 li s3,0] ; a0 = V ; mv a1,s8 ; jal dsl_zalloc     (uih_s12)
     +0x2470 mv s3,a0 ; j +0x247c                                                                             (uih_s13)
     +0x247c the UBSan alignment guard on s4 ; the maxima (0 where the buffer is NULL) ; the six header stores ;
             jal inflateGetHeader(s7, s4)                                                                     (uih_s14)
     +0x24d8 mv s7,a0 ; the note's arguments (WB_OF hn, emax, nmax, cmax, rc ; a_target_run_72) ; jal dsl_note (uih_s15)
     +0x2504 beqz s7 ; [rc <> 0: li s10,1 ; ld s8,136(sp)] ; [rc = 0: li s10,0 ; the ihdr record at statics+40]
             ; li s11,1 ; s6 = sp+696 ; ld s3,224(sp) ; ld s5,144(sp)                                          (uih_s16)
     +0x256c li s7,255 ; li s4,8 ; j +0x2944                                                                  (uih_x)
   The 11-15 pieces proved clang's [(l + 256 h) % d] by an exhaustive vm_compute over the 65536 byte pairs (P_infhdrO_opt.v
   modIH); here it is proved symbolically (lor_shl8, mulhu_div257 / mulhu_div129: the multiply-high constant is
   (2^64 + 256) / 257 resp. (2^64 + 2) / 129), so that no sentence takes over 2 s (RULING    ).
   RAW MACHINE LEVEL: no model, no invariant, no Section. Image-dependent (D17b/DU/AddrU, DUImg, Tr2/PSpFrame of w2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A18_proof () := KReplay.lz_vm "#$[$I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!v0:5!ux$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=powC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib3Mem7mem_invC:!sjU4D17b2DU5DUImg5psegs!w925Logic3and!xd@Z!vW@t!uW[4Exec3ev!sg\6MState2MS!sh[5Frame3mkRC!{~@7Z_to_bvC<!wN]3Tr23Seg;U_A18_proof;U_IH_RET_U3!w%<6modulo!y{=mulK!|ZC2!vA[8PropExec7seg_romC!yZ78eq_ind_r!t5d6v_slli!wVA;bv_unsignedK!#5$C1!ssAD!xK&_obligation_1!|882eq00!wn=shift!wQ3!s`,1!v:[7ZBridgeBinr64!uo+_lit!syc6zr_lit!yU<4list01I4!uj&9micromega:ZM!s1';!v#%!tM$!#9v-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#;W-!sF81!t@A=!t@0C!{<<4find!#@v@3Sem5alu64K!sN@5Instr5aluop03!#ArH4zext!#7Zc8alu!#7\$!sp[StepFast;sf_evt_step!udHinstr09K!udItree02!sSO1!#<HC1C!#I-X:fetch_word!z%B2!t0Z8is_ecall!{Q=prod00I!w0M!{}>!sr$1!z6BDecodeC:d!s-$_any!yJd8sf_congTK!vEY>!#MW&result!#=>\!#Aa+v_auipc!#?^@9bv_!#=`$!#Gh[!uy$!#>N'!#@V&add_r!tJA6!sM%!#3'Isext!uBEconca!#3Sd7b!v[%!~]N2!#ELfaddi!|wZ=ov_read_bytes!|0<3nat!#;|=!sE$!#F&A:bv_extract!#TU?!#4CK6BvBase@le!u3%_to_wor!zQ\5Image>ro_cells_image!#E5A2!t;a:ro!u2&b!#E2?!#ASE!#NC=of_natC!#8\;length!~$`8!vT'I!v-[Cells4cell00K!skf5C!sk`6c!w^$!sk[2FP9bv_lit_eq!vx`@!zN+!}]$!#4T\!uN%7cell_atI!~%@0!t3a5csize!sj[3Mem2wa!vT`D!#9P6!#6ic9b_adds!#EN^!#>8&<sf_load_goal!#8~M6!sRHmsize04!ttd?sf_install!t|$!#BL@3Sem4core00K!sOJ1!#=]H9bvmap_se!w?e7sf_refl!x{d4v_or!#]p<lo!#\?[!#aS%A!#X|-_wrap!#M[M9!uVd6alu_or!zZN:!tB[!#Zq/!vV]!sm':zr_mod!#Hp_!#`b-rli!#^xA!xv>sub!uFeb_shl_shr!#cH75proj1!y3N7!v5d!#S=$r!#S=]!#K7,mulhu!#VGD7mul_div!#5XHulop!#5X]!tm+m!tm%!{mNB!tCd5v_sub!x?N!#jAe!x?$!tCJ!u^%8!toN1!#kA;trans!zNiaddi!#6ra;lit_add!#h$$!v%L3!#:5c:sf!v%%MR!srd!#VT&1!spd7sf_btgt!#55<div!sC<7div_mod!#gOE7!#eGH!#oB85False!#oE==mod_pos_bound!t~AposK!#dM?!#mI/3!u-D5Psatz06!sOK2!tLN!sRO1!#Po?3!wjF!#jvE5!u\K4!sr>3Pol!#cC-!#}k5!tYF4!#{7r8lor_shl8!uZK!v'L7!zP<9mod_small!uDs<mulhu_div257!t's=lor_byte!vN$!#8I76!#|d$!$#|}!$-v=opp!$,mV6Common7PrintfL<!s-%_convs>udec_len!#3jA>pow_pos_nonneg!#4~74Tru!#4}>:pow!sf&!u=s8!u='!t#sDpct_d!s2$!vD-!t3e=!t3&pieces>!t41!u;s@hex_digits_len6!#E5W4Spec6Prelim7z!#_b%!twmmodel:!tw,!w&nz!u{$<hex8_count3!|r>max!uLnlines=renders_intro!t+nzfmts@ZF_inf_header_wbI!w[r4parg00K!s}x2!s}y3!#g\;3a!#6C_3Dsl8DslBytes1!#BQ+7Strings6!s-%6s!s,$!#@x,!sG'5Ascii5ascii!#@k,!sf:1!tyk5sdecZ!stlu!stb!#5]8A!#5],!s8%!#5`r;udec!t&u!z8$Bp!uB/_loop!t1s;!v9-!|Gs3dir!z-`!w787ppl_nul!s~xlit!s~s6lit_ok!#8n;8max_spec!$?T8or!#nBX!ta&5FmtFp7INT_MAX!uRs>!yT-_d'!#KRD6!tPs8ppl!s0$I!z{w0!|}s9parse_dir!#9E;4negb!#?4<eqb!vbs=!x4/u!uis=!#4s/!$;K'5Lists4List6!$,K%!uMrC!s}%_!#8Q$!#8LxB!t2&!#8S-!uX6:!sM&app".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_IH_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1388)).     (** = P_ARM_ENTRY 18 *)
Definition U_IH_RET_WI : Z := (addr! (AddrU.f_target_run + 0x1398)).    (** ra of the jal want_inf *)
Definition U_IH_RET_Z0 : Z := (addr! (AddrU.f_target_run + 0x13b4)).    (** ra of the header's jal dsl_zalloc *)
Definition U_IH_RET_U1 : Z := (addr! (AddrU.f_target_run + 0x13cc)).    (** ra of operand byte 0's jal dsl_u8 *)
Definition U_IH_RET_U2 : Z := (addr! (AddrU.f_target_run + 0x13d8)).
Definition U_IH_RET_U3 : Z := (addr! (AddrU.f_target_run + 0x1408)).
Definition U_IH_RET_U4 : Z := (addr! (AddrU.f_target_run + 0x1414)).
Definition U_IH_RET_U5 : Z := (addr! (AddrU.f_target_run + 0x1420)).
Definition U_IH_RET_U6 : Z := (addr! (AddrU.f_target_run + 0x142c)).    (** ra of operand byte 5's jal dsl_u8 *)
Definition U_IH_RET_Z1 : Z := (addr! (AddrU.f_target_run + 0x1444)).    (** ra of the extra buffer's jal dsl_zalloc *)
Definition U_IH_MOD1 : Z := (addr! (AddrU.f_target_run + 0x23fc)).      (** nm := u16 % 129 *)
Definition U_IH_RET_Z2 : Z := (addr! (AddrU.f_target_run + 0x2434)).    (** ra of the name buffer's jal dsl_zalloc *)
Definition U_IH_MOD2 : Z := (addr! (AddrU.f_target_run + 0x2440)).      (** cm := u16 % 129 *)
Definition U_IH_RET_Z3 : Z := (addr! (AddrU.f_target_run + 0x2470)).    (** ra of the comment buffer's jal dsl_zalloc *)
Definition U_IH_FILL : Z := (addr! (AddrU.f_target_run + 0x247c)).      (** the alignment guard, the header's fields *)
Definition U_IH_RET_GH : Z := (addr! (AddrU.f_target_run + 0x24d8)).    (** ra of the jal inflateGetHeader *)
Definition U_IH_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2504)).  (** ra of the jal dsl_note *)
Definition U_IH_X : Z := (addr! (AddrU.f_target_run + 0x256c)).         (** li s7,255 ; li s4,8 ; j P_ACCT *)
Definition U_IH_FMT : Z := AddrU.a_target_run_72.   (** "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n" *)
Definition U_IH_C129V : Z := (2^64 + 2) / 129.     (** the rodata word a_target_run_71 (x / 129 = mulhu x C129) *)

Lemma U_IH_ENTRY_arm : U_IH_ENTRY = P_ARM_ENTRY 18.
Proof. vm_compute. reflexivity. Qed.

Lemma U_IH_C129V_eq : U_IH_C129V = 142998016075267842.
Proof. vm_compute. reflexivity. Qed.

Ltac brtU := let B := fresh "BR" in br_t B; clear B.
Ltac brfU := let B := fresh "BR" in br_f B; clear B.

(** the ihdr record of the statics: PDSL_STATICS + 40, 48 bytes (11-15 P_infhdrO_tl.v IH_REC, over AddrU) *)
Notation UIH_REC := (addr! (AddrU.d_dsl_alloc_armed + 40)) (only parsing).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** pure helpers                                                                                                   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** clang's [(h << 8) | l] of two bytes (and of a quotient below 2^56 with a byte) is the sum *)
Lemma lor_shl8 : forall l h, 0 <= l < 256 -> 0 <= h < 2^56 -> Z.lor (Z.shiftl h 8 mod 18446744073709551616) l = l + 256 * h.
Proof.
  intros l h Hl Hh.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite (Z.mod_small (h * 256)) by lia.
  assert (LAND : Z.land (h * 256) l = 0).
  { assert (L : l = Z.land l (Z.ones 8)) by (rewrite Z.land_ones by lia; change (2 ^ 8) with 256; rewrite Z.mod_small; lia).
    rewrite L, (Z.land_comm l (Z.ones 8)), Z.land_assoc.
    replace (Z.land (h * 256) (Z.ones 8)) with 0; [apply Z.land_0_l|].
    rewrite Z.land_ones by lia. change (2 ^ 8) with 256. symmetry. apply Z_mod_mult. }
  rewrite <- (Z.lxor_lor _ _ LAND), <- (Z.add_nocarry_lxor _ _ LAND). lia.
Qed.

Lemma lor_byte_shl8 : forall l h, 0 <= l < 256 -> 0 <= h < 256 ->
  Z.lor (Z.shiftl h 8 mod 18446744073709551616) l mod 4294967296 = l + 256 * h.
Proof. intros l h Hl Hh. rewrite lor_shl8 by lia. apply Z.mod_small. lia. Qed.

(** mulhu by a_target_run_40's word (2^64 + 256) / 257 is the quotient by 257 on 16-bit values *)
Lemma mulhu_div257 : forall X, 0 <= X < 65536 -> Z.shiftr (X * 71777214294589696) 64 = X / 257.
Proof.
  intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod X 257 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 257 ltac:(lia)) as MB.
  pose proof (Z.div_pos X 257 ltac:(lia) ltac:(lia)) as DP.
  set (q := X / 257) in *. set (r := X mod 257) in *.
  symmetry. apply (Z.div_unique _ _ q (X * 71777214294589696 - 18446744073709551616 * q)); [left|]; lia.
Qed.

(** mulhu by a_target_run_71's word (2^64 + 2) / 129 is the quotient by 129 on 16-bit values *)
Lemma mulhu_div129 : forall X, 0 <= X < 65536 -> Z.shiftr (X * 142998016075267842) 64 = X / 129.
Proof.
  intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod X 129 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 129 ltac:(lia)) as MB.
  pose proof (Z.div_pos X 129 ltac:(lia) ltac:(lia)) as DP.
  set (q := X / 129) in *. set (r := X mod 129) in *.
  symmetry. apply (Z.div_unique _ _ q (X * 142998016075267842 - 18446744073709551616 * q)); [left|]; lia.
Qed.

(** the register value zstep leaves for [s1 := u16 % 257] (target_run+0x13d8 .. +0x13fc), rewritten to the mod *)
Ltac mod257U l h :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with (_ - Z.lor _ _) =>
      replace e with ((l + 256 * h) mod 257);
      [| rewrite (lor_byte_shl8 l h) by lia; rewrite (mulhu_div257 (l + 256 * h)) by lia;
         pose proof (Z.div_mod (l + 256 * h) 257 ltac:(lia)); pose proof (Z.mod_pos_bound (l + 256 * h) 257 ltac:(lia));
         pose proof (Z.div_pos (l + 256 * h) 257 ltac:(lia) ltac:(lia));
         set (q := (l + 256 * h) / 257) in *; set (r := (l + 256 * h) mod 257) in *;
         rewrite (Z.mod_small q 18446744073709551616) by lia; rewrite (lor_shl8 q q) by lia; lia ]
    end
  end.

(** the register value zstep leaves for [s6 / s8 := u16 % 129] (target_run+0x23fc .. +0x2420, +0x2440 .. +0x245c) *)
Ltac mod129U l h :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with (_ mod 18446744073709551616 - (Z.shiftl _ 7) mod 18446744073709551616) =>
      replace e with ((l + 256 * h) mod 129);
      [| rewrite (lor_byte_shl8 l h) by lia; rewrite (mulhu_div129 (l + 256 * h)) by lia;
         pose proof (Z.div_mod (l + 256 * h) 129 ltac:(lia)); pose proof (Z.mod_pos_bound (l + 256 * h) 129 ltac:(lia));
         pose proof (Z.div_pos (l + 256 * h) 129 ltac:(lia) ltac:(lia));
         set (q := (l + 256 * h) / 129) in *; set (r := (l + 256 * h) mod 129) in *;
         rewrite (Z.mod_small q 18446744073709551616) by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 7) with 128;
         rewrite (Z.mod_small (l + 256 * h - q) 18446744073709551616) by lia;
         rewrite (Z.mod_small (q * 128) 18446744073709551616) by lia; lia ]
    end
  end.

(** clang's [r ? e : 0] ([seqz ; add -1 ; and]) then [sext.w], as zstep leaves it (target_run+0x2484 .. +0x24b0), for a
    value below 2^31: the 11-15 selIH (P_infhdrO_tl.v:51) without the sext.w had no lemma; this is its r2 UBSan form *)
Lemma sel_sx32U : forall p e, 0 <= p < 2^64 -> 0 <= e < 2^31 ->
  bv_swrap 32 (Z.land ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) e + 0) = (if p =? 0 then 0 else e).
Proof.
  intros p e Hp He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  destruct (Z.eqb_spec p 0) as [->|NZ].
  - cbn. reflexivity.
  - replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia.
    rewrite (Z.mod_small e (2 ^ 64)) by lia. rewrite Z.add_0_r. rewrite Z.mod_small by lia. lia.
Qed.

(** the 80-byte gz_header field by field (11-15 P_infhdrO_tl.v:33 hcellsIH; the layout of AddrU.o_gz_header__, the same as
    AddrP's): text, pad, time, xflags, os, extra, extra_len, extra_max, name, name_max, pad, comment, comm_max, hcrc, done, pad *)
Definition hcellsIH (pe emx pn nmx pc cmx : Z) : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 emx); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 nmx);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4)].

(** 11-15 P_infhdrO_tl.v:41 hcells_zeroIH *)
Lemma hcells_zeroIH : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] -> rw_cells psegs m p (hcellsIH 0 0 0 0 0 0).
Proof.
  intros m p H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - unfold hcellsIH. cbn. repeat split; reflexivity.
  - unfold hcellsIH. cbn [cells_bytes cbytes]. rewrite !le8_zero, !le4_zero. cbn [repeat app]. reflexivity.
Qed.

(** 11-15 Lib/CellBridge.v:76 le8_Z_to_bv (CellBridge is not built for r2;    ) *)
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

(** 11-15 P_infhdrO_tl.v:99 rw_cells_C8_loIH *)
Lemma rw_cells_C8_loIH : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

(** 11-15 P_infhdrO_tl.v:111 wb_of_add64IH *)
Lemma wb_of_add64IH : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the pieces                                                                                                     *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** +0x1388: hn := 0 at sp + 264 ; want_inf(V, &hn) *)
Lemma uih_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold U_IH_ENTRY, U_IH_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x1398: back from want_inf (a0 = the stream word): s10 := 2 ; NULL -> +0x256c ; else s7 := the stream,
    dsl_zalloc(V, 80) *)
Lemma uih_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 80)
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 pv) x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR KS KZ. unfold U_IH_RET_WI, U_IH_RET_Z0, U_IH_X in *.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. brfU. (* j +0x256c *) zstep. exact (KS eq_refl).
  - brtU.
    (* mv s7,a0 ; add a0,sp,504 ; li a1,80 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep. exact (KZ PNZ).
Qed.

(** +0x13b4: back from the header's dsl_zalloc (a0 = the payload or 0): NULL -> +0x256c ; else s4 := it, the op index
    (s5) saved at sp + 144, dsl_u8(V) *)
Lemma uih_s2 : forall (Q : machine_state -> Prop) (SP h : Z) (w144 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= h < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 144) [C8 w144] ->
  (h = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs))) ->
  (h <> 0 -> forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 144) [C8 x21] -> munch [(SP + 144, SP + 152)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 h) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 h) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR MI W144 KS KU. unfold U_IH_RET_Z0, U_IH_RET_U1, U_IH_X in *.
  pose proof (munch_refl [(SP + 144, SP + 152)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec h 0) as [HZ|HNZ].
  - subst h. brfU. (* j +0x256c *) zstep. exact (KS eq_refl).
  - brtU.
    (* mv s4,a0 ; sd s5,144(sp) ; add a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. eapply KU; [exact HNZ| eassumption| exact MU| exact WM| eassumption].
Qed.

(** +0x13cc: byte 0 into s0 ; dsl_u8(V) *)
Lemma uih_s3 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 b x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U1, U_IH_RET_U2 in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x13d8: em := (b0 + 256 b1) % 257 into s1 ; dsl_u8(V) *)
Lemma uih_s4 : forall (Q : machine_state -> Prop) (SP b0 b1 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  (forall (y11 y12 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) (Z_to_bv 64 ((b0 + 256 * b1) mod 257))
                      (Z_to_bv 64 (SP + 504)) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) x9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U2) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A18_proof ()) [] "#&Z:p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10p-0pB1000g0017S11Q!s%$g001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g003`S1=Q12Q13Q!sP%>O1S1?O1!tS%S1@g004BQ!t@$4nS1A!t7$!t/&BO1S1CQ1<O2!sk'!t3$DO1S1EQ1<!s%tg005SS1Fg005oS1GQ!uy4!s%CA!s%$!u7&HO1S1I!s2%JO1!s$=fQO2Q!tE$6MS1KfRQ!tJ6A!s/'!v6$LO1S1M!so22g006jS1N!sf'!tW&O!s6$!wc$PO2S1Q!sP$7Gg008KS1RfP!s7$9SS1S!tV%9nS1TfS!s=$:LS1UfS!tb-!sp$VO1S1WO1S1XO2O2S1YQ1Y!vf+:hS1ZQ1RfYg00;iS1[g00<kS1\g00=mS1]Q1;g00>SO2Q!s3$fXO2S1^fQfPfOfNfM!s=&WO2S1_Q!sW'?oS1`Q1KfWg00@OS1aQ1XfVO2O2!tp$AQ1V!ul%b!s:%]Q1;Q1KfX!vs1A!s%'H!v[%S1c!s/'dO1S1eO2O2f1f0fIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOfT!t:'!t55!tA2!xB2!yH,f!tQ'gO1!s$9S1hO2S1ifSg00@lS1jQ1<O1S1kfUg00ANS1lQ1RO1O7O3i203y12pB1120i213y11!s3$1g00BWS1m!ws%C5S1n!w5&UO2S1og00D=S1p!}+$fO1S1qg00DgS1rQ1q!uY$!~/$sg00EJS1t!s<$sO2O3S1uO2S1vO2S1w!t-%F=S1xQ1<f0!x5+FWS1yfV!sZ%2S1zO3i221bpB0122Q1mQ11fUQ11Q!s`$!vy'yf0!sY$S1{O2S1|Q!s_%31z!s_$3g00G7S1}!sY0U!t4+~O2Q1p!s=$oO2S20g00GQS21!v[$HdS22!tC$g00IkS!su$JKS24O1g00K7S25Q!s3'WS26Q11f1O2S27g00L5S28Q11!sE$LSS29g00M7S2:!s;'MbS2;g00NAS2<Q2<g00NaS2=g00OAS2>Q!sQ&Q2;Q!sG$Q!sB%eS2?!sB:PIS2@!u#%Q4S2A!vO$TO2S2Bg00QWS2Cg00R>S2D!sA$5O2S2EO4g00RaS2FO7S2GQ!t,9Q!t$$Q2Eg00SAS2HQ!t-&XO2S2IO4Q2FO7O7S2JQ1jQ2<O1Q!u;9Q!t2EQ2Hg00ShS2K!s7$!t8%OO2S2LQ1;O3S2M!t@+O8g00TK!sw,=O2S2Ng00Tmf0f2Q1}g00U_S2Og00V?S2PO2S2QQ1xQ!s9%_f0f2O2Q2PO3dg00W!tD$1Tf1O3O4S2Ri244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zD$7S2S!su$SQ1FQ1Tf0O2S2TQ1Uf0Q!#6+%2U!sE,!yY$VQ1Uf1Q1QO2O2!#;f$!}a$7S2Wf0fVf2O2i287__arith!tE$8O2O2O6!|12Q2!|2%O2Q1~O3e!sE7v!sE5w!s5%g00WjS2Xg00XRS2YQ!~k$Y>S2Z!~B$;Q1uO3S2[O3S2\g00YiS2]Q1oQ1u!t[-2\Q1~Q1<eO3g00[3S2^Q1RfYQ1\fRQ!#850_fL!#4'%VO2S2_fKfJ!#6tc!#<%7!s/+fO1S2`!#6Y12aO1S2b!s2%c!s?+2S2dfSQ1kfUQ!#6[%Q1rQ1D!#9f&A!tE7A!s+4!s>28!t6%eO1S2!t]$!#8B3S2h!s95iQ1tQ1DQ2iO2O3S2jg00\@S2kQ2Y!te$C!te$LO1S2l!sR$!s7$!sq$2O3!sI&!sA0g!sA%S2mQ1uO4S2n!si$6O1S2oQ1[g00\lS2p!xF$!s+?g00]Y!#:-$2qg00^FS2rQ1<f7O2Q2qO4Q!s5%GO2S2s!s8/MO2S2t!sr'q!s<&?!s]&S2u!sP+QO2S2v!tJ1!sV'C!sV+w!s8&KO2S2x!sN3;!sN+yO4S2z!t'+RO2S2{!uU7!sa'E!sa+|!s8&LO2S2}!sN3=!sN+~!t++OO2S30!s~9A!sV'31!s8&IO2S32!sN39!sN+3O4S34O4O4Q1k!w^=!s_'F!s_+5!s8%Q1_O!t,4>!sL+6!u,+PO2S37!s|9B!sV+8!s8&JO2S39!sN3:!sN+:O4S3;!t''Q1^O2S3!u0@D!sb+=!s['z!u05<!sL+>!u0+NO2S3?!s|9@!sV+@!s8&HO2S3A!sN38!sN+BO!w4$O4!#3z5AQ!#37+S3CO2S3D!#3:1O7Q1}Q1=Q1EO1S3E!t-$EQ2jO2S3FO2Q1xQ3Eg00^hS3GQ1RQ2dO2Q3FO3dQ1}!#:W$_jS3!tv$I!#:j'`JS3JQ2jO1Q3H!sR&1=g00aJS3Kg00ajS3LQ11O2S3MO1S3NQ2rQ3Mg00bVS3OQ!sD$Q2nQ2oO4O2S3P!t\&Ng00c6S3Q!t,&!#;s%cgS3RQ!#I`&e1S3SQ10Q1[!zD=!s+$3BQ3A!~T%3?Q3@O4S3TQ!|~+3=Q2}Q3>O4S3U!x2+SO2S3V!sn15Q2tQ!z`$37Q3;O4S3WO4S3X!{pC!#3z$S3YQ3<Q!#3[$vQ2zO4S3Z!yr']Q1;fYO2S3[O2S3\!sk1!~T'0O2S3]Q2~O4S3^Q30Q3!y4'UQ3DfTQ1kfV!xj,O2i291tpB0129Q2XQ2YQ2_Q2[O3Q1zf0O5Q!#H\&f9Q3DQ1yg00gBS3_Q13Q1!x#$`Q1rQ3`!#L79!s%;!zW$S3a!#9B2!zn,bO1S3cQ1tQ3`Q3cO2O3S3d!#Mg$2`O1S3eO2S3fO2S3g!vC$!#ID-!{m01!#<i62e!tH;hO2S3iO3!#Im$S3j!u|%!#Nt'Q3fQ3CO2O2Q3j!{@$<Q3i!#O=,Q3f!#IH%3DO2O2O2S3kg00gjQ3CQ3f!#?y,3kQ3i!#A#+3g!s5%g00i>S3l!sj%g00icS3mQ1D!#Ko$jNQ1D!w;$3!v&&nQ3dQ1]Q3nQ1TO2O5O3O3S3og00k6Q3DQ3d!tD/oQ3i!#A?$Q!#A:$Z!{,'!zm-3ZQ!z$:!#L5+W!#C\%O2!z5$!z2,S3p!z59!#@53!#?u1!s813b!w`/q!ws5r!#?a%3r!y8%sg00l?!#?[,A!#WC$3tO1S3u!#?H+!ss$2O3!v8$S3vQ2o!#348!~m3r!x^'S3w!~x$O4Q3VQ3W!#;;$!un&!#D/5!#79$!{>$xO1S3y!u>+2S3z!}T4Q1}Q!#78'3sO2S3{!#78&Q!#73$3DO2Q3{O3dQ!#6{&Q3JQ3s!#6v-!#6Y&Q!#6T'!uc$!#6T$|!#6T&Q3Q!s^&|!su$!#6J%Q!#6EJ3Q3!#B,%30Q31O4S3}!v5$^!#64'TO2S3~!s]1YQ3?!#5K040!#>{C!#7W%S41Q3\Q3@O4Q2{Q!#7F+!#6-%ZO2S42O2S43!tC15!{+3X!#Tn$44O2S45O2!#7n/O4S46O4fVQ3zfUQ1kfW!#6A-!#6<%!|a$!#61/lkQ3iQ3_!}J$r!s+$!#4B-!s+/I!{<247O1S48Q1tQ3nQ48!{A$49O2S4:O2S4;Q!#5F%=!#FW$4<Q1=Q25Q1?O1S4=Q4<g00n3S4>Q1RfWf0g00o8S4?Q!s%7g00oWS4@!tJ%AO1S4BO1S4CO1S4D!tb'E!v}'g0106S4FQ1;g010_S4G!s1%1=S4Hf0O1O4S4IO2S4JQ1ki2:1xi2;2bsn10112:00021012;00!wP1!#cc=A!s>=!s%84!sVi!#:@<!s$mS4KO2S4LO2S4M!#9m'4N!#9m3hQ4:O2O2Q4Ng012=Q1RfV!vT7!uI8AQ17!tUAOg013JS4PQ1!#6@$>Q1TQ1t!s/%!zC%QQ!sE0GQ15O1!sJ'!s4%O2O3!sL33aO1S4R!sO&4R!ss%S!sM&!s|+!s8A23!{G$O3!s$1S4Tf5Q!#Y@+13jQ1RQ4OQ4TO3!#YE$Q23Q24O1Q!#^l'153S4U!#ZJ%!#^b$!#[VABQ2C!#[K%4OO2S4V!#[C%Q2NQ2R!#Z4$!#Z$$!#Yw$!#YA$!sS$f0!#Xk$!tV3Q!tQOg015QS4W!tP$V!#\~&s!w6$2CQ!#\{'!t^@KQ4O!s[$Q1Q!tf-!sA'g0164S4Xg016T!w>$TO2O1!sU&eO8g0174!z8%4OQ4Pg018:S4Yg019?Q4E!sW$S4ZQ23Q4YO1O3S4[O4!{3$=Q4=O1S4\Q2rQ4=g01:DQ4Z!t,$4\Q1xQ!#4x$4=Q4<f0Q4JQ1k!#3;54MO3i2<1o!|:$<!|7&4L!#5m%4<Q3]Q!|Z,Q1}Q4<Q4MO2Q4FQ1;Q4G!s+$HQ4T!#4\$]g01;I!s;$]Q4KQ1}!w'$K!#;e$11!#CV%4]O2Q4KO3dO4O6Q!#6]%!}Y&!y'%^Q4EO4g01<N!sC%4OQ4[Q4@Q4Z!v=$^f0!#N3%4YO1!v$$YQ4ZO2S4_!t=&!sA%g01=\!sb%O2Q4_O3eQ1}g01>bS4`Q4E!sT%!s1$g01?A!vi%!sL$!#7M$@E!x^&4XQ4@!}P$1S4a!t4&<Q4^Q4aO3eO<O6i2=5ROimg!y#$=!#3}+!#FH%iO2!#4,%S4bg01ADS4c!#4B'6!x'2!v9&VQ4b!v-$!x9@e!sc<;!scG!#GM%iQ3mQ3n!wP$9!~v%dg01BV!sA$n!s;%!tv&g01Ca!t2&d!w\$=Q4I!yD$;S4eO5S4f!ti0!s5$Q4!#GX,!#DY7}Q!#O}+|Q3wQ2~!#DN$~Q!#@f&!#?2:!#`M9!#7z4A!s54!s>-4!#81,S4!#`L44!#`L44!#`L&4!#`L$4jg01Dog01E[Q2P!#Gq%!#Ga-4!#`F%S4k!sD7!#`I%Q49O5S4l!#H#<!vL14M!vL=!#O:4!#Gd/4m!#Bw3S4n!#Gg/4jO2S4o!#Gg2zO2Q4o!#Gg24j!#Gg@!uK$O4O2S4p!#Gg-!s^$4pO3dg01F!t0$!t_&fW!z#'e!#4V%3SQ3Kg01GXS4qQ1@O2Q3OQ!s1$g01HAg01Hj!vq$<Q4kf0!#G7<!vk%:Q39!#HO%7Q38O4S4rQ!#H='35Q3wQ36!v~$!#H]$UO2S4s!sk041Q30!#Gw/S4t!#H]D!#\{%4uQ43Q31!#L~$!xF+2t!#W8$4vO4S4w!#Hq/[!#3V$x!uA1Y!#Hn2Y!#Hn%yO2S4zO2!#JP/O4S4{O4O5fW!~i'z!sa&2oO2S4|O3fVQ1kO5fXO4!#I$%:!#LH%4nO2S4}f0g01IZQ4}O1O;!#I:&1JcS4~Q45Q3[O2S50Q!#Vf2g01KiS51Q1`Q4y!#F@?!s%~!s%XW!~h452!s93!sI53!sIC!s$ES54O2S55fZO2S56O2S57!#=A+mQ1!vl%4Q1QO2Q!#|\151f0!#<{&2!#Vx%!se+3!#}:%Y!s\5!wg'QO2f0!s\4}!sQ44Q54O2fY!z_$58O!#}:&!xw%9Q21fYQ22fYQ2SQ2Wf0fZf6O2!#uY0!tu%5O2S5:g01LFS5;Q44O1!#uv151Q5:Q59!tf%8O3S5<eQ5<!#[]&50!s<$eQ2Xg01MWS5=!zS&3S5>g01NCS5?!zf'!t'+5>Q58!#[,/\!}x6!#3,14M!#3,&4sQ4tO4S5@Q1kQ4{O4fWQ4m!|Z$fX!#s}D!s2/4!sA3!#s`55A!s95B!#::%5BO2O3S5Cg01OKS5DQ5=!#s=5!si$2O3Q2m!#[I&s!sD'sO2O3O4S5E!#:0/!uT%!v%&wQ!#4::57!#3}3!v-$!#Qp5AQ3xO1S5F!u?+2S5G!vU2!#Z~15CO2S5H!#:=14mO2Q5H!#:=25C!#:=@!uX$O!|s$I!#:=-!s^$5I!#Z~V2yQ2x!#9U$2vQ2w!y5%!vB+4M!v:$!#9R'VO2S5J!y}1uQ37!#8l'4vO4O4S5K!#9RB!#:r$S5LQ4xQ38!#>\$!tF&5Q3?!zk$S5MO4S5N!#9R/\!}q%O!tT11Q3]!#;$/!x6$XQ5GfWQ1kfY!#Zz52XQ5=Q4zQ42O3Q57!#[,+Q1nQ57!~G$qQ!$3M+9O1S5P!z7$qQ5P!zy%QO2S5RO2S5SQ!#9=2Q1y!#4#%1yfZ!#;4$5TQ!#6#$Uf[O2S5V!sp$S5WO2S5X!#6/156Q!$3]6!tJ$2Q!sU+!#5A01yQ56!sJ&S5Y!#5:'57O2S5ZQ21Q56g01P7S5[Q55fZg01Q>S5\Q4yQ54!#R'D!$0H9!#SmB!$1L&!uv%]!#R5'!s^?5]!#Rb/!#Rd>SQ1UQ1!v}%Q1FQ5!#9a$!#Rl+S5^O3Q22fZ!#8+'[f7!#8+,4!$-a65Z!w6+Y!$-a55ZQ5R!sE45S!s5&!#q5$57Q!$-R'5QO3S5_O3S5`Q2]Q57Q5Q!#8,-`Q5Y!#8,/]!{L&!|e/5NQ!{j5!#B>-5!}c$aO2!{}HQ!$,<e:!#8+&bO1S5c!#8D4d!s95e!#8W&e!|\%fQ!$,4-!#8R/d!$,+;!t:$!se$gQ5QO4S5h!#8Z0!vVI5X!vK9!#8Z2AQ!#8R0i!#3i3!#8R0fO2S5j!#8R15GO2Q5j!#8R3f!#8RAh!#8R'k!#8R/fO1Q5k!#lRW>Q2}!#8R%{Q3=O4Q!#82'41Q4M!v2$!#8R'WO2S5l!sh05LQ2v!#7l'5M!#8R$m!#{hB!#9o$S5n!wX$!#9r230Q2uO4S5oO4S5p!#8R/]!#51$q!x61uQ3]!#:$1O4fYQ5ifXQ1kfZ!#8R82YQ5aQ5_O3Q5X!#lY-1RIQ5X!~<$S5!tL%!#8'0`!#8'+[!#_b$54O2f\O2S5s!zW$3O1S5tO2S5uO2S5v!#G645WQ1QO2S5w!#881g01SQS5x!#8=,v!#G60!se$VQ1NQ1Og01T1S5yQ1P!sU&!#H23f0O2S5z!sm0!#9+-!ss$5t!vy%{O2Q5xQ5w!st$g01TN!sE$Pg01UY!#d0%5VO2Q1U!tS$QO2Q5[Q5Uf[Q5\Q5TQ54Q!#6n&[!#6n'\f8!#6n/3!#9c~!#9c$PO2S5|!#9cH|!s^,1PO2!#9kNP!v&&P!s`%!#9k'O4!#JQ'5XO2S5}Q5;Q5W!#JL4xQ5}!xZ+{!#9a2!sE&R!sE45r!s5&2Xg01V4S5~!zu$_O3S60g01V`!s6$!#9Z-60Q5{!#9Z/^!~&'!}m-5pQ!|r5!#Tr0Q5s!#?P&61O2!}5H!#9bWAQ!#9H56!#R83S63!#9H%63O2O3S64Q2kQ5~!#9,5!sd$2O3Q!#9,&65!#9,0!v%I5v!un9!#9,2!uS-2aO1S66O1S67O1S68!u7+2S69!#4\3!#9E/64O2S6:!#9E2iO2Q6:!#9E264!#9E@!uh$O!sx$;!#9E-!s^$6;!#JqW~Q2t!#]H%VQ2|O4S6<Q!#9$'4uQ4M!vM$!#9H'XO2S6=!sk05nQ2{!#8b'5oO4S6>O4S6?!#9KB!#:h$S6@Q5q!#:k437!$7r$6AO4S6B!#9K/^!{+%C!tW1LQ3]!#_^$6D!#:|+O4fZQ69fYQ1kf[!#Jz9~Q61!#9N%v!#9N/WjQ5vQ4LO2S6!$aS$!#9N/5xQ1a!#9T/\!#9T,]O2Q5tO2S6F!#o/%PO2S6GO2S6H!#J]2u!#J]2!t&$f0!s`/IO2Q!s`+!#Y'1!tX$5u!sU,O2S6J!#Jp+vO2S6KQ2!t9$5\!~l$t!#7y~!#7y$!uu$L!#7yG6L!#J^Tt!#J^%t!#J^26MO3!#JA3!vC%6K!vC/Q6J!#7f5!sM%!#\,%L!#=9$!sU56E!s5%g01Y3S6N!#>J$Y]S6O!yM&4S6Pg01ZI!y]'!#7~+PQ6J!#7~/_!{/&!|H/6BQ!{M5!#7~-6FO2S6QO2!#C[26R!{`9!#[tB!#oL:4!s>7LO1S6SO1S6T!#8#-U!#8:4V!s95W!#8M&W!#8M$Xg01[RQ6O!#o95!sf$!#Jq8!t<$!sA,!s\0T!sA%O4S6Y!#ol;!#5J1!v|%6H!#8y%O4Q6=Q6>!#kK$!vt&!#9#2AQ!#8g0Z!#3u3!#8g0XO2S6[!#8g169O2Q6[!#8g3X!#8gAY!#8g'\!#8g/XO1Q6\!#K-W6Q3?!#8g%~Q35O4S6]!u}$D!#8Y'YO2S6^!vg1@Q3V!#7p'!#7_$_!$PWD!#9y$S6`!{Q$|O4S6a!wX1v!$:-$6bO!$8n0_!#5<$c!sy05n!#A/0!#7C,]!#7C,^!#7C'd!~6$!#:`0eO4S6fO4f[Q6ZfZQ1kf\!#925!~Q$Q6OQ6Q!~L$Q6H!#]106HQ1vO2S6!$F_6y!tk$!#3s$d!#86-h!#Yn$6i!#\v$6jO2S6k!#KX46G!#kh2|Q!sN+!#\X3!sW%!#Yi$!$i0$6l!#8n'6HO2S6mQ5;Q6G!#Fo31yQ6m!$a5&6l!#YR56m!$a5&!sE/6g!s5&!#N{$6HQ2[O3S6nQ2]!v:$!$`k-6nQ6l!#5h/`!yH6!zG%!xY&!#5b1hO2S6o!#5b%O4Q6^Q6_O4S6p!}r$!x>:!#FcE!#5n4!#DK$fO1S6!$FR46r!s95s!#5D&!$o5$6t!#Y5/3e!#4d,r!#5#<!$Fq&1uO4S6u!#5&/!u\%!vJ0a!#506k!#50,cQ6eO4!v6$!#G'5AQ!#Fs$vO!#52,w!{u4!#520!|b$x!#522ZO2Q6x!#523t!#52Au!#52'y!#52/tO1Q6y!#FsWuQ30!#52$4sQ3YO4S6zQ!#4x'!#3D1!#Cg4^!#3J,_O2S6{!#3M%|!}x/}O2S6~!#3]%!#62'ZO2S7!$#-06`Q3~Q2|O4Q5lQ6bO4S71O4S72!#k^B!#7G$S73Q6c!#7J$74!#7J0!#5|%`!~J$75!tF1@!|I1|O2S76O2!#7e077!y3$\Q6wf[Q1kf]!#Z7;6o!$Vu$6k!#5X,4~Q6kQ6oO2S78Q!#5X3!vs'Q1`Q6}!#5K$79!#5K$7:!s6&;Q79O2S7<O2S7=!#5[5j!#zEB6~O!#Y\$!se+!#Z5,6h!se:Q1`Q7:!#zN-!se/!#zN36j!#6Y$6i!w5%>!#6Y+!uu$?Q5;Q6h!#6Y$!s>%kO2S7@!s>$j!#z067@Q7?!tH%>O3S7AeQ7A!#6Y&78!s<$e!#p&%!w,%3S7BQ5?!w;'!sy+7BQ7>!#6Y/a!xv&!y~5!y\%!{t&!#6_07:O2S7C!#6_+75Q77O4S7D!y<9!#ECQ4!sM93t!#6G,7E!#6Z37F!s95G!#6m%7GO2O3S7HQ!#zP-!#6R-!sd$!#6m,!#70,!t:$!#7053u!#E+%7I!#E+<!#3[67=!~q,70Q71!#AT$!v]&!#7$2AQ!#6x/7J!}:4!#6x/7HO2S7K!#6x2wO2Q7K!#6x27H!#6x@!uP$O!}7$L!#6x-!s^$7L!#E+W@Q37!#6x$5JQ41O4S7MQ!#5f'6@Q3]Q3=!#6-,[O2S7N!z\13Q4sQ35O!zd2{!#UP$7OO4S7P!$5HD!#8Q$S7QQ75Q3Y!#>k$!wt2!#C,4!#8W-_!#8W,`!#D{&7R!#8T+!#4n%S!#4~%T!#E='O4S7U!#7I/aO2S7VO2S7W!tx06`!}61RO2S7XO2!#9#/O4S7YO4f]Q7Jf\Q1kf^!#|1;7CQ6~O3Q7=!#X5/\>Q76!z\$S7ZQ!#7N4yQ7R!#5i&!#w\%7SO2S7!$8M$7\!#7=16|!#6N3y!#75'!uB&!xK$]!#7@&\!#7@17<!sh5Q7R!#70&\!#708yQ6|Q7<!tc%^!#7$'!uO%_Q2!s~$5[Q7;Q79Q5\Q7:!#is'5\!#9z$!s4$!#yV&!se%6O2S7`Q2!uO$5\Q6{Q5tQ!#Va8yQ7`Q7_!tu%^O3S7aeQ7a!#7]'Z!s<$!#g%%]ES7b!wA&3S7cg01^1!wQ'!#7d+cQ7^!#7d/b!{<6!|Z2!#3w%]!#=i%O4S7dQ7NQ!|''!yI;!#7YE!#GF74!sG1AQ5bO1S7!$kj,S7f!#7N4!$3K47h!#7a&h!#7a$iQ5DQ7b!#7'%!tg&6O1S7j!$W_%!#7S$g!#Uy;!tG$!#Gx8!to$!#7s%k!#7s5!vS%!#401!vz&\O2!#48'7O!w&%l!vz'S7mf]!#7y3!#8#'!u6$nO1S7o!ur+2S7p!}w4!#810iO2S7q!#8117JO2Q7q!#813i!#81Ak!#81'r!#81/iO1Q7r!#81W1Q2v!#81%lQ4uO4!v\,!#4z1!#D&-!#6[4`!#6[,a!#6['s!#6[3t!#6[%u!#4C%!sM$!#Q>$2|!wX%!%';&\O2S7!$8j07QQ3]!#8L43VQ2wO4S7yO!%%>D!#:q%S7zQ7WQ41!#=p$!ui&!#H307u!tg$!}E'{!#8Q/b!#4c$|!z&9!sg&!#T/$!z21O4f^Q7pf]Q1kf_!#8H87bQ7XQ7]O3Q7\f0O5!#3N'!zd$!z54!#RqEA!s84!sJ5!$+t,S7}!~H5~!s9480!~[&80!~[$81g01_:g01_fS82!~:7~!~:01O!sA-}!sA,3nQ1eQ!$kU$1!$-@$83O4S84!~S0!}v%!s2&UQ!#<}@1Kfa!ss%2S85!#=+3O4!~_6AQ!~O,S86O2S87!~RA81O2S88!~R3pO2Q88!~R381!~RA!ue$!~R$89!~R/!s^$89!~RE7wQ!|S5!~60yQ7sQ7vO2S8!$ib$!|n'7yO4S8;O4S8<!w+-{Q!{[53]!{K787!{K@82Q7V!$\1+8!$h%$8=Q85g01`!uM$8!$^U37VO2!x3&!sO%a0!sm$n!sg$Q4c!xR'6!#`f+!sh'86Q2o!s`$1!%$L<!xc%n!{M-2S8>!#Ag+}!tf$>O2!$RZ%87Q4|O3S8?g01b:!t3+!#>L&8?Q8!#O20!#d-&!vuD!z{2b!un&!#:e48@!w79!~v4!#O01A!~j=!s>5!#3],7j!~h3!s$9S8!$K$48!$K$&8!$K$$8Cg01cE!#>m,5!#>e-8A!#36,3Q6SO1S8D!}X0!s/,AQ!%RR4S8EQ1tQ8DQ8E!t?%FO2S8G!#>{6!$Xz&8>O2S8HQ8;!#9F$8@O4S8If^Q1i!{:4S8J!~_1CO2S8!#O>287O2Q8!#O>38!$JxA!tv$!~_%!#O>/!s^$8L!$^7$d1!~[<!uF&?O2!uC0f^!z|,3mQ8D!s2$F!}8%M!}m6!t/,!u}$!sJ?8JO2!#?pT8Q2{!#?p$6=Q5LO4!#4f+!{p2!#?p@a!#?p,b!#?p&8N!#?p28!$qI$S8P!#?p$8OO2S8QO2S8R!|n&O4S8SQ3]!vq1z!#6<28NQ!s^%!#P?$!#?833~Q3=O4S8UO4S8V!#pnD!#Bo$S8WQ7|!#Br@8PO2S8!#Pn&!#a}1c!#;-$Y!u51Q!#3[2c!#3[,!#8G,O4S8ZO4f_Q8Mf^Q1kf`!#7l58?Q8>f0O5g01e=Q!x];8SQ8HQ!ur'!s~%f0!s}6i2>1y!t&$>Q8MQ1ig01fGQ86Q1h!}x$FQ!$s-$1hO2O5O4!#82%1!#=r%aQ1X!#dn%8[!#QG&!y0%Kfb!sF&a!sF%\Q1bO2S8]!#RJ$!#cb/I!y;&!#gc,Q8^!vE$!#RU/g01gPS8_Q8[!st&`!tD,!t$$Q8\!t%/f0!t$&!ze-Q8a!t$/g01gm!sw%!$'uBg01hN!$'wU!$<4$!t~$bg01i2S8cQ2B!$'O&6!$'O<!vm%bQ1TO3g01iY!%Vb$!$<@'3!ur'[Q1K!w6$bQ8`O2Q1`!vB,dO2!sd$j6Q!wL$!$}9_!$-=%8bO!$|yBUQ1T!tP$!$,K'8eO3!%Y7'Q8]O2Q1UQ8]!sL$O2g01j]!|2&!yP$!#Ij$8fQ1bp-0p-0!v+$1Q4PQ24g01k>S8gg01kjS8h!y5%lSS8i!sJ$?!$x_%S8jQ!s9&@O2S8kO3S8lg01m<S8mQ!s_$Q8k!sJ'BO2S8n!vN$mhS8!#@M$!vO&O3!%&<,nTS8p!v/$6Q11f2O2f!vh+O4S8q!vm,9!vm9!$2ZYCQ!%aM%!%mA%2S8r!wS&S8sg01o2S8t!sk7f4O6O7!%a,+!tfQGQ!s|:5!s|1!u6E!%'g$2Eg01oVS8u!s4$IQ8r!#;V$v!uD+wO8O8!yx;!}u$7i2?4__x!#5x$?i2@4__p!%``$@i2A4__p!sB%A!yY01SQ2Vf2O2!s0&!$Xw%1TQ1Kf2!z>&3!z>%xO2S8y!%`l'!%`r'!s+$?!s+$@!s+$Af0Q1UfdQ1X!{A$fc!s0$fcfdf?f@O6!{n%Q8eO4!{k'_Q!{F$!#H-$_Q1Kfd!tL&c!#G`$bO!#q3$`Q1Kfe!sB&d!sB1mQ11f!uN%x!s1%5yQ1Kfg!sU&f!u?%z!#5q&{!#=F$0!#6`4Q1Kf1!s\&1!t3%!s{08z!s\$!#b<-1!u-&f!s]&e!tj+S8!%Bn%!sd$8{O3S8|eS8}Q8|!#9O&`Q8z!sS&~!sS/~O3S90eS91Q9!w{+!~\,Q!}q'g0209S92!s1&b!s-%1C!|&'93Q8jO3Q8kO3Q8o!~'7Q!}~%!~+/4O2f2!~+,f!s>'3O2O4S94!~:D!{k?!{e%8rQ!{`+!~/&A!u'+!%Kd$96Q8c!sU'!sR$8b!sR'6O2S97O3Q2EO3!#72&!}:IEQ8cg021aQ11Q96!t/&97!t^,97!%91%!#:@%!}:B!}2'B4__x!y1%Bi2C4__x4!s4$CQ!x//!#:t%!z#,!$TR%!#:_%f3!zY&3!z70xQ1Kf4!sX&4O2S98!z}'!}I8B!s+$Cf0f4fhfif3f7O!u+%8i2D5heq_r!s5$Di2E!s5$q!s5$E!#FZ+1!#FZ,1O2g022Df!z\$!{$$!zY$!#3\$!#3_,!zb6!#9R&CO2!s7&!zn$Q93Q8nO3!{/+3]S99!s1%4FS9:!ss$XO2S9;!si'AO2S9<!sZ'Q8jQ!sX$Q!sS&bO2!{P$!s$'!{X2S9=!{[+!{'FG!#8yZ!#8QD97!zr'!#9K96O6O7S9>!tQD!t:?!|O9EO3!{H%!#9]%9?!u^Z!u1:7O6!teB5Q2HQ!%w3-9@!tQq8!tQC8r!tQ0S9AO7S9B!tT,JO8!s$'!~[G!~S%!~K%!#<k$!#<c$i2F4__p!~s%F!|;92T!%vT+4O2f5O2S9C!#3,+3Q98!~~/2!sJ%O3S9DQ1Sf8Q1Uf5!|8&EO2S9FQ1Sf:Q!s3%G!t+,!t$$H!s>$!#=e1!s+5!#3T7!#>'-!s+$Ff0!t&&i!#?$&fh!#>;$3!#F{$3fhfif4f5f6f7fDfEO<S9I!#47$!#4-$!#3}%!#3[C!}sr!|jE!|#E!zvE!yj/!&#M]Q!&#H%LQ13Q1JO1!#:;+7!zhi!z`B9CQ9DQ9FQ!yf%9H!z3&NQ!&6g%JO1O2O2!ypmQ!y<7!$dr$`f!$y1$g024o!s2$!yT~!yT~!yT~!yT1!$|Q'!yD~!yDF54!y7~!y7&3O6i2G1!#@j$Gi2H1!#@f$Hi2I2H1!s2$Ii2J2H!#TE$Ji2K1H!s1$K!#`n%8[!#`M+g025RQ!#Z|%!#@g'g!#@V&<!#H#%!#SO4DO2!#?f%O2!#AF2!#@B%;!#A5%l!#@73!#Hk-!#SOZ8sQ9A!#RME!&4vC8w!#<:Av!$p:,GQ52O1S9J!$pB,!z'K!yY'SQ!&2w'!&3>$9KQ9KQ1SQ8yQ1UQ8xQ!t-$2!yN;f0fafbf=f>O!t;%8O2O6Q7sg026ofaf`!zf$!#[M127!w0DJ!#>_/!uJAS9!%z@$UQ9K!tq/S9Mf0fbf>!$uU&Q9LQ!s:$af=!$ui'4!#r/%1Q8dQ8:O3g028M!s6$]!vC$ZQ1Rfe!$KWEwQ3V!#i`%^Q5n!$;D']O2!#e|8!#ig@b!#J3,c!#ig%!#id29N!#id$9O!#bP$9NO!#fq+O4Q8H!#f-0W!tN&5zO2!#hQ44s!#h>%!#iBD!#lA%8Y!#lA@9OO!#u+&!#i<1!$ZK%!s}-!#kH1!#WG$!#i9&!#kD&8!%+R&`Q1if_Q1kfa!#h7,!#V,%f<Q8RQ8XO2Q8Tf0!#X^%KOBi2L3sfE!s5$LOBOB!s0'!s-i!yC&XQ1[Q1\fQQ1_!&9~&fLQ2_fKQ1o!&9tJf6OOfS!v+%g028iO2fRQ1kfT!ug/ei2M1K!um$Mi2N2B!#]%$Ni2O2B0!s2$Oi2P2M!%YJ$Pi2Q3SP!#9_$Qi2R3SP!sL%Ri2S3x3!se%Si2T3x3!s@%Ti2U3x29!s3$Ui2V3x28!s3$Vi2W3x!#3\%Wi2X3x!}K&Xi2Y3x25!s3$Yi2Z3x2!#TQ$Zi2[3x2!wp%[i2\3x2!#^w$\i2]3x2!tP%]i2^3x2!tP%^i2_3x1!tP%_i2`3x1!tP%`i2a3x1!tP%ai2b3x1!tP%bi2c3x1!tP%ci2d3x1!tP%di2e3x1!tP%ei2f3x1!tP%fi2g3x1!tP%gi2h2x!tB%hi2i2x!t4%ii2j2x!t3%ji2k2x!t2%ki2l2!#W-%li2m2!#WH%mi2n2!&CB%ni2o2fc!s2$oi2p1F!s1$pi2q1m!s1$qi2r2b!sT%ri2s2b!uy%si2t2SP!s2$ti2u1Q!s1$uo").
Qed.

(** +0x1408 / +0x1414 / +0x1420: bytes 2, 3, 4 into s2, s6, s3 ; dsl_u8(V) *)
Lemma uih_s5 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U4) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U3, U_IH_RET_U4 in *.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

Lemma uih_s6 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U5) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 b x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U4) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U4, U_IH_RET_U5 in *.
  (* mv s6,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

Lemma uih_s7 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U6) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 b x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U5) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U5, U_IH_RET_U6 in *.
  (* mv s3,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x142c: byte 5 into s8 ; em = 0 -> s0 := 0, on to +0x23fc ; else dsl_zalloc(V, em) *)
Lemma uih_s8 : forall (Q : machine_state -> Prop) (SP em : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= em < 2^64 ->
  (em = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 em) b x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 b x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_MOD1) fc None m (seg_rom psegs))) ->
  (em <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 em) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 b x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U6) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB EMR KN KZ. unfold U_IH_RET_U6, U_IH_RET_Z1, U_IH_MOD1 in *.
  (* mv s8,a0 ; bnez s1 *)
  zstep. zstep.
  destruct (Z.eq_dec em 0) as [E0|EN0].
  - subst em. brfU.
    (* j +0x23f8 ; li s0,0 *)
    zstep. zstep. exact (KN eq_refl).
  - brtU.
    (* add a0,sp,504 ; mv a1,s1 ; jal dsl_zalloc *)
    zstep. zstep. zstep. exact (KZ EN0).
Qed.

(** +0x1444: back from the extra buffer's dsl_zalloc: s0 := the payload or 0 ; j +0x23fc *)
Lemma uih_s9 : forall (Q : machine_state -> Prop) (SP : Z) (pe : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 pe x9 pe x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pe x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_Z1, U_IH_MOD1 in *.
  (* mv s0,a0 ; j +0x23fc *)
  zstep. zstep. exact K.
Qed.

(** +0x23fc: nm := (b2 + 256 b3) % 129 into s6 (C129 into s5) ; nm = 0 -> s2 := 0, on to +0x2440 ; else dsl_zalloc(V, nm) *)
Lemma uih_s10 : forall (Q : machine_state -> Prop) (SP b2 b3 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  (forall (y10 y11 y12 : word), (b2 + 256 * b3) mod 129 = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 0) x19 x20 (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_MOD2) fc None m (seg_rom psegs))) ->
  (forall (y12 : word), (b2 + 256 * b3) mod 129 <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 ((b2 + 256 * b3) mod 129)) y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 b2) x19 x20 (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 ((b2 + 256 * b3) mod 129)) x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b2) x19 x20 x21 (Z_to_bv 64 b3) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI B2 B3 KN KZ. unfold U_IH_MOD1, U_IH_MOD2, U_IH_RET_Z2 in *.
  (* sll s6,s6,8 ; auipc a0 ; ld s5 = C129 ; or a0,s6,s2 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,s5 ; sll a2,a1,7 ;
     sub a0,a0,a1 ; sub s6,a0,a2 *)
  do 10 zstep.
  mod129U b2 b3.
  pose proof (Z.mod_pos_bound (b2 + 256 * b3) 129 ltac:(lia)) as NMR.
  remember ((b2 + 256 * b3) mod 129) as nm eqn:ENM.
  (* beqz s6 *)
  zstep.
  destruct (Z.eq_dec nm 0) as [E0|EN0].
  - rewrite E0 in *. brtU.
    (* +0x243c: li s2,0 *)
    zstep. rewrite <- U_IH_C129V_eq. apply KN. exact eq_refl.
  - brfU.
    (* add a0,sp,504 ; mv a1,s6 ; jal dsl_zalloc *)
    zstep. zstep. zstep. rewrite <- U_IH_C129V_eq. apply KZ. exact EN0.
Qed.

(** +0x2434: back from the name buffer's dsl_zalloc: s2 := the payload or 0 ; j +0x2440 *)
Lemma uih_s11 : forall (Q : machine_state -> Prop) (SP : Z) (pn : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pn x11 x12 x13 x14 x15 x16 x17
                   pn x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD2) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pn x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_Z2, U_IH_MOD2 in *.
  (* mv s2,a0 ; j +0x2440 *)
  zstep. zstep. exact K.
Qed.

(** +0x2440: cm := (b4 + 256 b5) % 129 into s8 (C129 in s5) ; cm = 0 -> s3 := 0, on to +0x247c ; else dsl_zalloc(V, cm) *)
Lemma uih_s12 : forall (Q : machine_state -> Prop) (SP b4 b5 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= b4 < 256 -> 0 <= b5 < 256 ->
  (forall (y10 y11 y12 : word), (b4 + 256 * b5) mod 129 = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 0) x20 (Z_to_bv 64 U_IH_C129V) x22 x23 (Z_to_bv 64 0) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_FILL) fc None m (seg_rom psegs))) ->
  (forall (y12 : word), (b4 + 256 * b5) mod 129 <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 ((b4 + 256 * b5) mod 129)) y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 b4) x20 (Z_to_bv 64 U_IH_C129V) x22 x23 (Z_to_bv 64 ((b4 + 256 * b5) mod 129)) x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 b4) x20 (Z_to_bv 64 U_IH_C129V) x22 x23 (Z_to_bv 64 b5) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB B4 B5 KN KZ. unfold U_IH_MOD2, U_IH_FILL, U_IH_RET_Z3 in *. rewrite U_IH_C129V_eq in *.
  (* sll s8,s8,8 ; or a0,s8,s3 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,s5 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub s8,a0,a2 *)
  do 8 zstep.
  mod129U b4 b5.
  pose proof (Z.mod_pos_bound (b4 + 256 * b5) 129 ltac:(lia)) as CMR.
  remember ((b4 + 256 * b5) mod 129) as cm eqn:ECM.
  (* beqz s8 *)
  zstep.
  destruct (Z.eq_dec cm 0) as [E0|EN0].
  - rewrite E0 in *. brtU.
    (* +0x2478: li s3,0 *)
    zstep. apply KN. reflexivity.
  - brfU.
    (* add a0,sp,504 ; mv a1,s8 ; jal dsl_zalloc *)
    zstep. zstep. zstep. apply KZ. exact EN0.
Qed.

(** +0x2470: back from the comment buffer's dsl_zalloc: s3 := the payload or 0 ; j +0x247c *)
Lemma uih_s13 : forall (Q : machine_state -> Prop) (SP : Z) (pc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pc x11 x12 x13 x14 x15 x16 x17
                   x18 pc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_FILL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_Z3, U_IH_FILL in *.
  (* mv s3,a0 ; j +0x247c *)
  zstep. zstep. exact K.
Qed.

(** +0x247c: the UBSan alignment guard on the header (andi s4,7 ; bnez -> the trap at target_run+0x2c80, not taken) ; the
    maxima, the mod where the buffer is live, else 0 ; the six header stores ; inflateGetHeader(s7, s4) *)
Lemma uih_s14 : forall (Q : machine_state -> Prop) (SP H pv pe pn pc em nm cm : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < H -> H mod 8 = 0 -> H + 80 <= 2^64 -> 0 <= pv < 2^64 ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129 ->
  mem_inv psegs m -> rw_cells psegs m H [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  (forall (m' : word -> option byte) (emx nmx cmx : Z),
     emx = (if pe =? 0 then 0 else em) -> nmx = (if pn =? 0 then 0 else nm) -> cmx = (if pc =? 0 then 0 else cm) ->
     rw_cells psegs m' H (hcellsIH pe emx pn nmx pc cmx) ->
     munch [(H, H + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_GH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx)
                      (Z_to_bv 64 pv) (Z_to_bv 64 H) x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 H) x21 (Z_to_bv 64 nmx) (Z_to_bv 64 pv) (Z_to_bv 64 cmx) x25
                      x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflateGetHeader) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 H) x21 (Z_to_bv 64 nm) (Z_to_bv 64 pv) (Z_to_bv 64 cm) x25
                   x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_FILL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 H8 HB PVR PER PNR PCR EMR NMR CMR MI HZ K.
  unfold U_IH_FILL, U_IH_RET_GH in *.
  pose proof (hcells_zeroIH _ _ HZ) as HC. clear HZ. unfold hcellsIH in HC.
  pose proof (munch_refl [(H, H + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* and a0,s4,7 ; bnez a0 -> trap *)
  zstep. rewrite (land7_mod8 H) by lia. zstep. brfU.
  (* seqz a0,s0 ; add a0,a0,-1 ; and a0,a0,s1 ; seqz a1,s2 ; add a1,a1,-1 ; and s6,a1,s6 ; seqz a1,s3 ; add a1,a1,-1 ;
     and s8,a1,s8 ; sext.w s1,a0 ; sext.w s6,s6 ; sext.w s8,s8 *)
  do 12 zstep.
  rewrite (sel_sx32U pe em), (sel_sx32U pn nm), (sel_sx32U pc cm) by lia.
  (* sd s0,24(s4) ; sw s1,36(s4) ; sd s2,40(s4) ; sw s6,48(s4) ; sd s3,56(s4) ; sw s8,64(s4) *)
  do 6 zstep.
  (* mv a0,s7 ; mv a1,s4 ; jal inflateGetHeader *)
  do 3 zstep.
  eapply K; [exact eq_refl| exact eq_refl| exact eq_refl| | exact MU| exact WM| eassumption].
  unfold hcellsIH. eassumption.
Qed.

(** +0x24d8: back from inflateGetHeader (a0 = rc): s7 := rc ; the header line's arguments (a2 = WB_OF hn from the byte at
    sp + 264, a3 = emax, a4 = nmax, a5 = cmax, a6 = rc ; a1 = the format a_target_run_72) ; jal dsl_note *)
Lemma uih_s15 : forall (Q : machine_state -> Prop) (SP hnv emx nmx cmx : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 emx)
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_IH_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 emx)
                   (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) rc x17
                   x18 x19 x20 x21 (Z_to_bv 64 nmx) rc (Z_to_bv 64 cmx) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 emx) rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 (Z_to_bv 64 nmx) x23 (Z_to_bv 64 cmx) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_GH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB EXR NXR CXR HN K.
  unfold U_IH_RET_GH, U_IH_RET_NOTE, U_IH_FMT in *.
  (* mv s7,a0 *)
  zstep.
  (* lbu a0,264(sp) *)
  pose proof (rw_cells_C8_loIH _ _ _ HN) as HN1. zstep. clear HN1.
  (* add a2,a0,-64 ; auipc a0 ; add a1 = the format ; add a0,sp,504 ; mv a3,s1 ; mv a4,s6 ; mv a5,s8 ; mv a6,s7 ;
     jal dsl_note *)
  do 9 zstep.
  rewrite wb_of_add64IH.
  exact K.
Qed.

(** +0x2504: back from the header line: rc = 0: s10 := 0 and the ihdr record (the header, the three buffers, their maxima,
    0) at statics + 40, s8 := the statics ; rc <> 0: s10 := 1, s8 := the statics. Then s11 := 1, s6 := sp + 696,
    s3 := the FNV basis (band B @224), s5 := the op index saved at sp + 144 ; on to +0x256c *)
Lemma uih_s16 : forall (Q : machine_state -> Prop) (SP H pe pn pc emx nmx cmx : Z) (k : pconst) (af rp : Z)
    (rc w144 w40 w48 w56 w64 w72 w76 w80 w84 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= H < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  mem_inv psegs m -> PCONSTS m SP k af rp -> rw_cells psegs m (SP + 144) [C8 w144] ->
  rw_cells psegs m UIH_REC [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84] ->
  (* exit E: rc <> 0: s10 = 1, no record *)
  (bv_unsigned rc <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pn) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 H) w144 (Z_to_bv 64 (SP + P_VH_OFF)) rc
                      (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 1) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs))) ->
  (* exit O: rc = 0: the ihdr record, s10 = 0 *)
  (forall (m' : word -> option byte), bv_unsigned rc = 0 ->
     rw_cells psegs m' UIH_REC [C8 (Z_to_bv 64 H); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
     munch [(UIH_REC, UIH_REC + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx) (Z_to_bv 64 PDSL_STATICS) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pn) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 H) w144 (Z_to_bv 64 (SP + P_VH_OFF)) rc
                      (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 0) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 H) x21 (Z_to_bv 64 nmx) rc (Z_to_bv 64 cmx) x25
                   x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR PER PNR PCR EXR NXR CXR MI ST S144 IH KE KO.
  unfold PCONSTS, const_cells, const_cellsB, const_cellsC, P_BAND_OFF, P_BANDB_OFF, P_BANDC_OFF in ST.
  destruct ST as (STC & STA & STB).
  unfold U_IH_RET_NOTE, U_IH_X, P_VH_OFF, PDSL_STATICS in *.
  pose proof (munch_refl [(UIH_REC, UIH_REC + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz s7 *)
  zstep.
  destruct (Z.eq_dec (bv_unsigned rc) 0) as [R0|RN].
  2: { brfU.
       (* li s10,1 ; ld s8,136(sp) ; j +0x255c ; li s11,1 ; add s6,sp,696 ; ld s3,224(sp) ; ld s5,144(sp) *)
       do 7 zstep.
       apply KE. exact RN. }
  brtU.
  (* li s10,0 ; ld a0,136(sp) ; sd s4,40(a0) ; sd s0,48(a0) ; sd s2,56(a0) ; sd s3,64(a0) ; sw s1,72(a0) ; sw s6,76(a0) ;
     sw s8,80(a0) ; mv s8,a0 ; sw zero,84(a0) ; li s11,1 ; add s6,sp,696 ; ld s3,224(sp) ; ld s5,144(sp) *)
  do 15 zstep.
  eapply KO; [exact R0| eassumption| exact MU| exact WM| eassumption].
Qed.

(** +0x256c: s7 := 255 ; s4 := 8 ; j P_ACCT (the shared accounting tail at target_run+0x2944) *)
Lemma uih_x : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 8) x21 x22 (Z_to_bv 64 255) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U_IH_X, P_ACCT in *.
  (* li s7,255 ; li s4,8 ; j +0x2944 *)
  zstep. zstep. zstep. exact K.
Qed.

(* ======================================================================================================= *)
(** ** PART 2: the arm, under the proof's import list (src/U_A18_proof.v, the walk module import dropped)   *)
(* ======================================================================================================= *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts ArmKitP ZArmsD BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.   (* udecZ_length / sdecZ_length, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 igethdr_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require IgethdrCloseO.   (*         , the rc = 0 close; used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A18.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas restated (RULING    ; each names its 11-15 source) *)
(* ===================================================================== *)

(** 11-15 D17b/DP/Sp/P_arm_lib.v l.76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/PA_lib.v l.49 implMD_run_bind *)
Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

(** 11-15 D17b/DP/Sp/P_icopyO.v l.103 (zgrant_mf0O), over du/dsl_zalloc_spec_r2's zgrant *)
Lemma zgrant_mf0O : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** 11-15 D17b/DU/Sp/A_sites.v l.72 zgrant_dinv, over du/dsl_zalloc_spec_r2's zgrant; the vm_wf half is the zalloc site's own
    post (zallocA_post's vm_wf d'), so it is a premise here instead of zgrow_wf *)
Lemma zgrant_dinvU : forall (d : DS) p t, dinv d -> vm_wf (zgrant d p t) -> 16 <= t <= 16 + 65536 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; unfold zgrant in *; dvcbn; try assumption.
  all: first [ (rewrite L; change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)); cbn [snd]; lia)
             | (constructor; [cbn; lia| exact A]) ].
Qed.

(** machine steps after a model step's post (Lib/ITree.v impl_mono with an evt continuation; Spec/Monad.v implM_mono) *)
Lemma implM_post_evtU : forall {A} (c : Monad.M PState A) s (Q Q' : A -> PState -> machine_state -> Prop) ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') -> implM psegs c s Q' ms.
Proof.
  intros A c s Q Q' ms H HQ. unfold implM in *. remember (c s) as t eqn:Et. clear Et. revert ms H.
  induction t as [r|n k IH]; intros ms H; cbn in *.
  - destruct r as [|[a s']]; cbn in *; [apply evt_done; exact I|]. eapply evt_cut; [exact H|]. intros ms' X. exact (HQ a s' ms' X).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
Qed.

(** a written word cell is some 8 junk bytes (for pscratch) *)
Lemma c8_cb8U : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists bs, rw_cells psegs m A [CB 8 bs].
Proof.
  intros m A w H. exists (le8 w). eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn; repeat split; try reflexivity; try tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
Qed.

(** the arm's window at / above SPF: V, the hn word @264, the op-index save word @144 *)
Definition W18 (F : actxP) (a : Z) : Prop := hnWinO F (ac_sp F + P_WIHN_OFF) a \/ (ac_sp F + 144 <= a < ac_sp F + 152).

Lemma W18_arm : forall F a, W18 F a -> winArmP F a.
Proof. intros F a H. unfold W18, hnWinO, winVP, winArmP, P_V_OFF, P_WIHN_OFF, P_S_OFF, P_SAVES_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *. lia. Qed.

(** a cell list's byte size, computed once (cbn over a large CB size walks its unary nat: 23 s for 16384) *)
Ltac szU := match goal with |- context [Z.of_nat (cells_size ?cs)] =>
              let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.

Section HnU.
  Context {rc : runConstT}.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.42 *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.50 *)
  Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
    munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
    presP F W m m'.
  Proof.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_infhdrO.v l.399 presP_storesIH: stores to stack ranges at/above SPF, each inside the window W *)
  Lemma presP_storesIH : forall F st (L : list block) m m' (W : Z -> Prop) (Ws : list (Z * Z)),
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F ->
    Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ (forall a, fst iv <= a < snd iv -> W a)) Ws ->
    munch Ws m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st L m m' W Ws HP AOK FW MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    assert (OUT : forall l h, ac_sp F <= l -> (forall x, l <= x < h -> W x) -> ~ (l <= a < h)).
    { intros l h Hl HW Hin. unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
      - exact (H2 (HW a Hin)).
      - destruct HC as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - lia. }
    apply MU. rewrite wa_unsigned by lia.
    clear MU WM. induction FW as [|[l h] Ws' [F1 F2] FW' IH]; cbn; [exact I|]. split; [apply OUT; assumption| exact IH].
  Qed.

  (** the model's table steps of the tail, each one pure (11-15 D17b/DP/Sp/P_infhdrO.v l.87-115, same names) *)
  Lemma implMD_hd_newIH : forall {B} (h : gz_header) (k : Z -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) h)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_new h) k d) st Q ms.
  Proof.
    intros B h k d st Q ms H. unfold ZArmsGen.hd_new.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) h))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold zt_new_head. cbn beta iota zeta.
      unfold DslPrimD.tput. apply implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
  Qed.
  Lemma implMD_ib_putIH : forall {B} (id : Z) (b : ibufs) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.ib_put id b) k d) st Q ms.
  Proof.
    intros B id b k d st Q ms H. unfold ZArmsGen.ib_put.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.
  Lemma implMD_hd_putIH : forall {B} (id : Z) (h : gz_header) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_put id h) k d) st Q ms.
  Proof.
    intros B id h k d st Q ms H. unfold ZArmsGen.hd_put.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.

  (** the arena chain reads only each block's 16-byte header *)
  Lemma arena_chain_hdrsU : forall m m' (ar : list (bptr * Z)) head (LA : list block), arena_chain psegs m head ar LA ->
    (forall b cs, In b LA -> 16 <= blk_size b -> cells_size cs = 16%nat -> rw_cells psegs m (blk_addr b) cs -> rw_cells psegs m' (blk_addr b) cs) ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros m m' ar. induction ar as [|[bb t] ar IH]; intros head LA H K; destruct LA as [|[[b' A0] sz] LA']; cbn in *; try contradiction; [exact H|].
    destruct H as (E1 & E2 & E3 & E4 & E5 & next & C & R).
    split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5|].
    exists next. split; [exact (K (b', A0, sz) [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] (or_introl eq_refl) ltac:(cbn [blk_size snd]; lia) eq_refl C)|].
    apply IH; [exact R|]. intros b cs Hb. apply K. right. exact Hb.
  Qed.

  (** two blocks of one heap are the same block or lie apart (RHEAP's duplicate-free ids and disjoint ranges) *)
  Lemma blk_apartU : forall st L m hb b, RHEAP st L m -> In hb L -> In b L ->
    b = hb \/ blk_addr b + blk_size b <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr b.
  Proof.
    intros st L m hb b HP Hh Hb. destruct (bptr_eq_dec (blk_id b) (blk_id hb)) as [E|NE].
    - left. exact (nodup_map_inj blk_id L b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb Hh E).
    - right. exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb Hh NE).
  Qed.

  (** a relation the closes turn into librep: the opened invariant rides the inclusion *)
  Lemma minvc_weakenU : forall (P Q : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop) F d st m c,
    (forall m d ps LA LBL, P m d ps LA LBL -> Q m d ps LA LBL) -> MemInvPc P hp F d st m c -> MemInvPc Q hp F d st m c.
  Proof.
    intros P Q hp F d st m c PQ (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & REST).
    exists LA, LBL, errv. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|].
    split; [exact SCR|]. split; [exact HP|]. split; [exact (PQ _ _ _ _ _ LR)| exact REST].
  Qed.

  (** stores into the payload of one of the arm's arena blocks keep every client address (pclient: the caller's blocks, the
      stack at/above SPF, the globals) *)
  Lemma presP_heapU : forall F st LA LBL m m' (W : Z -> Prop) hb l h,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In hb LA -> blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st LA LBL m m' W hb l h HP AOK Hh HL HH MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in ALO.
    assert (HhL : In hb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hh).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HhL) as (R1 & R2 & R3 & R4 & R5).
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I]. intros Hin.
    unfold pclient in HC. destruct HC as [[H1 _]|[(b & Hb & Hr)|[H3 _]]].
    - lia.
    - assert (NE : blk_id b <> blk_id hb).
      { apply (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb).
        apply in_or_app; left; exact Hh. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb) HhL NE) as DJ. lia.
    - unfold PRELRO_LO, GLOBALS_TOP in H3. lia.
  Qed.

  (** a block of a duplicate-free list is none of the blocks after it *)
  Lemma nd_neU : forall (L l r : list block) x y, List.NoDup (map blk_id L) -> L = l ++ x :: r -> In y r -> x <> y.
  Proof.
    intros L l r x y ND EL Hy E. subst y L. rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [map] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. apply in_map. exact Hy.
  Qed.

  (** THE ARM'S STORES INTO ITS OWN HEAP BLOCK: everything of the opened invariant but the library relation rides a write
      into the payload of an arena block [hb] (not one of the scratch blocks) *)
  Lemma heap_frameU : forall F (d : DS) st m m' (c : vmc) LA LBL errv hb l h,
    pactx_ok F -> In hb LA -> blk_size hb < 8208 -> blk_addr hb + 16 <= l -> l <= h -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c /\ PCONSTS_any F m'
    /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_ok m' d LA /\ RHEAP st (ac_lb F ++ LA ++ LBL) m'
    /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st)
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegs m' RERRNO [C4 errv] /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ stk psegs m' (ac_lo F) (ac_sp F) /\ rauxv_ok m' (ac_ab F).
  Proof.
    intros F d st m m' c LA LBL errv hb l h AOK Hh HSZ HL LH HH MU WM V BAND CH SCR HP ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR ST AUX.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (HhL : In hb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hh).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HhL) as (R1 & R2 & R3 & R4 & R5).
    (* image cells, stack cells, other blocks, block headers: apart from [l, h) *)
    assert (IMG : forall a k, AddrU.img_lo <= a -> a + k <= AddrU.img_hi -> disjoint_from [(l, h)] a k).
    { intros a k X Y. cbn [disjoint_from]. split; [| exact I]. lia. }
    assert (STK : forall a k, ac_lo F <= a -> disjoint_from [(l, h)] a k).
    { intros a k X. cbn [disjoint_from]. split; [| exact I]. lia. }
    assert (BLK : forall b a k, In b (ac_lb F ++ LA ++ LBL) -> b <> hb -> blk_addr b <= a -> a + k <= blk_addr b + blk_size b ->
                  disjoint_from [(l, h)] a k).
    { intros b a k Hb NE X Y. cbn [disjoint_from]. split; [| exact I].
      destruct (blk_apartU _ _ _ _ _ HP HhL Hb) as [E|DJ]; [contradiction| lia]. }
    assert (HDR : forall b, In b (ac_lb F ++ LA ++ LBL) -> 16 <= blk_size b -> disjoint_from [(l, h)] (blk_addr b) 16).
    { intros b Hb S. cbn [disjoint_from]. split; [| exact I].
      destruct (blk_apartU _ _ _ _ _ HP HhL Hb) as [E|DJ]; [subst b; lia| lia]. }
    assert (NEB : ac_buf F <> hb).
    { intros E. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
      apply (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) (ac_buf F) hb ND INB); [apply in_or_app; left; exact Hh| rewrite E; reflexivity]. }
    assert (LP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (LC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| apply STK; unfold P_V_OFF; lia]. }
    split. { eapply pconsts_transport; [exact BAND| exact MU| exact WM| apply STK; unfold P_BANDC_OFF; lia| apply STK; unfold P_BAND_OFF; lia
                                       | apply STK; unfold P_BANDB_OFF; lia]. }
    split. { eapply arena_chain_hdrsU; [exact CH|]. intros b cs Hb S Hc C. eapply rw_cells_transport; [exact C| exact MU| exact WM|].
             rewrite Hc. change (Z.of_nat 16) with 16. apply HDR; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact S]. }
    split.
    { destruct SCR as (S1 & S2 & S3 & S4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SS & J1 & J2 & J3).
      split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app. right. exact Hb. }
      split. { eapply rw_cells_transport; [exact SS| exact MU| exact WM|]. szU. apply IMG; unfold PDSL_STATICS; cbn; lia. }
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. szU.
               apply (BLK (p1, A1, 8208)); [apply INS; right; right; right; left; reflexivity| intros E; rewrite <- E in HSZ; cbn [blk_size snd] in HSZ; lia
                                           | cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia]. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. szU.
               apply (BLK (p2, A2, 16400)); [apply INS; right; right; left; reflexivity| intros E; rewrite <- E in HSZ; cbn [blk_size snd] in HSZ; lia
                                            | cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia]. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. szU.
      apply (BLK (p3, A3, 32784)); [apply INS; right; left; reflexivity| intros E; rewrite <- E in HSZ; cbn [blk_size snd] in HSZ; lia
                                   | cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [| constructor]. right; right. exists hb. split; [exact HhL| cbn [fst snd]; lia]. }
    split.
    { destruct ALLOCINJ as (E1 & E2 & E3 & rest & LR & E4). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact E1| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact E2| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact E3| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - exists rest. split; [exact LR|].
        match type of E4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
        eapply rw_cells_transport; [exact E4| exact MU| exact WM| rewrite SZ4; apply IMG; lia]. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact F3| exact MU| exact WM| szU; apply IMG; cbn; lia]. }
    split.
    { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length.
      apply (BLK (ac_buf F)); [apply in_or_app; left; exact INB| exact NEB| lia| unfold zlength in IB3; lia]. }
    split.
    { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length.
      apply (BLK (ac_buf F)); [apply in_or_app; left; exact INB| exact NEB| lia| unfold zlength in IB2, IB3, LP; lia]. }
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| szU; apply IMG; cbn; lia]. }
    split.
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| szU; apply IMG; cbn; lia]. }
    split.
    { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
      cbn [outside]. split; [| exact I]. lia. }
    split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| apply STK; lia]. }
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn [fst snd]. unfold RAUXV_CELL. lia.
  Qed.

  (** cells ride a memory that agrees with the old one on their bytes (wview reads the byte first) *)
  Lemma rw_cells_eqonU : forall m m' A cs, rw_cells psegs m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells psegs m' A cs.
  Proof.
    intros m m' A cs [[Hwf HB] HW0] EQ. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf. rewrite (EQ (A + Z.of_nat i)) by lia. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      specialize (W2 i Hi). unfold wview in *. rewrite (EQ (A + i)) by lia. exact W2.
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.67 *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** 11-15 D17b/DP/Sp/P_icopyO.v l.216 band_presO (the r2 UBSan band in three pieces) *)
  Lemma band_presO : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
    (forall a, ac_sp F + P_BANDC_OFF <= a < ac_sp F + P_S_OFF -> ~ W a) -> PCONSTS_any F m'.
  Proof.
    intros F W m m' (af & rp & PCC & PCA & PCB) PR AOK NW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF in *.
    split; [| split].
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCC| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCA| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCB| exact PR| lia| rewrite const_cellsB_size; cbn; lia|].
      intros a Ha. apply NW. rewrite const_cellsB_size in Ha. cbn in Ha. lia.
  Qed.
End HnU.

(* ===================================================================== *)
(** ** the header's grants and fields at the header site                  *)
(* ===================================================================== *)
(** one conditional grant step of the arm's arena list (the join's outcome, ihJ below) seen as a growth of the list [pre] of
    the arm's grants in front of the pre-grant list *)
Definition gstepU (n : Z) (ok : bool) (pre pre' : list block) (p : Z) (b : block) : Prop :=
  (ok = false /\ pre' = pre /\ p = 0) \/ (ok = true /\ pre' = b :: pre /\ p = blk_addr b + 16 /\ blk_size b = 16 + n /\ n <> 0).

Lemma gstep_ofU {rc : runConstT} : forall (d6 dE d2 : DS) (c6 cE c2 : vmc) (LA6 LAE LA2 pre6 : list block) (n : Z) (eok : bool) (pe : Z) (R : Z -> Prop) (b0 : block),
  LA6 = pre6 ++ LA2 -> d_arena d6 = pin_names pre6 ++ d_arena d2 -> d_h d6 = d_h d2 -> d_t d6 = d_t d2 -> d_blocks d6 = d_blocks d2 ->
  pws c6 = pws c2 ->
  ((eok = false /\ dE = d6 /\ cE = c6 /\ LAE = LA6 /\ pe = 0)
   \/ (eok = true /\ n <> 0 /\ exists (pb : bptr) (Ab : Z), dE = zgrant d6 pb (16 + n) /\ cE = zgrow_c c6 Ab (16 + n)
         /\ LAE = (pb, Ab, 16 + n) :: LA6 /\ pe = Ab + 16 /\ rblock_range Ab (16 + n) /\ R Ab)) ->
  exists preE bE, LAE = preE ++ LA2 /\ d_arena dE = pin_names preE ++ d_arena d2 /\ d_h dE = d_h d2 /\ d_t dE = d_t d2
    /\ d_blocks dE = d_blocks d2 /\ pws cE = pws c2 /\ gstepU n eok pre6 preE pe bE /\ (eok = true -> R (blk_addr bE)).
Proof.
  intros d6 dE d2 c6 cE c2 LA6 LAE LA2 pre6 n eok pe R b0 E6 A6 H6 T6 B6 P6
         [(-> & -> & -> & -> & ->)|(-> & NZ & pb & Ab & -> & -> & -> & -> & _ & RA)].
  - exists pre6, b0. split; [exact E6|]. split; [exact A6|]. split; [exact H6|]. split; [exact T6|]. split; [exact B6|].
    split; [exact P6|]. split; [left; auto| intros X; discriminate X].
  - exists ((pb, Ab, 16 + n) :: pre6), (pb, Ab, 16 + n). split; [rewrite E6; reflexivity|].
    split; [change (d_arena (zgrant d6 pb (16 + n))) with ((pb, 16 + n) :: d_arena d6); rewrite A6; reflexivity|].
    split; [exact H6|]. split; [exact T6|]. split; [exact B6|]. split; [exact P6|].
    split; [right; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| exact NZ]]]]|].
    intros _. exact RA.
Qed.

(** 11-15 D17b/DP/Sp/P_infhdrO.v l.165 *)
Lemma rw_cells_addrIH : forall m A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs -> H. exact H. Qed.

(** 11-15 D17b/DP/Sp/P_infhdrO.v l.169 (over du/HdNew_r2's hdr_cellsO) *)
Lemma hdrO_of_hcellsIH : forall m s g pe pn pc,
  gzh_text g = 0 -> gzh_time g = 0 -> gzh_xflags g = 0 -> gzh_os g = 0 -> gzh_extra_len g = 0 -> gzh_hcrc g = 0 -> gzh_done g = 0 ->
  rw_cells psegs m s (hcellsIH pe (gzh_extra_max g) pn (gzh_name_max g) pc (gzh_comm_max g)) ->
  hdr_cellsO m s g pe pn pc.
Proof.
  intros m s g pe pn pc E1 E2 E3 E4 E5 E6 E7 H. unfold hcellsIH in H. unfold hdr_cellsO.
  rewrite E1, E2, E3, E4, E5, E6, E7.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H) as [H0 R1]. cbn [cells_size csize Nat.add] in R1.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R1) as [H1 R2]. cbn [cells_size csize Nat.add] in R2.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R2) as [H2 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R3) as [H3 R4]. cbn [cells_size csize Nat.add] in R4.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R4) as [H4 R5]. cbn [cells_size csize Nat.add] in R5.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R5) as [H5 R6]. cbn [cells_size csize Nat.add] in R6.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R6) as [H6 R7]. cbn [cells_size csize Nat.add] in R7.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R7) as [H7 R8]. cbn [cells_size csize Nat.add] in R8.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R8) as [H8 R9]. cbn [cells_size csize Nat.add] in R9.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R9) as [H9 R10]. cbn [cells_size csize Nat.add] in R10.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R10) as [H10 R11]. cbn [cells_size csize Nat.add] in R11.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R11) as [H11 R12]. cbn [cells_size csize Nat.add] in R12.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R12) as [H12 R13]. cbn [cells_size csize Nat.add] in R13.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R13) as [H13 R14]. cbn [cells_size csize Nat.add] in R14.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R14) as [H14 R15]. cbn [cells_size csize Nat.add] in R15.
  clear H1 H10 R15.
  split; [eapply rw_cells_addrIH; [| exact H0]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H2]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H3]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H4]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H5]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H6]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H7]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H8]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H9]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H11]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H12]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H13]; cbn; lia|].
  eapply rw_cells_addrIH; [| exact H14]; cbn; lia.
Qed.

(** 11-15 D17b/DP/Sp/P_infhdrO.v l.208-213 *)
Lemma zeros_repeatN_IH : forall n, 0 <= n ->
  length (repeatN (Z.to_N n) 0) = Z.to_nat n /\ map (fun v => Z_to_bv 8 v) (repeatN (Z.to_N n) 0) = repeat (Z_to_bv 8 0) (Z.to_nat n).
Proof. intros n Hn. rewrite repeatN_repeat, Z_N_nat. split; [apply repeat_length| apply map_repeat]. Qed.
Lemma bytes_repeatN_IH : forall k, Forall (fun v => 0 <= v < 256) (repeatN k 0).
Proof. intros k. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia. Qed.

(** the model's optional zeroed buffers (ZArmsGen.op_inf_header l.644-646) against the site's record premises *)
Lemma some_okU : forall (b : bool) (x : list Z), (if b then Some x else None) <> None -> b = true.
Proof. intros [|] x H; [reflexivity| exfalso; apply H; reflexivity]. Qed.
Lemma opt_zeros_lenU : forall (b : bool) n, 0 <= n ->
  (if b then Z.of_N (Z.to_N n) else 0) = match (if b then Some (repeatN (Z.to_N n) 0) else None) with Some l => zlength l | None => 0 end.
Proof.
  intros [|] n Hn; cbv iota; [| reflexivity]. unfold zlength. rewrite (proj1 (zeros_repeatN_IH n Hn)), Z2Nat.id, Z2N.id by exact Hn. reflexivity.
Qed.
Lemma opt_zeros_forallU : forall (b : bool) n, Forall (fun v => v = 0) (match (if b then Some (repeatN n 0) else None) with Some l => l | None => [] end).
Proof. intros [|] n; cbv iota; [| constructor]. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. exact Hx. Qed.
Lemma fits_igethdrU : forall eo no co (be bn bc : bool) em nm cm, 0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129 ->
  hdr_fitsO (igethdr_g eo (if be then Z.of_N (Z.to_N em) else 0) no (if bn then Z.of_N (Z.to_N nm) else 0) co (if bc then Z.of_N (Z.to_N cm) else 0)).
Proof.
  intros eo no co be bn bc em nm cm EM NM CM. unfold hdr_fitsO, igethdr_g. cbn.
  destruct be, bn, bc; rewrite ?Z2N.id by lia; repeat split; lia.
Qed.

(** a present buffer's maximum is positive (the     premises of du/igethdr_siteO_r2 rev 2): a grant step only with n <> 0 *)
Lemma opt_posU : forall (b : bool) n (pre pre' : list block) p bb (x : list Z), gstepU n b pre pre' p bb -> 0 <= n ->
  (if b then Some x else None) <> None -> 0 < (if b then Z.of_N (Z.to_N n) else 0).
Proof.
  intros b n pre pre' p bb x G Hn X. pose proof (some_okU _ _ X) as ET. subst b.
  destruct G as [(EF & _)|(_ & _ & _ & _ & NZ)]; [discriminate EF| rewrite Z2N.id by lia; lia].
Qed.

Lemma opt_capU : forall (b : bool) n k, 0 <= n < k -> 0 <= (if b then Z.of_N (Z.to_N n) else 0) < k.
Proof. intros [|] n k H; [rewrite Z2N.id by lia; exact H| lia]. Qed.

(** the header steps keep every field the frame relation reads *)
Lemma mf_ht0U : forall (d : DS) t h, d_pc d <= d_fe d -> mf 0 d (sd_h (sd_t d t) h).
Proof. intros d t h Hpc. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma mf_igethdrU : forall (d : DS) g slot z ist hn, d_pc d <= d_fe d -> mf 0 d (igethdr_d d g slot z ist hn).
Proof. intros d g slot z ist hn Hpc. unfold igethdr_d. destruct (igethdr_res d g ist) as [[i r] h0]. apply mf_ht0U. exact Hpc. Qed.
Lemma ob_igethdrU : forall (d : DS) g slot z ist hn, d_out_bytes (igethdr_d d g slot z ist hn) = d_out_bytes d.
Proof. intros d g slot z ist hn. unfold igethdr_d. destruct (igethdr_res d g ist) as [[i r] h0]. reflexivity. Qed.
Lemma pcfe_igethdrU : forall (d : DS) g slot z ist hn, d_pc (igethdr_d d g slot z ist hn) = d_pc d /\ d_fe (igethdr_d d g slot z ist hn) = d_fe d.
Proof. intros d g slot z ist hn. unfold igethdr_d. destruct (igethdr_res d g ist) as [[i r] h0]. split; reflexivity. Qed.

Lemma mf_t0U : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t Hpc. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). Qed.
(** D17b/DU/Tr2/SpineGlue2.v l.673 dinv_sd_t *)
Lemma dinv_sd_tU : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.


(** 11-15 D17b/DP/Sp/P_infO_lib.v l.54-114 (as U_A11 1cb16021 zjunk4_rangeO / junk4_le4O / rw_cells_c8_c4O) *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

(** the ihdr record's 48 bytes (statics + 40) as the arm's typed cells, out of any 88 bytes of statics cells (lr_statics) *)
Lemma rec_cells_ofU : forall m cs, cells_size cs = 88%nat -> rw_cells psegs m PDSL_STATICS cs ->
  exists w40 w48 w56 w64 w72 w76 w80 w84 : word,
    rw_cells psegs m UIH_REC [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84].
Proof.
  intros m cs SZ H.
  pose proof (rw_cells_merge psegs m PDSL_STATICS [] cs [] ltac:(rewrite app_nil_r; exact H)) as Y. rewrite SZ in Y. cbn [app] in Y.
  pose proof (rw_cells_split_CB psegs m PDSL_STATICS [] 88 (cells_bytes cs) [] [40; 32; 16]%nat Y eq_refl) as Z0.
  cbn [mk_CB_cells app] in Z0. clear Y.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) Z0) as [_ Z1]. cbn [cells_size csize Nat.add] in Z1. clear Z0.
  pose proof (rw_cells_cb_words m _ [] 4 _ _ Z1) as Z2. cbn [zjunks zcells app] in Z2. clear Z1.
  match type of Z2 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?r) =>
    pose proof (rw_cells_cb_words m _ [c1; c2; c3; c4] 2 _ [] Z2) as Z3 end.
  cbn [zjunks zcells app] in Z3. clear Z2.
  match type of Z3 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: C8 ?w5 :: C8 ?w6 :: []) =>
    pose proof (rw_cells_c8_c4O m _ [c1; c2; c3; c4] w5 [C8 w6] Z3) as Z4 end.
  cbn [app] in Z4. clear Z3.
  match type of Z4 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: C8 ?w6 :: []) =>
    pose proof (rw_cells_c8_c4O m _ [c1; c2; c3; c4; c5; c6] w6 [] Z4) as Z5 end.
  cbn [app] in Z5. clear Z4.
  do 8 eexists. eapply rw_cells_addrIH; [| exact Z5]. unfold PDSL_STATICS. cbn. lia.
Qed.

(** the header line (dsl.c "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n"; 11-15 D17b/DP/Sp/P_infhdrO.v l.234-258) *)
Definition hdr_lineIH (wb em nm cm rc : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma zline_inf_headerIH : forall wb em nm cm rc, -2^31 <= wb < 2^31 -> 0 <= em < 2^32 -> 0 <= nm < 2^32 -> 0 <= cm < 2^32 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_header_wb [PA_i wb; PA_u em; PA_u nm; PA_u cm; PA_i rc]
    (s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. ltac2:(KReplay.run1z (kr_t_U_A18_proof ()) [] "#'@jp%1p%2p%3p%4p%5p%6p%7p'2g0017S10Q!s%-g009SS11g005SS12g02:ES13g006jS14g005oS15g002VS16g003;S17O1O1S18Q!s@$4nS19Q!s%,!sD&:O1S1;O1S1<O1S1=O2S1>O1S1?f4O2g00:LS1@f4Q1>O2O2S1AQ11Q12g009nS1Bf4O2Q!sG%4Q!t:$Q16!s%1!t8&CO1S1DO1S1EO1S1FO1S1GO2S1H!t#%IQ!s%&Ag02:bS1Jf8g02<AS1K!t$$!sS$LQ1@Q1BQ18O2S1MQ12!s4$G!tT$!s1$HO2pB1000!s+%S1N!sK'!sY$Og02<iS1Pg02=ES1Q!t&%f1O3pB0000i202HapB0120S1RQ1OQ1P!si'!t'/!sF$SQ!tl&!vX$TQ!ta,=!ta,>!ta3U!s|'!tL%=!tL,!tF'V!tF1>!tF3Wp-!y1&IkS1Xg00JKS1YO1g00K7S1ZQ!s3'WS1[Q10f1O2S1\g00L5S1]Q10!sE$LSS1^g00M7S1_!s;'MbS1`g00NAS1aQ1ag00NaS1bg00OAS1cQ!sQ&Q1`Q!sG$Q!sB%eS1d!sB:PIS1e!u#%Q4S1f!{@$BO2S1gg00QWS1hg00R>S1i!sA$7O2S1jO4g00RaS1kO7S1lg01o2S1m!t27f3O6S1nO7g00@lS1oQ1aO1Q1lO8g00TK!sZ,bO2S1pg00Tmf0f2g00G7S1qg00U_S1rg00V?S1sO2S1tg00F=S1uQ!s>%_f0f2O2Q1sO3dg00WK!u>%f1O3O4S1vi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xd$4i254__p!s4%5!xO%!||%Q1Bf0O2S1wf1O2!s7&!x?$x!y,-4!s+$5f0Q1@f=!zk$f=f8O3i267__arith!tF$6S1yi276__sat4!s9$7i28!s6%5!s6$8i29!s6%6!s6$9i2:!s6%7!s6$:O2!ti'5!~A$g02=iS1zf8O!tq'!s2$!~p-9!~m/{O1S1|!s2%}!~`%~Q1Jf8Q1LQ1NQ1RQ1SQ1TQ1UQ1VQ1WQ1y!th%!t^%!tT%i2;!td%!s<%;O2Q!smJ!sg&!s]%i2<!sm%!s<%<!sm$g02?BS20f<O1!ub4@gS21f<!ub'!s2%!sF$9Q!uM&22O2O2Q20f9!sg3Q21f9!sb-9O1Q!sU%g02BGS23f=!u71K!#6[,FO1S24O1S25O2S26!#3{+25!#3{+4Q18!s7$S27!#4-128!#4-/25!#4-329!#4-/!sh0!sF$:!vr10Q1XQ1YO1Q!#4$%Q1\Q!#3l%Q1^!}g7Q!#3N8Q1lQ!#3L8Q1e!t7$jg00SAS2;g00ShS2<!s<$!#3X$8O2S2=g0028S2>!vI$O3O4Q1kO7O7S2?Q!~w+!tL[Q2;Q!tB%2=Q2>Q24!t20O8Q1pQ1v!~`%!~T%!~K%!~C%S2@!~5'wQ1@f0Q!#;G%2!#<H$xQ1@f1!w8$!w:04S2Bf0fDf?O!sv%6S2C!zl%i2=7!z|$10!s7$=i2>!s7&!tO%>i2?!s7&!sb%?i2@!s7&3!s7$@i2A!s7&!~n%A!~>'g02ChS2DQ10g02E0S2EQ1Gf=!{B$15Q1E!{-%@Q1Bf=!~X&!{L'D!vE$!sW$!#>}$2F!uK'O2S2GQ!{O426Q28Q29Q!yx2!ub&=!uF%!u;%!u0%!t}%i2B!u6&!#4n$BO2Q!t-V!t$6!su%i2C!t-&!#5f$C!t-$g02FKS2Hf>f9O2Q1u!vD%GiS2I!u|$DO1S2JQ2FO2Q2JO3Q2Hf@f;!sR'Q2IQ2J!vF0@O!#3=%!sT&!vs&!sT:B!sT-g02HFg02IdS2Kg013JS2Lg02KES2Mg02L\S2NfDO1Q2LQ!s8$N3S2OfC!s8'Q2OfB!s3/A!s3,Nf@O1Q1XQ2MO1O3S2PO3S2QO3S2RO3S2SO3S2Tg02OJS2U!u}%OgS2Vg02Q1S2Wg02QRS2XQ1sg00_jS2YQ2YQ1s!s+&!s/$O8Q2WQ2X!s:,!sF3S2Z!sI3!so+!si1!sf+!sl/!t11!tQ@!sZ-!tQ3[!sI0!so/!sI+\!t40!tt;[!uB0!sI/!so+]!t}3!sx1O8S2^!uh3!sl3!t46!uh@!so/2YO8g02R1O2S2_!z,%!s$81S2`Q!xi'RRS2a!z&%U!zl$V!t2$^!ul0!t>/!t^5\!wn6!uL2!t]&S2b!tP'c!tP+S`S2d!{B%!tP5ZQ!sY,e!sG'd!{c%!sT5X!v+/!tx1S2f!sq-g!sq,A!sq9!x<%f!u1+O1S2h!sO'a!|r$2LQ10Q15Q1|O1S2iQ1XQ10!}'%jO3!s$5S2k!s[$Z!#:R$!sf,9!#BW0!#O['2lO1S2m!s2%nO1!s[0!sO%9Q2mO1S2oO1!sM%p!sI616Q!sq%qO1S2r!sQ%!tN1!s%+{O1S2s!sI%!t>2!tQ4!t$%rO1S2t!tL%u!uL6!tD%v!to'w!sz1!s_&x!s<&!sh06!v9-:O1S2y!tf'S2z!sN'G!u?62yO1S2{!u:619Q2vO1S2|!uB71;O1S2}!t0%~!x?-30!x?7!xE&31!xE/!s[&!yB$!s9%g02TnS32!#7y&!xo2G!uq7!vy%!xD'33!sJ'!v\116Q!t|%O1S34Q!tt'S35!s,%6!tgDVQS37!#9P&!tg;pQ!sw'8!swAQ37!#:7&!sr:!uR%!wD%S39!t#+:!t#EA!tsA!y#'39!u~-;!s}C2!~%+!s}'j!sN$!s4%O1S3<O3S3=O3S3>!sz%?O3S3@!s2%AO3S3B!s2%CO3S3D!s2%EO3S3F!s2%Gg006MS3HQ!s%A1BQ15!zy%3IO2S3JQ21fDO1O2S3K!sB$lO1S3LO2S3MQ1zfC!sB%NQ!s:%OQ1zfB!s:%P!s:&QQ1zfA!s:%R!wD$CO1S3SO2S3TQ21f@!sB%U!sB$7!s3%Vg00BWS3Wg003`S3Xg00aJS3Y!v6$!v9,!s0$2S3[O1S3\Q3XQ3[Q3\g02WmS3]g00o8S3^Q!s%~!s%Qg00oWS3_!u5%`O1S3aO1S3bO1S3c!#3c&!s$YS3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3!x4$mO1S3nO1S3o!|%0!#5K%C!s},!#7x&!#5z'!#384!~~534!s8'~!s8'p!t63!#5w&S3q!t$4p!t$W!sn539!sni!~</!s\;!#9:+i!se'B!#7i-rO3S3sO3S3tO3S3u!#7f+vO3S3wO3S3xO!#8#/yO3S3zO3S3{!s?1|O3S3}O3S3~!s?040O3S41O3S42Q2T!~5&!#J#$31O2O2O4Q3YQ!|I$Q3\f0g00^FS43Q3[g00bVS44!sD&2!#4C+31f1O3f0O4O2i2D1pi2E2psi2F1rn200112D00012112E12FS45Q1oQ!}O$46i2G1xn10112G00021!sU%Q3\Q1u!tS$Q!tN$Q!tI9!s4/!#6A8E!#6A0!#9mBQ37!#;Q2!#9OF!#:C1!#9%F!#:&1!#8]FAO1Q3=!xC/!s$5!#7oA!#7_$!#Su$3LO2Q1z!#7m$!s4+C!s40B!s4%SO2Q21!#7S$!#74+O4O2S47O3i2H1opB012HQ3WQ!#6n0YPS48Q3Jg02ZlS49!{a$Bg021CS4:!#U;%Y!|1$iO6S4;Q!#Pp$O3S4<!zO1!s}+Q3]Q3nQ4!x}$!#Pv$F!vn%!s3%E!s3/!#Qd'Q2N!wp$!#Q8+4=O3S4>O3S4?!{'%!t?2!z;=!wi5f4f1O3!{r'!{b00!{b'@Q46!{U/0!sH$i2I3ps1i2J4cnt'!|E3I12J!s^2!|52!v7+f0Q45!sR947O3!wj0!uR2!#D3%3KO4O2!t$5!t1/!w[LG!wN/!wh;!#VN$!w[-AO3S4BO3S4C!w[&!vV:!vGM!v3L!uC0mQ3~Q2S!|G$K!#6%&6!#6%6!#4T>6!#5w+!#5g8D!xKJ!wI=!zeOQ32fHO1!zjEE!w:8!viV48Q3MQ!~X'Q!~S-3qQ15Q2sO1O6S4FQ!#\8$O3S4G!y{?lQ3|Q4?!y1i!w,=!|d0!wk:!vDd!}<3!#9C$3N!}<B!}NS!vQ%C!|\j!v'{!u%0kQ3{Q2R!}4$N!}4'8!}4S8!}4CH!y,\!}Fk7fG!}FGI!v{:!wS~!wS%48Q3OQ!}U%B!}U%J!z&?jQ3yQ4>!}U~!}U1!wW8!xF;!ve~!ve9!~?5BO1Q3P!~?T!z6F!wM6B!~Qj!vm~!vmP!uY0iQ3xQ2QQ3HQ3P!#3%&:!#3%R:!#3%BK!zYn!x'=!#3;RF!#3;FL!w5:!x=~!x=Y48Q3Q!#3k%A!#3k$M!{D?hQ3vQ4=!#3k~!#3kA!xA8!yB;!wO~!wOi!#4U4AO1Q3R!#4Ue!vG8!xIDA!#4gi!wW~!wW~\!v11gQ3uQ2PQ3HQ3R!#5?&;!#5?R;!#5?BN!tj9!xm~!xm%!#5QRE!#5QFO!wG:!y#~!y#~!y#-48Q3TQ!#Xw$@!#6%$P!|^?fQ3s!#Sf&!|cSS4Q!y&~!y&-!y3/!zF;!xA~!xA~!xA>!#Yy4@O1Q3U!#6sw!w19!xM:!wI~!wI~!wIV!v3,]Q3eQ3r!|8'Q3HQ3U!$5@&j!#6jQ2j!#6j9!#4M'R!u/9!xd~!xd,!#\+`D!#6|FS!w^:!~9~!~9~!~9e<Q3V!~5~!~5/!xX/!y};!wf~!wf~!wfh1q!wf7G!wf&S4TO2!~k6VO4g02\BQ3d!{}+!sC/O6!#<Z%2!$6G$jQ3rO3!sI,U!sf$]ZS4UQ3e!sF%!sD-Q1tQ!$U9%2_2S4V!sh&!$U>'2`IS4W!$BZ2CO2O2S4XO2S4Yg02`kS4ZQ11Q1@Q2JQ4X!$C>1!sP%[Q4XO3!$H+&Q4XQ2J!sO+4[Q2JO3!t#%\!$Cv5D!sA%]O2S4^!sX$!te$!s7%_Q!tN0]!s},^Q4]!tC/]!tC0^!tC-`!tC6E!sA%aO2S4b!tC-!s7$c!tC1a!s},bQ4a!tC/a!tC0b!tC-d!tC6F!$;g$S4!$N5$!$T{8p-0!s%/!sP$!s%-2LQ1Yg01m<S4fg01kjS4gQ10g01lSS4hQ10Q3cO2Q!s<$Q!s7&b!s73a!s73`!s73^Q3_O1O2!s6'_O2O3O3S4iO3S4jO3S4kO3g01mhS4lO2!{+$Y!#Dm$mQ1!$`;&1nTS4n!s~$!s+$!$`G$4O2f2g0153S4o!{c$O4S4pf1!sL05O2f3Q!sG+O4S4q!$T0Z!$R_?!$So$!$24'4rQ1hQ!$`D%{O2S4s!$Rj%Q!$`797O6S4tO7!$T9+!tlm!t\&j!tQ&S4u!tT;8O6S4v!tT~!v2'CO2S4w!t_+x!t_;9O6S4y!t_~!t_'9!x%+z!td+{!td;:O6S4|!td~!td'6!td+}!td+~!td;;O6S50!td/!zq@gQ1hg015QS51Q10Q!s+Y1g!{c&3IO2O3S52Q1jO3S53!s>'LO2S54O3S55Q4}O3S56Q!s6%7Q4zO3S58!s6&9Q4wO3S5:!sa'S!sy%;Q4sO3S5<!$\>&8!s$'!$\D@i2K4__x2!s4$Ki2L4__x!sB%Li2M4__x4!s4$Mi2N4__x5!s4$N!s+$5i2O4__p!sd%Oi2P4__p!sd%Pi2Q4__p!sd%Qi2R4__p!sd%R!#6}A!$cy/f4O2S5=f5O!$g_1f1O2f7!s<45O2S5!$YM%1Q5>!$Y'$!s0$!$\T&B!$0<@!t9$3LO2f6!s/'7!s/'8!$0$%f9O2S5?!$dN0!s+8!$j}&K!s+$L!s+$M!s+$N!$k=$!s+$O!s+$P!s+$Q!s+$Rf0!$j'%NO1Q1}O2S5@!s8&M!s8+A!s8&L!s8+B!$gA%OO!$gA$S5C!s8&K!s8&!s2'!s]'!sv&!t7%!s`%fAfBfCfDfEO!$]j$6i2S!$]^%!$jP$Si2T!s7&!$ir$Ti2U!s7%2!$b+$Ui2V!s7&!z7%Vi2W3z1!$lv$Wi2X3H!s3&Xi2Y3z!$^`%Yi2Z3H!s3&Zi2[3z!$`&%[i2\3H!s3&\!x9'UO2eQ4YQ4\Q!#@i%_Q4`Q!#?X%cQ4dQ!#>J^!#<V+Q!#;_[4t!#5#AsQ1h!~0&!wz%D!$g>'!#6?Y4v!$h^C1hQ!t6+S5E!t9]y!uTBw!uT,!zb%F!tD+G!tD]|!tDBz!uW$!t9,H!t9\50!t9B}!t92I!#9XJ!#8u%<Q4rO3!vD-!$XS1!s%e<O1S5JO1!s$US5KO2S5L!#9OQ!#9G$!#9?$!#97$!#9/-!#9#$!#8w$!#8o$!#8gIf5Q12f4!$uK%Q11f7Q12f1!s7-9Q12f5!z$&M!s:%;Q!s0'=!s0&2Q3HQ5?!#Eg+Q5K!#7t~!#7t%!$oG%!#6k$O2S5N!s=2M!s=%O!s=2L!s=%PQ!$xZ0O!s=%Q!s=2K!uG$!#85V!#8&$!#7w$!#7l$!#7a$!#7Z$!#7S$!#7L$!#7E$!#7>$!#77+3Vg02aES5RO2eO8O6Q4Pg02bNS5SQ3Tf@!#7Pj!y-02LQ1YQ4fQ4kQ!#M=15T!#7e+!#M8$pf1!#Li%3O2S5UO4S5V!#8#Z!#JE;6O6S5WO7S5X!#57ZxQ4tO7S5Y!sg[{Q4vO7S5Z!sg[~Q4yO7S5[!#GVMQ5;!#311!#3/W!#3%6!~x<!#D//0O2S5\!#De$]Q11Q5=f6O2S5^!s3&8O2S5_!s3&:O2S5`!#DEBJf4!#D0&!#DK7S5aQ3SO2S5b!#3K?!#3E<!#3?5f0Q5@Q5AQ5BQ5C!}~@!}|'<S5c!~#i1BQ3T!#B8m!ww0!}K-!}1\5WQ5EO7S5d!{D[tQ5GO7S5e!#BA\5HO7S5f!#Ao\5IO7S5g!#>lO;!#>d+2vO1S5hO2S5i!#?#$!#=?3!}4~!}4'f4Q12f!#F9&jO2S5kQ11f6!#=B$!#<x$lO2S5mQ11f8Q!s3%nQ11f:!s3&o!#=%&bQ5h!#<|D!|WTNQ5OQ5PQ5Q!|WKp!|Wi3HQ3T!uJ&R!|_b!sA$!%5Fk!z%>g02cmS5qQ10!%3z/1<!#<C$rO2!#^n/!%4jF5r!#LB'S5s!{X+5s!%4hC5tQ!#84+?f0O2!%4o%!%2:$5u!sB,!%2q$f1!sB&!yF/S5vf0fKfF!%4v&!xHa!t@'@!t@%@!t@&eO5!#ml%!$1u'TO4g02dPS5wQ3fQ3tQ4;Q3s!%/B1Q3TQ1qQ3XQ3Yg02eiS5x!#wg&O2S5yO1S5zQ43Q5yQ44Q!sD,!su%O4O2S5{O2Q1uQ5zg02g?S5|Q3tO1Q5{O3d!#nm-hYS5}g02i7S5~Q2xQ3pO2O1!#nw$S60O9!u<&!%#K&3;Q3uO3!uG$RO4Q4U!uX$;!u['R!t++Q4V!sT&!#on%!#99~!#99H!#BbD!#BCD!#A|D!#A]Q:!#7O~!#7O65]Q5^Q5_Q!#@~'5a!#6clQ!#?`nR!#?`~!#?`K!#?AD!#>zD!#>[D!#><K;!#=v~!#=v<5kQ5mQ5nQ!#=:$5b!#=2oQ!#<VkTQ!#Q',Mg02iTS61Q3QfA!yah!v0,!#P}+j!#P}262!#P}1!#Px$2O2S63f1Q5UO4S64!#P}s5O6S65O7S66!#P<\5WO7S67!#P<]tO7S68!#5]O9!{60!{4R!{-1!z}61Q5\f3O2S69!#P51!s;$:f5O2S6;Q11Q6:f7O2S6<!#Os<Jf3!#O[&!#Ov-S6=!#qz$6>!|#:!{y7!{s0!#OR+C!#Eo:DfEO9S6!#ZGi1BQ3Q!#6dj!w7,!{f-!{L\65!#O@$6@!zHZ5W!#NW$6A!{1[t!#NW$6B!#NWO9Q!#ND9!{<tf3Q5jO2S6C!#dB'3!#M~$6DO2S6E!#dH$!s3%F!#KM%6>!#MqA!zdH!#M_$Q!zdBG!zdi3HQ3Q!#MS~!#MSC!%ZX,2?!#KpC6HQ10Q!%YH0!%Y]$!#KP/6If0fLfG!#KPnBfA!#KP$A!t@&!#KP+!$d`'QO4Q5wQ3hQ3wQ4FQ3v!%St'PQ3QQ1qQ!#K%:FQ3vO4O2S6!$6J%5zQ5|Q3wO1Q6J!#J|-Q5}Q5~Q3q!#Jr1K!#Jr'j!#Jr&:Q3xO3!ti$P!#Jr%i!s<%!s:%!#Jr0!sT$!#JrnQ!#4eX!#<QD!#<2D!#;kQ8!#3U~69Q6;Q!#;>'6=!~}[Q!#:;nP!#:;~!#:;E!#9tD!#9UD!#96K9!#9'~!#9'$6CQ6EQ!#8[$6>!#8S]Q!#8'kQ!#I$-JQ61Q3OfB!xce!uh&!#Hu+i!#Hu3L!#Hu163f1!$@S+S6M!#Hps4O6S6NO7S6O!#H/\!#IY$P!#3BO7!yl-!yjL!yd'!y[01Q5\!#L9$Q!#Gs12!#G8$S6R!#Gc6Jf2!#GT&3O2S6S!#GT%T!zA4!z;1!z5&!#GB%C!#?R3EO6S6U!zKi1BQ3O!#3yg!|~'!yy,!yd\6N!#G0%V!yIZ65!#FG%W!#FGO7!#FG8!yTbf2!#F3%X!#mJ'2Q!%|r%6Y!#E{&T!#E{;!y3<N!#Ef%!y35Z!y3i3HQ3O!#E]j6HQ6If0fMfHO2S6[!tqg!#D1&B!#D1$B!#D13!%5n'O!#D1%jQ3zQ4FQ3y!%q4'QQ3O!#D1Ay!#D1$\!#D1/zO1Q6\O3dQ!#Cj,l!#Cj&8Q3{O3!tJ$N!#Cj%k!s<%!s:%!#Cj0!sT$!#Cjk!}AW!#7ED!#6~Q6!|Pk6QQ!#6^'6S!|,IQ!#5vnN!#5v~!#5v?!#5WD!#58K7!#5,p6XQ!#4j$6T!#4bKQ!#4FkO!#Ax-GQ61Q3MfC!wjb!sD$!#y\j4uQ1nO7S6]!|CP5!wf+!wdF!&9i,5\f1O2S6^!#?n0J!s<%_!#?_%`!#T>0!wb%f0Q5C!#96'O3S6a!wli1BQ3M!|Ie!w]p1n!#?@%b!#>WO5!#>W6!whPf1!#>C%c!#>/&`!#>/5!w[0Q!w[0d!w[i3HQ3M!#=irNfIO2S6e!tqg!#=i&C!#=i$C!#=i3!%Vg'M!#=i%lQ3}Q4FQ3|!%Rr%Q2RQ3M!#=iA|!#=i$f!#=i/}O1Q6f!#=i1n!#=i&6Q3~O3!tJ$K!#=i%m!s<%!s:%!#=i0!sT$!#=ih!{iY!#4%Q3!{?W!#3w'6_!{,7Q!#3RnK!#3R~!#3R>!#33K5!#3$\!~v%6`!~n:Q!~^lM!#<%-<Q5SQ3JfD!v44!#Uj%!v9,!yXF2!$5+'!um9!x7'JO2S6gf!$^,$6Q6ge!tMa!#7K%2!#7K4!tX?3HQ3JQ5hO2S6h!w=$!t`+12Q6h!#5ve5tQ5vf0fOf!ui$i!t,%!s+$!#5va?fD!#5v$D!$6>3oQ!%tb%J!#5v%nQ41Q4;Q40!%gf&2SQ3J!#5v>;Q40!#5v$j!#5v-41O1Q6jO3dQ!$5A,^Q3oO1!#5{&1Q42O3Q2TQ1B!#5{%o!s<%!s:%!#5{0!sT$!#5{&!zBf1g!zBI1BO2S6k!zB,k!zBc2!z7MJ!z+43J!}L-1u!%rk$k2Q2KQ2TO2Q4TO3eQ3W!wh+2!&;|%lPS6l!w>$2!&,9%6mQ!s8&EO2O3S6n!s[+1u!sf1Q3!s/'!%'k%f0O3S6oO3!%'_&!&>_%Q2a!%nC$!s3%!&=K%Q2d!&>p-!&=-,!&=\,!&<Q,!&=D,!&<1,AO1Q!&;n96pO3i2]1lpB012]!uv4!u_'7!&/h%6q!s8'C!uq%r!uqM!sx12!%xE$S6s!sU'6Q6o!tg'Q6p!%0/%!tb?!&18$6t!s8'A!tb%u!tbU!tS-!u&>7!xo'v!sU'8!u&-!u0O!&3-$6w!s8'?!u0%x!u0u!ty-!sF8q!sF':!uA4!uGM2!&53%6y!s8'=!uG%z!uG~!uGE!sF8t!sF';!ug:!umA!}1%!uLrf0!uKm!sF8!wm'!&%i$!s;%!&<n%!&1j$6!&1,%S6|!s/'}!v3OB!v3u!#5S0!v89f0Q!tvQA!tv~!tv>!#7Y0!x49f0Q!wC'!uHM!&P`$!uHR!z,,!uG~!#:0+!uLW@!wnV!#<1/!uQ~!uQ-!sJ&!}+8f0Q6{!up;!uv51q!u\,k!#DA$!ulKD!ulFC!ulFB!ulFA!ulB!x''!uqD2kO3eQ6yg02lkS6~!$q7J!&le&5JO1S70O2S71!&l]+7!$Yy$Q!&l]'!sH%2!#dm0S73!&l]/70!&l]374!&l]/!sh0!sF$5!$7tp!$\f,!$^TUQ!$^O45JO1O3S76O!$^OT7!#mp'!&l'D77!tN$!$^$'3Q72!%4q$!$9[$72!$9[378Q!#tKBi2^!%0p%!t<%^i2_!s7&!&ke$_!s+$!#O2AO2O6Q6mQ6~fD!ytH71Q73Q74Q!xM>77Q78f0fQfL!$;lG^!t~Swg02nOS79!$P,U!&l;;@Q2BQ!#avG!t~TtQ79!$0'U!tyBi!tywqQ79!#o+U!ty@f0fPfK!xyx!#@0Km!#8N@!#Dn+!#E69t!#8F@6w!#8B:6z!#83F!#EU$>O2g0302S7:!s6$!%h,%=O3!ua~!uaM6x!u;G@O2Q!u6&!%z2%?!u6~!u6/6u!thAB!th/BO1Q3A!thj6r!tB;D!tB/CO1Q3C!tBJ6n!st5F!st,!&I4%E!st3!sP&GO2!sa%O7i2`3H!&}9%`i2a3H!&}W%ai2b3H!&}u%bi2c3H!&~;%ci2d3H!&~Y%di2e2H!%Cp$ei2f2H!%D5$fi2g2H!%CL$gi2h2H!~:%hi2i2H!%C0$ii2j2H!tJ%j!#>}'!s+8i2k2rcpB012ki2l2cm!s2$li2m2n!s2%mi2n2e!s2%ni2o2wb!s2$oo").
Qed.
Lemma hdr_lineIH_len : forall wb em nm cm rc, 1 <= zlength (hdr_lineIH wb em nm cm rc) <= 239.
Proof.
  intros wb em nm cm rc. unfold hdr_lineIH, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.udecZ_length em) as L2. pose proof (PA_model.udecZ_length nm) as L3.
  pose proof (PA_model.udecZ_length cm) as L4. pose proof (PA_model.sdecZ_length rc) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ em). generalize dependent (udecZ nm). generalize dependent (udecZ cm).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma hdr_lineIH_bytes : forall wb em nm cm rc, Forall (fun ch => 0 <= ch < 256) (hdr_lineIH wb em nm cm rc).
Proof.
  intros wb em nm cm rc. unfold hdr_lineIH, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma wb_rangeU : forall n, 0 <= n -> -2^31 <= DslZlib.WB_OF n < 2^31.
Proof.
  intros n Hn. unfold DslZlib.WB_OF. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound n (2^8) ltac:(lia)). unfold DslZlib.WB_BIAS. lia.
Qed.
(** the note's argument words (U_A19 li_arg; the %u form) *)
Lemma li_argU : forall i, -2^31 <= i < 2^31 -> arg_static_r2 (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i Hi. cbn [arg_static_r2]. split; [exact Hi|]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  replace (bv_modulus 64) with (2^64) by reflexivity.
  Z.div_mod_to_equations. lia.
Qed.
Lemma lu_argU : forall u, 0 <= u < 2^32 -> arg_static_r2 (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u Hu. cbn [arg_static_r2]. split; [exact Hu|]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  replace (bv_modulus 64) with (2^64) by reflexivity. rewrite (Z.mod_small u (2^64)) by lia. apply Z.mod_small. exact Hu.
Qed.
(** a frame of no cells (U_A19 rw_cells_nil19) *)
Lemma rw_cells_nilU : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split; [split; [constructor| apply bytes_at_nil; lia]|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(* ===================================================================== *)
(** ** the six operand reads, composed (target_run+0x13b4 .. +0x142c)     *)
(* ===================================================================== *)
(** the cursor after n dsl_u8 calls, and the byte the (n+1)-th returns *)
Definition uv1 (v : vmc) : vmc := set_pc v (u8_pc v).
Fixpoint uvn (n : nat) (v : vmc) : vmc := match n with O => v | S k => uv1 (uvn k v) end.
Definition ub (n : nat) (v : vmc) (P : list byte) : Z := u8_val (uvn n v) P.

Lemma ub_range : forall n v P, 0 <= ub n v P < 256.
Proof. intros n v P. unfold ub. apply u8_val_range. Qed.

Lemma sub_fp_144 : forall A B C D, sub_fp [(A, B)] [(A, B); (C, D)].
Proof. intros A B C D x. cbn. tauto. Qed.
Lemma sub_fp_V : forall A B C D, sub_fp [(C, D)] [(A, B); (C, D)].
Proof. intros A B C D x. cbn. tauto. Qed.

(** from the header's grant (a0 = H <> 0) to the return of the sixth dsl_u8: the op-index save, em in s1, the bytes in s0
    (b0), s2 (b2), s6 (b3), s3 (b4), a0 (b5) *)
Lemma uih_reads : forall (Q : machine_state -> Prop) (SP H : Z) (w144 : word) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < H < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 144) [C8 w144] ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> u8_pre (SP + 504) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     rw_cells psegs m' (SP + 144) [C8 x21] -> munch [(SP + 144, SP + 152); (SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' -> VAT psegs m' (SP + 504) (uv1 (uv1 (uv1 (uv1 (uv1 (uv1 v)))))) -> u8ro psegs m' (mv_prog v) P ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U6) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (u8_val v P))
                      (Z_to_bv 64 ((u8_val v P + 256 * u8_val (uv1 v) P) mod 257)) (Z_to_bv 64 (u8_val (uv1 (uv1 (uv1 (uv1 (uv1 v))))) P))
                      z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (uv1 (uv1 v)) P)) (Z_to_bv 64 (u8_val (uv1 (uv1 (uv1 (uv1 v)))) P)) (Z_to_bv 64 H) x21
                      (Z_to_bv 64 (u8_val (uv1 (uv1 (uv1 v))) P)) x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_RET_U6) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 H) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR MI S144 V PB PRE PLO K.
  set (W := [(SP + 144, SP + 152); (SP + 504 + 16, SP + 504 + 24)]).
  eapply uih_s2; [exact SP0| exact SPB| lia| exact MI| exact S144| intros X; exfalso; lia|].
  intros _ m0 S0 MU0 WM0 MI0.
  assert (V0 : VAT psegs m0 (SP + 504) v).
  { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU0| exact WM0| rewrite vcells_size; try unfold VSIZE; cbn; lia]. }
  assert (PB0 : u8ro psegs m0 (mv_prog v) P).
  { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU0|].
    destruct PRE as (_ & _ & _ & _ & PL & _ & _ & PP & SEP). cbn. lia. }
  assert (MW0 : munch W m m0) by (eapply munch_weaken; [apply sub_fp_144| exact MU0]).
  pose proof PRE as PRE0.
  (* read 1 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v P m0 F fc); [exact V0| exact PB0| exact MI0| exact PRE0]|].
  intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U_IH_RET_U1) by (unfold U_IH_RET_U1; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE0) as PRE1.
  eapply uih_s3; [exact SP0| exact SPB|].
  (* read 2 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 v) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U_IH_RET_U2) by (unfold U_IH_RET_U2; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  eapply uih_s4; [exact SP0| exact SPB| exact MI2| apply u8_val_range| apply u8_val_range|].
  intros y11 y12.
  (* read 3 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 v)) P m2 F fc); [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (c11 & c12 & c13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even U_IH_RET_U3) by (unfold U_IH_RET_U3; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE2) as PRE3.
  eapply uih_s5; [exact SP0| exact SPB|].
  (* read 4 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 (uv1 v))) P m3 F fc); [exact V3| exact PB3| exact MI3| exact PRE3]|].
  intros ms4 (e11 & e12 & e13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
  rewrite (ret_pc_even U_IH_RET_U4) by (unfold U_IH_RET_U4; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE3) as PRE4.
  eapply uih_s6; [exact SP0| exact SPB|].
  (* read 5 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 (uv1 (uv1 v)))) P m4 F fc); [exact V4| exact PB4| exact MI4| exact PRE4]|].
  intros ms5 (f11 & f12 & f13 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
  rewrite (ret_pc_even U_IH_RET_U5) by (unfold U_IH_RET_U5; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE4) as PRE5.
  eapply uih_s7; [exact SP0| exact SPB|].
  (* read 6 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 (uv1 (uv1 (uv1 v))))) P m5 F fc); [exact V5| exact PB5| exact MI5| exact PRE5]|].
  intros ms6 (g11 & g12 & g13 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6).
  rewrite (ret_pc_even U_IH_RET_U6) by (unfold U_IH_RET_U6; cbn; lia).
  assert (MUV : forall m' m'', munch [(SP + 504 + 16, SP + 504 + 24)] m' m'' -> munch W m' m'')
    by (intros m' m'' X; eapply munch_weaken; [apply sub_fp_V| exact X]).
  assert (S6 : rw_cells psegs m6 (SP + 144) [C8 x21]).
  { eapply (rw_cells_transport psegs [(SP + 504 + 16, SP + 504 + 24)]); [exact S0| | | cbn; lia].
    - eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [exact MU1| exact MU2]| exact MU3]| exact MU4]| exact MU5]| exact MU6].
    - eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]| exact WM6]. }
  apply (K m6 g11 g12 g13 S6).
  - eapply munch_trans; [exact MW0|].
    eapply munch_trans; [apply MUV; exact MU1|]. eapply munch_trans; [apply MUV; exact MU2|]. eapply munch_trans; [apply MUV; exact MU3|].
    eapply munch_trans; [apply MUV; exact MU4|]. eapply munch_trans; [apply MUV; exact MU5| apply MUV; exact MU6].
  - eapply wmono_trans; [exact WM0|].
    eapply wmono_trans; [exact WM1|]. eapply wmono_trans; [exact WM2|]. eapply wmono_trans; [exact WM3|].
    eapply wmono_trans; [exact WM4|]. eapply wmono_trans; [exact WM5| exact WM6].
  - exact MI6.
  - exact V6.
  - exact PB6.
Qed.

(* ===================================================================== *)
(** ** the operand reads on the model side, one dsl_u8 step (as U_A19's Reads section; 11-15 D17b/DP/Sp/PA_lib.v l.73
       u8_pre_ofA and the per-byte facts of P_infhdrO_rd.v) *)
(* ===================================================================== *)
Section Reads.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.

  Lemma u8D_cases : forall (d : DS),
    (d_fe d <= d_pc d /\ u8D d = (0, d)) \/ (d_pc d < d_fe d /\ u8D d = (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).
  Proof. intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); [left| right]; split; auto; lia. Qed.

  Lemma vm_rel_pc : forall PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
  Proof.
    intros PAY CFG d c x R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc
         d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr
         d_last_rc d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_rng d_live d_h d_bits d_nbits sd_pc].
    repeat split; assumption.
  Qed.

  Lemma vm_rel_pc0 : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG d (set_pc c (d_pc d)).
  Proof.
    intros PAY CFG d c R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc].
    repeat split; assumption || reflexivity.
  Qed.

  (** one dsl_u8 on the model side against V's cell record *)
  Lemma u8_step : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> dinv d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (u8D d)) (uv1 c) /\ dinv (snd (u8D d)) /\ mf 0 d (snd (u8D d))
    /\ d_arena (snd (u8D d)) = d_arena d /\ d_h (snd (u8D d)) = d_h d /\ d_t (snd (u8D d)) = d_t d
    /\ d_blocks (snd (u8D d)) = d_blocks d /\ d_prog (snd (u8D d)) = d_prog d /\ d_cfg (snd (u8D d)) = d_cfg d
    /\ d_sched32 (snd (u8D d)) = d_sched32 d /\ d_alloc_n (snd (u8D d)) = d_alloc_n d /\ d_out_bytes (snd (u8D d)) = d_out_bytes d
    /\ d_live (snd (u8D d)) = d_live d.
  Proof.
    intros PAY CFG d c R DI. pose proof (di_wf _ DI) as W. pose proof (vw_cur _ W) as CUR. pose proof (vw_prog _ W) as FB.
    pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    unfold uv1, u8_val, u8_pc. rewrite E3, E5.
    destruct (u8D_cases d) as [[LE EU]|[LT EU]]; rewrite EU; cbn [fst snd].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [apply vm_rel_pc0; exact R|]. split; [exact DI|]. split; [apply mf_refl; lia|].
      repeat split; reflexivity.
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia).
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|]. split; [apply vm_rel_pc; exact R|].
      split.
      { destruct DI as [W' L A H00 HB HI]. destruct W'. destruct d; cbn in *.
        constructor; [constructor| | | | |]; cbn in *; try assumption; lia. }
      split; [destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity|].
      repeat split; reflexivity.
  Qed.
End Reads.

(* ===================================================================== *)
(** ** ARM 18 (inf_header) on the r2 UBSan build                             *)
(* ===================================================================== *)
Section ArmU18.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the librep laws (11-15 P_infhdrO.v l.348-358 srep/trep frame laws -> Let LR_FRAME l.375, LR_VM l.376; the zalloc sites'
      arena law), in the shape of the D17b/DU/Tr2/ArmStmtP arm_machP fields lr_frame / lr_vm / lr_arena / lr_statics (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_STATICS : forall m d ps LA LBL, librep m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
  (** malloc (P_infhdrO.v l.366 MALLOC), rl's stdio for the note (l.363 TW;    ) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  (** the sites *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.         (* l.364 WI *)
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.                       (* l.378-381 ZIH ZIE ZIN ZIC *)
  Hypothesis igethdr_siteO_r2 : igethdr_siteO_r2_stmt librep hp.                     (* l.367-373 HDNEW IBPUT ZI_GH HEAD_PUT_SYNC SETIHDR *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                     (* A_noteGO.note_siteG *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.             (* l.377 ACCT *)
  (** the op (l.365 Z18; dsl.c fa6ddf48 l.1295-1323 unchanged, R4) and the budget lift (   ) *)
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK18 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.
  Hypothesis BKK18 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** EVERY EXIT (11-15 P_infhdrO.v l.419 ihdr_exit; U_A23's icopy_exitU): at the accounting tail (P_ACCT) with s5 = 18 and
      s10 = rcv, the arm's post from the relation at the last memory; the scratch bands ride from the entry memory across the
      arm's window W18, the hn word and the op-index word are given at the last memory *)
  Lemma ihdr_exitU : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z) (scr sc2 loc h2 : list byte) (wn w144 : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MINVC F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
    rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
    presP F (W18 F) m mn -> rw_cells psegs mn (ac_sp F + 264) [C8 wn] -> rw_cells psegs mn (ac_sp F + 144) [C8 w144] -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 18%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 18%N) rcv dn) stn)
      (MS (arm_regsP F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 18) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn SB0 SB1 SBL SH2 PRn HNn S144n FRMn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (NW : forall a, ~ (ac_sp F + 144 <= a < ac_sp F + 1152 + 56) -> ~ W18 F a)
      by (intros a Ha X; unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X; lia).
    assert (SB0n : rw_cells psegs mn (ac_sp F) [CB 48 scr])
      by (eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SB0| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SB1n : rw_cells psegs mn (ac_sp F + 64) [CB 32 sc2])
      by (eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SB1| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SBLn : rw_cells psegs mn (ac_sp F + 1152) [CB 56 loc]).
    { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SBL| exact PRn| lia| cbn; lia|].
      intros a Ha X. unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X. cbn in Ha. lia. }
    assert (SH2n : rw_cells psegs mn (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SH2| exact PRn| lia| cbn; lia|].
      intros a Ha X. unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X. cbn in Ha. lia. }
    assert (HLn : exists hl, rw_cells psegs mn (ac_sp F + 264) [CB 240 hl]).
    { assert (X : rw_cells psegs mn (ac_sp F + 264) ([] ++ [C8 wn; CB 232 h2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact HNn|]. cbn [cells_size csize Nat.add].
        replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact SH2n. }
      pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (PSCRn : pscratch F mn).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
      split; [eexists; exact SB0n|]. split; [eexists; exact SB1n|]. split; [exact (c8_cb8U _ _ _ S144n)|]. split; [exact HLn| eexists; exact SBLn]. }
    assert (PRAn : presP F (winArmP F) m mn) by (eapply presP_weakenO; [exact (W18_arm F)| exact PRn]).
    eapply (acct_post_generic_r2 LR_FRAME LR_VM F 18%N d dn m mn stn cn rcv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
              x28 x29 x30 x31 FRn fcn).
    unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [exact RCB|].
    split; [cbn; lia|]. split; [exact MCn|]. split; [exact PSCRn|]. split; [exact PRAn|]. split; [exact DIn|]. split; [exact AFn| exact FRMn].
  Qed.

  (** the relation PINNED to given lists (11-15 P_infhdrO.v l.474 PINX without the header map): opening a MemInvPc over it
      gives back the very lists, so a re-packaged invariant can still be opened at a known arena list *)
  Definition pinL (LAp LBLp : list block) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    LA = LAp /\ LBL = LBLp /\ librep m d ps LA LBL.
  Lemma pinL_frame : forall LAp LBLp m m' d ps LA LBL, pinL LAp LBLp m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> pinL LAp LBLp m' d ps LA LBL.
  Proof. intros LAp LBLp m m' d ps LA LBL (E1 & E2 & L) H X. split; [exact E1| split; [exact E2| exact (LR_FRAME _ _ _ _ _ _ L H X)]]. Qed.
  Lemma pinL_vm : forall LAp LBLp m d d' ps LA LBL, pinL LAp LBLp m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> pinL LAp LBLp m d' ps LA LBL.
  Proof. intros LAp LBLp m d d' ps LA LBL (E1 & E2 & L) H1 H2 H3 H4. split; [exact E1| split; [exact E2| exact (LR_VM _ _ _ _ _ _ L H1 H2 H3 H4)]]. Qed.

  (** the arm's state at the join after a conditional dsl_zalloc(V, n) (11-15: the opened MIo of P_infhdrO.v l.443 at the
      pending relation), relative to the state (d6, c6, LA6, m6) before it: the invariant at the known arena list, the pinned
      pre-grant relation (librep at d2 / LA2), the arm's own cells, the blocks and the library statics kept since m6, and the
      outcome (no grant: nothing changed, the pointer 0; a grant: the fresh zeroed block heads the arena, the pointer its
      payload) *)
  Definition ihJ (F : actxP) (m0 : mem) (d2 : DS) (c2 : vmc) (LA2 : list block) (d6 : DS) (c6 : vmc) (LA6 LBL : list block)
      (m6 : mem) (n : Z) (S5W HNW : word) (MSOK : Z -> mem -> machine_state -> Prop)
      (eok : bool) (dE : DS) (stE : PState) (ms : machine_state) : Prop :=
    exists (mE : mem) (cE : vmc) (LAE : list block) (pe : Z),
      MSOK pe mE ms
      /\ MemInvPc (pinL LAE LBL) hp F dE stE mE cE /\ dinv dE /\ mf 0 d6 dE /\ presP F (W18 F) m0 mE
      /\ librep mE d2 (pws c2) LA2 LBL
      /\ rw_cells psegs mE (ac_sp F + 264) [C8 HNW] /\ rw_cells psegs mE (ac_sp F + 144) [C8 S5W]
      /\ (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA6 ++ LBL) a -> mE (wa a) = m6 (wa a))
      /\ ((eok = false /\ dE = d6 /\ cE = c6 /\ LAE = LA6 /\ pe = 0)
          \/ (eok = true /\ n <> 0 /\ exists (pb : bptr) (Ab : Z), dE = zgrant d6 pb (16 + n) /\ cE = zgrow_c c6 Ab (16 + n)
                /\ LAE = (pb, Ab, 16 + n) :: LA6 /\ pe = Ab + 16 /\ rblock_range Ab (16 + n)
                /\ rw_cells psegs mE (Ab + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).

  (** THE ARM, the arm_stmtP form (     the core; the xB form below by du/ArmBud_r2) *)
  (** ihdr_fillU: a tail of the core U_A18_core (src/U_A18_proof.v l.1475-1819) as a named Section lemma (      Qed in the
      gate): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma ihdr_fillU :
    forall (F : actxP)
      (d : DS)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s10 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (hl : list byte)
      (loc : list byte)
      (SBL : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc])
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (SPL : 458752 <= ac_sp F)
      (SPH : ac_sp F + 1312 <= 2 ^ 64),
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (IB11 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (slot : N)
      (hnv : Z)
      (z : zstrm)
      (ist : inflate_state)
      (d2 : DS)
      (FR2 : bvmap 5 word)
      (fc2 : bv 32)
      (m2 : mem)
      (c2 : vmc)
      (pv : Z)
      (FRM2 : frm0 fc2)
      (MF2 : mf 1 d d2)
      (PVP : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (NTH : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWSL : nthN slot (pws c2) 0 = pv)
      (LA2 : list block)
      (LBL2 : list block)
      (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PVR : 0 <= pv < 2 ^ 64)
      (PC2 : d_pc d2 <= d_fe d2)
      (p : bptr)
      (A : Z)
      (LIVE : d_live d2 + (16 + 80) <= 4194304),
    let cg1 : vmc := zgrow_c c2 A (16 + 80) in
    let dg1 : DS := zgrant d2 p (16 + 80) in
    let LA5 : list (bptr * Z * Z) := (p, A, 16 + 80) :: LA2 in
    forall (BA1 : 0 < A)
      (BA2 : A mod 16 = 0)
      (BA3 : 0 <= 16 + 80)
      (BA4 : A + (16 + 80) <= ATOP)
      (BA5 : A + (16 + 80) <= 65536 \/ 458752 <= A)
      (MFg1 : mf 0 d2 dg1)
      (PAYPg : 0 < ac_pay F)
      (PTOPg : ac_pay F + zlength (d_prog dg1) <= ATOP)
      (Fg1 : mv_prog cg1 = ac_pay F)
      (Fg2 : mv_prog_len cg1 = zlength (d_prog dg1))
      (PLOg : mv_prog cg1 + mv_prog_len cg1 <= ac_sp F)
      (y0 : Z)
      (e1 : DS)
      (EU0 : u8D dg1 = (y0, e1))
      (E1a : d_arena e1 = d_arena dg1)
      (E1h : d_h e1 = d_h dg1)
      (E1t : d_t e1 = d_t dg1)
      (E1b : d_blocks e1 = d_blocks dg1)
      (E1p : d_prog e1 = d_prog dg1)
      (E1c : d_cfg e1 = d_cfg dg1)
      (E1s : d_sched32 e1 = d_sched32 dg1)
      (E1n : d_alloc_n e1 = d_alloc_n dg1)
      (E1o : d_out_bytes e1 = d_out_bytes dg1)
      (E1l : d_live e1 = d_live dg1)
      (y1 : Z)
      (e2 : DS)
      (EU1 : u8D e1 = (y1, e2))
      (E2a : d_arena e2 = d_arena e1)
      (E2h : d_h e2 = d_h e1)
      (E2t : d_t e2 = d_t e1)
      (E2b : d_blocks e2 = d_blocks e1)
      (E2p : d_prog e2 = d_prog e1)
      (E2c : d_cfg e2 = d_cfg e1)
      (E2s : d_sched32 e2 = d_sched32 e1)
      (E2n : d_alloc_n e2 = d_alloc_n e1)
      (E2o : d_out_bytes e2 = d_out_bytes e1)
      (E2l : d_live e2 = d_live e1)
      (y2 : Z)
      (e3 : DS)
      (EU2 : u8D e2 = (y2, e3))
      (E3a : d_arena e3 = d_arena e2)
      (E3h : d_h e3 = d_h e2)
      (E3t : d_t e3 = d_t e2)
      (E3b : d_blocks e3 = d_blocks e2)
      (E3p : d_prog e3 = d_prog e2)
      (E3c : d_cfg e3 = d_cfg e2)
      (E3s : d_sched32 e3 = d_sched32 e2)
      (E3n : d_alloc_n e3 = d_alloc_n e2)
      (E3o : d_out_bytes e3 = d_out_bytes e2)
      (E3l : d_live e3 = d_live e2)
      (y3 : Z)
      (e4 : DS)
      (EU3 : u8D e3 = (y3, e4))
      (E4a : d_arena e4 = d_arena e3)
      (E4h : d_h e4 = d_h e3)
      (E4t : d_t e4 = d_t e3)
      (E4b : d_blocks e4 = d_blocks e3)
      (E4p : d_prog e4 = d_prog e3)
      (E4c : d_cfg e4 = d_cfg e3)
      (E4s : d_sched32 e4 = d_sched32 e3)
      (E4n : d_alloc_n e4 = d_alloc_n e3)
      (E4o : d_out_bytes e4 = d_out_bytes e3)
      (E4l : d_live e4 = d_live e3)
      (y4 : Z)
      (e5 : DS)
      (EU4 : u8D e4 = (y4, e5))
      (E5a : d_arena e5 = d_arena e4)
      (E5h : d_h e5 = d_h e4)
      (E5t : d_t e5 = d_t e4)
      (E5b : d_blocks e5 = d_blocks e4)
      (E5p : d_prog e5 = d_prog e4)
      (E5c : d_cfg e5 = d_cfg e4)
      (E5s : d_sched32 e5 = d_sched32 e4)
      (E5n : d_alloc_n e5 = d_alloc_n e4)
      (E5o : d_out_bytes e5 = d_out_bytes e4)
      (E5l : d_live e5 = d_live e4)
      (y5 : Z)
      (e6 : DS)
      (EU5 : u8D e5 = (y5, e6)),
    let c6 : vmc := uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))) in
    forall (E6a : d_arena e6 = d_arena e5)
      (E6h : d_h e6 = d_h e5)
      (E6t : d_t e6 = d_t e5)
      (E6b : d_blocks e6 = d_blocks e5)
      (E6p : d_prog e6 = d_prog e5)
      (E6c : d_cfg e6 = d_cfg e5)
      (E6s : d_sched32 e6 = d_sched32 e5)
      (E6n : d_alloc_n e6 = d_alloc_n e5)
      (E6o : d_out_bytes e6 = d_out_bytes e5)
      (E6l : d_live e6 = d_live e5)
      (m5 : mem),
    let S5W : word := Z_to_bv 64 (Z.of_N 18) in
    forall (ZB5 : rw_cells psegs m5 (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])
      (Y0R : 0 <= y0 < 256)
      (Y1R : 0 <= y1 < 256)
      (Y2R : 0 <= y2 < 256)
      (Y3R : 0 <= y3 < 256)
      (Y4R : 0 <= y4 < 256)
      (Y5R : 0 <= y5 < 256),
    let emZ : Z := (y0 + 256 * y1) mod 257 in
    forall (EMR : 0 <= emZ < 257)
      (EMN : (Z.to_N (y0 + 256 * y1) mod 257)%N = Z.to_N emZ)
      (IB15 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB25 : ac_cfg F + zlength (d_cfg e6) <= ac_pay F)
      (IB35 : ac_pay F + zlength (d_prog e6) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (MF6 : mf 0 dg1 e6)
      (CUR6 : d_pc e6 <= d_fe e6),
    let QA : Z * DS -> PState -> machine_state -> Prop := fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 18) r.1 r.2) st' (arm_postP librep hp F 18 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    forall (NOTV : forall a : Z, in_block (ac_lb F ++ LA5 ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (eokE : bool)
      (dE : DS)
      (mE : mem)
      (cE : vmc)
      (LAE : list block)
      (pe : Z)
      (MFE : mf 0 e6 dE)
      (BKE : forall a : Z, 0 <= a < 2 ^ 64 -> in_block (ac_lb F ++ LA5 ++ LBL2) a -> mE (wa a) = m5 (wa a))
      (CASEE : eokE = false /\ dE = e6 /\ cE = c6 /\ LAE = LA5 /\ pe = 0 \/ eokE = true /\ emZ <> 0 /\ exists (pb : bptr) (Ab : Z), dE = zgrant e6 pb (16 + emZ) /\ cE = zgrow_c c6 Ab (16 + emZ) /\ LAE = (pb, Ab, 16 + emZ) :: LA5 /\ pe = Ab + 16 /\ rblock_range Ab (16 + emZ) /\ rw_cells psegs mE (Ab + 16) [CB (Z.to_nat emZ) (repeat (Z_to_bv 8 0) (Z.to_nat emZ))])
      (IB1E : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2E : ac_cfg F + zlength (d_cfg dE) <= ac_pay F)
      (IB3E : ac_pay F + zlength (d_prog dE) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PER : 0 <= pe < 2 ^ 64)
      (CURE : d_pc dE <= d_fe dE),
    let nmZ : Z := (y2 + 256 * y3) mod 129 in
    forall (NMR : 0 <= nmZ < 129)
      (NMN : (Z.to_N (y2 + 256 * y3) mod 129)%N = Z.to_N nmZ)
      (NOTVE : forall a : Z, in_block (ac_lb F ++ LAE ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (nokN : bool)
      (dN : DS)
      (mN : mem)
      (cN : vmc)
      (LAN : list block)
      (pn : Z)
      (MFN : mf 0 dE dN)
      (BKN : forall a : Z, 0 <= a < 2 ^ 64 -> in_block (ac_lb F ++ LAE ++ LBL2) a -> mN (wa a) = mE (wa a))
      (CASEN : nokN = false /\ dN = dE /\ cN = cE /\ LAN = LAE /\ pn = 0 \/ nokN = true /\ nmZ <> 0 /\ exists (pb : bptr) (Ab : Z), dN = zgrant dE pb (16 + nmZ) /\ cN = zgrow_c cE Ab (16 + nmZ) /\ LAN = (pb, Ab, 16 + nmZ) :: LAE /\ pn = Ab + 16 /\ rblock_range Ab (16 + nmZ) /\ rw_cells psegs mN (Ab + 16) [CB (Z.to_nat nmZ) (repeat (Z_to_bv 8 0) (Z.to_nat nmZ))])
      (IB1N : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2N : ac_cfg F + zlength (d_cfg dN) <= ac_pay F)
      (IB3N : ac_pay F + zlength (d_prog dN) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PNR : 0 <= pn < 2 ^ 64)
      (CURN : d_pc dN <= d_fe dN),
    let cmZ : Z := (y4 + 256 * y5) mod 129 in
    forall (CMR : 0 <= cmZ < 129)
      (CMN : (Z.to_N (y4 + 256 * y5) mod 129)%N = Z.to_N cmZ),
    let KC : bool -> MD PState bptr zt zobj Z := fun cok : bool => hid <- ZArmsGen.hd_new {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |};; ZArmsGen.ib_put hid {| ib_extra := gzh_extra {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_name := gzh_name {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_comm := gzh_comment {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |} |};;; (let '(st', rc, h') := InflateApi2.inflateGetHeader_m ist hid {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |} in ZArmsGen.hd_put hid h';;; ZArmsGen.hstore slot K_INF (ZO_inf z st') hnv;;; znote ps_so set_so_ps (s "inf_header wb=" ++ sdecZ (WB_OF hnv) ++ s " emax=" ++ udecZ (if eokE then Z.of_N (Z.to_N emZ) else 0) ++ s " nmax=" ++ udecZ (if nokN then Z.of_N (Z.to_N nmZ) else 0) ++ s " cmax=" ++ udecZ (if cok then Z.of_N (Z.to_N cmZ) else 0) ++ s " rc=" ++ sdecZ rc ++ nl);;; (if rc =? Z_OK then t <- tget;; tput (zt_set_ihdr t hid);;; ret DSL_OK else ret DSL_LIBERR)) in
    let MSC : Z -> mem -> machine_state -> Prop := fun (pc : Z) (mC : mem) (ms : machine_state) => exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word, ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 nmZ) (Z_to_bv 64 pv) (Z_to_bv 64 cmZ) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_FILL) fc2 None mC (seg_rom psegs) in
    forall (NOTVN : forall a : Z, in_block (ac_lb F ++ LAN ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (cokC : bool)
      (dC : DS)
      (stC : PState)
      (msC : machine_state)
      (JC : ihJ F m d2 c2 LA2 dN cN LAN LBL2 mN cmZ S5W (Z_to_bv 64 hnv) MSC cokC dC stC msC),
    implM psegs (KC cokC dC) stC QA msC.
  Proof.
    intros F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH h2 SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE cg1 dg1 LA5 BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 c6 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 S5W ZB5 Y0R Y1R Y2R Y3R Y4R Y5R emZ EMR EMN IB15 IB25 IB35 MF6 CUR6 QA NOTV eokE dE mE cE LAE pe MFE BKE CASEE IB1E IB2E IB3E PER CURE nmZ NMR NMN NOTVE nokN dN mN cN LAN pn MFN BKN CASEN IB1N IB2N IB3N PNR CURN cmZ CMR CMN KC MSC NOTVN cokC dC stC msC JC.
    destruct JC as (mC & cC & LAC & pc & MSCh & MCC & DIC & MFC & PRC & PINC & HNCc & S144C & BKC & CASEC).
    destruct MSCh as (ra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & s103 & s113 & t33 & t43 & t53 & t63 & ->).
    pose proof MCC as (LAC' & LBLC' & errvC & VC & RELC & WFC & BANDC & CHC & SCRC & HPC & (ELAC & ELBLC & LRC) & AEFC & SOC & PAYC & CFGC
                       & IB1C & IB2C & IB3C & ERRC & UPC & URC & MEMC & STC & AUXC).
    subst LAC' LBLC'.
    assert (PCR : 0 <= pc < 2^64).
    { destruct CASEC as [(_ & _ & _ & _ & EP)|(_ & _ & pb & Ab & _ & _ & _ & EP & RB & _)]; rewrite EP; [clear; lia|].
      pose proof RB as (RB1 & RB2 & RB3 & RB4 & RB5). clear - RB1 RB2 RB3 RB4 RB5 AH. lia. }
    (* the arena lists grow by the granted blocks only *)
    assert (INE : forall b, In b LA5 -> In b LAE).
    { intros b Hb. destruct CASEE as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact Hb| right; exact Hb]. }
    assert (INN : forall b, In b LAE -> In b LAN).
    { intros b Hb. destruct CASEN as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact Hb| right; exact Hb]. }
    assert (INC : forall b, In b LAN -> In b LAC).
    { intros b Hb. destruct CASEC as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact Hb| right; exact Hb]. }
    (* a byte of an arena block at mC is the byte the block had when it was the newest *)
    assert (EQN : forall a, 0 <= a < 2^64 -> in_block LAN a -> mC (wa a) = mN (wa a)).
    { intros a Ha (b & Hb & Hr). apply BKC; [exact Ha|]. exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hr]. }
    assert (EQE : forall a, 0 <= a < 2^64 -> in_block LAE a -> mC (wa a) = mE (wa a)).
    { intros a Ha (b & Hb & Hr). rewrite (EQN a Ha ltac:(exists b; split; [apply INN; exact Hb| exact Hr])). apply BKN; [exact Ha|].
      exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hr]. }
    assert (EQ5 : forall a, 0 <= a < 2^64 -> in_block LA5 a -> mC (wa a) = m5 (wa a)).
    { intros a Ha (b & Hb & Hr). rewrite (EQE a Ha ltac:(exists b; split; [apply INE; exact Hb| exact Hr])). apply BKE; [exact Ha|].
      exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hr]. }
    (* the header's zero cells at mC *)
    assert (ZBC : rw_cells psegs mC (A + 16) [CB 80 (repeat (Z_to_bv 8 0) 80)]).
    { eapply rw_cells_eqonU; [exact ZB5|]. intros a Ha. cbn in Ha. apply EQ5; [clear - Ha BA1 BA2 BA3 BA4 BA5 AH; lia|].
      exists (p, A, 16 + 80). split; [unfold LA5; left; reflexivity| cbn; clear - Ha; lia]. }
    (* ==== +0x247c: the alignment guard, the header's fields, inflateGetHeader(s7, s4) ==== *)
    apply implM_prefix'.
    eapply (uih_s14 _ (ac_sp F) (A + 16) pv pe pn pc emZ nmZ cmZ mC FR2 fc2);
      [ exact SPL| exact SPH| clear - BA1; lia| clear - BA2; Z.div_mod_to_equations; lia| clear - BA4 AH; lia
      | exact PVR| exact PER| exact PNR| exact PCR| exact EMR| exact NMR| exact CMR| exact MEMC| exact ZBC|].
    intros mF emx nmx cmx Eemx Enmx Ecmx HCF MUF WMF MIF. apply evt_done.
    unfold KC. cbv beta zeta.
    (* ==== the model's header steps: hd_new ; ib_put ; inflateGetHeader_m ; hd_put ; hstore ==== *)
    match goal with |- implM _ (bindD (ZArmsGen.hd_new ?hh) _ _) _ _ _ => set (g := hh) end.
    apply implMD_hd_newIH. cbv beta.
    apply implMD_ib_putIH. cbv beta.
    destruct (InflateApi2.inflateGetHeader_m ist (zt_next_hid (d_t dC)) g) as [[ist' rcv] h'] eqn:EGH.
    apply implMD_hd_putIH. cbv beta.
    apply implMD_modify_bind. cbv beta.
    (* ---- the model's state after the header steps is the site's igethdr_d ---- *)
    assert (EGH' : igethdr_res dC g ist = (ist', rcv, h')) by (unfold igethdr_res, igethdr_hid; exact EGH).
    match goal with |- implM _ (?ff ?dd) _ _ _ =>
      assert (ED : igethdr_d dC g slot z ist hnv = dd) by (unfold igethdr_d; rewrite EGH'; reflexivity) end.
    rewrite <- ED. clear ED.
    (* ---- the arm's grants [pre] in front of the pre-grant list LA2 (the three joins' outcomes) ---- *)
    assert (B5L : LA5 = [(p, A, 16 + 80)] ++ LA2) by reflexivity.
    assert (B5A : d_arena e6 = pin_names [(p, A, 16 + 80)] ++ d_arena d2) by (rewrite E6a, E5a, E4a, E3a, E2a, E1a; reflexivity).
    assert (B5H : d_h e6 = d_h d2) by (rewrite E6h, E5h, E4h, E3h, E2h, E1h; reflexivity).
    assert (B5T : d_t e6 = d_t d2) by (rewrite E6t, E5t, E4t, E3t, E2t, E1t; reflexivity).
    assert (B5B : d_blocks e6 = d_blocks d2) by (rewrite E6b, E5b, E4b, E3b, E2b, E1b; reflexivity).
    assert (B5P : pws c6 = pws c2) by reflexivity.
    destruct (gstep_ofU e6 dE d2 c6 cE c2 LA5 LAE LA2 [(p, A, 16 + 80)] emZ eokE pe
                (fun Ab => rw_cells psegs mE (Ab + 16) [CB (Z.to_nat emZ) (repeat (Z_to_bv 8 0) (Z.to_nat emZ))]) (p, A, 16 + 80)
                B5L B5A B5H B5T B5B B5P CASEE) as (preE & eb & LEE & AEE & HEE & TEE & BEE & PEE & GSE & ZBE).
    destruct (gstep_ofU dE dN d2 cE cN c2 LAE LAN LA2 preE nmZ nokN pn
                (fun Ab => rw_cells psegs mN (Ab + 16) [CB (Z.to_nat nmZ) (repeat (Z_to_bv 8 0) (Z.to_nat nmZ))]) (p, A, 16 + 80)
                LEE AEE HEE TEE BEE PEE CASEN) as (preN & nb & LNN & ANN & HNN2 & TNN & BNN & PNN & GSN & ZBN).
    destruct (gstep_ofU dN dC d2 cN cC c2 LAN LAC LA2 preN cmZ cokC pc
                (fun Ab => rw_cells psegs mC (Ab + 16) [CB (Z.to_nat cmZ) (repeat (Z_to_bv 8 0) (Z.to_nat cmZ))]) (p, A, 16 + 80)
                LNN ANN HNN2 TNN BNN PNN CASEC) as (preC & cb & LCC & ACC & HCC & TCC & BCC & PWC & GSC & ZBCc).
    assert (SUFC : exists l1, preC = l1 ++ preN) by (destruct GSC as [(_ & -> & _)|(_ & -> & _)]; [exists []; reflexivity| exists [cb]; reflexivity]).
    assert (SUFN : exists l1, preN = l1 ++ preE) by (destruct GSN as [(_ & -> & _)|(_ & -> & _)]; [exists []; reflexivity| exists [nb]; reflexivity]).
    assert (SUFE : exists l1, preE = l1 ++ [(p, A, 16 + 80)]) by (destruct GSE as [(_ & -> & _)|(_ & -> & _)]; [exists []; reflexivity| exists [eb]; reflexivity]).
    destruct SUFC as (lC & ESC). destruct SUFN as (lN & ESN). destruct SUFE as (lE & ESE).
    assert (HBE5 : In (p, A, 16 + 80) preE) by (rewrite ESE; apply in_or_app; right; left; reflexivity).
    assert (HBN5 : In (p, A, 16 + 80) preN) by (rewrite ESN; apply in_or_app; right; exact HBE5).
    assert (HBpre : In (p, A, 16 + 80) preC) by (rewrite ESC; apply in_or_app; right; exact HBN5).
    assert (EBE : eokE = true -> In eb preE).
    { intros ET. destruct GSE as [(EF & _)|(_ & EPE & _)]; [rewrite ET in EF; discriminate EF| rewrite EPE; left; reflexivity]. }
    assert (NBN : nokN = true -> In nb preN).
    { intros NT. destruct GSN as [(NF & _)|(_ & EPN & _)]; [rewrite NT in NF; discriminate NF| rewrite EPN; left; reflexivity]. }
    assert (CBC : cokC = true -> In cb preC).
    { intros CT. destruct GSC as [(CF & _)|(_ & EPC & _)]; [rewrite CT in CF; discriminate CF| rewrite EPC; left; reflexivity]. }
    assert (EBin : eokE = true -> In eb preC) by (intros ET; rewrite ESC, ESN; apply in_or_app; right; apply in_or_app; right; exact (EBE ET)).
    assert (NBin : nokN = true -> In nb preC) by (intros NT; rewrite ESC; apply in_or_app; right; exact (NBN NT)).
    assert (INC' : forall b, In b preC -> In b LAC) by (intros b Hb; rewrite LCC; apply in_or_app; left; exact Hb).
    assert (NDC : List.NoDup (map blk_id LAC)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPC) as N0. rewrite !map_app in N0.
      apply NoDup_app_remove_l in N0. apply NoDup_app_remove_r in N0. exact N0. }
    assert (EB0 : forall b, In b LAC -> 0 < blk_addr b /\ blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPC ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (Q1 & _ & _ & Q4 & _). split; [exact Q1| exact Q4]. }
    (* the three buffers apart from the header block and from each other *)
    assert (DEH : eokE = true -> eb <> (p, A, 16 + 80)).
    { intros ET. destruct GSE as [(EF & _)|(_ & EPE & _)]; [rewrite ET in EF; discriminate EF|].
      apply (nd_neU LAC (lC ++ lN) ((p, A, 16 + 80) :: LA2) eb (p, A, 16 + 80) NDC); [| left; reflexivity].
      rewrite LCC, ESC, ESN, EPE, <- !app_assoc. reflexivity. }
    assert (DNH : nokN = true -> nb <> (p, A, 16 + 80) /\ (eokE = true -> nb <> eb)).
    { intros NT. destruct GSN as [(NF & _)|(_ & EPN & _)]; [rewrite NT in NF; discriminate NF|].
      assert (L : LAC = lC ++ nb :: (preE ++ LA2)) by (rewrite LCC, ESC, EPN, <- !app_assoc; reflexivity).
      split; [apply (nd_neU LAC lC (preE ++ LA2) nb _ NDC L); apply in_or_app; left; exact HBE5|].
      intros ET. apply (nd_neU LAC lC (preE ++ LA2) nb _ NDC L). apply in_or_app; left. exact (EBE ET). }
    assert (DCH : cokC = true -> cb <> (p, A, 16 + 80) /\ (eokE = true -> cb <> eb) /\ (nokN = true -> cb <> nb)).
    { intros CT. destruct GSC as [(CF & _)|(_ & EPC & _)]; [rewrite CT in CF; discriminate CF|].
      assert (L : LAC = [] ++ cb :: (preN ++ LA2)) by (rewrite LCC, EPC; reflexivity).
      split; [apply (nd_neU LAC [] (preN ++ LA2) cb _ NDC L); apply in_or_app; left; exact HBN5|].
      split; [intros ET; apply (nd_neU LAC [] (preN ++ LA2) cb _ NDC L); apply in_or_app; left; rewrite ESN; apply in_or_app; right; exact (EBE ET)|].
      intros NT. apply (nd_neU LAC [] (preN ++ LA2) cb _ NDC L). apply in_or_app; left. exact (NBN NT). }
    (* the caps the machine stored are the model's *)
    assert (EMXe : emx = (if eokE then Z.of_N (Z.to_N emZ) else 0)).
    { rewrite Eemx. destruct GSE as [(EF & _ & EP0)|(ET & _ & EPA & _)]; [rewrite EF, EP0; reflexivity|].
      rewrite ET, Z2N.id by (clear - EMR; lia). destruct (EB0 eb (INC' _ (EBin ET))) as [Q1 _].
      replace (pe =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite EPA; clear - Q1; lia). reflexivity. }
    assert (NMXe : nmx = (if nokN then Z.of_N (Z.to_N nmZ) else 0)).
    { rewrite Enmx. destruct GSN as [(NF & _ & NP0)|(NT & _ & NPA & _)]; [rewrite NF, NP0; reflexivity|].
      rewrite NT, Z2N.id by (clear - NMR; lia). destruct (EB0 nb (INC' _ (NBin NT))) as [Q1 _].
      replace (pn =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite NPA; clear - Q1; lia). reflexivity. }
    assert (CMXe : cmx = (if cokC then Z.of_N (Z.to_N cmZ) else 0)).
    { rewrite Ecmx. destruct GSC as [(CF & _ & CP0)|(CT & _ & CPA & _)]; [rewrite CF, CP0; reflexivity|].
      rewrite CT, Z2N.id by (clear - CMR; lia). destruct (EB0 cb (INC' _ (CBC CT))) as [Q1 _].
      replace (pc =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite CPA; clear - Q1; lia). reflexivity. }
    rewrite EMXe, NMXe, CMXe in HCF |- *.
    (* ---- the opened invariant at mF (the struct stores lie in the header block's payload) ---- *)
    destruct (heap_frameU F dC stC mC mF cC LAC LBL2 errvC (p, A, 16 + 80) (A + 16) (A + 16 + 80) AOK (INC' _ HBpre)
                ltac:(cbn [blk_size snd]; clear; lia) ltac:(cbn [blk_addr fst snd]; clear; lia) ltac:(clear; lia)
                ltac:(cbn [blk_addr blk_size fst snd]; clear; lia)
                MUF WMF VC BANDC CHC SCRC HPC AEFC SOC PAYC CFGC IB1C IB2C IB3C ERRC UPC URC STC AUXC)
      as (VF & BANDF & CHF & SCRF & HPF & AEFF & SOF & PAYF & CFGF & ERRF & UPF & URF & STF & AUXF).
    rewrite LCC in CHF, SCRF, HPF.
    assert (HBL : In (p, A, 16 + 80) (ac_lb F ++ LAC ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact (INC' _ HBpre)).
    assert (OUTH : forall b a, In b (ac_lb F ++ LAC ++ LBL2) -> b <> (p, A, 16 + 80) -> blk_addr b <= a < blk_addr b + blk_size b ->
                   mF (wa a) = mC (wa a)).
    { intros b a Hb NE Ha. destruct (blk_apartU _ _ _ _ _ HPC HBL Hb) as [E|DJ]; [contradiction|]. cbn [blk_addr blk_size fst snd] in DJ.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPC Hb) as (Q1 & _ & _ & Q4 & _).
      apply MUF. rewrite wa_unsigned by (clear - Ha Q1 Q4 AH; lia). cbn [outside]. split; [| exact I]. clear - DJ Ha. lia. }
    (* the pinned relation at mF *)
    assert (PINF : librep mF d2 (pws cC) LA2 LBL2).
    { rewrite PWC. eapply LR_FRAME; [exact PINC| | eapply arena_chain_blocks_of; exact CH2].
      assert (NDL : List.NoDup (map blk_id (preC ++ (LA2 ++ LBL2)))).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPC) as N0. rewrite LCC, <- app_assoc in N0. rewrite map_app in N0.
        exact (NoDup_app_remove_l _ _ N0). }
      intros a [(b & Hb & Hr)|[(b & Hb & Hr)|Hw]].
      - apply (OUTH b a); [apply in_or_app; right; apply in_or_app; right; exact Hb| | exact Hr].
        intros E. apply (nodup_map_split blk_id preC (LA2 ++ LBL2) (p, A, 16 + 80) b NDL HBpre); [apply in_or_app; right; exact Hb| rewrite E; reflexivity].
      - apply In_lib_arena in Hb.
        apply (OUTH b a); [apply in_or_app; right; apply in_or_app; left; rewrite LCC; apply in_or_app; right; exact Hb| | exact Hr].
        intros E. apply (nodup_map_split blk_id preC (LA2 ++ LBL2) (p, A, 16 + 80) b NDL HBpre); [apply in_or_app; left; exact Hb| rewrite E; reflexivity].
      - apply MUF. unfold PLIB_W_LO, PLIB_W_HI in Hw. rewrite wa_unsigned by (clear - Hw; lia). cbn [outside]. split; [| exact I].
        clear - Hw BA4 BA5 AL. lia. }
    (* the three optional buffers' zeros at mF *)
    assert (ZTR : forall (b : block) (k : Z) (mX : mem), In b LAC -> b <> (p, A, 16 + 80) -> 16 + k <= blk_size b -> 0 <= k ->
               (forall a, blk_addr b + 16 <= a < blk_addr b + 16 + k -> mC (wa a) = mX (wa a)) ->
               rw_cells psegs mX (blk_addr b + 16) [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))] ->
               rw_cells psegs mF (blk_addr b + 16) [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))]).
    { intros b k mX Hb NE S K EQ Z0. eapply rw_cells_eqonU; [exact Z0|]. intros a Ha. cbn [cells_size csize] in Ha.
      rewrite ?Nat.add_0_r, Z2Nat.id in Ha by exact K.
      rewrite <- (EQ a Ha). apply (OUTH b a); [apply in_or_app; right; apply in_or_app; left; exact Hb| exact NE| clear - Ha S; lia]. }
    assert (HBE : hbufO mF preC (if eokE then Some (repeatN (Z.to_N emZ) 0) else None) eb pe).
    { unfold hbufO. destruct GSE as [(EF & _ & EP0)|(ET & EPE & EPA & ESZ & _)]; [rewrite EF; exact EP0|].
      rewrite ET. destruct (zeros_repeatN_IH emZ ltac:(clear - EMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
      split; [exact (EBin ET)|]. split; [exact EPA|]. split; [rewrite ESZ, Z2Nat.id by (clear - EMR; lia); clear; lia|].
      split.
      { rewrite EPA. apply (ZTR eb emZ mE); [exact (INC' _ (EBin ET))| exact (DEH ET)| rewrite ESZ; clear; lia| clear - EMR; lia| | exact (ZBE ET)].
        intros a Ha. destruct (EB0 eb (INC' _ (EBin ET))) as [Q1 Q4].
        assert (Ra : 0 <= a < 2^64) by (clear - Ha Q1 Q4 ESZ AH; lia).
        assert (Rb : blk_addr eb <= a < blk_addr eb + blk_size eb) by (clear - Ha ESZ; lia).
        rewrite (BKC a Ra); [| exists eb; split; [apply in_or_app; right; apply in_or_app; left; rewrite LNN; apply in_or_app; left;
                                                   rewrite ESN; apply in_or_app; right; exact (EBE ET)| exact Rb]].
        apply BKN; [exact Ra|]. exists eb.
        split; [apply in_or_app; right; apply in_or_app; left; rewrite LEE; apply in_or_app; left; exact (EBE ET)| exact Rb]. }
      split; [apply bytes_repeatN_IH| rewrite Z2Nat.id by (clear - EMR; lia); clear - EMR; lia]. }
    assert (HBN : hbufO mF preC (if nokN then Some (repeatN (Z.to_N nmZ) 0) else None) nb pn).
    { unfold hbufO. destruct GSN as [(NF & _ & NP0)|(NT & EPN & NPA & NSZ & _)]; [rewrite NF; exact NP0|].
      rewrite NT. destruct (zeros_repeatN_IH nmZ ltac:(clear - NMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
      split; [exact (NBin NT)|]. split; [exact NPA|]. split; [rewrite NSZ, Z2Nat.id by (clear - NMR; lia); clear; lia|].
      split.
      { rewrite NPA. apply (ZTR nb nmZ mN); [exact (INC' _ (NBin NT))| exact (proj1 (DNH NT))| rewrite NSZ; clear; lia| clear - NMR; lia| | exact (ZBN NT)].
        intros a Ha. destruct (EB0 nb (INC' _ (NBin NT))) as [Q1 Q4].
        assert (Ra : 0 <= a < 2^64) by (clear - Ha Q1 Q4 NSZ AH; lia).
        assert (Rb : blk_addr nb <= a < blk_addr nb + blk_size nb) by (clear - Ha NSZ; lia).
        apply BKC; [exact Ra|]. exists nb.
        split; [apply in_or_app; right; apply in_or_app; left; rewrite LNN; apply in_or_app; left; exact (NBN NT)| exact Rb]. }
      split; [apply bytes_repeatN_IH| rewrite Z2Nat.id by (clear - NMR; lia); clear - NMR; lia]. }
    assert (HBC : hbufO mF preC (if cokC then Some (repeatN (Z.to_N cmZ) 0) else None) cb pc).
    { unfold hbufO. destruct GSC as [(CF & _ & CP0)|(CT & EPC & CPA & CSZ & _)]; [rewrite CF; exact CP0|].
      rewrite CT. destruct (zeros_repeatN_IH cmZ ltac:(clear - CMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
      split; [exact (CBC CT)|]. split; [exact CPA|]. split; [rewrite CSZ, Z2Nat.id by (clear - CMR; lia); clear; lia|].
      split.
      { rewrite CPA. apply (ZTR cb cmZ mC); [exact (INC' _ (CBC CT))| exact (proj1 (DCH CT))| rewrite CSZ; clear; lia| clear - CMR; lia| | exact (ZBCc CT)].
        intros a Ha. reflexivity. }
      split; [apply bytes_repeatN_IH| rewrite Z2Nat.id by (clear - CMR; lia); clear - CMR; lia]. }
    assert (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite HCC; exact NTH).
    assert (X1EV : bv_unsigned (Z_to_bv 64 U_IH_RET_GH) mod 2 = 0) by (unfold U_IH_RET_GH; vm_compute; reflexivity).
    assert (EG : g = igethdr_g (if eokE then Some (repeatN (Z.to_N emZ) 0) else None) (if eokE then Z.of_N (Z.to_N emZ) else 0)
                               (if nokN then Some (repeatN (Z.to_N nmZ) 0) else None) (if nokN then Z.of_N (Z.to_N nmZ) else 0)
                               (if cokC then Some (repeatN (Z.to_N cmZ) 0) else None) (if cokC then Z.of_N (Z.to_N cmZ) else 0)) by reflexivity.
    (* ==== inflateGetHeader(strm, H) : igethdr_siteO_r2 ==== *)
    rewrite <- PWSL, <- PWC.
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (igethdr_siteO_r2 F dC d2 stC mF cC LA2 preC LBL2 errvC
               (if eokE then Some (repeatN (Z.to_N emZ) 0) else None) (if nokN then Some (repeatN (Z.to_N nmZ) 0) else None)
               (if cokC then Some (repeatN (Z.to_N cmZ) 0) else None)
               (if eokE then Z.of_N (Z.to_N emZ) else 0) (if nokN then Z.of_N (Z.to_N nmZ) else 0) (if cokC then Z.of_N (Z.to_N cmZ) else 0)
               (p, A, 16 + 80) eb nb cb pe pn pc slot z ist hnv);
        [ exact AOK| exact VF| exact RELC| exact WFC| exact BANDF| exact CHF| exact SCRF| exact HPF| exact ACC| exact HCC| exact TCC| exact BCC
        | exact PINF| exact AEFF| exact SOF| exact PAYF| exact CFGF| exact IB1C| exact IB2C| exact IB3C| exact ERRF| exact UPF| exact URF| exact MIF
        | exact STF| exact AUXF| exact DIC| exact SLT| exact NTHC
        | apply opt_zeros_lenU; clear - EMR; lia| apply opt_zeros_lenU; clear - NMR; lia| apply opt_zeros_lenU; clear - CMR; lia
        | intros X; eapply (opt_posU _ _ _ _ _ _ _ GSE); [clear - EMR; lia| exact X]
        | intros X; eapply (opt_posU _ _ _ _ _ _ _ GSN); [clear - NMR; lia| exact X]
        | intros X; eapply (opt_posU _ _ _ _ _ _ _ GSC); [clear - CMR; lia| exact X]
        | apply opt_zeros_forallU| apply opt_zeros_forallU| apply opt_zeros_forallU
        | exact HBpre| reflexivity| apply hdrO_of_hcellsIH; try reflexivity; exact HCF| apply fits_igethdrU; [exact EMR| exact NMR| exact CMR]
        | exact HBE| exact HBN| exact HBC
        | intros X; exact (DEH (some_okU _ _ X))
        | intros X; destruct (DNH (some_okU _ _ X)) as [N1 N2]; split; [exact N1| intros Y; exact (N2 (some_okU _ _ Y))]
        | intros X; destruct (DCH (some_okU _ _ X)) as (N1 & N2 & N3); split; [exact N1| split; [intros Y; exact (N2 (some_okU _ _ Y))| intros Y; exact (N3 (some_okU _ _ Y))]]
        | exact X1EV| exact FRM2 ]. }
    intros ms11 PO11.
    destruct PO11 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc11 & m11 & Pn & -> & FRM11 & RCR11
                      & LRF11 & LRV11 & MC11 & DI11 & CLE & CLO & PR11).
    rewrite <- EG in RCR11, MC11, DI11, CLO |- *.
    rewrite (ret_pc_even U_IH_RET_GH) by (unfold U_IH_RET_GH; cbn; lia).
    assert (ERC : igethdr_rc dC g ist = rcv) by (unfold igethdr_rc; rewrite EGH'; reflexivity).
    rewrite ERC in RCR11 |- *.
    (* the arm's stack words at m11 (the struct stores are in the heap, the call keeps everything at/above SPF but V) *)
    assert (HNF : rw_cells psegs mF (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_transport; [exact HNCc| exact MUF| exact WMF|]. cbn. split; [| exact I]. clear - BA4 CE ALO AL. lia. }
    assert (S144F : rw_cells psegs mF (ac_sp F + 144) [C8 S5W]).
    { eapply rw_cells_transport; [exact S144C| exact MUF| exact WMF|]. cbn. split; [| exact I]. clear - BA4 CE ALO AL. lia. }
    assert (HN11 : rw_cells psegs m11 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply (rw_cells_presP_keepO F (winVP F) mF m11); [exact HNF| exact PR11| clear; lia| cbn; clear - SPH; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X. lia. }
    assert (S14411 : rw_cells psegs m11 (ac_sp F + 144) [C8 S5W]).
    { eapply (rw_cells_presP_keepO F (winVP F) mF m11); [exact S144F| exact PR11| clear; lia| cbn; clear - SPH; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X. lia. }
    assert (EMX32 : 0 <= (if eokE then Z.of_N (Z.to_N emZ) else 0) < 2^32) by (generalize (opt_capU eokE emZ 257 EMR); clear; lia).
    assert (NMX32 : 0 <= (if nokN then Z.of_N (Z.to_N nmZ) else 0) < 2^32) by (generalize (opt_capU nokN nmZ 129 NMR); clear; lia).
    assert (CMX32 : 0 <= (if cokC then Z.of_N (Z.to_N cmZ) else 0) < 2^32) by (generalize (opt_capU cokC cmZ 129 CMR); clear; lia).
    assert (WBR : -2^31 <= DslZlib.WB_OF hnv < 2^31) by (apply wb_rangeU; clear - HNR; lia).
    (* ==== +0x24d8: s7 := rc ; the header line's arguments ; jal dsl_note ==== *)
    eapply (uih_s15 _ (ac_sp F) hnv (if eokE then Z.of_N (Z.to_N emZ) else 0) (if nokN then Z.of_N (Z.to_N nmZ) else 0)
              (if cokC then Z.of_N (Z.to_N cmZ) else 0) (Z_to_bv 64 rcv) m11 FR2 fc11);
      [exact SPL| exact SPH| clear - EMX32; lia| clear - NMX32; lia| clear - CMX32; lia| exact HN11|].
    apply evt_done.
    (* the frame relation from the arm's entry to the header steps' state *)
    assert (CURC : d_pc dC <= d_fe dC) by (destruct DIC as [WC _ _ _ _ _]; pose proof (vw_cur _ WC) as X; clear - X; lia).
    assert (MFdC : mf 1 d dC).
    { replace 1 with (1 + 0 + 0 + 0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MFg1| clear; lia| clear; lia]
                                                                       | exact MF6| clear; lia| clear; lia]| exact MFE| clear; lia| clear; lia]
                                          | exact MFN| clear; lia| clear; lia]| exact MFC| clear; lia| clear; lia]. }
    assert (OB11 : d_out_bytes (igethdr_d dC g slot z ist hnv) + 239 < 2^63).
    { rewrite ob_igethdrU. pose proof (mf_out_bytes _ _ _ MFdC) as OBX. clear - OBX RM3. lia. }
    eapply implMD_bind.
    { eapply (note_siteG_r2 Pn hp LRF11 LRV11 TW F (ac_sp F) (igethdr_d dC g slot z ist hnv) stC m11 cC ZF_inf_header_wb _
                [PA_i (DslZlib.WB_OF hnv); PA_u (if eokE then Z.of_N (Z.to_N emZ) else 0); PA_u (if nokN then Z.of_N (Z.to_N nmZ) else 0);
                 PA_u (if cokC then Z.of_N (Z.to_N cmZ) else 0); PA_i rcv] U_IH_FMT [] []);
        [ exact AOK | exact MC11 | apply rw_cells_nilU; clear - SPH SPL; lia | cbn; clear; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear - SPH SPL; lia
        | vm_compute; reflexivity
        | cbn [app args_static_r2]; split; [apply li_argU; exact WBR|]; split; [apply lu_argU; exact EMX32|];
          split; [apply lu_argU; exact NMX32|]; split; [apply lu_argU; exact CMX32|]; split; [apply li_argU; exact RCR11| exact I]
        | unfold nl; apply zline_inf_headerIH; [exact WBR| exact EMX32| exact NMX32| exact CMX32| exact RCR11]
        | vm_compute; reflexivity
        | apply hdr_lineIH_len
        | apply hdr_lineIH_bytes
        | unfold zlength; cbn [length Z.of_nat]; clear; lia
        | exact OB11
        | exact FRM11 ]. }
    cbv beta. intros [] dn stn msn PO12.
    destruct PO12 as (nt0 & nt1 & nt2 & nt3 & nt4 & nt5 & nt6 & nt7 & nt8 & nt9 & nt10 & nt11 & nt12 & nt13 & nt14 & FR12 & fc12 & m12 & -> & FRM12
                      & Ed12 & MC12 & FRc12 & PR1112 & MU12 & WM12).
    cbn [snd] in Ed12. subst dn. cbn [snd] in MC12.
    rewrite (ret_pc_even U_IH_RET_NOTE) by (unfold U_IH_RET_NOTE; cbn; lia).
    set (l1 := s"inf_header wb=" ++ _ ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply hdr_lineIH_len).
    assert (DIn : dinv (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv))) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB11| exact DI11]).
    assert (MFn : mf 2 d (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv))).
    { replace 2 with (1 + 0 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MFdC| apply mf_igethdrU; exact CURC| clear; lia| clear; lia]
                       | apply PA_model.vnote_d_mf; [clear - LL1; lia| destruct (pcfe_igethdrU dC g slot z ist hnv) as [E1 E2]; rewrite E1, E2; exact CURC]
                       | clear; lia| clear; lia]. }
    (* the ihdr record cells at m12 (the statics, lr_statics of the closed relation) *)
    pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12
                        & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
    destruct (LR_STATICS _ _ _ _ _ (CLE _ _ _ _ _ LR12)) as (csS & SZS & CSS).
    destruct (rec_cells_ofU _ _ SZS CSS) as (w40 & w48 & w56 & w64 & w72 & w76 & w80 & w84 & REC12).
    destruct BAND12 as (af12 & rp12 & PC12).
    assert (DJN : forall a k, ac_sp F <= a -> a + k <= ac_sp F + 504 + 144 -> disjoint_from (noteW_G_r2 F (ac_sp F)) a k).
    { intros a k X Y. unfold noteW_G_r2, P_V_OFF. cbn [disjoint_from]. clear - X Y SPL. repeat split; lia. }
    assert (S14412 : rw_cells psegs m12 (ac_sp F + 144) [C8 S5W])
      by (eapply rw_cells_transport; [exact S14411| exact MU12| exact WM12| apply DJN; cbn; clear; lia]).
    assert (HN12 : rw_cells psegs m12 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)])
      by (eapply rw_cells_transport; [exact HN11| exact MU12| exact WM12| apply DJN; cbn; clear; lia]).
    assert (PRCF : presP F (W18 F) mC mF).
    { eapply (presP_heapU F stC LAC LBL2 mC mF _ (p, A, 16 + 80) (A + 16) (A + 16 + 80));
        [exact HPC| exact AOK| exact (INC' _ HBpre)| cbn [blk_addr fst snd]; clear; lia| cbn [blk_addr blk_size fst snd]; clear; lia| exact MUF| exact WMF]. }
    assert (PR012 : presP F (W18 F) m m12).
    { eapply presP_trans; [exact PRC|]. eapply presP_trans; [exact PRCF|].
      eapply presP_trans; [eapply presP_weakenO; [| exact PR11]; intros a X; left; left; exact X|].
      eapply presP_weakenO; [| exact PR1112]; intros a X; left; left; exact X. }
    (* ==== +0x2504: rc <> 0: s10 := 1 ; rc = 0: the ihdr record, s10 := 0 ; the arm registers ; on to +0x256c ==== *)
    apply implM_prefix'.
    eapply (uih_s16 _ (ac_sp F) (A + 16) pe pn pc (if eokE then Z.of_N (Z.to_N emZ) else 0) (if nokN then Z.of_N (Z.to_N nmZ) else 0)
              (if cokC then Z.of_N (Z.to_N cmZ) else 0) (ac_k F) af12 rp12 (Z_to_bv 64 rcv) S5W w40 w48 w56 w64 w72 w76 w80 w84 m12 FR12 fc12);
      [exact SPL| exact SPH| clear - BA1 BA4 AH; lia| exact PER| exact PNR| exact PCR| clear - EMX32; lia| clear - NMX32; lia| clear - CMX32; lia
      | exact MEMI12| exact PC12| exact S14412| exact REC12| |].
    - (* ======== rc <> Z_OK: no record; DSL_LIBERR ======== *)
      intros RN. apply uih_x. apply evt_done.
      assert (RNZ : (rcv =? Z_OK) = false) by (apply Z.eqb_neq; intros E; apply RN; rewrite E; vm_compute; reflexivity).
      rewrite RNZ. cbv iota beta. apply implMD_ret. apply evt_done. cbn [fst snd]. unfold QA. cbv beta.
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (ihdr_exitU F d (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)) m m12 stn _ DSL_LIBERR scr sc2 loc h2 (Z_to_bv 64 hnv) S5W);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; clear; lia| exact (minvc_weakenU _ _ hp F _ _ _ _ CLE MC12)| exact DIn
        | eapply mf_arm_frame; [exact MFn| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]| exact SB0| exact SB1| exact SBL| exact SH2| exact PR012
        | exact HN12| exact S14412| exact FRM12].
    - (* ======== rc = Z_OK: the 48-byte ihdr record; ihdr := the header; DSL_OK ======== *)
      intros m13 R0 REC13 MU13 WM13 MI13. apply uih_x. apply evt_done.
      assert (RZ : rcv = 0).
      { rewrite Z_to_bv_unsigned in R0. unfold bv_wrap, bv_modulus in R0. change (2 ^ Z.of_N 64) with (2^64) in R0.
        clear - R0 RCR11. Z.div_mod_to_equations. lia. }
      assert (RZB : (rcv =? Z_OK) = true) by (rewrite RZ; reflexivity).
      rewrite RZB. cbv iota beta.
      unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify_bind. cbv beta.
      apply implMD_ret. apply evt_done. cbn [fst snd]. unfold QA. cbv beta.
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (REC13' : rw_cells psegs m13 (PDSL_STATICS + 40)
                         [C8 (Z_to_bv 64 (A + 16)); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                          C4 (Z_to_bv 64 (if eokE then Z.of_N (Z.to_N emZ) else 0)); C4 (Z_to_bv 64 (if nokN then Z.of_N (Z.to_N nmZ) else 0));
                          C4 (Z_to_bv 64 (if cokC then Z.of_N (Z.to_N cmZ) else 0)); C4 (Z_to_bv 64 0)])
        by (eapply rw_cells_addrIH; [| exact REC13]; unfold PDSL_STATICS; reflexivity).
      assert (MU13' : munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m12 m13) by (unfold PDSL_STATICS; exact MU13).
      assert (ETn : d_t (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)) = d_t (igethdr_d dC g slot z ist hnv))
        by (destruct (PA_model.vnote_d_same true l1 (igethdr_d dC g slot z ist hnv)) as (_ & _ & E & _); exact E).
      pose proof (IgethdrCloseO.igethdr_close_ok_minvc librep hp Pn F _ stn m12 m13 _ _ (igethdr_hid dC g) (A + 16) pe pn pc _ _ _ AOK MC12 ETn CLO REC13' MU13' WM13 MI13)
        as MC13.
      assert (CURn : d_pc (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)) <= d_fe (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)))
        by (destruct DIn as [Wn _ _ _ _ _]; pose proof (vw_cur _ Wn) as X; clear - X; lia).
      assert (PR013 : presP F (W18 F) m m13)
        by (eapply presP_trans; [exact PR012| exact (IgethdrCloseO.igethdr_close_presP hp Pn F _ stn m12 m13 _ (W18 F) AOK MC12 MU13' WM13)]).
      assert (DJR : forall a k, ac_sp F <= a -> disjoint_from [(PDSL_STATICS + 40, PDSL_STATICS + 88)] a k).
      { intros a k X. unfold PDSL_STATICS. cbn [disjoint_from]. split; [| exact I]. clear - X SPL. lia. }
      assert (HN13 : rw_cells psegs m13 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)])
        by (eapply rw_cells_transport; [exact HN12| exact MU13'| exact WM13| apply DJR; clear; lia]).
      assert (S14413 : rw_cells psegs m13 (ac_sp F + 144) [C8 S5W])
        by (eapply rw_cells_transport; [exact S14412| exact MU13'| exact WM13| apply DJR; clear; lia]).
      eapply (ihdr_exitU F d _ m m13 stn _ DSL_OK scr sc2 loc h2 (Z_to_bv 64 hnv) S5W);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; clear; lia| exact MC13| apply dinv_sd_tU; exact DIn
        | eapply mf_arm_frame; [eapply mf_trans; [exact MFn| apply mf_t0U; exact CURn| clear; lia| clear; lia]| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]
        | exact SB0| exact SB1| exact SBL| exact SH2| exact PR013| exact HN13| exact S14413| exact FRM12].
  Qed.

  (** ihdr_stagesU: a tail of the core U_A18_core (src/U_A18_proof.v l.1833-2064) as a named Section lemma (      Qed in the
      gate): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma ihdr_stagesU :
    forall (F : actxP)
      (d : DS)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s10 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (hl : list byte)
      (loc : list byte)
      (SBL : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc])
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (SPL : 458752 <= ac_sp F)
      (SPH : ac_sp F + 1312 <= 2 ^ 64),
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (IB11 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (slot : N)
      (hnv : Z)
      (z : zstrm)
      (ist : inflate_state)
      (d2 : DS)
      (FR2 : bvmap 5 word)
      (fc2 : bv 32)
      (m2 : mem)
      (c2 : vmc)
      (pv : Z)
      (FRM2 : frm0 fc2)
      (MF2 : mf 1 d d2)
      (PVP : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (NTH : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWSL : nthN slot (pws c2) 0 = pv)
      (LA2 : list block)
      (LBL2 : list block)
      (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PVR : 0 <= pv < 2 ^ 64)
      (PC2 : d_pc d2 <= d_fe d2)
      (p : bptr)
      (A : Z)
      (LIVE : d_live d2 + (16 + 80) <= 4194304),
    let cg1 : vmc := zgrow_c c2 A (16 + 80) in
    let dg1 : DS := zgrant d2 p (16 + 80) in
    let LA5 : list (bptr * Z * Z) := (p, A, 16 + 80) :: LA2 in
    forall (BA1 : 0 < A)
      (BA2 : A mod 16 = 0)
      (BA3 : 0 <= 16 + 80)
      (BA4 : A + (16 + 80) <= ATOP)
      (BA5 : A + (16 + 80) <= 65536 \/ 458752 <= A)
      (MFg1 : mf 0 d2 dg1)
      (PAYPg : 0 < ac_pay F)
      (PTOPg : ac_pay F + zlength (d_prog dg1) <= ATOP)
      (Fg1 : mv_prog cg1 = ac_pay F)
      (Fg2 : mv_prog_len cg1 = zlength (d_prog dg1))
      (PLOg : mv_prog cg1 + mv_prog_len cg1 <= ac_sp F)
      (y0 : Z)
      (e1 : DS)
      (EU0 : u8D dg1 = (y0, e1))
      (E1a : d_arena e1 = d_arena dg1)
      (E1h : d_h e1 = d_h dg1)
      (E1t : d_t e1 = d_t dg1)
      (E1b : d_blocks e1 = d_blocks dg1)
      (E1p : d_prog e1 = d_prog dg1)
      (E1c : d_cfg e1 = d_cfg dg1)
      (E1s : d_sched32 e1 = d_sched32 dg1)
      (E1n : d_alloc_n e1 = d_alloc_n dg1)
      (E1o : d_out_bytes e1 = d_out_bytes dg1)
      (E1l : d_live e1 = d_live dg1)
      (y1 : Z)
      (e2 : DS)
      (EU1 : u8D e1 = (y1, e2))
      (E2a : d_arena e2 = d_arena e1)
      (E2h : d_h e2 = d_h e1)
      (E2t : d_t e2 = d_t e1)
      (E2b : d_blocks e2 = d_blocks e1)
      (E2p : d_prog e2 = d_prog e1)
      (E2c : d_cfg e2 = d_cfg e1)
      (E2s : d_sched32 e2 = d_sched32 e1)
      (E2n : d_alloc_n e2 = d_alloc_n e1)
      (E2o : d_out_bytes e2 = d_out_bytes e1)
      (E2l : d_live e2 = d_live e1)
      (y2 : Z)
      (e3 : DS)
      (EU2 : u8D e2 = (y2, e3))
      (E3a : d_arena e3 = d_arena e2)
      (E3h : d_h e3 = d_h e2)
      (E3t : d_t e3 = d_t e2)
      (E3b : d_blocks e3 = d_blocks e2)
      (E3p : d_prog e3 = d_prog e2)
      (E3c : d_cfg e3 = d_cfg e2)
      (E3s : d_sched32 e3 = d_sched32 e2)
      (E3n : d_alloc_n e3 = d_alloc_n e2)
      (E3o : d_out_bytes e3 = d_out_bytes e2)
      (E3l : d_live e3 = d_live e2)
      (y3 : Z)
      (e4 : DS)
      (EU3 : u8D e3 = (y3, e4))
      (E4a : d_arena e4 = d_arena e3)
      (E4h : d_h e4 = d_h e3)
      (E4t : d_t e4 = d_t e3)
      (E4b : d_blocks e4 = d_blocks e3)
      (E4p : d_prog e4 = d_prog e3)
      (E4c : d_cfg e4 = d_cfg e3)
      (E4s : d_sched32 e4 = d_sched32 e3)
      (E4n : d_alloc_n e4 = d_alloc_n e3)
      (E4o : d_out_bytes e4 = d_out_bytes e3)
      (E4l : d_live e4 = d_live e3)
      (y4 : Z)
      (e5 : DS)
      (EU4 : u8D e4 = (y4, e5))
      (E5a : d_arena e5 = d_arena e4)
      (E5h : d_h e5 = d_h e4)
      (E5t : d_t e5 = d_t e4)
      (E5b : d_blocks e5 = d_blocks e4)
      (E5p : d_prog e5 = d_prog e4)
      (E5c : d_cfg e5 = d_cfg e4)
      (E5s : d_sched32 e5 = d_sched32 e4)
      (E5n : d_alloc_n e5 = d_alloc_n e4)
      (E5o : d_out_bytes e5 = d_out_bytes e4)
      (E5l : d_live e5 = d_live e4)
      (y5 : Z)
      (e6 : DS)
      (EU5 : u8D e5 = (y5, e6)),
    let c6 : vmc := uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))) in
    forall (E6a : d_arena e6 = d_arena e5)
      (E6h : d_h e6 = d_h e5)
      (E6t : d_t e6 = d_t e5)
      (E6b : d_blocks e6 = d_blocks e5)
      (E6p : d_prog e6 = d_prog e5)
      (E6c : d_cfg e6 = d_cfg e5)
      (E6s : d_sched32 e6 = d_sched32 e5)
      (E6n : d_alloc_n e6 = d_alloc_n e5)
      (E6o : d_out_bytes e6 = d_out_bytes e5)
      (E6l : d_live e6 = d_live e5)
      (m5 : mem),
    let S5W : word := Z_to_bv 64 (Z.of_N 18) in
    forall (ZB5 : rw_cells psegs m5 (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])
      (Y0R : 0 <= y0 < 256)
      (Y1R : 0 <= y1 < 256)
      (Y2R : 0 <= y2 < 256)
      (Y3R : 0 <= y3 < 256)
      (Y4R : 0 <= y4 < 256)
      (Y5R : 0 <= y5 < 256),
    let emZ : Z := (y0 + 256 * y1) mod 257 in
    forall (EMR : 0 <= emZ < 257)
      (EMN : (Z.to_N (y0 + 256 * y1) mod 257)%N = Z.to_N emZ)
      (IB15 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB25 : ac_cfg F + zlength (d_cfg e6) <= ac_pay F)
      (IB35 : ac_pay F + zlength (d_prog e6) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (MF6 : mf 0 dg1 e6)
      (CUR6 : d_pc e6 <= d_fe e6),
    let KE : bool -> MD PState bptr zt zobj Z := fun eok : bool => nok <- (if (Z.to_N (y2 + 256 * y3) mod 129 =? 0)%N then ret false else dsl_zalloc raw_malloc Lz (Z.to_N (y2 + 256 * y3) mod 129));; cok <- (if (Z.to_N (y4 + 256 * y5) mod 129 =? 0)%N then ret false else dsl_zalloc raw_malloc Lz (Z.to_N (y4 + 256 * y5) mod 129));; hid <- ZArmsGen.hd_new {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |};; ZArmsGen.ib_put hid {| ib_extra := gzh_extra {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_name := gzh_name {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_comm := gzh_comment {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |} |};;; (let '(st', rc, h') := InflateApi2.inflateGetHeader_m ist hid {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |} in ZArmsGen.hd_put hid h';;; ZArmsGen.hstore slot K_INF (ZO_inf z st') hnv;;; znote ps_so set_so_ps (s "inf_header wb=" ++ sdecZ (WB_OF hnv) ++ s " emax=" ++ udecZ (if eok then Z.of_N (Z.to_N emZ) else 0) ++ s " nmax=" ++ udecZ (if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0) ++ s " cmax=" ++ udecZ (if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0) ++ s " rc=" ++ sdecZ rc ++ nl);;; (if rc =? Z_OK then t <- tget;; tput (zt_set_ihdr t hid);;; ret DSL_OK else ret DSL_LIBERR)) in
    let QA : Z * DS -> PState -> machine_state -> Prop := fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 18) r.1 r.2) st' (arm_postP librep hp F 18 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    let MSE : Z -> mem -> machine_state -> Prop := fun (pe : Z) (mE : mem) (ms : machine_state) => exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11 t3 t4 t5 t6 : word, ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 y2) (Z_to_bv 64 y4) (Z_to_bv 64 (A + 16)) s5 (Z_to_bv 64 y3) (Z_to_bv 64 pv) (Z_to_bv 64 y5) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_MOD1) fc2 None mE (seg_rom psegs) in
    forall (NOTV : forall a : Z, in_block (ac_lb F ++ LA5 ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (eokE : bool)
      (dE : DS)
      (stE : PState)
      (msE : machine_state)
      (JE : ihJ F m d2 c2 LA2 e6 c6 LA5 LBL2 m5 emZ S5W (Z_to_bv 64 hnv) MSE eokE dE stE msE),
    implM psegs (KE eokE dE) stE QA msE.
  Proof.
    intros F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH h2 SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE cg1 dg1 LA5 BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 c6 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 S5W ZB5 Y0R Y1R Y2R Y3R Y4R Y5R emZ EMR EMN IB15 IB25 IB35 MF6 CUR6 KE QA MSE NOTV eokE dE stE msE JE.
    destruct JE as (mE & cE & LAE & pe & MSEh & MCE & DIE & MFE & PRE & PINE & HNE & S144E & BKE & CASEE).
    destruct MSEh as (ra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & s51 & s101 & s111 & t31 & t41 & t51 & t61 & ->).
    pose proof MCE as (LAE' & LBLE' & errvE & VE & RELE & WFE & BANDE & CHE & SCRE & HPE & (ELAE & ELBLE & LRE) & AEFE & SOE & PAYE & CFGE
                       & IB1E & IB2E & IB3E & ERRE & UPE & URE & MEME & STE & AUXE).
    subst LAE' LBLE'.
    assert (PER : 0 <= pe < 2^64).
    { destruct CASEE as [(_ & _ & _ & _ & ->)|(_ & _ & pb & Ab & _ & _ & _ & -> & RB & _)]; [lia|].
      pose proof RB as (RB1 & RB2 & RB3 & RB4 & RB5). lia. }
    assert (CURE : d_pc dE <= d_fe dE) by (pose proof (mf_pc _ _ _ MFE); pose proof (mf_fe _ _ _ MFE); lia).
    unfold KE. cbv beta.
    set (nmZ := (y2 + 256 * y3) mod 129) in *.
    assert (NMR : 0 <= nmZ < 129) by (unfold nmZ; apply Z.mod_pos_bound; lia).
    assert (NMN : (Z.to_N (y2 + 256 * y3) mod 129)%N = Z.to_N nmZ) by (unfold nmZ; rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite NMN.
    match goal with |- implM _ (bindD _ ?k _) _ _ _ => set (KN := k) end.
    set (MSN := fun (pn : Z) (mN : mem) (ms : machine_state) => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word),
        ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 pn) (Z_to_bv 64 y4) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 nmZ) (Z_to_bv 64 pv) (Z_to_bv 64 y5)
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_MOD2) fc2 None mN (seg_rom psegs)).
    assert (NOTVE : forall a, in_block (ac_lb F ++ LAE ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2^64).
    { intros a (b & Hbin & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPE Hbin) as (Q1 & Q2 & Q3 & Q4 & Q5).
      unfold vwin_al, P_V_OFF. clear - Hr Q1 Q2 Q3 Q4 Q5 CE ALO AL AH. split; lia. }
    enough (NEXT2 : forall nok dN stN ms, ihJ F m d2 c2 LA2 dE cE LAE LBL2 mE nmZ S5W (Z_to_bv 64 hnv) MSN nok dN stN ms ->
                      implM psegs (KN nok dN) stN QA ms).
    { destruct (Z.eq_dec nmZ 0) as [EZ|ENZ].
      - (* ======== nm = 0: no name buffer; s2 := 0 ======== *)
        apply implM_prefix'.
        eapply (uih_s10 _ (ac_sp F) y2 y3 mE FR2 fc2); [exact SPL| exact SPH| exact MEME| exact Y2R| exact Y3R| intros y10' y11' y12' _| intros y12' X; exfalso; exact (X EZ)].
        apply evt_done.
        assert (E0N : (Z.to_N nmZ =? 0)%N = true) by (rewrite EZ; reflexivity).
        rewrite E0N. cbn beta iota.
        eapply (implMD_run_bind (retD false) (fun d0 => (false, d0))); [intros st0; reflexivity|]. cbv beta.
        apply NEXT2.
        exists mE, cE, LAE, 0. split; [unfold MSN; rewrite EZ; do 18 eexists; reflexivity|].
        split; [exact MCE|]. split; [exact DIE|]. split; [apply mf_refl; [lia| exact CURE]|]. split; [exact PRE|]. split; [exact PINE|].
        split; [exact HNE|]. split; [exact S144E|]. split; [intros a _ _; reflexivity|].
        left. repeat split; reflexivity.
      - (* ======== nm <> 0: dsl_zalloc(V, nm) ======== *)
        apply implM_prefix'.
        eapply (uih_s10 _ (ac_sp F) y2 y3 mE FR2 fc2); [exact SPL| exact SPH| exact MEME| exact Y2R| exact Y3R| intros y10' y11' y12' X; exfalso; exact (ENZ X)| intros y12' _].
        apply evt_done.
        assert (E0N : (Z.to_N nmZ =? 0)%N = false).
        { apply N.eqb_neq. intros X. apply ENZ. apply (f_equal Z.of_N) in X. rewrite Z2N.id in X by lia. exact X. }
        rewrite E0N. cbn beta iota.
        eapply implMD_bind with (Q1 := fun r s' ms' => ihJ F m d2 c2 LA2 dE cE LAE LBL2 mE nmZ S5W (Z_to_bv 64 hnv) MSN (fst r) (snd r) s' ms').
        2:{ intros a dN stN msN J. apply NEXT2. exact J. }
        eapply implM_post_evtU.
        { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F dE stE mE cE LAE LBL2 errvE (ac_sp F) nmZ FR2 fc2);
            first [ exact AOK| exact VE| exact RELE| exact WFE| exact CHE| exact SCRE| exact HPE| exact LRE| exact AEFE| exact SOE| exact PAYE| exact CFGE
                  | exact IB1E| exact IB2E| exact IB3E| exact ERRE| exact UPE| exact URE| exact MEME| exact AUXE| exact STE| exact A16| exact FRM2
                  | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
        intros [ok dz] st7 ms7 PO. cbv beta.
        destruct PO as (r0' & r1' & r2' & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3' & r4' & r5' & r6' & m7 & errv7 & -> & ZC7 & CASE7).
        pose proof ZC7 as (MI7 & ST7 & ERR7 & AUX7 & SOE7 & AEF7 & SO7 & PAY7 & CFG7 & UP7 & UR7 & FRK7 & PR67 & RP67).
        rewrite (ret_pc_even U_IH_RET_Z2) by (unfold U_IH_RET_Z2; cbn; lia).
        assert (BAND7 : PCONSTS_any F m7).
        { eapply (band_presO F (winVP F) mE m7); [exact BANDE| exact PR67| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
        assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK7 _ _ HNE); [lia| cbn; unfold P_V_OFF; lia]).
        assert (S1447 : rw_cells psegs m7 (ac_sp F + 144) [C8 S5W]) by (apply (FRK7 _ _ S144E); [lia| cbn; unfold P_V_OFF; lia]).
        assert (PR07 : presP F (W18 F) m m7).
        { eapply presP_trans; [exact PRE|]. eapply presP_weakenO; [| exact PR67]. intros a H. left. left. exact H. }
        assert (BK7 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LAE ++ LBL2) a -> m7 (wa a) = mE (wa a)).
        { intros a Ha Hb. destruct (NOTVE a Hb) as [NX _]. exact (proj1 (RP67 a Ha (or_intror (or_intror Hb)) NX)). }
        assert (PIN7 : librep m7 d2 (pws c2) LA2 LBL2).
        { eapply LR_FRAME; [exact PINE| | eapply arena_chain_blocks_of; exact CH2].
          intros a Ha3. assert (Ra : 0 <= a < 2^64 /\ ~ vwin_al (ac_sp F + P_V_OFF) a /\ rclient_addr (ac_lb F ++ LAE ++ LBL2) (ac_sp F) a).
          { destruct Ha3 as [Ha|[Ha|Ha]].
            - assert (Hb : in_block (ac_lb F ++ LAE ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr]. }
              destruct (NOTVE a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - assert (Hb : in_block (ac_lb F ++ LAE ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb. exists b.
                split; [apply in_or_app; right; apply in_or_app; left| exact Hr].
                destruct CASEE as [(_ & _ & _ & -> & _)|(_ & _ & pb & Ab & _ & _ & -> & _)]; [unfold LA5; right; exact Hb| right; unfold LA5; right; exact Hb]. }
              destruct (NOTVE a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - unfold PLIB_W_LO, PLIB_W_HI in Ha. split; [clear - Ha; lia|]. split; [unfold vwin_al, P_V_OFF; clear - Ha SPL; lia|].
              right. left. split; [clear - Ha; lia|].
              unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros X. clear - Ha X.
              repeat match type of X with _ \/ _ => destruct X as [X|X] end; lia. }
          destruct Ra as (RA & NX & RC). exact (proj1 (RP67 a RA RC NX)). }
        destruct ok.
        2:{ (* ======== the arena refused: nothing changed; s2 := 0 ======== *)
          destruct CASE7 as (Edz & Ea0 & V7 & CH7 & SCR7 & HP7 & LR7). subst dz g0. cbn [fst snd].
          eapply (uih_s11 _ (ac_sp F) (wz 0) m7 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
          exists m7, cE, LAE, 0. split; [do 18 eexists; reflexivity|].
          split.
          { exists LAE, LBL2, errv7.
            split; [exact V7|]. split; [exact RELE|]. split; [exact WFE|]. split; [exact BAND7|]. split; [exact CH7|]. split; [exact SCR7|]. split; [exact HP7|].
            split; [exact (conj eq_refl (conj eq_refl LR7))|].
            split; [exact AEF7|]. split; [exact SO7|]. split; [exact PAY7|]. split; [exact CFG7|].
            split; [exact IB1E|]. split; [exact IB2E|]. split; [exact IB3E|].
            split; [exact ERR7|]. split; [exact UP7|]. split; [exact UR7|]. split; [exact MI7|]. split; [exact ST7| exact AUX7]. }
          split; [exact DIE|]. split; [apply mf_refl; [lia| exact CURE]|]. split; [exact PR07|]. split; [exact PIN7|].
          split; [exact HN7|]. split; [exact S1447|]. split; [exact BK7|].
          left. repeat split; reflexivity. }
        (* ======== granted: the zeroed (16 + nm)-byte block heads the arena; s2 := its payload ======== *)
        destruct CASE7 as (pb & Ab & -> & -> & RBR7 & LIVE7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & ZB7). cbn [fst snd].
        eapply (uih_s11 _ (ac_sp F) (wz (Ab + 16)) m7 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
        exists m7, (zgrow_c cE Ab (16 + nmZ)), ((pb, Ab, 16 + nmZ) :: LAE), (Ab + 16). split; [do 18 eexists; reflexivity|].
        split.
        { exists ((pb, Ab, 16 + nmZ) :: LAE), LBL2, errv7.
          split; [exact V7|]. split; [exact REL7|]. split; [exact WF7|]. split; [exact BAND7|]. split; [exact CH7|]. split; [exact SCR7|]. split; [exact HP7|].
          split. { split; [reflexivity|]. split; [reflexivity|]. change (pws (zgrow_c cE Ab (16 + nmZ))) with (pws cE).
                   eapply (LR_ARENA m7 (zgrant dE pb (16 + nmZ)) (pws cE) LAE LBL2 dE pb Ab (16 + nmZ)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR7]. }
          split; [exact AEF7|]. split; [exact SO7|]. split; [exact PAY7|]. split; [exact CFG7|].
          split; [exact IB1E|]. split; [exact IB2E|]. split; [exact IB3E|].
          split; [exact ERR7|]. split; [exact UP7|]. split; [exact UR7|]. split; [exact MI7|]. split; [exact ST7| exact AUX7]. }
        split; [apply zgrant_dinvU; [exact DIE| exact WF7| lia]|]. split; [apply zgrant_mf0O; exact CURE|].
        split; [exact PR07|]. split; [exact PIN7|]. split; [exact HN7|]. split; [exact S1447|]. split; [exact BK7|].
        right. split; [reflexivity|]. split; [exact ENZ|]. exists pb, Ab.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR7| exact ZB7]. }
    (* ==== NEXT2: the comment buffer (from +0x2440) ==== *)
    intros nokN dN stN msN JN.
    destruct JN as (mN & cN & LAN & pn & MSNh & MCN & DIN & MFN & PRN & PINN & HNN & S144N & BKN & CASEN).
    destruct MSNh as (ra2 & t02 & t12 & t22 & a02 & a12 & a22 & a32 & a42 & a52 & a62 & a72 & s102 & s112 & t32 & t42 & t52 & t62 & ->).
    pose proof MCN as (LAN' & LBLN' & errvN & VN & RELN & WFN & BANDN & CHN & SCRN & HPN & (ELAN & ELBLN & LRN) & AEFN & SON & PAYN & CFGN
                       & IB1N & IB2N & IB3N & ERRN & UPN & URN & MEMN & STN & AUXN).
    subst LAN' LBLN'.
    assert (PNR : 0 <= pn < 2^64).
    { destruct CASEN as [(_ & _ & _ & _ & ->)|(_ & _ & pb & Ab & _ & _ & _ & -> & RB & _)]; [clear; lia|].
      pose proof RB as (RB1 & RB2 & RB3 & RB4 & RB5). clear - RB1 RB2 RB3 RB4 RB5. lia. }
    assert (CURN : d_pc dN <= d_fe dN) by (pose proof (mf_pc _ _ _ MFN); pose proof (mf_fe _ _ _ MFN); clear - CURE H H0; lia).
    unfold KN. cbv beta.
    set (cmZ := (y4 + 256 * y5) mod 129) in *.
    assert (CMR : 0 <= cmZ < 129) by (unfold cmZ; apply Z.mod_pos_bound; clear; lia).
    assert (CMN : (Z.to_N (y4 + 256 * y5) mod 129)%N = Z.to_N cmZ) by (unfold cmZ; rewrite Z2N.inj_mod by (clear - Y4R Y5R; lia); reflexivity).
    rewrite CMN.
    match goal with |- implM _ (bindD _ ?k _) _ _ _ => set (KC := k) end.
    set (MSC := fun (pc : Z) (mC : mem) (ms : machine_state) => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word),
        ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 nmZ) (Z_to_bv 64 pv) (Z_to_bv 64 cmZ)
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_FILL) fc2 None mC (seg_rom psegs)).
    assert (NOTVN : forall a, in_block (ac_lb F ++ LAN ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2^64).
    { intros a (b & Hbin & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPN Hbin) as (Q1 & Q2 & Q3 & Q4 & Q5).
      unfold vwin_al, P_V_OFF. clear - Hr Q1 Q2 Q3 Q4 Q5 CE ALO AL AH. split; lia. }
    enough (NEXT3 : forall cok dC stC ms, ihJ F m d2 c2 LA2 dN cN LAN LBL2 mN cmZ S5W (Z_to_bv 64 hnv) MSC cok dC stC ms ->
                      implM psegs (KC cok dC) stC QA ms).
    { destruct (Z.eq_dec cmZ 0) as [EZ|ENZ].
      - (* ======== cm = 0: no comment buffer; s3 := 0 ======== *)
        apply implM_prefix'.
        eapply (uih_s12 _ (ac_sp F) y4 y5 mN FR2 fc2); [exact SPL| exact SPH| exact Y4R| exact Y5R| intros y10' y11' y12' _| intros y12' X; exfalso; exact (X EZ)].
        apply evt_done.
        assert (E0N : (Z.to_N cmZ =? 0)%N = true) by (rewrite EZ; reflexivity).
        rewrite E0N. cbn beta iota.
        eapply (implMD_run_bind (retD false) (fun d0 => (false, d0))); [intros st0; reflexivity|]. cbv beta.
        apply NEXT3.
        exists mN, cN, LAN, 0. split; [unfold MSC; rewrite EZ; do 18 eexists; reflexivity|].
        split; [exact MCN|]. split; [exact DIN|]. split; [apply mf_refl; [apply Z.le_refl| exact CURN]|]. split; [exact PRN|]. split; [exact PINN|].
        split; [exact HNN|]. split; [exact S144N|]. split; [intros a _ _; reflexivity|].
        left. repeat split; reflexivity.
      - (* ======== cm <> 0: dsl_zalloc(V, cm) ======== *)
        apply implM_prefix'.
        eapply (uih_s12 _ (ac_sp F) y4 y5 mN FR2 fc2); [exact SPL| exact SPH| exact Y4R| exact Y5R| intros y10' y11' y12' X; exfalso; exact (ENZ X)| intros y12' _].
        apply evt_done.
        assert (E0N : (Z.to_N cmZ =? 0)%N = false).
        { apply N.eqb_neq. intros X. apply ENZ. apply (f_equal Z.of_N) in X. rewrite Z2N.id in X by (clear - CMR; lia). exact X. }
        rewrite E0N. cbn beta iota.
        eapply implMD_bind with (Q1 := fun r s' ms' => ihJ F m d2 c2 LA2 dN cN LAN LBL2 mN cmZ S5W (Z_to_bv 64 hnv) MSC (fst r) (snd r) s' ms').
        2:{ intros a dC stC msC J. apply NEXT3. exact J. }
        eapply implM_post_evtU.
        { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F dN stN mN cN LAN LBL2 errvN (ac_sp F) cmZ FR2 fc2);
            first [ exact AOK| exact VN| exact RELN| exact WFN| exact CHN| exact SCRN| exact HPN| exact LRN| exact AEFN| exact SON| exact PAYN| exact CFGN
                  | exact IB1N| exact IB2N| exact IB3N| exact ERRN| exact UPN| exact URN| exact MEMN| exact AUXN| exact STN| exact A16| exact FRM2
                  | (unfold ZALLOC_STACK, RMALLOC_STACK; clear - ALO CE AL; lia)| (clear - SPL; lia)| (clear - CMR; lia)]. }
        intros [ok dz] st8 ms8 PO. cbv beta.
        destruct PO as (r0' & r1' & r2' & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3' & r4' & r5' & r6' & m8 & errv8 & -> & ZC8 & CASE8).
        pose proof ZC8 as (MI8 & ST8 & ERR8 & AUX8 & SOE8 & AEF8 & SO8 & PAY8 & CFG8 & UP8 & UR8 & FRK8 & PR78 & RP78).
        rewrite (ret_pc_even U_IH_RET_Z3) by (unfold U_IH_RET_Z3; cbn; lia).
        assert (BAND8 : PCONSTS_any F m8).
        { eapply (band_presO F (winVP F) mN m8); [exact BANDN| exact PR78| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. clear - Ha X. lia. }
        assert (HN8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK8 _ _ HNN); [clear; lia| cbn; unfold P_V_OFF; clear; lia]).
        assert (S1448 : rw_cells psegs m8 (ac_sp F + 144) [C8 S5W]) by (apply (FRK8 _ _ S144N); [clear; lia| cbn; unfold P_V_OFF; clear; lia]).
        assert (PR08 : presP F (W18 F) m m8).
        { eapply presP_trans; [exact PRN|]. eapply presP_weakenO; [| exact PR78]. intros a H. left. left. exact H. }
        assert (BK8 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LAN ++ LBL2) a -> m8 (wa a) = mN (wa a)).
        { intros a Ha Hb. destruct (NOTVN a Hb) as [NX _]. exact (proj1 (RP78 a Ha (or_intror (or_intror Hb)) NX)). }
        assert (LA2N : forall b, In b LA2 -> In b LAN).
        { intros b Hb.
          assert (H5 : In b LA5) by (unfold LA5; right; exact Hb).
          assert (HE : In b LAE).
          { destruct CASEE as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact H5| right; exact H5]. }
          destruct CASEN as [(_ & _ & _ & EL & _)|(_ & _ & pb & Ab & _ & _ & EL & _)]; rewrite EL; [exact HE| right; exact HE]. }
        assert (PIN8 : librep m8 d2 (pws c2) LA2 LBL2).
        { eapply LR_FRAME; [exact PINN| | eapply arena_chain_blocks_of; exact CH2].
          intros a Ha3. assert (Ra : 0 <= a < 2^64 /\ ~ vwin_al (ac_sp F + P_V_OFF) a /\ rclient_addr (ac_lb F ++ LAN ++ LBL2) (ac_sp F) a).
          { destruct Ha3 as [Ha|[Ha|Ha]].
            - assert (Hb : in_block (ac_lb F ++ LAN ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr]. }
              destruct (NOTVN a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - assert (Hb : in_block (ac_lb F ++ LAN ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb. exists b.
                split; [apply in_or_app; right; apply in_or_app; left; apply LA2N; exact Hb| exact Hr]. }
              destruct (NOTVN a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - unfold PLIB_W_LO, PLIB_W_HI in Ha. split; [clear - Ha; lia|]. split; [unfold vwin_al, P_V_OFF; clear - Ha SPL; lia|].
              right. left. split; [clear - Ha; lia|].
              unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros X. clear - Ha X.
              repeat match type of X with _ \/ _ => destruct X as [X|X] end; lia. }
          destruct Ra as (RA & NX & RC). exact (proj1 (RP78 a RA RC NX)). }
        destruct ok.
        2:{ (* ======== the arena refused: nothing changed; s3 := 0 ======== *)
          destruct CASE8 as (Edz & Ea0 & V8 & CH8 & SCR8 & HP8 & LR8). subst dz g0. cbn [fst snd].
          eapply (uih_s13 _ (ac_sp F) (wz 0) m8 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
          exists m8, cN, LAN, 0. split; [do 18 eexists; reflexivity|].
          split.
          { exists LAN, LBL2, errv8.
            split; [exact V8|]. split; [exact RELN|]. split; [exact WFN|]. split; [exact BAND8|]. split; [exact CH8|]. split; [exact SCR8|]. split; [exact HP8|].
            split; [exact (conj eq_refl (conj eq_refl LR8))|].
            split; [exact AEF8|]. split; [exact SO8|]. split; [exact PAY8|]. split; [exact CFG8|].
            split; [exact IB1N|]. split; [exact IB2N|]. split; [exact IB3N|].
            split; [exact ERR8|]. split; [exact UP8|]. split; [exact UR8|]. split; [exact MI8|]. split; [exact ST8| exact AUX8]. }
          split; [exact DIN|]. split; [apply mf_refl; [apply Z.le_refl| exact CURN]|]. split; [exact PR08|]. split; [exact PIN8|].
          split; [exact HN8|]. split; [exact S1448|]. split; [exact BK8|].
          left. repeat split; reflexivity. }
        (* ======== granted: the zeroed (16 + cm)-byte block heads the arena; s3 := its payload ======== *)
        destruct CASE8 as (pb & Ab & -> & -> & RBR8 & LIVE8 & V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & LR8 & ZB8). cbn [fst snd].
        eapply (uih_s13 _ (ac_sp F) (wz (Ab + 16)) m8 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
        exists m8, (zgrow_c cN Ab (16 + cmZ)), ((pb, Ab, 16 + cmZ) :: LAN), (Ab + 16). split; [do 18 eexists; reflexivity|].
        split.
        { exists ((pb, Ab, 16 + cmZ) :: LAN), LBL2, errv8.
          split; [exact V8|]. split; [exact REL8|]. split; [exact WF8|]. split; [exact BAND8|]. split; [exact CH8|]. split; [exact SCR8|]. split; [exact HP8|].
          split. { split; [reflexivity|]. split; [reflexivity|]. change (pws (zgrow_c cN Ab (16 + cmZ))) with (pws cN).
                   eapply (LR_ARENA m8 (zgrant dN pb (16 + cmZ)) (pws cN) LAN LBL2 dN pb Ab (16 + cmZ)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR8]. }
          split; [exact AEF8|]. split; [exact SO8|]. split; [exact PAY8|]. split; [exact CFG8|].
          split; [exact IB1N|]. split; [exact IB2N|]. split; [exact IB3N|].
          split; [exact ERR8|]. split; [exact UP8|]. split; [exact UR8|]. split; [exact MI8|]. split; [exact ST8| exact AUX8]. }
        split; [apply zgrant_dinvU; [exact DIN| exact WF8| clear - CMR; lia]|]. split; [apply zgrant_mf0O; exact CURN|].
        split; [exact PR08|]. split; [exact PIN8|]. split; [exact HN8|]. split; [exact S1448|]. split; [exact BK8|].
        right. split; [reflexivity|]. split; [exact ENZ|]. exists pb, Ab.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR8| exact ZB8]. }
    (* ==== NEXT3: at +0x247c (FILL): the header's fields, the header site, the note, the closes ==== *)
    intros cokC dC stC msC JC.
        exact (ihdr_fillU F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 ZB5 Y0R Y1R Y2R Y3R Y4R Y5R EMR EMN IB15 IB25 IB35 MF6 CUR6 NOTV eokE dE mE cE LAE pe MFE BKE CASEE IB1E IB2E IB3E PER CURE NMR NMN NOTVE nokN dN mN cN LAN pn MFN BKN CASEN IB1N IB2N IB3N PNR CURN CMR CMN NOTVN cokC dC stC msC JC).
  Qed.

  Theorem U_A18_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SBH) & (loc & SBL)). unfold P_S_OFF, P_LOCALS_OFF in SBH, SBL.
    (* the frame bounds every machine piece asks (proved once: lia in the later, larger contexts is slow) *)
    assert (SPL : AddrU.img_hi <= ac_sp F) by lia.
    assert (SPH : ac_sp F + 1312 <= 2^64) by lia.
    (* the S band: [264,272) the hn word | [272,504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SBH ltac:(reflexivity)) as SHs.
    cbn [mk_CB_cells app] in SHs.
    lazymatch type of SHs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SHs; set (h2 := b) in SHs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SHs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw. clear SHs.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SHw.
    (* the op-index save word [144,152) *)
    pose proof (rw_cells_cb_words m (ac_sp F + 144) [] 1 sc3 [] ltac:(cbn [app]; exact SB2)) as S144w.
    cbn [zcells zjunks app map firstn skipn] in S144w.
    set (w144 := zjunk _) in S144w.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 18%N d) with (zstepD 18%N d).
    rewrite Z18. unfold ZArmsGen.op_inf_header.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U_IH_ENTRY_arm. unfold wz in *.
    (* ==== +0x1388: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (uih_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W18 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 264) (ac_sp F + 272)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. unfold W18, hnWinO, P_WIHN_OFF. left. right. split; lia. }
    assert (S1441 : rw_cells psegs m1 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]) by (eapply rw_cells_transport; [exact S144w| exact MU1| exact WM1| cbn; lia]).
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_inf ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U_IH_RET_WI) by (unfold U_IH_RET_WI; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR12 : presP F (W18 F) m1 m2) by (eapply presP_weakenO; [| exact PR2]; intros a X; left; exact X).
    assert (PR02 : presP F (W18 F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 1); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (S1442 : rw_cells psegs m2 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 264)) m1 m2); [exact S1441| exact PR2| lia| cbn; lia|].
      intros a Ha X. unfold hnWinO, winVP, P_V_OFF in X. cbn in Ha. lia. }
    destruct w as [[[[slot hnv] z] ist]|].
    2:{ (* ===== want_inf gave NULL: SKIP (+0x13a0 -> +0x256c -> the accounting tail with s10 = 2) ===== *)
      subst pv.
      apply implM_prefix'.
      eapply (uih_s1 _ (ac_sp F) 0 m2 FR2 fc2); [lia| lia| lia| |].
      - intros _. apply uih_x. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (ihdr_exitU F d d2 m m2 st2 c2 DSL_SKIP scr sc2 loc h2 w2 (Z_to_bv 64 w144));
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2| exact SB0| exact SB1
          | exact SBL| exact SH2| exact PR02| exact HN2| exact S1442| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ===== the stream at pv: dsl_zalloc(V, 80) (the header; zalloc_siteA_r2) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
    cbn beta iota zeta.
    apply implM_prefix'.
    eapply (uih_s1 _ (ac_sp F) pv m2 FR2 fc2); [lia| lia| lia| intros X; exfalso; lia|].
    intros _. apply evt_done.
    eapply implMD_bind.
    { change SIZEOF_gz_header with (Z.to_N 80).
      eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d2 st2 m2 c2 LA2 LBL2 errv2 (ac_sp F) 80 FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact A16| exact FRM2
              | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & m4 & errv4 & -> & ZC & CASE).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
    rewrite (ret_pc_even U_IH_RET_Z0) by (unfold U_IH_RET_Z0; cbn; lia).
    assert (PR04 : presP F (W18 F) m m4).
    { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a H. unfold W18, hnWinO. left. left. exact H. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK4 _ _ HN2); [lia| cbn; unfold P_V_OFF; lia]).
    assert (S1444 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]) by (apply (FRK4 _ _ S1442); [lia| cbn; unfold P_V_OFF; lia]).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; back from dsl_zalloc with a0 = 0 ======== *)
      destruct CASE as (Edz & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst dz b0. cbn [negb].
      assert (MC4 : MINVC F d2 st4 m4 c2).
      { exists LA2, LBL2, errv4.
        split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
        split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
      apply implM_prefix'.
      eapply (uih_s2 _ (ac_sp F) 0 (Z_to_bv 64 w144) m4 FR2 fc2); [lia| lia| lia| exact MI4| exact S1444| |].
      - intros _. apply uih_x. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (ihdr_exitU F d d2 m m4 st4 c2 DSL_SKIP scr sc2 loc h2 (Z_to_bv 64 hnv) (Z_to_bv 64 w144));
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI2| exact AF2| exact SB0| exact SB1
          | exact SBL| exact SH2| exact PR04| exact HN4| exact S1444| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ======== granted: the zeroed 96-byte header block (p, A) heads the arena; back from dsl_zalloc with a0 = A + 16 ======== *)
    destruct CASE as (p & A & -> & -> & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4). cbn [negb].
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    set (cg1 := zgrow_c c2 A (16 + 80)) in *.
    set (dg1 := zgrant d2 p (16 + 80)) in *.
    assert (MFg1 : mf 0 d2 dg1) by (apply zgrant_mf0O; exact PC2).
    assert (LRg1 : librep m4 dg1 (pws cg1) ((p, A, 16 + 80) :: LA2) LBL2).
    { change (pws cg1) with (pws c2). eapply (LR_ARENA m4 dg1 (pws c2) LA2 LBL2 d2 p A (16 + 80)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR4]. }
    assert (MCg1 : MINVC F dg1 st4 m4 cg1).
    { exists ((p, A, 16 + 80) :: LA2), LBL2, errv4.
      split; [exact V4|]. split; [exact REL4|]. split; [exact WF4|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LRg1|].
      split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
      split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
      split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
    assert (DIg1 : dinv dg1) by (apply zgrant_dinvU; [exact DI2| exact WF4| lia]).
    pose proof (u8_pre_ofA hp F dg1 st4 m4 cg1 _ LBL2 AOK V4 REL4 WF4 CH4 HP4 IB12 IB22 IB32) as (WFCg & PREg & PAYPg & PTOPg).
    pose proof REL4 as (Fg1 & Fg2 & _).
    set (P := to_bytes (d_prog dg1)) in *.
    assert (PBg : u8ro psegs m4 (mv_prog cg1) P) by (unfold u8ro; rewrite Fg1; exact PAY4).
    assert (PLOg : mv_prog cg1 + mv_prog_len cg1 <= ac_sp F) by (rewrite Fg1, Fg2; lia).
    (* ==== the model's three bounded reads: em <- dsl_bounded 256 ;; nm <- dsl_bounded 128 ;; cm <- dsl_bounded 128 ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz 256) (boundedD 256)); [intros st0; apply dsl_bounded_run|].
    cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz 128) (boundedD 128)); [intros st0; apply dsl_bounded_run|].
    cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz 128) (boundedD 128)); [intros st0; apply dsl_bounded_run|].
    cbv beta.
    pose proof (u8_step hp _ _ dg1 cg1 REL4 DIg1) as T0. destruct (u8D dg1) as [y0 e1] eqn:EU0. cbn [fst snd] in T0.
    destruct T0 as (U0 & R1 & D1 & M1 & E1a & E1h & E1t & E1b & E1p & E1c & E1s & E1n & E1o & E1l).
    pose proof (u8_step hp _ _ e1 (uv1 cg1) R1 D1) as T1. destruct (u8D e1) as [y1 e2] eqn:EU1. cbn [fst snd] in T1.
    destruct T1 as (U1 & R2 & D2' & M2 & E2a & E2h & E2t & E2b & E2p & E2c & E2s & E2n & E2o & E2l).
    pose proof (u8_step hp _ _ e2 (uv1 (uv1 cg1)) R2 D2') as T2. destruct (u8D e2) as [y2 e3] eqn:EU2. cbn [fst snd] in T2.
    destruct T2 as (U2 & R3 & D3 & M3 & E3a & E3h & E3t & E3b & E3p & E3c & E3s & E3n & E3o & E3l).
    pose proof (u8_step hp _ _ e3 (uv1 (uv1 (uv1 cg1))) R3 D3) as T3. destruct (u8D e3) as [y3 e4] eqn:EU3. cbn [fst snd] in T3.
    destruct T3 as (U3 & R4 & D4 & M4 & E4a & E4h & E4t & E4b & E4p & E4c & E4s & E4n & E4o & E4l).
    pose proof (u8_step hp _ _ e4 (uv1 (uv1 (uv1 (uv1 cg1)))) R4 D4) as T4. destruct (u8D e4) as [y4 e5] eqn:EU4. cbn [fst snd] in T4.
    destruct T4 as (U4 & R5 & D5 & M5 & E5a & E5h & E5t & E5b & E5p & E5c & E5s & E5n & E5o & E5l).
    pose proof (u8_step hp _ _ e5 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))) R5 D5) as T5. destruct (u8D e5) as [y5 e6] eqn:EU5. cbn [fst snd] in T5.
    destruct T5 as (U5 & R6 & D6 & M6 & E6a & E6h & E6t & E6b & E6p & E6c & E6s & E6n & E6o & E6l).
    rewrite E1p in U1. rewrite E2p, E1p in U2. rewrite E3p, E2p, E1p in U3. rewrite E4p, E3p, E2p, E1p in U4.
    rewrite E5p, E4p, E3p, E2p, E1p in U5. fold P in U0, U1, U2, U3, U4, U5.
    unfold boundedD, u16D. rewrite EU0, EU1. cbn beta iota zeta. rewrite EU2, EU3. cbn beta iota zeta. rewrite EU4, EU5. cbn beta iota zeta.
    cbn [fst snd].
    change ((if (DSL_BUF_MAX DslZlib.Lz <? 256)%N then DSL_BUF_MAX DslZlib.Lz else 256%N) + 1)%N with 257%N.
    change ((if (DSL_BUF_MAX DslZlib.Lz <? 128)%N then DSL_BUF_MAX DslZlib.Lz else 128%N) + 1)%N with 129%N.
    (* ==== +0x13b4 .. +0x142c: the header pointer kept, the op index saved @144, six dsl_u8 calls ==== *)
    apply implM_prefix'.
    eapply (uih_reads _ (ac_sp F) (A + 16) (Z_to_bv 64 w144) cg1 P m4 FR2 fc2);
      [lia| lia| lia| exact MI4| exact S1444| exact V4| exact PBg| exact PREg| exact PLOg|].
    intros m5 z11 z12 z13 S1445 MU45 WM45 MI5 V5 PB5.
    set (W5 := [(ac_sp F + 144, ac_sp F + 152); (ac_sp F + 504 + 16, ac_sp F + 504 + 24)]) in *.
    assert (WV5 : wbelow W5 (ac_lo F) (ac_sp F + P_LOCALS_OFF)) by (unfold W5, wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
    assert (BAND5 : PCONSTS_any F m5)
      by (eapply pconsts_transport; [exact BAND4| exact MU45| exact WM45| unfold W5, P_BANDC_OFF; cbn; lia| unfold W5, P_BAND_OFF; cbn; lia| unfold W5, P_BANDB_OFF; cbn; lia]).
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU45| exact WM45| unfold W5; cbn; lia]).
    assert (MC5 : MemInvPc (pinL ((p, A, 16 + 80) :: LA2) LBL2) hp F e6 st4 m5 (uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))))).
    { eapply (minvc_reframe (pinL ((p, A, 16 + 80) :: LA2) LBL2) hp (pinL_frame _ _) (pinL_vm _ _) F dg1 e6 st4 m4 m5 W5 cg1 _
                ((p, A, 16 + 80) :: LA2) LBL2 errv4);
        try first [exact V4| exact REL4| exact WF4| exact CH4| exact SCR4| exact HP4| exact (conj eq_refl (conj eq_refl LRg1))
                  | exact AEF4| exact SO4| exact PAY4| exact CFG4
                  | exact IB12| exact IB22| exact IB32| exact ERR4| exact UP4| exact UR4| exact AUX4| exact AOK| exact BAND5| exact MU45
                  | exact WM45| exact WV5| exact MI5| exact ST5| exact V5| exact R6| exact (di_wf _ D6)| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH4).
      all: try congruence.
      all: assert (ECFGg : d_cfg dg1 = d_cfg d2) by reflexivity; assert (EPRGg : d_prog dg1 = d_prog d2) by reflexivity.
      all: rewrite ?ECFGg, ?EPRGg; unfold zlength in *; lia. }
    (* what the reads keep: everything below SPF + 144 and the S band, the heap, the image *)
    assert (KEEP5 : forall a, 0 <= a < ac_sp F + 144 -> m5 (wa a) = m4 (wa a)).
    { intros a Ha. apply MU45. rewrite wa_unsigned by lia. unfold W5. cbn. lia. }
    assert (PIN5 : librep m5 d2 (pws c2) LA2 LBL2).
    { eapply LR_FRAME; [exact LR4| | eapply arena_chain_blocks_of; exact CH2].
      intros a [Ha|[Ha|Ha]]; apply KEEP5.
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; right; apply in_or_app; left; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - unfold PLIB_W_LO, PLIB_W_HI in Ha. lia. }
    assert (ZB5 : rw_cells psegs m5 (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
    { eapply rw_cells_transport; [exact ZB4| exact MU45| exact WM45|]. unfold W5. cbn. lia. }
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN4| exact MU45| exact WM45| unfold W5; cbn; lia]).
    assert (PR45 : presP F (W18 F) m4 m5).
    { eapply (presP_storesIH F st4 (((p, A, 16 + 80) :: LA2) ++ LBL2) m4 m5 _ W5); [exact HP4| exact AOK| | exact MU45| exact WM45].
      unfold W5.
      constructor; [split; [cbn; lia| intros a Ha; cbn in Ha; unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF; lia]|].
      constructor; [split; [cbn; lia| intros a Ha; cbn in Ha; unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF; lia]| constructor]. }
    assert (PR05 : presP F (W18 F) m m5) by (eapply presP_trans; [exact PR04| exact PR45]).
    (* ==== the bytes as the model's values ==== *)
    rewrite <- U0, <- U1, <- U2, <- U3, <- U4, <- U5.
    assert (Y0R : 0 <= y0 < 256) by (rewrite U0; apply u8_val_range).
    assert (Y1R : 0 <= y1 < 256) by (rewrite U1; apply u8_val_range).
    assert (Y2R : 0 <= y2 < 256) by (rewrite U2; apply u8_val_range).
    assert (Y3R : 0 <= y3 < 256) by (rewrite U3; apply u8_val_range).
    assert (Y4R : 0 <= y4 < 256) by (rewrite U4; apply u8_val_range).
    assert (Y5R : 0 <= y5 < 256) by (rewrite U5; apply u8_val_range).
    set (emZ := (y0 + 256 * y1) mod 257) in *.
    assert (EMR : 0 <= emZ < 257) by (unfold emZ; apply Z.mod_pos_bound; lia).
    assert (EMN : (Z.to_N (y0 + 256 * y1) mod 257)%N = Z.to_N emZ) by (unfold emZ; rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite EMN.
    set (c6 := uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1)))))) in *.
    set (LA5 := (p, A, 16 + 80) :: LA2) in *.
    match type of S1445 with rw_cells _ _ _ [C8 ?w] => set (S5W := w) in * end.
    pose proof MC5 as (LA5' & LBL5' & errv5 & V5' & REL5 & WF5 & BAND5' & CH5 & SCR5 & HP5 & (ELA5 & ELBL5 & LR5) & AEF5 & SO5 & PAY5 & CFG5
                       & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5' & AUX5).
    subst LA5' LBL5'.
    assert (MF6 : mf 0 dg1 e6).
    { replace 0 with (0 + 0 + 0 + 0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact M1| exact M2| lia| lia]| exact M3| lia| lia]
                                         | exact M4| lia| lia]| exact M5| lia| lia]| exact M6| lia| lia]. }
    assert (CUR6 : d_pc e6 <= d_fe e6) by (destruct D6 as [W6 _ _ _ _ _]; pose proof (vw_cur _ W6); lia).
    match goal with |- evt _ (fun _ => implM _ (bindD _ ?k _) _ ?qq _) _ => set (KE := k); set (QA := qq) end.
    set (MSE := fun (pe : Z) (mE : mem) (ms : machine_state) => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11 t3 t4 t5 t6 : word),
        ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 y2) (Z_to_bv 64 y4) (Z_to_bv 64 (A + 16)) s5 (Z_to_bv 64 y3) (Z_to_bv 64 pv) (Z_to_bv 64 y5)
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_MOD1) fc2 None mE (seg_rom psegs)).
    (* the heap blocks and the library statics a later step keeps (rpres of a zalloc) *)
    assert (NOTV : forall a, in_block (ac_lb F ++ LA5 ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2^64).
    { intros a (b & Hbin & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 Hbin) as (Q1 & Q2 & Q3 & Q4 & Q5).
      unfold vwin_al, P_V_OFF. clear - Hr Q1 Q2 Q3 Q4 Q5 CE ALO AL AH. split; lia. }
    enough (NEXT : forall eok dE stE ms, ihJ F m d2 c2 LA2 e6 c6 LA5 LBL2 m5 emZ S5W (Z_to_bv 64 hnv) MSE eok dE stE ms ->
                     implM psegs (KE eok dE) stE QA ms).
    { destruct (Z.eq_dec emZ 0) as [EZ|ENZ].
      - (* ======== em = 0: no extra buffer; s0 := 0 ======== *)
        eapply (uih_s8 _ (ac_sp F) emZ (Z_to_bv 64 y5) m5 FR2 fc2); [exact SPL| exact SPH| clear - EMR; lia| intros _| intros X; exfalso; exact (X EZ)].
        apply evt_done.
        assert (E0N : (Z.to_N emZ =? 0)%N = true) by (rewrite EZ; reflexivity).
        rewrite E0N. cbn beta iota.
        eapply (implMD_run_bind (retD false) (fun d0 => (false, d0))); [intros st0; reflexivity|]. cbv beta.
        apply NEXT.
        exists m5, c6, LA5, 0. split; [do 19 eexists; reflexivity|].
        split; [exact MC5|]. split; [exact D6|].
        split; [apply mf_refl; [lia| first [exact CUR6| (match goal with |- ?g => idtac "MFGOAL" g end; fail)]]|].
        split; [exact PR05|]. split; [exact PIN5|].
        split; [exact HN5|]. split; [exact S1445|]. split; [intros a _ _; reflexivity|].
        left. repeat split; reflexivity.
      - (* ======== em <> 0: dsl_zalloc(V, em) ======== *)
        eapply (uih_s8 _ (ac_sp F) emZ (Z_to_bv 64 y5) m5 FR2 fc2); [exact SPL| exact SPH| clear - EMR; lia| intros X; exfalso; exact (ENZ X)| intros _].
        apply evt_done.
        assert (E0N : (Z.to_N emZ =? 0)%N = false).
        { apply N.eqb_neq. intros X. apply ENZ. apply (f_equal Z.of_N) in X. rewrite Z2N.id in X by lia. exact X. }
        rewrite E0N. cbn beta iota.
        eapply implMD_bind with (Q1 := fun r s' ms' => ihJ F m d2 c2 LA2 e6 c6 LA5 LBL2 m5 emZ S5W (Z_to_bv 64 hnv) MSE (fst r) (snd r) s' ms').
        2:{ intros a dE stE msE J. apply NEXT. exact J. }
        eapply implM_post_evtU.
        { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F e6 st4 m5 c6 LA5 LBL2 errv5 (ac_sp F) emZ FR2 fc2);
            first [ exact AOK| exact V5'| exact REL5| exact WF5| exact CH5| exact SCR5| exact HP5| exact LR5| exact AEF5| exact SO5| exact PAY5| exact CFG5
                  | exact IB15| exact IB25| exact IB35| exact ERR5| exact UP5| exact UR5| exact MEMI5| exact AUX5| exact ST5'| exact A16| exact FRM2
                  | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
        intros [ok dz] st6 ms6 PO. cbv beta.
        destruct PO as (r0' & r1' & r2' & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3' & r4' & r5' & r6' & m6 & errv6 & -> & ZC6 & CASE6).
        pose proof ZC6 as (MI6 & ST6 & ERR6 & AUX6 & SOE6 & AEF6 & SO6 & PAY6 & CFG6 & UP6 & UR6 & FRK6 & PR56 & RP56).
        rewrite (ret_pc_even U_IH_RET_Z1) by (unfold U_IH_RET_Z1; cbn; lia).
        assert (BAND6 : PCONSTS_any F m6).
        { eapply (band_presO F (winVP F) m5 m6); [exact BAND5'| exact PR56| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
        assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK6 _ _ HN5); [lia| cbn; unfold P_V_OFF; lia]).
        assert (S1446 : rw_cells psegs m6 (ac_sp F + 144) [C8 S5W]) by (apply (FRK6 _ _ S1445); [lia| cbn; unfold P_V_OFF; lia]).
        assert (PR06 : presP F (W18 F) m m6).
        { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [| exact PR56]. intros a H. left. left. exact H. }
        assert (BK6 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA5 ++ LBL2) a -> m6 (wa a) = m5 (wa a)).
        { intros a Ha Hb. destruct (NOTV a Hb) as [NX _]. exact (proj1 (RP56 a Ha (or_intror (or_intror Hb)) NX)). }
        assert (PIN6 : librep m6 d2 (pws c2) LA2 LBL2).
        { eapply LR_FRAME; [exact PIN5| | eapply arena_chain_blocks_of; exact CH2].
          intros a [Ha|[Ha|Ha]].
          - assert (Hb : in_block (ac_lb F ++ LA5 ++ LBL2) a).
            { destruct Ha as (b & Hb & Hr). exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr]. }
            exact (BK6 a (proj2 (NOTV a Hb)) Hb).
          - assert (Hb : in_block (ac_lb F ++ LA5 ++ LBL2) a).
            { destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb. exists b. split; [apply in_or_app; right; apply in_or_app; left; right; exact Hb| exact Hr]. }
            exact (BK6 a (proj2 (NOTV a Hb)) Hb).
          - unfold PLIB_W_LO, PLIB_W_HI in Ha.
            assert (NX : ~ vwin_al (ac_sp F + P_V_OFF) a) by (unfold vwin_al, P_V_OFF; clear - Ha SPL; lia).
            refine (proj1 (RP56 a ltac:(clear - Ha; lia) _ NX)). right. left. split; [clear - Ha; lia|].
            unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros X. clear - Ha X.
            repeat match type of X with _ \/ _ => destruct X as [X|X] end; lia. }
        destruct ok.
        2:{ (* ======== the arena refused: nothing changed; s0 := 0 ======== *)
          destruct CASE6 as (Edz & Ea0 & V6 & CH6 & SCR6 & HP6 & LR6). subst dz g0. cbn [fst snd].
          eapply (uih_s9 _ (ac_sp F) (wz 0) m6 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
          exists m6, c6, LA5, 0. split; [do 19 eexists; reflexivity|].
          split.
          { exists LA5, LBL2, errv6.
            split; [exact V6|]. split; [exact REL5|]. split; [exact WF5|]. split; [exact BAND6|]. split; [exact CH6|]. split; [exact SCR6|]. split; [exact HP6|].
            split; [exact (conj eq_refl (conj eq_refl LR6))|].
            split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
            split; [exact IB15|]. split; [exact IB25|]. split; [exact IB35|].
            split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|]. split; [exact MI6|]. split; [exact ST6| exact AUX6]. }
          split; [exact D6|]. split; [apply mf_refl; [lia| exact CUR6]|]. split; [exact PR06|]. split; [exact PIN6|].
          split; [exact HN6|]. split; [exact S1446|]. split; [exact BK6|].
          left. repeat split; reflexivity. }
        (* ======== granted: the zeroed (16 + em)-byte block (pb, Ab) heads the arena; s0 := Ab + 16 ======== *)
        destruct CASE6 as (pb & Ab & -> & -> & RBR6 & LIVE6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & ZB6). cbn [fst snd].
        eapply (uih_s9 _ (ac_sp F) (wz (Ab + 16)) m6 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
        exists m6, (zgrow_c c6 Ab (16 + emZ)), ((pb, Ab, 16 + emZ) :: LA5), (Ab + 16). split; [do 19 eexists; reflexivity|].
        split.
        { exists ((pb, Ab, 16 + emZ) :: LA5), LBL2, errv6.
          split; [exact V6|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact BAND6|]. split; [exact CH6|]. split; [exact SCR6|]. split; [exact HP6|].
          split. { split; [reflexivity|]. split; [reflexivity|]. change (pws (zgrow_c c6 Ab (16 + emZ))) with (pws c6).
                   eapply (LR_ARENA m6 (zgrant e6 pb (16 + emZ)) (pws c6) LA5 LBL2 e6 pb Ab (16 + emZ)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR6]. }
          split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
          split; [exact IB15|]. split; [exact IB25|]. split; [exact IB35|].
          split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|]. split; [exact MI6|]. split; [exact ST6| exact AUX6]. }
        split; [apply zgrant_dinvU; [exact D6| exact WF6| lia]|]. split; [apply zgrant_mf0O; exact CUR6|].
        split; [exact PR06|]. split; [exact PIN6|]. split; [exact HN6|]. split; [exact S1446|]. split; [exact BK6|].
        right. split; [reflexivity|]. split; [exact ENZ|]. exists pb, Ab.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR6| exact ZB6]. }
    (* ==== NEXT: the name buffer (from +0x23fc) ==== *)
    intros eokE dE stE msE JE.
        exact (ihdr_stagesU F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 ZB5 Y0R Y1R Y2R Y3R Y4R Y5R EMR EMN IB15 IB25 IB35 MF6 CUR6 NOTV eokE dE stE msE JE).
  Qed.

  (** the fixed statement U_A18_stmt (D17b/DU/Tr2/Seg/U_A18.v): arm_stmtPxB 18, by the budget lift of sites/du/ArmBud_r2 (   ) *)
  Theorem U_A18_proof : U_A18_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A18_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N U_A18_core) BK18 BKK18).
  Qed.
End ArmU18.
