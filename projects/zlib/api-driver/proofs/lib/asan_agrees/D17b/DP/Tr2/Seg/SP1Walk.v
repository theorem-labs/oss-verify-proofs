(*                      (api r2          PLAIN, pin            , lps         ): D17b/DP/Tr2/Seg/SP1Walk.v = the r2 machine
   walks of the frame loop (the 11-15 D17b/DP/Sp/P_tr_L.v tr_JN / tr_D / tr_LH and P_tr_U0.v tr_U0_entry,            Orig
   edition r0b) over the r2 frame: V at SPF+520, the r2 loop register file (Tr2/PSpFrame.plregs: s4 = SPF+712, s5 = 1,
   s6 = cfg, s7 = SPF+1096, s8 = statics, s9 = FNV basis, s10 = cfg_len), the r2 cut points (target_run+0x3b30 join,
   +0x39c loop head, +0x3c00 unreached, +0x400 dispatch). *)
(*                         (    's order,            size gate), edit of          's text md5                                  
   tr_D's proof only. Its 28-residue case split was ONE sentence of 7.6 s; now tr_D_tail_stmt + one lemma per residue
   (tr_D_r0 .. tr_D_r27: the 8 instructions from target_run+0x430 to the arm entry) + tr_D_tail + a short tr_D proof.
   Every statement of the old text, tr_D's included, is unchanged (byte-identical). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SP1Walk () := KReplay.lz_vm "##u+I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees7DslSpec7VmCells3vmc00I45stdpp9bitvector;definitions2bv00K!tX=N02!sD=8positive!sKI3!uh,4Init9Datatypes6option00C!vy:5!vi$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC!x~fVATC:!smT4D17b2DP5DPImg5psegs!z\f6vmc_wf00!uPf8mv_steps!srV3Lib3Mem7mem_inv!x+82eq00!we<6moduloC<!vz\3Tr23Seg7SP1Walk9inc!uH`5Frame5munchK!},;4list02!}M<4pro!zs0!sF81!t-B1!u9awmono!siZ4Exec3evt!sfZ6MState2MSC;!xJ`8PSp!uE$6plregsC!#7;?7Z_to_bv!tCk:P_OP_TABLE!syk;P_ARM_ENTRY!{~<4to_NK!#8CB2!wcZ8PropExec7seg_romC!}p78eq_ind_r!t4c6v_slli!x$A;bv_unsignedK!#<gC1!ssAD!xu&_obligation_!#8r<6shiftlK!#4m:!}=[7ZBridgeBinr64!uT+_lit!sxb6zr_litI4!uH&9micromega:ZM!s1';!u]%!t+$!#Aj-!#3q70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#<A>!sF$1!t@A=!t@0C!{<<4find!#Gy@3Sem5alu64K!sN@5Instr5aluop03!#HuH4zext!#6ub8alu!#6w$!soZStepFast;sf_evt_step!#?x_3mkR!#Gmc<PDSL_STATICS!wAHinstr09K!wAItree02!sSO1!#=?C1C!#RWX:fetch_word!{^B2!t0Z8is_ecallI!vhM!#PzBDecodeC:d!s-$_any!z@c8sf_congTK!u\Y>!#V?&resul!#H#\!#Ao+v_auipc!#?m@9bv_!#>2$!#HTZ!uw$!#>w'!#@d&add_r!tIA6!sM%!#3uIsext!uAEconca!#4Ec7b!vY%!}qN2!#EXfrli!#D0Ar!#LZ`A!#Cg-_wrap!#8gM7!#8<hrli!vvN8!toN1!#JB;trans!#Z=?3!uShaddi!|V_D!|V7!ypf!tf$!#>iC2w0!yua6w0!#JX]!u#+5v_mul!#_l<mul!#Kca9zr_!|^`!so':zr_mod_any!#Kd?1!wDE7mul_div!{WHmul!{W$!w0cm_mul!}ENB!xJfsub!xJ=sub!~PN!#V\dalu_!tBK!uy%:!uyf!~4f7!#3v%!~|gnd!#9n<4land!#]hAbv!#9BR:!#6mh!u/?=mod_pos_bound!#f=ntr_D_tail!s{n:op_mod28_P!#aOmDISPATCH".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_ARM_EXIT, P_LOOP_HEAD, P_UNREACHED,
  P_U0_BODY, P_TD_HEAD, P_VOP_HEAD, P_DISPATCH, P_OP_TABLE in *.

(** ** tr_JN: from the JOIN target_run+0x3b30 (x27 = 255): pc := frame_end; loop test on frame_end < prog_len *)
Lemma tr_JN : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_frame_end v)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_LOOP_HEAD) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_frame_end v)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_UNREACHED) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI K1 K2. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
  (* ld fe ; ld pl ; sd pc := fe ; sltu ; bgeu fe,pl -> unreached ; j head *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - try replace (mv_frame_end v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT). cbn [Z.b2z].
    zstep. br_f Br. clear Br. zstep.
    eapply K1; [exact LT| vat_close; exact V| exact MU| exact WM| exact MI].
  - try replace (mv_frame_end v <? mv_prog_len v) with false by (symmetry; apply Z.ltb_ge; exact GE). cbn [Z.b2z].
    zstep. br_t Br. clear Br.
    eapply K2; [exact GE| vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** ** tr_U0_entry: target_run+0x3c00: x19 := 16; nothing to walk (x10 = 0) -> teardown; else n := 0 and into the loop *)
Lemma tr_U0_entry : forall (Q : machine_state -> Prop) (SPF cfg cfgl flag : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  0 <= flag <= 1 ->
  (flag = 0 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) (Z_to_bv 64 255) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs))) ->
  (flag = 1 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) (Z_to_bv 64 255) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 flag) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FR K0 K1. unf.
  zstep. zstep. destruct (Z.eq_dec flag 0) as [E0|E1].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. zstep. replace flag with 1 by lia. apply K1. lia.
Qed.

(** the 28 residues *)
Lemma z28_cases : forall z, 0 <= z < 28 -> z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7 \/ z = 8 \/ z = 9 \/ z = 10 \/ z = 11 \/ z = 12 \/ z = 13 \/ z = 14 \/ z = 15 \/ z = 16 \/ z = 17 \/ z = 18 \/ z = 19 \/ z = 20 \/ z = 21 \/ z = 22 \/ z = 23 \/ z = 24 \/ z = 25 \/ z = 26 \/ z = 27.
Proof. intros z H. lia. Qed.

(** the op computation of the dispatch block (slli 56 / srli 58 / mul 37 / srli 8 / slli 5,2 / sub / add / zext.b = raw mod 28 for a byte) *)
Lemma op_mod28_P : forall raw, 0 <= raw < 256 ->
  Z.land ((raw + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 = raw mod 28.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land ((r + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 =? r mod 28) ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Definition inc_steps (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** ** the dispatch tail target_run+0x430 .. the arm entry, one lemma per residue k (            , RULING      the 11-15
    single 28-way case split of tr_D was one 7.6 s sentence). From target_run+0x430 with s3 = k and a2 = the op table:
    slli 2 ; add ; lw table[k] ; ld steps ; add ; addi ; sd steps ; jr (a0 a1 clobbered, a3 kept). *)
Definition tr_D_tail_stmt (k : Z) : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 : word),
     VAT psegs m' (SPF + 520) (inc_steps v) -> munch [(SPF + 600, SPF + 608)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 (mv_steps v + 1)) (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x430))) fc None m (seg_rom psegs)).

Local Ltac tail_tac kv :=
  unfold tr_D_tail_stmt;
  intros Q SPF cfg cfgl v m F fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 SP0 SPB V WF SB MI K; unf;
  pose proof (munch_refl [(SPF + 600, SPF + 608)] m) as MU; pose proof (wmono_refl psegs m) as WM;
  pose proof (wf_steps v WF) as R1; unfold zu64 in R1;
  vat_open V;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (P_ARM_ENTRY (Z.to_N kv)) in change (Z_to_bv 64 e) with (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N kv)));
  eapply K; [unfold inc_steps; vat_close; exact V| exact MU| exact WM| exact MI].

Lemma tr_D_r0 : tr_D_tail_stmt 0. Proof. tail_tac 0. Qed.
Lemma tr_D_r1 : tr_D_tail_stmt 1. Proof. tail_tac 1. Qed.
Lemma tr_D_r2 : tr_D_tail_stmt 2. Proof. tail_tac 2. Qed.
Lemma tr_D_r3 : tr_D_tail_stmt 3. Proof. tail_tac 3. Qed.
Lemma tr_D_r4 : tr_D_tail_stmt 4. Proof. tail_tac 4. Qed.
Lemma tr_D_r5 : tr_D_tail_stmt 5. Proof. tail_tac 5. Qed.
Lemma tr_D_r6 : tr_D_tail_stmt 6. Proof. tail_tac 6. Qed.
Lemma tr_D_r7 : tr_D_tail_stmt 7. Proof. tail_tac 7. Qed.
Lemma tr_D_r8 : tr_D_tail_stmt 8. Proof. tail_tac 8. Qed.
Lemma tr_D_r9 : tr_D_tail_stmt 9. Proof. tail_tac 9. Qed.
Lemma tr_D_r10 : tr_D_tail_stmt 10. Proof. tail_tac 10. Qed.
Lemma tr_D_r11 : tr_D_tail_stmt 11. Proof. tail_tac 11. Qed.
Lemma tr_D_r12 : tr_D_tail_stmt 12. Proof. tail_tac 12. Qed.
Lemma tr_D_r13 : tr_D_tail_stmt 13. Proof. tail_tac 13. Qed.
Lemma tr_D_r14 : tr_D_tail_stmt 14. Proof. tail_tac 14. Qed.
Lemma tr_D_r15 : tr_D_tail_stmt 15. Proof. tail_tac 15. Qed.
Lemma tr_D_r16 : tr_D_tail_stmt 16. Proof. tail_tac 16. Qed.
Lemma tr_D_r17 : tr_D_tail_stmt 17. Proof. tail_tac 17. Qed.
Lemma tr_D_r18 : tr_D_tail_stmt 18. Proof. tail_tac 18. Qed.
Lemma tr_D_r19 : tr_D_tail_stmt 19. Proof. tail_tac 19. Qed.
Lemma tr_D_r20 : tr_D_tail_stmt 20. Proof. tail_tac 20. Qed.
Lemma tr_D_r21 : tr_D_tail_stmt 21. Proof. tail_tac 21. Qed.
Lemma tr_D_r22 : tr_D_tail_stmt 22. Proof. tail_tac 22. Qed.
Lemma tr_D_r23 : tr_D_tail_stmt 23. Proof. tail_tac 23. Qed.
Lemma tr_D_r24 : tr_D_tail_stmt 24. Proof. tail_tac 24. Qed.
Lemma tr_D_r25 : tr_D_tail_stmt 25. Proof. tail_tac 25. Qed.
Lemma tr_D_r26 : tr_D_tail_stmt 26. Proof. tail_tac 26. Qed.
Lemma tr_D_r27 : tr_D_tail_stmt 27. Proof. tail_tac 27. Qed.

Lemma tr_D_tail : forall k, 0 <= k < 28 -> tr_D_tail_stmt k.
Proof.
  intros k Hk.
  destruct (z28_cases k Hk) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]; subst k;
    [exact tr_D_r0| exact tr_D_r1| exact tr_D_r2| exact tr_D_r3| exact tr_D_r4| exact tr_D_r5| exact tr_D_r6| exact tr_D_r7
    | exact tr_D_r8| exact tr_D_r9| exact tr_D_r10| exact tr_D_r11| exact tr_D_r12| exact tr_D_r13| exact tr_D_r14| exact tr_D_r15
    | exact tr_D_r16| exact tr_D_r17| exact tr_D_r18| exact tr_D_r19| exact tr_D_r20| exact tr_D_r21| exact tr_D_r22| exact tr_D_r23
    | exact tr_D_r24| exact tr_D_r25| exact tr_D_r26| exact tr_D_r27].
Qed.

(** ** tr_D: the dispatch target_run+0x400 -> P_ARM_ENTRY (raw mod 28) with s3 = raw mod 28 and steps++ (a0 a1 a2 a3 clobbered) *)
Lemma tr_D : forall (Q : machine_state -> Prop) (SPF cfg cfgl raw : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> 0 <= raw < 255 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
  (forall (k : Z) (m' : word -> option byte) (y10 y13 : word), 0 <= k < 28 -> raw mod 28 = k ->
     VAT psegs m' (SPF + 520) (inc_steps v) -> munch [(SPF + 600, SPF + 608)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 (mv_steps v + 1)) (Z_to_bv 64 P_OP_TABLE) y13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DISPATCH) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SP1Walk ()) [] "#%|-p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10p-0pB1000g0017S11Q!s%'g001Ug002^S12g003AS13g003_S14Q!s%1g004DS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004iS1=Q12Q13Q17O1O1O1!tU%S1>g005KQ!t:$67S1?!t1$!t%&@O1S1AQ1<O2!se'!t,$BO1S1CQ1<!s%_g006\S1Dg0078S1EQ!u^4!s%7?!s+'!s/+!tz&FO1S1G!uS%!s$=fLO2Q!tB%VS1HfMQ!tG3!t%+4Q!uv%IO1S1J!so22g0083!sc'!tQ&K!s6$:O1O2S1L!sJ%PS1M!t?%8kS1NfK!s=$9IS1Of!sV%?!s%7!sx&P!tA,S1QO1S1RO2!sh%eS1Sg00:lS1TfJQ1HfO!uB1?!ws$!se,UO2fKO4g00<3fLO1Q1OQ1Hg00=?S1VfMO1!sf$5O1O2Q!u5&>KS1WQ1TfMO2!zf$>!x,'MQ1DQ1Nf3O2Q1Of3!tJ-PO1S1XO1S1YO1S1Z!u$&?NS1[!{P%?hS1\fUQ1ZO2f4O3Q1SQ1Tf4Q1HfYQ1U!sV$@HS1]fUO1!u&$A]S1^g00B`S1_g00C@S1`!|I%O2S1ag00C`S1b!|_'HfZ!v,4!yI+!|A$c!v5%dO1S1e!s2%f!s,%gO2!sg6!sm+cO1S1h!vy,O1S1iO2!tu$D@S1jQ1aO1S1kO3fUf5O3g00D`S1lQ1TfVf6O3Q!vs%7!u^$EcS1mQ1Tf^g00FcS1ng00GdS1of]f\f[fUfTfSfRfQfPfOfNf7g00I3S1pQ1;Q1HQ1VfY!x'/O2Q!sB$g00IYO2f6fJfIfHfGfF!s?%f9!sI'Q1RO2S1qfDfCfBfAOJfW!sc+Jlg00L@f!y\%2fVg00L^S1rQ1<O1S1sf8g00M@S1tQ1TO1O7O3!#3]$!s+Ai203y13pB1120i213y10!s3$1i222m'!s2$2i231k!s1$3g00NHS1u!#3;$NfS1v!u?&QO2S1wg00OmS1xQ13Q!~f%yg00PWS1zQ1y!x4'!zK${O1S1|g00Q:S1}!sD$|O2O3S1~O2S20O2S21!{G$[Q1<f0!v'+QmS22fR!sU%2S23O3i241bpB0124Q1uQ11fQ!z9$[!sf$!v}$22f0!sY&Q!sY%51z!sY$5g00RMS24!sS0Q!t-+5O2Q1x!wi$wO2S26g00RgS27fQg00T9!t:&jg00U?S28O1g00UkS29Q!s3&VKQ11f1O2S2:g00ViS2;Q11!sB$WGS2<g00WkS2=!s;'XVS2>g00Y5S2?Q2?g00YUS2@g00Z5S2AQ!sQ&Q2>Q!sG$Q!sB%YS2B!sB:[=S2C!~R%[hS2D!u&$NO2S2Eg00\KS2Fg00]!#3b$5O2S2G!|U$]US2HO7S2IQ!t&9Q!s}$Q2Gg00^5S2JQ!t'&RO2O4Q2HO7O7S2KQ1rQ2?O1Q!u59Q!t/EQ2Jg00^\!s4$!t2%KO2Q1;O3S2L!t:+O8g00_?!sq,@O2S2Mg00_af0f2Q24g00`SS2Ng00a3S2OO2Q1[Q!s6%Sf0f!y;$OO3dg00b?!vI%f1O3O4S2Pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!z&$9!sr$!#7X&0!#7X$0!vJ%2S2Q!sB,!yD$RQ1Of1Q1LO2O2!}o+129f0fRf6O2i2:7__arith!t<$:O2O2O6!{`2Q26!{a+5O3e!sE620!sE421!s5%g00b^S2Sg00cFS2TQ!~E$d2S2U!}l$;Q1~O3S2VO3S2Wg00d]S2XQ1wQ1~!t[-2WQ25Q1<eO3g00efS2YQ1TfVg00g2fM!#3M%UO2S2ZfLfK!#6%3RO2S2[fE!#5x&f@f?f>f=!#6>&HfU!#9^3!s/+@O1S2\O1S2]!#8}/2^!w@%_!sl'!#7a&S2`!tF&TO2S2a!t4H7!sz%bO1S2c!t4/d!t4%e!#4s'h3O2S2f!tD-!#@|-!#;q1!s>5!#B]1?!sV:?!s}@!sG/!sM5?!s+-!sY/!#B^2!s$~!s$+2S2g!wT&SO2S2hQ1qf<f;f:f9OOfO!ve-!u6;!ul12\!t-/S2i!s,%j!s,%k!tG/lfNQ1sfPQ!#<J%Q1zQ1B!wy4!vG5!tO8!s++{!tM/mO!uf11S2n!s95oQ1}Q1BQ2oO2O3S2pg00iAS2qQ2T!td$AQ1E!uQ$S2r!sR$!s7%nO1O2O3!sI,1IO1S2s!sI-m!sI'~O4S2t!sK$6O1S2uQ1ng00imS2v!}|$!s+?g00jZ!#?y$2wg00kGS2xQ1<f9O2Q2wO4Q!s5%AO2S2y!s8/HO2S2z!sr'w!s<%Q2e!s^&!sN+LO2S2{!tH1!sT&f=!sS&S2|!sf'3O2!sz31q!sM+}!t#-MO2S2~!uO7!t,'?!s^'30!s8&FO2S31!u'4g!sO+2!t,+JO2S33!t#8Q2`!sW+!sU'CO2S35!tP3;!sN+6O4!u2$1s!wW=!s\'@!s\+7!s8&GO2S38!tU4f!sO+9!u-+KO2S3:!u-:_!xD1DO2S3;!tM3<!s|+<!w5,Q2ZO2S3=!u-?>!s_+>!s['[!x=52hO2S3?!y<1IO2S3@!u+:aO2S3A!t%&B!sX&BO2S3C!tQ3:!tQ+D!w7%O4!#3r5?Q!#37+S3EO2S3F!#3:1O7Q24Q1=Q1CO1S3G!t-$CQ2pO2S3H!#?d$3Gg00kiS3IQ1TQ2lO2Q3HO3dQ24!#@$$lkS3!y^$K!#@;'mKS3LQ2pO1Q3J!sR&1=Q1`g00nKS3M!#NR$3NO1S3OQ2xQ3NQ1bQ!s?$Q2tQ2uO4O2S3P!tR&Og00o7S3Q!s{&P!#A:$ohS3RQ!#V&%111S3SQ10Q1n!z==!s+$3DQ3C!y:%!wV,!}@+!#<?&VQ!#;f$!~K+S3TQ!}C+!xm'f0O2S3UQ!}m0NO2S3V!tB17Q38Q!}2$!zx+34Q3;Q!z@%S3W!|HE!#4K$S3XQ2zQ39O4S3YQ!#4#9!u?0^!u?-S3Z!tu&!y'$[Q2|!{i-!#:m$VO2O2S3\!u910Q3?Q3BO4Q!#3;43=!t'&]Q35Q!~i%S3^O4S3_O4fPQ3FfOQ1sfQ!z<,O2i2;1tpB012;Q2SQ2TQ2[Q2VO3Q23f0O5Q!#O:%129Q3FQ22g013AS3`Q13Q1JO1S3aQ1zQ3a!{`'!#?#7!s%/Q!#:`2!|3,bO1S3cQ1}Q3aQ3cO2O3S3dO2!t&'FO1S3eO1S3fO2S3gO2S3hQ!#Or2!}:0!#<]8?Q2b!tU=iO2S3jO3!#PH$S3k!u|%!x?+Q3gQ3E!x>$3k!|j$<Q3j!#T`+!sG$!#P%$3F!xg%S3lg013iS3mQ3EQ3g!#G$,3lQ3j!#H-+3h!s5%g015<!sj%g015aS3nQ1BQ1;g016LQ1B!w;$3Q!v/%oQ3dQ1pQ3oQ1NO2O5O3O3S3pg0174Q3FQ3d!tA/pQ3j!#HC$Q!#H>$W!{X6!|}7!uZ&22fSQ1|O2S3qO2S3rO2!}8'3VQ3WO4S3sQ1sQ!z;;!#Ae3!wn5!x--3!wt-S3t!wy5u!#A:%3u!yK%vg018<!#@i%3f!#@a+!sc$2O3!v-$S3wQ2u!#4^+!u%%!uy0!~=-!}m'!xZ$S3x!}n'3\Q3^O4!u^$!#EG5!#8Y$jO1S3yO1S3z!u-+2S3{!}J4Q24Q!#8X'3vO2S3|!#8X&Q!#8S$3FO2Q3|O3dQ!#8C&Q3LQ3v!#8>-!#7~4!uc$!#7~$}!#7~&Q3Q!s^&}!su$!#7t%Q!#7oJ6Q35!#7o%!#4@'!#5V3W!#7o4~Q!#7E'!#An&!yp,T!yp%40O2S41!yp,!#63$OO2S42!tU1!#76$2O4!wt-4Q!#6Y'S43O4S4!#8,B!#:2%S45Q3@!#8,$46Q!#D,2!uU7!#8,/47Q3UQ3>!#7{3W!~h$48!u217Q3AQ3]!#:6-!t`,\!sy&9!#:G,4:!z'$QQ3{fPQ1sfR!#7x-!#7s%!~@$!#7h/8hS4;Q3rQ1xQ1yQ!#_`/?Q1X!|W$4<O1S4=!|>$yQ4=!|\$4>O2S4?O2S4@Q!#6l2g019oS4AQ1\Q40!{a4!s%~!s%j:!uo%B!#3[2!s$~!s$&S4CO2!w'%2S4D!#9g&!#c1$Q1\Q3qQ1L!#lF%!#Z9,4Af0!s]&Q!s]+5Q!#c0-!wV%3qQ!t10E!#c9'3rO2S4Fg01:OS4GQ3qO1!#[f14AQ4F!t5+E!#[f2!sE&?!sE44@!s5&2Sg01;_S4HQ3rQ!#[\'4>O3S4IO3S4Jg01<KS4KQ3rQ4>!#:?,4JQ4E!#:?/X!{|&!}|5!}Z/47Q3x!}2'48Q4:O4S4L!|=9!#TaW!#:L34<!x@/M!xS5N!s95O!#:M%4O!|o%PQ2qQ4H!#:N%!#TT-!sd$!#TT+!sA0M!sA&4>O4S4Q!#:i/!#3i/!#6l64D!#6W+42Q!#5x$RQ1sQ4LO4S4SfQ!#B,5!#:\/4T!#4-3!#:\/4PO2S4U!#:\2{O2Q4U!#:\24P!#:\@!uV$O4O2S4V!#:\-!s^$4V!#:\W<Q3;!#:\%!#6y'!#8,3X!#:\34WQ!#9w'37Q!#KC2!ul$X!za1!#9H$2O4S4Y!#B3,4Q31!zl&S4Z!#KFC!#<Z%S4[Q33!#:?%\Q!#LW1!u88!#:?0]!|3$0!#:?3X!#3,$^!vD1XQ3=Q49!#<K-!t8+48!sy&_!#<\-`O4O4fRQ4TfQQ1sfS!#:?52SQ4HQ41Q4IO3Q4Df0O5!~I+!z<$!yu4!}fC!}l24!s>@!~;5I!}T'a!s,%!#EJ%S4!#f1-4dO!~+4e!s95f!~?'f!~?%gg01=TS4hg01>@S4i!#Eq5!sn$!~I,!sA0d!sA,3o!s8$cO1S4jQ1}Q3oQ4j!t5%kO4S4l!~g0!~2%!zK0!#6-0!yC0!#|~:!vX'!#i5-!s$02S4mO2S4n!#6{1O4!#3N5!#3Q$yO1S4o!sh/p!#3VAgO2S4q!#3V14TO2Q4q!#3V3g!#3VAl!#3V'r!#3V/gO1Q4r!#3VJ!~j2!vk/!#<r$22fU!#FN%sQ4CO2S4tQ4=O2S4uO2S4v!#7,'S4wQ4XQ4ZO4S4x!w|4!~G-4]Q3U!}w'4^Q!}#,p!}#AiQ3jQ3n!yZ$;Q4kO3O3S4yQ4mg01>l!t&$y!#3?'!#>j&jO2g01?J!x&&!|#,zO2!#RT/iQ!s9%g01?hS4{!t<$o!t6$g01A1S4|!sK+6!#Eq,BBS4}g01CIS4~Q3`!tn$!{P'1dO1S50!{P&50!{P$51O2S5!tL$!#UT250O2S53!#Tm'54!#Tm0NO2S55!s^+Q4}f0Q!sq$!s[,!#UG21N!sH$O2Q54!#BF%53!uq/!vH%55O2!sO&S56Q4|!s_+!#@f&56!t4$!#Ab'}Q55!tK,eQ4~g01CnO6!wu&4~!wu,51!wu$57Q4{!s?$o!s9%!t&+7Q53!#Aj/Y!yF'!ydC4n!yd2S58!yg9!#AjE!#7&=!s%+!#6D,S59!#3T2S5:!s95;!#6Q%5;!xp%<Q4hQ!#6G'1EQ1GO1S5=!#64+!sl$!#oH,N!sA-9!sA&51O4S5>!#Ar5!}D%!s2&!#=K0!~D%53O2S5?!#5G%!#=S$!vU&!#Ao4!#5?/5@!}]4!#5?/5<O2S5A!#5?2pO2Q5A!#5?25<!#5?@!uS$O4O2S5B!#5?-!s^$5B!#AoV2|Q3[!#Ao$!#>Q+!#?]3Y!#Ao35C!vq,3X!#6'8VQ1|O2!#K~+S5DO2S5E!#5}+5F!#BG%QO2S5G!w{1!#AP$2O4S5H!#Ft,4!#6/+!#BDD!#DB$S5IQ3:Q39!#GG$!sK2!ub5!#BA-!|_$7!#B>3Y!~x%J!u%15Q3\Q4_O4!#Vi54^!tZ&K!#DX+O4S5LO4fSQ5@fRQ1sfT!#8=5!~l$!#UW/E3Q4v!zt&MQ1!#Tv4F9S5NQ5D!#6A%OO2S5P!#QL14u!#QD25Nf0!#7=$2Q!sU+!#QD05NQ4u!sJ&S5Q!#Q<'4vO2S5RQ27Q4ug01FVS5SQ4tQ4=g01G_S5TQ4sQ4CQ1jQ28O1Q!$5S'1HiS5U!$1@%!$5L$!$2`;!$2]?EQ!$3a'4CO2S5VO!$2P$!s^A5VQ2FQ!$2},Q2MQ2P!$1s$!$1g$!$1^$Q1MQ1OQ1N!{9%1D!uE$LO2O2f0!$0k$S5WO3!uY3Q!uT4!u=CF!u='=!$5x'!tc=D!t`$=!tS,O4!$2@35NQ5R!xI+Q!#UX2!sE%!#;@%3!{d&!sM/5M!s5%g01IGS5X!y|%J1S5Y!zH&4S5Zg01J]!zX'!#:k+ZQ5Q!#:k/Z!|&05FQ!~Y+!~H25?!~H&S5[!#7<%!|=:!#:k<?!s/4!#:\-!#JZ32]O1S5!$+k%S5]!s,%^!#:c4_!s95`!#:v&`!#:v$ag01KcQ5Y!#UI5!sf$!#Ud8!t<$!sA,!#;N/\!sA%O4S5b!#U|;!#7C75P!#U|+5GQ!vo2!#;,2!vB1!$/d%5cO1S5dO1S5!#M?+2S5f!#4j3!#;J0aO2S5g!#;J15@O2Q5g!#;J3a!#;JAb!#;J'h!#;J/aO1Q5h!#V;W>Q31!#;J%!#7]'!#8f3Z!#;J4i!zw,45!#V;3RO2S5j!w_1!#9~$2!#9~-!{M&7!sy%k!#:rD!#=E$S5lQ2{!#:r%X!sK3!u25!#:r3X!#:r3ZO2S5mO2S5!#Au1[Q48Q5K!#rp$!t825J!t]&oQ38!#=-'S5pO4fTQ5ffSQ1sfU!#:u6XQ1;Q5YQ5EQ53O4Q5P!#;'+Q4;Q5P!#iW37O1S5q!#iJ%5q!|u%rO2S5sO2S5tQ!#;R2!#?t%5N!#?}+W!#?}1!#;j%u!#9'%v!s~$S5wO2S5x!#fH45O!#fH<!t`$2Q!s]+!#fH65O!tI%!sR%S5y!#<2'5PO2S5zQ4GQ5O!#fC65z!t0+y!#fC55zQ5s!sE45t!s5&!#ZE$5P!#f>+5rO3S5{O3S5|Q4KQ5PQ5r!#7`-|Q5y!#7`/[!zR6!{m2!z9/5uO2S5}!#4#,jQ!{I'!y8;!#fIf8!#7:+~!#7M360!s951!#7`%61!yi$62!#fD;!sd$!#7^9~!#KP&rO4S63!#7F<!vP75x!vE?!#7F2?Q!#7%/64!|v4!#7%/62O2S65!#7%2fO2Q65!#7%262!#7%@!uP$O4O2S66!#7%-!s^$66!#7%W0Q3!#b^$!#3i,!#4u3[!#7%367Q!#6a'4[!#7%3SO2S6!#wK0!#65%2O4S69!#;m,!#7+$X!s|%:!#7+D!#9#$S6;Q2~!#7+$!#L-1!u58!#7+245!#7+3[O2S6<O2S6!$;C05IQ4^Q5o!#L275n!t]&>Q2z!#9C%O4S6?O4fUQ6!yX$sfV!#f;;5}Q5{O3Q5x!#7%,1vQ5x!#7%3@O1S6@!#7%%6@!|>%AO2S6BO2S6!$h8$!#7%/22!#7+5X!#7+76D!#7+$6E!#7+$6F!t1%2S6G!#7115wQ!$Z_6!sU%Q!sU+!#7%022Q5w!sy+H!#6y+xO2S6IQ27Q5wQ5SQ5vQ5qQ5TQ5uQ4CQ!#IMp5q!#IMJ5q!#Jz,6J!#IP522Q6I!ul+H!$Tj56IQ6B!sE46C!s5&!$8:$5x!#8e+6AO3S6KO3S6LQ2XQ5xQ6A!tG-6LQ6H!#8e/\!|36!}Q2!{r/6FO2S6M!#U^+6NQ68Q!},'!zt;!#]GQ!s>-4aO1S6O!#8F4P!s95Q!#8Y&Q!{A%RQ!$MU-!#H[-!sd$!#8Y8!t:$2O3Q6AO4S6S!#8Y5!uj%!s2&!#480!vJ%6GO2!#4@%!v60!#8Y2!#8\$dO1S6TO!#8a,U!~S4!#8a0RO2S6V!#8a164O2Q6V!#8a3R!#8aAS!#8a'W!#8a/RO1Q6W!#8aW7Q2z!#6#%!$Nb4!#6R&\!#8a4X!vv,5I!sV0!#444Y!#446!#B~+S6YO2S6Z!zh-!{0&fTO2S6!{^1!#8Z%2O4S6]!#8]+!#]H$!#88$!#9ND!#w+%6^Q3V!#9N%j!sK3!uz5!#9N3[!#9N3\!#5J$_!ss05lQ5JQ6>!#Jc76!$Dv%6`Q3@!zH+S6aO4fVQ6UfUQ1sfW!#9K82TQ6MQ6KO3Q6G!#9K06M!#9K0K!#9C%1K!}$%bO2S6cO2S6dQ!#9C66Y!sQ$S6eO2S6f!#8f16F!#8f7!t'$2Q!sU+!#8f36F!sJ&S6g!#8f'6MO2S6hQ27Q6FQ5SQ6E!#8f%6D!#8f'!#7>;h!tD+g!#7>6hQ6c!sE46d!s5&!vb+!#7>+bO3S6iO3S6jQ2X!v~$b!#7>-jQ6g!#7>/]!z^1[Q!zp+!z_2!yh/!w$%6@O2S6kO2S6lO2!z}&S6m!#49%!xr:!#I3Tf!#6|0!$]k46!$]k&6!$]k$6p!#77/!#6t/n!#77;1!#}$&6bO4S6q!#Hj;!#3E76f!#Hj+6\Q!u|2!#772?Q!#7/0r!|74!#7/0pO2S6s!#7/2UO2Q6s!#7/3p!#7/Aq!#7/'t!#7//pO1Q6t!#7/WXQ3@!#3`%!#3&'!#433]!#7/4u!z,,5l!#Hj3UO2S6v!wB1!#5K$2!#5K-!z[5!#7l4Z!#7lB!#Cy$S6xO2S6yO2!#5v%S6z!$U?D!#9z$S6{Q42!#77$!#Jp1!v&8!#7725I!#773]!#3s$|!uy1;Q5nQ6`!#Jn76_!tZ&}Q33!#9H'S6~O4fWQ6rfVQ1sfX!#77<ZQ6iO3Q6f!#md/LOQ6fQ6lO2S70Q1!#md4MUS71!w2%Q6w!#6{$7!w#&1\Q6x!s1$O2S73O2S74!#Y'46e!#Y'771f0!#6h&y!vP&!se+5!se-k!se:Q1\Q7!%/$$f0!se3!#8/-7!tU'!u'+k!u'&O2S7!$}W+!u|%6Q4GQ6k!#Yz$!s>%fO2S77!s>$e!#Z:371Q77Q76!tP%5O3S78eQ78!#7{&70!s<$!$A?%N2S79!w9&3S7:g01N^!wI'!t$+7:Q75!#7t/^!z`6!|s2!zG/7!uQ$;!#4h,vQ!{W'!yI;!#jek!s;,!#~>'S7!$AU-7=O!#8827>!s95?!#8K%7?O2O3S7@g01OfS7AQ79!#855!si$!#8P8!t?$!#jt8!tg$!#jt$7B!#8h<!w1774!v~?!#8h2!#H|'cO1S7CO1S7D!ud+2S7E!}x4!#8x/7@O2S7F!#8x2rO2Q7F!#8x27@!#8x@!u`$O4O2S7G!#8x-!s^$7G!#8xV45Q33!#5I$!#4k+!#5t3^!#8x37HQ!#8X'6;!#8x3VO2S7I!wR1!#74$2!#74-!#8xF[!#8xA7J!#8x$7!#C>$!#7\$S7L!#I-D!#;h$S7MQ4X!#8u%!#Rt1!v#7!#8u3l!t?%N!#8x/!%#h$7O!uy1^Q6=Q6}!#J@76|!t]&PQ3:Q4[O4S7Q!t%%RO4fXQ7EfWQ1sfY!#8{879Q7;Q6yO3Q74!#8{/PRQ5m!{]$S7SQ!#8{2!#]}$!#8{'7J!%0O$!#6s&7K!#8x'TO2S7UO2S7V!$7F'7W!$6l1fZ!#6}%!t>%!$Ek$7YQ!sO773!sD%ZQ7W!#8I%7Z!{?%!s1$Q7ZO3eQ7YQ3mQ73fZ!#6j$!sg&!#[N&mO2Q!t6'[Q4|fZ!s5%!#7<'[!sn&!s5&S!s5&!$7J$!v8%3S7\g01QX!vH'!sd,\Q7Z!#7z/_!ye6!{u2!#7z/!vU$]!#3z+7IQ7LO4S7^Q1sQ!xK;!#7}B4!#7}85]!#774!#{=47!#{=&7!#{=$7aQ7A!$75+!%#+-7!#{;1!sA-!t:$!#7`52r!#7@&!#{60!ug%!s2&NQ!|'5!#7F%VO2!|3+!{i%!vA$!#7@2?Q!#700c!|,4!#700aO2S7d!#7017EO2Q7d!#703!#zqA7!#zq'7e!#70/aO1Q7e!#70W[Q3:!#70%!~{+!#4/3_!#704fQ!#6h'!vb+!#Ax-!#6T7\!#6TBg!~e122Q7g!#6g%h!~p+i!s,%j!#8K0WO2S7k!|-1!#6b$2!#6b-!#8K17h!#7f$!#6M%lO4S7m!#7iB!#:Y$S7nQ5G!#7i%v!sK3!v`5!#7i26;!tB%o!#7i/_!uS%p!sv06{Q3UQ7P!#Jr77O!t]&qQ2{Q5IO4S7r!z~&YQ7cfXQ1sfZ!#lA9iQ6<Q7]O3Q7V!#7f/R`Q7V!$H#0RQ!$Gw$1R!}v%sO2S7tO2S7!#6b$!#J+1SgS7vQ1\!#\i$7iO2S7w!xJ&RO2S7xO2S7y!#I{47U!#I<8v!%@-'Q!s]+!#I41v!sf&!t4+O2S7z!#I+'7VO2S7{Q4GQ7U!#Hl4vQ7{!t0+z!#Z%2!sE$g01TE!s4$t!x>&!sO/7u!s5&2Sg01TkS7|!vd$!$H^&7sO3S7}O3S7~g01UW!sD$o!s>$!#8K+~Q7z!#8K/`!{7'!zY-7oQ!y<5!{A0wO2S80O2!yO+!y,%S81!y09!#Z2K!s2+!#ID7!$}C,S82!#8T383!s954!#8g%84!yo$85Q4hQ7|!#81%1EQ1hO1!#8Q+!si$!#8l8!t?$2O3Q7sO4S86!#Hs;!#4o-!}k27y!}\'!#3j+7kQ7l!#Cc$!v]&!#8g2!#8j$C!uO-2S87!}34!#8l/85O2S88!#8l2cO2Q88!#8l285!#8l@!uc$O4O2S89!#8l-!s^$89!#8lV5IQ2{!v%%6!%7L3!#52'`!#8l38:Q!#7112wQ3U!sp%!#8zI]!#8zA8;!#8z38;!#8z$8<!#8z&8=O2S8>O2S8?!#8}0XO2S8!%7?0!#7v%2!#7v-!#8}18<O2S8AO2!#7d&8B!#IhD!#<N+39!#Bh$!sH2!vn5!#8z3^O!#[\2`!sG%!u6/M!sp3]Q8!$q}$8CO2Q7q!#K377p!w^&~!#;M%O4S8DO4fZQ87fYQ1sf[!#Is9|Q80Q7}O3Q7y!#93'1Q1\f\Q1ZO2S8E!s6$mQ1Tfa!z-9!yB8!u_/0!v$,!x3,8@Q!wA'!tz>!#8q%g01V`!ta$!#}1d!%VR'Z!#}1EOQ1N!%cV$!$GX&3!%S]'Q8EO2Q1OQ8EQ!%d=&1WGQ1\f]!sZ&faf`f_f^f\f[fZfYfXfWfV!%a1+Q8CQ8>Q8AfM!%Q]'GfF!%QN'!%QL'!%ew$SQ1Tf1Q1HfbQ1UO2Q1]f^O1O4Q1^Q1_Q1aQ!%dY-cQ!%cz&cQ!%cQ$Q1kO3f^f2O3Q!%c?$_f3O!%c?&4O2fBQ1\fc!xj&Ff5f4!zK&!~A8c!~AA!$$;%f6Q24Q11Q8FO2f3f2f1f0O:i2<3MI'!xP$<i2=2WM!s2$=i2>2MU!s2$>i2?2V!sJ%?!s+$!%XJ$2OUi2@3OPB!w]$@Q7xg01X!zu$1!y:42:!y5,<!y59!%\Ah!yq'EQ4BO1S8G!%]M,O8!y};!uH$9!sk$QQ1MQ!%ZI&!se$!%ZI2]fAO2!zJ&2O6OBi2A3sfE!s9$AOB!s-[!s@;!~Z&UQ1nQ1o!zw&!%YI/fEQ1w!%Y?2f<Q1q!%S[$f8OJfN!#E''Z2O2fMQ1sfO!~G/ei2B1K!v%$Bi2C2MI!s2$Ci2D2SB!s2$Di2E2WF!s2$Ei2F1V!s1$Fi2G2R!sI%Gi2H3SP!s3%Hi2I3SP0!s3$Ii2J3x3!yU%Ji2K3x3!s@%Ki2L3x29!s3$Li2M3x!wZ&Mi2N3x1!s@%Ni2O3x1!s@%Oi2P3x17!s3$Pi2Q3x16!s3$Qi2R3x15!s3$Ri2S3x14!s3$Si2T3x1!#5%$Ti2U3x1!#72$Ui2V3x1!tj%Vi2W2x!tB%Wi2X2x!tA%Xi2Y2x!t@%Yi2Z2x!t?%Zi2[2x!t>%[i2\2x!t=%\i2]2x!t<%]i2^2!%am%^i2_2fc!s2$_i2`1!vo%`i2a1m!s1$ai2b1v!s1$bi2c3raw!s3$ci2d4cfgl!s4$di2e3cfg!s3$ei2f3SP!sq%fi2g1Q!s1$go").
Qed.

(** ** tr_LH: the loop head target_run+0x39c: budget test, dsl_frame_hdr (a leaf: no stack), nbits := 0, budget++, dispatch on
    raw == 255. Entered with x10 = 1 and x27 = 255. *)
Definition l0_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Lemma l0_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> mv_budget v + 1 < 2^64 -> vmc_wf (l0_vmc v payload).
Proof.
  intros v payload WF LE B. pose proof (hdr_post_wf v payload WF LE) as W1. unfold l0_vmc.
  pose proof (wf_budget _ W1) as R. cbn in R. unfold zu64 in R.
  destruct W1; split; cbn in *; try assumption; unfold zu64, zu32 in *; lia.
Qed.

(** r2 footprint: dsl_frame_hdr's (V+16, V+40), budget (V+72), nbits (V+580) *)
Definition lh_fp (SPF : Z) : list (Z * Z) := [(SPF + 536, SPF + 560); (SPF + 592, SPF + 600); (SPF + 1100, SPF + 1104)].

Lemma tr_LH : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 ->
  VAT psegs m (SPF + 520) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 520) v payload ->
  mv_budget v <= mv_step_max v ->
  (* exit 1: budget exhausted -> dsl_unreached target_run+0x3c00 with x10 = 1 *)
  (mv_step_max v <= mv_budget v ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs))) ->
  (* exit 2: a VM frame (raw = 255) -> target_run+0x3c8 *)
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v -> hdr_raw (mv_prog_len v) payload (mv_pc v) = 255 ->
     VAT psegs m' (SPF + 520) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload ->
     munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_VOP_HEAD) fc None m' (seg_rom psegs))) ->
  (* exit 3: a library op (raw <> 255) -> the dispatch target_run+0x400 *)
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v -> hdr_raw (mv_prog_len v) payload (mv_pc v) <> 255 ->
     VAT psegs m' (SPF + 520) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload ->
     munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_DISPATCH) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE BUD K1 K2 K3. unf. unfold P_HDR_RA in *.
  pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (munch_refl (lh_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold lh_fp in MU.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  vat_open V.
  (* ld step_max ; ld budget ; bltu budget, step_max *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_budget v) (mv_step_max v)) as [BLT|BGE].
  2:{ br_f Br. clear Br. zstep. apply K1. lia. }
  br_t Br. clear Br.
  (* addi a0 = &V ; jal dsl_frame_hdr *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) v) by (vat_close; exact V) end. clear V.
  call (P_dsl_frame_hdr_spec (SPF + 520) v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. try clear PB. rename PC into V. rename POST into PB. rename MI0 into MI.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
  vat_open V. unfold hdr_post_vmc in V. vmcbn_in V.
  (* ld budget ; sw nbits := 0 ; addi ; sd budget ; bne raw,255 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (hdr_raw (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
  - br_f Br. clear Br. rewrite E255.
    eapply K2; [exact BLT| exact E255| unfold l0_vmc, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    eapply K3; [exact BLT| exact N255| unfold l0_vmc, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
Qed.
