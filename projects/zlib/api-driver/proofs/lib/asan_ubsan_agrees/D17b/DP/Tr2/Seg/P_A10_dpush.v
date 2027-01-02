(*                         ONE FILE for row P_A10's core: the machine head (         's P_A10_head.v         , with       's
   built Tr2/Sp twins imported,                ), the small lemmas (P_A10_lib.v) and the arm (P_A10_proof.v: dpush_tail10,
   dpush_O : arm_stmtPx 10), concatenated in that order. *)
(*           (               ),             the machine pieces of ARM 10 (OP_DEF_PUSH) INLINED in target_run on the r2 PLAIN
   pin (api r2         ,            , lps         ). PORT of the 11-15 text D17b/DP/Sp/P_dpushO_head.v (      ; plain source
   in w2 under the same path) by symbol plus offset: the same steps, with the r2 offsets, the r2 frame (Tr2/PSpFrame: hn @280,
   V @520, frame 1328) and the r2 register roles (statics in s8, s4 = SPF+712, s5 = 1, s6 = cfg, s10 = cfg_len).
   r2 arm 10 (               over the r2 listing, 187 instructions with the accounting tail):
     + 0xeb0  sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def                                   (dp_s0)
     + 0xec0  li s11,2 ; the three NULL tests (bnez + j the tail + 0x3acc) ; s0 := s ; stage_bytes(V, sc_in, 8192, 1) (dp_s1)
     + 0xef8  s1 := n_in ; the three inline payload bytes (+ 0xf04 .. + 0xf2c, + 0x2338 .. + 0x23b0) ; at + 0x235c
              mv s6,s10 (r2: cfg_len saved in s6) ; mv s10,s3 (the op index) ; the join + 0x23b4                 (dp_s2)
     + 0x23b4 the u16 ; cap := u16 mod 16385 in s3 ; the four cursor stores ; s4 := flushes[fl] ; jal deflate       (dp_s3)
     + 0x241c s2 := rc ; a0 := hn ; a1 := hn | 256 ; a3 := 16 ; a2 := sp + 728 ; the scan's loop head + 0x2430         (dp_s4)
     + 0x2430 THE K_DEF HANDLE SCAN AS INLINED IN ARM 10 (miss + 0x2444, hit + 0x269c, join + 0x26a0)  (hsetP_2430_loop, hsetP_2430)
     + 0x26a0 the note's arguments ; s5 := produced ; jal dsl_note                                                  (dp_s5)
     + 0x26dc dsl_report(V, "def_push", rc, sc_out, produced)                                                      (dp_s6)
     + 0x26f8 the inline note_counters ; jal dsl_note                                                              (dp_s7)
     + 0x2718 note_msg(V, s)                                                                                       (dp_s8)
     + 0x2724 keep(V, K_ZBUF, sc_out, produced)                                                                    (dp_s9)
     + 0x2738 the four cursors cleared ; s11 := table[rc + 5] (1 out of range) ; s5 := 1 ; s4 := sp + 712 ; + 0x2c24
              mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) (pk_cfg of the constant band) ; j the accounting tail + 0x3acc  (dp_s10)
   The image-free helpers of the 11-15 modules P_u16_u64 (obyte), P_tr_M (obyte_in/out, shl8_256, rdbyte) and H_hsetP
   (hset_updP, hset_vmcP, the slot lemmas, l.30-140) are RESTATED here word for word (module A10H) because those modules
   are not built for r2 (               their files reach the 11-15 vocabulary). No library representation is named.
                                 (            /    ):       's built r2 twins D17b/DP/Tr2/Sp/P_u16_u64 (obyte, obyte_range) and
   D17b/DP/Tr2/Sp/H_hsetP (hset_updP, hset_vmcP and the slot lemmas, the same texts) are imported instead of the restated
   copies; module A10H keeps only obyte_out / obyte_in / shl8_256 (11-15 P_tr_M l.258-272, no built r2 twin). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 H_hsetP.   (*       's r2 twins (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A10_dpush () := KReplay.lz_vm "##-qK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP3Tr23Seg;P_A10_dpush;allb_belowO!t/x:m16385_chkC!uQ13Nat;of_num_uint!v826Number4uint01!sC27Decimal!sD%:!sD@3!sD@;!sD@4!sD@!td-7!t|%s7BinNums1Z!sDB2!sD=8positive!sKI3!sKG1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the image-free helpers, restated (P_u16_u64 l.23-44, P_tr_M l.258-272, H_hsetP l.30-140) *)
(* ===================================================================== *)
Module A10H.
(** 11-15 P_tr_M l.258-272 (no built r2 twin; over P_u16_u64.obyte) *)
Lemma shl8_256 : forall b, Z.shiftl b 8 = 256 * b.
Proof. intros b. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia. Qed.

Lemma obyte_out : forall fe payload pc, fe <= pc -> obyte fe payload pc = (0, pc).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [lia| reflexivity]. Qed.
Lemma obyte_in : forall fe payload pc, pc < fe -> obyte fe payload pc = (zbyte_at payload pc, pc + 1).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [reflexivity| lia]. Qed.
End A10H.
Import A10H.

(** a byte read at [pc] (P_tr_M.rdbyte, restated) *)
Ltac rdbyteA10 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegs _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

(* ===================================================================== *)
(** ** the r2 pcs (symbol plus offset)                                     *)
(* ===================================================================== *)
Definition P_DP_ENTRY : Z := (addr! (AddrP.f_target_run + 0xeb0)).        (** = P_ARM_ENTRY 10 *)
Definition P_DP_RET_WD : Z := (addr! (AddrP.f_target_run + 0xec0)).       (** ra of the jal want_def *)
Definition P_DP_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xef8)).    (** ra of the jal stage_bytes *)
Definition P_DP_MERGE : Z := (addr! (AddrP.f_target_run + 0x23b4)).       (** after the three inline bytes *)
Definition P_DP_RET_DEFLATE : Z := (addr! (AddrP.f_target_run + 0x241c)). (** ra of the jal deflate *)
Definition P_HS_2430_LOOP : Z := (addr! (AddrP.f_target_run + 0x2430)).   (** the K_DEF handle scan's loop head *)
Definition P_HS_2430_JOIN : Z := (addr! (AddrP.f_target_run + 0x26a0)).   (** the scan's join *)
Definition P_DP_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x26dc)).    (** ra of the jal dsl_note (the push line) *)
Definition P_DP_RET_REPORT : Z := (addr! (AddrP.f_target_run + 0x26f8)).  (** ra of the jal dsl_report *)
Definition P_DP_RET_COUNT : Z := (addr! (AddrP.f_target_run + 0x2718)).   (** ra of the jal dsl_note (the counters line) *)
Definition P_DP_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x2724)).     (** ra of the jal note_msg *)
Definition P_DP_RET_KEEP : Z := (addr! (AddrP.f_target_run + 0x2738)).    (** ra of the jal keep *)
Definition P_DP_WANT_DEF : Z := AddrP.f_want_def.
Definition P_DP_STAGE : Z := AddrP.f_stage_bytes.
Definition P_DP_DEFLATE : Z := AddrP.f_deflate.
Definition P_DP_NOTE : Z := AddrP.f_dsl_note.
Definition P_DP_REPORT : Z := AddrP.f_dsl_report.
Definition P_DP_NOTE_MSG : Z := AddrP.f_note_msg.
Definition P_DP_KEEP : Z := AddrP.f_keep.
(** the three rodata strings the arm passes (the pc-relative pairs at target_run+0x26bc, +0x26e0, +0x2708), by their r2 AddrP names *)
Definition P_FMT_DEF_PUSH_A10 : Z := AddrP.a_target_run_55.   (** "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n" *)
Definition P_STR_DEF_PUSH_A10 : Z := AddrP.a_target_run_56.   (** "def_push" *)
Definition P_FMT_TIN_A10 : Z := AddrP.a_target_run_47.        (** "  tin=%lu tout=%lu adler=%08lx dtype=%d\n" *)

Lemma P_DP_ENTRY_arm : P_DP_ENTRY = P_ARM_ENTRY 10.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** small arithmetic (the 11-15 head's, word for word)                  *)
(* ===================================================================== *)
Definition dp3 (fe : Z) (payload : list byte) (pc : Z) : Z * Z * Z * Z :=
  let '(b0, p1) := obyte fe payload pc in
  let '(b1, p2) := obyte fe payload p1 in
  let '(b2, p3) := obyte fe payload p2 in (b0, b1, b2, p3).

Lemma dp3_range : forall fe payload pc, pc <= fe ->
  let '(b0, b1, b2, p3) := dp3 fe payload pc in
  0 <= b0 < 256 /\ 0 <= b1 < 256 /\ 0 <= b2 < 256 /\ pc <= p3 <= fe.
Proof.
  intros fe payload pc H. unfold dp3.
  pose proof (obyte_range fe payload pc H) as [R0 P0]. destruct (obyte fe payload pc) as [b0 p1]. cbn [fst snd] in R0, P0.
  pose proof (obyte_range fe payload p1 ltac:(lia)) as [R1 P1]. destruct (obyte fe payload p1) as [b1 p2]. cbn [fst snd] in R1, P1.
  pose proof (obyte_range fe payload p2 ltac:(lia)) as [R2 P2]. destruct (obyte fe payload p2) as [b2 p3]. cbn [fst snd] in R2, P2.
  lia.
Qed.

Lemma lor_lowO : forall a b n, 0 <= n -> 0 <= a < 2^n -> Z.lor (b * 2^n) a = b * 2^n + a.
Proof.
  intros a b n Hn Ha.
  assert (L : Z.land (b * 2^n) a = 0).
  { replace a with (Z.land (Z.ones n) a) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. reflexivity.
Qed.

Lemma lor_256O : forall b0 b1, 0 <= b0 < 256 -> 0 <= b1 < 256 -> Z.lor (256 * b1) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0 H1. replace (256 * b1) with (b1 * 2^8) by (cbn; lia). rewrite lor_lowO by (cbn; lia). cbn. lia.
Qed.

Fixpoint allb_belowO (f : Z -> bool) (n : nat) (z : Z) : bool :=
  match n with O => true | S n' => if f z then allb_belowO f n' (z + 1) else false end.

Lemma allb_belowO_ok : forall f n z u, allb_belowO f n z = true -> z <= u < z + Z.of_nat n -> f u = true.
Proof.
  intros f n. induction n as [|n IH]; intros z u H R.
  - lia.
  - cbn [allb_belowO] in H. destruct (f z) eqn:FZ; [| discriminate].
    destruct (Z.eq_dec u z) as [->|NE]; [exact FZ|]. apply (IH (z + 1) u H). lia.
Qed.

Lemma u16_casesO : forall f : Z -> bool, allb_belowO f (Z.to_nat 65536) 0 = true -> forall u, 0 <= u < 65536 -> f u = true.
Proof. intros f H u Hu. apply (allb_belowO_ok f (Z.to_nat 65536) 0 u H). rewrite Z2Nat.id by lia. lia. Qed.

Ltac mod16385O uu UR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 65535)] =>
    lazymatch e with context [uu] => idtac end;
    let Fb := (eval pattern uu in (Z.land e 65535)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E16" in
      pose proof (u16_casesO (fun x => Z.eqb (f x) (x mod 16385)) ltac:(vm_compute; reflexivity) uu UR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

Ltac mod7O bb BR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E7" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 7)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(**     size gate: the stepper's rendering of clang's "u % 16385" at target_run+0x23b8 .. +0x23e8 (read off the goal), proved
    equal to u mod 16385 on [0, 65536) by EIGHT separate checks of 8192 values each (one check of 65536 values in one sentence
    took 3.1 s plus a 3.6 s Qed) *)
Definition mod16385_mach (z : Z) : Z :=
  Z.land
    (Z.land
       (z +
        -
        Z.lor (Z.land ((Z.land ((Z.land (z ≪ 48) 18446744073709551615 * 4294770688) ≫ 64) 18446744073709551615 ≫ 30) ≪ 14) 18446744073709551615)
          (Z.land ((Z.land (z ≪ 48) 18446744073709551615 * 4294770688) ≫ 64) 18446744073709551615 ≫ 30))
       18446744073709551615)
    65535.
Definition m16385_chk (x : Z) : bool := Z.eqb (mod16385_mach x) (x mod 16385).
Lemma m16385_c0 : allb_belowO m16385_chk 8192 0 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##$8p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g0087O3Q11O3do").
Qed.
Lemma m16385_c1 : allb_belowO m16385_chk 8192 8192 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##%,p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g008Ug0093S12Q!s%Fg009X!sh/!s$43Q11O3do").
Qed.
Lemma m16385_c2 : allb_belowO m16385_chk 8192 16384 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##%2p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g008Ug0093S12Q!s%Ig009X!sk/!s$63Q11O3do").
Qed.
Lemma m16385_c3 : allb_belowO m16385_chk 8192 24576 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##%4p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g008Ug0093S12Q!s%Fg00:=g009X!sm/!s$63Q11O3do").
Qed.
Lemma m16385_c4 : allb_belowO m16385_chk 8192 32768 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385_c5 : allb_belowO m16385_chk 8192 40960 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##%9p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g008Ug0093S12Q!s%Fg00:=!s-%9X!sp/!s$83Q11O3do").
Qed.
Lemma m16385_c6 : allb_belowO m16385_chk 8192 49152 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##%9p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g008Ug0093S12Q!s%Ig00:=g009X!sp/!s$83Q11O3do").
Qed.
Lemma m16385_c7 : allb_belowO m16385_chk 8192 57344 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A10_dpush ()) [] "##%<p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Eg004eg005Dg005ag006?g006]g007;g007YO1!s$,g008Ug0093S12Q!s%Fg00:=S13Q13g009X!ss/!s$83Q11O3do").
Qed.

Lemma mod16385_mach_ok : forall z, 0 <= z < 65536 -> mod16385_mach z = z mod 16385.
Proof.
  intros z R. apply Z.eqb_eq. change (m16385_chk z = true).
  assert (C : (0 <= z < 8192) \/ (8192 <= z < 16384) \/ (16384 <= z < 24576) \/ (24576 <= z < 32768)
              \/ (32768 <= z < 40960) \/ (40960 <= z < 49152) \/ (49152 <= z < 57344) \/ (57344 <= z < 65536)) by lia.
  destruct C as [C|[C|[C|[C|[C|[C|[C|C]]]]]]];
    [ apply (allb_belowO_ok _ 8192 0 z m16385_c0)
    | apply (allb_belowO_ok _ 8192 8192 z m16385_c1)
    | apply (allb_belowO_ok _ 8192 16384 z m16385_c2)
    | apply (allb_belowO_ok _ 8192 24576 z m16385_c3)
    | apply (allb_belowO_ok _ 8192 32768 z m16385_c4)
    | apply (allb_belowO_ok _ 8192 40960 z m16385_c5)
    | apply (allb_belowO_ok _ 8192 49152 z m16385_c6)
    | apply (allb_belowO_ok _ 8192 57344 z m16385_c7) ];
    change (Z.of_nat 8192) with 8192; lia.
Qed.

(** the same, with the left side written out, for [rewrite] in dp_s3 *)
Lemma mod16385_ok : forall z, 0 <= z < 65536 ->
  Z.land
    (Z.land
       (z +
        -
        Z.lor (Z.land ((Z.land ((Z.land (z ≪ 48) 18446744073709551615 * 4294770688) ≫ 64) 18446744073709551615 ≫ 30) ≪ 14) 18446744073709551615)
          (Z.land ((Z.land (z ≪ 48) 18446744073709551615 * 4294770688) ≫ 64) 18446744073709551615 ≫ 30))
       18446744073709551615)
    65535 = z mod 16385.
Proof. exact mod16385_mach_ok. Qed.

Lemma swrap32_modO : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma zx32_smallO : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma produced_eqO : forall cap ao, 0 <= ao <= cap -> cap < 2^32 ->
  Z.land (Z.land (bv_swrap 32 (cap - bv_unsigned (sx32 (Z_to_bv 64 ao)))) 18446744073709551615) 4294967295 = cap - ao.
Proof.
  intros cap ao H1 H2.
  set (u := bv_unsigned (sx32 (Z_to_bv 64 ao))).
  assert (U : u mod 2^32 = ao).
  { subst u. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
    rewrite unsigned_lit by lia. rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
    rewrite swrap32_modO. apply Z.mod_small. lia. }
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
  rewrite swrap32_modO. rewrite Zminus_mod, U. rewrite (Z.mod_small cap) by lia. apply Z.mod_small. lia.
Qed.

(** op_def_push's result: DSL_OK (0) when rc is Z_OK (0) or Z_STREAM_END (1), else DSL_LIBERR (1) *)
Definition push_resO (rcz : Z) : Z := if ((rcz =? 0) || (rcz =? 1))%bool then 0 else 1.

Lemma exit_hiO : forall r, -2^31 <= r < 2^31 -> (r < -5 \/ 1 < r) ->
  bv_ltu (Z_to_bv 64 6) (Z_to_bv 64 (bv_swrap 32 (Z.land r 18446744073709551615 + 5))) = true.
Proof.
  intros r R H. unfold bv_ltu. apply Z.ltb_lt. rewrite !Z_to_bv_unsigned.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  change (2 ^ Z.of_N 64) with (2^64).
  Z.div_mod_to_equations. lia.
Qed.

Ltac br_concreteO :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    let b := eval vm_compute in c in change c with b; cbv iota
  end.

(** name the memory facts of the current goal's memory (the 11-15 lazymatch blocks, one tactic) *)
Ltac nameMI m MI1 MU1 WM1 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

(* ===================================================================== *)
(** ** dp_s0: + 0xeb0: hn := 0 (the word at SP + 280) ; want_def(V, &hn)   *)
(* ===================================================================== *)
Lemma dp_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall m', munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold P_DP_ENTRY, P_DP_WANT_DEF, P_DP_RET_WD in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 280) _ |- _ => rename H into FR1 end | idtac "noFR"]
  end.
  nameMI m MI1 MU1 WM1.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(* ===================================================================== *)
(** ** dp_s1: + 0xec0: back from want_def (a0 = the stream word): s11 := 2 ; the three NULL tests ; stage_bytes(V, sc_in, 8192, K_RAW) *)
(* ===================================================================== *)
Lemma dp_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 -> sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 -> sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 -> sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_STAGE) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR SIR SOR MI SI SO KS0 KS1 KS2 KC.
  unfold P_DP_RET_WD, P_DP_RET_STAGE, P_DP_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* li s11,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j the tail *) zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a1,8(s8) ; bnez a1 *)
    zstep. zstep.
    destruct (Z.eq_dec sin 0) as [IZ|INZ].
    + subst sin. br_f B1. try clear B1. (* j the tail *) zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* mv s0,a0 ; ld a0,16(s8) ; bnez a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [OZ|ONZ].
      * subst sout. br_f B2. try clear B2. (* j the tail *) zstep. exact (KS2 PNZ INZ eq_refl).
      * br_t B2. try clear B2.
        (* add a0,sp,520 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. exact (KC PNZ INZ ONZ).
Qed.

(* ===================================================================== *)
(** ** dp_s2: + 0xef8: back from stage_bytes (a0 = n_in): s1 := n_in ; the three inline payload bytes ; s6 := s10 ; s10 := s3 ; the join *)
(* ===================================================================== *)
Lemma dp_s2 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SP ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> 0 <= n < 2^64 ->
  (forall (m' : word -> option byte) (y12 y14 : word),
     let '(b0, b1, b2, p3) := dp3 (mv_frame_end v) payload (mv_pc v) in
     VAT psegs m' (SP + 520) (set_pc v p3) -> munch [(SP + 536, SP + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 b0) (Z_to_bv 64 (b2 mod 7)) y12 (Z_to_bv 64 (256 * b1)) y14 x15 x16 x17
                      x18 x19 x20 x21 x26 x23 x24 x25 x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_MERGE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL NR K. unfold P_DP_RET_STAGE, P_DP_MERGE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 536, SP + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold dp3 in K.
  vat_open V.
  (* ld a2,536(sp) ; ld a1,552(sp) ; mv s1,a0 ; bltu a2,a1 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [L0|G0].
  2:{ (* A: nothing left: j + 0x2338 ; li a0,0 ; bltu (no) ; j + 0xf28 ; li a3,0 ; j + 0x235c ; mv s6,s10 ; mv s10,s3 ;
         bgeu (taken) ; li a1,0 *)
      br_f Br. clear Br. zstep. zstep. zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v)) in K by lia. rewrite ?Z.mul_0_r, ?Zmod_0_l in K.
      eapply K; [| exact MU| exact WM| exact MI]. replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  (* the low byte of the u16: ld a0,520(sp) ; add ; add a2,a2,1 ; sd a2,536(sp) ; lbu a0 *)
  br_t Br. clear Br. zstep. zstep. zstep. zstep. rdbyteA10 payload (mv_prog v) (mv_pc v) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v)) in K by lia.
  (* bgeu pc+1,fe -> + 0xf28 *)
  zstep. destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [L1|G1].
  2:{ (* B1: no high byte: + 0xf28 li a3,0 ; j + 0x235c ; mv s6,s10 ; mv s10,s3 ; bgeu (taken) ; li a1,0 *)
      br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. rewrite ?Z.mul_0_r, ?Zmod_0_l in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  (* the high byte: j + 0x2344 ; ld a3,520(sp) ; add ; add a2,a2,1 ; sd a2,536(sp) ; lbu a3 ; sll a3,a3,8 *)
  br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. rdbyteA10 payload (mv_prog v) (mv_pc v + 1) PB. zstep. rewrite shl8_256.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
  (* + 0x235c: mv s6,s10 ; mv s10,s3 ; bgeu pc+2,fe -> + 0x23b0 *)
  zstep. zstep. zstep. destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [L2|G2].
  2:{ (* B2a: no choice byte: + 0x23b0 li a1,0 *)
      br_t Br. clear Br. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 2)) in K by lia. rewrite ?Zmod_0_l in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  (* the choice byte: ld a1,520(sp) ; add a4,a2,1 ; sd a4,536(sp) ; add a1,a1,a2 ; lbu a1 *)
  br_f Br. clear Br. zstep. zstep. zstep. zstep. rdbyteA10 payload (mv_prog v) (mv_pc v + 2) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 2)) in K by lia. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in * by lia.
  (* b mod 7 by clang's reciprocal: li a2,37 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 2 ; sll 3 ; add ; subw ; zext.b ; j the join *)
  do 13 zstep.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
  set (bb := zbyte_at payload (mv_pc v + 2)) in *.
  mod7O bb BR2.
  eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(* ===================================================================== *)
(** ** dp_s3: + 0x23b4: the u16 ; cap = u16 mod 16385 ; the four cursors ; flush = flushes[fl] ; deflate(s, flush) *)
(* ===================================================================== *)
Lemma dp_s3 : forall (Q : machine_state -> Prop) (SP pv n b0 b1 fl sin sout : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> 0 <= fl < 7 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> mem_inv psegs m ->
  (pv + 40 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= pv) ->
  0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= n < 2^64 ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y12 y13 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 ((b0 + 256 * b1) mod 16385))] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_DEFLATE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 fl) y12 y13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 ((b0 + 256 * b1) mod 16385)) (Z_to_bv 64 fl) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_DEFLATE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 b0) (Z_to_bv 64 fl) x12 (Z_to_bv 64 (256 * b1)) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_MERGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 PB FLR B0R B1R MI PST SIR SOR NR SI SO C0 C8' C24 C32 K.
  unfold P_DP_MERGE, P_DP_RET_DEFLATE, P_DP_DEFLATE, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* or a0,a3,a0 *)
  zstep. rewrite (lor_256O b0 b1) by lia.
  set (uu := b0 + 256 * b1) in *. assert (UR : 0 <= uu < 65536) by (subst uu; lia). clearbody uu.
  (* lui a2 ; sll a3,a0,48 ; sll a2,a2,4 ; mulhu ; srl 30 ; sll a3,a2,14 ; or a2 ; lui a3 ; sub a0 ; ld a2,8(s8) ; sll a1,a1,2 ;
     addw a3,a3,-1 ; and s3,a0,a3 *)
  do 13 zstep.
  rewrite (mod16385_ok uu UR).
  (* sd a2,0(s0) ; sw s1,8(s0) ; ld a0,16(s8) ; auipc a2 ; add a2 = flushes ; sw s3,32(s0) ; sd a0,24(s0) ; add a1,a2,a1 *)
  do 8 zstep.
  (* lw s4,0(a1) : flushes[fl] (rodata) ; mv a0,s0 ; mv a1,s4 ; jal deflate *)
  assert (FLC : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
  destruct FLC as [->|[->|[->|[->|[->|[->| ->]]]]]]; zstep; zstep; zstep; zstep;
  (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegs mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
   end);
  (eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32]).
Qed.

(* ===================================================================== *)
(** ** dp_s4: + 0x241c: back from deflate (a0 = rc): s2 := rc ; the scan's registers (hn | DEF_USED, 16 slots, the first n word) *)
(* ===================================================================== *)
Lemma dp_s4 : forall (Q : machine_state -> Prop) (SP hn : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= hn < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hn)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hn) (Z_to_bv 64 (Z.lor hn 256)) (Z_to_bv 64 (SP + 728)) (Z_to_bv 64 16) x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_HS_2430_LOOP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_DEFLATE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR MI HC K. unfold P_DP_RET_DEFLATE, P_HS_2430_LOOP in *.
  (* mv s2,a0 ; ld a0,280(sp) ; or a1,a0,256 ; li a3,16 ; add a2,sp,728 *)
  do 5 zstep.
  exact K.
Qed.

(* ===================================================================== *)
(** ** THE K_DEF HANDLE SCAN AS INLINED IN ARM 10 (the 11-15 hsetP_24d4 at its r2 pcs)                       *)
(* ===================================================================== *)
Section Site_2430.
  (** + 0x2430 lw a4,-16(a2) ; li a5,3 ; bne a4,a5,+0x2444 ; ld a4,-8(a2) ; beq a4,s0,+0x269c ;
      + 0x2444 add a3,a3,-1 ; add a2,a2,24 ; bnez a3,+0x2430 ; j +0x26a0
      + 0x269c sd a1,0(a2) ; (falls into) + 0x26a0 = JOIN.
      PTR = a2, NVAL = a1, CNT = a3, T = a4, KREG = a5 (li 3 every round), OLD = s0. *)
  Lemma hsetP_2430_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
    mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y12 y13 y14 y15 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 (Z_to_bv 64 n) y12 y13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_HS_2430_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HS_2430_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold P_HS_2430_LOOP, P_HS_2430_JOIN in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegs m) as WM.
    destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    (* the shared continuation at + 0x2444: slot j missed *)
    assert (NEXT : forall x14' x15' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 (16 - Z.of_nat j)) x14' x15' x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2444))) fc None m (seg_rom psegs))).
    { intros x14' x15' MISS.
      pose proof (hset_updP_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      (* add a3,a3,-1 ; add a2,a2,24 ; bnez a3 *)
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9. (* j + 0x26a0 *) zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
    (* lw a4,-16(a2) ; li a5,3 ; bne a4,a5 *)
    zstep. rewrite (sx32_small kj) by lia.
    zstep. zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
    (* ld a4,-8(a2) ; beq a4,s0 *)
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_f K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_t K2. try clear K2. subst kj pj.
    (* + 0x269c: sd a1,0(a2): the rest of V kept boxed so the store's step transports only slot j *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hit m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

  (** THE K_DEF COPY OF ARM 10 at + 0x2430, from its loop head with j = 0 *)
  Lemma hsetP_2430 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y12 y13 y14 y15 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 (Z_to_bv 64 n) y12 y13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_HS_2430_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HS_2430_LOOP) fc None m (seg_rom psegs)).
  Proof.
    intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
    destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
    apply (hsetP_2430_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
  Qed.
End Site_2430.

(* ===================================================================== *)
(** ** dp_s5: + 0x26a0: the scan's JOIN: the note's arguments ; s5 := produced ; dsl_note *)
(* ===================================================================== *)
Lemma dp_s5 : forall (Q : machine_state -> Prop) (SP nin cap pv hn rcz ai ao flush : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegs m ->
  0 < pv -> pv + 40 <= 2^64 -> 0 <= ao <= cap -> cap < 2^32 -> 0 <= ai < 2^32 -> 0 <= nin < 2^64 ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 ao)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 nin) (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_DEF_PUSH_A10)
                   (Z_to_bv 64 (DslZlib.WB_OF hn)) (Z_to_bv 64 flush) (Z_to_bv 64 nin) (Z_to_bv 64 cap) (Z_to_bv 64 rcz) (Z_to_bv 64 ai)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 cap) (Z_to_bv 64 flush) (Z_to_bv 64 (cap - ao)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 nin) (Z_to_bv 64 hn) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) (Z_to_bv 64 cap) (Z_to_bv 64 flush) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_HS_2430_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HR RCR MI P0 PB AOR CPR AIR NIR AIC AOC K.
  unfold P_HS_2430_JOIN, P_DP_RET_NOTE, P_DP_NOTE, P_FMT_DEF_PUSH_A10 in *.
  (* lw a1,32(s0) ; lwu a7,8(s0) ; zext.b a0,a0 ; subw a1,s3,a1 ; sll a1,a1,32 ; srl s5,a1,32 ; add a2,a0,-64 ; auipc a0 ;
     add a1 = the format ; add a0,sp,520 ; mv a3,s4 ; mv a4,s1 ; mv a5,s3 ; mv a6,s2 ; jal dsl_note *)
  do 15 zstep.
  rewrite (zx32_smallO ai AIR), (produced_eqO cap ao AOR CPR).
  apply K.
Qed.

(* ===================================================================== *)
(** ** dp_s6: + 0x26dc: back from the note: dsl_report(V, "def_push", rc, sc_out, produced) *)
(* ===================================================================== *)
Lemma dp_s6 : forall (Q : machine_state -> Prop) (SP rcz sout pr : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_STR_DEF_PUSH_A10)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 sout) (Z_to_bv 64 pr) x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 (Z_to_bv 64 pr) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_REPORT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 (Z_to_bv 64 pr) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SOR MI SO K. unfold P_DP_RET_NOTE, P_DP_RET_REPORT, P_DP_REPORT, P_STR_DEF_PUSH_A10, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a3,16(s8) ; auipc a0 ; add a1 = "def_push" ; add a0,sp,520 ; mv a2,s2 ; mv a4,s5 ; jal dsl_report *)
  do 7 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** dp_s7: + 0x26f8: back from the report: the inline note_counters ; dsl_note *)
(* ===================================================================== *)
Lemma dp_s7 : forall (Q : machine_state -> Prop) (SP pv tin tout dt ad : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= ad < 2^64 -> -2^31 <= dt < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 tin)] -> rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 tout)] ->
  rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 dt)] -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 ad)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_COUNT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_TIN_A10)
                   (Z_to_bv 64 tin) (Z_to_bv 64 tout) (Z_to_bv 64 ad) (Z_to_bv 64 dt) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros TIR TOR ADR DTR MI CTI CTO CDT CAD K. unfold P_DP_RET_REPORT, P_DP_RET_COUNT, P_DP_NOTE, P_FMT_TIN_A10 in *.
  (* ld a2,16(s0) ; ld a3,40(s0) ; lw a5,88(s0) ; ld a4,96(s0) ; auipc a0 ; add a1 = the format ; add a0,sp,520 ; jal dsl_note *)
  do 8 zstep.
  rewrite (sx32_small dt) by lia.
  exact K.
Qed.

(* ===================================================================== *)
(** ** dp_s8: + 0x2718: note_msg(V, s)                                      *)
(* ===================================================================== *)
Lemma dp_s8 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_NOTE_MSG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_COUNT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_DP_RET_COUNT, P_DP_RET_MSG, P_DP_NOTE_MSG in *.
  (* add a0,sp,520 ; mv a1,s0 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** dp_s9: + 0x2724: keep(V, K_ZBUF, sc_out, produced)                   *)
(* ===================================================================== *)
Lemma dp_s9 : forall (Q : machine_state -> Prop) (SP sout pr : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) (Z_to_bv 64 pr) x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 pr) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_KEEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 pr) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SOR MI SO K. unfold P_DP_RET_MSG, P_DP_RET_KEEP, P_DP_KEEP, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; add a0,sp,520 ; li a1,2 ; mv a3,s5 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** dp_s10: + 0x2738: back from keep: the four cursors cleared ; s11 := the status table on rc + 5 ; s5 := 1 ;
       s4 := sp + 712 ; + 0x2c24: s3 := s10 (the op index) ; s10 := s6 (cfg_len) ; s6 := 208(sp) (pk_cfg) ; the tail *)
(* ===================================================================== *)
Lemma dp_s10 : forall (Q : machine_state -> Prop) (SP rcz pv : Z) (k : pconst) (af rp : Z) (w0 w8 w24 w32 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < pv -> pv + 40 <= SP -> -2^31 <= rcz < 2^31 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y10 y18 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      y18 x26 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) x23 x24 x25 x22 (Z_to_bv 64 (push_resO rcz)) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB P0 PLO RCR MI ST C0 C8' C24 C32 K. unfold P_DP_RET_KEEP, P_ACCT in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STP].
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addw s2,s2,5 ; li a0,6 ; sd zero,0(s0) ; sw zero,8(s0) ; sd zero,24(s0) ; sw zero,32(s0) ; bltu a0,s2 *)
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegs mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  assert (CS : rcz = -5 \/ rcz = -4 \/ rcz = -3 \/ rcz = -2 \/ rcz = -1 \/ rcz = 0 \/ rcz = 1 \/ (rcz < -5 \/ 1 < rcz)) by lia.
  destruct CS as [->|[->|[->|[->|[->|[->|[->|HI]]]]]]];
    [ .. | (* rc + 5 outside the table: + 0x276c: li s11,1 ; li s5,1 ; add s4,sp,712 ; j + 0x2c24 ; mv s3,s10 ; mv s10,s6 ;
              ld s6,208(sp) ; j the tail *)
           rewrite (exit_hiO rcz RCR HI); cbv iota; do 8 zstep;
           assert (PR1 : push_resO rcz = 1)
             by (unfold push_resO; replace (rcz =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                 replace (rcz =? 1) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity);
           rewrite PR1 in K;
           eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32] ].
  (* rc in -5 .. 1: sll s2,s2,2 ; auipc a0 ; add a0 = the table ; add a0,a0,s2 ; lw s11 = table[rc + 5] (rodata) ; j + 0x2770 ;
     li s5,1 ; add s4,sp,712 ; j + 0x2c24 ; mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j the tail *)
  all: br_concreteO; do 13 zstep; eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32].
Qed.

(*                        (api r2          PLAIN, pin            , lps         ): the small pure / frame lemmas of the arm-10 top
   (            restated under their 11-15 names where a built r2 twin is missing, the 11-15 source named on each). No library
   representation is named here; nothing about librep / hp but the shapes of their laws in lemma premises. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateGz GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 H_hsetP P_aflag PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 note_siteG_r2 note_msg_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen10 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** monad helpers (11-15 P_arm_lib.v l.76, PA_fr_lib.v l.105-117, P_infO_lib.v l.125-136; as          's P_A17_proof.v) *)
(* ===================================================================== *)
Lemma implMD_bind_cps10 : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implM_prefix10 : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
Lemma implMD_modify_bind10 : forall {B} (f : DS -> DS) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k tt (f d)) st Q ms -> implM psegs (bindD (DslPrimD.modify f) k d) st Q ms.
Proof.
  intros B f k d st Q ms H0. unfold DslPrimD.modify.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
  - apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
(** 11-15 PA_lib.v l.52 (implMD_run_bind) *)
Lemma implMD_run_bind10 : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.
(** 11-15 P_dpushO.v l.219 ([hd_get] reads the driver's header table: no machine step) *)
Lemma implMD_hd_get10O : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
Lemma rw_cells_nil10 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(* ===================================================================== *)
(** ** cells (11-15 P_dpushO.v l.229-238, P_infO_lib.v l.55-111; as          )  *)
(* ===================================================================== *)
Lemma rw_cat10 : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.
Lemma rw_band10 : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.
Lemma rw_cells_C8_eq10 : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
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
Lemma rw_cells_C8_lit_eq10 : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y R1 R2 X Y. pose proof (rw_cells_C8_eq10 _ _ _ _ R1 R2) as E. apply (f_equal bv_unsigned) in E.
  rewrite !unsigned_lit in E by lia. exact E.
Qed.
Lemma mod64_mod32O : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li10 := split; [lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32O].
Ltac llu10 := split; [lia| apply unsigned_lit; lia].

(** the line band [SPF+280, SPF+520) as one CB 240 cell again, from the hn word and the rest (         's line_band_of_parts) *)
Lemma line_band_of_hn10 : forall F m (w : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + 280) [C8 w] -> rw_cells psegs m (ac_sp F + 288) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + 280) [CB 240 hl].
Proof.
  intros F m w h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + 280) ([] ++ [C8 w; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(* ===================================================================== *)
(** ** the push line, the counters line, small facts (11-15 P_dpushO.v l.94-216)                         *)
(* ===================================================================== *)
Definition push_lineO (wb flush inn cap rcx left : Z) : list Z :=
  s"def_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rcx ++ s" left=" ++ udecZ left ++ nl.

Lemma push_lineO_len : forall wb flush inn cap rcx left, 1 <= zlength (push_lineO wb flush inn cap rcx left) <= 239.
Proof.
  intros. unfold push_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length flush) as L2. pose proof (udecZ_length inn) as L3.
  pose proof (udecZ_length cap) as L4. pose proof (sdecZ_length rcx) as L5. pose proof (udecZ_length left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rcx). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma push_lineO_bytes : forall wb flush inn cap rcx left, Forall (fun ch => 0 <= ch < 256) (push_lineO wb flush inn cap rcx left).
Proof.
  intros. unfold push_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma hexdigits_aux_lengthO : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma bytes_ok_hexdigits_auxO : forall f v acc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok acc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hexw_lengthO : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_lengthO 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexwO : forall w v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_auxO; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

Definition nc_lineO (z : zstrm) : list Z :=
  s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
  ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma nc_lineO_len : forall z, 1 <= zlength (nc_lineO z) <= 239.
Proof.
  intros z. unfold nc_lineO, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length (zs_total_in z)) as L1. pose proof (udecZ_length (zs_total_out z)) as L2.
  pose proof (hexw_lengthO 8 (zs_adler z) ltac:(lia)) as L3. pose proof (sdecZ_length (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma nc_lineO_bytes : forall z, Forall (fun ch => 0 <= ch < 256) (nc_lineO z).
Proof.
  intros. unfold nc_lineO, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexwO| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
(** 11-15 P_dpushO.v l.153, at note_msg_siteO_r2's line nm_lineP_r2 (its body is the 11-15 nm_lineP word for word) *)
Lemma nm_lineO10_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

(** 11-15 PA_model.v l.172-193 (vnote_d_mf, vnote_d_dinv) and P_infO_lib.v l.119 (vnote_d_pcfeO), at note_siteG_r2's vnote_d_r2
    (its body is the 11-15 vnote_d word for word;          's restatement) *)
Lemma vnote_d_r2_pcfe : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d
  /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma vnote_d_r2_h : forall fold l (d : DS), d_h (vnote_d_r2 fold l d) = d_h d.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; reflexivity.
Qed.
Lemma vnote_d_r2_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add DslBytes.fnv_fold zlength].
  - constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_r2_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add DslBytes.fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add DslBytes.fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add DslBytes.fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add DslBytes.fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(** the machine's flushes[fl] = fl (11-15 l.161) *)
Lemma def_flushes_mod7O : forall b, 0 <= b < 256 -> ZArmsGen.def_flushes (Z.to_N b mod 7) = b mod 7.
Proof.
  intros b Hb. assert (R : (0 <= b mod 7 < 7)) by (apply Z.mod_pos_bound; lia).
  replace (Z.to_N b mod 7)%N with (Z.to_N (b mod 7)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6) by lia.
  destruct C as [E | [E | [E | [E | [E | [E | E]]]]]]; rewrite E; reflexivity.
Qed.

(** [or a1,a0,256] of the u64 hn (11-15 l.182) *)
Lemma lor256_u64O : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h Hh. assert (N0 : 0 <= Z.lor h 256) by (apply Z.lor_nonneg; lia). split; [exact N0|].
  assert (P0 : 0 < Z.lor h 256).
  { destruct (Z.eq_dec (Z.lor h 256) 0) as [E|NE]; [| lia]. exfalso. apply Z.lor_eq_0_iff in E. lia. }
  apply (proj2 (Z.log2_lt_pow2 (Z.lor h 256) 64 P0)).
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec h 0) as [->|NH]; [cbn; lia|]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
  - cbn. lia.
Qed.

(** op_def_push_r2's result is the machine's status-table value (11-15 l.215) *)
Lemma push_res_eqO : forall r, (if ((r =? Z_OK) || (r =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR) = push_resO r.
Proof. intros r. reflexivity. Qed.

(* ===================================================================== *)
(** ** the model's dsl_bounded SC_OUT and dsl_choice 7 against the machine's three inline bytes (11-15 l.260-333)   *)
(* ===================================================================== *)
Lemma obyte_u8O : forall (v : vmc) P, obyte (mv_frame_end v) P (mv_pc v) = (u8_val v P, u8_pc v).
Proof. intros v P. unfold u8_val, u8_pc, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

Lemma set_pc_set_pcO : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

Lemma dp3_u8 : forall (c : vmc) P,
  dp3 (mv_frame_end c) P (mv_pc c)
  = (u8_val c P, u8_val (set_pc c (u8_pc c)) P, u8_val (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P,
     u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))).
Proof.
  intros c P. unfold dp3. rewrite obyte_u8O.
  set (c1 := set_pc c (u8_pc c)).
  change (obyte (mv_frame_end c) P (u8_pc c)) with (obyte (mv_frame_end c1) P (mv_pc c1)). rewrite obyte_u8O.
  set (c2 := set_pc c1 (u8_pc c1)).
  change (obyte (mv_frame_end c) P (u8_pc c1)) with (obyte (mv_frame_end c2) P (mv_pc c2)). rewrite obyte_u8O.
  reflexivity.
Qed.

Lemma dp3_simQ : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  let '(b0, b1, b2, p3) := dp3 (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) in
  Z.of_N (fst (A26D.boundedD SC_OUT d)) = (b0 + 256 * b1) mod 16385
  /\ fst (A26D.u8D (snd (A26D.boundedD SC_OUT d))) = b2
  /\ vm_rel hp PAY CFG (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d)))) (set_pc c p3)
  /\ vm_wf (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d))))
  /\ dkeep d (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d))))
  /\ 0 <= b0 < 256 /\ 0 <= b1 < 256 /\ 0 <= b2 < 256.
Proof.
  intros hp PAY CFG d c R WF. rewrite dp3_u8.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (u8_sim hp PAY CFG d1 _ R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  assert (EB : A26D.boundedD SC_OUT d = ((Z.to_N (a0 + 256 * a1) mod 16385)%N, d2)).
  { unfold A26D.boundedD, A26D.u16D. rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. cbn [fst snd].
  destruct (A26D.u8D d2) as [a2 d3] eqn:E3.
  pose proof (u8_sim hp PAY CFG d2 _ R2 W2) as S3. rewrite E3 in S3. cbn [fst snd] in S3. destruct S3 as (A3 & R3 & W3 & K3).
  cbn [fst snd].
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  assert (P2 : d_prog d2 = d_prog d) by (destruct K2 as (X & _); congruence).
  rewrite P1 in A2. rewrite P2 in A3.
  pose proof (u8_val_range c (to_bytes (d_prog d))) as G0.
  pose proof (u8_val_range (set_pc c (u8_pc c)) (to_bytes (d_prog d))) as G1.
  pose proof (u8_val_range (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (to_bytes (d_prog d))) as G2.
  rewrite <- A1, <- A2 in *. rewrite <- A3 in G2 |- *.
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [reflexivity|].
  split; [rewrite !set_pc_set_pcO in R3 |- *; exact R3|].
  split; [exact W3|].
  split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| exact K3]]|].
  lia.
Qed.

Lemma prstep_transO : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p & r & -> & B1 & R1) (q & s & -> & B2 & R2).
  exists q, s. split; [destruct d1; reflexivity|]. destruct d1; cbn in *.
  pose proof (Z.max_spec d_pc d_fe). pose proof (Z.max_spec p d_fe). split; [lia| tauto].
Qed.

Lemma bch_prstepO : forall cap (d : DS), prstep d (snd (A26D.u8D (snd (A26D.boundedD cap d)))).
Proof.
  intros cap d.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1. pose proof (u8D_prstep d) as P1. rewrite E1 in P1. cbn [snd] in P1.
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2. pose proof (u8D_prstep d1) as P2. rewrite E2 in P2. cbn [snd] in P2.
  assert (EB : snd (A26D.boundedD cap d) = d2).
  { unfold A26D.boundedD, A26D.u16D. rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB.
  pose proof (u8D_prstep d2) as P3.
  eapply prstep_transO; [exact P1| eapply prstep_transO; [exact P2| exact P3]].
Qed.

(* ===================================================================== *)
(** ** the D-state after the arm's hstore (11-15 D17b/DslSpec/ArmGrowP.v l.38-52, hstore_dinv / hstore_mf0; that module reaches
       the 11-15 vocabulary and is not built for r2)                                                                     *)
(* ===================================================================== *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma d_h_sd_h10 : forall (d : DS) hs, d_h (sd_h d hs) = hs.
Proof. intros d hs. destruct d; reflexivity. Qed.
Lemma sd_h_sd_h10 : forall (d : DS) hs hs', sd_h (sd_h d hs) hs' = sd_h d hs'.
Proof. intros d hs hs'. destruct d; reflexivity. Qed.
Lemma nthN_set_nthN_same10 : forall {A} (l : list A) i v d0, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d0 = v.
Proof. intros A l i v d0 Hi. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. Qed.
Lemma set_nthN_twice10 : forall {A} (l : list A) i a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros A l i a b. rewrite !set_nthN_set_nth. apply PA_model.set_nth_set_nth. Qed.

(* the arm's handle scan, the relation step:       's built r2 twin                        (hset_cP, hsetP_rel, pws_nthP,
   hset_wfP; 11-15 H_hsetP.v l.39-57, l.238-322), imported (    /    ) *)

(* ===================================================================== *)
(** ** heap blocks (11-15 P_dpushO.v l.338-369; PA_minv's nodup facts, restated)                                     *)
(* ===================================================================== *)
Lemma nodup_split_ne10 : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1. induction l1 as [|a l1 IH]; intros l2 x y ND Hx Hy; [contradiction|].
  cbn [map app] in ND. inversion ND as [|? ? NIN ND']; subst.
  destruct Hx as [<-|Hx].
  - intros E. apply NIN. rewrite E. apply in_map. apply in_or_app. right. exact Hy.
  - apply (IH l2 x y); [exact ND'| exact Hx| exact Hy].
Qed.

Lemma lib_arena4_10 : forall (LA0 : list block) b4 b3 b2 b1, lib_arena (LA0 ++ [b4; b3; b2; b1]) = LA0 ++ [b4].
Proof.
  intros LA0 b4 b3 b2 b1. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app, firstn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

(** a lib_arena block against a scratch block of the four-block layer: different blocks, so apart *)
Lemma lib_scr_sep10 {rc : runConstT} : forall st (LB LA LBL LA0 : list block) m b4 b3 b2 b1 sb b,
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] -> In sb (lib_arena LA) -> In b [b3; b2; b1] ->
  blk_addr sb + blk_size sb <= blk_addr b \/ blk_addr b + blk_size b <= blk_addr sb.
Proof.
  intros st LB LA LBL LA0 m b4 b3 b2 b1 sb b HP ELA Hsb Hb.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (NDA : List.NoDup (map blk_id LA)).
  { rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. exact ND. }
  rewrite ELA, lib_arena4_10 in Hsb.
  assert (NE : blk_id sb <> blk_id b).
  { apply (nodup_split_ne10 blk_id (LA0 ++ [b4]) [b3; b2; b1] sb b); [| exact Hsb| exact Hb].
    rewrite <- app_assoc. cbn [app]. rewrite <- ELA. exact NDA. }
  apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [| | exact NE].
  - apply in_or_app. right. apply in_or_app. left. rewrite ELA.
    replace (LA0 ++ [b4; b3; b2; b1]) with ((LA0 ++ [b4]) ++ [b3; b2; b1]) by (rewrite <- app_assoc; reflexivity).
    apply in_or_app. left. exact Hsb.
  - apply in_or_app. right. apply in_or_app. left. rewrite ELA.
    replace (LA0 ++ [b4; b3; b2; b1]) with ((LA0 ++ [b4]) ++ [b3; b2; b1]) by (rewrite <- app_assoc; reflexivity).
    apply in_or_app. right. exact Hb.
Qed.

(** a lib_arena block against a caller block *)
Lemma lib_lb_sep10 {rc : runConstT} : forall st (LB LA LBL : list block) m sb b,
  RHEAP st (LB ++ LA ++ LBL) m -> In sb LA -> In b LB ->
  blk_addr sb + blk_size sb <= blk_addr b \/ blk_addr b + blk_size b <= blk_addr sb.
Proof.
  intros st LB LA LBL m sb b HP Hsb Hb.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (NE : blk_id b <> blk_id sb).
  { apply (nodup_split_ne10 blk_id LB (LA ++ LBL) b sb ND Hb). apply in_or_app. left. exact Hsb. }
  apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [| | intros E; apply NE; symmetry; exact E].
  - apply in_or_app. right. apply in_or_app. left. exact Hsb.
  - apply in_or_app. left. exact Hb.
Qed.

(** a store inside an arena block keeps [presP] for ANY window: the client's cells are the stack at/above SPF, the caller's
    blocks and the image, all apart from an arena block (the r2 form of the 11-15 refile_def_outG's presP for the four cursor
    stores of P_dpushO.v l.756-762) *)
Lemma presP_blk10 {rc : runConstT} : forall F st (LA LBL : list block) m m' sb l h (Wn : Z -> Prop),
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In sb LA -> blk_addr sb <= l -> h <= blk_addr sb + blk_size sb ->
  munch [(l, h)] m m' -> wmono psegs m m' -> presP F Wn m m'.
Proof.
  intros F st LA LBL m m' sb l h Wn HP AOK Hsb L1 L2 MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hsb))
    as (Q1 & _ & _ & Q4 & Q5).
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclient, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[H1 _]|[HC|[HC _]]].
  - lia.
  - destruct HC as (b & Hb & Hr). pose proof (lib_lb_sep10 st (ac_lb F) LA LBL m sb b HP Hsb Hb) as X. lia.
  - lia.
Qed.

(* ===================================================================== *)
(** ** the operand-read precondition from the opened invariant (11-15 PA_lib.v l.76 u8_pre_ofA, over the built
       Tr2/Pf/P_fr_lib's vm_rel_wf / arena_head_range / VAT_lengths)                                                   *)
(* ===================================================================== *)
Section Pre.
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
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
End Pre.

(* ===================================================================== *)
(** ** the windows on r2: want_def's (V and the hn word at SPF + 280) and a site's (V) lie in winArmP (11-15 l.241-244)  *)
(* ===================================================================== *)
Lemma hn280_arm10 : forall F a, want_def_site_stmtO_r2.hnWinO_r2 F (ac_sp F + 280) a -> winArmP F a.
Proof. intros F a [H|[_ H]]; unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.
Lemma winVP_arm10 : forall F a, winVP F a -> winArmP F a.
Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.
Lemma none_arm10 : forall F a, (fun _ : Z => False) a -> winArmP F a.
Proof. intros F a []. Qed.

(** the PCONSTS band across a footprint that misses it (11-15 PA_minv.v l.144, pconsts_transport) *)
Lemma pconsts_transport10 : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & PCA & PCB) MU WM DJA DJB. exists af, rp. unfold PCONSTS in *. split.
  - eapply rw_cells_transport; [exact PCA| exact MU| exact WM| rewrite const_cells_size; exact DJA].
  - eapply rw_cells_transport; [exact PCB| exact MU| exact WM| exact DJB].
Qed.

(** the pscratch bands from their pieces (the hn word at SPF + 280 and the rest of the line band) *)
Lemma pscratch_of10 : forall F m scr hn0 (w : word) h2 loc,
  rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 264) [CB 8 hn0] ->
  rw_cells psegs m (ac_sp F + 280) [C8 w] -> rw_cells psegs m (ac_sp F + 288) [CB 232 h2] ->
  rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] -> pscratch F m.
Proof.
  intros F m scr hn0 w h2 loc S0 SH W H2 S2. unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF.
  split; [exists scr; exact S0|]. split; [exists hn0; exact SH|]. split; [exact (line_band_of_hn10 F m w h2 W H2)| exists loc; exact S2].
Qed.

(*                        (api r2          PLAIN, pin            , lps         ): PROOF of the fixed statement
   D17b/DP/Tr2/Seg/P_A10.v P_A10_stmt (= Tr2/ArmStmtP.arm_stmtPxB .. 10, ARM 10 def_push, entry target_run+0xeb0, exit
   target_run+0x3b2c),                 11-15 proof                       (dpush_O, l.494-1234; plain text in w2) over the machine
   pieces of          's head P_A10_head.v (          dp_s0 .. dp_s10, hsetP_2430) by symbol plus offset.
   r2 changes: V = SPF + 520, the hn word at SPF + 280 (the head of pscratch's line band; 11-15 SPF + 296), dsl.c's statics in s8,
   the op index parked in s10 and cfg_len in s6 across the arm (dp_s2, dp_s10), the accounting tail target_run+0x3acc; the model
   op is Op10_r2.op_def_push_r2 (no patch-14x guard, RULING R4); the shared facts are R3 site statements of               (root
   D17b.DP.Tr2.Sites,    ), the librep laws arm_machP field shapes (   ), the budget lift ArmBud_r2.arm_stmtPxB_of0 (   ).
   The machine is unchanged from 11-15 except by address (r2 listing target_run+0xeb0 .. +0x2778, +0x2c24 .. +0x2c30). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateGz GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import A10_zlines A_notecntL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 H_hsetP P_aflag PA_hnO PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A10.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import deflate_push_site_r2 LibRepCurDef_r2 LibRepDef_r2 LibRepDef2_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 report_siteGP_r2 note_msg_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import keep_siteO_stmt_r2 keep_cur_infO_stmt_r2 keep_cur_defO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import minvc_reframe_h_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op10_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac zlenA := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
(** the blocks' either-side facts are kept out of lia's sight (11-15 l.87-89) *)
Definition HideD10 (P : Prop) : Prop := P.
Ltac hide_disj10 := repeat match goal with H : ?A \/ ?B |- _ => change (HideD10 (A \/ B)) in H end.
Ltac ulia10 := unfold HideD10 in *; lia.

Ltac kpW10 X PR := eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
  let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
  intros a Ha Y; unfold want_def_site_stmtO_r2.hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); cbn in Ha; lia].
Ltac kpV10 X PR := eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
  let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia].
Ltac tr10 X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| cbn; lia].
Ltac kpN10 X PR := eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia| intros ? ? []].

Section Arm10.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields the 11-15 proof derived from its concrete librepP / hpP (P_dpushO.v l.414-427, 452-453: LR_FRAME,
      LR_VM; l.473-491 def_slot_lowO10 from LibRepP.lux_slot_rep for the stream's arena block; hpP for the scan's relation step),
      over the free librep / hp, named after the field *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.                                          (* arm_machP.lr_frame *)
  Hypothesis LR_VM : LR_VM_law librep.                                                (* arm_machP.lr_vm *)
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.                           (* arm_machP.lr_hp_none *)
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.               (* arm_machP.lr_hp_some *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
                                                                                      (* arm_machP.lr_zstrm *)
  (** 11-15 l.428 (TW;    ) *)
  Hypothesis TW : towrite_stmt.
  (** 11-15 l.450 (Z10); R4: the r2 op (the     's word of       ; sites/ops/Op10_r2.v         ) *)
  Hypothesis Z10 : zstepD 10%N = Op10_r2.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps.
  (** 11-15 l.430 (WD) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  (** 11-15 l.432 (STAGE) *)
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  (** 11-15 l.434 (ZD2) with the LibRepP / PA_refileOG steps l.756-762, l.911-940 (R7): the arm-level deflate site *)
  Hypothesis deflate_push_site_r2 : deflate_push_site_r2_stmt librep hp.
  (** 11-15 l.445 (SDC), l.446 (SDCF), l.444 (SREP_DEF_ZS_P, the counters) *)
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCur_def_cnt_r2_stmt librep hp.
  (** 11-15 l.457 (LUX_WORDS10O = LibRepP.lux_words_same) *)
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  (** 11-15 l.1140 (SREP_DEF_ZS_P's msg cell and the word's alignment) *)
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
  (** 11-15 l.986 (A_sitesHP.minvc_reframe_h) *)
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  (** 11-15 l.1034 / l.1106 (A_noteGO.note_siteG), l.1075 (A_reportGO.report_siteGP), l.1145 (PA_notemsg.note_msg_siteO) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  (** 11-15 l.439 (KEEP_CUR = A_keepcurO_stmt.keep_cur_defO_stmt) *)
  Hypothesis keep_cur_defO_stmt_r2 : keep_cur_defO_stmt_r2_stmt librep hp.
  (** 11-15 l.454 (ACCT = P_infO_lib.acct_from_tailK) and P_tails.tail_generic (row P_H1_ACCT) *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  (** the 11-15 PA_fr_lib.minvc_step at r2 (the built Tr2/Pf/P_fr_lib's minv_reframe with V's cell record kept) *)
  Lemma minvc_step10 : forall F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MemInvPc librep hp F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1168) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** the stream's slot facts at an opened relation: its arena block (    LR_ZSTRM) and the block's range *)
  Lemma def_slot_blk10 : forall F (d : DS) st m c LA LBL slot z ds,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL -> (slot < 16)%N ->
    h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
    exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= A + t
      /\ 0 < A /\ A + t <= ATOP /\ (A + t <= AddrP.img_lo \/ AddrP.img_hi <= A).
  Proof.
    intros F d st m c LA LBL slot z ds HP LR SLT HPS.
    destruct (LR_ZSTRM m d (pws c) LA LBL slot (ZO_def z ds) LR SLT HPS eq_refl) as (p & A & t & IN & L1 & L2).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact IN))
      as (R1 & _ & R3 & R4 & R5). cbn [blk_addr blk_size fst snd] in R1, R3, R4, R5.
    exists p, A, t. repeat split; try assumption.
  Qed.

  (** the remaining model of op_def_push_r2 after the deflate call (Op10_r2.v, the lines from the hstore on), at the D-state d5 *)
  Definition push_rest10 (slot : N) (hnv fl cap : Z) (inb : list Z) (zr : ZRet) (ds' : deflate_state) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
    ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED) ;;;
    znote ps_so set_so_ps (push_lineO (WB_OF hnv) fl (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)) ;;;
    zreport ps_so set_so_ps (s"def_push") (zr_rc zr) (zr_output zr) ;;;
    ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr) ;;;
    ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;;
    keepD raw_malloc raw_free K_ZBUF (zr_output zr) ;;;
    ret (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR).

  (** THE ARM FROM THE HANDLE SCAN'S JOIN (target_run+0x26a0) TO THE EXIT: the push line, the report, the counters line, note_msg,
      keep with the cursor clear, the accounting tail (11-15 P_dpushO.v l.1022-1233). Split out of dpush_O for the     size gate. *)
  Lemma dpush_tail10 : forall F (d : DS) (m : mem) (st2 : PState) (d5 : DS) (m7 : mem) (c7 : vmc) (slot : N) (zr : ZRet) (ds' : deflate_state)
      (hnv cap fl pv A2 : Z) (inb : list Z) (scr hn0 h2 loc : list byte) (FR2 : bvmap 5 word) (fc6 : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x27 x28 x29 x30 x31 : word),
    let Dt := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |}) in
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F Dt st2 m7 c7 -> presP F (winArmP F) m m7 ->
    rw_cells psegs m7 (ac_sp F) [CB 80 scr] -> rw_cells psegs m7 (ac_sp F + 264) [CB 8 hn0] ->
    rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m7 (ac_sp F + 288) [CB 232 h2] ->
    rw_cells psegs m7 (ac_sp F + 1168) [CB 56 loc] ->
    (slot < 16)%N -> nthN slot (d_h Dt) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |} ->
    nthN slot (pws c7) 0 = pv ->
    rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 (zlength inb - zr_consumed zr))] ->
    rw_cells psegs m7 (pv + 32) [C4 (Z_to_bv 64 (cap - zlength (zr_output zr)))] ->
    rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] -> bytes_at psegs m7 (A2 + 16) (to_bytes (zr_output zr)) ->
    0 < A2 -> A2 + 16400 <= ATOP -> (A2 + 16400 <= AddrP.img_lo \/ AddrP.img_hi <= A2) ->
    0 <= hnv < 2^64 -> -2^31 <= zr_rc zr < 2^31 -> 0 < pv -> pv + 112 <= ATOP ->
    0 <= zlength (zr_output zr) <= cap -> 0 <= cap <= 16384 -> 0 <= zlength inb <= 8192 -> 0 <= zr_consumed zr <= zlength inb ->
    0 <= fl < 7 -> Forall (fun b => 0 <= b < 256) (zr_output zr) -> mf 6 d Dt -> dinv Dt -> frm0 fc6 ->
    evt psegs (fun ms' => implM psegs (push_rest10 slot hnv fl cap inb zr ds' d5) st2
                 (fun (r : Z * DS) (st' : PState) (ms'0 : machine_state) => implM psegs (accountD (Z.of_N 10) (fst r) (snd r)) st'
                     (arm_postP librep hp F 10%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms')
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 pv) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 hnv) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 cap) (Z_to_bv 64 fl) x21
               (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
               (Z_to_bv 64 (Z.of_N 10)) x27 x28 x29 x30 x31) FR2 (Z_to_bv 64 P_HS_2430_JOIN) fc6 None m7 (seg_rom psegs)).
  Proof.
    intros F d m st2 d5 m7 c7 slot zr ds' hnv cap fl pv A2 inb scr hn0 h2 loc FR2 fc6 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x27 x28 x29 x30 x31
           Dt AOK ROOM NOK NLE NSK MC7 PR07 S0_7 SH_7 HN7 SH2_7 SB2_7 SLT NTHT PWST AI7 AO7 CO7 OUT7 D1 D4' D5
           HNR RCR PV0' PVT OUTR CAPR NINR CONR FLR OUTB MF0t DIt FRM6.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    hide_disj10.
    pose proof MC7 as (LA7 & LBL7 & errv7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _ & _).
    set (e'' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |}) in *.
    unfold push_rest10.
      assert (WBR : -2^31 <= WB_OF hnv < 2^31).
      { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by (clear; lia).
        pose proof (Z.mod_pos_bound hnv (2^8) ltac:(clear; lia)) as MB. clear - MB. lia. }
      assert (AIR : 0 <= zlength inb - zr_consumed zr < 2^32) by (clear - CONR NINR; zlenA; lia).
      pose proof (mf_out_bytes _ _ _ MF0t) as OBX.
      assert (OBt : d_out_bytes Dt + 239 < 2^63) by (clear - OBX RM3; lia).
      assert (PCt : d_pc Dt <= d_fe Dt) by (pose proof (mf_pc _ _ _ MF0t); pose proof (mf_fe _ _ _ MF0t); lia).
      (* ==== +0x26a0: the scan's join: the note's arguments ; s5 := produced ; dsl_note ==== *)
      eapply (dp_s5 _ (ac_sp F) (zlength inb) cap pv hnv (zr_rc zr) (zlength inb - zr_consumed zr) (cap - zlength (zr_output zr)) fl m7 FR2 fc6);
        [ exact HNR | exact RCR | exact MI7 | exact PV0' | clear - PVT AH; lia
        | clear - OUTR CAPR; pose proof (zlength_nonneg' (zr_output zr)); zlenA; lia | clear - CAPR; lia
        | exact AIR | clear - NINR; zlenA; lia | exact AI7 | exact AO7 | ].
      match goal with |- context [cap - (cap - ?x)] => replace (cap - (cap - x)) with x by (clear; lia) end.
      apply evt_done.
      (* the model's hstore: no machine step *)
      apply implMD_modify_bind10. cbv beta. fold Dt.
      (* ==== the push line: dsl_note(V, fmt, wb, flush, in, cap, rc, left) (note_siteG_r2, sp = SPF, frame []) ==== *)
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) Dt st2 m7 c7 ZF_def_push_wb _ _ P_FMT_DEF_PUSH_A10 [] []);
          [ exact AOK | exact MC7 | apply rw_cells_nil10; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | idtac
          | unfold push_lineO, nl; apply zline_def_push; clear - WBR FLR NINR CAPR RCR AIR; zlenA; lia
          | vm_compute; reflexivity
          | apply push_lineO_len
          | apply push_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OBt
          | exact FRM6 ].
        cbn [args_static_r2 arg_static_r2 app]; repeat split; try (clear - WBR FLR NINR CAPR RCR AIR; zlenA; lia);
          first [ apply unsigned_lit; clear - WBR FLR NINR CAPR RCR AIR; zlenA; lia
                | rewrite Z_to_bv_unsigned; try unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o08 & o18 & o28 & q08 & q18 & q28 & q38 & q48 & q58 & q68 & q78 & o38 & o48 & o58 & o68 & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
      set (l8 := push_lineO _ _ _ _ _ _) in *.
      assert (LL8 : 1 <= zlength l8 <= 239) by (subst l8; apply push_lineO_len).
      set (d8 := vnote_d_r2 true l8 Dt) in *.
      set (c8 := vnote_vmc_f_r2 true l8 c7 (zlength l8) (vnote_emitted_r2 c7 (zlength l8))) in *.
      pose proof (vnote_d_r2_pcfe true l8 Dt) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
      assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (rewrite O8; clear - OBX RM3 LL8; lia).
      assert (PC8 : d_pc d8 <= d_fe d8) by (rewrite P8, F8; exact PCt).
      assert (DI8 : dinv d8) by (subst d8; apply vnote_d_r2_dinv; [clear - LL8; lia| exact OBt| exact DIt]).
      assert (MF8 : mf 1 Dt d8) by (subst d8; apply vnote_d_r2_mf; [clear - LL8; lia| exact PCt]).
      (* sc_out's bytes and the statics' sc_out cell ride across a note's footprint *)
      assert (TRB : forall mx my, munch (noteW_G_r2 F (ac_sp F)) mx my -> bytes_at psegs mx (A2 + 16) (to_bytes (zr_output zr)) -> bytes_at psegs my (A2 + 16) (to_bytes (zr_output zr))).
      { intros mx my MUx Bx. eapply bytes_at_transport; [exact Bx| exact MUx|]. rewrite to_bytes_length. unfold noteW_G_r2, P_V_OFF. cbn.
        clear - OUTR CAPR D1 D4' D5 CE AL ALO. zlenA. ulia10. }
      assert (TRC : forall mx my, munch (noteW_G_r2 F (ac_sp F)) mx my -> wmono psegs mx my ->
                      rw_cells psegs mx (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] -> rw_cells psegs my (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { intros mx my MUx WMx Cx. eapply rw_cells_transport; [exact Cx| exact MUx| exact WMx|]. unfold noteW_G_r2, P_V_OFF, PDSL_STATICS. cbn. clear - ALO CE AL. lia. }
      pose proof (TRC _ _ MU8 WM8 CO7) as CO8. pose proof (TRB _ _ MU8 OUT7) as OUTB8.
      (* ==== +0x26dc: dsl_report(V, "def_push", rc, sc_out, produced) (report_siteGP_r2) ==== *)
      pose proof MC8 as (LA8 & LBL8 & errv8 & _ & _ & _ & _ & _ & _ & HP8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI8 & ST8 & _).
      rewrite (ret_pc_even P_DP_RET_NOTE) by (unfold P_DP_RET_NOTE; cbn; lia).
      apply implM_prefix10.
      eapply (dp_s6 _ (ac_sp F) (zr_rc zr) (A2 + 16) _ m8 FR8 fc8); [clear - D1 D4' AH; lia| exact MEMI8| exact CO8|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 c8 (s"def_push") (zr_output zr) P_STR_DEF_PUSH_A10 (A2 + 16) (zr_rc zr) []);
          [ exact AOK | exact MC8 | apply rw_cells_nil10; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | vm_compute; reflexivity | cbn; lia | exact RCR
          | exact OUTB | unfold u8ro; exact OUTB8 | clear - D1; lia | clear - OUTR CAPR D4' AH; zlenA; lia | exact OB8 | exact FRM8 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (o09 & o19 & o29 & q09 & q19 & q29 & q39 & q49 & q59 & q69 & q79 & o39 & o49 & o59 & o69 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
      set (l9 := firstn 239 (report_line (s"def_push") (zr_rc zr) (zr_output zr))) in *.
      assert (LL9 : zlength l9 <= 239) by (subst l9; zlenA; rewrite length_firstn; clear; lia).
      set (d9 := vnote_d_r2 true l9 d8) in *.
      set (c9 := vnote_vmc_f_r2 true l9 c8 (zlength l9) (vnote_emitted_r2 c8 (zlength l9))) in *.
      pose proof (vnote_d_r2_pcfe true l9 d8) as (P9 & F9 & O9). fold d9 in P9, F9, O9.
      cbv delta [DslBytes.byte] in LL9.
      assert (OB9 : d_out_bytes d9 + 239 < 2^63) by (rewrite O9, O8; clear - OBX RM3 LL8 LL9; lia).
      assert (PC9 : d_pc d9 <= d_fe d9) by (rewrite P9, F9; exact PC8).
      assert (DI9 : dinv d9) by (subst d9; apply vnote_d_r2_dinv; [exact LL9| exact OB8| exact DI8]).
      assert (MF9 : mf 1 d8 d9) by (subst d9; apply vnote_d_r2_mf; [exact LL9| exact PC8]).
      assert (PWS9 : pws c9 = pws c7) by (subst c9 c8; unfold pws, vnote_vmc_f_r2; reflexivity).
      assert (EH9 : d_h d9 = d_h Dt) by (subst d9 d8; rewrite !vnote_d_r2_h; reflexivity).
      pose proof (TRC _ _ MU9 WM9 CO8) as CO9. pose proof (TRB _ _ MU9 OUTB8) as OUTB9.
      (* ==== +0x26f8: the inline note_counters: the four counters of the stream ; dsl_note ==== *)
      pose proof MC9 as (LA9 & LBL9 & errv9 & _ & _ & _ & _ & _ & _ & HP9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & ST9 & _).
      assert (HPS9 : h_p (nthN slot (d_h d9) h_empty) = Some (ZO_def (zr_strm zr) ds')) by (rewrite EH9, NTHT; reflexivity).
      pose proof (LibRepCur_def_cnt_r2 F d9 st9 m9 c9 slot (zr_strm zr) ds' AOK MC9 SLT HPS9) as CNT9.
      rewrite PWS9, PWST in CNT9.
      destruct CNT9 as (CTI9 & CTO9 & CDT9 & CAD9 & TIR9 & TOR9 & ADR9 & DTR9).
      rewrite (ret_pc_even P_DP_RET_REPORT) by (unfold P_DP_RET_REPORT; cbn; lia).
      apply implM_prefix10.
      eapply (dp_s7 _ (ac_sp F) pv (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_data_type (zr_strm zr)) (zs_adler (zr_strm zr)) m9 FR9 fc9);
        [exact TIR9| exact TOR9| exact ADR9| exact DTR9| exact MEMI9| exact CTI9| exact CTO9| exact CDT9| exact CAD9|].
      apply evt_done.
      eapply implMD_bind.
      { unfold ZArmsGen.note_counters.
        eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m9 c9 ZF_tin _ _ P_FMT_TIN_A10 [] []);
          [ exact AOK | exact MC9 | apply rw_cells_nil10; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | idtac
          | unfold nl; apply zline_tin; clear - TIR9 TOR9 ADR9 DTR9; lia
          | vm_compute; reflexivity
          | apply nc_lineO_len
          | apply nc_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB9
          | exact FRM9 ].
        cbn [args_static_r2 arg_static_r2 app]; repeat split; try (clear - TIR9 TOR9 ADR9 DTR9; lia);
          first [ apply unsigned_lit; clear - TIR9 TOR9 ADR9 DTR9; lia
                | rewrite Z_to_bv_unsigned; try unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O ]. }
      cbv beta. intros [] d10 st10 ms10 PO10.
      destruct PO10 as (o010 & o110 & o210 & q010 & q110 & q210 & q310 & q410 & q510 & q610 & q710 & o310 & o410 & o510 & o610 & FR10 & fc10 & m10 & -> & FRM10 & Ed10 & MC10 & FRc10 & PR10 & MU10 & WM10).
      cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
      set (l10 := s"  tin=" ++ _) in *.
      assert (LL10 : 1 <= zlength l10 <= 239) by (subst l10; apply nc_lineO_len).
      set (d10 := vnote_d_r2 true l10 d9) in *.
      set (c10 := vnote_vmc_f_r2 true l10 c9 (zlength l10) (vnote_emitted_r2 c9 (zlength l10))) in *.
      pose proof (vnote_d_r2_pcfe true l10 d9) as (P10 & F10 & O10). fold d10 in P10, F10, O10.
      assert (OB10 : d_out_bytes d10 + 239 < 2^63) by (rewrite O10, O9, O8; clear - OBX RM3 LL8 LL9 LL10; lia).
      assert (PC10 : d_pc d10 <= d_fe d10) by (rewrite P10, F10; exact PC9).
      assert (DI10 : dinv d10) by (subst d10; apply vnote_d_r2_dinv; [clear - LL10; lia| exact OB9| exact DI9]).
      assert (MF10 : mf 1 d9 d10) by (subst d10; apply vnote_d_r2_mf; [clear - LL10; lia| exact PC9]).
      assert (PWS10 : pws c10 = pws c7) by (subst c10; unfold pws, vnote_vmc_f_r2; exact PWS9).
      assert (EH10 : d_h d10 = d_h Dt) by (subst d10; rewrite vnote_d_r2_h; exact EH9).
      pose proof (TRC _ _ MU10 WM10 CO9) as CO10. pose proof (TRB _ _ MU10 OUTB9) as OUTB10.
      (* ==== +0x2718: note_msg(V, s) (note_msg_siteO_r2) ==== *)
      pose proof MC10 as (LA10 & LBL10 & errv10 & _ & _ & _ & _ & _ & _ & HP10 & LR10 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI10 & ST10 & _).
      assert (NTH10 : nthN slot (d_h d10) h_empty = e'') by (rewrite nthN_nth, EH10, <- nthN_nth; exact NTHT).
      destruct (LR_DEF_MSG m10 d10 (pws c10) LA10 LBL10 slot (zr_strm zr) ds' (Z.lor hnv 256) LR10 SLT NTH10) as (ma & ZM & MSG10 & AL10).
      rewrite PWS10, PWST in MSG10, AL10.
      rewrite (ret_pc_even P_DP_RET_COUNT) by (unfold P_DP_RET_COUNT; cbn; lia).
      apply implM_prefix10.
      eapply (dp_s8 _ (ac_sp F) pv m10 FR10 fc10). apply evt_done.
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d10 st10 m10 c10 (zr_strm zr) pv ma);
          [ exact AOK | exact MC10 | exact ZM | exact MSG10 | exact AL10 | clear - PV0'; lia
          | clear - PVT CE; lia
          | exact OB10 | exact FRM10 ]. }
      cbv beta. intros [] d11 st11 ms11 PO11.
      destruct PO11 as (o011 & o111 & o211 & q011 & q111 & q211 & q311 & q411 & q511 & q611 & q711 & o311 & o411 & o511 & o611 & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11 & FRc11 & PR11 & MU11 & WM11).
      cbn [snd] in Ed11. subst d11. cbn [snd] in MC11.
      set (l11 := nm_lineP_r2 (zr_strm zr)) in *.
      assert (LL11 : zlength l11 <= 239) by (subst l11; apply nm_lineO10_len).
      set (d11 := vnote_d_r2 true l11 d10) in *.
      set (c11 := vnote_vmc_f_r2 true l11 c10 (zlength l11) (vnote_emitted_r2 c10 (zlength l11))) in *.
      pose proof (vnote_d_r2_pcfe true l11 d10) as (P11 & F11 & O11). fold d11 in P11, F11, O11.
      assert (PC11 : d_pc d11 <= d_fe d11) by (rewrite P11, F11; exact PC10).
      assert (DI11 : dinv d11) by (subst d11; apply vnote_d_r2_dinv; [exact LL11| exact OB10| exact DI10]).
      assert (MF11 : mf 1 d10 d11) by (subst d11; apply vnote_d_r2_mf; [exact LL11| exact PC10]).
      assert (PWS11 : pws c11 = pws c7) by (subst c11; unfold pws, vnote_vmc_f_r2; exact PWS10).
      assert (EH11 : d_h d11 = d_h Dt) by (subst d11; rewrite vnote_d_r2_h; exact EH10).
      pose proof (TRC _ _ MU11 WM11 CO10) as CO11. pose proof (TRB _ _ MU11 OUTB10) as OUTB11.
      (* ==== +0x2724: keep(V, K_ZBUF, sc_out, produced) (keep_cur_defO_stmt_r2: keep's post with the stream's cursors and their clear) ==== *)
      pose proof MC11 as (LA11 & LBL11 & errv11 & V11 & REL11 & WF11 & BAND11 & CH11 & SCR11 & HP11 & LR11 & AEF11 & SO11 & PAY11 & CFG11 & IB111 & IB211 & IB311 & ERR11 & UP11 & UR11 & MEMI11 & ST11 & AUX11).
      pose proof SCR11 as (_ & _ & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA11 & SCC11 & _ & _ & _).
      assert (IN2'L : In (p2', A2', 16400) (ac_lb F ++ LA11 ++ LBL11)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA11; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP11 IN2'L) as (E1' & E2' & E3' & E4' & E5'). cbn in E1', E2', E3', E4', E5'. hide_disj10.
      assert (EA2 : A2' = A2).
      { pose proof (proj1 (rw_cells_app psegs m11 _ [C8 (Z_to_bv 64 (A1' + 16))] [C8 (Z_to_bv 64 (A2' + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]) SCC11) as [_ X].
        pose proof (proj1 (rw_cells_app psegs m11 _ [C8 (Z_to_bv 64 (A2' + 16))] [C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]) X) as [Y _].
        replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1' + 16))])) with (PDSL_STATICS + 16) in Y by (cbn; clear; lia).
        pose proof (rw_cells_C8_lit_eq10 _ _ _ _ Y CO11 ltac:(clear - E1' E4' AH; lia) ltac:(clear - D1 D4' AH; lia)) as E. clear - E. lia. }
      subst A2'.
      rewrite (ret_pc_even P_DP_RET_MSG) by (unfold P_DP_RET_MSG; cbn; lia).
      apply implM_prefix10.
      eapply (dp_s9 _ (ac_sp F) (A2 + 16) _ m11 FR11 fc11); [clear - D1 D4' AH; lia| exact MEMI11| exact CO11|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (keep_cur_defO_stmt_r2 F d11 st11 m11 c11 LA11 LBL11 errv11 K_ZBUF (zr_output zr) (A2 + 16) (p2', A2, 16400) slot (zr_strm zr) ds' (Z.lor hnv 256) pv);
          [ exact AOK | exact V11 | exact REL11 | exact WF11 | exact BAND11 | exact CH11 | exact SCR11 | exact HP11 | exact LR11 | exact AEF11 | exact SO11 | exact PAY11 | exact CFG11
          | exact IB111 | exact IB211 | exact IB311 | exact ERR11 | exact UP11 | exact UR11 | exact MEMI11 | exact AUX11 | exact ST11 | exact DI11 | exact PC11
          | right; reflexivity | exact OUTB | clear - OUTR CAPR; zlenA; lia | exact OUTB11 | exact IN2'L | cbn; clear; lia
          | cbn; clear - OUTR CAPR; zlenA; lia | unfold P_DP_RET_KEEP; vm_compute; reflexivity | exact FRM11
          | exact SLT | rewrite nthN_nth, EH11, <- nthN_nth; exact NTHT | rewrite PWS11; exact PWST ]. }
      cbv beta. intros [] d12 st12 ms12 PO12.
      destruct PO12 as (ra12 & t012 & t112 & t212 & a012 & a112 & a212 & a312 & a412 & a512 & a612 & a712 & t312 & t412 & t512 & t612 & FR12 & fc12 & m12 & c12 & -> & FRM12
                        & MC12 & PR1112 & DI12 & MF12 & WV12 & (ni12 & ai12 & no12 & ao12 & CUR12) & CLR12).
      cbn [snd] in MC12, DI12, MF12, CLR12.
      (* ==== +0x2738: back from keep: the four cursors cleared ; s11 := the status table on rc + 5 ; the generic tail ==== *)
      rewrite (ret_pc_even P_DP_RET_KEEP) by (unfold P_DP_RET_KEEP; cbn; lia).
      pose proof CUR12 as (NI12 & AI12 & NO12 & AO12). rewrite ?Z.add_0_r in NI12.
      pose proof MC12 as (LA12 & LBL12 & errv12 & _ & _ & _ & BAND12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI12 & _ & _).
      destruct BAND12 as (af12 & rp12 & PC12).
      apply implM_prefix10.
      eapply (dp_s10 _ (ac_sp F) (zr_rc zr) pv (ac_k F) af12 rp12 _ _ _ _ m12 FR12 fc12);
        [lia| lia| exact PV0'| clear - PVT CE ALO; lia| exact RCR| exact MEMI12| exact PC12| exact NI12| exact AI12| exact NO12| exact AO12|].
      intros m13 y10' y18' MU13 WM13 MI13 NI13 AI13 NO13 AO13. apply evt_done.
      assert (MU13' : munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m12 m13).
      { eapply munch_weaken; [| exact MU13]. unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx. lia. }
      destruct (CLR12 m13 MU13' WM13 MI13
                  ltac:(unfold zs_curwR; rewrite ?Z.add_0_r; split; [exact NI13| split; [exact AI13| split; [exact NO13| exact AO13]]]))
        as [MC13 PR1113].
      (* ---- the model's ret ; the window, the scratch bands and the frame facts at the exit ---- *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (PR713 : presP F (winVP F) m7 m13).
      { eapply presP_trans; [exact PR8|]. eapply presP_trans; [exact PR9|]. eapply presP_trans; [exact PR10|].
        eapply presP_trans; [exact PR11| exact PR1113]. }
      assert (S0_13 : rw_cells psegs m13 (ac_sp F) [CB 80 scr]) by kpV10 S0_7 PR713.
      assert (SH_13 : rw_cells psegs m13 (ac_sp F + 264) [CB 8 hn0]) by kpV10 SH_7 PR713.
      assert (HN13 : rw_cells psegs m13 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by kpV10 HN7 PR713.
      assert (SH2_13 : rw_cells psegs m13 (ac_sp F + 288) [CB 232 h2]) by kpV10 SH2_7 PR713.
      assert (SB2_13 : rw_cells psegs m13 (ac_sp F + 1168) [CB 56 loc]) by kpV10 SB2_7 PR713.
      pose proof (pscratch_of10 F m13 scr hn0 _ h2 loc S0_13 SH_13 HN13 SH2_13 SB2_13) as PSCR13.
      assert (PRA13 : presP F (winArmP F) m m13)
        by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_arm10 F)| exact PR713]]).
      assert (MF012 : mf 10 d d12).
      { replace 10 with (6 + 1 + 1 + 1 + 1 + 0) by reflexivity.
        eapply mf_trans; [| exact MF12| lia| lia]. eapply mf_trans; [| exact MF11| lia| lia]. eapply mf_trans; [| exact MF10| lia| lia].
        eapply mf_trans; [| exact MF9| lia| lia]. eapply mf_trans; [exact MF0t| exact MF8| lia| lia]. }
      assert (AF13 : arm_frame d d12) by (eapply mf_arm_frame; [exact MF012| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= push_resO (zr_rc zr) <= 2) by (unfold push_resO; destruct (_ || _)%bool; lia).
      (* ==== the accounting ; the generic tail with s3 = the op index (put back from s10), s11 = the result ==== *)
      rewrite push_res_eqO.
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 10%N d d12 m m13 st12 c12 (push_resO (zr_rc zr)) AOK NOK NLE NSK RCB MC13 PSCR13 PRA13 DI12 AF13)
        as (WFC13 & V13 & MEMI13 & SP0 & SPB & PRM13 & TK).
      rewrite PKC.
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c12 FR12 fc12 WFC13 m13 10 (push_resO (zr_rc zr)));
        [lia| exact RCB| exact V13| exact PRM13| exact MEMI13|].
      eapply TK. exact FRM12.
  Qed.

  (** THE ARM, x form (11-15 dpush_O: arm_stmtP; the libc exit cells premise is not used) *)
  Theorem dpush_O : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N.
  Proof.
    unfold arm_stmtPx.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM XK.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn0 & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* ---- the model: split off the accounting; the arm's own step is op_def_push_r2 ---- *)
    apply implMD_bind_cps10.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 10%N d) with (zstepD 10%N d).
    rewrite Z10. unfold Op10_r2.op_def_push_r2.
    unfold arm_regsP. rewrite <- P_DP_ENTRY_arm. unfold wz in *.
    (* ---- the line band [SPF+280, SPF+520) as the hn word C8 @280 and CB 232 @288 ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SBw.
    (* ==== +0xeb0: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix10. eapply (dp_s0 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by (eapply pconsts_transport10; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_step10 F d d st m m1 _ c c AOK MI BAND1 MU1 WM1); try first [exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity].
      unfold wbelow. repeat constructor; cbn; lia. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 (winArmP F) (ac_sp F + 280) (ac_sp F + 288)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. lia. }
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (SH_1 : rw_cells psegs m1 (ac_sp F + 264) [CB 8 hn0]) by (eapply rw_cells_transport; [exact SBH| exact MU1| exact WM1| cbn; lia]).
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]).
    (* ==== want_def(V, &hn = SPF + 280) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, P_V_OFF, P_WANT_DEF_r2 in WDs.
      unfold P_DP_WANT_DEF.
      eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_DP_RET_WD) by (unfold P_DP_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2) by (eapply presP_weakenO; [exact (hn280_arm10 F)| exact PR2]).
    assert (PR02 : presP F (winArmP F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]) by kpW10 S0_1 PR2.
    assert (SH_2 : rw_cells psegs m2 (ac_sp F + 264) [CB 8 hn0]) by kpW10 SH_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 288) [CB 232 h2]) by kpW10 SH2_1 PR2.
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]) by kpW10 SB2_1 PR2.
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    (* ---- the model: t <- zget ---- *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* the statics' sc_in / sc_out cells (the scratch layer) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1) as (C1 & C2 & C3 & C4' & C5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2) as (D1 & D2 & D3 & D4' & D5).
    cbn in C1, C2, C3, C4', C5, D1, D2, D3, D4', D5. hide_disj10.
    assert (CIO : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] /\ rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { pose proof (proj1 (rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCC) as [X Y].
      pose proof (proj1 (rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      split; [exact X| exact Z']. }
    destruct CIO as [CI2 CO2].
    (* ==== +0xec0: s11 := 2 ; the three NULL tests ; stage_bytes(V, sc_in, 8192, K_RAW) ==== *)
    apply implM_prefix10.
    eapply (dp_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) m2 FR2 fc2); [exact PVR| clear - C1 C4' AH; lia| clear - D1 D4' AH; lia| exact MEMI2| exact CI2| exact CO2| | | |].
    - (* ===== want_def gave NULL: DSL_SKIP, the generic tail with s11 = 2 ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      pose proof (pscratch_of10 F m2 scr hn0 hw h2 loc S0_2 SH_2 HN2 SH2_2 SB2_2) as PSCR2.
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 10%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PR02 DI2 AF2)
        as (WFC2 & V2'' & MEMI2' & SP0 & SPB & PRM2 & TK).
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m2 10 DSL_SKIP);
        [lia| unfold DSL_SKIP; lia| exact V2''| exact PRM2| exact MEMI2'|].
      eapply TK. exact FRM2.
    - (* sc_in = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ C1. lia.
    - (* sc_out = NULL: impossible *)
      intros _ _ SZ. exfalso. clear - SZ D1. lia.
    - (* ===== the stream at pv: stage, the three bytes, the cursors, deflate, the scan, the lines, keep ===== *)
      intros PNZ _ _.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in HWE. subst hw.
      apply evt_done. cbn beta iota zeta.
      rewrite T1, T2. cbn [negb andb].
      assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
      (* ==== inb <- stage SC_IN K_RAW (sp = SPF, buffer 0 = sc_in) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A1 + 16) 0%nat K_RAW FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact CI2
          | clear - C1 C4' AH; lia | left; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBY & INB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P_DP_RET_STAGE) by (unfold P_DP_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      assert (NINR : 0 <= zlength inb <= 8192) by (pose proof (zlength_nonneg' inb); zlenA; lia).
      assert (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 80 scr]) by kpV10 S0_2 PR23.
      assert (SH_3 : rw_cells psegs m3 (ac_sp F + 264) [CB 8 hn0]) by kpV10 SH_2 PR23.
      assert (HN3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by kpV10 HN2 PR23.
      assert (SH2_3 : rw_cells psegs m3 (ac_sp F + 288) [CB 232 h2]) by kpV10 SH2_2 PR23.
      assert (SB2_3 : rw_cells psegs m3 (ac_sp F + 1168) [CB 56 loc]) by kpV10 SB2_2 PR23.
      assert (CI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact CI2| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - C1 C2 C3 C4' C5 CE ALO AL AH. ulia10. }
      assert (CO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact CO2| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - C1 C2 C3 C4' C5 CE ALO AL AH. ulia10. }
      (* ---- the model: oc <- dsl_bounded Lz SC_OUT ; fl <- dsl_choice 7, against the three inline bytes (dp3_simQ) ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st2 m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
      destruct PRE3 as (_ & _ & _ & _ & PL3 & PCFE3 & FEPL3 & _ & _).
      pose proof REL3 as (G1 & G2 & G3 & G4 & G5 & Grest).
      destruct (dp3 (mv_frame_end c3) (to_bytes (d_prog d3)) (mv_pc c3)) as [[[b0 b1] b2] pc3] eqn:EQ.
      pose proof (dp3_simQ hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as US. rewrite EQ in US. cbv beta iota in US.
      pose proof (bch_prstepO SC_OUT d3) as PS5.
      eapply (implMD_run_bind10 _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
      eapply (implMD_run_bind10 _ (choiceD 7)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      set (ocN := fst (boundedD SC_OUT d3)) in *. set (d4 := snd (boundedD SC_OUT d3)) in *.
      unfold choiceD. destruct (u8D d4) as [bch d5] eqn:EU5. cbn [fst snd N.eqb].
      cbn [fst snd] in US, PS5.
      destruct US as (OCV & BV & REL5 & WF5 & KD35 & B0R & B1R & B2R). subst bch.
      pose proof KD35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
      pose proof (prstep_mf _ _ PS5 PC3) as MF35.
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF35); pose proof (mf_fe _ _ _ MF35); lia).
      pose proof (prstep_dinv _ _ PS5 PC3 DI3) as DI5.
      assert (MF05 : mf 6 d d5).
      { replace 6 with (6 + 0 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF35| lia| lia]. }
      assert (FLR : 0 <= b2 mod 7 < 7) by (apply Z.mod_pos_bound; lia).
      assert (NTHN3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSN3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      assert (NTHN4 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E5H; exact NTHN3).
      assert (HPS4 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)) by (rewrite NTHN4; reflexivity).
      (* ---- the model past the reads: hd_get (no step) ; deflate (pure) ---- *)
      rewrite OCV.
      remember ((b0 + 256 * b1) mod 16385) as cap eqn:ECAP.
      assert (CAPR : 0 <= cap <= 16384) by (rewrite ECAP; pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)); lia).
      apply implMD_hd_get10O. cbv beta.
      rewrite (def_flushes_mod7O b2 B2R).
      lazymatch goal with |- context [deflate_gm ?g ?s ?cl ?f] => destruct (deflate_gm g s cl f) as [ds' zr] eqn:ECALL end.
      cbv beta iota zeta.
      assert (HN256 : 0 <= Z.lor hnv 256 < 2^64) by exact (lor256_u64O hnv HNR).
      set (Dt := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |})).
      assert (DIt : dinv Dt) by (unfold Dt; apply hstore_dinv; [exact DI5| reflexivity| unfold K_DEF; lia| exact HN256]).
      assert (MF0t : mf 6 d Dt) by (replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF05| unfold Dt; eapply hstore_mf0; exact MF05| lia| lia]).
      assert (NTHT : nthN slot (d_h Dt) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |})
        by (unfold Dt; rewrite d_h_sd_h10; apply nthN_set_nthN_same10; rewrite (vw_h_len _ WF5); lia).
      (* ==== +0xef8: s1 := n_in ; the three inline payload bytes ; s6 := s10 ; s10 := s3 ; the join +0x23b4 ==== *)
      apply implM_prefix10.
      eapply (dp_s2 _ (ac_sp F) _ c3 (to_bytes (d_prog d3)) m3 FR2 fc2);
        [ lia | lia | exact V3 | exact WFC3 | exact MEMI3
        | rewrite G1; unfold u8ro; exact PAY3
        | exact PL3
        | rewrite to_bytes_length in PL3; zlenA; clear - G1 PL3 PTOP3 CE ALO AL; lia
        | exact PCFE3 | exact FEPL3 | clear - NINR; zlenA; lia | ].
      intros m4 y12 y14. rewrite EQ. intros V4 MU4 WM4 MI4.
      set (c4 := set_pc c3 pc3) in *.
      assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_transport10; [exact BAND3| exact MU4| exact WM4| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
      assert (MC4 : MemInvPc librep hp F d5 st2 m4 c4).
      { eapply (minvc_step10 F d3 d5 st2 m3 m4 _ c3 c4 AOK MC3 BAND4 MU4 WM4);
          first [ exact MI4| exact ST4| exact REL5| exact WF5| exact V4| reflexivity| assumption
                | (unfold wbelow; repeat constructor; cbn; lia)]. }
      assert (PR34 : presP F (winArmP F) m3 m4).
      { eapply (presP_storeO F st2 (LA3 ++ LBL3) m3 m4 (winArmP F) (ac_sp F + 536) (ac_sp F + 544)); [exact HP3| exact AOK| lia| exact MU4| exact WM4|].
        intros a Ha. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. lia. }
      assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 80 scr]) by tr10 S0_3 MU4 WM4.
      assert (SH_4 : rw_cells psegs m4 (ac_sp F + 264) [CB 8 hn0]) by tr10 SH_3 MU4 WM4.
      assert (HN4 : rw_cells psegs m4 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by tr10 HN3 MU4 WM4.
      assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 288) [CB 232 h2]) by tr10 SH2_3 MU4 WM4.
      assert (SB2_4 : rw_cells psegs m4 (ac_sp F + 1168) [CB 56 loc]) by tr10 SB2_3 MU4 WM4.
      assert (CI4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))])
        by (eapply rw_cells_transport; [exact CI3| exact MU4| exact WM4| unfold PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
      assert (CO4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
        by (eapply rw_cells_transport; [exact CO3| exact MU4| exact WM4| unfold PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
      assert (INB4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB3| exact MU4|]. rewrite to_bytes_length. cbn. clear - NINR C1 C4' CE ALO AL. zlenA. lia. }
      (* ---- the stream at m4: its arena block, its four cursor cells ---- *)
      pose proof MC4 as (LA4 & LBL4 & errv4 & V4' & REL4 & WF4 & BAND4' & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MEMI4 & ST4' & AUX4).
      assert (PWSN4 : nthN slot (pws c4) 0 = pv) by (subst c4; exact PWSN3).
      destruct (def_slot_blk10 F d5 st2 m4 c4 LA4 LBL4 slot z ds HP4 LR4 SLT HPS4) as (sp1 & SA & St & INs4 & SB14 & SB24 & SA0 & SAT & SAI).
      rewrite PWSN4 in SB14, SB24.
      destruct (LibRepCur_def_cells_r2 F d5 st2 m4 c4 slot z ds AOK MC4 SLT HPS4) as (PV0' & PVT & (wni & wai & wno & wao & NI4 & AI4 & NO4 & AO4)).
      rewrite PWSN4 in PV0', PVT, NI4, AI4, NO4, AO4. rewrite Z.add_0_r in NI4.
      hide_disj10.
      (* the sc_in block at m4 is the scratch layer's last block (its statics cell is A1 + 16): apart from the stream's block *)
      pose proof SCR4 as (T14 & T24 & T34 & T44 & LA04 & yq1 & yq2 & yq3 & yq4 & Y1 & Y2 & Y3 & Y4 & yk1 & yk2 & yk3 & ELA4 & SCC4 & SK1 & SK2 & SK3).
      assert (IY1 : In (yq1, Y1, 8208) (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA4; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 IY1) as (Y11 & _ & _ & Y14 & _). cbn in Y11, Y14.
      assert (EY1 : Y1 = A1).
      { pose proof (proj1 (rw_cells_app psegs m4 _ [C8 (Z_to_bv 64 (Y1 + 16))] [C8 (Z_to_bv 64 (Y2 + 16)); C8 (Z_to_bv 64 (Y3 + 16)); C8 (Z_to_bv 64 (Y4 + 16))]) SCC4) as [X _].
        pose proof (rw_cells_C8_lit_eq10 _ _ _ _ X CI4 ltac:(clear - Y11 Y14 AH; lia) ltac:(clear - C1 C4' AH; lia)) as EX. clear - EX. lia. }
      subst Y1.
      pose proof (lib_scr_sep10 st2 (ac_lb F) LA4 LBL4 LA04 m4 _ _ _ _ (sp1, SA, St) (yq1, A1, 8208) HP4 ELA4 INs4 ltac:(right; right; left; reflexivity)) as SEPI.
      cbn [blk_addr blk_size fst snd] in SEPI. hide_disj10.
      (* ==== +0x23b4: cap = u16 mod 16385 ; the four cursors ; flush = flushes[fl] ; at deflate's entry ==== *)
      eapply (dp_s3 _ (ac_sp F) pv _ b0 b1 (b2 mod 7) (A1 + 16) (A2 + 16) wni wai wno wao m4 FR2 fc2);
        [ lia | clear - PVT AH; lia | exact FLR | exact B0R | exact B1R | exact MI4
        | unfold PDSL_STATICS; clear - SB14 SB24 SAI; ulia10
        | clear - C1 C4' AH; lia | clear - D1 D4' AH; lia | clear - NINR; zlenA; lia
        | exact CI4 | exact CO4 | exact NI4 | exact AI4 | exact NO4 | exact AO4 | ].
      intros m5 y12' y13' MU5 WM5 MI5 NI5 AI5 NO5 AO5.
      rewrite <- ECAP in AO5 |- *.
      assert (MU5w : munch [(pv, pv + 36)] m4 m5) by (eapply munch_weaken; [| exact MU5]; unfold sub_fp; cbn [outside]; intros x Hx; clear - Hx; lia).
      (* ---- the relation rides across the cursor stores (the cursor law, LibRepCur_def_frame_r2) ---- *)
      assert (MC5 : MemInvPc librep hp F d5 st2 m5 c4).
      { eapply (LibRepCur_def_frame_r2 F d5 st2 m4 m5 c4 slot z ds (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 cap)
                  AOK MC4 SLT HPS4); [| exact WM5| exact MI5|].
        - rewrite PWSN4. unfold cur_ivlsR. eapply munch_weaken; [| exact MU5]. unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx. lia.
        - rewrite PWSN4. unfold zs_curwR. rewrite Z.add_0_r. split; [exact NI5| split; [exact AI5| split; [exact NO5| exact AO5]]]. }
      assert (PR45 : presP F (winArmP F) m4 m5)
        by (eapply (presP_blk10 F st2 LA4 LBL4 m4 m5 (sp1, SA, St) pv (pv + 36)); [exact HP4| exact AOK| apply in_lib_arena; exact INs4| cbn; lia| cbn; lia| exact MU5w| exact WM5]).
      assert (S0_5 : rw_cells psegs m5 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact S0_4| exact MU5w| exact WM5| cbn; clear - SB14 SB24 SAT SAI CE ALO AL PVT; ulia10]).
      assert (SH_5 : rw_cells psegs m5 (ac_sp F + 264) [CB 8 hn0]) by (eapply rw_cells_transport; [exact SH_4| exact MU5w| exact WM5| cbn; clear - SB14 SB24 SAT SAI CE ALO AL PVT; ulia10]).
      assert (HN5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN4| exact MU5w| exact WM5| cbn; clear - SB14 SB24 SAT SAI CE ALO AL PVT; ulia10]).
      assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_4| exact MU5w| exact WM5| cbn; clear - SB14 SB24 SAT SAI CE ALO AL PVT; ulia10]).
      assert (SB2_5 : rw_cells psegs m5 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB2_4| exact MU5w| exact WM5| cbn; clear - SB14 SB24 SAT SAI CE ALO AL PVT; ulia10]).
      assert (CI5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))])
        by (eapply rw_cells_transport; [exact CI4| exact MU5w| exact WM5| unfold PDSL_STATICS; cbn; clear - SB14 SB24 SAI; ulia10]).
      assert (CO5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
        by (eapply rw_cells_transport; [exact CO4| exact MU5w| exact WM5| unfold PDSL_STATICS; cbn; clear - SB14 SB24 SAI; ulia10]).
      assert (INB5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB4| exact MU5w|]. rewrite to_bytes_length. cbn. clear - NINR SEPI SB14 SB24. zlenA. ulia10. }
      (* ==== deflate(s, flush) (the arm-level deflate site, sp = SPF) ==== *)
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5m & WF5m & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      rewrite <- PWSN4.
      eapply (deflate_push_site_r2 F d5 st2 m5 c4 LA5 LBL5 errv5 slot z ds hnv inb cap (b2 mod 7) (A1 + 16) (A2 + 16));
        [ exact AOK
        | unfold MemInvPcNL; repeat (split; [assumption|]); assumption
        | exact LR5 | exact DI5 | exact SLT | exact NTHN4 | exact CI5 | exact CO5 | clear - C1 C4' AH; lia | clear - D1 D4' AH; lia
        | rewrite PWSN4; unfold zs_curwR; rewrite Z.add_0_r; split; [exact NI5| split; [exact AI5| split; [exact NO5| exact AO5]]]
        | exact INB5 | exact IBY | clear - NINR; lia | exact CAPR | clear - FLR; lia
        | reflexivity | reflexivity | unfold P_DP_RET_DEFLATE; vm_compute; reflexivity | exact FRM2
        | ].
      intros m6 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' fc6. rewrite ECALL. cbv beta iota.
      intros FRM6 RCR CONR OUTR OUTB MNL6 LR6 CUR6 OUT6 CI6 CO6 PR56.
      rewrite PWSN4 in CUR6 |- *.
      change (librep m6 Dt (pws c4) LA5 LBL5) in LR6.
      destruct MNL6 as (V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
      assert (PR56a : presP F (winArmP F) m5 m6) by (eapply presP_weakenO; [exact (none_arm10 F)| exact PR56]).
      assert (S0_6 : rw_cells psegs m6 (ac_sp F) [CB 80 scr]) by kpN10 S0_5 PR56.
      assert (SH_6 : rw_cells psegs m6 (ac_sp F + 264) [CB 8 hn0]) by kpN10 SH_5 PR56.
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by kpN10 HN5 PR56.
      assert (SH2_6 : rw_cells psegs m6 (ac_sp F + 288) [CB 232 h2]) by kpN10 SH2_5 PR56.
      assert (SB2_6 : rw_cells psegs m6 (ac_sp F + 1168) [CB 56 loc]) by kpN10 SB2_5 PR56.
      (* ==== +0x241c: back from deflate: s2 := rc ; the scan's registers (hn | DEF_USED, 16 slots, the first n word) ==== *)
      rewrite (ret_pc_even P_DP_RET_DEFLATE) by (unfold P_DP_RET_DEFLATE; cbn; lia).
      eapply (dp_s4 _ (ac_sp F) hnv (Z_to_bv 64 (zr_rc zr)) m6 FR2 fc6); [lia| lia| exact HNR| exact MEMI6| exact HN6|].
      (* ---- the relation step of the handle scan: no earlier K_DEF slot holds the word pv ---- *)
      pose proof (u8_pre_ofA hp F d5 st2 m6 c4 LA5 LBL5 AOK V6 REL6 WF6 CH6 HP6 IB16 IB26 IB36) as (WFC6 & _ & _ & _).
      set (e'' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |}) in *.
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5) h_empty) = h_kind e'' -> nthN j (pws c4) 0 <> pv).
      { intros j Hj Hk E.
        pose proof REL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
        pose proof (hs_rel_nth hp _ _ (N.to_nat j) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF6); lia)) as RJ.
        rewrite nthN_nth, pws_nthP in E.
        destruct (nth (N.to_nat j) (mv_h c4) (0, 0, 0)) as [[kj pj] nj] eqn:ECJ. cbn in RJ, E. destruct RJ as (_ & HPJ & _ & _). subst pj.
        destruct (h_p (nth (N.to_nat j) (d_h d5) h_empty)) as [oj|] eqn:EOJ.
        - assert (EJ : nthN j (d_h Dt) h_empty = nthN j (d_h d5) h_empty).
          { unfold Dt. rewrite d_h_sd_h10, !nthN_nth, set_nthN_set_nth, nth_set_nth_other by lia. reflexivity. }
          apply (LR_WORDS_APART m6 Dt (pws c4) LA5 LBL5 j slot LR6 ltac:(lia) SLT ltac:(lia)).
          + rewrite EJ, nthN_nth, EOJ. discriminate.
          + rewrite NTHT. cbn. discriminate.
          + rewrite PWSN4, nthN_nth, pws_nthP, ECJ. reflexivity.
        - apply (proj1 (LR_HP_NONE pv)) in HPJ. clear - HPJ PVP. lia. }
      destruct (hsetP_rel hp (ac_pay F) (ac_cfg F) d5 c4 slot e'' pv (Z.lor hnv 256) REL6 WF6 WFC6 SLT
                  PWSN4 ltac:(rewrite NTHN4; reflexivity) FIRST
                  ltac:(unfold e''; cbn [h_n]; reflexivity) ltac:(unfold e''; cbn [h_p]; apply LR_HP_SOME; exact PVP) PVR HN256
                  ltac:(unfold e''; cbn [h_kind]; unfold K_DEF; lia)) as (EH & REL7 & WFC7 & PWS7).
      change (h_kind e'') with 3 in EH, REL7, WFC7, PWS7.
      change (sd_h d5 (set_nthN slot (d_h d5) e'')) with Dt in REL7.
      (* ==== +0x2430: the K_DEF handle scan as inlined in arm 10, to its join +0x26a0 ==== *)
      replace (ac_sp F + 728) with (ac_sp F + 520 + 208) by lia.
      eapply (hsetP_2430 _ (ac_sp F + 520) c4 pv (Z.lor hnv 256) m6 FR2 fc6);
        [ exact V6 | exact WFC6 | exact MEMI6 | exact PVR | exact HN256 | lia | unfold VSIZE; clear - AAB AB47; lia | ].
      intros h12 h13 h14 h15 m7 MU7 WM7 MI7 V7. rewrite EH in V7.
      set (c7 := hset_cP c4 slot 3 pv (Z.lor hnv 256)) in *.
      assert (LRh : librep m6 Dt (pws c7) LA5 LBL5) by (rewrite PWS7; exact LR6).
      assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; lia]).
      assert (BAND7 : PCONSTS_any F m7) by (eapply pconsts_transport10; [exact BAND6| exact MU7| exact WM7| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (MC7 : MemInvPc librep hp F Dt st2 m7 c7).
      { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d5 Dt st2 m6 m7 _ c4 c7 LA5 LBL5 errv5);
          try first [ exact V6 | exact REL6 | exact WF6 | exact CH6 | exact SCR6 | exact HP6 | exact AEF6 | exact SO6 | exact PAY6 | exact CFG6
                    | exact IB16 | exact IB26 | exact IB36 | exact ERR6 | exact UP6 | exact UR6 | exact AUX6 | exact AOK | exact BAND7 | exact MU7 | exact WM7 | exact MI7
                    | exact ST7 | exact V7 | exact REL7 | exact (di_wf _ DIt) | exact LRh ].
        all: try (unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: try (subst c7; unfold hset_cP; reflexivity).
        all: unfold Dt; reflexivity. }
      assert (PR67 : presP F (winArmP F) m6 m7).
      { eapply (presP_storeO F st2 (LA5 ++ LBL5) m6 m7 (winArmP F) (ac_sp F + 520 + 192) (ac_sp F + 520 + 576)); [exact HP6| exact AOK| lia| exact MU7| exact WM7|].
        intros a Ha. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. lia. }
      assert (S0_7 : rw_cells psegs m7 (ac_sp F) [CB 80 scr]) by tr10 S0_6 MU7 WM7.
      assert (SH_7 : rw_cells psegs m7 (ac_sp F + 264) [CB 8 hn0]) by tr10 SH_6 MU7 WM7.
      assert (HN7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by tr10 HN6 MU7 WM7.
      assert (SH2_7 : rw_cells psegs m7 (ac_sp F + 288) [CB 232 h2]) by tr10 SH2_6 MU7 WM7.
      assert (SB2_7 : rw_cells psegs m7 (ac_sp F + 1168) [CB 56 loc]) by tr10 SB2_6 MU7 WM7.
      assert (PWST : nthN slot (pws c7) 0 = pv) by (rewrite PWS7; exact PWSN4).
      (* the cursors deflate left, sc_out's bytes and the statics' sc_out cell at m7 (the scan wrote V's handle band only) *)
      assert (T67 : forall A cs, rw_cells psegs m6 A cs -> A + Z.of_nat (cells_size cs) <= ac_lo F -> rw_cells psegs m7 A cs).
      { intros A cs H HX. eapply rw_cells_transport; [exact H| exact MU7| exact WM7| cbn; clear - HX ALO; lia]. }
      pose proof CUR6 as (NI6 & AI6 & NO6 & AO6).
      pose proof (T67 _ _ AI6 ltac:(cbn; clear - PVT CE; lia)) as AI7.
      pose proof (T67 _ _ AO6 ltac:(cbn; clear - PVT CE; lia)) as AO7.
      assert (CO7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
        by (eapply rw_cells_transport; [exact CO6| exact MU7| exact WM7| unfold PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
      assert (OUT7 : bytes_at psegs m7 (A2 + 16) (to_bytes (zr_output zr))).
      { eapply bytes_at_transport; [exact OUT6| exact MU7|]. rewrite to_bytes_length. cbn. clear - OUTR CAPR D1 D4' CE ALO AL. zlenA. lia. }
      assert (PR07 : presP F (winArmP F) m m7).
      { eapply presP_trans; [exact PR02|].
        eapply presP_trans; [eapply presP_weakenO; [exact (winVP_arm10 F)| exact PR23]|].
        eapply presP_trans; [exact PR34|].
        eapply presP_trans; [exact PR45|].
        eapply presP_trans; [exact PR56a| exact PR67]. }
      (* ==== +0x26a0 .. the exit: dpush_tail10 ==== *)
      eapply (dpush_tail10 F d m st2 d5 m7 c7 slot zr ds' hnv cap (b2 mod 7) pv A2 inb scr hn0 h2 loc FR2 fc6);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC7 | exact PR07 | exact S0_7 | exact SH_7 | exact HN7 | exact SH2_7 | exact SB2_7
        | exact SLT | exact NTHT | exact PWST | exact AI7 | exact AO7 | exact CO7 | exact OUT7 | exact D1 | exact D4' | exact D5
        | exact HNR | exact RCR | exact PV0' | exact PVT | exact OUTR | exact CAPR | exact NINR | exact CONR | exact FLR | exact OUTB | exact MF0t | exact DIt | exact FRM6 ].
  Qed.
End Arm10.
(* The xB form P_A10_stmt (           ,       ArmBud_r2.arm_stmtPxB_of BudKeepC.PSd 10 LR_PSD dpush_O BK10 BKK10) is the top
   file P_A10_top.v, published when D17b/DslSpec/BudKeepC and sites/LibRepBud_r2 build in       (the     's word of       ). *)
