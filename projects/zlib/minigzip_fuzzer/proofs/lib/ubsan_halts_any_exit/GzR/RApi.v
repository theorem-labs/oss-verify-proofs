(** * GzR.RApi — gzread, gzfread, gzgetc and gzgetc_ (zlib 1.4 gzread.c) on gzio_fuzzer's plain image: the machine
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
    segments (       , 2026-11-07; the 1.4 walk in place of the relocated 1.3.1 text)

    1.4's entry test (each of the four): NULL, a state not reading, or a serious error ([err] neither Z_OK nor
    Z_BUF_ERROR) with no stall ([again = 0]) and nothing buffered ([x.have = 0]) is refused; past it a stall is cleared
    by gz_error(state, Z_OK, NULL) (which keeps again).
    - gzread at 0x1e530 (frame 48: s3, s2, s1, s0, ra; s0 = the result): [gzr_null], [gzr_notread], [gzr_blocked]
      (-1); [gzr_unstall] (gz_error(Z_OK)), [gzr_after_unst] and [gzr_toread] (gz_read(state, buf, len)); after it
      [gzr_got] (the count), [gzr_got0] (0 bytes: 0, or -1 after a serious error), [gzr_stall] (0 bytes with again
      set: __errno_location, then [gzr_errno] strerror, [gzr_strerr] gz_error(Z_ERRNO, msg), [gzr_err_ret] -1).  [len]
      is below 2^31, so the (int)len < 0 arm never runs.
    - gzfread at 0x1e9a0 (frame 48 pushed after the entry test): [gzf_null], [gzf_notread], [gzf_blocked] (0);
      [gzf_unstall] / [gzf_after_unst] and [gzf_togo] to [PC_GZF_GO]; there [gzf_size0] (size = 0: 0), [gzf_zero]
      (size * nitems = 0: 0), [gzf_toread] (gz_read(state, buf, size * nitems); the overflow test passes, the product
      being below 2^31); [gzf_after] (got / size).
    - gzgetc at 0x1fab8, gzgetc_ at 0x1f7cc (the same code; frame 32 pushed after the entry test, the byte cell at
      15(sp)): [ggc_null], [ggc_notread], [ggc_blocked] (-1); [ggc_unstall] / [ggc_after_unst] and [ggc_togo] to the
      body at B + 0x60; [ggc_fast] (a byte pending in out), [ggc_toread] (gz_read(state, sp + 15, 1)); [ggc_after]
      (the byte, or -1 for nothing read).
    The head is [RLook.glk_hd] (again and junk as words) wherever the code reads again; the mode test alone reads
    the head's mode word ([GzRel.gz_head]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import RLook RFetch RRead.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_RDAPI : Z := (symaddr Symbols.Plain.s_gzread).
Definition PC_GZR_UNST : Z := (symaddr (Symbols.Plain.s_gzread + 0x70)%Z).   (* return from gz_error(Z_OK) in gzread *)
Definition PC_GZR_RET : Z := (symaddr (Symbols.Plain.s_gzread + 0x88)%Z).    (* return from gz_read in gzread *)
Definition PC_GZR_ERRNO : Z := (symaddr (Symbols.Plain.s_gzread + 0xb4)%Z).  (* return from __errno_location *)
Definition PC_GZR_STRERR : Z := (symaddr (Symbols.Plain.s_gzread + 0xbc)%Z). (* return from strerror *)
Definition PC_GZR_ERR : Z := (symaddr (Symbols.Plain.s_gzread + 0xd0)%Z).    (* return from gz_error(Z_ERRNO) *)
Definition GZ_FREAD : Z := (symaddr (Symbols.Plain.s_inflate + 0x4c4)%Z).
Definition PC_GZF_UNST : Z := (symaddr (Symbols.Plain.s_inflate + 0x610)%Z).   (* return from gz_error(Z_OK) in gzfread *)
Definition PC_GZF_GO : Z := (symaddr (Symbols.Plain.s_inflate + 0x620)%Z).     (* gzfread past the stall clear: the size tests *)
Definition PC_GZF_RET : Z := (symaddr (Symbols.Plain.s_inflate + 0x538)%Z).    (* return from gz_read in gzfread *)
Definition GZ_GETC : Z := (symaddr (Symbols.Plain.s_inflate + 0x560)%Z).
Definition GZ_GETC_ : Z := (symaddr (Symbols.Plain.s_inflate + 0x274)%Z).      (* gzgetc_: the same code *)
Definition GI_ERRNO : Z := (symaddr Symbols.Plain.s____errno_location).
Definition GI_STRERROR : Z := (symaddr Symbols.Plain.s_strerror).

(** 64-bit divu of in-range values. *)
Lemma rap_divu : forall a b : Z, 0 <= a < 2^64 -> 0 < b < 2^64 -> mul_div M_DIVU (wz a) (wz b) = wz (a / b).
Proof.
  intros a b Ha Hb. unfold mul_div. rewrite (unsigned_lit b) by lia.
  replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (H1 : 0 <= a / b) by (apply Z.div_pos; lia).
  assert (H2 : a / b <= a) by (apply Z.div_le_upper_bound; nia).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

(** All ones or anything: all ones. *)
Lemma rap_lor_m1 : forall c x, c = 18446744073709551615 -> 0 <= x < 2^64 -> wz (Z.lor c x) = wz (-1).
Proof.
  intros c x -> Hx.
  assert (E : Z.lor 18446744073709551615 x = 18446744073709551615).
  { change 18446744073709551615 with (Z.ones 64).
    apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec.
    destruct (Z_lt_le_dec n 64) as [L|L].
    - rewrite Z.ones_spec_low by lia. reflexivity.
    - rewrite Z.ones_spec_high by lia. cbn [orb].
      destruct (Z.eq_dec x 0) as [->|Nx]; [apply Z.testbit_0_l|].
      apply Z.bits_above_log2; [lia|].
      pose proof (proj1 (Z.log2_lt_pow2 x 64 ltac:(lia)) (proj2 Hx)). lia. }
  rewrite E. apply bv_eq. vm_compute. reflexivity.
Qed.

(** gzgetc's frame: the byte gz_read gets at 15(sp) apart. *)
Lemma rap_split16 : forall m a j (s0 r : word), rw_cells psegs m a [CB 16 j; C8 s0; C8 r] ->
  exists j1 b, rw_cells psegs m a [CB 15 j1; C1 b; C8 s0; C8 r].
Proof.
  intros m a j s0 r [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [Hl _].
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 j]]]]]]]]]]]]]]]]];
    try discriminate Hl.
  exists [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14], b15. split; [split|].
  - cbn. repeat constructor.
  - exact Hb.
  - exact Hw.
Qed.

(** mulhu of a product below 2^31: no overflow. *)
Lemma rap_mulhu0 : forall a b, 0 <= a -> 0 <= b -> a * b < 2^31 -> Z.b2z (0 <? Z.shiftr (a * b) 64) = 0.
Proof.
  intros a b Ha Hb Hab. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by nia. reflexivity.
Qed.

(** The four entry words of 1.4's test as a disjunction: refused iff not reading, or a serious error with no stall
    and nothing buffered. *)
Definition api_refused (mode err ag have : Z) : Prop :=
  mode <> 7247 \/ (err <> 0 /\ err <> -5 /\ ag = 0 /\ have = 0).

Section Api.
Variables (A lo : Z).
Variables (fd path size want inp outp direct jk how start eof past level strategy reset skip msg : Z).
Variables (pa pd pad1 : list byte).

Local Notation hd have nxt pos mode ag err :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2^63.

(* ------------------------------------------------------------------------- *)
(* gzread                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma gzr_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold GZ_RDAPI. carve_frame 48%nat STK.
  do 8 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** Refused by 1.4's entry test: -1. *)
Lemma gzr_refused : forall (have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos mode ag err) -> - 2^31 <= mode < 2^31 -> - 2^31 <= err < 2^31 ->
  - 2^31 <= ag < 2^31 -> 0 <= have < 2^31 -> api_refused mode err ag have -> mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Hm He Hg Hh HN MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI. carve_frame 48%nat STK.
  do 8 zs. br_false. do 4 zs.
  destruct (Z.eq_dec mode 7247) as [Em|Em].
  - destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]. subst ag have.
    br_false. do 3 zs. br_false. zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
  - br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** Past the test with a stall: the frame pushed, gz_error(state, Z_OK, NULL). *)
Lemma gzr_unstall : forall (len buf have nxt pos ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos 7247 ag err) -> - 2^31 <= err < 2^31 -> - 2^31 <= ag < 2^31 -> ag <> 0 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j,
               ms' = MS (mkR (wz PC_GZR_UNST) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (-1)) (wz A) (wz A) (wz 0)
                             (wz 0) a3 a4 a5 a6 a7 (wz buf) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
               /\ stk psegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells psegs m' A (hd have nxt pos 7247 ag err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH He Hg Hg0 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI, PC_GZR_UNST, GZ_ERROR_FN. carve_frame 48%nat STK.
  do 8 zs. br_false. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [br_true|br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0]; [br_true| br_false; do 2 zs; br_true]].
  all: do 2 zs; br_false; do 6 zs.
  all: apply evt_done; do 14 eexists; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_error returned: gz_read(state, buf, len). *)
Lemma gzr_after_unst : forall (len buf : Z)
    (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= len < 2^31 ->
  evt psegs (fun ms' => ms' = MS (mkR (wz PC_GZR_RET) sp gp tp t0 t1 t2 s0 (wz A) (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7
                                      (wz buf) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_RD) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GZR_UNST) sp gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz len) s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz PC_GZR_UNST) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HL.
  unfold PC_GZR_UNST, PC_GZR_RET, GZ_RD. do 4 zs. br_false. do 2 zs.
  apply evt_done. reflexivity.
Qed.

(** Past the test with no stall: the frame pushed, gz_read(state, buf, len). *)
Lemma gzr_toread : forall (len buf have nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> 0 <= have < 2^31 ->
  (err = 0 \/ err = -5 \/ have <> 0) -> 0 <= len < 2^31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j,
               ms' = MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (-1)) (wz A) (wz A) (wz buf)
                             (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_RD) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
               /\ stk psegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells psegs m' A (hd have nxt pos 7247 0 err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH He Hh Hok HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI, PC_GZR_RET, GZ_RD. carve_frame 48%nat STK.
  do 8 zs. br_false. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [br_true|br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0];
    [br_true| assert (Hh0 : have <> 0) by (destruct Hok as [E|[E|E]]; [contradiction| contradiction| exact E]);
              br_false; do 2 zs; br_false; do 2 zs; br_false]].
  all: do 2 zs; br_true; zs; br_false_s; do 2 zs.
  all: apply evt_done; do 14 eexists; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_read returned [got <> 0]: gzread returns it. *)
Lemma gzr_got : forall (got : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0' x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  0 < got < 2^31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz got) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' (wz A) (wz got) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HG MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PC_GZR_RET. do 3 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** gz_read returned 0 with no stall: 0, or -1 after a serious error. *)
Lemma gzr_got0 : forall (have nxt pos err : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0' x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if (err =? 0) || (err =? -5) then 0 else -1))
                             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' (wz A) (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH He MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GZR_RET. do 3 zs. br_false. do 2 zs.
  destruct (Z.eq_dec err 0) as [E0|N0].
  - subst err. br_true. do 2 zs. br_true. do 9 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
  - br_false. do 3 zs. destruct (Z.eq_dec err (-5)) as [E5|N5].
    + subst err. br_false. do 2 zs. br_true. do 9 zs. release_frame FR STK (bv_unsigned sp). zs.
      apply evt_done. do 15 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
    + br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
      rewrite (proj2 (Z.eqb_neq err 0) N0), (proj2 (Z.eqb_neq err (-5)) N5). cbn [orb].
      apply evt_done. do 15 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** gz_read returned 0 with err Z_OK / Z_BUF_ERROR and a stall: __errno_location. *)
Lemma gzr_stall : forall (have nxt pos ag err : Z)
    (sp gp tp t0 t1 t2 s0' a1 a2 a3 a4 a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hd have nxt pos 7247 ag err) -> (err = 0 \/ err = -5) -> ag <> 0 -> - 2^31 <= ag < 2^31 ->
  evt psegs (fun ms' => exists s0 a0 a1,
               ms' = MS (mkR (wz PC_GZR_ERRNO) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4
                             a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GI_ERRNO) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' (wz A) (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH He Hg0 Hg.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GZR_RET, PC_GZR_ERRNO, GI_ERRNO. do 3 zs. br_false. do 2 zs.
  destruct He as [-> | ->].
  - br_true. do 2 zs. br_false. zs.
    apply evt_done. do 3 eexists. reflexivity.
  - br_false. do 3 zs. br_false. do 2 zs. br_false. zs.
    apply evt_done. do 3 eexists. reflexivity.
Qed.

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: gzf_null cut (17 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: gzf_notread cut (29 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: gzf_zero cut (26 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: gzf_to_read cut (31 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: gzf_after cut (21 lines) *)

(* ------------------------------------------------------------------------- *)
(* gzgetc, gzgetc_                                                           *)
(* ------------------------------------------------------------------------- *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: ggc_null cut (11 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: ggc_notread cut (20 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: ggc_fast cut (28 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: ggc_to_read cut (30 lines) *)

(*         minigzip S1: minigzip links no gzfread / gzgetc / gzgetc_: ggc_after cut (28 lines) *)

End Api.
