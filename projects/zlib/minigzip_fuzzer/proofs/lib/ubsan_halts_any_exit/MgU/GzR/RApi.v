(** * MgU.GzR.RApi — gzread (zlib 1.4 gzread.c) on minigzip_fuzzer's UBSan image MU: the machine segments
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    (      , 2026-11-12: after the plain 1.4 GzR/RApi (       , 2026-11-07), on MU's code; the 1.3.1 text here was
           's, H-ubsan U5 (a))

    1.4's entry test: NULL, a state not reading, or a serious error ([err] neither Z_OK nor Z_BUF_ERROR) with no
    stall ([again = 0]) and nothing buffered ([x.have = 0]) is refused; past it a stall is cleared by
    gz_error(state, Z_OK, NULL) (which keeps again).
    gzread at 0x208f4 (frame 48: s3, s2, s1, s0, ra; s0 = the state, s1 = the result, where the plain image has them
    the other way round; UBSan checks the state 8-aligned, [HAal]): [gzr_null], [gzr_refused] (-1); [gzr_unstall]
    (gz_error(Z_OK)), [gzr_after_unst] and [gzr_toread] (gz_read(state, buf, len)); after it [gzr_got] (the count),
    [gzr_got0] (0 bytes: 0, or -1 after a serious error), [gzr_stall] (0 bytes with again set: __errno_location;
    the rest of that arm is not walked, as on the plain image).  [len] is below 2^31, so the (int)len < 0 arm never
    runs.  minigzip links no gzfread / gzgetc.
    The head is [RLook.glk_hd] (again and junk as words). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad RLook RFetch RRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_RDAPI : Z := (symaddr Symbols.Ubsan.s_gzread).
Definition PC_GZR_UNST : Z := (symaddr (Symbols.Ubsan.s_gzread + 0x7c)%Z).   (* return from gz_error(Z_OK) in gzread *)
Definition PC_GZR_RET : Z := (symaddr (Symbols.Ubsan.s_gzread + 0x90)%Z).    (* return from gz_read in gzread *)
Definition PC_GZR_ERRNO : Z := (symaddr (Symbols.Ubsan.s_gzread + 0xbc)%Z).  (* return from __errno_location *)
Definition PC_GZR_STRERR : Z := (symaddr (Symbols.Ubsan.s_gzread + 0xd0)%Z). (* return from strerror *)
Definition PC_GZR_ERR : Z := (symaddr (Symbols.Ubsan.s_gzread + 0xe4)%Z).    (* return from gz_error(Z_ERRNO) *)
Definition GI_ERRNO : Z := (symaddr Symbols.Ubsan.s____errno_location).
Definition GI_STRERROR : Z := (symaddr Symbols.Ubsan.s_strerror).

(** Branches on a signed compare of nonnegative values (the plain GzR/RRead's). *)
Local Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [exfalso; lia | clear K].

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
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2^63.
Hypothesis HAal : A mod 8 = 0.

Lemma gzr_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_RDAPI. carve_frame 48%nat STK.
  do 8 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** Refused by 1.4's entry test: -1. *)
Lemma gzr_refused : forall (have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos mode ag err) -> - 2^31 <= mode < 2^31 -> - 2^31 <= err < 2^31 ->
  - 2^31 <= ag < 2^31 -> 0 <= have < 2^31 -> api_refused mode err ag have -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Hm He Hg Hh HN MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI. carve_frame 48%nat STK.
  do 8 zs. br_false. do 3 zs. rewrite ?HAl7. br_false. do 4 zs.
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
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 ag err) -> - 2^31 <= err < 2^31 -> - 2^31 <= ag < 2^31 -> ag <> 0 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j,
               ms' = MS (mkR (wz PC_GZR_UNST) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz A) (wz 0)
                             (wz 0) a3 a4 a5 a6 a7 (wz buf) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
               /\ stk usegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells usegs m' A (hd have nxt pos 7247 ag err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH He Hg Hg0 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI, PC_GZR_UNST, GZ_ERROR_FN. carve_frame 48%nat STK.
  do 8 zs. br_false. do 3 zs. rewrite ?HAl7. br_false. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [br_true|br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0]; [br_true| br_false; do 2 zs; br_true]].
  all: do 2 zs; br_false; do 6 zs.
  all: apply evt_done; do 14 eexists; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_error returned: gz_read(state, buf, len). *)
Lemma gzr_after_unst : forall (len buf : Z)
    (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= len < 2^31 ->
  evt usegs (fun ms' => ms' = MS (mkR (wz PC_GZR_RET) sp gp tp t0 t1 t2 (wz A) s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7
                                      (wz buf) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_RD) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GZR_UNST) sp gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz len) s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz PC_GZR_UNST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HL.
  unfold PC_GZR_UNST, PC_GZR_RET, GZ_RD. do 3 zs. br_false_s. do 2 zs.
  apply evt_done. reflexivity.
Qed.

(** Past the test with no stall: the frame pushed, gz_read(state, buf, len). *)
Lemma gzr_toread : forall (len buf have nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> 0 <= have < 2^31 ->
  (err = 0 \/ err = -5 \/ have <> 0) -> 0 <= len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j,
               ms' = MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz A) (wz buf)
                             (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_RD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
               /\ stk usegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells usegs m' A (hd have nxt pos 7247 0 err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH He Hh Hok HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI, PC_GZR_RET, GZ_RD. carve_frame 48%nat STK.
  do 8 zs. br_false. do 3 zs. rewrite ?HAl7. br_false. do 4 zs. br_false. do 3 zs.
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
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1' x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  0 < got < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz got) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1' (wz got) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HG MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GZR_RET. do 3 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** gz_read returned 0 with no stall: 0, or -1 after a serious error. *)
Lemma gzr_got0 : forall (have nxt pos err : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1' x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if (err =? 0) || (err =? -5) then 0 else -1))
                             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1' (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH He MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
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
    (sp gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos 7247 ag err) -> (err = 0 \/ err = -5) -> ag <> 0 -> - 2^31 <= ag < 2^31 ->
  evt usegs (fun ms' => exists s1 a0 a1,
               ms' = MS (mkR (wz PC_GZR_ERRNO) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4
                             a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GI_ERRNO) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1' (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom usegs)).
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

End Api.
