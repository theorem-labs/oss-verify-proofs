(** * MgU.GzR.RDecompG — gz_decomp (zlib 1.4 gzread.c l.187-247) on minigzip_fuzzer's UBSan image MU (0x2136c): the
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    machine segments of every path, on any content (      , 2026-11-12: made from the plain 1.4 GzR/RDecomp14
    (       , 2026-11-07) with MU's pcs and UBSan's checks: the state 8-aligned at entry ([HAal]); in the tail
    next_out - have neither wraps nor turns null, so [gdc_tail] takes [had - ao < no]; MU keeps -2 in s8 and 2 in s9)

    gz_decomp's frame is 96 bytes: ra, s0 .. s9. s0 = state, s1 = the last result (0 at entry), s2 = &strm, s3 = had
    (avail_out at entry), s4 .. s9 = -1, -3, -4, 1, -2, 2 (gz_avail's failure, Z_DATA_ERROR, Z_MEM_ERROR, Z_STREAM_END,
    Z_STREAM_ERROR, Z_NEED_DICT).  Every path leaves through the tail ([PC_GDC_TAIL]), which stores x.have / x.next
    and computes the result from s1:
    - [gdc_entry]: the frame pushed and s0 .. s9 set, to the loop head;
    - at the head: [gdc_head_avail] (avail_in = 0: gz_avail), [gdc_head_inflate] (else: inflate(strm, 0));
    - after gz_avail: [gdc_avail_m1] (-1: s1 = state->err, to the tail), [gdc_eoi_again] (avail_in still 0 and again:
      to the tail), [gdc_eoi_err] (avail_in still 0, no again: gz_error(state, Z_BUF_ERROR, "unexpected end of file"),
      returning to the tail), [gdc_avail_go] (input: inflate);
    - after inflate ([gdc_infl_ret]): s1 = its result, junk = 0 if any output; then by the result:
      [gdc_rc_corrupt] (Z_STREAM_ERROR / Z_NEED_DICT), [gdc_rc_mem], [gdc_rc_data] (strm->msg or "compressed data
      error"): gz_error, returning to the tail; [gdc_rc_trail] (Z_DATA_ERROR with junk = 1: trailing garbage, how =
      LOOK, eof = 1, avail_in = 0, s1 = 0, to the tail); [gdc_rc_loop] (avail_out <> 0 and not Z_STREAM_END: the head
      again); [gdc_rc_done] (else: the tail);
    - [gdc_tail]: x.have = had - avail_out, x.next = next_out - x.have; Z_STREAM_END: junk = 0, how = LOOK, 0; else
      0 if s1 = 0, -1 otherwise; the frame popped. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad RAvail RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GDC_DECOMP : Z := (symaddr Symbols.Ubsan.s_gz_decomp).
Definition PC_GDC_HEAD : Z := (symaddr (Symbols.Ubsan.s_gz_decomp + 0x60)%Z).      (* if (strm->avail_in == 0 && gz_avail(state) == -1) *)
Definition PC_GDC_AVAIL_RET : Z := (symaddr (Symbols.Ubsan.s_gz_decomp + 0x70)%Z).
Definition PC_GDC_INFL_RET : Z := (symaddr (Symbols.Ubsan.s_gz_decomp + 0x88)%Z).
Definition PC_GDC_CLASS : Z := (symaddr (Symbols.Ubsan.s_gz_decomp + 0x98)%Z).     (* after the junk store: classify inflate's result *)
Definition PC_GDC_TAIL : Z := (symaddr (Symbols.Ubsan.s_gz_decomp + 0x140)%Z).      (* also every gz_error call's return *)
Definition GDC_INFLATE : Z := (symaddr Symbols.Ubsan.s_inflate).
Definition GDC_MSG_EOF : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x18)%Z).      (* "unexpected end of file" *)
Definition GDC_MSG_CORRUPT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x16b)%Z).  (* "internal error: inflate stream corrupt" *)
Definition GDC_MSG_DATA : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x342)%Z).     (* "compressed data error" *)
Definition GDC_MSG_OOM : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z).      (* "out of memory" *)

(** A signed compare of two signed-range words. *)
Lemma gdc_signed_wz : forall a, - 2 ^ 63 <= a < 2 ^ 63 -> bv_signed (wz a) = a.
Proof.
  intros a H. rewrite zb_signed, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  destruct (Z_lt_le_dec a 0) as [N|P].
  - rewrite <- (Z.mod_add a 1) by lia. rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec0 (a + 1 * 2 ^ 64) (2 ^ 63)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec0 a (2 ^ 63)); lia.
Qed.

Lemma gdc_lts_wz : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_lts. rewrite !gdc_signed_wz by lia. reflexivity. Qed.

(** The tail's [seqz a0, s1; addi a0, a0, -1]: 0 when s1 = 0, -1 otherwise. *)
Lemma gdc_res : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  wz (Z.b2z (r mod 18446744073709551616 <? 1) + -1) = wz (if r =? 0 then 0 else -1).
Proof.
  intros r H. destruct (Z.eq_dec r 0) as [->|N]; [reflexivity|].
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact N).
  replace (r mod 18446744073709551616 <? 1) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

(** UBSan's null-result check on `next_out - have`: (next_out <> 0) xor (next_out = have) is 1. *)
Lemma gdc_nullchk : forall no h, 0 < no -> 0 <= h -> h <> no ->
  Z.lxor (Z.b2z (0 <? no)) (Z.b2z (Z.lxor no h <? 1)) = 1.
Proof.
  intros no h Hno Hh Hne.
  replace (0 <? no) with true by (symmetry; apply Z.ltb_lt; exact Hno).
  assert (Hx : Z.lxor no h <> 0).
  { intros E. apply Hne. symmetry. exact (proj1 (Z.lxor_eq_0_iff no h) E). }
  assert (Hx0 : 0 <= Z.lxor no h).
  { apply (proj2 (Z.lxor_nonneg no h)). split; intros _; [exact Hh| apply Z.lt_le_incl; exact Hno]. }
  replace (Z.lxor no h <? 1) with false.
  2: { symmetry. apply Z.ltb_ge. destruct (Z.lxor no h); [contradiction| apply (Pos2Z.pos_le_pos 1), Pos.le_1_l| exfalso; apply Hx0; reflexivity]. }
  reflexivity.
Qed.

Section Decomp.
Variables (A lo had : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct ag start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti to : Z) (zp1 zp2 : list byte).

Local Notation head have nxt jk how eof :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis Hhad : 0 <= had < 2 ^ 31.
Hypothesis HAal : A mod 8 = 0.

(** gz_decomp's frame: the callee-saved registers it pushed (the low 8 bytes unused). *)
Local Notation frm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The register file in the loop: s0 = state, [s1v] the last result, s2 = &strm, s3 = had, s4 .. s9 the codes. *)
Local Notation DR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4))
       (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6).

(** Entry: the frame pushed, s0 .. s9 set, to the loop head. *)
Lemma gdc_entry : forall (have nxt jk how eof ni ain no : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no had) ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m' j,
               ms' = MS (DR ra (wz (bv_unsigned sp + -96)) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz 0) s10 s11
                            t3 t4 t5 t6)
                        F (wz PC_GDC_HEAD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -96) (frm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -96)
               /\ rw_cells usegs m' A (head have nxt jk how eof) /\ rw_cells usegs m' (A + 136) (zpub ni ain no had)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GDC_DECOMP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo, HA63. unfold glk_hd in GH. unfold zs_head in ZP.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GDC_DECOMP, PC_GDC_HEAD. carve_frame 96%nat STK.
  do 15 zs. rewrite ?HAl7. br_false. do 9 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The head with avail_in = 0: gz_avail(state). *)
Lemma gdc_head_avail : forall (ni no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (A + 136) (zpub ni 0 no ao) -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11
                                     t3 t4 t5 t6) F (wz GZ_AVAIL) fc None m (seg_rom usegs))
    (MS (DR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F (wz PC_GDC_HEAD) fc None m
        (seg_rom usegs)).
Proof.
  intros until m. intros ZP MI. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GDC_HEAD, PC_GDC_AVAIL_RET, GZ_AVAIL.
  do 2 zs. br_false. do 2 zs.
  apply evt_done. reflexivity.
Qed.

(** The head with avail_in <> 0: inflate(strm, Z_NO_FLUSH). *)
Lemma gdc_head_inflate : forall (ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (A + 136) (zpub ni ain no ao) -> 0 < ain < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz (A + 136)) (wz 0) a2 a3 a4 a5 a6 a7 s1v
                                     s10 s11 t3 t4 t5 t6) F (wz GDC_INFLATE) fc None m (seg_rom usegs))
    (MS (DR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F (wz PC_GDC_HEAD) fc None m
        (seg_rom usegs)).
Proof.
  intros until m. intros ZP HN MI. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GDC_HEAD, PC_GDC_INFL_RET, GDC_INFLATE.
  do 2 zs. br_true. do 3 zs.
  apply evt_done. reflexivity.
Qed.

(** gz_avail returned -1: s1 = state->err, to the tail. *)
Lemma gdc_avail_m1 : forall (have nxt jk how eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz err)
                                                s10 s11 t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Herr MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GDC_AVAIL_RET, PC_GDC_TAIL.
  zs. br_true. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_avail returned 0, avail_in still 0, again set: to the tail (no error). *)
Lemma gdc_eoi_again : forall (have nxt jk how eof ni no ao : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni 0 no ao) ->
  ag <> 0 -> - 2 ^ 31 <= ag < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v
                                                s10 s11 t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hag Hagr MI. unfold glk_hd in GH. unfold zs_head in ZP.
  unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GDC_AVAIL_RET, PC_GDC_TAIL.
  zs. br_false. do 2 zs. br_true. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_avail returned 0, avail_in still 0, no again: gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which
    returns to the tail. *)
Lemma gdc_eoi_err : forall (have nxt jk how eof ni no ao : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni 0 no ao) ->
  ag = 0 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_TAIL) sp t0 t1 t2 (wz A) (wz (-5)) (wz GDC_MSG_EOF)
                                     a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_ERROR_FN) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hag MI. subst ag. unfold glk_hd in GH. unfold zs_head in ZP.
  unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GDC_AVAIL_RET, PC_GDC_TAIL, GZ_ERROR_FN, GDC_MSG_EOF.
  zs. br_false. do 2 zs. br_true. do 2 zs. br_false. do 5 zs.
  apply evt_done. reflexivity.
Qed.

(** gz_avail returned 0 and there is input: inflate. *)
Lemma gdc_avail_go : forall (ni ain no ao : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (A + 136) (zpub ni ain no ao) -> 0 < ain < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz (A + 136)) (wz 0) a2 a3 a4 a5 a6 a7 s1v
                                     s10 s11 t3 t4 t5 t6) F (wz GDC_INFLATE) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_AVAIL_RET) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ZP HN MI. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GDC_AVAIL_RET, PC_GDC_INFL_RET, GDC_INFLATE.
  zs. br_false. do 2 zs. br_false. do 3 zs.
  apply evt_done. reflexivity.
Qed.

(** inflate returned [rc] with avail_out [ao]: s1 = rc; any output (ao < had) clears junk; to the classification. *)
Lemma gdc_infl_ret : forall (rc have nxt jk how eof ni ain no ao : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  - 2 ^ 31 <= rc < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists m', ms' = MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) (wz ao) a2 a3 a4 a5 a6 a7
                                                (wz rc) s10 s11 t3 t4 t5 t6) F (wz PC_GDC_CLASS) fc None m'
                                         (seg_rom usegs)
               /\ rw_cells usegs m' A (head have nxt (if ao <? had then 0 else jk) how eof)
               /\ rw_cells usegs m' (A + 136) (zpub ni ain no ao)
               /\ munch [(A, A + GZ_OFF_STRM)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_INFL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hrc Hao MI.
  pose proof (munch_refl [(A, A + GZ_OFF_STRM)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_OFF_STRM in MU.
  unfold PC_GDC_INFL_RET, PC_GDC_CLASS.
  do 3 zs. destruct (Z_lt_le_dec ao had) as [LT|GE].
  - br_false. zs. replace (ao <? had) with true by (symmetry; apply Z.ltb_lt; exact LT).
    apply evt_done. eexists. split; [reflexivity|].
    split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true. replace (ao <? had) with false by (symmetry; apply Z.ltb_ge; exact GE).
    apply evt_done. eexists. split; [reflexivity|].
    split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Z_STREAM_ERROR or Z_NEED_DICT: gz_error(state, Z_STREAM_ERROR, "internal error: ..."), returning to the tail. *)
Lemma gdc_rc_corrupt : forall (rc ao : Z)
    (sp t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  (rc = 2 \/ rc = -2) -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_TAIL) sp t0 t1 t2 (wz A) (wz (-2)) (wz GDC_MSG_CORRUPT)
                                     a3 a4 a5 a6 a7 (wz rc) s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_ERROR_FN) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) (wz ao) a2 a3 a4 a5 a6 a7 (wz rc) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Hrc MI. unfold PC_GDC_CLASS, PC_GDC_TAIL, GZ_ERROR_FN, GDC_MSG_CORRUPT.
  destruct Hrc as [-> | ->].
  - zs. rewrite gdc_lts_wz by lia. br_true. zs. br_false. zs. br_true. do 6 zs. apply evt_done. reflexivity.
  - zs. rewrite gdc_lts_wz by lia. br_true. zs. br_true. do 6 zs. apply evt_done. reflexivity.
Qed.

(** Z_MEM_ERROR: gz_error(state, Z_MEM_ERROR, "out of memory"), s1 = -4, returning to the tail. *)
Lemma gdc_rc_mem : forall (ao : Z)
    (sp t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_TAIL) sp t0 t1 t2 (wz A) (wz (-4)) (wz GDC_MSG_OOM)
                                     a3 a4 a5 a6 a7 (wz (-4)) s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_ERROR_FN) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz (-4)) (wz ao) a2 a3 a4 a5 a6 a7 (wz (-4)) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GDC_CLASS, PC_GDC_TAIL, GZ_ERROR_FN, GDC_MSG_OOM.
  zs. rewrite gdc_lts_wz by lia. br_false. zs. br_true. do 7 zs. apply evt_done. reflexivity.
Qed.

(** Z_DATA_ERROR with junk <> 1: gz_error(state, Z_DATA_ERROR, strm->msg or "compressed data error"), s1 = -3. *)
Lemma gdc_rc_data : forall (have nxt jk how eof ao P : Z)
    (sp t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> jk <> 1 -> - 2 ^ 31 <= jk < 2 ^ 31 ->
  rw_cells usegs m (A + 184) [C8 (wz P)] -> 0 <= P < 2 ^ 63 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_TAIL) sp t0 t1 t2 (wz A) (wz (-3))
                                     (wz (if P =? 0 then GDC_MSG_DATA else P)) a3 a4 a5 a6 a7 (wz (-3)) s10 s11
                                     t3 t4 t5 t6)
                                 F (wz GZ_ERROR_FN) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz (-3)) (wz ao) a2 a3 a4 a5 a6 a7 (wz (-3)) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Hj Hjr CM HP MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GDC_CLASS, PC_GDC_TAIL, GZ_ERROR_FN, GDC_MSG_DATA.
  zs. rewrite gdc_lts_wz by lia. br_false. zs. br_false. zs. br_false. zs.
  do 3 zs. br_true. do 2 zs.
  destruct (Z.eq_dec P 0) as [-> | HN].
  - br_false. do 7 zs. apply evt_done. reflexivity.
  - br_true. do 5 zs. replace (P =? 0) with false by (symmetry; apply Z.eqb_neq; exact HN).
    apply evt_done. reflexivity.
Qed.

(** Z_DATA_ERROR with junk = 1: trailing garbage; s1 = 0, how = LOOK, eof = 1, avail_in = 0; to the tail. *)
Lemma gdc_rc_trail : forall (have nxt how eof ni ain no ao : Z)
    (sp t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt 1 how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m' a0 a1, ms' = MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 0)
                                                     s10 s11 t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m'
                                              (seg_rom usegs)
               /\ rw_cells usegs m' A (head have nxt 1 LOOK 1)
               /\ rw_cells usegs m' (A + 136) (zpub ni 0 no ao)
               /\ munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz (-3)) (wz ao) a2 a3 a4 a5 a6 a7 (wz (-3)) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP MI.
  pose proof (munch_refl [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_OFF_STRM, ZSTREAM_PUB in MU.
  unfold PC_GDC_CLASS, PC_GDC_TAIL, LOOK.
  zs. rewrite gdc_lts_wz by lia. br_false. zs. br_false. zs. br_false. zs.
  do 3 zs. br_false. do 5 zs.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Another result, not Z_STREAM_END, with avail_out <> 0: the head again (s1 = the result). *)
Lemma gdc_rc_loop : forall (rc ao : Z)
    (sp t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  - 2 ^ 31 <= rc < 2 ^ 31 -> rc <> 2 -> rc <> -2 -> rc <> -3 -> rc <> -4 -> rc <> 1 -> 0 < ao < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) (wz ao) a2 a3 a4 a5 a6 a7 (wz rc) s10
                                     s11 t3 t4 t5 t6) F (wz PC_GDC_HEAD) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) (wz ao) a2 a3 a4 a5 a6 a7 (wz rc) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Hr H2 H2' H3 H4 H1 Hao MI.
  unfold PC_GDC_CLASS, PC_GDC_HEAD.
  destruct (Z_lt_dec (-3) rc) as [LT|GE].
  - zs. rewrite gdc_lts_wz by lia. br_true. zs. br_false. zs. br_false. zs. br_false. zs. br_true.
    apply evt_done. reflexivity.
  - zs. rewrite gdc_lts_wz by lia. br_false. zs. br_false. zs. br_true. zs. br_false. zs. br_true.
    apply evt_done. reflexivity.
Qed.

(** Another result with Z_STREAM_END or avail_out = 0: to the tail (s1 = the result). *)
Lemma gdc_rc_done : forall (rc ao : Z)
    (sp t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  - 2 ^ 31 <= rc < 2 ^ 31 -> rc <> 2 -> rc <> -2 -> rc <> -3 -> rc <> -4 -> (rc = 1 \/ ao = 0) -> 0 <= ao < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) (wz ao) a2 a3 a4 a5 a6 a7 (wz rc) s10
                                     s11 t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom usegs))
    (MS (DR (wz PC_GDC_INFL_RET) sp t0 t1 t2 (wz rc) (wz ao) a2 a3 a4 a5 a6 a7 (wz rc) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Hr H2 H2' H3 H4 H1 Hao MI.
  unfold PC_GDC_CLASS, PC_GDC_TAIL.
  destruct (Z_lt_dec (-3) rc) as [LT|GE].
  - zs. rewrite gdc_lts_wz by lia. br_true. zs. br_false. zs. br_false.
    destruct (Z.eq_dec ao 0) as [E0|N0].
    + subst ao. zs. br_true. apply evt_done. reflexivity.
    + assert (E1 : rc = 1) by (destruct H1; [assumption| contradiction]). subst rc.
      zs. br_false. zs. br_false. zs. apply evt_done. reflexivity.
  - assert (E0 : ao = 0) by (destruct H1; [lia| assumption]). subst ao.
    zs. rewrite gdc_lts_wz by lia. br_false. zs. br_false. zs. br_true. zs. br_true.
    apply evt_done. reflexivity.
Qed.

(** The tail: x.have = had - avail_out, x.next = next_out - x.have; Z_STREAM_END: junk = 0, how = LOOK, 0; else 0
    when s1 = 0 and -1 otherwise; the saved registers back and the frame popped. *)
Lemma gdc_tail : forall (r have nxt jk how eof ni ain no ao : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  0 <= ao <= had -> 0 <= no < 2 ^ 63 -> had - ao < no -> - 2 ^ 31 <= r < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if r =? 1 then 0 else if r =? 0 then 0 else -1))
                             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head (had - ao) (no - (had - ao)) (if r =? 1 then 0 else jk)
                                         (if r =? 1 then LOOK else how) eof)
               /\ rw_cells usegs m' (A + 136) (zpub ni ain no ao)
               /\ munch [(A, A + GZ_OFF_STRM)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp))
    (MS (DR ra' (wz (bv_unsigned sp + -96)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) s10 s11 t3 t4 t5 t6) F
        (wz PC_GDC_TAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP Hao Hno Hle Hr MI.
  pose proof (munch_refl [(A, A + GZ_OFF_STRM)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_OFF_STRM in MU.
  unfold PC_GDC_TAIL, LOOK.
  do 7 zs. rewrite ?(Z.mod_small (had - ao) 4294967296) by lia. br_false.
  do 5 zs. rewrite ?(Z.mod_small (had - ao) 4294967296) by lia.
  rewrite (gdc_nullchk no (had - ao)) by lia. br_false.
  do 4 zs. rewrite ?(Z.mod_small (had - ao) 4294967296) in GH by lia.
  destruct (Z.eq_dec r 1) as [-> | N1].
  - br_false. do 4 zs. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
  - br_true. replace (r =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1).
    do 2 zs. rewrite (gdc_res r Hr).
    do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

End Decomp.
