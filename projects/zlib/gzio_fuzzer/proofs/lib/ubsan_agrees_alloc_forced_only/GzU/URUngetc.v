(* SPDX-License-Identifier: MIT *)
(** * GzU.URUngetc — U4: gzungetc (zlib 1.3.1 gzread.c) on gzio_fuzzer's UBSan image, the machine segments

    Rewritten from GzRU/RUngetc for the UBSan code, which differs in its blocks:
    - the 32-byte frame saves ra, s0 and s1 only ([ugun_frame]: 8 bytes below them are not written);
    - in the body a0 holds the character and a1 the state; across a call s0 / s1 hold them (gz_look: s0 = the
      character, s1 = the state; gz_skip: s0 = the state, s1 = the character);
    - gz_skip is a function of its own: the seek arm calls it ([ugun_j2_seek], [ugun_after_skip_*]) where the plain
      build inlines its loop;
    - the mode is tested before the gz_look arm (a state that is not reading returns -1 either way);
    - UBSan's checks: the state's alignment after the NULL test (from [A mod 16 = 0]); in the push, out + 2 size
      and x.next (wrap, NULL, NULL + n), and x.pos - 1 (signed).  Each trap is closed by [UTrap.utrap_close].
    The segments: [ugun_null], [ugun_notread], [ugun_to_look], [ugun_entry_j1], [ugun_after_look]; at J1 (the
    error test, 0x18a18) [ugun_j1_bad], [ugun_j1_ok]; at J2 (the seek test, 0x18a28) [ugun_j2_noseek_neg],
    [ugun_j2_noseek], [ugun_j2_seek]; after gz_skip [ugun_after_skip_neg], [ugun_after_skip_err],
    [ugun_after_skip_ok]; at J3 (the push, 0x18a64) [ugun_j3_empty], [ugun_j3_full] / [ugun_after_err],
    [ugun_j3_insert] (x.next is not out, so the slide at 0x18b10 does not run). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RLook RFetch RDecomp14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzRU Require Import RUngetc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGiPcs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition UGZ_UNGETC : Z := 0x18ca0.
Definition UGUN_J1 : Z := 0x18cf4.        (* the entry test; gz_look's return *)
Definition UGUN_J2 : Z := 0x18d14.        (* past the entry test: the stall test *)
Definition UGUN_SK : Z := 0x18d2c.        (* the skip test; gz_error(Z_OK)'s return *)
Definition UPC_GUN_SKIP : Z := 0x18d3c.   (* return from gz_skip *)
Definition UGUN_EXIT : Z := 0x18d4c.      (* past the skip: c < 0 ? *)
Definition UGUN_PUSH : Z := 0x18d50.      (* the push *)
Definition UPC_GUN_ERR : Z := 0x18d8c.    (* return from gz_error(Z_DATA_ERROR) *)


Section Ungetc.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct jk how ag start eof level strategy reset err msg : Z).
Variables (pa pd pad1 : list byte).

Local Notation head have nxt pos past skip :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
          msg pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.

(** UBSan's checks: the trap on the branch's taken side ([br_trap]), or on its other side ([br_trap2]). *)
Local Ltac br_trap := let K := fresh "K" in if_cases K; br_norm K; [utrap_close K | clear K].
Local Ltac br_trap2 := let K := fresh "K" in if_cases K; br_norm K; [clear K | utrap_close K].

(** gzungetc's frame: s2, s1, s0, ra. *)
Definition ugun_frame (m : mem) (sp ra s0 s1 s2 : word) : Prop :=
  rw_cells usegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra].

(** In the body at [pc]: s0 = the state, s1 = the character [cw], s2 = [s2v]; the frame and the stack below it;
    [P] of the memory, written only inside [W]. *)
Definition ugun_body (W : list (Z * Z)) (pc : Z) (cw s2v : word) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
                  s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom usegs)
    /\ ugun_frame m' sp ra s0 s1 s2 /\ stk usegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** At a callee's entry from gzungetc: return address [ret], arguments a0..a2 as [args] says. *)
Definition ugun_at (W : list (Z * Z)) (ret pc : Z) (args : word -> word -> word -> Prop) (cw s2v : word) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
                  s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom usegs)
    /\ args a0 a1 a2
    /\ ugun_frame m' sp ra s0 s1 s2 /\ stk usegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** gzungetc's return with result [r]. *)
Definition ugun_ret (W : list (Z * Z)) (r : Z) (P : mem -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ P m'.

Ltac ugun_start W :=
  let MU := fresh "MU" in let WM := fresh "WM" in
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MU; pose proof (wmono_refl usegs m) as WM
  end.

(** The return path: mv a0, s2; ra / s0 / s1 / s2 back, the frame popped. *)
Ltac ugun_pop FR STK sp :=
  do 5 zs; release_frame FR STK (bv_unsigned sp); zs; zs.

Ltac ugun_ret_done :=
  apply evt_done; unfold ugun_ret; do 15 eexists; split; [reflexivity|].

Ltac ugun_body_done FR STK :=
  apply evt_done; unfold ugun_body; do 17 eexists; split; [reflexivity|];
  split; [exact FR|]; split; [exact STK|].

Ltac ugun_at_done FR STK :=
  apply evt_done; unfold ugun_at; do 16 eexists; split; [reflexivity|];
  split; [repeat split; reflexivity|]; split; [exact FR|]; split; [exact STK|].

(** [sb] of a byte into the out buffer [U] at index [IDX]: the store, then [U] updated. *)
Ltac ugun_sb U IDX :=
  let SOK := fresh "SOK" in
  lazymatch type of U with u8arr _ ?mm ?Aa ?bs =>
    pose proof (u8arr_store_ok usegs mm Aa bs IDX _ U ltac:(lia) eq_refl) as SOK end;
  step;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
    lazymatch type of U with u8arr _ _ ?Aa ?bs =>
      replace (write_to_mem mm a (le1 v)) with (write_to_mem mm (wa (Aa + IDX)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      let U' := fresh "U" in
      pose proof (u8arr_write usegs mm Aa bs IDX (Z_to_bv 8 (bv_unsigned v)) U ltac:(lia)) as U'
    end
  end;
  clear U; store_done; try clear SOK.

(** [sext.w] of x.have (loaded by [lwu]): x.have itself. *)
Lemma ugun_swrap_id : forall v, 0 <= v < 2^31 -> bv_swrap 32 v mod 18446744073709551616 = v.
Proof using.
  intros v Hv. unfold bv_swrap, bv_wrap. replace (bv_half_modulus 32) with 2147483648 by reflexivity.
  replace (bv_modulus 32) with 4294967296 by reflexivity.
  rewrite (Z.mod_small (v + 2147483648) 4294967296) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Ltac br_wtrue := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gun_swrap2, ?ugun_swrap_id in K by lia;
  [clear K | exfalso; lia].
Ltac br_wfalse := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gun_swrap2, ?ugun_swrap_id in K by lia;
  [exfalso; lia | clear K].

(* ------------------------------------------------------------------------- *)
(* Entry                                                                     *)
(* ------------------------------------------------------------------------- *)

(** file = NULL: -1 (the frame is pushed and popped first). *)
Lemma ugun_null : forall (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [(lo, bv_unsigned sp)] (-1) (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_UNGETC) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros STK LO1 SP63 MI. ugun_start [(lo, bv_unsigned sp)].
  unfold UGZ_UNGETC. carve_frame 32%nat STK.
  do 6 zs. zs; br_true. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** Not a read state: -1. *)
Lemma ugun_notread : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  - 2^31 <= mode < 2^31 -> mode <> GZ_READ ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [(lo, bv_unsigned sp)] (-1) (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_UNGETC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HM NR MI. ugun_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in NR.
  unfold UGZ_UNGETC. carve_frame 32%nat STK.
  do 6 zs. zs; br_false. do 3 zs. zs; br_trap. do 3 zs. zs; br_true. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** A fresh read state: gz_look(state), returning to the entry test. *)
Lemma ugun_to_look : forall (nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 nxt pos past skip) ->
  mode = GZ_READ -> how = LOOK ->
  mem_inv usegs m ->
  evt usegs (ugun_at [(lo, bv_unsigned sp)] UGUN_J1 GZ_LOOK (fun a0 _ _ => a0 = wz A) cw (wz (-1))
               (fun m' => rw_cells usegs m' A (head 0 nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_UNGETC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH EM EH MI. ugun_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode how. unfold GZ_READ, LOOK in GH.
  unfold UGZ_UNGETC, GZ_LOOK. carve_frame 32%nat STK.
  do 6 zs. zs; br_false. do 3 zs. zs; br_trap. do 3 zs. zs; br_false. do 1 zs. zs; br_false. do 1 zs. zs; br_false. do 2 zs.
  apply evt_done. unfold ugun_at. do 16 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd, GZ_READ, LOOK; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A read state that is not fresh: on to the entry test. *)
Lemma ugun_entry_j1 : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  mode = GZ_READ -> - 2^31 <= how < 2^31 -> - 2^31 <= have < 2^31 -> (how <> LOOK \/ have <> 0) ->
  mem_inv usegs m ->
  evt usegs (ugun_body [(lo, bv_unsigned sp)] UGUN_J1 cw (wz (-1)) (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_UNGETC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH EM HH HV NF MI. ugun_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode. unfold GZ_READ in GH. unfold LOOK in NF.
  unfold UGZ_UNGETC, UGUN_J1. carve_frame 32%nat STK.
  do 6 zs. zs; br_false. do 3 zs. zs; br_trap. do 3 zs. zs; br_false. do 1 zs.
  destruct (Z.eq_dec how 0) as [E0|E0].
  - assert (have <> 0) by (destruct NF; [contradiction| assumption]).
    zs; br_false. do 1 zs. zs; br_true.
    ugun_body_done FR STK. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs; br_true.
    ugun_body_done FR STK. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The entry test, the stall clear and the skip test                         *)
(* ------------------------------------------------------------------------- *)

(** The entry test passes: err is Z_OK or Z_BUF_ERROR, or a stall, or an output buffer; on to the stall test. *)
Lemma ugun_j1_go : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  - 2^31 <= err < 2^31 -> - 2^31 <= ag < 2^31 -> - 2^31 <= size < 2^31 ->
  (err = Z_OK \/ err = Z_BUF_ERROR \/ ag <> 0 \/ size <> 0) ->
  mem_inv usegs m ->
  evt usegs (ugun_body [] UGUN_J2 cw x18 (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_J1) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH HE HG HS OK MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in OK.
  unfold UGUN_J1, UGUN_J2. do 2 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5];
    [zs; br_true
    | zs; br_false; destruct (Z.eq_dec err 0) as [E0|N0];
      [zs; br_true
      | zs; br_false; do 1 zs; destruct (Z.eq_dec ag 0) as [G0|G0];
        [assert (size <> 0) by (destruct OK as [E|[E|[E|E]]]; [contradiction|contradiction|contradiction|exact E]);
         zs; br_false; do 1 zs; zs; br_false
        | zs; br_true]]].
  all: ugun_body_done FR STK.
  all: split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** The entry test refuses (a serious error, no stall, no output buffer): -1. *)
Lemma ugun_j1_refused : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  - 2^31 <= err < 2^31 -> err <> Z_OK -> err <> Z_BUF_ERROR -> ag = 0 -> size = 0 ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [] (-1) (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_J1) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH HE N0 N5 G0 S0 MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in N0, N5. subst ag size.
  unfold ugun_frame in FR. unfold UGUN_J1.
  do 2 zs. zs; br_false. zs; br_false. do 1 zs. zs; br_false. do 1 zs. zs; br_true. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** No stall: on to the skip test. *)
Lemma ugun_j2_noag : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) -> ag = 0 ->
  mem_inv usegs m ->
  evt usegs (ugun_body [] UGUN_SK cw x18 (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_J2) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH G0 MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst ag.
  unfold UGUN_J2, UGUN_SK. do 1 zs. zs; br_true.
  ugun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A stall: gz_error(state, Z_OK, NULL), returning to the skip test. *)
Lemma ugun_j2_unst : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) -> - 2^31 <= ag < 2^31 -> ag <> 0 ->
  mem_inv usegs m ->
  evt usegs (ugun_at [] UGUN_SK GZ_ERROR_FN (fun a0 a1 a2 => a0 = wz A /\ a1 = wz 0 /\ a2 = wz 0) cw x18
               (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_J2) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH HG G0 MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UGUN_J2, UGUN_SK, GZ_ERROR_FN. do 1 zs. zs; br_false. do 4 zs.
  ugun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** No skip pending: on to the exit. *)
Lemma ugun_sk_none : forall (have nxt pos past : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past 0) ->
  mem_inv usegs m ->
  evt usegs (ugun_body [] UGUN_EXIT cw x18 (fun m' => rw_cells usegs m' A (head have nxt pos past 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_SK) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UGUN_SK, UGUN_EXIT. do 1 zs. zs; br_true.
  ugun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A skip pending: gz_skip(state). *)
Lemma ugun_sk_call : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) -> - 2^63 <= skip < 2^63 -> skip <> 0 ->
  mem_inv usegs m ->
  evt usegs (ugun_at [] UPC_GUN_SKIP GZ_SKIP_PC_U (fun a0 _ _ => a0 = wz A) cw x18
               (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_SK) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH HK NS MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UGUN_SK, GZ_SKIP_PC_U. do 1 zs. zs; br_false. do 2 zs.
  ugun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_skip returned, c < 0: -1. *)
Lemma ugun_after_skip_neg : forall (P : mem -> Prop) (c : Z) (a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> - 2^31 <= c < 0 -> mem_inv usegs m ->
  evt usegs (ugun_ret [] (-1) P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GUN_SKIP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 HP HC MI. ugun_start (@nil (Z * Z)).
  unfold ugun_frame in FR. unfold UPC_GUN_SKIP. zs; br_strue. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact HP].
Qed.

(** gz_skip returned -1, c >= 0: -1. *)
Lemma ugun_after_skip_err : forall (P : mem -> Prop) (c : Z) 
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> 0 <= c < 2^31 -> mem_inv usegs m ->
  evt usegs (ugun_ret [] (-1) P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GUN_SKIP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 HP HC MI. ugun_start (@nil (Z * Z)).
  unfold ugun_frame in FR. unfold UPC_GUN_SKIP. zs; br_sfalse. do 1 zs. zs; br_false. do 1 zs. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact HP].
Qed.

(** gz_skip returned 0, c >= 0: on to the push. *)
Lemma ugun_after_skip_ok : forall (P : mem -> Prop) (c : Z) (x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> 0 <= c < 2^31 -> mem_inv usegs m ->
  evt usegs (ugun_body [] UGUN_PUSH (wz c) x18 P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GUN_SKIP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 HP HC MI. ugun_start (@nil (Z * Z)).
  unfold UPC_GUN_SKIP, UGUN_PUSH. zs; br_sfalse. do 1 zs. zs; br_true.
  ugun_body_done FR STK. split; [exact HP|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The exit, c < 0: -1. *)
Lemma ugun_exit_neg : forall (P : mem -> Prop) (c : Z) (a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> - 2^31 <= c < 0 ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [] (-1) P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_EXIT) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 HP HC MI. ugun_start (@nil (Z * Z)).
  unfold ugun_frame in FR. unfold UGUN_EXIT. zs; br_strue. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact HP].
Qed.

(** The exit, c >= 0: on to the push. *)
Lemma ugun_exit_push : forall (P : mem -> Prop) (c : Z) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> 0 <= c < 2^31 ->
  mem_inv usegs m ->
  evt usegs (ugun_body [] UGUN_PUSH (wz c) x18 P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_EXIT) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 HP HC MI. ugun_start (@nil (Z * Z)).
  unfold UGUN_EXIT, UGUN_PUSH. zs; br_sfalse.
  ugun_body_done FR STK. split; [exact HP|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The push, x.have = 0: the byte at the end of out (x.have = 1, x.next = out + 2 size - 1), x.pos - 1,
    past = 0; returns c. *)
Lemma ugun_push_empty : forall (nxt pos past skip c : Z) (ob : list byte) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 nxt pos past skip) ->
  u8arr usegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2^30 -> 0 < outp -> outp + 2 * size <= lo -> (A + GZ_STATE_SIZE <= outp \/ outp + 2 * size <= A) ->
  - 2^62 <= pos <= 2^62 -> 0 <= c < 2^31 ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)] c
               (fun m' => rw_cells usegs m' A (head 1 (outp + 2 * size - 1) (pos - 1) 0 skip)
                          /\ u8arr usegs m' outp (upd ob (Z.to_nat (2 * size - 1)) (Z_to_bv 8 c)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_PUSH) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH U LOB HS HO HOlo HOA HP HC MI.
  ugun_start [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HOA. unfold GZ_OFF_STRM in MU. unfold ugun_frame in FR.
  unfold UGUN_PUSH. do 1 zs. zs; br_true. do 5 zs. rewrite shl33_shr32 by lia. do 2 zs. zs; br_trap.
  do 3 zs. zs; br_trap. zs; br_trap. do 1 zs. zs; br_trap2.
  do 2 zs. ugun_sb U (2 * size - 1). do 2 zs. zs; br_trap.
  do 3 zs. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  rewrite gun_byte in * by lia.
  try replace (2 * size + outp + -1) with (outp + 2 * size - 1) in GH by lia.
  try replace (pos + -1) with (pos - 1) in GH by lia.
  split; [unfold glk_hd; exact GH| exact U0].
Qed.

(** The push, no room (x.have = 2 size) and err Z_OK or Z_BUF_ERROR: gz_error(state, Z_DATA_ERROR, "out of room to
    push characters"). *)
Lemma ugun_push_full : forall (have nxt pos past skip : Z) (cw x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  have = 2 * size -> 0 < size < 2^30 -> (err = Z_OK \/ err = Z_BUF_ERROR) ->
  mem_inv usegs m ->
  evt usegs (ugun_at [] UPC_GUN_ERR GZ_ERROR_FN (fun a0 a1 a2 => a0 = wz A /\ a1 = wz (-3) /\ a2 = wz A_MSG_NOROOM)
               cw x18 (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_PUSH) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH EH HS HE MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE. subst have.
  unfold UGUN_PUSH, UPC_GUN_ERR, GZ_ERROR_FN, A_MSG_NOROOM.
  do 1 zs. zs; br_false. do 3 zs. zs; br_wfalse. do 1 zs.
  destruct HE as [E|E]; subst err.
  - zs; br_true. do 5 zs.
    ugun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - zs; br_false. do 1 zs. zs; br_false. do 5 zs.
    ugun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The push, no room and a serious error pending: -1 (the error kept). *)
Lemma ugun_push_keep : forall (have nxt pos past skip : Z) (cw a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  have = 2 * size -> 0 < size < 2^30 -> - 2^31 <= err < 2^31 -> err <> Z_OK -> err <> Z_BUF_ERROR ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [] (-1) (fun m' => rw_cells usegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_PUSH) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK LO1 SP63 GH EH HS HE N0 N5 MI. ugun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in N0, N5. subst have.
  unfold ugun_frame in FR. unfold UGUN_PUSH.
  do 1 zs. zs; br_false. do 3 zs. zs; br_wfalse. do 1 zs. zs; br_false. do 1 zs. zs; br_true. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** gz_error returned: -1. *)
Lemma ugun_after_err : forall (P : mem -> Prop) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> mem_inv usegs m ->
  evt usegs (ugun_ret [] (-1) P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) cw a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GUN_ERR) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 HP MI. ugun_start (@nil (Z * Z)).
  unfold ugun_frame in FR. unfold UPC_GUN_ERR. do 1 zs. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact HP].
Qed.

(** The push, room and x.next not at out: the byte before x.next (x.have + 1, x.next - 1), x.pos - 1, past = 0;
    returns c. *)
Lemma ugun_push_insert : forall (have nxt pos past skip c : Z) (ob : list byte) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugun_frame m sp ra s0 s1 s2 ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt pos past skip) ->
  u8arr usegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2^30 -> 0 < have < 2 * size -> outp < nxt <= outp + 2 * size ->
  0 < outp -> outp + 2 * size <= lo -> (A + GZ_STATE_SIZE <= outp \/ outp + 2 * size <= A) ->
  - 2^62 <= pos <= 2^62 -> 0 <= c < 2^31 ->
  mem_inv usegs m ->
  evt usegs (ugun_ret [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)] c
               (fun m' => rw_cells usegs m' A (head (have + 1) (nxt - 1) (pos - 1) 0 skip)
                          /\ u8arr usegs m' outp (upd ob (Z.to_nat (nxt - 1 - outp)) (Z_to_bv 8 c)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz c) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGUN_PUSH) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH U LOB HS HH HN HO HOlo HOA HP HC MI.
  ugun_start [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HOA. unfold GZ_OFF_STRM in MU. unfold ugun_frame in FR.
  unfold UGUN_PUSH. do 1 zs. zs; br_false. do 3 zs. zs; br_wtrue. do 2 zs. zs; br_true. do 3 zs. zs; br_trap.
  do 2 zs. ugun_sb U (nxt - 1 - outp). do 2 zs. zs; br_trap.
  do 3 zs. ugun_pop FR STK sp.
  ugun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  rewrite gun_byte in * by lia.
  try replace (nxt + -1) with (nxt - 1) in GH by lia.
  try replace (pos + -1) with (pos - 1) in GH by lia.
  split; [unfold glk_hd; exact GH| exact U0].
Qed.

End Ungetc.
