(** * GzR.RCloseR — gzclose_r (zlib 1.3.1 gzread.c) on gzio_fuzzer's image: the machine segments
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    MgU copy at minigzip's UBSan image MU (       , H-ubsan U5 (a), 2026-11-04): the state 8-aligned after the NULL
    test ([HAal]), the MU return pcs and inflateEnd at 0x23e7c ([GI_IEND_U]).
(* reloc_lits: moved to the unpatched link (inv3) *)

    gzclose_r at 0x20c64, between its calls: inflateEnd(&strm), free(out), free(in) (when size <> 0),
    gz_error(state, Z_OK, NULL), free(path), close(fd), free(state); NULL or a non-read state gives
    Z_STREAM_ERROR.  The result: Z_ERRNO if close failed, else Z_BUF_ERROR if that was the last error, else
    Z_OK. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_CLOSE_R : Z := (symaddr Symbols.Ubsan.s_gzclose_r).
Definition PC_GCR_IEND : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0x4c)%Z).   (* return from inflateEnd *)
Definition PC_GCR_FOUT : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0x54)%Z).   (* return from free(out) *)
Definition PC_GCR_FIN : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0x5c)%Z).    (* return from free(in) *)
Definition PC_GCR_ERR : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0x84)%Z).    (* return from gz_error *)
Definition PC_GCR_FPATH : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0x8c)%Z).  (* return from free(path) *)
Definition PC_GCR_CLOSE : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0x94)%Z).  (* return from close *)
Definition PC_GCR_FST : Z := (symaddr (Symbols.Ubsan.s_gzclose_r + 0xa0)%Z).    (* return from free(state) *)
Definition GI_CLOSE : Z := (symaddr Symbols.Ubsan.s_close).
Definition GI_IEND_U : Z := (symaddr Symbols.Ubsan.s_inflateEnd).   (* inflateEnd at MU *)

(** gzclose_r's result from close's result [rc] and the last error [err]. *)
Definition gcr_result (rc err : Z) : Z := if rc =? 0 then (if err =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK) else Z_ERRNO.

(** [err == Z_BUF_ERROR ? Z_BUF_ERROR : Z_OK] as the code computes it: [((err + 5 != 0) - 1) & -5]. *)
Lemma gcr_err_bits : forall err, - 2^31 <= err < 2^31 ->
  wz (Z.land ((Z.b2z (0 <? (err + 5) mod 18446744073709551616) + -1) mod 18446744073709551616) 18446744073709551611)
  = wz (if err =? -5 then -5 else 0).
Proof.
  intros err H. destruct (Z.eq_dec err (-5)) as [E|NE].
  - subst err. apply bv_eq. rewrite !Z_to_bv_unsigned. vm_compute. reflexivity.
  - assert (P : 0 < (err + 5) mod 18446744073709551616).
    { destruct (Z_lt_le_dec (err + 5) 0) as [N|N].
      - replace ((err + 5) mod 18446744073709551616) with (err + 5 + 18446744073709551616)
          by (apply Z.mod_unique with (-1); lia). lia.
      - rewrite Z.mod_small by lia. lia. }
    apply Z.ltb_lt in P. rewrite P. rewrite (proj2 (Z.eqb_neq err (-5)) NE).
    change ((Z.b2z true + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l. reflexivity.
Qed.

(** [ret ? Z_ERRNO : err] as the code computes it: [((ret == 0) - 1) | e]. *)
Lemma gcr_res_bits : forall rc e, - 2^31 <= rc < 2^31 -> (e = 0 \/ e = -5) ->
  wz (Z.lor ((Z.b2z (rc mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) (e mod 18446744073709551616))
  = wz (if rc =? 0 then e else -1).
Proof.
  intros rc e H He. destruct (Z.eq_dec rc 0) as [E|E].
  - subst rc. destruct He as [He|He]; subst e; apply bv_eq; rewrite !Z_to_bv_unsigned; vm_compute; reflexivity.
  - assert (P : (rc mod 18446744073709551616 <? 1) = false).
    { apply Z.ltb_ge. destruct (Z_lt_le_dec rc 0) as [N|N].
      - replace (rc mod 18446744073709551616) with (rc + 18446744073709551616)
          by (apply Z.mod_unique with (-1); lia). lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite P. replace (rc =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
    destruct He as [He|He]; subst e; apply bv_eq; rewrite !Z_to_bv_unsigned; vm_compute; reflexivity.
Qed.

Section CloseR.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation head := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                strategy reset skip seek err msg pad0 pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis Hmode : mode = GZ_READ.
Hypothesis Herr : - 2^31 <= err < 2^31.
Hypothesis Hfd : 0 <= fd < 2^31.
(** MU: gzclose_r checks the state 8-aligned after its NULL test. *)
Hypothesis HAal : A mod 8 = 0.

(** gzclose_r's frame: s2, s1, s0, ra. *)
Definition gcr_frame (m : mem) (sp ra s0 s1 s2 : word) : Prop :=
  rw_cells usegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra].

(** At a callee's entry from gzclose_r (s0 = state; s2 = the error part of the result, once computed). *)
Definition gcr_at (W : list (Z * Z)) (ret pc : Z) (x18 : word) (args : word -> word -> word -> Prop) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom usegs)
    /\ args a0 a1 a2
    /\ gcr_frame m' sp ra s0 s1 s2 /\ stk usegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

Lemma gcr_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => exists a1, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom usegs)).
Proof.
  intros. unfold GZ_CLOSE_R. do 2 zs. br_true. do 2 zs. apply evt_done. eexists. reflexivity.
Qed.

(** Not a read state: Z_STREAM_ERROR, nothing written. *)
Lemma gcr_notread : forall (md : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (gz_head have nxt pos md fd path size want inp outp direct how start eof past level
                              strategy reset skip seek err msg pad0 pad1) ->
  A + GZ_STATE_SIZE < 2^63 -> - 2^31 <= md < 2^31 -> md <> GZ_READ ->
  evt usegs (fun ms' => exists a1 a2 a3, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HA63 Hm HN.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HA63. unfold GZ_READ in HN.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GZ_CLOSE_R. do 2 zs. br_false. do 2 zs. rewrite ?HAl7. br_false. do 4 zs. br_true. do 2 zs.
  apply evt_done. do 3 eexists. reflexivity.
Qed.

Lemma gcr_to_iend : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> 0 < size < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gcr_at [(lo, bv_unsigned sp)] PC_GCR_IEND GI_IEND_U s2 (fun a0 _ _ => a0 = wz (A + 136)) (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in Hmode. subst mode.
  unfold GZ_CLOSE_R. carve_frame 32%nat STK.
  pose proof (gzl_land7 A HAal) as HAl7.
  do 2 zs. br_false. do 2 zs. rewrite ?HAl7. br_false. do 4 zs. br_false. do 7 zs. br_false. do 4 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** One call after another: at [pc0] with the state in s0, load the next argument and call. *)
Lemma gcr_after_iend : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> mem_inv usegs m ->
  evt usegs (gcr_at [] PC_GCR_FOUT GI_FREE x18 (fun a0 _ _ => a0 = wz outp) (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_IEND) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_IEND) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_IEND. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_after_free_out : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> mem_inv usegs m ->
  evt usegs (gcr_at [] PC_GCR_FIN GI_FREE x18 (fun a0 _ _ => a0 = wz inp) (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FOUT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FOUT. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** After free(in) (or at once when size = 0): s2 := the error part of the result, gz_error(state, Z_OK, NULL). *)
Definition gcr_err_part : Z := if err =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK.

Lemma gcr_err_part_cases : gcr_err_part = 0 \/ gcr_err_part = -5.
Proof. unfold gcr_err_part, Z_BUF_ERROR, Z_OK. destruct (err =? -5); [right|left]; reflexivity. Qed.

Lemma gcr_after_free_in : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> mem_inv usegs m ->
  evt usegs (gcr_at [] PC_GCR_ERR GZ_ERROR_FN (wz gcr_err_part) (fun a0 a1 a2 => a0 = wz A /\ a1 = wz 0 /\ a2 = wz 0)
               (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FIN. do 10 zs. rewrite gcr_err_bits by lia.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_size0_to_error : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> size = 0 ->
  mem_inv usegs m ->
  evt usegs (gcr_at [(lo, bv_unsigned sp)] PC_GCR_ERR GZ_ERROR_FN (wz gcr_err_part) (fun a0 a1 a2 => a0 = wz A /\ a1 = wz 0 /\ a2 = wz 0)
               (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in Hmode. subst mode size.
  unfold GZ_CLOSE_R. carve_frame 32%nat STK.
  pose proof (gzl_land7 A HAal) as HAl7.
  do 2 zs. br_false. do 2 zs. rewrite ?HAl7. br_false. do 4 zs. br_false. do 7 zs. br_true. do 9 zs. rewrite gcr_err_bits by lia.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_after_error : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> mem_inv usegs m ->
  evt usegs (gcr_at [] PC_GCR_FPATH GI_FREE x18 (fun a0 _ _ => a0 = wz path) (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_ERR) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_ERR. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_after_free_path : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A head -> mem_inv usegs m ->
  evt usegs (gcr_at [] PC_GCR_CLOSE GI_CLOSE x18 (fun a0 _ _ => a0 = wz fd) (fun m' => rw_cells usegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_FPATH) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FPATH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FPATH. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** close returned [rc] (a C int): free(state); the state's memory is not needed after this. *)
Lemma gcr_after_close : forall (rc : Z) (x9 x18 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GCR_FST) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz rc) (wz A) a1 a2 a3 a4 a5 a6 a7
                             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GI_FREE) fc None m' (seg_rom usegs)
               /\ gcr_frame m' sp ra s0 s1 s2 /\ stk usegs m' lo (bv_unsigned sp + -32)
               /\ munch [] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GCR_CLOSE) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz rc) a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_CLOSE) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_CLOSE. do 3 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** After free(state): gzclose_r returns [gcr_result rc err] (s2 held the error part). *)
Lemma gcr_after_free_state : forall (rc : Z) (a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  - 2^31 <= rc < 2^31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (gcr_result rc err)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GCR_FST) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz rc) a0 a1 a2 a3 a4 a5 a6 a7
             (wz gcr_err_part) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HRC MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FST. do 3 zs. do 5 zs. release_frame FR STK (bv_unsigned sp). do 2 zs.
  rewrite (gcr_res_bits rc gcr_err_part HRC gcr_err_part_cases).
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

End CloseR.
