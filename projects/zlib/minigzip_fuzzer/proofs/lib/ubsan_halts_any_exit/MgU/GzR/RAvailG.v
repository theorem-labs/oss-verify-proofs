(** * MgU.GzR.RAvailG — gz_avail (zlib 1.3.1 gzread.c) on minigzip_fuzzer's UBSan image MU: the machine segments of
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
      its paths through gz_load's read loop (       , H-ubsan U5 (a), 2026-11-04), from the plain GzR/RAvailG
      (              , HNE-3 R1), where gz_load is inlined.

    zlib 1.4 (RE-WALKED by       , 2026-11-12). At MU gz_avail (frame 32, [fra] at [sp - 32], [got] at [sp - 20])
    calls gz_load (frame 64, [frl] at [sp - 96]), whose loop ([MgU.GzR.RLoad]) runs at [sp - 96] with s0 = state,
    s1 = &got, s2 = the errno cell, s3 = len, s4 = in + n, s5 = 1:
    - [gavg_entry0] / [gavg_entry_n] / [gavg_entry]: entry with [n] bytes pending (copied to the start of [in] by the
      byte loop at 0x215b4, [gavg_copy_loop]; 1.4 skips the copy when next_in = in) through gz_load's entry
      ([again] := 0) to its call of __errno_location, both frames pushed, [got] not yet written ([fra0]);
    - [gavg_errno0]: __errno_location returned the cell [P]: errno := 0, [got] := 0, to gz_load's loop head with
      [len = size - n];
    - [gavg_loop_read]: the loop head to read (RLoad's [gzl_loop_read]);
    - [gavg_more]: read returned [r > 0] with [got + r < len]: [got + r] stored, the loop head again;
    - [gavg_done]: read returned [r > 0] with [got + r >= len], or 0 ([eof = 1] then): gz_avail returns 0 with
      avail_in = n + got + r, next_in = in, both frames popped;
    - [gavg_err_ret]: after read's error arm (RLoad's [gzl_err] / [gzl_err_strerr]) gz_error returned: gz_avail
      returns -1, both frames popped.
    The state is the 136-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 136]; the head's
    pad0 is a parameter of each segment ([again] is in it: [GzP.GzHead14.pad0_ag]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad RAvail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GAV_COPY : Z := (symaddr (Symbols.Ubsan.s_gz_avail + 0x78)%Z).
Definition PC_GAV_COPIED : Z := (symaddr (Symbols.Ubsan.s_gz_avail + 0xa4)%Z).

(** In gz_load (RLoad): the returns from __errno_location (1.4: at its entry), strerror and gz_error, and their
    entries. *)
Definition PC_GAV_ERRNO_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x40)%Z).
Definition PC_GAV_STRERR_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0xf0)%Z).
Definition PC_GAV_GZERR_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x100)%Z).
Definition GAV_ERRNO : Z := (symaddr Symbols.Ubsan.s____errno_location).
Definition GAV_STRERROR : Z := (symaddr Symbols.Ubsan.s_strerror).
Definition GAV_GZERROR : Z := (symaddr Symbols.Ubsan.s_gz_error).

(** [sb] of a byte into the array [U] at index [IDX] (RUngetc's [gun_sb]). *)
Ltac gav_sb U IDX :=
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

Lemma gav_byte : forall b : byte, Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (bv_unsigned b))) = b.
Proof.
  intros b. pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 8) with (2 ^ 8). apply Z.mod_small. lia.
Qed.

(** gz_avail's frame before gz_load writes [got]: its 16 free bytes as 12 and the 4 of [got]. *)
Lemma gav_cb16_split : forall m F (j : list byte) (s0 ra : word),
  rw_cells usegs m F [CB 16 j; C8 s0; C8 ra] ->
  rw_cells usegs m F [CB 12 (firstn 12 j); CB 4 (skipn 12 j); C8 s0; C8 ra].
Proof.
  intros m F j s0 ra [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Lj & W2).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact W2].
  - cbn [cells_bytes cbytes] in *. rewrite app_assoc, firstn_skipn. exact Hb.
  - cbn [cells_size csize] in *. exact Hw.
Qed.

Section AvailG.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

(** The head with [p0] as its padding bytes (1.4's [again] is bytes 8 .. 11 of it: [pad0_ag]). *)
Local Notation hdp p0 eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past
                                         level strategy reset skip seek err msg p0 pad1).
Local Notation zpub ni ain := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HAal : A mod 8 = 0.

(** gz_avail's frame (at [sp - 32]; [fra0]: before gz_load writes [got]) and gz_load's (at [sp - 96]). *)
Local Notation fra j got s0 ra := [CB 12 j; C4 (wz got); C8 s0; C8 ra].
Local Notation fra0 j j4 s0 ra := [CB 12 j; CB 4 j4; C8 s0; C8 ra].
Local Notation frl j s5 s4 s3 s2 s1 :=
  [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 (wz A); C8 (wz PC_GAV_LOAD_RET)].

(** The copy of pending input (0x215b4..0x215dc): [k] bytes left, [i] copied, from [in + off + i] to [in + i]; a1
    counts down, a5 / a7 shadow the source / destination for UBSan's wrap checks (1.4's register use). *)
Lemma gavg_copy_loop : forall (k : nat) (i n off : Z) (data S D : list byte) (p0 : list byte) (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  Z.of_nat k + i = n -> (0 < k)%nat -> 0 <= i -> 0 <= off -> n < 2 ^ 31 ->
  length D = length data -> off + n <= Z.of_nat (length data) ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  (forall j, 0 <= j < i -> nth_error D (Z.to_nat j) = nth_error S (Z.to_nat j)) ->
  (forall j, i <= j -> nth_error D (Z.to_nat j) = nth_error data (Z.to_nat j)) ->
  u8arr usegs m inp D -> 0 < inp -> inp + Z.of_nat (length data) < 2 ^ 63 ->
  (inp + Z.of_nat (length data) <= A \/ A + 184 <= inp) ->
  rw_cells usegs m A (hdp p0 eof err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' a1' a2' a5' a6' a7' m' D',
               ms' = MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz A) a1' a2' (wz 1) (wz 2) a5' a6' a7'
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GAV_COPIED) fc None m' (seg_rom usegs)
               /\ u8arr usegs m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ rw_cells usegs m' A (hdp p0 eof err) /\ rw_cells usegs m' (A + 136) (zpub ni n)
               /\ munch [(inp, inp + Z.of_nat (length data))] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz (n - i)) (wz (inp + i)) (wz 1) (wz 2) (wz (inp + off + i))
             (wz (inp + off + i)) (wz (inp + i)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_COPY) fc None m (seg_rom usegs)).
Proof.
  induction k as [|k IH]; intros i n off data S D p0 eof err ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hk Hk0 Hi Hoff Hn31 HL Hn HS HD1 HD2 U HI0 HI63 HDJ GH ZP MI; [lia|].
  pose proof (munch_refl [(inp, inp + Z.of_nat (length data))] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (Hb : exists b, nth_error D (Z.to_nat (off + i)) = Some b /\ nth_error S (Z.to_nat i) = Some b).
  { rewrite (HD2 (off + i)) by lia. rewrite (HS i) by lia.
    destruct (nth_error S (Z.to_nat i)) as [b|] eqn:E; [exists b; split; reflexivity|].
    exfalso. rewrite <- (HS i) in E by lia. apply nth_error_None in E. lia. }
  destruct Hb as (b & Eb & ESb).
  pose proof (u8arr_read usegs m inp D (off + i) b (wa (inp + off + i)) U Eb ltac:(lia)
                ltac:(unfold wa; f_equal; lia)) as RD.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold PC_GAV_COPY.
  do 2 zs. br_false. do 2 zs. br_false.
  do 4 zs.
  gav_sb U i. rewrite gav_byte in U0.
  zs.
  assert (Hil : (Z.to_nat i < length D)%nat) by lia.
  assert (N1 : forall j, 0 <= j < i + 1 -> nth_error (upd D (Z.to_nat i) b) (Z.to_nat j) = nth_error S (Z.to_nat j)).
  { intros j Hj. destruct (Z.eq_dec j i) as [->|Ne].
    - rewrite nth_error_upd_same by exact Hil. symmetry. exact ESb.
    - rewrite nth_error_upd_other by lia. apply HD1. lia. }
  assert (N2 : forall j, i + 1 <= j -> nth_error (upd D (Z.to_nat i) b) (Z.to_nat j) = nth_error data (Z.to_nat j)).
  { intros j Hj. rewrite nth_error_upd_other by lia. apply HD2. lia. }
  assert (L1 : length (upd D (Z.to_nat i) b) = length data) by (rewrite upd_length; exact HL).
  destruct k as [|k].
  - zs. br_false.
    apply evt_done. do 9 eexists. split; [reflexivity|].
    split; [exact U0|]. split; [exact L1|].
    split; [intros j Hj; apply N1; lia|]. split; [intros j Hj; apply N2; lia|].
    split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_true.
    replace (inp + i + 1) with (inp + (i + 1)) by lia. replace (inp + off + i + 1) with (inp + off + (i + 1)) by lia.
    replace (n - i + -1) with (n - (i + 1)) by lia.
    eapply evt_mono.
    { eapply (IH (i + 1) n off data S (upd D (Z.to_nat i) b) p0 eof err); try eassumption; try lia;
        try (unfold gz_head; exact GH); try (unfold zs_head; exact ZP). }
    intros ms' (t0' & t1' & a1' & a2' & a3' & a6' & a7' & m' & D' & E & U' & L' & N1' & N2' & G' & Z' & MU' & WM' & MI').
    exists t0', t1', a1', a2', a3', a6', a7', m', D'. split; [exact E|]. split; [exact U'|]. split; [exact L'|].
    split; [exact N1'|]. split; [exact N2'|]. split; [exact G'|]. split; [exact Z'|].
    split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [exact (wmono_trans _ _ _ _ WM WM')| exact MI'].
Qed.

(** The same with the loop registers given by equations. *)
Lemma gavg_copy_loop_eq : forall (k : nat) (i n off : Z) (data S D : list byte) (p0 : list byte) (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 r1 r2 r5 r6 r7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  r1 = wz (n - i) -> r2 = wz (inp + i) -> r5 = wz (inp + off + i) -> r6 = wz (inp + off + i) -> r7 = wz (inp + i) ->
  Z.of_nat k + i = n -> (0 < k)%nat -> 0 <= i -> 0 <= off -> n < 2 ^ 31 ->
  length D = length data -> off + n <= Z.of_nat (length data) ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  (forall j, 0 <= j < i -> nth_error D (Z.to_nat j) = nth_error S (Z.to_nat j)) ->
  (forall j, i <= j -> nth_error D (Z.to_nat j) = nth_error data (Z.to_nat j)) ->
  u8arr usegs m inp D -> 0 < inp -> inp + Z.of_nat (length data) < 2 ^ 63 ->
  (inp + Z.of_nat (length data) <= A \/ A + 184 <= inp) ->
  rw_cells usegs m A (hdp p0 eof err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' a1' a2' a5' a6' a7' m' D',
               ms' = MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz A) a1' a2' (wz 1) (wz 2) a5' a6' a7'
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GAV_COPIED) fc None m' (seg_rom usegs)
               /\ u8arr usegs m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ rw_cells usegs m' A (hdp p0 eof err) /\ rw_cells usegs m' (A + 136) (zpub ni n)
               /\ munch [(inp, inp + Z.of_nat (length data))] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) r1 r2 (wz 1) (wz 2) r5 r6 r7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz PC_GAV_COPY) fc None m (seg_rom usegs)).
Proof. intros until m. intros -> -> -> -> ->. apply gavg_copy_loop. Qed.

(** Entry with nothing to copy ([n = 0], or [n > 0] bytes already at the start of [in]: 1.4 skips the copy when
    next_in = in), no fatal error and [eof = 0]: gz_avail's frame pushed, gz_load called (buf = in + n,
    len = size - n, have = &got), its frame pushed and [again] := 0, to its call of __errno_location. [in] is not
    touched. *)
Lemma gavg_entry_s : forall (p0 : list byte) (err n : Z) (data : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hdp p0 0 err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= n <= size -> (n = 0 \/ ni = inp) ->
  u8arr usegs m inp data -> Z.of_nat (length data) = size ->
  0 < inp -> inp + size <= lo -> (inp + size <= A \/ A + 184 <= inp) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j j4 jl,
               ms' = MS (mkR (wz PC_GAV_ERRNO_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A)
                             (wz (bv_unsigned sp + -20)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (size - n)) (wz (inp + n))
                             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GAV_ERRNO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2 s1)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (fra0 j j4 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -96)
               /\ rw_cells usegs m' A (hdp (pad0_ag 0 p0) 0 err) /\ rw_cells usegs m' (A + 136) (zpub ni n)
               /\ u8arr usegs m' inp data
               /\ munch [(bv_unsigned sp - 96, bv_unsigned sp); (A, A + 136)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HN HSK U HL HI0 HIlo HDJ MI.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (A, A + 136)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  assert (L12 : (12 <= length p0)%nat) by (eapply gz_head_pad0_len; exact GH).
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL, GAV_ERRNO, PC_GAV_ERRNO_RET. carve_frame 32%nat STK.
  destruct HE as [HE|HE]; subst err;
    [do 5 zs; rewrite ?HAl7; br_false; do 2 zs; br_true
    | do 5 zs; rewrite ?HAl7; br_false; do 2 zs; br_false; do 2 zs; br_false].
  all: do 2 zs; br_true.
  all: destruct (Z.eq_dec n 0) as [N0|NP];
       [do 2 zs; br_true | do 2 zs; br_false; do 3 zs; br_true].
  all: do 4 zs; rewrite ?(Z.mod_small n 4294967296) by lia; br_false.
  all: do 4 zs; replace (0 <? inp) with true by (symmetry; apply Z.ltb_lt; lia);
       replace (n + inp <? 1) with false by (symmetry; apply Z.ltb_ge; lia); cbn [Z.b2z Z.lxor]; br_false.
  all: do 5 zs. all: carve_frame 64%nat STK.
  all: do 11 zs; rewrite ?HAl7; br_false. all: do 5 zs.
  all: apply gav_cb16_split in FR.
  all: apply evt_done; do 19 eexists; split; [rewrite (Z.add_comm inp n); reflexivity|].
  all: split; [exact FR0|]; split; [exact FR|]; split; [exact STK|];
       split; [apply head_again_set; [exact L12| exact GH]|]; split; [unfold zs_head; exact ZP|];
       split; [exact U|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** Entry with [n > 0] bytes of input pending at [in + off] ([ni]), [off > 0]: the bytes copied to the start of
    [in] (the array [D']: [S] below [n], [data] from [n] on), then as [gavg_entry_s]. *)
Lemma gavg_entry_n : forall (p0 : list byte) (err n off : Z) (data S : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hdp p0 0 err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 < n -> ni = inp + off -> 0 < off -> off + n <= size ->
  u8arr usegs m inp data -> Z.of_nat (length data) = size ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  0 < inp -> inp + size <= lo -> (inp + size <= A \/ A + 184 <= inp) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j j4 jl D',
               ms' = MS (mkR (wz PC_GAV_ERRNO_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A)
                             (wz (bv_unsigned sp + -20)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (size - n)) (wz (inp + n))
                             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GAV_ERRNO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2 s1)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (fra0 j j4 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -96)
               /\ rw_cells usegs m' A (hdp (pad0_ag 0 p0) 0 err) /\ rw_cells usegs m' (A + 136) (zpub ni n)
               /\ u8arr usegs m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ munch [(bv_unsigned sp - 96, bv_unsigned sp); (A, A + 136); (inp, inp + size)] m m'
               /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HN Eni Hoff Hon U HL HSD HI0 HIlo HDJ MI.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (A, A + 136); (inp, inp + size)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  assert (L12 : (12 <= length p0)%nat) by (eapply gz_head_pad0_len; exact GH).
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL, GAV_ERRNO, PC_GAV_ERRNO_RET. carve_frame 32%nat STK.
  destruct HE as [HE|HE]; subst err;
    [do 5 zs; rewrite ?HAl7; br_false; do 2 zs; br_true
    | do 5 zs; rewrite ?HAl7; br_false; do 2 zs; br_false; do 2 zs; br_false].
  all: do 2 zs; br_true. all: do 2 zs; br_false. all: do 3 zs; br_false. all: do 4 zs.
  all: rewrite ?(Z.mod_small n 4294967296) by lia.
  all: eapply evt_cut;
         [eapply (gavg_copy_loop_eq (Z.to_nat n) 0 n off data S data p0 0 _);
            try (f_equal; lia); try lia; try eassumption;
            try (intros j Hj; reflexivity); try (unfold gz_head; eassumption); try (unfold zs_head; eassumption)|].
  all: intros ms' (t0' & t1' & a1' & a2' & a5' & a6' & a7' & m' & D' & E & U' & L' & N1 & N2 & G' & Z' & MU' & WM' & MI');
       subst ms'.
  all: unfold gz_head in G'; unfold zs_head in Z'.
  all: eapply rw_cells_transport in FR;
         [| exact MU' | exact WM' | cbn; rewrite HL; split; [lia | exact I]].
  all: eapply stk_transport_disjoint in STK;
         [| exact MU' | exact WM' | cbn; rewrite HL; split; [lia | exact I]].
  all: assert (MU2 : munch [(bv_unsigned sp - 96, bv_unsigned sp); (A, A + 136); (inp, inp + size)] m m')
         by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']];
             intros x Hx; cbn in Hx |- *; rewrite HL; tauto).
  all: pose proof (wmono_trans _ _ _ _ WM WM') as WM2.
  all: clear MU MU' WM WM'; rename MU2 into MU; rename WM2 into WM.
  all: do 4 zs; rewrite ?(Z.mod_small n 4294967296) by lia; br_false.
  all: do 4 zs; replace (0 <? inp) with true by (symmetry; apply Z.ltb_lt; lia);
       replace (n + inp <? 1) with false by (symmetry; apply Z.ltb_ge; lia); cbn [Z.b2z Z.lxor]; br_false.
  all: do 5 zs. all: carve_frame 64%nat STK.
  all: do 11 zs; rewrite ?HAl7; br_false. all: do 5 zs.
  all: apply gav_cb16_split in FR.
  all: apply evt_done; do 20 eexists; split; [rewrite (Z.add_comm inp n); reflexivity|].
  all: split; [exact FR0|]; split; [exact FR|]; split; [exact STK|];
       split; [apply head_again_set; [exact L12| exact G']|];
       split; [unfold zs_head; exact Z'|]; split; [exact U'|]; split; [exact L'|];
       split; [exact N1|]; split; [exact N2|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** Entry with [n >= 0] bytes pending: [gavg_entry_s] ([n = 0] or the bytes already at [in]: [in] untouched,
    [D' = data]) or [gavg_entry_n]. *)
Lemma gavg_entry : forall (p0 : list byte) (err n off : Z) (data S : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hdp p0 0 err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= n ->
  (0 < n -> ni = inp + off /\ 0 <= off /\ off + n <= size) ->
  u8arr usegs m inp data -> Z.of_nat (length data) = size ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  0 < inp -> inp + size <= lo -> (inp + size <= A \/ A + 184 <= inp) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j j4 jl D',
               ms' = MS (mkR (wz PC_GAV_ERRNO_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A)
                             (wz (bv_unsigned sp + -20)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (size - n)) (wz (inp + n))
                             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GAV_ERRNO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2 s1)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (fra0 j j4 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -96)
               /\ rw_cells usegs m' A (hdp (pad0_ag 0 p0) 0 err) /\ rw_cells usegs m' (A + 136) (zpub ni n)
               /\ u8arr usegs m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ munch [(bv_unsigned sp - 96, bv_unsigned sp); (A, A + 136); (inp, inp + size)] m m'
               /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HN HOFF U HL HSD HI0 HIlo HDJ MI.
  assert (CASE : (n = 0 \/ (0 < n /\ off = 0)) \/ (0 < n /\ 0 < off)).
  { destruct (Z.eq_dec n 0) as [N0|NP]; [left; left; exact N0|].
    destruct (HOFF ltac:(lia)) as (_ & Ho & _). destruct (Z.eq_dec off 0); [left; right; lia| right; lia]. }
  destruct CASE as [SK|[NP OP]].
  - assert (HN2 : 0 <= n <= size)
      by (destruct SK as [N0|[NP O0]]; [lia| destruct (HOFF NP) as (_ & _ & Hon); lia]).
    assert (HSK : n = 0 \/ ni = inp)
      by (destruct SK as [N0|[NP O0]]; [left; exact N0| right; destruct (HOFF NP) as (Eni & _ & _); lia]).
    assert (N1 : forall j0, 0 <= j0 < n -> nth_error data (Z.to_nat j0) = nth_error S (Z.to_nat j0)).
    { intros j0 Hj0. destruct SK as [N0|[NP O0]]; [lia|]. rewrite <- (HSD j0 Hj0). subst off. reflexivity. }
    eapply evt_mono.
    { eapply (gavg_entry_s p0 err n data);
        [exact STK| exact LO1| exact SP63| exact GH| exact ZP| exact HE| exact HS| exact HN2| exact HSK| exact U|
         exact HL| exact HI0| exact HIlo| exact HDJ| exact MI]. }
    intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & j & j4 & jl &
                -> & FRL & FRA & STK' & GH' & ZP' & U' & MU & WM & MI').
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', j, j4, jl, data.
    split; [reflexivity|]. split; [exact FRL|]. split; [exact FRA|]. split; [exact STK'|]. split; [exact GH'|].
    split; [exact ZP'|]. split; [exact U'|].
    split; [reflexivity|]. split; [exact N1|]. split; [intros j0 _; reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; intros x Hx; cbn in Hx |- *; tauto|].
    split; [exact WM| exact MI'].
  - destruct (HOFF ltac:(lia)) as (Eni & Hoff & Hon).
    eapply gavg_entry_n; first [eassumption | lia].
Qed.

(** __errno_location returned the cell [P] (nonnull, 4-aligned): errno := 0, [got] := 0 in gz_avail's frame, to
    gz_load's loop head with a0 = 0, s2 = the cell, s5 = 1. *)
Lemma gavg_errno0 : forall (n len P : Z) (ev : word) (j j4 : list byte)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0r rar : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (fra0 j j4 s0r rar) ->
  bv_unsigned sp mod 16 = 0 -> 96 <= bv_unsigned sp -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m P [C4 ev] -> P mod 4 = 0 -> 0 < P -> P + 4 < 2 ^ 63 ->
  (P + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= P) ->
  0 <= n -> 0 <= len < 2 ^ 31 -> 0 < inp -> inp + n + len < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned sp + -20)) (wz 0)
                             a1 a2 a3 a4 a5 a6 a7 (wz P) (wz len) (wz (inp + n)) (wz 1) s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (wz PC_GAV_LOOP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (fra j 0 s0r rar)
               /\ rw_cells usegs m' P [C4 (wz 0)]
               /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (P, P + 4)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned sp + -20)) (wz P)
             a1 a2 a3 a4 a5 a6 a7 s2 (wz len) (wz (inp + n)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_ERRNO_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR SP16 SP96 SP63 PC HP4 HP0 HP63 HPS HN HL HIN HB MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (P, P + 4)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  assert (HHl3 : Z.land (bv_unsigned sp + -20) 3 = 0) by (apply gzl_land3; lia).
  pose proof (gzl_land3 P HP4) as HPl3.
  unfold PC_GAV_ERRNO_RET, PC_GAV_LOOP.
  zs. br_false.
  do 3 zs. rewrite ?HPl3. br_false.
  do 3 zs. rewrite ?HHl3. br_false.
  do 2 zs. replace (0 <? inp + n) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact FR|]. split; [eassumption|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_load's loop head to read(fd, in + n + got, min(len - got, 2^30)) (RLoad's [gzl_loop_read]); nothing stored. *)
Lemma gavg_loop_read : forall (p0 : list byte) (eof err n got len H : Z) (P : word)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (hdp p0 eof err) ->
  0 <= got <= len -> len < 2 ^ 31 -> 0 <= n -> 0 <= fd < 2 ^ 31 -> 0 < inp -> inp + n + len < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GAV_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz H) (wz fd) (wz (inp + n + got))
                             (wz (Z.min (len - got) 0x40000000)) a3' a4' a5' a6' a7' P (wz len) (wz (inp + n)) (wz 1)
                             s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz H) (wz got) a1 a2 a3 a4 a5 a6 a7 P (wz len) (wz (inp + n)) (wz 1)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HG HL HN HFD HIN HB MI.
  unfold PC_GAV_READ_RET, GI_READ, PC_GAV_LOOP.
  eapply gzl_loop_read; try eassumption; lia.
Qed.

(** read returned [r > 0] with [got + r < len]: [got + r] stored in gz_avail's frame, gz_load's loop head again. *)
Lemma gavg_more : forall (n got len r : Z) (P : word) (j : list byte)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0r rar : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (fra j got s0r rar) ->
  0 <= got -> 0 < r -> got + r < len -> len < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -96)) gp tp t0' t1' t2' (wz A)
                             (wz (bv_unsigned sp + -20)) (wz (got + r)) a1' a2' a3' a4' a5' a6' a7' P (wz len)
                             (wz (inp + n)) (wz 1) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GAV_LOOP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (fra j (got + r) s0r rar)
               /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned sp + -20)) (wz r)
             a1 a2 a3 a4 a5 a6 a7 P (wz len) (wz (inp + n)) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR HG HR HGL HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GAV_READ_RET, PC_GAV_LOOP.
  do 2 zs. rewrite (gzl_lts0_pos r) by lia. cbn [negb].
  do 4 zs. br_true.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned [r > 0] with [got + r >= len], or 0 ([eof = 1] then): gz_load returns 0, gz_avail returns 0 with
    next_in = in, avail_in = n plus what came in; both frames popped. *)
Lemma gavg_done : forall (p0 : list byte) (err n got len r : Z) (P : word) (j jl : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2 s1) ->
  rw_cells usegs m (bv_unsigned sp + -32) (fra j got s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hdp p0 0 err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  0 <= got -> 0 <= r -> got + r <= len -> (r = 0 \/ len <= got + r) -> 0 <= n -> n + len < 2 ^ 31 ->
  0 <= inp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 /\ wmono usegs m m1 /\ mem_inv usegs m1
               /\ munch [(A, A + 184)] m1 m' /\ wmono usegs m1 m'
               /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' A (hdp p0 (if r =? 0 then 1 else 0) err)
               /\ rw_cells usegs m' (A + 136) (zpub inp (n + got + r)))
    (MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned sp + -20)) (wz r)
             a1 a2 a3 a4 a5 a6 a7 P (wz len) (wz (inp + n)) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRL FR STK LO1 SP63 GH ZP HG HR HGL HEND HN HNL HIN MI. unfold PC_GAV_LOAD_RET in FRL.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GAV_READ_RET.
  destruct (Z.eq_dec r 0) as [R0|RP].
  - (* read returned 0: no store in the frames (m1 = m), eof and the counts in the head *)
    subst r. rewrite !Z.add_0_r. cbn [Z.eqb].
    pose proof (conj MI (conj (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) (wmono_refl usegs m))) as ST0.
    pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    do 2 zs. br_true. zs. br_false.
    do 4 zs.
    do 8 zs. release_frame FRL STK (bv_unsigned sp + -32). zs.
    do 3 zs. br_false.
    do 7 zs.
    do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
    destruct ST0 as (MI0 & MU0 & WM0).
    apply evt_done. do 16 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI0|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    split; [unfold gz_head; exact GH| unfold zs_head; exact ZP].
  - (* bytes came in: [got] stored in gz_avail's frame (m to m1), then the counts in the head (m1 to m') *)
    replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact RP).
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    do 2 zs. rewrite (gzl_lts0_pos r) by lia. cbn [negb].
    do 4 zs.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => remember mm as m1 eqn:Em1 end.
    pose proof (conj MI (conj MU WM)) as ST1. clear MU WM.
    pose proof (munch_refl [(A, A + 184)] m1) as MU. pose proof (wmono_refl usegs m1) as WM.
    br_false.
    do 2 zs.
    do 8 zs. release_frame FRL STK (bv_unsigned sp + -32). zs.
    do 3 zs. br_false.
    do 7 zs.
    do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
    destruct ST1 as (MI1 & MU1 & WM1).
    apply evt_done. do 16 eexists. split; [reflexivity|].
    split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    split; [unfold gz_head; exact GH| unfold zs_head; rewrite <- Z.add_assoc; exact ZP].
Qed.

(** After read's error arm, gz_error returned: gz_load returns -1, gz_avail returns -1, both frames popped, nothing
    stored. *)
Lemma gavg_err_ret : forall (j jl : list byte) (got : Z)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2 s1) ->
  rw_cells usegs m (bv_unsigned sp + -32) (fra j got s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom usegs)
               /\ stk usegs m lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_GZERR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRL FR STK LO1 SP63 MI. unfold PC_GAV_GZERR_RET. unfold PC_GAV_LOAD_RET in FRL.
  zs. do 8 zs. release_frame FRL STK (bv_unsigned sp + -32). zs.
  do 3 zs. br_true.
  do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

End AvailG.
