(** * MgU.GzR.RLookG — gz_look (zlib 1.4 gzread.c l.124-177) on minigzip_fuzzer's UBSan image MU: the machine segments
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    of the arms a file of any content reaches (      , 2026-11-12: made from the plain 1.4 GzR/RLookG (1.4 re-cut by
           , 2026-11-07) with MU's pcs and UBSan's checks: at the magic test next_in is checked nonnull and
    next_in + 1 .. + 3 not wrapping, so [glkg_gzip] / [glkg_nogzip] take [0 < ni < 2^63])

    [GzR.RLook]'s segments cover the empty file; its [glk_after_avail] / [glk_after_avail2] also return gz_avail's
    -1 on any file, and its [glk_after_reset] is the inflateReset return of the 'G' arm and of a later member. On a
    file of any content gz_look also takes:
    - [glkg_avail_magic]: gz_avail (first site) returned 0 with avail_in = ai >= 1, and ai >= 4 or again = 0: to the
      magic test ([PC_GLK_MAGIC], a2 = ai);
    - [glkg_avail_again]: the same with 1 <= ai <= 3 and again <> 0 (a stalled non-blocking read): returns 0;
    - [glkg_tst_reset0]: at the direct / junk test, junk = 0 and avail_in <> 0: inflateReset(&strm);
    - [glkg_avail2_reset]: gz_avail (second site) returned 0 with avail_in <> 0: inflateReset(&strm);
    - [glkg_gzip]: at the magic test, avail_in >= 4 and the bytes 31, 139, 8, < 32 at next_in: inflateReset(&strm);
    - [glkg_nogzip]: avail_in < 4 or not those bytes: x.next = out; memcpy(out, next_in, avail_in);
    - [glkg_gzip_ret]: that inflateReset returned: direct = 0 and junk = 0 (one 8-byte store), how = GZIP; returns 0;
    - [glkg_copy_ret]: memcpy returned: how = COPY, have = avail_in, avail_in = 0; returns 0 (1.4 leaves direct).
    The head's direct / junk pair is one 8-byte cell while gz_look stores it ([glk_hd8], [glk_hd_to8],
    [glk_hd_of8]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit GiInit2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvail RLoad RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GLK_MAGIC : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x1bc)%Z).   (* the magic test *)
Definition PC_GLK_MRESET : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x21c)%Z).  (* return from inflateReset, magic arm *)
Definition PC_GLK_MCPY : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x250)%Z).    (* return from memcpy *)
Definition GLK_MEMCPY : Z := (symaddr Symbols.Ubsan.s_memcpy).

(** [Z_to_le_bytes] of [n + k] bytes, cut after [n]. *)
Lemma zle_split : forall n k z,
  Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite IH. rewrite Z.shiftr_shiftr by lia.
    replace (8 + 8 * Z.of_nat n) with (8 * Z.of_nat (S n)) by lia. reflexivity.
Qed.

(** Two 4-byte cells as one 8-byte cell. *)
Lemma le8_le4 : forall d h, le8 (wz (d mod 2^32 + h mod 2^32 * 2^32)) = le4 (wz d) ++ le4 (wz h).
Proof.
  intros d h. rewrite gi_le8_Z, !gi_le4_Z. change 8%nat with (4 + 4)%nat. rewrite zle_split. f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 _ 32) by lia. rewrite <- (Z_to_le_bytes_mod 4 d 32) by lia. f_equal.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
  - change (8 * Z.of_nat 4) with 32. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_add by lia.
    rewrite (Z.div_small (d mod 2^32)) by (apply Z.mod_pos_bound; lia). rewrite Z.add_0_l.
    apply Z_to_le_bytes_mod. lia.
Qed.

Section LookG.
Variables (A lo : Z).
Variables (have pos mode fd path size want inp outp ag start eof past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation hd hv nxt direct jk how :=
  (glk_hd hv nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ai := (zs_head ni ai ti no ao to zp1 zp2).

(** The head with direct / junk as one 8-byte cell [dj]. *)
Definition glk_hd8 (hv nxt dj how : Z) : list cell :=
  [C4 (wz hv); CB 4 pa; C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C8 (wz dj); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 pd; C8 (wz msg)].

Lemma glk_hd_to8 : forall m hv nxt direct jk how,
  rw_cells usegs m A (hd hv nxt direct jk how) ->
  rw_cells usegs m A (glk_hd8 hv nxt (direct mod 2^32 + jk mod 2^32 * 2^32) how).
Proof.
  intros m hv nxt direct jk how H. pose proof H as [[W _] _]. eapply glk_cells_recast_u; [exact H| |].
  - unfold glk_hd in W. unfold glk_hd8. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold glk_hd8, glk_hd. cbn [cells_bytes cbytes]. rewrite le8_le4. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma glk_hd_of8 : forall m hv nxt dj d j how, dj = d + j * 2^32 -> 0 <= d < 2^32 -> 0 <= j < 2^32 ->
  rw_cells usegs m A (glk_hd8 hv nxt dj how) ->
  rw_cells usegs m A (hd hv nxt d j how).
Proof.
  intros m hv nxt dj d j how -> Hd Hj H. pose proof H as [[W _] _]. eapply glk_cells_recast_u; [exact H| |].
  - unfold glk_hd8 in W. unfold glk_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold glk_hd8, glk_hd. cbn [cells_bytes cbytes].
    replace (d + j * 2^32) with (d mod 2^32 + j mod 2^32 * 2^32) by (rewrite !Z.mod_small by lia; reflexivity).
    rewrite le8_le4. rewrite <- !app_assoc. reflexivity.
Qed.

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.

(** At the magic test, nothing written: gz_look's frame pushed, s0 = the state, s1 = its z_stream, a2 = avail_in,
    memory [m] itself. *)
Definition glk_mg (ai : Z) (sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz ai) a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GLK_MAGIC) fc None m (seg_rom usegs).

(** At a callee's entry from gz_look with nothing written: return address [ret], a0 = [a], memory [m] itself. *)
Definition glk_call0 (ret pc a : Z) (sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz a) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m (seg_rom usegs).

Ltac glkg_start W :=
  let MU := fresh "MU" in let WM := fresh "WM" in
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MU; pose proof (wmono_refl usegs m) as WM
  end.

(** gz_avail (first site) returned 0 with 1 <= avail_in, and avail_in >= 4 or again = 0: to the magic test. *)
Lemma glkg_avail_magic : forall (hv nxt direct jk how ni ai : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd hv nxt direct jk how) -> rw_cells usegs m (A + 136) (zpub ni ai) ->
  1 <= ai < 2^31 -> (4 <= ai \/ ag = 0) -> - 2^31 <= ag < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_mg ai sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP HAI Hcase Hag MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL. do 3 zs. br_false. do 2 zs. br_false. do 2 zs.
  destruct (Z_lt_le_dec 3 ai) as [Hb|Hb].
  - br_true. apply evt_done. unfold glk_mg. do 15 eexists. reflexivity.
  - br_false. destruct Hcase as [Hc|Hc]; [lia|]. subst ag. do 2 zs. br_true.
    apply evt_done. unfold glk_mg. do 15 eexists. reflexivity.
Qed.

(** ... 1 <= avail_in <= 3 and again <> 0: gz_look returns 0. *)
Lemma glkg_avail_again : forall (hv nxt direct jk how ni ai : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd hv nxt direct jk how) -> rw_cells usegs m (A + 136) (zpub ni ai) ->
  1 <= ai <= 3 -> ag <> 0 -> - 2^31 <= ag < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_ret lo [] 0 (fun m' => rw_cells usegs m' A (hd hv nxt direct jk how)
                                        /\ rw_cells usegs m' (A + 136) (zpub ni ai))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HAI Hag Hagr MI. glkg_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL. do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  unfold glk_hd, zs_head. split; [exact GH| exact ZP].
Qed.

(** At the direct / junk test, junk = 0 and avail_in <> 0: inflateReset(&strm); nothing stored. *)
Lemma glkg_tst_reset0 : forall (hv nxt direct how ni ai : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd hv nxt direct 0 how) -> rw_cells usegs m (A + 136) (zpub ni ai) ->
  - 2^31 <= direct < 2^31 -> 1 <= ai < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_at A lo [] PC_GLK_GRESET GLK_IRESET (fun a0 _ _ _ => a0 = wz (A + 136))
               (fun m' => rw_cells usegs m' A (hd hv nxt direct 0 how) /\ rw_cells usegs m' (A + 136) (zpub ni ai))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HD HAI MI. glkg_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 3 zs.
  destruct (Z.eq_dec direct (-1)) as [Ed|Ed].
  - subst direct. br_true. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
    apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact STK|].
    split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
    apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact STK|].
    split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_avail (second site) returned 0 with avail_in <> 0: inflateReset(&strm); nothing stored. *)
Lemma glkg_avail2_reset : forall (ni ai : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (A + 136) (zpub ni ai) -> 1 <= ai < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_call0 PC_GLK_GRESET GLK_IRESET (A + 136) sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL2) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ZP HAI MI.
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL2. do 3 zs. br_false. do 2 zs. br_true. do 2 zs.
  apply evt_done. unfold glk_call0. do 14 eexists. reflexivity.
Qed.

(** The magic test passes (avail_in >= 4; the bytes 31, 139, 8, < 32 at next_in): inflateReset(&strm). *)
Lemma glkg_gzip : forall (ni ai : Z) (b0 b1 b2 b3 : byte)
    (ra' sp gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (A + 136) (zpub ni ai) -> 4 <= ai < 2^31 -> 0 < ni < 2 ^ 63 ->
  ov_read_bytes usegs m (wa ni) 1 = Some [b0] -> ov_read_bytes usegs m (wa (ni + 1)) 1 = Some [b1] ->
  ov_read_bytes usegs m (wa (ni + 2)) 1 = Some [b2] -> ov_read_bytes usegs m (wa (ni + 3)) 1 = Some [b3] ->
  bv_unsigned b0 = 31 -> bv_unsigned b1 = 139 -> bv_unsigned b2 = 8 -> bv_unsigned b3 < 32 ->
  mem_inv usegs m ->
  evt usegs (glk_call0 PC_GLK_MRESET GLK_IRESET (A + 136) sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz ai) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ZP HAI HNI RD0 RD1 RD2 RD3 E0 E1 E2 E3 MI.
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_MAGIC. do 2 zs. br_false. do 2 zs. br_false. do 3 zs. br_false. do 2 zs. br_false.
  do 3 zs. br_false. do 2 zs. br_false. do 3 zs. br_false. do 2 zs. br_false. do 3 zs. br_false. do 2 zs.
  apply evt_done. unfold glk_call0. do 14 eexists. reflexivity.
Qed.

(** The magic test fails (avail_in < 4, or not those bytes): x.next = out; memcpy(out, next_in, avail_in). *)
Lemma glkg_nogzip : forall (hv nxt direct jk how ni ai : Z) (b0 b1 b2 b3 : byte) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd hv nxt direct jk how) -> rw_cells usegs m (A + 136) (zpub ni ai) ->
  1 <= ai < 2^31 -> 0 < ni < 2 ^ 63 ->
  (4 <= ai -> ov_read_bytes usegs m (wa ni) 1 = Some [b0] /\ ov_read_bytes usegs m (wa (ni + 1)) 1 = Some [b1]
              /\ ov_read_bytes usegs m (wa (ni + 2)) 1 = Some [b2] /\ ov_read_bytes usegs m (wa (ni + 3)) 1 = Some [b3]
              /\ ~ (bv_unsigned b0 = 31 /\ bv_unsigned b1 = 139 /\ bv_unsigned b2 = 8 /\ bv_unsigned b3 < 32)) ->
  mem_inv usegs m ->
  evt usegs (glk_at A lo [(A, A + GZ_OFF_STRM)] PC_GLK_MCPY GLK_MEMCPY
               (fun a0 a1 a2 _ => a0 = wz outp /\ a1 = wz ni /\ a2 = wz ai)
               (fun m' => rw_cells usegs m' A (hd hv outp direct jk how) /\ rw_cells usegs m' (A + 136) (zpub ni ai))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz ai) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HAI HNI HB MI. glkg_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_MAGIC.
  destruct (Z_lt_le_dec ai 4) as [Hs|Hb].
  - do 2 zs. br_true. do 4 zs.
    apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
    split; [repeat split; first [reflexivity | f_equal; apply Z.mod_small; lia]|].
    split; [eexists; exact FR|]. split; [exact STK|].
    split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - destruct (HB Hb) as (RD0 & RD1 & RD2 & RD3 & NE).
    pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
    pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
    unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
    do 2 zs. br_false. do 2 zs. br_false.
    destruct (Z.eq_dec (bv_unsigned b0) 31) as [E0|N0]; [|do 3 zs; br_true].
    1: destruct (Z.eq_dec (bv_unsigned b1) 139) as [E1|N1]; [|do 3 zs; br_false; do 2 zs; br_false; do 3 zs; br_true].
    1: destruct (Z.eq_dec (bv_unsigned b2) 8) as [E2|N2]; [|do 3 zs; br_false; do 2 zs; br_false; do 3 zs; br_false; do 2 zs; br_false; do 3 zs; br_true].
    1: assert (N3 : 32 <= bv_unsigned b3) by (destruct (Z_lt_le_dec (bv_unsigned b3) 32); [exfalso; tauto| lia]);
       do 3 zs; br_false; do 2 zs; br_false; do 3 zs; br_false; do 2 zs; br_false; do 3 zs; br_false; do 2 zs; br_false;
       do 3 zs; br_true.
    all: do 4 zs.
    all: apply evt_done; unfold glk_at; do 16 eexists; split; [reflexivity|].
    all: split; [repeat split; first [reflexivity | f_equal; apply Z.mod_small; lia]|].
    all: split; [eexists; exact FR|]; split; [exact STK|].
    all: split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** The magic arm's inflateReset returned: direct = 0 and junk = 0 (one 8-byte store), how = GZIP; returns 0. *)
Lemma glkg_gzip_ret : forall (hv nxt direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd hv nxt direct jk how) ->
  mem_inv usegs m ->
  evt usegs (glk_ret lo [(A, A + GZ_OFF_STRM)] 0 (fun m' => rw_cells usegs m' A (hd hv nxt 0 0 GZIP))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MRESET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glkg_start [(A, A + GZ_OFF_STRM)].
  apply glk_hd_to8 in GH. unfold glk_hd8 in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_MRESET, GZIP. do 4 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  eapply glk_hd_of8; [| | | unfold glk_hd8; exact GH]; lia.
Qed.

(** memcpy returned: how = COPY, have = avail_in, avail_in = 0; returns 0. *)
Lemma glkg_copy_ret : forall (hv nxt direct jk how ni ai : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd hv nxt direct jk how) -> rw_cells usegs m (A + 136) (zpub ni ai) ->
  0 <= ai < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_ret lo [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] 0
               (fun m' => rw_cells usegs m' A (hd ai nxt direct jk COPY) /\ rw_cells usegs m' (A + 136) (zpub ni 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MCPY) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MCPY) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HAI MI. glkg_start [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)].
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM, ZSTREAM_PUB in MU.
  unfold PC_GLK_MCPY, COPY. do 6 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  unfold glk_hd, zs_head. split; [exact GH| exact ZP].
Qed.

End LookG.
