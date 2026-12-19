(** * MgS.StdioReadF —         (minigzip S2, 2026-11-03): musl's __stdio_read (0x27fe0) on a fopen'd read FILE
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    that __toread has drained, against [GzStdioMg.mg_stdio_read].

    iov = {dest, len - 1}, {buf, 1024} on the stack; readv (a7 = 65, node NReadvF) when len > 1, else read of the
    buffer alone (a7 = 63, NRead); __syscall_ret; 0 bytes: F_EOF, 0; at most len - 1 bytes: all in dest; more: rpos =
    buf, rend = buf + (cnt - (len - 1)), dest[len - 1] = *rpos++, len.  A failed read is [munr] in the model. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation b8 := (Z_to_bv 8).

Definition SRF_STACK : Z := 96.

Local Ltac lit8_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a (Z_to_le_bytes 8 ?z)) _) =>
      is_Zlit z;
      change (write_to_mem m a (Z_to_le_bytes 8 z)) with (write_to_mem m a (le8 (wz z))); mem_after_store
  | _ => idtac
  end.
Local Ltac zstep8 := zstep; lit8_fix.

(** A hypothesis the stepper should not see (it drops cells whose size is symbolic). *)
Local Definition srh (P : Prop) : Prop := P.
Local Ltac srh_hide H := let T := type of H in change (srh T) in H.

Local Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false
          | replace c with false
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_gt; lia); cbv_concl_iota
          | replace c with true
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_le; lia); cbv_concl_iota
          | replace c with false
              by (symmetry; rewrite bv_lts_zero_l, unsigned_lit by lia; apply negb_false_iff;
                  apply andb_true_iff; split; apply Z.ltb_lt; lia); cbv_concl_iota
          | replace c with true
              by (symmetry; rewrite bv_lts_zero_l, unsigned_lit by lia; apply andb_true_iff; split; apply Z.ltb_lt; lia);
            cbv_concl_iota
          | replace c with true by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota ] (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

(** A read FILE after a read: [b] unread at rpos = [R], EOF flag [eof]; the write pointers 0. *)
Definition rfile_act (m : mem) (Fp fd lk : Z) (b : list Z) (eof : bool) : Prop :=
  exists (R : Z) (u j1 j2 : list byte), Fp + 240 <= R /\ R + zlen b <= Fp + 1264 /\
    rw_cells usegs m Fp (ffile_cells Fp (wz (if eof then 24 else 8)) R (R + zlen b) 0 0 0 fd (wz (-1)) lk (-1)) /\
    rw_cells usegs m (Fp + 232)
      [CB 8 u; CB (Z.to_nat (R - (Fp + 240))) j1; CB (length b) (to_bytes b); CB (Z.to_nat (Fp + 1264 - R) - length b) j2].

(** read's answer: an errno and nothing, or [bs] with [r] its length, at most what was asked. *)
Lemma rr_cases : forall s fd n r bs s', 0 <= n < 2 ^ 64 -> read_resW s fd n = Some (r, bs, s') ->
  (r < 0 /\ bs = []) \/ (r = zlen bs /\ zlen bs <= n).
Proof.
  (* mgz-w (2026-11-19, the c0dd model): read_resW's c0dd case walk, as MgLB/LBBaseW.read_resW_gs_p *)
  intros s fd n r bs s' Hn H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) _) as [[]|]; try discriminate H;
    try (injection H as <- <- _; left; split; [unfold EBADF, EISDIR, EINVAL; lia | reflexivity]);
    repeat match type of H with context [if ?b then _ else _] => destruct b end;
    try (injection H as <- <- _; left; split; [unfold EBADF, EISDIR, EINVAL; lia | reflexivity]);
    (* #2049 (       m10): the read arm reads the inode's bytes, no lookup (GzStW p6g3) *)
    injection H as <- <- _;
    right; split; [reflexivity | unfold zlen; apply file_read_len_le; exact Hn].
Qed.

Lemma rr_p : forall s fd n r bs s', read_resW s fd n = Some (r, bs, s') -> gs_p s' = gs_p s.
Proof.
  (* mgz-w (2026-11-19, the c0dd model): MgLB/LBBaseW.read_resW_gs_p's proof *)
  intros s fd n r bs s' H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) _) as [[]|]; try discriminate H;
    try (injection H as <- <- <-; reflexivity);
    repeat match type of H with context [if ?b then _ else _] => destruct b end;
    (* #2049 (       m10): no lookup in the read arm (GzStW p6g3) *)
    try (injection H as <- <- <-; reflexivity).
Qed.

Lemma le1_byte : forall b : byte, le1 (Z_to_bv 64 (bv_unsigned b)) = [b].
Proof.
  intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
  unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma to_bytes_unsigned : forall bs : list byte, to_bytes (map bv_unsigned bs) = bs.
Proof.
  induction bs as [|b bs IH]; cbn; [reflexivity|]. unfold to_bytes in IH. rewrite IH. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma cb_cons0 : forall m A cs, rw_cells usegs m A cs -> rw_cells usegs m A (CB 0 [] :: cs).
Proof.
  intros m A cs [[Hwf Hb] Hw]. split; [split; [split; [reflexivity | exact Hwf] | exact Hb] |].
  cbn [cells_size csize Nat.add]. exact Hw.
Qed.

Lemma rw_c1_cb : forall m A b, rw_cells usegs m A [C1 b] -> rw_cells usegs m A [CB 1 [b]].
Proof. intros m A b [[_ Hb] Hw]. split; [split; [cbn; tauto | exact Hb] | exact Hw]. Qed.

Lemma cb_snoc0 : forall m A c, rw_cells usegs m A [c] -> rw_cells usegs m A [c; CB 0 []].
Proof.
  intros m A c [[Hwf Hb] Hw]. split; [split; [cbn in Hwf |- *; tauto |] |].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite ?app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. rewrite ?Nat.add_0_r in *. exact Hw.
Qed.

Lemma sr_firstn_map : forall {A B} (f : A -> B) n l, firstn n (map f l) = map f (firstn n l).
Proof. intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity. f_equal. apply IH. Qed.

Lemma sr_skipn_map : forall {A B} (f : A -> B) n l, skipn n (map f l) = map f (skipn n l).
Proof. intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity. apply IH. Qed.

Lemma firstn_snoc_skip : forall {A} n (l : list A) x r, skipn n l = x :: r -> firstn (S n) l = firstn n l ++ [x].
Proof.
  intros A n. induction n as [|n IH]; intros l x r H.
  - change (skipn 0 l) with l in H. rewrite H. reflexivity.
  - destruct l as [|y l]; [discriminate H|]. cbn in H |- *. f_equal. eapply IH. exact H.
Qed.

(** the buffer after a read past dest: its first byte consumed, [r] unread *)
Lemma rbuf_after : forall m Fp u x r j,
  rw_cells usegs m (Fp + 232) [CB 8 u] -> rw_cells usegs m (Fp + 240) [CB (S (length r)) (x :: r); CB (1024 - S (length r)) j] ->
  rw_cells usegs m (Fp + 232) [CB 8 u; CB 1 [x]; CB (length r) r; CB (1023 - length r) j].
Proof.
  intros m Fp u x r j H1 H2.
  change [CB (S (length r)) (x :: r); CB (1024 - S (length r)) j]
    with ([CB (1 + length r) (x :: r)] ++ [CB (1024 - S (length r)) j]) in H2.
  apply fw_cells_app in H2 as [H2 H3]. cbn [cells_size csize] in H3. rewrite Nat.add_0_r in H3.
  destruct (cb_split2 _ _ _ _ _ H2 eq_refl) as [H4 H5]. cbn [firstn skipn] in H4, H5.
  change [CB 8 u; CB 1 [x]; CB (length r) r; CB (1023 - length r) j]
    with ([CB 8 u] ++ [CB 1 [x]] ++ [CB (length r) r] ++ [CB (1023 - length r) j]).
  apply fw_cells_app. split; [exact H1|]. cbn [cells_size csize]. replace (Fp + 232 + Z.of_nat (8 + 0)) with (Fp + 240) by lia.
  apply fw_cells_app. split; [exact H4|]. cbn [cells_size csize].
  apply fw_cells_app. split; [replace (Fp + 240 + Z.of_nat (1 + 0)) with (Fp + 240 + Z.of_nat 1) by lia; exact H5|].
  cbn [cells_size csize]. replace (Fp + 240 + Z.of_nat (1 + 0) + Z.of_nat (length r + 0))
    with (Fp + 240 + Z.of_nat (1 + length r)) by lia. exact H3.
Qed.

(** a drained buffer as [rfile_act]'s four cells *)
Lemma rbuf_drained : forall m Fp u j, 0 <= Fp -> Fp + 1264 <= 2 ^ 64 ->
  rw_cells usegs m (Fp + 232) [CB 8 u] -> rw_cells usegs m (Fp + 240) [CB 1024 j] ->
  rw_cells usegs m (Fp + 232) [CB 8 u; CB 1024 j; CB 0 []; CB 0 []].
Proof.
  intros m Fp u j F0 F1 H1 H2.
  change [CB 8 u; CB 1024 j; CB 0 []; CB 0 []] with ([CB 8 u] ++ [CB 1024 j] ++ [CB 0 []; CB 0 []]).
  apply fw_cells_app. split; [exact H1|]. cbn [cells_size csize Nat.add].
  replace (Fp + 232 + Z.of_nat 8) with (Fp + 240) by lia.
  apply fw_cells_app. split; [exact H2|]. cbn [cells_size csize Nat.add].
  apply cb_cons0. apply cb_empty. lia.
Qed.

(** readv's two delivered writes, by how much was read. *)
Lemma rv2_none : forall m b0 n0 b1, apply_writes (apply_zeros (apply_unmaps m []) []) (readv2_writes b0 n0 b1 []) = m.
Proof. intros. unfold readv2_writes. rewrite firstn_nil, skipn_nil. reflexivity. Qed.

Lemma rv2_one : forall m b0 n0 b1 bs, (1 <= length bs <= Z.to_nat n0)%nat ->
  apply_writes (apply_zeros (apply_unmaps m []) []) (readv2_writes b0 n0 b1 bs) = write_to_mem m (Z_to_bv 64 b0) bs.
Proof.
  intros m b0 n0 b1 bs L. unfold readv2_writes.
  rewrite firstn_all2 by lia. rewrite skipn_all2 by lia.
  destruct bs as [|x bs]; [cbn in L; lia | reflexivity].
Qed.

Lemma rv2_two : forall m b0 n0 b1 bs, (1 <= Z.to_nat n0 < length bs)%nat ->
  apply_writes (apply_zeros (apply_unmaps m []) []) (readv2_writes b0 n0 b1 bs)
  = write_to_mem (write_to_mem m (Z_to_bv 64 b0) (firstn (Z.to_nat n0) bs)) (Z_to_bv 64 b1) (skipn (Z.to_nat n0) bs).
Proof.
  intros m b0 n0 b1 bs L. unfold readv2_writes.
  destruct (firstn (Z.to_nat n0) bs) as [|x l] eqn:E1.
  { apply (f_equal (@length byte)) in E1. rewrite length_firstn in E1. cbn in E1. lia. }
  destruct (skipn (Z.to_nat n0) bs) as [|y l'] eqn:E2.
  { apply (f_equal (@length byte)) in E2. rewrite length_skipn in E2. cbn in E2. lia. }
  reflexivity.
Qed.

(** The iovec pair spilled as four words. *)
Lemma iov2_of_cells : forall m A b0 n0 b1 n1 rest,
  rw_cells usegs m A (C8 b0 :: C8 n0 :: C8 b1 :: C8 n1 :: rest) ->
  bytes_at usegs m A (iovec_bytes [(b0, n0); (b1, n1)]).
Proof.
  intros m A b0 n0 b1 n1 rest [[_ H] _]. cbn [cells_bytes cbytes] in H.
  cbn [iovec_bytes flat_map fst snd]. rewrite app_nil_r.
  apply (proj1 (proj1 (bytes_at_app usegs m A ((le8 b0 ++ le8 n0) ++ (le8 b1 ++ le8 n1)) (cells_bytes rest))
           ltac:(rewrite <- !app_assoc; exact H))).
Qed.

Lemma cb_wr_at : forall m A n l k, rw_cells usegs m A [CB n l] -> 0 <= k <= Z.of_nat n -> wr_at usegs m A k.
Proof.
  intros m A n l k [_ (W0 & W1 & W2)] Hk. cbn [cells_size csize] in W1, W2.
  split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

(** [SysStep.sys_mem_write] for the INNER write of two. *)
Local Ltac mem_write_inner :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem (write_to_mem ?m (Z_to_bv 64 ?B) ?bs) ?a1 ?bs1) ?ro) =>
    change (write_to_mem m (Z_to_bv 64 B) bs) with (write_to_mem m (wa B) bs);
    lazymatch goal with
    | H : rw_cells segs m B [CB ?n ?junk] |- _ =>
        let HB := fresh "HB" in
        pose proof (rw_cells_bound segs m B _ H) as HB; cbn [cells_size csize Nat.add] in HB;
        (try lazymatch goal with
         | HI : mem_inv segs m |- _ =>
             let HI' := fresh "MI" in
             pose proof (mem_inv_syswrite segs m B n junk bs HI H ltac:(lia)) as HI'; clear HI; rename HI' into HI
         end);
        let H' := fresh "DST" in
        pose proof (rw_cells_CB_prefix_write segs m B n junk bs H ltac:(lia)) as H';
        clear H;
        transport_chunks segs m B bs;
        footprint_after_store segs m B bs;
        let m' := fresh "m" in
        gen_mem (write_to_mem m (wa B) bs) m';
        clear HB; try clear m; rename H' into H
    end
  end.

Section WithCeiling.
Context {CE__ : Ceiling}.

Definition stdio_readF_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp fd lk D len lo : Z) (canary : word) (f : mfile) (m : mem) (st : GSt)
    : (list Z * mfile) -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (ev : word) (jd : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs) /\ a0 = wz (zlen (fst r))
    /\ munch [(bv_unsigned sp - SRF_STACK, bv_unsigned sp); (D, D + len); (Fp, Fp + 1264);
              (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ ssp_cells m' canary
    /\ rw_cells usegs m' (errno_addr tp) [C4 ev] /\ gs_p st' = gs_p st
    /\ zlen (fst r) <= len
    /\ rw_cells usegs m' D [CB (length (fst r)) (to_bytes (fst r)); CB (Z.to_nat len - length (fst r)) jd]
    /\ mf_ptr (snd r) = mf_ptr f /\ mf_fd (snd r) = mf_fd f /\ mf_wr (snd r) = mf_wr f
    /\ rfile_act m' Fp fd lk (mf_buf (snd r)) (mf_eof (snd r))
    /\ (zlen (fst r) < len -> mf_buf (snd r) = []).

Section StdioReadFProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (f : mfile) (Fp fd lk D len lo : Z) (canary errv : word) (ju jb jd : list byte).
  Notation usp := (bv_unsigned sp).
  Notation POST := (stdio_readF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd lk D len lo canary
                                     f m0 st).

  Hypothesis FFD : mf_fd f = fd.
  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis FC0 : rw_cells usegs m0 Fp (ffile_cells Fp (wz 8) (Fp + 1264) (Fp + 1264) 0 0 0 fd (wz (-1)) lk (-1)).
  Hypothesis BU0 : rw_cells usegs m0 (Fp + 232) [CB 8 ju].
  Hypothesis BB0 : rw_cells usegs m0 (Fp + 240) [CB 1024 jb].
  Hypothesis FB : mf_buf f = [].
  Hypothesis FE : mf_eof f = false.
  Hypothesis DST0 : rw_cells usegs m0 D [CB (Z.to_nat len) jd].
  Hypothesis LEN : 1 <= len <= 2 ^ 26.
  Hypothesis DSEP : usp <= D.
  Hypothesis DFP : D + len <= Fp \/ Fp + 1264 <= D.
  Hypothesis DTOP : D + len <= 0x800000000000.
  Hypothesis D0 : 0 <= D.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis FPR : Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis LO : lo <= usp - SRF_STACK.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis ERR : rw_cells usegs m0 (errno_addr tp) [C4 errv].
  Hypothesis TP : tp = wz MgU.MallocP.RMallocRep.RATP.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SSP0 : ssp_cells m0 canary.
  Hypothesis SPHI : usp < 0x800000000000.

  Local Ltac br_any :=
    first [ br_lit
          | (let KB := fresh "KB" in if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (exfalso; lia)) ].

  (** [br_any]'s second branch, used where [br_lit] cannot decide the branch's condition. *)
  Local Ltac br_any_sym :=
    let KB := fresh "KB" in if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (exfalso; lia).

  (* __syscall_ret is called inline at each read's count *)

  Lemma stdio_readF_main : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_stdio_read f len) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) (wz D) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) F (wz (symaddr Symbols.Ubsan.s___stdio_read)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof SSP0 as [GOT GUARD]. unfold MgU.P.Layout.got_ssp, MgU.P.Layout.ssp_guard in GOT, GUARD.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    pose proof LO as LO'; unfold SRF_STACK in LO'.
    pose proof (munch_refl [(usp - 96, usp); (D, D + len); (Fp, Fp + 1264); (errno_addr tp, errno_addr tp + 4)] m0)
      as MU.
    pose proof (wmono_refl usegs m0) as WM.
    pose proof ST0 as ST; pose proof MI0 as MI; pose proof ERR as ERRs.
    pose proof FC0 as FC; unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    pose proof BU0 as BU; pose proof BB0 as BB; pose proof DST0 as DST.
    unfold mg_stdio_read; rewrite FFD.
    carve_frame 80%nat ST.
    lazymatch goal with H : rw_cells _ _ (usp + -80) _ |- _ => rename H into FRR end.
    apply implM_steps.
    do 23 zstep8.
    change (Z.b2z (0 <? 1024)) with 1 in *.
    replace (len + - 1) with (len - 1) in * by lia.
    destruct (Z.eq_dec len 1) as [L1 | L2].
    2:{
      (* len >= 2: readv(fd, {dest, len - 1}, {buf, 1024}) *)
      if_cases KL; zify_cond KL; [exfalso; rewrite ?unsigned_lit in KL by lia; lia |].
      do 3 zstep8.
      apply evt_done; cbv beta.
      replace (len =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
      apply implM_bind_cps. unfold g_sys_readv2W. apply implM_get_cps.
      replace (fd_rangeb fd && (0 <? len - 1) && (0 <? FBUFSIZ) && (len - 1 + FBUFSIZ <=? 0x7ffff000)) with true
        by (symmetry; unfold fd_rangeb, FBUFSIZ; repeat rewrite andb_true_iff; repeat split;
            first [apply Z.leb_le | apply Z.ltb_lt]; lia).
      destruct (read_resW st fd (len - 1 + FBUFSIZ)) as [[[r bs] s']|] eqn:RR; [| apply implM_unr].
      pose proof (rr_cases st fd (len - 1 + FBUFSIZ) r bs s' ltac:(unfold FBUFSIZ; lia) RR) as RC.
      eapply implM_pick_z with (a := D). eapply implM_pick_z with (a := Fp + 240).
      apply implM_sysk.
      step_ecall; split.
      { at_node_red; split_spine;
          first [ reflexivity | (unfold MAX_RW_COUNT, FBUFSIZ; lia)
                | (rewrite (sx32_small fd) by lia; reflexivity)
                | (eapply cb_wr_at; [eassumption | unfold FBUFSIZ; lia])
                | (rewrite unsigned_lit by lia; lia)
                | (rewrite unsigned_lit by lia; eapply iov2_of_cells; eassumption) ]. }
      intros rsp u Hd. apply dec_rv2W_Some in Hd as [(Hr & ->) | (Hr & ->)].
      { (* a failed read: the model refuses *)
        cbv beta. apply implM_put_cps. apply implM_ret. apply evt_done. cbv beta.
        lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota zeta in c in change c with c' end.
        replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; lia). apply implM_unr. }
      destruct RC as [(Hr' & _) | (Er & Lr)]; [lia |]. unfold zlen in Er, Lr. unfold FBUFSIZ in Lr. subst r.
      cbv beta. apply implM_put_cps. apply implM_ret.
      unfold len_word. sys_nret.
      (* readv's writes: none, all into dest, or dest's len - 1 then the buffer *)
      destruct (Nat.eq_dec (length bs) 0) as [B0 | B0];
        [| destruct (le_lt_dec (length bs) (Z.to_nat (len - 1))) as [B1 | B1]].
      - destruct bs as [|x bs']; [|cbn in B0; discriminate]. rewrite rv2_none.
        zstep8.
        call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
        try clear ST; rename PC into ST; rename POST into ERR2.
        unfold sysret_val, sysret_errno in *.
        lazymatch goal with |- context [errno_of (Z_to_bv 64 ?z)] => rewrite (errno_of_lit z) in * by (cbn; lia) end.
        (* 0 bytes: F_EOF *)
        zstep8. br_any. zstep8. br_any. do 5 zstep8.
        do 3 zstep8. if_refl. do 8 zstep8.
        release_frame FRR ST (bv_unsigned sp).
        apply evt_done; cbv beta.
        lazymatch goal with |- implM _ ?c _ _ _ =>
          let c' := eval cbn [length Z.of_nat Z.ltb Z.eqb Z.compare] in c in change c with c' end.
        apply implM_ret.
        replace (Z.lor (bv_unsigned (sx32 (wz 8))) 16) with 24 in FC by (vm_compute; reflexivity).
        unfold stdio_readF_post; sys_finish.
        all: try (split; [exact GOT | exact GUARD]).
        all: try exact ERR2.
        all: try exact (rr_p _ _ _ _ _ _ RR).
        all: try (unfold zlen; cbn [fst length Z.of_nat]; lia).
        all: try (cbn [length to_bytes map fst]; rewrite Nat.sub_0_r; apply cb_cons0; exact DST).
        all: try reflexivity.
        all: try (intros HZ; first [ (cbn [snd mf_buf mf_with_eof]; exact FB)
          | (exfalso; cbn [fst] in HZ; unfold zlen in HZ;
             rewrite ?sr_firstn_map, ?length_map, ?EF, ?length_app in HZ; cbn [length] in HZ; lia) ]).
        all: cbn [mf_buf mf_eof mf_with_eof snd]; rewrite FB.
        all: exists (Fp + 1264), ju, jb, [].
        all: split; [lia | split; [unfold zlen; cbn; lia | split]].
        all: [> unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK, zlen; cbn [length Z.of_nat];
                rewrite Z.add_0_r; exact FC
            | replace (Fp + 1264 - (Fp + 240)) with 1024 by lia; replace (Fp + 1264 - (Fp + 1264)) with 0 by lia;
              cbn [length to_bytes map Z.to_nat Nat.sub]; apply rbuf_drained; [lia | lia | exact BU | exact BB] ].
      - rewrite rv2_one by lia. sys_mem_write.
        zstep8.
        call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
        try clear ST; rename PC into ST; rename POST into ERR2.
        unfold sysret_val, sysret_errno in *.
        lazymatch goal with |- context [errno_of (Z_to_bv 64 ?z)] => rewrite (errno_of_lit z) in * by (cbn; lia) end.
        (* at most len - 1 bytes: all in dest *)
        zstep8. br_any. do 2 zstep8. br_any_sym. do 2 zstep8.
        do 3 zstep8. if_refl. do 8 zstep8.
        release_frame FRR ST (bv_unsigned sp).
        apply evt_done; cbv beta.
        replace (Z.of_nat (length bs) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (Z.of_nat (length bs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (Z.of_nat (length bs) <=? len - 1) with true by (symmetry; apply Z.leb_le; lia).
        lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota zeta in c in change c with c' end.
        apply implM_ret.
        replace (Z.of_nat (length bs)) with (Z.of_nat (length (map bv_unsigned bs))) by (rewrite length_map; reflexivity).
        unfold stdio_readF_post; sys_finish.
        all: try (split; [exact GOT | exact GUARD]).
        all: try exact ERR2.
        all: try exact (rr_p _ _ _ _ _ _ RR).
        all: try (unfold zlen; cbn [fst]; rewrite length_map; lia).
        all: try (cbn [fst]; rewrite length_map, to_bytes_unsigned; exact DST).
        all: try reflexivity.
        all: try (intros HZ; first [ (cbn [snd mf_buf mf_with_eof]; exact FB)
          | (exfalso; cbn [fst] in HZ; unfold zlen in HZ;
             rewrite ?sr_firstn_map, ?length_map, ?EF, ?length_app in HZ; cbn [length] in HZ; lia) ]).
        all: cbn [snd]; rewrite FB, FE.
        all: exists (Fp + 1264), ju, jb, [].
        all: split; [lia | split; [unfold zlen; cbn; lia | split]].
        all: [> unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK, zlen; cbn [length Z.of_nat];
                rewrite Z.add_0_r; exact FC
            | replace (Fp + 1264 - (Fp + 240)) with 1024 by lia; replace (Fp + 1264 - (Fp + 1264)) with 0 by lia;
              cbn [length to_bytes map Z.to_nat Nat.sub]; apply rbuf_drained; [lia | lia | exact BU | exact BB] ].
      - rewrite rv2_two by lia.
        assert (L0 : length (firstn (Z.to_nat (len - 1)) bs) = Z.to_nat (len - 1)) by (rewrite length_firstn; lia).
        assert (L1 : length (skipn (Z.to_nat (len - 1)) bs) = (length bs - Z.to_nat (len - 1))%nat)
          by (rewrite length_skipn; lia).
        remember (firstn (Z.to_nat (len - 1)) bs) as bs0 eqn:E0.
        remember (skipn (Z.to_nat (len - 1)) bs) as bs1 eqn:E1.
        mem_write_inner.
        sys_mem_write.
        (* the cells of symbolic size hidden, carried by a second munch whose window misses them *)
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (munch_refl [(usp - 96, usp); (D + (len - 1), D + len); (Fp, Fp + 232);
                                  (errno_addr tp, errno_addr tp + 4)] mm) as MU2;
          pose proof (wmono_refl usegs mm) as WM2 end.
        change [CB (length bs0) bs0; CB (Z.to_nat len - length bs0) (skipn (length bs0) jd)]
          with ([CB (length bs0) bs0] ++ [CB (Z.to_nat len - length bs0) (skipn (length bs0) jd)]) in DST.
        apply fw_cells_app in DST as [DSTa DSTb]. cbn [cells_size csize] in DSTb. rewrite Nat.add_0_r, L0 in DSTb.
        replace (D + Z.of_nat (Z.to_nat (len - 1))) with (D + (len - 1)) in DSTb by lia.
        replace (Z.to_nat len - Z.to_nat (len - 1))%nat with 1%nat in DSTb by lia.
        srh_hide DSTa. srh_hide BB.
        zstep8.
        call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
        try clear ST; rename PC into ST; rename POST into ERR2.
        unfold sysret_val, sysret_errno in *.
        lazymatch goal with |- context [errno_of (Z_to_bv 64 ?z)] => rewrite (errno_of_lit z) in * by (cbn; lia) end.
        (* more than len - 1 bytes: rpos = buf, rend = buf + the rest, dest[len - 1] = *rpos++ *)
        zstep8. br_any. do 2 zstep8. br_any_sym.
        do 6 zstep8. zstep8. br_lit. do 2 zstep8.
        (* *rpos: the buffer's first byte, read by hand *)
        unfold srh in BB.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (rw_cells_transport usegs _ _ mm _ _ BB MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia))
            as BBn end.
        destruct bs1 as [|xb1 rb1]; [cbn [length] in L1; lia |].
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          lazymatch type of BBn with rw_cells _ _ _ ?cs =>
            pose proof (u8ro_read usegs mm (Fp + 240) (cells_bytes cs) 0 xb1 (wz (Fp + 240)) (proj2 (proj1 BBn)) eq_refl
                          ltac:(lia) ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDB end end.
        zstep8. replace (D + (len - 1)) with (D + len + -1) in DSTb by lia. do 2 zstep8.
        rewrite le1_byte. mem_after_store. zstep8.
        do 3 zstep8. if_refl. do 8 zstep8.
        release_frame FRR ST (bv_unsigned sp).
        apply evt_done; cbv beta.
        replace (Z.of_nat (length bs) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (Z.of_nat (length bs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (Z.of_nat (length bs) <=? len - 1) with false by (symmetry; apply Z.leb_gt; lia).
        lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota zeta in c in change c with c' end.
        apply implM_ret.
        (* the bytes dest got: firstn len bs = bs0 ++ [xb1]; the buffer keeps rb1 *)
        assert (EF : firstn (Z.to_nat len) bs = bs0 ++ [xb1]).
        { replace (Z.to_nat len) with (S (Z.to_nat (len - 1))) by lia. subst bs0. eapply firstn_snoc_skip. symmetry. exact E1. }
        assert (ES : skipn (Z.to_nat len) bs = rb1).
        { replace (Z.to_nat len) with (S (Z.to_nat (len - 1))) by lia.
          change (S (Z.to_nat (len - 1))) with (1 + Z.to_nat (len - 1))%nat. rewrite <- skipn_skipn, <- E1. reflexivity. }
        assert (LB0' : length bs0 = Z.to_nat (len - 1)) by exact L0.
        unfold srh in DSTa.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (rw_cells_transport usegs _ _ mm _ _ DSTa MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia))
            as DSTa2;
          pose proof (rw_cells_transport usegs _ _ mm _ _ BB MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia))
            as BB2 end.
        unfold stdio_readF_post; sys_finish.
        all: try (split; [exact GOT | exact GUARD]).
        all: try exact ERR2.
        all: try exact (rr_p _ _ _ _ _ _ RR).
        all: try (cbn [fst]; unfold zlen; rewrite sr_firstn_map, length_map, EF, length_app; cbn [length]; lia).
        all: try (f_equal; cbn [fst]; unfold zlen; rewrite sr_firstn_map, length_map, EF, length_app; cbn [length]; lia).
        all: try reflexivity.
        all: try (intros HZ; first [ (cbn [snd mf_buf mf_with_eof]; exact FB)
          | (exfalso; cbn [fst] in HZ; unfold zlen in HZ;
             rewrite ?sr_firstn_map, ?length_map, ?EF, ?length_app in HZ; cbn [length] in HZ; lia) ]).
        all: try (cbn [fst]; rewrite sr_firstn_map, length_map, to_bytes_unsigned, EF, length_app; cbn [length];
                  replace (Z.to_nat len - (length bs0 + 1))%nat with 0%nat by lia;
                  apply cb_snoc0; apply cb_merge2; [exact DSTa2 |];
                  rewrite LB0'; replace (D + Z.of_nat (Z.to_nat (len - 1))) with (D + len + -1) by lia;
                  apply rw_c1_cb; exact DSTb).
        all: cbn [snd mf_buf mf_eof mf_with_buf]; rewrite FE; rewrite sr_skipn_map, ES.
        all: exists (Fp + 241), ju, [xb1], (skipn (length (xb1 :: rb1)) jb).
        all: cbn [length] in L1, BB2.
        all: split; [lia | split; [unfold zlen; rewrite length_map; lia | split]].
        all: [> unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK, zlen; rewrite length_map;
                replace (Fp + 241 + Z.of_nat (length rb1)) with (Fp + 240 + (Z.of_nat (length bs) + - (len - 1))) by lia;
                exact FC
            | replace (Fp + 241 - (Fp + 240)) with 1 by lia; replace (Fp + 1264 - (Fp + 241)) with 1023 by lia;
              rewrite length_map, to_bytes_unsigned; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add];
              apply rbuf_after; [exact BU | exact BB2] ].
    }
    (* len = 1: read(fd, buf, 1024) of the buffer alone *)
    if_cases KL; zify_cond KL; [| exfalso; rewrite ?unsigned_lit in KL by lia; lia].
    zstep8.
    apply evt_done; cbv beta.
    replace (len =? 1) with true by (symmetry; apply Z.eqb_eq; exact L1).
    lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
    apply implM_bind_cps. unfold g_sys_readW. apply implM_get_cps.
    replace (fd_rangeb fd && (0 <? FBUFSIZ) && (FBUFSIZ <=? 0x7ffff000)) with true
      by (symmetry; unfold fd_rangeb, FBUFSIZ; repeat rewrite andb_true_iff; repeat split;
          first [apply Z.leb_le | apply Z.ltb_lt]; lia).
    destruct (read_resW st fd FBUFSIZ) as [[[r bs] s']|] eqn:RR; [| apply implM_unr].
    pose proof (rr_cases st fd FBUFSIZ r bs s' ltac:(unfold FBUFSIZ; lia) RR) as RC.
    eapply implM_pick_z with (a := Fp + 240).
    apply implM_sysk.
    step_ecall; split.
    { at_node_red; split_spine;
        first [ reflexivity | (unfold FBUFSIZ; lia) | (unfold MAX_RW_COUNT, FBUFSIZ; lia)
              | (rewrite (sx32_small fd) by lia; reflexivity)
              | (eapply cb_wr_at; [eassumption | unfold FBUFSIZ; lia])
              | (rewrite unsigned_lit by lia; lia) ]. }
    intros rsp u Hd. apply dec_rdW_Some in Hd. apply dec_read_Some in Hd; [| unfold FBUFSIZ; lia].
    destruct RC as [(Hr & ->) | (Er & Lr)].
    { (* a failed read: the model refuses *)
      cbv beta. apply implM_put_cps. apply implM_ret. apply evt_done. cbv beta.
      lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota zeta in c in change c with c' end.
      replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; lia). apply implM_unr. }
    unfold zlen in Er, Lr. unfold FBUFSIZ in Lr. subst r.
    unfold rd_ansW in Hd. replace (Z.of_nat (length bs) <? 0) with false in Hd by (symmetry; apply Z.ltb_ge; lia).
    cbv beta iota in Hd. destruct Hd as [-> Hlen].
    cbv beta. apply implM_put_cps. apply implM_ret.
    destruct (Nat.eq_dec (length bs) 0) as [B0 | B0].
    - (* 0 bytes: F_EOF *)
      destruct bs as [|x bs']; [| cbn in B0; discriminate].
      cbn [LinuxProcessSemantics.LinuxProcessSem.Sys.Uaccess.delivered_writes]. sys_nret.
      zstep8.
      call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
      try clear ST; rename PC into ST; rename POST into ERR2.
      unfold sysret_val, sysret_errno in *.
      lazymatch goal with |- context [errno_of (Z_to_bv 64 ?z)] => rewrite (errno_of_lit z) in * by (cbn; lia) end.
      zstep8. br_any. zstep8. br_any. do 5 zstep8.
      do 3 zstep8. if_refl. do 8 zstep8.
      release_frame FRR ST (bv_unsigned sp).
      apply evt_done; cbv beta.
      lazymatch goal with |- implM _ ?c _ _ _ =>
        let c' := eval cbn [length Z.of_nat Z.ltb Z.eqb Z.compare] in c in change c with c' end.
      apply implM_ret.
      replace (Z.lor (bv_unsigned (sx32 (wz 8))) 16) with 24 in FC by (vm_compute; reflexivity).
      unfold stdio_readF_post; sys_finish.
      all: try (split; [exact GOT | exact GUARD]).
      all: try exact ERR2.
      all: try exact (rr_p _ _ _ _ _ _ RR).
      all: try (unfold zlen; cbn [fst length Z.of_nat]; lia).
      all: try (cbn [length to_bytes map fst]; rewrite Nat.sub_0_r; apply cb_cons0; exact DST).
      all: try reflexivity.
      all: try (intros HZ; first [ (cbn [snd mf_buf mf_with_eof]; exact FB)
        | (exfalso; cbn [fst] in HZ; unfold zlen in HZ;
           rewrite ?sr_firstn_map, ?length_map, ?EF, ?length_app in HZ; cbn [length] in HZ; lia) ]).
      all: cbn [mf_buf mf_eof mf_with_eof snd]; rewrite FB.
      all: exists (Fp + 1264), ju, jb, [].
      all: split; [lia | split; [unfold zlen; cbn; lia | split]].
      all: [> unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK, zlen; cbn [length Z.of_nat];
              rewrite Z.add_0_r; exact FC
          | replace (Fp + 1264 - (Fp + 240)) with 1024 by lia; replace (Fp + 1264 - (Fp + 1264)) with 0 by lia;
            cbn [length to_bytes map Z.to_nat Nat.sub]; apply rbuf_drained; [lia | lia | exact BU | exact BB] ].
    - (* 1 to 1024 bytes into the buffer: rpos = buf, rend = buf + cnt, dest[0] = *rpos++ *)
      sys_nret.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        pose proof (munch_refl [(usp - 96, usp); (D + (len - 1), D + len); (Fp, Fp + 232);
                                (errno_addr tp, errno_addr tp + 4)] mm) as MU2;
        pose proof (wmono_refl usegs mm) as WM2 end.
      replace (Z.to_nat len) with 1%nat in DST by lia.
      replace D with (D + len + -1) in DST by lia.
      srh_hide BB.
      zstep8.
      call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
      try clear ST; rename PC into ST; rename POST into ERR2.
      unfold sysret_val, sysret_errno in *.
      lazymatch goal with |- context [errno_of (Z_to_bv 64 ?z)] => rewrite (errno_of_lit z) in * by (cbn; lia) end.
      zstep8. br_any. do 2 zstep8. br_any_sym.
      do 6 zstep8. zstep8. br_lit. do 2 zstep8.
      (* *rpos: the buffer's first byte, read by hand *)
      unfold srh in BB.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        pose proof (rw_cells_transport usegs _ _ mm _ _ BB MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia))
          as BBn end.
      destruct bs as [|xq1 rq1]; [exfalso; apply B0; reflexivity |].
      assert (LB : Z.of_nat (length (xq1 :: rq1)) = 1 + Z.of_nat (length rq1)) by (cbn [length]; lia).
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        lazymatch type of BBn with rw_cells _ _ _ ?cs =>
          pose proof (u8ro_read usegs mm (Fp + 240) (cells_bytes cs) 0 xq1 (wz (Fp + 240)) (proj2 (proj1 BBn)) eq_refl
                        ltac:(lia) ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDB end end.
      zstep8. do 2 zstep8.
      rewrite le1_byte. mem_after_store. zstep8.
      do 3 zstep8. if_refl. do 8 zstep8.
      release_frame FRR ST (bv_unsigned sp).
      apply evt_done; cbv beta.
      replace (Z.of_nat (length (xq1 :: rq1)) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (Z.of_nat (length (xq1 :: rq1)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.of_nat (length (xq1 :: rq1)) <=? len - 1) with false by (symmetry; apply Z.leb_gt; lia).
      lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota zeta in c in change c with c' end.
      apply implM_ret.
      assert (EF : firstn (Z.to_nat len) (map bv_unsigned (xq1 :: rq1)) = [bv_unsigned xq1])
        by (replace (Z.to_nat len) with 1%nat by lia; reflexivity).
      assert (ES : skipn (Z.to_nat len) (map bv_unsigned (xq1 :: rq1)) = map bv_unsigned rq1)
        by (replace (Z.to_nat len) with 1%nat by lia; reflexivity).
      rewrite EF, ES.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        pose proof (rw_cells_transport usegs _ _ mm _ _ BB MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia))
          as BB2 end.
      unfold stdio_readF_post; sys_finish.
      all: try (split; [exact GOT | exact GUARD]).
      all: try exact ERR2.
      all: try exact (rr_p _ _ _ _ _ _ RR).
      all: try (cbn [fst]; unfold zlen; cbn [length]; lia).
      all: try (f_equal; cbn [fst]; unfold zlen; cbn [length]; lia).
      all: try reflexivity.
      all: try (intros HZ; first [ (cbn [snd mf_buf mf_with_eof]; exact FB)
        | (exfalso; cbn [fst] in HZ; unfold zlen in HZ;
           rewrite ?sr_firstn_map, ?length_map, ?EF, ?length_app in HZ; cbn [length] in HZ; lia) ]).
      all: try (cbn [fst]; change (to_bytes [bv_unsigned xq1]) with (to_bytes (map bv_unsigned [xq1]));
                rewrite to_bytes_unsigned; cbn [length];
                replace (Z.to_nat len - 1)%nat with 0%nat by lia;
                apply cb_snoc0; replace D with (D + len + -1) by lia; apply rw_c1_cb; exact DST).
      all: cbn [snd mf_buf mf_eof mf_with_buf]; rewrite FE.
      all: exists (Fp + 241), ju, [xq1], (skipn (length (xq1 :: rq1)) jb).
      all: cbn [length] in Lr, BB2.
      all: split; [lia | split; [unfold zlen; rewrite length_map; lia | split]].
      all: [> unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK, zlen; rewrite length_map;
              replace (Fp + 241 + Z.of_nat (length rq1)) with (Fp + 240 + (Z.of_nat (length (xq1 :: rq1)) + - (len - 1)))
                by lia;
              exact FC
          | replace (Fp + 241 - (Fp + 240)) with 1 by lia; replace (Fp + 1264 - (Fp + 241)) with 1023 by lia;
            rewrite length_map, to_bytes_unsigned; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add];
            apply rbuf_after; [exact BU | exact BB2] ].
  Qed.

End StdioReadFProof.

(** __stdio_read(f, dest, len) on a drained read FILE (what __toread leaves), 1 <= len. *)
Definition stdio_readF_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (f : mfile) (Fp fd lk D len lo : Z)
         (canary errv : word) (ju jb jd : list byte),
    mf_fd f = fd -> 3 <= fd < 2 ^ 31 ->
    rw_cells usegs m Fp (ffile_cells Fp (wz 8) (Fp + 1264) (Fp + 1264) 0 0 0 fd (wz (-1)) lk (-1)) ->
    rw_cells usegs m (Fp + 232) [CB 8 ju] -> rw_cells usegs m (Fp + 240) [CB 1024 jb] ->
    mf_buf f = [] -> mf_eof f = false ->
    rw_cells usegs m D [CB (Z.to_nat len) jd] -> 1 <= len <= 2 ^ 26 ->
    bv_unsigned sp <= D -> (D + len <= Fp \/ Fp + 1264 <= D) -> D + len <= 0x800000000000 -> 0 <= D ->
    0 < Fp -> Fp + 1264 <= lo -> (Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp) ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - SRF_STACK -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
    rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz MgU.MallocP.RMallocRep.RATP -> mem_inv usegs m -> ssp_cells m canary ->
    a0 = wz Fp -> a1 = wz D -> a2 = wz len ->
    implM usegs (mg_stdio_read f len) st
      (stdio_readF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd lk D len lo canary f m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s___stdio_read)) fc None m (seg_rom usegs)).

Theorem stdio_readF_proof : stdio_readF_stmt.
Proof.
  unfold stdio_readF_stmt. intros until jd.
  intros FFD FD FC BU BB FB FE DST LEN DSEP DFP DTOP D0 Fp0 FPLO FPR ST LO GLO ERR TP MI SSP -> -> ->.
  assert (SPHI : bv_unsigned sp < 0x800000000000) by lia.
  eapply stdio_readF_main; try eassumption; lia.
Qed.

End WithCeiling.
