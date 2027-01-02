(** * MgH.MgFrame — minigzip S2 (       ): what a call's frame keeps of the harness's memory.
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

    A callee's [gframe] at its [sp] keeps every byte the caller keeps ([gkept]: above sp, in a client block, a
    static) outside the call's interval list.  From it: memory agreement on a kept range ([agree_gframeW]),
    [keeps] on a kept interval list ([keeps_gframeW]), the frame raised to the caller's sp ([gframeW_upE]: any env
    of the same caller and lo bounds the kept bytes below sp), and the transport of the harness's facts: a write
    FILE ([wfile_st]), the open-file list ([ofl_cells]), stderr ([stderr_wfile]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Mem Cells Ceiling Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** A kept byte below any bound [X] lies below [lo] (the client's blocks and the statics do). *)
Lemma gkept_low : forall c s m O sp tp lo X a, genv c s m O sp tp lo -> gkept c X a -> a < X -> a < lo.
Proof.
  intros c s m O sp tp lo X a E [H|[(b & Hb & Ha)|H]] Hlt; [lia| |].
  - destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H & _). lia.
  - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

(** The frame raised from the callee's [sp'] to the caller's [sp], given an env of the caller at any sp. *)
Lemma gframe_upE : forall c s0 m0 O spE tp lo s s' m m' sp sp' X X0,
  genv c s0 m0 O spE tp lo -> gframe c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X0 x -> (x < lo \/ bv_unsigned sp <= x) -> outside X x) ->
  gframe c s s' m m' sp X0.
Proof.
  intros c s0 m0 O spE tp lo s s' m m' sp sp' X X0 E (Hk & H2 & H3 & H4) Hsp HX.
  split; [| exact (conj H2 (conj H3 H4))].
  intros a Ha Hkept Hout. apply Hk; [exact Ha | | ].
  - destruct Hkept as [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact H].
  - apply HX; [exact Hout|].
    destruct (Z.ltb_spec0 a (bv_unsigned sp)) as [Hlt|Hge]; [left| right; lia].
    exact (gkept_low c s0 m0 O spE tp lo (bv_unsigned sp) a E Hkept Hlt).
Qed.

Lemma gframeW_upE : forall c s0 m0 O spE tp lo s s' m m' sp sp' X X0,
  genvW c s0 m0 O spE tp lo -> gframeW c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X0 x -> (x < lo \/ bv_unsigned sp <= x) -> outside X x) ->
  gframeW c s s' m m' sp X0.
Proof.
  intros c s0 m0 O spE tp lo s s' m m' sp sp' X X0 E H Hsp HX.
  apply genvW_genv in E. apply gframeW_gframe in H. apply gframeW_gframe.
  destruct H as [H1 H2]. split; [| exact H2].
  exact (gframe_upE c (gclean s0) m0 O spE tp lo _ _ m m' sp sp' X X0 (proj1 E) H1 Hsp HX).
Qed.

(** Memory agreement on a kept range outside the call's intervals. *)
Lemma agree_gframe : forall c s s' m m' sp X A n,
  gframe c s s' m m' sp X -> 0 <= A -> A + n <= 2 ^ 64 ->
  (forall a, A <= a < A + n -> gkept c (bv_unsigned sp) a /\ outside X a) -> agree_on m m' A n.
Proof.
  intros c s s' m m' sp X A n (Hk & _) H0 H1 H x Hx.
  pose proof (bv_unsigned_in_range 64 x) as Rx. unfold bv_modulus in Rx. cbn in Rx.
  destruct (H (bv_unsigned x) Hx) as [K O].
  destruct (Hk (bv_unsigned x) ltac:(lia) K O) as [E _]. unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

Lemma agree_gframeW : forall c s s' m m' sp X A n,
  gframeW c s s' m m' sp X -> 0 <= A -> A + n <= 2 ^ 64 ->
  (forall a, A <= a < A + n -> gkept c (bv_unsigned sp) a /\ outside X a) -> agree_on m m' A n.
Proof.
  intros c s s' m m' sp X A n H. apply gframeW_gframe in H. destruct H as [H _].
  exact (agree_gframe c _ _ m m' sp X A n H).
Qed.

(** [keeps] on intervals the caller keeps, outside the call's. *)
Lemma keeps_gframeW : forall c s s' m m' sp X K,
  gframeW c s s' m m' sp X ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ outside K a -> gkept c (bv_unsigned sp) a /\ outside X a) -> keeps usegs K m m'.
Proof.
  intros c s s' m m' sp X K H HK x Hx. apply gframeW_gframe in H. destruct H as [(Hk & _) _].
  pose proof (bv_unsigned_in_range 64 x) as Rx. unfold bv_modulus in Rx. cbn in Rx.
  destruct (HK (bv_unsigned x) Rx Hx) as [K1 O1].
  destruct (Hk (bv_unsigned x) Rx K1 O1) as [E W]. unfold wa in E, W. rewrite Z_to_bv_bv_unsigned in E, W. exact (conj E W).
Qed.

(** Kept bytes: above sp, in a client block (the blocks [cl_add] hands over), a static. *)
Lemma gkept_above : forall c sp a, sp <= a -> gkept c sp a.
Proof. intros c sp a H. left. exact H. Qed.

Lemma gkept_blk : forall c sp b a, In b (cl_LB c) -> blk_addr b <= a < blk_addr b + blk_size b -> gkept c sp a.
Proof. intros c sp b a Hb Ha. right. left. exists b. split; [exact Hb| exact Ha]. Qed.

Lemma gkept_add : forall O c sp p n a, In (p, n) O -> gaddr p <= a < gaddr p + n -> gkept (cl_add O c) sp a.
Proof.
  intros O c sp p n a Hin Ha. apply (gkept_blk _ sp (oblock (p, n))).
  - unfold cl_add. cbn [cl_LB]. apply in_or_app. left. unfold oblocks. apply in_map. exact Hin.
  - unfold oblock, blk_addr, blk_size, gaddr in *. cbn. destruct p as [bp A]. cbn in *. lia.
Qed.

Lemma gkept_static : forall c sp a, gstatic a 1 -> gkept c sp a.
Proof. intros c sp a H. right. right. exact H. Qed.

(** The harness's cells survive an agreeing memory. *)
Lemma wfile_st_agree : forall m m' Fp fd lk b, wfile_st m Fp fd lk b -> agree_on m m' Fp FILE_BLOCK ->
  wfile_st m' Fp fd lk b.
Proof.
  intros m m' Fp fd lk b H Hag. unfold FILE_BLOCK in Hag.
  destruct H as [(Eb & H1 & junk & H2) | (Hb & H1 & u & j & H2)].
  - left. split; [exact Eb|]. split.
    + apply (rw_cells_agree usegs m m' _ _ H1). rewrite ffile_cells_size. intros x Hx. apply Hag. lia.
    + exists junk. apply (rw_cells_agree usegs m m' _ _ H2). cbn [cells_size csize]. intros x Hx. apply Hag. lia.
  - right. split; [exact Hb|]. split.
    + apply (rw_cells_agree usegs m m' _ _ H1). rewrite ffile_cells_size. intros x Hx. apply Hag. lia.
    + exists u, j. apply (rw_cells_agree usegs m m' _ _ H2). cbn [cells_size csize]. unfold zlen in Hb.
      intros x Hx. apply Hag. lia.
Qed.

(** Four unknown bytes are a 32-bit cell; an array is a byte block; memory a frame leaves alone agrees. *)
Lemma le4_le_bytes_to_word : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (bytes_le_to_Z bs)) with ((bytes_le_to_Z bs) mod 2^64)%Z.
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia. rewrite <- L. apply Z_to_le_bytes_of_bytes.
Qed.

Lemma rw_cells_cb4_c4 : forall m A bs, rw_cells usegs m A [CB 4 bs] -> rw_cells usegs m A [C4 (le_bytes_to_word bs)].
Proof.
  intros m A bs [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [L _].
  split; [split|].
  - cbn. split; exact I.
  - cbn [cells_bytes cbytes] in *. rewrite le4_le_bytes_to_word by exact L. exact Hb.
  - cbn [cells_size csize] in *. exact Hw.
Qed.

Lemma rw_cells_of_u8arr : forall m A bs, u8arr usegs m A bs -> rw_cells usegs m A [CB (length bs) bs].
Proof.
  intros m A bs [Hb Hw]. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.

Lemma agree_of_munch : forall W m m' A n, munch W m m' -> (forall a, A <= a < A + n -> outside W a) ->
  agree_on m m' A n.
Proof. intros W m m' A n H HW x Hx. apply H, HW, Hx. Qed.

Lemma wfile_st_buf : forall m Fp fd lk b, wfile_st m Fp fd lk b -> zlen b <= 1024.
Proof. intros m Fp fd lk b H. unfold wfile_st in H. destruct H as [(Eb & _ & _) | (H & _ & _)]; [subst b; unfold zlen; cbn [length]; lia| exact H]. Qed.

Lemma ofl_cells_agree : forall m m' h, ofl_cells m h -> agree_on m m' OFL_LOCK 16 -> ofl_cells m' h.
Proof.
  intros m m' h [H1 H2] Hag. unfold OFL_LOCK, OFL_HEAD in *. split.
  - apply (rw_cells_agree usegs m m' _ _ H1). cbn [cells_size csize]. intros x Hx. apply Hag. lia.
  - apply (rw_cells_agree usegs m m' _ _ H2). cbn [cells_size csize]. intros x Hx. apply Hag. lia.
Qed.

Lemma stderr_wfile_agree : forall m m', stderr_wfile m -> agree_on m m' RSTDERR 232 -> stderr_wfile m'.
Proof.
  intros m m' (flags & mode & e & wend & tail & H & FL) Hag. exists flags, mode, e, wend, tail. split; [| exact FL].
  apply (rw_cells_agree usegs m m' _ _ H). cbn [cells_size csize file_cells]. intros x Hx. apply Hag. lia.
Qed.

(** An owned block lies in the heap, below the stack. *)
Lemma genvW_blk : forall c s m O sp tp lo p n, genvW c s m O sp tp lo -> In (p, n) O ->
  0 < gaddr p /\ 0 <= n /\ gaddr p + n <= lo.
Proof.
  intros c s m O sp tp lo p n H Hin. apply genvW_genv in H. destruct H as [H _].
  assert (Hb : In (oblock (p, n)) (oblocks O ++ cl_LB c)) by (apply in_or_app; left; unfold oblocks; apply in_map; exact Hin).
  destruct (genv_block c (gclean s) m O sp tp lo _ H Hb) as (A & B & C & _).
  unfold oblock, blk_addr, blk_size, gaddr in *. destruct p as [bp q]. cbn in *. lia.
Qed.

Lemma genvW_blk_img : forall c s m O sp tp lo p n, genvW c s m O sp tp lo -> In (p, n) O ->
  gaddr p + n <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= gaddr p.
Proof.
  intros c s m O sp tp lo p n H Hin. apply genvW_genv in H. destruct H as [H _].
  assert (Hb : In (oblock (p, n)) (oblocks O ++ cl_LB c)) by (apply in_or_app; left; unfold oblocks; apply in_map; exact Hin).
  destruct (genv_block c (gclean s) m O sp tp lo _ H Hb) as (_ & _ & _ & D).
  unfold oblock, blk_addr, blk_size, gaddr in *. destruct p as [bp q]. cbn in *. lia.
Qed.

Lemma outside_app_l : forall (l1 l2 : list (Z * Z)) a, outside (l1 ++ l2) a -> outside l1 a.
Proof.
  induction l1 as [|[x y] l1 IH]; intros l2 a H; cbn [app outside] in *; [exact I|].
  destruct H as [H1 H2]. split; [exact H1| exact (IH l2 a H2)].
Qed.

Lemma fp_of_app : forall (O1 O2 : list (gptr * Z)), fp_of gaddr (O1 ++ O2) = fp_of gaddr O1 ++ fp_of gaddr O2.
Proof. intros O1 O2. unfold fp_of. apply map_app. Qed.

(** A byte of an owned interval list lies in one of its blocks. *)
Lemma not_outside_fp : forall (O : list (gptr * Z)) a, ~ outside (fp_of gaddr O) a ->
  exists p n, In (p, n) O /\ gaddr p <= a < gaddr p + n.
Proof.
  intros O a H. destruct (not_outside_in _ a H) as (lo & hi & Hin & Ha).
  unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & E & Hin). cbn in E. inversion E; subst.
  exists p, n. split; [exact Hin| lia].
Qed.

(** An owned byte lies in the heap: below the stack, outside the image's statics. *)
Lemma genvW_fp : forall c s m O sp tp lo a, genvW c s m O sp tp lo -> ~ outside (fp_of gaddr O) a ->
  0 < a < lo /\ (a < 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= a).
Proof.
  intros c s m O sp tp lo a H Hn. destruct (not_outside_fp O a Hn) as (p & n & Hin & Hr).
  destruct (genvW_blk c s m O sp tp lo p n H Hin) as (A & B & C).
  destruct (genvW_blk_img c s m O sp tp lo p n H Hin) as [D|D]; lia.
Qed.

(** The blocks handed to a callee as its caller's stay as they were. *)
Lemma keeps_add_gframeW : forall O c s s' m m' sp X,
  gframeW (cl_add O c) s s' m m' sp X ->
  (forall a, ~ outside (fp_of gaddr O) a -> outside X a) -> keeps usegs (fp_of gaddr O) m m'.
Proof.
  intros O c s s' m m' sp X H HX. apply (keeps_gframeW _ _ _ m m' sp X _ H).
  intros a Ha Hn. split; [| exact (HX a Hn)].
  destruct (not_outside_fp O a Hn) as (p & n & Hin & Hr). exact (gkept_add O c _ p n a Hin Hr).
Qed.

(** Cells above the callee's sp, outside its intervals, survive the call. *)
Lemma rw_cells_after : forall c s s' m m' sp X A cs,
  gframeW c s s' m m' sp X -> rw_cells usegs m A cs -> bv_unsigned sp <= A ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> outside X a) -> rw_cells usegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs H Hc Hsp HX. pose proof (rw_cells_bound usegs m A cs Hc) as Hb.
  apply (rw_cells_agree usegs m m' A cs Hc). apply (agree_gframeW _ _ _ m m' sp X _ _ H); [lia| lia|].
  intros a Ha. split; [apply gkept_above; lia| exact (HX a Ha)].
Qed.

Lemma u8arr_after : forall c s s' m m' sp X A bs,
  gframeW c s s' m m' sp X -> u8arr usegs m A bs -> bv_unsigned sp <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> outside X a) -> u8arr usegs m' A bs.
Proof.
  intros c s s' m m' sp X A bs H Hu Hsp Hhi HX. pose proof (bv_unsigned_in_range 64 sp) as R.
  unfold bv_modulus in R. cbn in R.
  apply (u8arr_agree usegs m m' A bs Hu). apply (agree_gframeW _ _ _ m m' sp X _ _ H); [lia| lia|].
  intros a Ha. split; [apply gkept_above; lia| exact (HX a Ha)].
Qed.

(** The open-file list's cells and stderr's FILE are statics the caller keeps. *)
Lemma gkept_ofl : forall c sp a, OFL_LOCK <= a < OFL_LOCK + 16 -> gkept c sp a.
Proof.
  intros c sp a Ha. apply gkept_static. unfold OFL_LOCK in Ha.
  unfold gstatic, RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
Qed.

Lemma gkept_stderr : forall c sp a, RSTDERR <= a < RSTDERR + 232 -> gkept c sp a.
Proof.
  intros c sp a Ha. apply gkept_static.
  unfold gstatic, RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
Qed.

(** The harness's statics after a call whose intervals miss them. *)
Lemma statics_after : forall c s s' m m' sp X h,
  gframeW c s s' m m' sp X -> (forall a, OFL_LOCK <= a < OFL_LOCK + 16 -> outside X a) ->
  (forall a, RSTDERR <= a < RSTDERR + 232 -> outside X a) ->
  ofl_cells m h -> stderr_wfile m -> ofl_cells m' h /\ stderr_wfile m'.
Proof.
  intros c s s' m m' sp X h H HO HE Ho He. split.
  - apply (ofl_cells_agree m m' h Ho). apply (agree_gframeW _ _ _ m m' sp X _ _ H); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)| exact (HO a Ha)].
  - apply (stderr_wfile_agree m m' He). apply (agree_gframeW _ _ _ m m' sp X _ _ H); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)| exact (HE a Ha)].
Qed.

(** The same for [stderr_wfileE] (MgCallees), the form the harness carries. *)
Lemma stderr_wfileE_agree : forall m m', stderr_wfileE m -> agree_on m m' RSTDERR 232 -> stderr_wfileE m'.
Proof.
  intros m m' (flags & mode & W & tail & H & FL & HW) Hag. exists flags, mode, W, tail.
  split; [| split; [exact FL| exact HW]].
  apply (rw_cells_agree usegs m m' _ _ H). cbn [cells_size csize file_cells]. intros x Hx. apply Hag. lia.
Qed.

Lemma statics_afterE : forall c s s' m m' sp X h,
  gframeW c s s' m m' sp X -> (forall a, OFL_LOCK <= a < OFL_LOCK + 16 -> outside X a) ->
  (forall a, RSTDERR <= a < RSTDERR + 232 -> outside X a) ->
  ofl_cells m h -> stderr_wfileE m -> ofl_cells m' h /\ stderr_wfileE m'.
Proof.
  intros c s s' m m' sp X h H HO HE Ho He. split.
  - apply (ofl_cells_agree m m' h Ho). apply (agree_gframeW _ _ _ m m' sp X _ _ H); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)| exact (HO a Ha)].
  - apply (stderr_wfileE_agree m m' He). apply (agree_gframeW _ _ _ m m' sp X _ _ H); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)| exact (HE a Ha)].
Qed.

(** A FILE's lock facts survive a call that keeps the tid cell, a static (its only memory). *)
Lemma lock_okH_after : forall c s s' m m' sp X Fp lk,
  gframeW c s s' m m' sp X -> (forall a, RATP - 168 <= a < RATP - 164 -> outside X a) ->
  lock_okH m (wz RATP) Fp lk -> lock_okH m' (wz RATP) Fp lk.
Proof.
  intros c s s' m m' sp X Fp lk H HX [E | (E & HA & tid & Ht & Hr)]; [left; exact E|].
  right. split; [exact E|]. split; [exact HA|]. exists tid. split; [| exact Hr].
  rewrite unsigned_lit in Ht |- * by (unfold RATP; lia).
  apply (rw_cells_agree usegs m m' _ _ Ht). cbn [cells_size csize Nat.add].
  apply (agree_gframeW _ _ _ m m' sp X _ _ H); [unfold RATP; lia| unfold RATP; lia|].
  intros a Ha. split.
  - apply gkept_static.
    unfold gstatic, RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia.
  - apply HX. lia.
Qed.

(** The same through a local stretch of the caller's own (a munch outside the statics). *)
Lemma lock_okH_munch : forall W m m' Fp lk,
  munch W m m' -> (forall a, RATP - 168 <= a < RATP - 164 -> outside W a) ->
  lock_okH m (wz RATP) Fp lk -> lock_okH m' (wz RATP) Fp lk.
Proof.
  intros W m m' Fp lk MU HX [E | (E & HA & tid & Ht & Hr)]; [left; exact E|].
  right. split; [exact E|]. split; [exact HA|]. exists tid. split; [| exact Hr].
  rewrite unsigned_lit in Ht |- * by (unfold RATP; lia).
  apply (rw_cells_agree usegs m m' _ _ Ht). cbn [cells_size csize Nat.add].
  apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply HX. unfold RATP in *. lia.
Qed.

(** The tid cell (tp - 168 = 0x40ab0, static band, outside [ralloc_static]) across a call and a local step. *)
Lemma tid_agree_after : forall c s s' m m' sp X,
  gframeW c s s' m m' sp X -> (forall a, RATP - 168 <= a < RATP - 164 -> outside X a) ->
  agree_on m m' (RATP - 168) 4.
Proof.
  intros c s s' m m' sp X H HX.
  apply (agree_gframeW _ _ _ m m' sp X _ _ H); [unfold RATP; lia| unfold RATP; lia|].
  intros a Ha. split.
  - apply gkept_static.
    unfold gstatic, RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia.
  - apply HX. lia.
Qed.

Lemma tid_agree_munch : forall W m m',
  munch W m m' -> (forall a, RATP - 168 <= a < RATP - 164 -> outside W a) -> agree_on m m' (RATP - 168) 4.
Proof. intros W m m' MU HX. apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply HX. lia. Qed.

Lemma tid_out_stderr : forall a, RATP - 168 <= a < RATP - 164 -> outside MG_STDERR_IV a.
Proof. intros a Ha. unfold MG_STDERR_IV, RATP in *. cbn [outside]. split; [lia| exact I]. Qed.

Lemma tid_cell_agree : forall m m', tid_cell m -> agree_on m m' (RATP - 168) 4 -> tid_cell m'.
Proof.
  intros m m' (tid & Ht & Hr) Hag. exists tid. split; [| exact Hr].
  apply (rw_cells_agree usegs m m' _ _ Ht). cbn [cells_size csize]. intros x Hx. apply Hag. lia.
Qed.

End WithCeiling.
