(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface IcptSpec D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzLibContractsA GzKeepA WalkA
  KitA GzReadKitA GzSkipKitA GzGetsKitA PGzgetsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import PGzungetcA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require PGzfetchA PGzlookA PGzavailA PGzdecompA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzHead14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma gA_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

(** The runtime contracts' return with the caller's fcsr ( /  RT_RETST=1; PGzlookOkA's
    [glA_ret_fc]). *)
Definition ggA_ret_fc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom asegs).

(** RT_iface's [memchr_icontract] in that return form. *)
Definition ggA_memchr_fc (RT : rt_sig) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s cz n : Z) (buf : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s -> a1 = Z_to_bv 64 cz -> a2 = Z_to_bv 64 n ->
  0 < s <= 2^47 -> 0 <= cz < 256 -> 0 <= n < 2^40 -> bytes_at asegs m s buf -> memchr_ok s cz n buf ->
  (s + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= s) ->
  checked_src RT Σ m sp lo s (memchr_chk cz n buf) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_memchr m)))
    (ASTA RT Σ PMc (fun ms => exists m', ggA_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                          (Z_to_bv 64 (memchr_res s cz n buf)) fc m' ms
                      /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                      /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) 0 0 m m')).

(** RT_iface's [memcpy_icontract] in that return form. *)
Definition ggA_memcpy_fc (RT : rt_sig) (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d s : Z) (bs : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 s -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  0 <= d <= 2^47 -> 0 <= s <= 2^47 -> Z.of_nat (length bs) < 2^40 -> bytes_at asegs m s bs ->
  checked_src RT Σ m sp lo s (Z.of_nat (length bs)) -> checked_dst RT Σ m sp d (Z.of_nat (length bs)) ->
  (d + Z.of_nat (length bs) <= s \/ s + Z.of_nat (length bs) <= d) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (ASTA RT Σ PMc (fun ms => exists m', ggA_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc m'
                                          ms
                      /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                      /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) d (Z.of_nat (length bs)) m m'
                      /\ bytes_at asegs m' d bs)).

(** The two forms from RT_iface's contracts by name: on the stage (RT_RETST=1) those return with the caller's fcsr,
    their [ret_st] word for word [ggA_ret_fc]. *)
Lemma ggA_memchr_fc_of : forall RT : rt_sig, memchr_icontract RT -> ggA_memchr_fc RT.
Proof.
  intros RT H. unfold ggA_memchr_fc.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s cz
         n buf lo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15.
  eapply cps_conseq;
    [exact (H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
              cz n buf lo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)
    | intros c0 E; exact E|].
  intros c Hc. apply (asta_mono RT Σ PMc _ _ c Hc). intros ms (m' & R & A & P & _). exists m'.
  exact (conj R (conj A P)).
Qed.

Lemma ggA_memcpy_fc_of : forall (RT : rt_sig) (entry : Z), memcpy_icontract RT entry -> ggA_memcpy_fc RT entry.
Proof. intros RT entry H. exact H. Qed.

(** Pieces of an accessible range, of a range's class, and client memory at a lower stack pointer. *)
Lemma ggA_acc_sub : forall (m : mem) p k a n, acc asegs m p k -> p <= a -> a + n <= p + k -> acc asegs m a n.
Proof.
  intros m p k a n H Ha Hn i Hi. destruct (H (a - p + i) ltac:(lia)) as (b & Hb & Hs). exists b.
  replace (p + (a - p + i)) with (a + i) in Hb, Hs by lia. exact (conj Hb Hs).
Qed.

Lemma ggA_rng_sub : forall (RT : rt_sig) Σ p n a k, rng_class RT Σ p n -> p <= a -> a + k <= p + n ->
  rng_class RT Σ a k.
Proof.
  intros RT Σ p n a k [(q & l & Hin & H1 & H2) | [(f & l & Hin & H1 & H2) | [(H1 & H2) | (H1 & H2)]]] Ha Hk.
  - left. exists q, l. split; [exact Hin| lia].
  - right; left. exists f, l. split; [exact Hin| lia].
  - right; right; left. lia.
  - right; right; right. lia.
Qed.

Lemma ggA_not_outside : forall (W : list (Z * Z)) x, ~ outside W x -> exists l h, In (l, h) W /\ l <= x < h.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside] in H; [exfalso; exact (H I)|].
  destruct (Z_le_dec l x) as [H1|H1]; destruct (Z_lt_le_dec x h) as [H2|H2].
  - exists l, h. split; [left; reflexivity| lia].
  - destruct (IH x) as (l' & h' & Hin & Hx); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l', h'. split; [right; exact Hin| exact Hx].
  - destruct (IH x) as (l' & h' & Hin & Hx); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l', h'. split; [right; exact Hin| exact Hx].
  - destruct (IH x) as (l' & h' & Hin & Hx); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l', h'. split; [right; exact Hin| exact Hx].
Qed.

Lemma ggA_aclient_lower : forall L Fr sp sp' a, aclient L Fr sp a -> sp' <= sp -> aclient L Fr sp' a.
Proof.
  intros L Fr sp sp' a [H|H] Hs; [left; lia| right; exact H].
Qed.

(** Arrays and the NUL after the bytes read (plain GzRU.PGets' [pg_nul_bytes] at the ASan image). *)
Lemma ggA_u8arr_app : forall (m : mem) a l1 l2, u8arr asegs m a l1 -> u8arr asegs m (a + Z.of_nat (length l1)) l2 ->
  u8arr asegs m a (l1 ++ l2).
Proof.
  intros m a l1 l2 [B1 (W0 & W1 & W)] [B2 (W0' & W1' & W')]. split.
  - apply bytes_at_app. split; [exact B1| exact B2].
  - rewrite length_app, Nat2Z.inj_add. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hl|Hl]; [apply W; lia|].
    replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W'. lia.
Qed.

(** memchr's search ([find_byte], the runtime's [memchr_res]) and the model's [find] agree on a window of bytes
    (plain GzRU.PGets' [pg_find_bytes]). *)
Lemma ggA_byte_unsigned : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hv.
Qed.

Lemma ggA_find_bytes : forall (w : list Z) (s : nat), Forall (fun v => 0 <= v < 256) w ->
  find (fun p => snd p =? 10) (combine (seq s (length w)) w)
  = match find_byte 10 (gz_bytes w) with Some i => Some ((s + i)%nat, nth i w 0) | None => None end.
Proof.
  induction w as [|v w IH]; intros s Hw; [reflexivity|].
  inversion Hw as [|? ? Hv Hw']; subst. cbn [length seq combine find gz_bytes map find_byte snd].
  rewrite ggA_byte_unsigned by lia.
  destruct (Z.eqb_spec v 10) as [E|E].
  - subst v. rewrite Nat.add_0_r. reflexivity.
  - unfold gz_bytes in IH. rewrite (IH (S s) Hw').
    destruct (find_byte 10 (map (Z_to_bv 8) w)) as [i|]; [|reflexivity].
    cbn [nth]. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma ggA_forall_lsub : forall (P : Z -> Prop) l off n, Forall P l -> Forall P (lsub l off n).
Proof.
  intros P l off n H. unfold lsub.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply Forall_app in H. destruct H as [_ H].
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in H. apply Forall_app in H. exact (proj1 H).
Qed.

Lemma ggA_gz_bytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma ggA_len_gz_bytes : forall l, Z.of_nat (length (gz_bytes l)) = zlen l.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map. reflexivity. Qed.

Lemma ggA_upd_app : forall {X} (l1 l2 : list X) x, upd (l1 ++ l2) (length l1) x = l1 ++ upd l2 0 x.
Proof. induction l1 as [|y l1 IH]; intros l2 x; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma ggA_nul_bytes : forall (m : mem) Bf (acc : list Z) (rest : list byte),
  (1 <= length rest)%nat -> u8arr asegs m Bf (upd (gz_bytes acc ++ rest) (Z.to_nat (zlen acc)) (Z_to_bv 8 0)) ->
  bytes_at asegs m Bf (gz_bytes (acc ++ [0])) /\ GzReadContracts.rd_arr asegs m Bf (zlen acc + Z.of_nat (length rest)).
Proof.
  intros m Bf acc rest Hr U.
  assert (E : Z.to_nat (zlen acc) = length (gz_bytes acc)) by (unfold zlen, gz_bytes; rewrite length_map; lia).
  rewrite E, ggA_upd_app in U.
  destruct rest as [|r0 rest']; [cbn in Hr; lia|]. cbn [upd] in U.
  split.
  - rewrite ggA_gz_bytes_app. destruct U as [Ub _]. apply bytes_at_app in Ub. destruct Ub as [Ub1 Ub2].
    apply bytes_at_app. split; [exact Ub1|].
    change (Z_to_bv 8 0 :: rest') with ([Z_to_bv 8 0] ++ rest') in Ub2. apply bytes_at_app in Ub2. exact (proj1 Ub2).
  - exists (gz_bytes acc ++ Z_to_bv 8 0 :: rest'). split; [|exact U].
    rewrite length_app, Nat2Z.inj_add, ggA_len_gz_bytes. cbn [length]. lia.
Qed.

(** An array of no bytes holds at any memory (the 1.3.1 PGzgetsOk2A's lemma, here). *)
Lemma gA_u8arr_len0 : forall (m m' : mem) a bs, u8arr asegs m a bs -> Z.of_nat (length bs) = 0 -> u8arr asegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]); intros i Hi; lia.
Qed.

(** Any handle's model head as [gunA_hd], its junk word whatever the four bytes at 68 hold (PGzungetcOkA's
    [uA_hd_any], here: for gzgets' "not a read handle" walk). *)
Lemma gA_hd_any : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  exists jk, rw_cells asegs m A
               (gunA_hd have nxt pos mode fd path size want inp outp direct jk how (g_again g) start eof past level
                        strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 H.
  assert (L : (16 <= length p)%nat) by (eapply GzHead14.head_cells_pad0_len; exact H).
  destruct (RLook.glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (RLook.glk_pad0_split g p L) in H, W.
  destruct (RLook.glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  assert (Ej : exists jk, (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) = le4 (wz jk)).
  { destruct (g_mode g =? GZ_READ); [exists (g_junk g); reflexivity|].
    destruct (le4_of_bytes _ L2) as (z & _ & Ez). exists z. symmetry. exact Ez. }
  destruct Ej as (jk & Ej). rewrite Ej in E2. exists jk.
  unfold gz_head in H, W. rewrite E1, E2, E3, E4 in H, W.
  eapply PGzlookA.glk_recast; [exact H| |].
  - unfold gunA_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold gunA_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzgets = GGA.
Hypothesis Hpcf : pc_of FGz_fetch = GGA_FETCH.
(* gzgets' frame is 176 (add sp,sp,-176 at 0xa4924), and gz_error is a new
   callee: the inlined gz_skip's end-of-input arm (0xa4c14) is reachable on a GZIP handle with err = Z_OK (gz_er allows
   GZIP at 1.4); the stall arm (0xa4a28) is not (gz_er: again = 0). *)
Hypothesis Hpce : pc_of FGz_error = 0x889f8.
Hypothesis Hstk : 176 + RT_STACK <= stack_of FGzgets /\ 176 + stack_of FGz_fetch <= stack_of FGzgets
                  /\ 176 + stack_of FGz_error <= stack_of FGzgets.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hclaws : client_laws env frame client.
Hypothesis Hcsp : law_client_sp client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGz_fetch <= fk_of FGzgets)%nat /\ (fk_of FGz_error <= fk_of FGzgets)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error
                  /\ cr_of FGz_fetch + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGzgets
                  /\ (lv_of FGz_fetch + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGzgets)%nat.
(** The instance laws, as in PGzungetcOkA, and the caller's own memory as client memory ([law_A_client]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
(** The callees. *)
Hypothesis FETCHAE :
  PGzfetchA.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis MEMCHRA : ggA_memchr_fc RT.
Hypothesis MEMCPYA : ggA_memcpy_fc RT e_asan_memcpy.
(* 1.4: gz_error, as in PGzungetcOkA (its statement asks a stream's blocks to be at most 5). *)
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.

(** An interceptor that writes [n] bytes of the caller's own memory at [d] and, elsewhere, only what is not client
    memory (its [rt_pres_ex]): [env] after it, and the write its client footprint.  Through the memory that has the
    new bytes at [d] and the old ones elsewhere: a client write ([law_client_write]), then runtime writes outside
    the client's memory ([law_A_keep]). *)
Lemma gA_env_cpy : forall (Σ' : rts RT) c st (m m' : mem) O sp tp lo d n,
  envA Σ' c st m O sp tp lo -> ART RT Σ' m -> client c st sp d n -> rt_sp0 RT Σ' - STACK_WIN <= lo ->
  lo <= bv_unsigned sp ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) (bv_unsigned a) ->
     ~ (d <= bv_unsigned a < d + n) -> m' a = m a) ->
  wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
  env c st m' O sp tp lo /\ frame c st st m m' sp [(d, d + n)].
Proof.
  intros Σ' c st m m' O sp tp lo d n HE HART Hcl LOW Hlosp PRES WM MI' STK'.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HE as (Henv & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  set (m1 := fun a : word => if (d <=? bv_unsigned a) && (bv_unsigned a <? d + n) then m' a else m a).
  assert (MU1 : munch [(d, d + n)] m m1).
  { intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. unfold m1.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)) eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
  assert (WM1 : wmono asegs m m1).
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)); [| exact Hx].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  assert (MI1 : mem_inv asegs m1).
  { intros x. unfold m1, mem_ok_at. destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)).
    - specialize (MI' x). unfold mem_ok_at in MI'. exact MI'.
    - specialize (MI x). unfold mem_ok_at in MI. exact MI. }
  destruct (Lcw c st m m1 O sp tp lo d n Henv Hcl MU1 WM1 MI1) as [Henv1 Hfr1].
  assert (HART1 : ART RT Σ' m1).
  { apply (ART_of_munch RT AF Σ' m m1 _ lo HART LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. pose proof (LAWC Σ' c st m O sp tp lo d n x HE Hcl Hx) as H.
    exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) lo x H Hlosp). }
  assert (HE1 : envA Σ' c st m1 O sp tp lo).
  { split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]]. }
  assert (WM2 : wmono asegs m1 m').
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)) eqn:E; [exact Hx|].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  destruct (HlawA Σ' Σ' c st m1 O sp tp lo st m1 m' O sp HE1 HART1 (Z.le_refl _) HE1 HART1) as [Henv2 Hfr2];
    [| exact WM2| exact MI'| exact STK'|].
  - intros a Ha _ _. unfold m1.
    destruct ((d <=? bv_unsigned a) && (bv_unsigned a <? d + n)) eqn:E; [reflexivity|].
    apply PRES; [exact Ha|]. intros Hin. apply andb_false_iff in E.
    destruct E as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - split; [exact Henv2|].
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c st st m1 m' sp sp [] [(d, d + n)] Hfr2 ltac:(lia) (fun x _ => I))).
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (Bf len0 : Z) (Σ : rts RT).
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - stack_of FGzgets.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGzgets <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGzgets <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzgets) <= LIVE_MAX.
Hypothesis HU : gz_used g0 + len0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 1 <= len0 < 2 ^ 31.
Hypothesis HclE : client c sE sp Bf len0.
Hypothesis HhomeE : buf_homeA cl_live c sp Bf len0.
Hypothesis HbsE : acc asegs mE Bf len0 /\ rng_class RT Σ Bf len0.

(** gzgets' result predicate at this call (gzgets_stmtA's, at [len0 >= 1]). *)
Definition gA_R (r : option G * option (list Z)) (s' : St) (m' : mem) (a0' : word) : Prop :=
  match fst r with Some _ => gzh s' m' A (fst r) | None => True end
  /\ gz_step (Some g0) (fst r) len0 /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
  /\ match snd r with
     | None => a0' = wz 0
     | Some bs => a0' = wz Bf /\ bytes_at asegs m' Bf (gz_bytes (bs ++ [0]))
     end
  /\ GzReadContracts.rd_arr asegs m' Bf len0 /\ pot_keep (Some g0) (fst r) /\ errno_cellA m'.

(** 1.4: gzgets' frame, the caller's buffer and errno's cell (gzgets_stmtA's X at len0 >= 1). *)
Local Notation XB := ((Bf, Bf + len0) :: ERRNO_IV).

(** gzgets' contract's post at this call. *)
Definition gA_Q (r : option G * option (list Z)) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo XB [] (fun r => owned (fst r)) gA_R r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzgets <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzgets)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (fst r)).

Lemma gA_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 176 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                 /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 176 /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _). unfold GZ_STATE_SIZE in HAlo.
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; ul.
Qed.

Lemma gA_sp' : bv_unsigned (wz (usp + -176)) = usp + -176.
Proof. pose proof gA_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma gA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gzgets' frame) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma gA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** 1.4: the caller's buffer is outside errno's cell (a live client chunk is above SEGTOP_A or below
    0x10000, af_live_range; a stack buffer is at or above sp, so above lo). *)
Lemma gA_buf_errno : forall x, Bf <= x < Bf + len0 -> outside ERRNO_IV x.
Proof using HenvE HartE HhomeE HlenE Hstk AF law_errno_cellA.
  intros x Hx. pose proof HenvE as (HenvE0 & HtpE & _ & HclL & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [| exact I].
  destruct (HhomeE ltac:(clear - Hx; lia)) as [(p & k & Hin & H1 & H2) | Hst].
  - pose proof (af_live_range RT AF Σ mE _ _ HartE (HclL _ Hin)) as (_ & _ & Hr).
    unfold TP_A, SEGTOP_A in *. clear - Hx H1 H2 Hr. lia.
  - pose proof Hstk as (Hs1 & _). unfold RT_STACK in Hs1. clear - Hx Hst Hlo HlenE Hs1. lia.
Qed.

Definition gA_inv (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -176)) tp lo
  /\ frame c sE st mE m sp XB
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ client c st sp Bf len0
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)).

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition gA_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** What a return needs of [gA_inv] (a NULL return right after a failed gz_fetch has no more). *)
Definition gA_inv0 (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -176)) tp lo
  /\ frame c sE st mE m sp XB
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)).

Lemma gA_inv_0 : forall crs lvs Σ' st m g, gA_inv crs lvs Σ' st m g -> gA_inv0 crs lvs Σ' st m g.
Proof.
  intros crs lvs Σ' st m g (H1 & H2 & H3 & H4 & H5 & H6 & _ & H8 & H9 & H10 & H11 & H12 & H13 & H15).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 H15)))))))))))).
Qed.

(** gzgets' return of NULL right after a stretch that writes nothing: the handle as it is. *)
Lemma gA_exit_null : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzgets -> (lvs <= lv_of FGzgets)%nat ->
  gA_inv0 crs lvs Σ' st m g -> stk asegs m (usp + -176) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (ggA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc 0 []
                                    (fun _ => True) m) ms) ->
  gz_used g <= gz_used g0 + len0 -> gA_from g -> GzReadContracts.rd_arr asegs m Bf len0 -> frm0 fc ->
  implMA (mret (Some g, None)) st gA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hused [Hfd' Hxp'] Harr Hfc.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [lia| split; [exact SP0| split; [exact VS0|
    split; [lia| cbn [fst]; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & _).
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
    cbv beta. cbn [disjoint_from]. exact I. }
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp
              ltac:(eapply munch_weaken; [| exact MU]; intros x _; exact I) WM MI) as [Henv1 Hfr1].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] XB Hfr1 ltac:(lia)
                                                    (fun x _ => I)))|].
    split; [apply keeps_nil|].
    unfold gA_R. cbn [fst snd].
    split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
                     (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP)|].
    split.
    { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm, Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
    split; [exact (pf_api_read g Her Hm)|]. split; [exact Hrok|]. split; [reflexivity|].
    split; [| split; [exact (gA_pot_rd g0 g Hm0 Hm)| exact (gA_eca _ _ _ _ _ _ Henv1)]].
    destruct Harr as (bs & Hl & U). exists bs. split; [exact Hl|].
    eapply u8arr_transport; [exact U| exact MU| exact WM| exact I].
  - cbn [ms_mem]. split; [| split; [exact MI| exact ST]].
    apply (ART_of_munch RT AF Σ' m m' [] lo ART' LOW' MU WM). apply wclient_nil.
Qed.

(** Writes inside gzgets' frame and what the handle owns (or none), with the runtime state kept: the invariant for
    the new handle. *)
Lemma gA_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z)),
  gA_inv crs lvs Σ' st m g -> stk asegs m (usp + -176) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall m'', munch W m m'' -> wmono asegs m m'' -> ART RT Σ' m'') ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) ->
  gA_inv crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' W Hinv STKf MU Hsub WM MI AMW Hgf' Her' Hm' Hrok' Eo.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -176)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -176)) tp lo Henv1); [rewrite gA_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] XB Hfr1 ltac:(lia)
                                                         (fun x _ => I)))
            (conj Hgf' (conj Her' (conj Hm' (conj Hrok' (conj Hcl
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV LK))))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** A stretch that writes nothing: the invariant at the new memory. *)
Lemma gA_inv_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  gA_inv crs lvs Σ' st m g -> stk asegs m (usp + -176) usp -> munch [] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  gA_inv crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & _ & ART' & _ & SP0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
    cbv beta. cbn [disjoint_from]. exact I. }
  eapply (gA_inv_write crs lvs Σ' st m m' g g [] Hinv STKf MU);
    [intros x _; exact I| exact WM| exact MI| | | exact Her| exact Hm| exact Hrok| reflexivity].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The caller's buffer in gzgets' body: accessible and of its class at the current runtime state, by its home
    ([buf_homeA]: a client chunk is live at every [env_A]; a stack range keeps its shadow across calls that keep
    [rt_sp0] and [rt_vsh]). *)
Lemma gA_buf : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  gA_inv crs lvs Σ' st m g -> acc asegs m Bf len0 /\ rng_class RT Σ' Bf len0.
Proof.
  intros crs lvs Σ' st m g Hinv.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  destruct Hinv as ((_ & _ & _ & Hcl1 & _ & _) & _ & _ & _ & _ & _ & _ & ART' & _ & SP0 & VS0 & _).
  destruct HbsE as [HaccE HrngE].
  destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2) | Hst].
  - pose proof (Hcl1 _ Hin) as Hin'.
    destruct (af_acc_live RT AF Σ' m p k ART' Hin') as [_ Hacc].
    split; [exact (ggA_acc_sub m p k Bf len0 Hacc H1 H2)|].
    left. exists p, k. split; [exact Hin'| lia].
  - exact (bs_stack_sub RT AF Σ Σ' mE m usp Bf len0 len0 HartE ART' SP0 VS0 ltac:(lia) Hst ltac:(lia) ltac:(lia)
             HaccE HrngE).
Qed.

(** Each byte of the caller's buffer is client memory at the current runtime state, at gzgets' frame sp. *)
Lemma gA_bufcl : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) x,
  gA_inv crs lvs Σ' st m g -> Bf <= x < Bf + len0 -> aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) x.
Proof.
  intros crs lvs Σ' st m g x Hinv Hx.
  destruct Hinv as (Henv & _ & _ & _ & _ & _ & Hcl & _).
  pose proof (Hcsp c st sp (wz (usp + -176)) Bf len0 Hcl ltac:(rewrite gA_sp'; lia)) as Hcl'.
  pose proof (LAWC Σ' c st m _ (wz (usp + -176)) tp lo Bf len0 x Henv Hcl' Hx) as H.
  rewrite gA_sp' in H. exact H.
Qed.

(** gz_fetch(state) from gzgets' frame, out empty: by [PGzfetchA.gz_fetch_stmtAE] (its full budget, which must be
    left); its post with the budget counted from gzgets' entry. *)
Lemma gA_fcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * Z -> St -> config -> Prop),
  crs + cr_of FGz_fetch <= cr_of FGzgets -> (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g -> mat_stable PM' -> fdfs_only PM' -> x_have (g_x g) = 0 -> frm0 fc ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st ra' (wz (usp + -176)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                  t3 t4 t5 t6 F fc GGA_FETCH m)) cf ->
  (forall r st2 cf2 (Σ2 : rts RT),
     ASTA RT Σ2 (fun _ => True)
       (fun ms' => gz_post asegs (envA Σ2) frame ra' (wz (usp + -176)) gp tp y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                     c st m lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
                     (fun r0 s' m' a0' =>
                        GzReadContracts.rd_pos asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A
                          r0 s' m' a0'
                        /\ (snd r0 = 0 -> g_eof (fst r0) = 1) /\ errno_cellA m')
                     r st2 ms'
                   /\ rt_after_f RT Σ2 (bv_unsigned (wz (usp + -176))) lo m (ms_mem ms')) cf2 ->
     rt_frames RT Σ2 = rt_frames RT Σ -> rt_credit RT Σ - (crs + cr_of FGz_fetch) <= rt_credit RT Σ2 ->
     rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
     (length (rt_live RT Σ2) <= length (rt_live RT Σ) + (lvs + lv_of FGz_fetch))%nat ->
     live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g0)) (owned (Some (fst r))) ->
     Q r st2 cf2) ->
  implMA (gz_fetch gops gfuel g) st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6
         F fc cf Q Hb1 Hb2 Hinv HM' HFD Hh Hfc HA HQ.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hstk as (_ & Hs3 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (CALL : call_ok RT Σ' m (wz (usp + -176)) lo).
  { unfold call_ok. rewrite gA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
    clear - USP16. Z.div_mod_to_equations. lia. }
  assert (PRE : GzReadContracts.rd_live asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A st m
                  (wz A)).
  { split; [split; [exact Hgf| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok]. }
  pose proof (FETCHAE g A Hh) as FC. unfold call_contract_A in FC. rewrite Hpcf in FC.
  eapply implMA_mono.
  { eapply FC.
    - exact Henv.
    - exact (conj PRE (gA_eca _ _ _ _ _ _ Henv0)).
    - constructor.
    - rewrite gA_sp'. lia.
    - rewrite gA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - exact CALL.
    - rewrite gA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros r st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  apply (HQ r st2 cf2 Σ2 HC); [rewrite FRS2; exact FRS| lia| rewrite SP2; exact SP0| rewrite VS2; exact VS0| lia|].
  exact (live_keep_trans _ _ _ _ _ _ _ LK LK2).
Qed.

(** gzgets' return of buf after the NUL store behind the [acc] bytes read (plain [pg_exit_str]). *)
Lemma gA_exit_str : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (acc : list Z) (rest : list byte) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzgets -> (lvs <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g -> stk asegs m (usp + -176) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (ggA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc Bf
                                    [(Bf + zlen acc, Bf + zlen acc + 1)]
                                    (fun m' => u8arr asegs m' Bf (upd (gz_bytes acc ++ rest) (Z.to_nat (zlen acc))
                                                                      (Z_to_bv 8 0))) m) ms) ->
  (1 <= length rest)%nat -> zlen acc + Z.of_nat (length rest) = len0 -> 0 <= zlen acc ->
  (forall m', munch [(Bf + zlen acc, Bf + zlen acc + 1)] m m' -> wmono asegs m m' -> ART RT Σ' m') ->
  gz_used g <= gz_used g0 + len0 -> gA_from g -> frm0 fc ->
  implMA (mret (Some g, Some acc)) st gA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc rest F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hr Hlen Hz AMW Hused [Hfd' Hxp']
         Hfc.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof Hres as (Hf0 & Hc0 & Hc1 & Hl1).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hsep.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [lia| split; [exact SP0| split; [exact VS0|
    split; [lia| cbn [fst]; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  assert (MU' : munch [(Bf, Bf + len0)] m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m m' (owned (Some g)) sp tp lo Bf len0 Henvsp Hcl MU' WM MI) as [Henv1 Hfr1].
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs _ _ m m' MU' WM). unfold disj_all. refine (Forall_impl _ _ Hsep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct (ggA_nul_bytes m' Bf acc rest Hr HP) as [Hnb Hna]. rewrite Hlen in Hna.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr
                     (Lmono _ _ _ _ _ sp sp [(Bf, Bf + len0)] XB Hfr1 (Z.le_refl _) (fun x H => conj (proj1 H) I)))|].
    split; [apply keeps_nil|].
    unfold gA_R. cbn [fst snd].
    split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
                     (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP)|].
    split.
    { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm, Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
    split; [exact (pf_api_read g Her Hm)|]. split; [exact Hrok|].
    split; [split; [reflexivity| exact Hnb]|
            split; [exact Hna| split; [exact (gA_pot_rd g0 g Hm0 Hm)| exact (gA_eca _ _ _ _ _ _ Henv1)]]].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** At the end (E; the copy loop ran, so [len0 >= 2]) with [acc] read into buf: NULL when nothing was copied, else
    the NUL after the bytes (E to N, then the store) and buf.  zlib 1.4: the loop's flag [fl] does not change the
    result ([gs_kl]). *)
Lemma gA_end : forall (fl : bool) (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St)
    (m : mem) (g : G) (acc : list Z)
    (rest : list byte) (j0 j8 j16 j24 j32 j40 : list byte)
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  crs <= cr_of FGzgets -> (lvs <= lv_of FGzgets)%nat -> 2 <= len0 ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frS Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 len0) ->
  mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 (wz (Bf + zlen acc)) x6 x7
                 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGA_E) fc None m (seg_rom asegs))) cf ->
  zlen acc <= len0 - 1 -> u8arr asegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr asegs m (Bf + zlen acc) rest ->
  gz_used g <= gz_used g0 + len0 -> gA_from g -> frm0 fc ->
  implMA (gs_kl gops (g, acc, fl)) st gA_Q cf.
Proof.
  intros fl crs lvs Σ' PM' mo' st m g acc rest j0 j8 j16 j24 j32 j40 xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4
         x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc cf Hcrs Hlvs Hl2 Hinv FR HM' HA Hacc Hb Hrl Hu Hused Hfrom Hfc.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frS in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  pose proof (Lcs _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hbfs.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  unfold gs_kl. cbv beta iota.
  destruct acc as [|a acc'].
  - (* nothing copied: NULL *)
    rewrite gret_mret.
    replace (Bf + zlen (@nil Z)) with Bf in HA by (unfold zlen; cbn; lia).
    eapply (gA_exit_null crs lvs Σ' PM' mo' st m g F fc _ cf Hcrs Hlvs (gA_inv_0 _ _ _ _ _ _ Hinv) STKf HM' HA).
    + intros ms <-. eapply ggA_we_null;
        first [exact FR | exact STK | exact MI | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO
              | exact SPH | exact HBf | lia | exact 0].
    + exact Hused.
    + exact Hfrom.
    + exists rest. split; [unfold zlen in Hrl; cbn in Hrl; lia|].
      replace Bf with (Bf + zlen (@nil Z)) by (unfold zlen; cbn; lia). exact Hu.
    + exact Hfc.
  - (* bytes copied: the NUL, buf *)
    rewrite gret_mret.
    set (acc := a :: acc') in *.
    assert (Hz1 : 0 < zlen acc) by (unfold acc, zlen; cbn [length]; lia).
    assert (Hr1 : (1 <= length rest)%nat) by lia.
    assert (U : u8arr asegs m Bf (gz_bytes acc ++ rest))
      by (apply ggA_u8arr_app; [exact Hb| rewrite ggA_len_gz_bytes; exact Hu]).
    assert (Hlen : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
      by (rewrite length_app, Nat2Z.inj_add, ggA_len_gz_bytes; lia).
    destruct (gA_buf crs lvs Σ' st m g Hinv) as [Hbacc _].
    eapply (gA_exit_str crs lvs Σ' PM' mo' st m g acc rest F fc _ cf Hcrs Hlvs Hinv STKf HM' HA).
    + intros ms <-.
      replace (Z.to_nat (zlen acc)) with (Z.to_nat (Bf + zlen acc - Bf)) by (f_equal; lia).
      eapply evt_cut.
      { eapply ggA_we_go with (P := fun m' => m' = m) (Bf := Bf);
          first [exact FR | exact STK | exact MI | reflexivity | exact HA0 | exact HA8 | exact HAh | exact HAlo'
                | exact LOS | exact LO | exact SPH | exact HBf | (right; lia) | lia | exact 0
                | lazymatch goal with |- ?G => fail 9 "GOAL" G end]. }
      intros ms1 HN.
      destruct HN as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' &
                      x6' & x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 &
                      -> & FR1 & ST1 & -> & MU1 & WM1 & MI1).
      eapply ggA_wnul with (bs := gz_bytes acc ++ rest);
        first [exact AF | exact ART' | exact LOW' | exact FR1 | exact ST1 | exact U | exact MI1
              | exact (ggA_acc_sub m Bf len0 (Bf + zlen acc) 1 Hbacc ltac:(lia) ltac:(lia))
              | exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) lo (Bf + zlen acc)
                         (gA_bufcl crs lvs Σ' st m g (Bf + zlen acc) Hinv ltac:(lia)) ltac:(lia))
              | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | (rewrite Hlen; lia) | lia | exact 0].
    + exact Hr1.
    + lia.
    + exact Hz.
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx.
      exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) lo x
               (gA_bufcl crs lvs Σ' st m g x Hinv ltac:(lia)) ltac:(lia)).
    + exact Hused.
    + exact Hfrom.
    + exact Hfc.
Qed.

(** A runtime call from gzgets' frame that keeps every byte of client memory but [n] bytes of the caller's buffer at
    [d] (memchr: none; __asan_memcpy: what it copies): the invariant at its memory. *)
Lemma gA_rt_keep : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (d n : Z),
  gA_inv crs lvs Σ' st m g -> Bf <= d -> d + n <= Bf + len0 ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) (bv_unsigned a) -> ~ (d <= bv_unsigned a < d + n) ->
     m' a = m a) ->
  rt_after RT Σ' (usp + -176) lo m m' ->
  gA_inv crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g d n Hinv Hd Hn PRES (ART2 & MI2 & WM2 & STK2).
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hcsp c st sp (wz (usp + -176)) Bf len0 Hcl ltac:(rewrite gA_sp'; lia)) as Hcl'.
  destruct (gA_env_cpy Σ' c st m m' (owned (Some g)) (wz (usp + -176)) tp lo Bf len0 Henv ART' Hcl' LOW'
              ltac:(rewrite gA_sp'; lia)) as [Henv2 Hfr2].
  { intros a Ha Hout. rewrite gA_sp' in Ha. apply PRES; [exact Ha| lia]. }
  { exact WM2. }
  { exact MI2. }
  { rewrite gA_sp'. exact STK2. }
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henv0 Hcl') as Hsep.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { intros x Hx. split; [| apply WM2].
    destruct (ggA_not_outside (fp_of addr (owned (Some g))) (bv_unsigned x) Hx) as (lo1 & hi1 & Hin & H1 & H2).
    apply PRES.
    - right; right; left. unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p k] & Ep & Hin).
      injection Ep as <- <-. rewrite Forall_forall in Hlive. exists (addr p), k. split; [exact (Hlive _ Hin)| lia].
    - rewrite Forall_forall in Hsep. pose proof (Hsep _ Hin) as D. cbn [fst snd] in D. lia. }
  refine (conj _ (conj _ (conj _ (conj Her (conj Hm (conj Hrok (conj Hcl (conj ART2 (conj FRS (conj SP0 (conj VS0
            (conj CR (conj LV LK))))))))))))).
  - split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (usp + -176)) [(Bf, Bf + len0)] XB
                                           Hfr2 ltac:(rewrite gA_sp'; lia) (fun x H => conj (proj1 H) I))).
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** An array where the memory is the same is still an array (plain [pg_u8arr_agree]). *)
Lemma gA_u8arr_agree : forall (m m' : mem) a bs, u8arr asegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr asegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

Lemma gA_memchr_chk_le : forall cz k buf, 0 <= k -> memchr_chk cz k buf <= k.
Proof.
  intros cz k buf Hk. unfold memchr_chk. destruct (find_byte cz (firstn (Z.to_nat k) buf)) as [i|] eqn:E; [| lia].
  destruct (find_byte_Some _ _ _ E) as (Hl & _). rewrite length_firstn in Hl. lia.
Qed.

Lemma gA_memchr_chk_nn : forall cz k buf, 0 <= k -> 0 <= memchr_chk cz k buf.
Proof.
  intros cz k buf Hk. unfold memchr_chk. destruct (find_byte cz (firstn (Z.to_nat k) buf)); lia.
Qed.

(** The copy loop's register file (PGzgetsA's [ggA_mr]): buf's next byte at [bp] in s5, [left] in s11, the state
    in s2, &x.next / &x.pos in s3 / s4, the shadow addresses of x.pos, x.next, x.have in s0, s1, s9. *)
Local Notation gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left :=
  (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz A) (wz (A + 8)) (wz (A + 16)) (wz bp) x6 x7 x8 (wz (A ≫ 3 + SHB)) x10 (wz left) t3 t4 t5 t6).

(** memchr(x.next, '\n', k) from the copy loop, [buf] at x.next inside a live chunk the gz layer owns below
    the stack: the invariant kept (memchr writes nothing of the client's), on to its return with its answer. *)
Lemma gA_chr_core : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (acc : list Z) (rest buf : list byte) (k nxt left op osz : Z) (j0 j8 j16 j24 j32 : list byte)
    (w40 t0 t1 t2 a3 a4 a5 a6 a7 x6 x7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config)
    {X : Type} (act : @M St X) (Q : X -> St -> config -> Prop),
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GGA_RC) t0 t1 t2 (wz nxt) (wz 10) (wz k) a3 a4 a5 a6 a7 x6 x7 (wz nxt) (wz k) t3 t4 t5 t6
                 (Bf + zlen acc) left)
             F (wz e_memchr) fc None m (seg_rom asegs))) cf ->
  0 < k < 2 ^ 31 -> k <= Z.of_nat (length buf) ->
  u8arr asegs m Bf (gz_bytes acc) -> u8arr asegs m (Bf + zlen acc) rest -> Z.of_nat (length rest) = len0 - zlen acc ->
  bytes_at asegs m nxt buf ->
  In (op, osz) (rt_live RT Σ') -> op <= nxt -> nxt + Z.of_nat (length buf) <= op + osz -> op + osz <= lo -> 0 < op ->
  (forall (m' : mem) (u0' u1' u2' a1' a2' a3' a4' a5' a6' a7' u3' u4' u5' u6' : word) (F' : bvmap 5 word) (c'' : config),
     gA_inv crs lvs Σ' st m' g -> (forall x : word, A <= bv_unsigned x < A + 248 -> m' x = m x) ->
     rw_cells asegs m' (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
     u8arr asegs m' Bf (gz_bytes acc) -> u8arr asegs m' (Bf + zlen acc) rest -> bytes_at asegs m' nxt buf ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR (wz GGA_RC) u0' u1' u2' (wz (memchr_res nxt 10 k buf)) a1' a2' a3' a4' a5' a6' a7' x6 x7 (wz nxt)
                    (wz k) u3' u4' u5' u6' (Bf + zlen acc) left)
                F' (wz GGA_RC) fc None m' (seg_rom asegs))) c'' ->
     implMA act st Q c'') ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc rest buf k nxt left op osz j0 j8 j16 j24 j32 w40 t0 t1 t2 a3 a4 a5 a6 a7 x6 x7 t3
         t4 t5 t6 F fc cf X
         act Q Hinv FR HM' HFD HA Hk Hkb Hb Hu Hrl Hbuf Hin Hop1 Hop2 Hop3 Hop0 HK.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (af_acc_live RT AF Σ' m op osz ART' Hin) as [_ Hoacc].
  destruct (asta_unpin RT Σ' PM' mo' _ cf HA) as [_ Ho].
  pose proof (gA_memchr_chk_le 10 k buf ltac:(lia)) as Hc1. pose proof (gA_memchr_chk_nn 10 k buf ltac:(lia)) as Hc0.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PM' mo' cf HA); [| exact Ho].
  eapply cps_conseq.
  { refine (MEMCHRA Σ' (pin PM' mo') (wz GGA_RC) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 16) ≫ 3 + SHB))
              (wz ((A + 8) ≫ 3 + SHB)) (wz nxt) (wz 10) (wz k) a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16))
              (wz (Bf + zlen acc)) x6 x7 (wz nxt) (wz (A ≫ 3 + SHB)) (wz k) (wz left) t3 t4 t5 t6 F fc m nxt 10 k buf lo
              (pin_fdfs_only PM' mo' HFD) (pin_mat_stable PM' mo' HM') eq_refl eq_refl eq_refl _ _ _ Hbuf _ _ _ ART' MI _).
    - unfold USTACK_TOP in *; lia.
    - lia.
    - lia.
    - unfold memchr_ok. destruct (find_byte 10 (firstn (Z.to_nat k) buf)); [left; lia| lia].
    - left. lia.
    - split.
      + intros Hp. split; [exact (ggA_acc_sub m op osz nxt (memchr_chk 10 k buf) Hoacc Hop1 ltac:(lia))|].
        left. exists op, osz. split; [exact Hin| lia].
      + left. lia.
    - unfold call_ok. rewrite gA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia. }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ'. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ' _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & RTA & PRES) & HA6).
  rewrite ret_pc_even in HA6 by (unfold GGA_RC; lia).
  rewrite gA_sp' in RTA, PRES.
  assert (PRES' : forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) (bv_unsigned a) ->
                    ~ (Bf <= bv_unsigned a < Bf + 0) -> m6 a = m a)
    by (intros a Ha _; apply PRES; [exact Ha| lia]).
  pose proof (gA_rt_keep crs lvs Σ' st m m6 g Bf 0 Hinv ltac:(lia) ltac:(lia) PRES' RTA) as Hinv6.
  assert (FR6 : rw_cells asegs m6 (usp + -176)
                  (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0)).
  { apply (rw_cells_agree_nw asegs m m6 _ _ FR). intros yq Hyq. unfold ggA_frM in Hyq.
    cbn [app cells_size csize Nat.add] in Hyq. apply PRES; [left; unfold USTACK_TOP in *; lia| lia]. }
  assert (Hb6 : u8arr asegs m6 Bf (gz_bytes acc)).
  { apply (gA_u8arr_agree m m6 _ _ Hb). intros x Hx. rewrite ggA_len_gz_bytes in Hx.
    apply PRES; [exact (gA_bufcl crs lvs Σ' st m g (bv_unsigned x) Hinv ltac:(unfold zlen in *; lia))| lia]. }
  assert (Hu6 : u8arr asegs m6 (Bf + zlen acc) rest).
  { apply (gA_u8arr_agree m m6 _ _ Hu). intros x Hx.
    apply PRES; [exact (gA_bufcl crs lvs Σ' st m g (bv_unsigned x) Hinv ltac:(unfold zlen in *; lia))| lia]. }
  assert (Hbuf6 : bytes_at asegs m6 nxt buf).
  { eapply bytes_at_agree; [exact Hbuf|]. intros x Hx. apply PRES; [| lia].
    right; right; left. exists op, osz. split; [exact Hin| lia]. }
  assert (KA : forall x : word, A <= bv_unsigned x < A + 248 -> m6 x = m x).
  { intros x Hx. apply PRES; [| lia]. right; right; left. exists A, 248. split; [| lia].
    destruct Hgf as [[Hfile _] _]. inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  exact (HK m6 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F6 _ Hinv6 KA FR6 Hb6 Hu6 Hbuf6 HA6).
Qed.

(** __asan_memcpy(buf, x.next, k) from the copy loop, [w] at x.next inside a live chunk the gz layer owns
    below the stack: the [k] bytes after the [acc] already in buf, the invariant kept, on to memcpy's return. *)
Lemma gA_cpy_core : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (acc : list Z) (rest : list byte) (w : list Z) (k res nxt left op osz : Z) (j0 j8 j16 j24 j32 : list byte)
    (w40 u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config)
    {X : Type} (act : @M St X) (Q : X -> St -> config -> Prop),
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GGA_RM) u0 u1 u2 (wz (Bf + zlen acc)) (wz nxt) (wz k) b3 b4 b5 b6 b7 (wz res) (wz k) (wz nxt) (wz k)
                 u3 u4 u5 u6 (Bf + zlen acc) left)
             F (wz e_asan_memcpy) fc None m (seg_rom asegs))) cf ->
  0 < k -> zlen acc + k <= len0 - 1 -> zlen w = k ->
  u8arr asegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr asegs m (Bf + zlen acc) rest ->
  bytes_at asegs m nxt (gz_bytes w) ->
  In (op, osz) (rt_live RT Σ') -> op <= nxt -> nxt + k <= op + osz -> op + osz <= lo -> 0 < op ->
  (Bf + len0 <= op \/ op + osz <= Bf) ->
  (forall (m'' : mem) (u0' u1' u2' a1' a2' a3' a4' a5' a6' a7' u3' u4' u5' u6' : word) (F' : bvmap 5 word) (c'' : config),
     gA_inv crs lvs Σ' st m'' g -> (forall x : word, A <= bv_unsigned x < A + 248 -> m'' x = m x) ->
     rw_cells asegs m'' (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
     u8arr asegs m'' Bf (gz_bytes (acc ++ w)) -> u8arr asegs m'' (Bf + zlen (acc ++ w)) (skipn (Z.to_nat k) rest) ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR (wz GGA_RM) u0' u1' u2' (wz (Bf + zlen acc)) a1' a2' a3' a4' a5' a6' a7' (wz res) (wz k) (wz nxt)
                    (wz k) u3' u4' u5' u6' (Bf + zlen acc) left)
                F' (wz GGA_RM) fc None m'' (seg_rom asegs))) c'' ->
     implMA act st Q c'') ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc rest w k res nxt left op osz j0 j8 j16 j24 j32 w40 u0 u1 u2 b3 b4 b5 b6 b7 u3 u4
         u5 u6 F fc cf X act Q
         Hinv FR HM' HFD HA Hk Hkl Hw Hb Hrl Hu Hbw Hin Hop1 Hop2 Hop3 Hop0 Hsepo HK.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  pose proof (Lcs _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hbfs.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
  destruct (gA_buf crs lvs Σ' st m g Hinv) as [Hbacc Hbrng].
  destruct (af_acc_live RT AF Σ' m op osz ART' Hin) as [_ Hoacc].
  destruct (asta_unpin RT Σ' PM' mo' _ cf HA) as [_ Ho].
  assert (Elen : Z.of_nat (length (gz_bytes w)) = k) by (rewrite ggA_len_gz_bytes; exact Hw).
  assert (Hwr : wr_at asegs m (Bf + zlen acc) k).
  { destruct Hu as [_ Hwu]. destruct (pr_wr_at_splitA m _ _ k Hwu ltac:(lia)) as [Hw1 _]. exact Hw1. }
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PM' mo' cf HA); [| exact Ho].
  eapply cps_conseq.
  { refine (MEMCPYA Σ' (pin PM' mo') (wz GGA_RM) (wz (usp + -176)) gp tp u0 u1 u2 (wz ((A + 16) ≫ 3 + SHB))
              (wz ((A + 8) ≫ 3 + SHB)) (wz (Bf + zlen acc)) (wz nxt) (wz k) b3 b4 b5 b6 b7 (wz A) (wz (A + 8))
              (wz (A + 16)) (wz (Bf + zlen acc)) (wz res) (wz k) (wz nxt) (wz (A ≫ 3 + SHB)) (wz k) (wz left)
              u3 u4 u5 u6 F fc m
              (Bf + zlen acc) nxt (gz_bytes w) lo
              (pin_fdfs_only PM' mo' HFD) (pin_mat_stable PM' mo' HM') eq_refl eq_refl _ _ _ _ Hbw _ _ _ ART' MI _).
    - rewrite Elen. reflexivity.
    - unfold USTACK_TOP in *; lia.
    - unfold USTACK_TOP in *; lia.
    - unfold USTACK_TOP in *; lia.
    - rewrite Elen. split.
      + intros _. split; [exact (ggA_acc_sub m op osz nxt k Hoacc Hop1 Hop2)|].
        left. exists op, osz. split; [exact Hin| lia].
      + left. lia.
    - rewrite Elen. split; [| split].
      + intros _. split; [exact (ggA_acc_sub m Bf len0 (Bf + zlen acc) k Hbacc ltac:(lia) ltac:(lia))|].
        exact (ggA_rng_sub RT Σ' Bf len0 (Bf + zlen acc) k Hbrng ltac:(lia) ltac:(lia)).
      + intros i Hi. rewrite gA_sp'. exact (gA_bufcl crs lvs Σ' st m g (Bf + zlen acc + i) Hinv ltac:(lia)).
      + exact Hwr.
    - rewrite Elen. lia.
    - unfold call_ok. rewrite gA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia. }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ'. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ' _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & RTA & PRES & BZ) & HA6).
  rewrite ret_pc_even in HA6 by (unfold GGA_RM; lia).
  rewrite gA_sp' in RTA, PRES. rewrite Elen in PRES.
  pose proof RTA as (ART6 & MI6 & WM6 & STK6).
  pose proof (gA_rt_keep crs lvs Σ' st m m6 g (Bf + zlen acc) k Hinv ltac:(lia) ltac:(lia) PRES RTA) as Hinv6.
  assert (FR6 : rw_cells asegs m6 (usp + -176)
                  (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0)).
  { apply (rw_cells_agree_nw asegs m m6 _ _ FR). intros yq Hyq. unfold ggA_frM in Hyq.
    cbn [app cells_size csize Nat.add] in Hyq. apply PRES; [left; unfold USTACK_TOP in *; lia| lia]. }
  assert (Hb6 : u8arr asegs m6 Bf (gz_bytes acc)).
  { apply (gA_u8arr_agree m m6 _ _ Hb). intros x Hx. rewrite ggA_len_gz_bytes in Hx.
    apply PRES; [exact (gA_bufcl crs lvs Σ' st m g (bv_unsigned x) Hinv ltac:(lia))| lia]. }
  assert (Hw6 : u8arr asegs m6 (Bf + zlen acc) (gz_bytes w)).
  { split; [exact BZ| rewrite Elen; exact (wr_at_transport asegs m m6 _ _ Hwr WM6)]. }
  destruct (pr_u8arr_splitA m (Bf + zlen acc) rest k Hu ltac:(lia)) as [_ Hrest].
  assert (Hrest6 : u8arr asegs m6 (Bf + zlen acc + k) (skipn (Z.to_nat k) rest)).
  { apply (gA_u8arr_agree m m6 _ _ Hrest). intros x Hx. rewrite length_skipn in Hx.
    apply PRES; [exact (gA_bufcl crs lvs Σ' st m g (bv_unsigned x) Hinv ltac:(lia))| lia]. }
  assert (KA : forall x : word, A <= bv_unsigned x < A + 248 -> m6 x = m x).
  { pose proof Hgf as Hgf'. destruct Hgf' as [[Hfile _] _].
    pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hsep. change (fp_of addr (owned (Some g))) with
      (gz_fp addr dblocks iblocks g) in Hsep. rewrite Forall_forall in Hsep.
    pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as DA. cbn [fst snd] in DA. rewrite <- Hfile in DA.
    unfold GZ_STATE_SIZE in DA.
    intros x Hx. apply PRES; [| lia]. right; right; left. exists A, 248. split; [| lia].
    inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  apply (HK m6 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F6 _ Hinv6 KA FR6).
  - rewrite ggA_gz_bytes_app. apply ggA_u8arr_app; [exact Hb6| rewrite ggA_len_gz_bytes; exact Hw6].
  - replace (Bf + zlen (acc ++ w)) with (Bf + zlen acc + k) by (unfold zlen in *; rewrite length_app; lia).
    exact Hrest6.
  - exact HA6.
Qed.

(** The handle's head as the walks take it ([gunA_hd]: junk and again as word cells), and the rest of the relation
    (PGzungetcOkA's [uA_rel], here). *)
Lemma gA_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells asegs m A
      (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
               (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem asegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ (16 <= length pad0)%nat
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & _ & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { pose proof (PGzlookA.glk_hd_ofA g m A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
    rewrite Hm in GH. unfold gunA_hd. unfold RLook.glk_hd in GH. exact GH. }
  split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [eapply GzHead14.head_cells_pad0_len; exact Hhead|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** After stores inside the head ([(A, A + 136)]): the invariant for a handle [g'] that differs from [g] only in
    fields the head holds, given the new head cells (as the walks leave them) and [g']'s field facts
    (PGzungetcOkA's [uA_head_move], here). *)
Lemma gA_head_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  gA_inv crs lvs Σ' st m g -> stk asegs m (usp + -176) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' A
    (gunA_hd (x_have (g_x g')) nxt' (x_pos (g_x g')) GZ_READ (g_fd g') (addr (fst (g_path g'))) (g_size g') (g_want g')
             inp outp (g_direct g') (g_junk g') how (g_again g') start eof past' (g_level g') (g_strategy g') rst skip'
             (g_err g') (msg_addr addr g') (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> g_fd g' = g_fd g -> owned (Some g') = owned (Some g) ->
  gz_ok g' -> gz_er (Some g') ->
  gA_inv crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1
         p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU WM MI GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Efd Eo Hok' Her'.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (Hm' : g_mode g' = GZ_READ) by (rewrite Emode; exact Hm).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (_ & HA' & HA63).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (gA_inv_write crs lvs Σ' st m m' g g' [(A, A + 136)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - split; [split; [rewrite Eself; exact Hfile|]|].
    + assert (Kt : keeps asegs (GzKeepA.tail_K addr dblocks iblocks g') m m').
      { apply (disj_all_keeps asegs _ _ m m' MU WM). unfold disj_all, GzKeepA.tail_K. constructor.
        - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
        - apply Forall_forall. intros iv Hiv.
          assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
          { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
            rewrite <- Eo'. exact Hiv. }
          pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
          destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
          rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
      assert (GH'' : rw_cells asegs m' (addr (g_self g))
                       (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookA.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hzs, Hz |- *.
      exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
               skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
               (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
               (or_intror Emsg) Kt GH'' Hf').
    + intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
  - exact Her'.
  - exact Hm'.
  - exact (sk_rd_same rd_eof g g' st Hrok Efd Emode).
  - exact Eo.
Qed.

(** The copy loop's head (ML) with out empty: gz_fetch by its full contract (once: its budget must be left);
    -1 with nothing in out ends the loop with what was copied (zlib 1.4); else out is still empty (the read
    statements' [same_pos]): past := 1 and the end. *)
Lemma gA_fround : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (rest : list byte) (left : Z) (j0 j8 j16 j24 j32 : list byte)
    (w40 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_fetch <= cr_of FGzgets -> (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 (Bf + zlen acc) left)
             F (wz GGA_ML) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> 0 < left -> zlen acc + left = len0 - 1 ->
  u8arr asegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr asegs m (Bf + zlen acc) rest ->
  gz_used g + left <= gz_used g0 + len0 -> gA_from g -> frm0 fc ->
  implMA (gzgets_loop gops gfuel n g left acc) st (fun x s' cf' => implMA (gs_kl gops x) s' gA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc rest left j0 j8 j16 j24 j32 w40 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8
         x10 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Hh Hl Hacc Hb Hrl Hu Hused Hfrom Hfc.
  destruct n as [|n]; [cbn [gzgets_loop]; apply (sk_gunr gops gunr_munr nstep)|].
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (gA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  rewrite Hh in GH.
  apply (gsA_fetch gops gret_mret gbind_mbind gfuel nstep Hnobs n g left acc st _ cf Hh).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply ggA_wml_fetch;
      first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
            | exact ART' | exact INA | exact GH | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & -> & HA1). clear HA1x.
  eapply (gA_fcall crs lvs Σ' PM' mo' st m g (wz GGA_RF2) t0 t1 t2 (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB))
            a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16)) (wz (Bf + zlen acc)) x6 x7 x8 (wz (A ≫ 3 + SHB))
            (wz 0) (wz left) t3 t4 t5 t6 F fc c1 _ Hbc Hbl Hinv HM' HFD Hh Hfc HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite gA_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GGA_RF2; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof (Lmono c st st2 m m2 sp (wz (usp + -176)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite gA_sp'; lia) (fun x H => H)) as Fr0.
  assert (FR2 : rw_cells asegs m2 (usp + -176)
                  (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -176)) ERRNO_IV yq Hfr2); [rewrite gA_sp'; lia| apply gA_out_errno; lia]. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold ggA_frM in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -176 + Z.of_nat 176) with usp in STKf2 by lia.
  assert (KB : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m2 x = m x)
    by (intros x Hx; exact (Lck c st st2 m m2 sp _ Bf len0 x Fr0 Hcl Hx ltac:(first [exact I| exact (gA_buf_errno _ Hx)]))).
  assert (Hb2 : u8arr asegs m2 Bf (gz_bytes acc)).
  { apply (gA_u8arr_agree m m2 _ _ Hb). intros x Hx. apply KB. rewrite ggA_len_gz_bytes in Hx. lia. }
  assert (Hu2 : u8arr asegs m2 (Bf + zlen acc) rest).
  { apply (gA_u8arr_agree m m2 _ _ Hu). intros x Hx. apply KB. lia. }
  assert (Hcl2 : client c st2 sp Bf len0) by exact (Lcf c st st2 m m2 sp _ Bf len0 Fr0 Hcl).
  assert (Hfr02 : frame c sE st2 mE m2 sp XB)
    by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -176)) _ XB Hfr2
                                              ltac:(rewrite gA_sp'; lia)
                                              ltac:(first [exact (fun x _ => I)| exact (fun x H => proj2 H)]))).
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hused1 : gz_used g1 + left <= gz_used g0 + len0) by (unfold gz_used in *; rewrite P1, P2, P3; exact Hused).
  assert (Hfrom1 : gA_from g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  assert (Hh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Hh).
  assert (Hinv2 : gA_inv (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj Hcl2 (conj ART2
             (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
  destruct (gA_rel st2 m2 g1 Hgf2 Hm1) as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 &
    past1 & rst1 & ao1 & pad01 & pad11 & p11 & p21 & GH1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 &
    Hgok1 & L161 & _).
  rewrite Hh1 in GH1.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfile1 in H. exact H. }
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: out still empty: past := 1, the end *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
    replace (x_have (g_x g1) =? 0) with true by (rewrite Hh1; reflexivity). cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply ggA_wf2_eof with (Bf := Bf) (r := 0);
        first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact ART2 | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GH1 | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HE & HA3). clear HA3x.
    destruct HE as (xra3 & u0 & u1 & u2 & y0 & y1 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y2 & y3 & y4 & y6 & y7 & y8 &
                    y9 & y10 & y11 & u3 & u4 & u5 & u6 & m3 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR3 & ST3 & GH3 &
                    MU3 & WM3 & MI3).
    assert (Hinv3 : gA_inv (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m3 (set_past 1 g1)).
    { eapply (gA_head_move (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 st2 m2 m3 g1 (set_past 1 g1) nxt1 nxt1
                inp1 outp1 start1 skip1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 1 rst1 ao1 pad01 pad11 p11 p21 Hinv2 STKf2
                Hzs1 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 Hfile1 L161 MU3 WM3 MI3).
      - change (msg_addr addr (set_past 1 g1)) with (msg_addr addr g1).
        cbn [set_past g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_err x_have x_pos].
        rewrite Hh1. exact GH3.
      - exact (sk_past_fields addr g1 inp1 outp1 nxt1 start1 skip1 ni1 no1 how1 eof1 past1 rst1 ao1 Hfields1 Hm1).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact (sk_past_ok g1 Hgok1).
      - exact (sk_past_er g1 Her1). }
    assert (DA : Bf + len0 <= A \/ A + 248 <= Bf).
    { pose proof (Lcsep _ _ _ _ _ _ _ _ _ (proj1 Henv2) (Hcsp c st2 sp (wz (usp + -176)) Bf len0 Hcl2
                                                             ltac:(rewrite gA_sp'; lia))) as Hsep2.
      change (fp_of addr (owned (Some g1))) with (gz_fp addr dblocks iblocks g1) in Hsep2.
      rewrite Forall_forall in Hsep2. pose proof (Hsep2 _ (in_gzfp_self addr dblocks iblocks g1)) as D.
      cbn [fst snd] in D. rewrite <- Hfile1 in D. unfold GZ_STATE_SIZE in D. exact D. }
    assert (Hb3 : u8arr asegs m3 Bf (gz_bytes acc)).
    { apply (gA_u8arr_agree m2 m3 _ _ Hb2). intros x Hx. apply MU3. cbn [outside]. split; [| exact I].
      rewrite ggA_len_gz_bytes in Hx. lia. }
    assert (Hu3 : u8arr asegs m3 (Bf + zlen acc) rest).
    { apply (gA_u8arr_agree m2 m3 _ _ Hu2). intros x Hx. apply MU3. cbn [outside]. split; [| exact I]. lia. }
    exact (gA_end false (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m3
             (set_past 1 g1) acc rest k0 k8 k16 k24 k32 k40 xra3 u0 u1 u2 y0 y1 d0 d1 d2 d3 d4 d5 d6 d7 y2 y3 y4 y6 y7 y8
             y9 y10 y11 u3 u4 u5 u6 FF2 fc2 c3 Hbc Hbl ltac:(lia) Hinv3 FR3 mat_stable_true HA3 ltac:(lia)
             Hb3 Hrl Hu3 ltac:(unfold gz_used in *; cbn [set_past g_x g_seek g_skip x_pos]; lia)
             ltac:(destruct Hfrom1 as [Hf1' Hf2']; split; [exact Hf1'| exact Hf2']) Hfc2).
  - (* -1 with nothing in out: the end, with what was copied *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Hh1; reflexivity). cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply ggA_wf2_fail with (Bf := Bf) (P := fun m' => m' = m2);
        first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GH1 | reflexivity | exact MI2 | lia
              | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HE & HA3). clear HA3x.
    destruct HE as (xra3 & u0 & u1 & u2 & y0 & y1 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y2 & y3 & y4 & y6 & y7 & y8 &
                    y9 & y10 & y11 & u3 & u4 & u5 & u6 & m3 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR3 & ST3 & -> &
                    MU3 & WM3 & MI3).
    exact (gA_end true (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2
             g1 acc rest k0 k8 k16 k24 k32 k40 xra3 u0 u1 u2 y0 y1 d0 d1 d2 d3 d4 d5 d6 d7 y2 y3 y4 y6 y7 y8
             y9 y10 y11 u3 u4 u5 u6 FF2 fc2 c3 Hbc Hbl ltac:(lia) Hinv2 FR3 mat_stable_true HA3 ltac:(lia)
             Hb2 Hrl Hu2 ltac:(lia) Hfrom1 Hfc2).
Qed.



(** memcpy returned (RM) with [k] bytes copied after [acc0] ([accN] now in buf): x.have, x.next, x.pos stepped
    over them; [step_end] = the newline was found or no room is left: the end; else ([res] = 0) the copy loop's head
    with out empty. *)
Lemma gA_cpy_tail : forall (step_end : bool) n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model)
    (st : St) (m : mem) (g : G) (acc0 accN : list Z) (rest : list byte) (k res nxt left : Z) (op : ptr)
    (j0 j8 j16 j24 j32 : list byte)
    (w40 u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch <= cr_of FGzgets -> (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GGA_RM) u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 (wz res) (wz k) (wz nxt) (wz k) u3 u4 u5 u6
                 (Bf + zlen acc0) left)
             F (wz GGA_RM) fc None m (seg_rom asegs))) cf ->
  b_ptr (g_out g) = Some op -> nxt = addr op + x_next (g_x g) -> x_have (g_x g) <> 0 ->
  0 < k <= x_have (g_x g) -> k <= left -> zlen accN = zlen acc0 + k -> zlen acc0 + left = len0 - 1 ->
  0 <= res < 2 ^ 63 ->
  (if step_end then res <> 0 \/ left - k = 0 else res = 0 /\ k < left /\ k = x_have (g_x g)) ->
  u8arr asegs m Bf (gz_bytes accN) -> Z.of_nat (length rest) = len0 - zlen accN -> u8arr asegs m (Bf + zlen accN) rest ->
  gz_used g + left <= gz_used g0 + len0 -> gA_from g -> frm0 fc ->
  implMA (if step_end then mret (sk_upd g k, accN, false)
          else gzgets_loop gops gfuel n (sk_upd g k) (left - k) accN)
    st (fun x s' cf' => implMA (gs_kl gops x) s' gA_Q cf') cf.
Proof.
  intros step_end n crs lvs Σ' PM' mo' st m g acc0 accN rest k res nxt left op j0 j8 j16 j24 j32 w40 u0 u1 u2 a0 a1 a2 a3
         a4 a5 a6 a7 u3 u4 u5 u6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eop Enxt Hh Hk Hkl HlN Hacc Hrs Hcase Hb Hrl Hu Hused
         Hfrom Hfc.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  destruct (gA_rel st m g Hgf Hm) as (nxt2 & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & _ & _ & _ & Esk).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hby
                                  & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof (gz_used_ok g Hgok) as Eu.
  pose proof HU as HU'.
  unfold POS_MAX in Ok3, HU'.
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0) by (intros E; specialize (Hhv Hh); lia).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F2 Hol) as (op2 & Eop2 & Eoutp). rewrite Eop in Eop2. injection Eop2 as <-.
  pose proof (F3 Hol (fun _ => Hh)) as Enxt2. rewrite Eoutp, <- Enxt in Enxt2. subst nxt2.
  specialize (Hhv Hh).
  assert (Hown : In (op, zlen (b_data (g_out g))) (owned (Some g))) by (right; apply in_owned_out; [exact Hs| exact Eop]).
  assert (INO : In (addr op, zlen (b_data (g_out g))) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. exact (Hlive _ Hown). }
  pose proof (af_live_range RT AF Σ' m _ _ ART' INO) as (Op0 & _).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow. rewrite Forall_forall in Hbelow.
  pose proof (Hbelow _ (in_fp addr _ _ Hown)) as Bo. cbn [fst snd] in Bo.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hsep.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep. rewrite Forall_forall in Hsep.
  pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as DA. cbn [fst snd] in DA. rewrite <- Hfile in DA.
  unfold GZ_STATE_SIZE in DA.
  assert (Hzacc : 0 <= zlen acc0) by (unfold zlen; lia).
  assert (HzN : 0 <= zlen accN) by (unfold zlen; lia).
  (* the invariant for the handle after the step over [k] bytes, from the head the walks leave *)
  assert (HMV : forall (m1 : mem), munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
            rw_cells asegs m1 A
              (gunA_hd (x_have (g_x g) - k) (nxt + k) (x_pos (g_x g) + k) GZ_READ (g_fd g) (addr (fst (g_path g)))
                 (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g)
                 (g_strategy g) rst skip (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            gA_inv crs lvs Σ' st m1 (sk_upd g k)).
  { intros m1 MU1 WM1 MI1 GH1.
    eapply (gA_head_move crs lvs Σ' st m m1 g (sk_upd g k) nxt (nxt + k) inp outp start skip skip ni no ti to how eof
              past past rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [exact GH1| | reflexivity ..| | ].
    - apply sk_upd_fields; [exact Hfields| exact Hm| lia].
    - apply sk_upd_ok; [exact Hgok| exact Her| exact Hm| lia|]. unfold POS_MAX. lia.
    - exact (sk_upd_er g k Her Hm ltac:(lia)). }
  assert (HnB : forall (m1 : mem), munch [(A, A + 136)] m m1 -> forall x : word,
            Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x).
  { intros m1 MU1 x Hx. apply MU1. cbn [outside]. split; [lia| exact I]. }
  (* the walks' ranges, each from the few facts it needs (lia over the whole context is slow here) *)
  assert (Hhv31 : x_have (g_x g) < 2 ^ 31) by (clear - Ok1; lia).
  assert (Hl31 : k <= left < 2 ^ 31) by (clear - Hkl Hacc Hzacc Hlen0; lia).
  assert (Hnx : 0 <= nxt < 2 ^ 62)
    by (clear - Enxt Op0 Bo Elo Ok2 LO SPH; unfold USTACK_TOP in SPH; lia).
  assert (HBf47 : Bf < 2 ^ 47) by (clear - HBtop Hlen0; lia).
  assert (Hbp : 0 <= Bf + zlen acc0 < 2 ^ 62) by (clear - HBf HBtop Hzacc Hacc Hkl Hk; lia).
  destruct step_end.
  - (* the end *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply ggA_wcpy_end with (Bf := Bf);
        first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact HBf47 | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI
              | exact Hcase | exact Hk | exact Hhv31 | exact Hl31 | exact Hnx | exact Ok3 | exact Hbp | exact Hrs
              | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HE & HA1). clear HA1x.
    destruct HE as (xra1 & w0 & w1 & w2 & y0 & y1 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y2 & y3 & y4 & y6 & y7 & y8 &
                    y9 & y10 & y11 & w3 & w4 & w5 & w6 & m1 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR1 & ST1 & GH1 &
                    MU1 & WM1 & MI1).
    pose proof (HMV m1 MU1 WM1 MI1 GH1) as Hinv1.
    apply (implMA_ret asegs node nstep obsF (fun mo => conj eq_refl eq_refl)).
    replace (Bf + zlen acc0 + k) with (Bf + zlen accN) in HA1 by lia.
    apply (gA_end false crs lvs Σ' PM' mo' st m1 (sk_upd g k) accN rest k0 k8 k16 k24 k32 k40 xra1 w0 w1 w2 y0 y1 d0 d1
             d2 d3 d4 d5 d6 d7 y2 y3 y4 y6 y7 y8 y9 y10 y11 w3 w4 w5 w6 F fc c1 ltac:(lia) ltac:(lia) ltac:(lia) Hinv1 FR1
             HM' HA1).
    + lia.
    + apply (gA_u8arr_agree m m1 _ _ Hb). intros x Hx. rewrite ggA_len_gz_bytes in Hx. apply (HnB m1 MU1). lia.
    + exact Hrl.
    + apply (gA_u8arr_agree m m1 _ _ Hu). intros x Hx. apply (HnB m1 MU1). lia.
    + unfold gz_used in *. unfold sk_upd. cbn [set_pos set_xnext set_have set_x g_x x_pos g_seek g_skip]. lia.
    + destruct Hfrom as [Hf1' Hf2']. split; [exact Hf1'| unfold sk_upd; cbn [set_pos set_x g_x x_pos]; lia].
    + exact Hfc.
  - (* out now empty, room left: the copy loop's head *)
    destruct Hcase as (Er & Hkl' & Ekh). subst res.
    assert (Hl31' : k < left < 2 ^ 31) by (clear - Hkl' Hl31; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply ggA_wcpy_more with (Bf := Bf);
        first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact HBf47 | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI
              | exact Hk | exact Hhv31 | exact Hl31' | exact Hnx | exact Ok3 | exact Hbp
              | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra1 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y6 & y7 & y8 & y10 & w3 & w4 & w5 & w6 &
                    m1 & k0 & k8 & k16 & k24 & k32 & w40' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    pose proof (HMV m1 MU1 WM1 MI1 GH1) as Hinv1.
    replace (Bf + zlen acc0 + k) with (Bf + zlen accN) in HA1 by lia.
    apply (gA_fround n crs lvs Σ' PM' mo' (sk_upd g k) st m1 accN rest (left - k) k0 k8 k16 k24 k32 w40' xra1 w0 w1 w2
             d0 d1 d2 d3 d4 d5 d6 d7 y6 y7 y8 y10 w3 w4 w5 w6 F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1).
    + unfold sk_upd. cbn [set_pos set_xnext set_have set_x g_x x_have]. lia.
    + lia.
    + lia.
    + apply (gA_u8arr_agree m m1 _ _ Hb). intros x Hx. rewrite ggA_len_gz_bytes in Hx. apply (HnB m1 MU1). lia.
    + exact Hrl.
    + apply (gA_u8arr_agree m m1 _ _ Hu). intros x Hx. apply (HnB m1 MU1). lia.
    + unfold gz_used in *. unfold sk_upd. cbn [set_pos set_xnext set_have set_x g_x x_pos g_seek g_skip]. lia.
    + destruct Hfrom as [Hf1' Hf2']. split; [exact Hf1'| unfold sk_upd; cbn [set_pos set_x g_x x_pos]; lia].
    + exact Hfc.
Qed.


(** The copy loop's head (ML) with bytes in out: memchr for the newline in [k = min(x.have, left)] bytes from
    x.next, __asan_memcpy of the bytes through it (or all [k]) into buf, x.have / x.next / x.pos stepped; the end when
    the newline was found or no room is left, else (out now empty) the fetch round. *)
Lemma gA_round : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (rest : list byte) (left : Z) (j0 j8 j16 j24 j32 : list byte)
    (w40 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_fetch <= cr_of FGzgets -> (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frM Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 w40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 (Bf + zlen acc) left)
             F (wz GGA_ML) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) <> 0 -> 0 < left -> zlen acc + left = len0 - 1 ->
  u8arr asegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr asegs m (Bf + zlen acc) rest ->
  gz_used g + left <= gz_used g0 + len0 -> gA_from g -> frm0 fc ->
  implMA (gzgets_loop gops gfuel n g left acc) st (fun x s' cf' => implMA (gs_kl gops x) s' gA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc rest left j0 j8 j16 j24 j32 w40 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8
         x10 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Hh Hl Hacc Hb Hrl Hu Hused Hfrom Hfc.
  destruct n as [|n]; [cbn [gzgets_loop]; apply (sk_gunr gops gunr_munr nstep)|].
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  destruct (gA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hby
                                  & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0) by (intros E; specialize (Hhv Hh); lia).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F2 Hol) as (op & Eop & Eoutp).
  pose proof (F3 Hol (fun _ => Hh)) as Enxt.
  specialize (Hhv Hh).
  destruct Hmem as (_ & Hmout & _).
  pose proof (Hmout Hol) as Uout. rewrite Eoutp in Uout.
  assert (Hown : In (op, zlen (b_data (g_out g))) (owned (Some g))) by (right; apply in_owned_out; [exact Hs| exact Eop]).
  assert (INO : In (addr op, zlen (b_data (g_out g))) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. exact (Hlive _ Hown). }
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow. rewrite Forall_forall in Hbelow.
  pose proof (Hbelow _ (in_fp addr _ _ Hown)) as Bo. cbn [fst snd] in Bo.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hsep. rewrite Forall_forall in Hsep.
  pose proof (Hsep _ (in_fp addr _ _ Hown)) as Dout. cbn [fst snd] in Dout.
  pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as DA. cbn [fst snd] in DA. rewrite <- Hfile in DA.
  unfold GZ_STATE_SIZE in DA.
  pose proof (af_live_range RT AF Σ' m _ _ ART' INO) as (Op0 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  set (have := x_have (g_x g)) in *. set (xn := x_next (g_x g)) in *. set (data := b_data (g_out g)) in *.
  assert (Hhv0 : 0 < have) by (unfold have in *; lia).
  set (k := Z.min have left).
  set (w := gs_w g left).
  set (buf := skipn (Z.to_nat xn) (gz_bytes data)).
  destruct (pr_u8arr_splitA m (addr op) (gz_bytes data) xn Uout ltac:(rewrite ggA_len_gz_bytes; unfold zlen in *; lia))
    as [_ Ubuf].
  rewrite Eoutp in Enxt. rewrite <- Enxt in Ubuf. pose proof (proj1 Ubuf) as Hbuf. fold buf in Hbuf.
  assert (Lbuf : Z.of_nat (length buf) = have)
    by (unfold buf; rewrite length_skipn, <- (ggA_len_gz_bytes data) in *; unfold zlen in *; lia).
  assert (Ew : firstn (Z.to_nat k) buf = gz_bytes w).
  { unfold buf, w, gs_w, lsub, gz_bytes. rewrite skipn_map, firstn_map. reflexivity. }
  assert (Hwb : Forall (fun v => 0 <= v < 256) w)
    by (unfold w, gs_w; apply ggA_forall_lsub; exact Hby).
  assert (Lw : zlen w = k).
  { unfold w, gs_w, lsub, zlen. rewrite length_firstn, length_skipn. fold data xn have k. unfold zlen in Elo. lia. }
  apply (gsA_have gops gret_mret gbind_mbind gfuel nstep Hnobs n g left acc st _ cf Hh).
  (* the ranges the walks and the two runtime calls ask, each from the few facts it needs (lia over the whole
     context is slow here) *)
  assert (Hh31 : 0 < have < 2 ^ 31) by (clear - Hhv0 Ok1; lia).
  assert (Hl31 : 0 < left < 2 ^ 31) by (clear - Hl Hacc Hzacc Hlen0; lia).
  assert (Hnx : 0 <= nxt < 2 ^ 62) by (clear - Enxt Op0 Bo Elo Ok2 LO SPH; unfold USTACK_TOP in SPH; lia).
  assert (Hnx0 : 0 < nxt) by (clear - Enxt Op0 Ok2; lia).
  assert (Hk31 : 0 < k < 2 ^ 31) by (unfold k; clear - Hh31 Hl31; lia).
  assert (Hk0 : 0 < k) by (clear - Hk31; lia).
  assert (Hkh : k <= have) by (unfold k; apply Z.le_min_l).
  assert (Hkl : k <= left) by (unfold k; apply Z.le_min_r).
  assert (Hkb : k <= Z.of_nat (length buf)) by (clear - Hkh Lbuf; lia).
  assert (Hop1 : addr op <= nxt) by (clear - Enxt Ok2; lia).
  assert (Hop2 : nxt + Z.of_nat (length buf) <= addr op + zlen data) by (clear - Lbuf Enxt Hhv Elo; lia).
  assert (Hop2k : nxt + k <= addr op + zlen data) by (clear - Hop2 Hkb; lia).
  assert (Hak : zlen acc + k <= len0 - 1) by (clear - Hacc Hkl; lia).
  assert (Hsepo : Bf + len0 <= addr op \/ addr op + zlen data <= Bf) by (clear - Dout; lia).
  (* to memchr's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply ggA_wml_chr;
      first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
            | exact ART' | exact INA | exact GH | exact MI | exact Hh31 | exact Hl31 | exact Hnx | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & -> & HA1). clear HA1x.
  fold have in HA1. fold k in HA1.
  eapply (gA_chr_core crs lvs Σ' PM' mo' st m g acc rest buf k nxt left (addr op) (zlen data) j0 j8 j16 j24 j32 w40
            t0 t1 t2 a3 a4 a5 a6 a7 x6 x7 t3 t4 t5 t6 F fc c1 _ _ Hinv FR HM' HFD HA1 Hk31 Hkb Hb Hu Hrl Hbuf INO Hop1
            Hop2 Bo Op0).
  intros m1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 Fq1 c2 Hinv1 KA1 FR1 Hb1 Hu1 Hbuf1 HA2.
  unfold memchr_res in HA2. rewrite Ew in HA2.
  pose proof (ggA_find_bytes w 0 Hwb) as Ef. cbn [Nat.add] in Ef.
  destruct (find_byte 10 (gz_bytes w)) as [i|] eqn:Eb.
  - (* the newline found [i] bytes on: copy [i + 1] bytes; the end *)
    destruct (find_byte_Some _ _ _ Eb) as (Hil0 & _).
    assert (Hil : Z.of_nat i < k) by (pose proof (ggA_len_gz_bytes w) as E; rewrite Lw in E; clear - E Hil0; lia).
    rewrite (gs_body_found gops gfuel n g left acc i (nth i w 0) Ef). rewrite gret_mret.
    assert (Hi0 : 0 <= Z.of_nat i < k) by (clear - Hil; lia).
    assert (Hnx' : 0 < nxt < 2 ^ 62) by (clear - Hnx Hnx0; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ c2 HM' HA2).
    { intros ms <-. eapply ggA_wchr_f; first [exact Hi0 | exact (proj2 Hk31) | exact Hnx' | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ' _ _ c3 HA3x) as (ms3 & -> & HA3). clear HA3x.
    set (k' := Z.of_nat i + 1) in *.
    set (w' := firstn (Z.to_nat k') w).
    assert (Hk'0 : 0 < k') by (unfold k'; clear; lia).
    assert (Hk'k : k' <= k) by (unfold k'; clear - Hil; lia).
    assert (Lw' : zlen w' = k') by (unfold w', zlen; rewrite length_firstn; unfold zlen in Lw; clear - Lw Hk'0 Hk'k; lia).
    assert (Hpre : firstn (Z.to_nat k') buf = gz_bytes w').
    { unfold w', gz_bytes. rewrite <- firstn_map. unfold gz_bytes in Ew. rewrite <- Ew. rewrite firstn_firstn.
      f_equal. clear - Hk'k Hk'0. lia. }
    assert (Hbw' : bytes_at asegs m1 nxt (gz_bytes w')).
    { rewrite <- (firstn_skipn (Z.to_nat k') buf) in Hbuf1. apply bytes_at_app in Hbuf1. destruct Hbuf1 as [Hb' _].
      rewrite Hpre in Hb'. exact Hb'. }
    assert (Hak' : zlen acc + k' <= len0 - 1) by (clear - Hak Hk'k; lia).
    assert (Hop2' : nxt + k' <= addr op + zlen data) by (clear - Hop2k Hk'k; lia).
    eapply (gA_cpy_core crs lvs Σ' PM' mo' st m1 g acc rest w' k' (nxt + Z.of_nat i) nxt left (addr op) (zlen data)
              j0 j8 j16 j24 j32 w40 u0 u1 u2 e3 e4 e5 e6 e7 u3 u4 u5 u6 Fq1 fc c3 _ _ Hinv1 FR1 HM' HFD HA3 Hk'0
              Hak' Lw' Hb1 Hrl Hu1 Hbw' INO Hop1 Hop2' Bo Op0 Hsepo).
    intros m2 v0 v1 v2 d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 F2' c4 Hinv2 KA2 FR2 Hb2 Hu2 HA4.
    assert (HlN : zlen (acc ++ w') = zlen acc + k')
      by (rewrite <- Lw'; unfold zlen; rewrite length_app, Nat2Z.inj_add; reflexivity).
    assert (Hrl' : Z.of_nat (length (skipn (Z.to_nat k') rest)) = len0 - zlen (acc ++ w'))
      by (rewrite HlN, length_skipn; clear - Hrl Hk'0 Hak'; lia).
    assert (Hk'h : 0 < k' <= x_have (g_x g)) by (fold have; clear - Hk'0 Hk'k Hkh; lia).
    assert (Hk'l : k' <= left) by (clear - Hk'k Hkl; lia).
    assert (Hrs1 : 0 <= nxt + Z.of_nat i < 2 ^ 63) by (clear - Hnx Hi0 Hk31; lia).
    assert (Hcs : nxt + Z.of_nat i <> 0 \/ left - k' = 0) by (left; clear - Hnx0; lia).
    exact (gA_cpy_tail true n crs lvs Σ' PM' mo' st m2 g acc (acc ++ w') (skipn (Z.to_nat k') rest) k'
             (nxt + Z.of_nat i) nxt left op j0 j8 j16 j24 j32 w40 v0 v1 v2 (wz (Bf + zlen acc)) d1 d2 d3 d4 d5 d6 d7 v3 v4
             v5 v6 F2' fc c4 Hbc Hbl Hinv2 FR2 HM' HFD HA4 Eop Enxt Hh Hk'h Hk'l HlN Hacc Hrs1 Hcs Hb2 Hrl' Hu2 Hused
             Hfrom Hfc).
  - (* no newline in the window: copy all [k] bytes *)
    rewrite (gs_body_nf gops gfuel n g left acc Ef). fold have. fold k. fold w.
    replace (firstn (Z.to_nat k) w) with w by (rewrite firstn_all2; [reflexivity| unfold zlen in Lw; lia]).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ c2 HM' HA2).
    { intros ms <-. eapply ggA_wchr_nf; first [exact Hk31 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ' _ _ c3 HA3x) as (ms3 & -> & HA3). clear HA3x.
    assert (Hbw : bytes_at asegs m1 nxt (gz_bytes w)).
    { rewrite <- (firstn_skipn (Z.to_nat k) buf) in Hbuf1. apply bytes_at_app in Hbuf1. destruct Hbuf1 as [Hb' _].
      rewrite Ew in Hb'. exact Hb'. }
    eapply (gA_cpy_core crs lvs Σ' PM' mo' st m1 g acc rest w k 0 nxt left (addr op) (zlen data) j0 j8 j16 j24 j32 w40
              u0 u1 u2 e3 e4 e5 e6 e7 u3 u4 u5 u6 Fq1 fc c3 _ _ Hinv1 FR1 HM' HFD HA3 Hk0 Hak Lw Hb1
              Hrl Hu1 Hbw INO Hop1 Hop2k Bo Op0 Hsepo).
    intros m2 v0 v1 v2 d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 F2' c4 Hinv2 KA2 FR2 Hb2 Hu2 HA4.
    assert (HlN : zlen (acc ++ w) = zlen acc + k)
      by (rewrite <- Lw; unfold zlen; rewrite length_app, Nat2Z.inj_add; reflexivity).
    assert (Hrl' : Z.of_nat (length (skipn (Z.to_nat k) rest)) = len0 - zlen (acc ++ w))
      by (rewrite HlN, length_skipn; clear - Hrl Hk0 Hak; lia).
    assert (Hres0 : 0 <= 0 < 2 ^ 63) by (clear; lia).
    assert (Hkh2 : 0 < k <= x_have (g_x g)) by (fold have; exact (conj Hk0 Hkh)).
    destruct (Z.eqb_spec (left - k) 0) as [E0|E0]; cbn [negb].
    + rewrite gret_mret.
      assert (Hcs : 0 <> 0 \/ left - k = 0) by (right; exact E0).
      exact (gA_cpy_tail true n crs lvs Σ' PM' mo' st m2 g acc (acc ++ w) (skipn (Z.to_nat k) rest) k 0 nxt left op
               j0 j8 j16 j24 j32 w40 v0 v1 v2 (wz (Bf + zlen acc)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 F2' fc c4 Hbc Hbl Hinv2
               FR2 HM' HFD HA4 Eop Enxt Hh Hkh2 Hkl HlN Hacc Hres0 Hcs Hb2 Hrl' Hu2 Hused Hfrom Hfc).
    + assert (Hklt : k < left) by (clear - E0 Hkl; lia).
      assert (Ekh : k = x_have (g_x g)) by (fold have; unfold k in Hklt |- *; clear - Hklt; lia).
      assert (Hcs : 0 = 0 /\ k < left /\ k = x_have (g_x g)) by exact (conj eq_refl (conj Hklt Ekh)).
      exact (gA_cpy_tail false n crs lvs Σ' PM' mo' st m2 g acc (acc ++ w) (skipn (Z.to_nat k) rest) k 0 nxt left op
               j0 j8 j16 j24 j32 w40 v0 v1 v2 (wz (Bf + zlen acc)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 F2' fc c4 Hbc Hbl Hinv2
               FR2 HM' HFD HA4 Eop Enxt Hh Hkh2 Hkl HlN Hacc Hres0 Hcs Hb2 Hrl' Hu2 Hused Hfrom Hfc).
Qed.

(* ------------------------------------------------------------------------- *)
(* loop's set-up, the skip loop, the entry                                    *)
(* ------------------------------------------------------------------------- *)

(** "unexpected end of file" (0x23e60): a literal the runtime keeps addressable (its ACC_LITS row), with one 0 byte
    of rodata after its NUL up to the next 8-aligned address (as PGzdecompA's and PGzungetcOkA's). *)
Lemma gA_elit : ro_litA RT GGA_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  assert (E : zlen msg_unexpected_eof + 1 = 23) by reflexivity. rewrite E.
  unfold ro_litA, GGA_EMSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 Hart0. pose proof (af_acc_lits RT AF Σ0 m0 Hart0) as H. rewrite Forall_forall in H.
  apply (H (0x23e40, 23)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

Lemma gA_emsg_ro : ro_bytes asegs GGA_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GGA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma gA_emsg_slack : ro_bytes asegs (GGA_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GGA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma gA_emsg_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GGA_EMSG msg_unexpected_eof.
Proof.
  intros m Hmi. split.
  - unfold GGA_EMSG. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_unexpected_eof. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** The caller's buffer does not meet the state block (the client's memory is apart from what the gz layer owns). *)
Lemma gA_buf_apart : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  gA_inv crs lvs Σ' st m g -> Bf + len0 <= A \/ A + 248 <= Bf.
Proof.
  intros crs lvs Σ' st m g Hinv.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & _ & Hgf & _ & _ & _ & Hcl & _).
  destruct Hgf as [[Hfile _] _].
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ (proj1 Henv) (Hcsp c st sp (wz (usp + -176)) Bf len0 Hcl
                                                          ltac:(rewrite gA_sp'; lia))) as Hsep.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep.
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D.
  cbn [fst snd] in D. rewrite <- Hfile in D. unfold GZ_STATE_SIZE in D. exact D.
Qed.

(** The copy loop's set-up (M0) after the pending skip, buf an array of [len0] bytes: the empty string for len = 1
    (zlib 1.4: the NUL at buf), else the copy loop with left = len - 1 from buf. *)
Lemma gA_m0 : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (bs0 : list byte)
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch <= cr_of FGzgets -> (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frS Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16))
                 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGA_M0) fc None m (seg_rom asegs))) cf ->
  gz_used g <= gz_used g0 -> gA_from g -> u8arr asegs m Bf bs0 -> Z.of_nat (length bs0) = len0 ->
  frm0 fc ->
  implMA (gs_ks gops gfuel len0 (g, 0)) st gA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g bs0 xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 F fc cf Hbc Hbl Hinv FR HM' HFD HA Hused Hfrom Hbs Hlb Hfc.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frS in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -176)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite gA_sp'; lia) ltac:(rewrite gA_sp'; exact STKf)) as Henvsp.
  pose proof (Lcs _ _ _ _ _ _ _ _ _ Henvsp Hcl) as Hbfs.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  assert (HBf47 : Bf < 2 ^ 47) by (clear - HBtop Hlen0; lia).
  unfold gs_ks. replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (Z.eqb_spec (len0 - 1) 0) as [E1|E1].
  - (* len = 1: the NUL at buf, the empty string *)
    rewrite gret_mret.
    assert (E1' : len0 = 1) by (clear - E1; lia).
    rewrite E1' in FR.
    destruct (gA_buf crs lvs Σ' st m g Hinv) as [Hbacc _].
    eapply (gA_exit_str crs lvs Σ' PM' mo' st m g [] bs0 F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA).
    + intros ms <-. change (zlen (@nil Z)) with 0. cbn [gz_bytes map app]. rewrite Z.add_0_r.
      replace (Z.to_nat 0) with (Z.to_nat (Bf - Bf)) by (f_equal; lia).
      eapply evt_cut.
      { eapply ggA_wm0_one with (P := fun m' => m' = m);
          first [exact FR | exact STK | exact MI | reflexivity | exact HA0 | exact HA8 | exact HAh | exact HAlo'
                | exact LOS | exact LO | exact SPH | exact HBf | exact HBf47 | lia | exact 0]. }
      intros ms1 HN.
      destruct HN as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' &
                      x6' & x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 &
                      -> & FR1 & ST1 & -> & MU1 & WM1 & MI1).
      eapply ggA_wnul with (bs := bs0);
        first [exact AF | exact ART' | exact LOW' | exact FR1 | exact ST1 | exact Hbs | exact MI1
              | exact (ggA_acc_sub m Bf len0 Bf 1 Hbacc ltac:(lia) ltac:(lia))
              | exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) lo Bf
                         (gA_bufcl crs lvs Σ' st m g Bf Hinv ltac:(lia)) ltac:(lia))
              | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact HBf47 | lia | exact 0].
    + lia.
    + change (zlen (@nil Z)) with 0. lia.
    + change (zlen (@nil Z)) with 0. lia.
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. change (zlen (@nil Z)) with 0 in Hx.
      exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (usp + -176) lo x
               (gA_bufcl crs lvs Σ' st m g x Hinv ltac:(lia)) ltac:(lia)).
    + lia.
    + exact Hfrom.
    + exact Hfc.
  - (* the copy loop, left = len - 1 *)
    apply (sk_gbind gops gbind_mbind nstep Hnobs).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-.
      eapply ggA_wm0 with (P := fun m' => u8arr asegs m' Bf bs0 /\ gzh st m' A (Some g));
        first [exact AF | exact ART' | exact LOW' | exact FR | exact STK | exact MI | exact (conj Hbs Hgf)
              | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact HBf47
              | (intros m' MU' WM' [Hb' Hg']; split;
                 [ apply (gA_u8arr_agree m m' _ _ Hb'); intros x Hx; apply MU'; cbn [outside]; split; [lia| exact I]
                 | apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hg'
                            (proj1 (pf_api_read g Her Hm g eq_refl)));
                   apply (disj_all_keeps asegs _ _ m m' MU' WM'); unfold disj_all; refine (Forall_impl _ _ Hbelow);
                   intros [x y] Hxy; cbn [fst snd disjoint_from] in Hxy |- *; split; [lia| exact I] ])
              | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra1 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y6 & y7 & y8 & y10 & w3 & w4 & w5 & w6 &
                    m1 & k0 & k8 & k16 & k24 & k32 & w40 & -> & FR1 & ST1 & [Hbs1 Hgf1] & MU1 & WM1 & MI1).
    assert (Hsub : sub_fp [(usp - 176, usp)] ((lo, usp) :: fp_of addr (owned (Some g)))).
    { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I]. }
    pose proof (gA_inv_write crs lvs Σ' st m m1 g g [(usp - 176, usp)] Hinv STKf MU1 Hsub WM1 MI1
                  (fun m'' MU' WM' => ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM'
                     ltac:(apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia))
                  Hgf1 Her Hm Hrok eq_refl) as Hinv1.
    assert (Hb0 : u8arr asegs m1 Bf (gz_bytes [])).
    { cbn [gz_bytes map]. unfold u8arr, bytes_at, wr_at. cbn [length Z.of_nat].
      repeat split; try lia; intros; cbn in *; lia. }
    replace Bf with (Bf + zlen (@nil Z)) in HA1 at 1 by (unfold zlen; cbn; lia).
    assert (Hl1 : 0 < len0 - 1) by (clear - E1 Hlen0; lia).
    assert (Hac0 : zlen (@nil Z) + (len0 - 1) = len0 - 1) by (unfold zlen; cbn; lia).
    assert (Hrl0 : Z.of_nat (length bs0) = len0 - zlen (@nil Z)) by (unfold zlen; cbn; lia).
    assert (Hu0 : u8arr asegs m1 (Bf + zlen (@nil Z)) bs0)
      by (replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia); exact Hbs1).
    assert (Hus : gz_used g + (len0 - 1) <= gz_used g0 + len0) by (clear - Hused; lia).
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh0].
    + exact (gA_fround gfuel crs lvs Σ' PM' mo' g st m1 [] bs0 (len0 - 1) k0 k8 k16 k24 k32 w40 xra1 w0 w1 w2 d0 d1 d2 d3
               d4 d5 d6 d7 y6 y7 y8 y10 w3 w4 w5 w6 F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Hh0 Hl1 Hac0 Hb0 Hrl0 Hu0 Hus
               Hfrom Hfc).
    + exact (gA_round gfuel crs lvs Σ' PM' mo' g st m1 [] bs0 (len0 - 1) k0 k8 k16 k24 k32 w40 xra1 w0 w1 w2 d0 d1 d2 d3
               d4 d5 d6 d7 y6 y7 y8 y10 w3 w4 w5 w6 F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Hh0 Hl1 Hac0 Hb0 Hrl0 Hu0 Hus
               Hfrom Hfc).
Qed.

(** The skip loop's register file (PGzgetsA's [ggA_lr]). *)
Local Notation gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz ((A + 88) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz A) (wz (A + 8)) (wz (A + 16)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 88)) (wz (A + 144))
       (wz (A ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB)) t3 t4 t5 t6).

(** From M0 with the handle [set_past 1 (set_skip14 0 g)] in the head (written from [g]'s at [m]): on to the copy
    loop's set-up (PGzungetcOkA's [uA_past_exit], here). *)
Lemma gA_past_m0 : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m m1 : mem) (bs0 : list byte) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (F : bvmap 5 word) (fc : bv 32) (c1 : config),
  crs + cr_of FGz_fetch <= cr_of FGzgets -> (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g -> stk asegs m (usp + -176) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 A
    (gunA_hd 0 nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g)
             (g_junk g) how (g_again g) start eof 1 (g_level g) (g_strategy g) rst 0 (g_err g) (msg_addr addr g)
             (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells asegs m1 (usp + -176) (ggA_frS Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16))
                 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGA_M0) fc None m1 (seg_rom asegs))) c1 ->
  x_have (g_x g) = 0 -> gz_used g <= gz_used g0 -> gA_from g ->
  u8arr asegs m Bf bs0 -> Z.of_nat (length bs0) = len0 -> frm0 fc ->
  implMA (gs_ks gops gfuel len0 (set_past 1 (set_skip14 0 g), 0)) st gA_Q c1.
Proof.
  intros crs lvs Σ' PM' mo' g st m m1 bs0 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 j0 j8 j16 j24 j32 j40 F fc c1
         Hbc Hbl Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 Hused Hfrom Hbs
         Hlb Hfc.
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & _).
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (Hgok & _ & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  pose proof (gA_buf_apart crs lvs Σ' st m g Hinv) as DA.
  assert (Hok1 : gz_ok (set_past 1 (set_skip14 0 g))) by (apply sk_past_ok; apply sk_skip14_ok; [exact Hgok| lia]).
  assert (Hinv1 : gA_inv crs lvs Σ' st m1 (set_past 1 (set_skip14 0 g))).
  { eapply (gA_head_move crs lvs Σ' st m m1 g (set_past 1 (set_skip14 0 g)) nxt nxt inp outp start skip 0 ni no ti to
              how eof past 1 rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [ | | reflexivity ..| exact Hok1| ].
    - change (msg_addr addr (set_past 1 (set_skip14 0 g))) with (msg_addr addr g).
      cbn [set_past set_skip14 set_skip set_seek g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level
           g_strategy g_err x_have x_pos].
      rewrite Eh0. exact GH1.
    - apply (sk_past_fields addr (set_skip14 0 g) inp outp nxt start 0 ni no how eof past rst ao); [| exact Hm].
      exact (sk_skip14_fields addr g 0 inp outp nxt start skip ni no how eof past rst ao Hfields).
    - apply sk_past_er. apply sk_skip14_er. exact Her. }
  assert (Hbs1 : u8arr asegs m1 Bf bs0).
  { apply (gA_u8arr_agree m m1 _ _ Hbs). intros x Hx. apply MU1. cbn [outside]. split; [| exact I].
    rewrite Hlb in Hx. clear - DA Hx. lia. }
  assert (Hused1 : gz_used (set_past 1 (set_skip14 0 g)) <= gz_used g0).
  { rewrite (gz_used_ok _ Hok1). rewrite (gz_used_ok g Hgok) in Hused.
    cbn [set_past set_skip14 set_skip set_seek g_x x_pos g_skip]. clear - Hused Ok16. lia. }
  exact (gA_m0 crs lvs Σ' PM' mo' st m1 (set_past 1 (set_skip14 0 g)) bs0 xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5
           x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 j0 j8 j16 j24 j32 j40 F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Hused1 Hfrom Hbs1
           Hlb Hfc).
Qed.

(** The skip loop's head (L) with nothing pending at the end of the input (x.have = 0, eof set; avail_in is 0 by
    [gz_er]), any fuel: skip := 0, past := 1 and M0; inside a gzip member with no error yet,
    gz_error(state, Z_BUF_ERROR, "unexpected end of file") first, by its contract (PGzungetcOkA's [uA_loop_eof],
    here). *)
Lemma gA_loop_eof : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (bs0 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets ->
  (lvs + lv_of FGz_error + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frL A Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 w8 w16 w24 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> gz_used g <= gz_used g0 -> gA_from g ->
  u8arr asegs m Bf bs0 -> Z.of_nat (length bs0) = len0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st (fun r s' cf' => implMA (gs_ks gops gfuel len0 r) s' gA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m bs0 j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hused Hfrom Hbs Hlb Hfc.
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frL in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (gA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA' & HA63).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  assert (Heofr : - 2 ^ 31 <= g_eof g < 2 ^ 31) by (clear - Heof1; lia).
  assert (Hhowr : - 2 ^ 31 <= g_how g < 2 ^ 31) by (clear - Ehow; unfold LOOK, GZIP in Ehow; lia).
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGzgets) by (clear - Hbc Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat) by (clear - Hbl; lia).
  rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  (* no gz_error to raise: skip := 0, past := 1, M0 *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st
                 (fun g' s' c' => implMA (gs_ks gops gfuel len0 (set_past 1 (set_skip14 0 g'), 0)) s' gA_Q c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (ggA_wl_eof_go RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact He
              | exact Hne | exact MI | exact Heofr | exact Hhowr | exact Ok18i | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
    destruct HK as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x5' & x6' & x7' &
                    x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR1 &
                    ST1 & (GH1 & _) & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta.
    exact (gA_past_m0 crs lvs Σ' PM' mo' g st m m1 bs0 nxt inp outp start skip ni no ti to (g_how g) (g_eof g) past rst
             ao pad0 pad1 p1 p2 xra' t0' t1' t2' x0' x1' a0' a1' a2' a3' a4' a5' a6' a7' x5' x6' x7' x8' x9' x10' x11' t3'
             t4' t5' t6' k0 k8 k16 k24 k32 k40 F fc c1 Hbcf Hblf Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1
             WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 Hused Hfrom Hbs Hlb Hfc). }
  eapply skA_eof; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                            | exact Eain].
  cbv beta.
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to PAST *)
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0).
  { destruct Ehow as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehg in E. unfold GZIP, LOOK in E. clear - E. lia. }
  destruct (F1 Hs) as (pi & Epi & Einp).
  destruct (F2 (conj Hs (or_introl Hm))) as (po' & Epo' & Eoutp).
  destruct (Hz1 Hs) as (iz & Ezi).
  pose proof Hmem as (_ & Hou & _ & Hpath & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hs) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hs Hdisj) as HOdisj.
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R1.
    cbn [fst snd] in R1. unfold zlen in R1. clear - R1. lia. }
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz) as Hib. clear - Hib. lia. }
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
    by (intros N; exfalso; exact (N Eain)).
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (ggA_wl_eof_err RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
            | exact ART' | exact INA | exact FR | exact GH | exact Hzs0 | exact He | exact MI | exact Heofr | lia
            | exact 0]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GGA_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  assert (Hhead : rw_cells asegs m A
                    (head_cells addr g nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1)).
  { destruct Hgf as [[_ Hrel] _].
    destruct Hrel as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & how' & eof' & past' & rst' & ao' &
                      pad0' & pad1' & p1' & p2' & Hhead' & _).
    unfold head_cells. apply PGzlookA.glk_hd_toA; [exact Hm| exact L16|].
    rewrite Hm. unfold RLook.glk_hd. unfold gunA_hd in GH.
    rewrite <- Ehg, <- Ee0, <- Eh0 in GH. exact GH. }
  eapply implMA_mono.
  { eapply EC.
    - assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                       + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
        by (rewrite <- (Permutation_length HOperm); exact Hbd).
      exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
               (conj Hcl1 (conj Hcf LB1))))).
    - cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (gA_emsg_cstr m MI)|]. split; [exact gA_emsg_ro|].
      split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
      split; [unfold GGA_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GGA_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact gA_elit|].
      intros _. exists (gz_bytes [0]). split; [exact gA_emsg_slack|].
      split; vm_compute; intros Hc0'; discriminate Hc0'.
    - constructor.
    - rewrite gA_sp'. pose proof Hstk as (_ & _ & Hs4). lia.
    - rewrite gA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite gA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite gA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA2. }
  intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite gA_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GGA_PAST; lia).
  cbv beta.
  destruct Herr' as (h & e' & mg & -> & He' & Hh').
  change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
  assert (Eh : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Eh0]).
  (* what gz_error kept *)
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
    by (left; reflexivity).
  assert (KPe : keeps asegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
    reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr asegs m2 outp (gz_bytes (b_data (g_out g)))).
  { specialize (Hou (conj Hs (or_introl Hm))).
    apply (GzCall.u8arr_agree asegs m m2 _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells asegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply PGzavailA.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -176)) tp lo).
  { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                     + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
      by (rewrite <- (Permutation_length P2); exact Hbd2).
    exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
             (conj Hcl2 (conj Hcf2 LB2))))). }
  pose proof (Lmono c st st2 m m2 sp (wz (usp + -176)) [] [] Hfr2 ltac:(rewrite gA_sp'; lia) (fun x H => H)) as Fr0.
  assert (FR2 : rw_cells asegs m2 (usp + -176)
                  (ggA_frL A Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 w8 w16 w24 len0)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -176)) [] yq Hfr2); [rewrite gA_sp'; lia| exact I]. }
  assert (Hrel2 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                    (PDecomp.pd_ge g h e' mg)).
  { refine (PGzdecompA.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
              inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj
              Hrng ZP2 Hm Hs Hsrc KPe U2 _ _).
    - rewrite <- Hfile. exact GH2.
    - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
  assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [| split; [exact HA'| exact HA63]].
    apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
    destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her2 : gz_er (Some (PDecomp.pd_ge g h e' mg))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehg) Hh' Hmo' Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  assert (KB : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m2 x = m x)
    by (intros x Hx; exact (Lck c st st2 m m2 sp _ Bf len0 x Fr0 Hcl Hx ltac:(first [exact I| exact (gA_buf_errno _ Hx)]))).
  assert (Hbs2 : u8arr asegs m2 Bf bs0).
  { apply (gA_u8arr_agree m m2 _ _ Hbs). intros x Hx. apply KB. rewrite Hlb in Hx. exact Hx. }
  assert (Hclb : client c st2 sp Bf len0) by exact (Lcf c st st2 m m2 sp _ Bf len0 Fr0 Hcl).
  assert (Hfr02 : frame c sE st2 mE m2 sp XB)
    by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -176)) _ XB Hfr2
                                              ltac:(rewrite gA_sp'; lia)
                                              ltac:(first [exact (fun x _ => I)| exact (fun x H => proj2 H)]))).
  assert (Hinv2 : gA_inv (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g h e' mg)).
  { refine (conj Henv3 (conj Hfr02 (conj Hgf2 (conj Her2 (conj Hm (conj Hrok2 (conj Hclb
              (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK
               (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK2))). }
  subst h.
  destruct (gA_rel st2 m2 (PDecomp.pd_ge g 0 e' mg) Hgf2 Hm) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 &
    ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & Hzsb & Hfieldsb & Hmemb &
    Hzb & Hdisjb & Hrngb & Hfileb & Hgokb & L16b & _ & _ & _ & _).
  change (x_have (g_x (PDecomp.pd_ge g 0 e' mg))) with 0 in GHb.
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold ggA_frL in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -176 + Z.of_nat 176) with usp in STKf2 by lia.
  pose proof Henv3 as (_ & _ & Hlive3 & _).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { rewrite Hfile. inversion Hlive3 as [|? ? H _]. exact H. }
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW').
  (* PAST: skip := 0, past := 1, M0 *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
            (asta_pin RT Σ2 _ _ cf2 HC')).
  { intros ms <-. eapply (ggA_wpast RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
            | exact ART2 | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia | exact 0]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HK & HA3). clear HA3x.
  destruct HK as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a2' & a3'' & a4'' & a5'' & a6'' & a7'' & x5' & x6' &
                  x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR3 &
                  ST3 & GH3 & MU3 & WM3 & MI3).
  assert (Hbc2 : crs + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets) by exact Hbc.
  exact (gA_past_m0 (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2)
           (PDecomp.pd_ge g 0 e' mg) st2 m2 m3 bs0 nxt2 inp2 outp2 start2 skip2 ni2 no2 ti2 to2 how2 eof2 past2 rst2 ao2
           pad02 pad12 p12 p22 xra' t0' t1' t2' x0' x1' a0' a1' a2' a3'' a4'' a5'' a6'' a7'' x5' x6' x7' x8' x9' x10' x11'
           t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 FF2 fcc2 c3 Hbc2 Hbl Hinv2 STKf2 Hzsb Hfieldsb Hmemb Hzb Hdisjb Hrngb
           Hfileb L16b MU3 WM3 MI3 GH3 FR3 mat_stable_true fdfs_only_true HA3 eq_refl Hused Hfrom Hbs2 Hlb Hfc2).
Qed.

(** The skip loop's head (L) with nothing in out and a skip pending, any fuel: at the end of the input
    [gA_loop_eof]; else gz_fetch by its contract, which (on the handle's empty file) leaves out empty: -1 is NULL,
    0 is L again at the end of the input (PGzungetcOkA's [uA_loop0], here). *)
Lemma gA_loop0 : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (bs0 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frL A Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 w8 w16 w24 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_skip g <> 0 -> gz_used g <= gz_used g0 -> gA_from g ->
  u8arr asegs m Bf bs0 -> Z.of_nat (length bs0) = len0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st (fun r s' cf' => implMA (gs_ks gops gfuel len0 r) s' gA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m bs0 j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hbc Hbl Hinv FR HM' HFD HA Eh0 Hsk Hused Hfrom Hbs Hlb Hfc.
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { assert (Hbce : crs + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets) by (clear - Hbc Hc0; lia).
       assert (Hble : (lvs + lv_of FGz_error + lv_of FGz_fetch <= lv_of FGzgets)%nat) by (clear - Hbl; lia).
       exact (gA_loop_eof n crs lvs Σ' PM' mo' g st m bs0 j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc cf Hbce Hble Hinv FR HM' HFD HA Eh0 He Hused Hfrom Hbs Hlb Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (gA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & _ & _ & Ehw & Eef & _ & _).
  subst how eof.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGzgets) by (clear - Hbc Hc0 Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat) by (clear - Hbl; lia).
  rewrite Eh0, He0 in GH.
  eapply skA_fetch; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0
                              | (left; exact He0)].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (ggA_wl_tofetch RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
            | exact ART' | exact INA | exact GH | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & ->) & HA1).
  clear HA1x.
  eapply (gA_fcall crs lvs Σ' PM' mo' st m g (wz GGA_RF1) t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz ((A + 88) ≫ 3 + SHB))
            a1' a2' a3' a4' a5' a6' a7' (wz A) (wz (A + 8)) (wz (A + 16)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112))
            (wz (A + 88)) (wz (A + 144)) (wz (A ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB))
            t3 t4 t5 t6 F fc c1 _ Hbcf Hblf Hinv HM' HFD Eh0 Hfc HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite gA_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GGA_RF1; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof (Lmono c st st2 m m2 sp (wz (usp + -176)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite gA_sp'; lia) (fun x H => H)) as Fr0.
  assert (FR2 : rw_cells asegs m2 (usp + -176)
                  (ggA_frL A Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 w8 w16 w24 len0)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -176)) ERRNO_IV yq Hfr2); [rewrite gA_sp'; lia| apply gA_out_errno; lia]. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold ggA_frL in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -176 + Z.of_nat 176) with usp in STKf2 by lia.
  assert (KB : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m2 x = m x)
    by (intros x Hx; exact (Lck c st st2 m m2 sp _ Bf len0 x Fr0 Hcl Hx ltac:(first [exact I| exact (gA_buf_errno _ Hx)]))).
  assert (Hbs2 : u8arr asegs m2 Bf bs0).
  { apply (gA_u8arr_agree m m2 _ _ Hbs). intros x Hx. apply KB. rewrite Hlb in Hx. exact Hx. }
  assert (Hcl2 : client c st2 sp Bf len0) by exact (Lcf c st st2 m m2 sp _ Bf len0 Fr0 Hcl).
  assert (Hfr02 : frame c sE st2 mE m2 sp XB)
    by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -176)) _ XB Hfr2
                                              ltac:(rewrite gA_sp'; lia)
                                              ltac:(first [exact (fun x _ => I)| exact (fun x H => proj2 H)]))).
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hused1 : gz_used g1 <= gz_used g0) by (rewrite (same_pos_used g g1 Hpos1); exact Hused).
  assert (Hfrom1 : gA_from g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  assert (Eh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  assert (Hinv2 : gA_inv (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj Hcl2 (conj ART2
             (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
  destruct (gA_rel st2 m2 g1 Hgf2 Hm1) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
    past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & _ & _ & _ & _ & _ & Hfileb & Hgokb & _ & _ & _ & _ & Eskb).
  subst skip2.
  rewrite Eh1 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof Hgokb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hskr & _).
  assert (Hskr1 : 0 < g_skip g1 < 2 ^ 63) by (clear - Hskr P3 Hsk; lia).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: L again, now at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity.
    replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; exact Hsk).
    cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    assert (Hbc2 : crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets) by exact Hbc.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (ggA_wf1_more RT AF) with (Bf := Bf) (P := fun m' => m' = m2);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | reflexivity | exact MI2 | exact Hskr1
              | (intros [N _]; discriminate N) | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HL & HA3). clear HA3x.
    destruct HL as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & t33 & t43 & t53 & t63 & m3 &
                    j3 & w83 & w163 & w243 & -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (gA_loop_eof n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             bs0 j3 w83 w163 w243 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 FF2 fc2 c3
             Hbc2 Hbl Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Eh1 Heof1 Hused1 Hfrom1 Hbs2 Hlb Hfc2).
  - (* -1 with nothing pending: NULL *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Eh1; reflexivity).
    cbv iota.
    change (gs_ks gops gfuel len0 (g1, -1)) with (gret gops (Some g1, @None (list Z))).
    rewrite gret_mret.
    assert (Hcx : crs + cr_of FGz_fetch <= cr_of FGzgets) by exact Hbcf.
    assert (Hux : gz_used g1 <= gz_used g0 + len0) by (clear - Hused1 Hlen0; lia).
    eapply (gA_exit_null (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1
              FF2 fc2 _ cf2 Hcx Hblf (gA_inv_0 _ _ _ _ _ _ Hinv2) STKf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HC')).
    + intros ms <-. eapply (ggA_wf1_fail RT AF) with (Bf := Bf);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia | exact 0].
    + exact Hux.
    + exact Hfrom1.
    + exists bs0. split; [exact Hlb| exact Hbs2].
    + exact Hfc2.
Qed.

(** gz_skip's loop from L with a skip pending, any fuel: bytes in out are skipped (then M0, or L again with
    nothing in out: [gA_loop0]); nothing in out: [gA_loop0] (PGzungetcOkA's [uA_loop], here). *)
Lemma gA_loop : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (bs0 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_fetch <= lv_of FGzgets)%nat ->
  gA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -176) (ggA_frL A Bf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 w8 w16 w24 len0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs))) cf ->
  g_skip g <> 0 -> gz_used g <= gz_used g0 -> gA_from g ->
  u8arr asegs m Bf bs0 -> Z.of_nat (length bs0) = len0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st (fun r s' cf' => implMA (gs_ks gops gfuel len0 r) s' gA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m bs0 j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hbc Hbl Hinv FR HM' HFD HA Hsk Hused Hfrom Hbs Hlb Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  { exact (gA_loop0 n crs lvs Σ' PM' mo' g st m bs0 j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
             cf Hbc Hbl Hinv FR HM' HFD HA Eh0 Hsk Hused Hfrom Hbs Hlb Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite gA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold ggA_frL in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -176 + Z.of_nat 176) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (gA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof skip.
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (gA_buf_apart crs lvs Σ' st m g Hinv) as DA.
  assert (Hh0 : 0 <= x_have (g_x g)) by (clear - Ok1; lia).
  assert (Hs0 : 0 <= g_skip g) by (clear - Ok16; lia).
  assert (Hh31 : x_have (g_x g) < 2 ^ 31) by (clear - Ok1; lia).
  assert (Hs63 : g_skip g < 2 ^ 63) by (clear - Ok16; lia).
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGzgets) by (clear - Hbc Hc0 Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGzgets)%nat) by (clear - Hbl; lia).
  destruct (sk_k_range g Nh0 Hsk Hh0 Hs0) as [Hk1 Hk2].
  pose proof (gz_used_ok g Hgok) as Eu.
  assert (Hpk : x_pos (g_x g) + sk_k g <= POS_MAX) by (clear - Hk2 Eu Hused HU Hlen0; lia).
  assert (Hok' : gz_ok (gz_skip_have g))
    by (apply sk_have_ok; [exact Hgok| exact Her| exact Hm| exact Nh0| exact Hsk| exact Hpk]).
  assert (Her' : gz_er (Some (gz_skip_have g)))
    by (apply sk_have_er; [exact Her| exact Hm| exact Nh0| exact Hsk| exact Hh0| exact Hs0]).
  assert (Hf' : gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no (g_how g)
                  (g_eof g) past rst ao)
    by exact (sk_have_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) past rst ao Hfields Hm Nh0
                Hsk Hh0 Hs0).
  assert (Hfrom' : gA_from (gz_skip_have g)).
  { split; [exact (proj1 Hfrom)|]. change (x_pos (g_x g0) <= x_pos (g_x g) + sk_k g). pose proof (proj2 Hfrom) as Hp.
    clear - Hp Hk1. lia. }
  assert (Hused' : gz_used (gz_skip_have g) <= gz_used g0)
    by (rewrite (sk_have_used g Hgok Nh0 Hsk); exact Hused).
  (* the invariant for gz_skip_have's handle, from the head the walks leave after a step over [k] bytes *)
  assert (HMV : forall (m1 : mem) k hv' sk', sk_k g = k -> x_have (g_x g) - k = hv' -> g_skip g - k = sk' ->
            munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
            rw_cells asegs m1 A
              (gunA_hd hv' (nxt + k) (x_pos (g_x g) + k) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
                 inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start (g_eof g) past (g_level g) (g_strategy g)
                 rst sk' (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            gA_inv crs lvs Σ' st m1 (gz_skip_have g)).
  { intros m1 k hv' sk' Ek Ehv Esk' MU1 WM1 MI1 GH1. subst k hv' sk'.
    eapply (gA_head_move crs lvs Σ' st m m1 g (gz_skip_have g) nxt (nxt + sk_k g) inp outp start (g_skip g)
              (g_skip g - sk_k g) ni no ti to (g_how g) (g_eof g) past past rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields
              Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [exact GH1| exact Hf'| reflexivity ..| exact Hok'| exact Her']. }
  assert (HBS : forall m1 : mem, munch [(A, A + 136)] m m1 -> u8arr asegs m1 Bf bs0).
  { intros m1 MU1. apply (gA_u8arr_agree m m1 _ _ Hbs). intros x Hx. apply MU1. cbn [outside]. split; [| exact I].
    rewrite Hlb in Hx. clear - DA Hx. lia. }
  eapply skA_have; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Nh0].
  - (* nothing left to skip: M0 *)
    intros E0. change (g_skip g - sk_k g = 0) in E0. cbv beta.
    destruct (Z_lt_le_dec (g_skip g) (x_have (g_x g))) as [Hlt|Hge].
    + assert (Hr1 : 0 < g_skip g < x_have (g_x g)) by (clear - Hlt Hs0 Hsk; lia).
      assert (Ek : sk_k g = g_skip g) by (clear - E0; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (ggA_wl_part RT AF) with (Bf := Bf);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
                | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
                | exact Hh31 | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
      destruct HK as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x5' & x6' & x7' &
                      x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR1 &
                      ST1 & GH1 & MU1 & WM1 & MI1).
      pose proof (HMV m1 (g_skip g) (x_have (g_x g) - g_skip g) 0 Ek eq_refl (Z.sub_diag _) MU1 WM1 MI1 GH1) as Hinv1.
      exact (gA_m0 crs lvs Σ' PM' mo' st m1 (gz_skip_have g) bs0 xra' t0' t1' t2' x0' x1' a0' a1' a2' a3' a4' a5' a6' a7'
               x5' x6' x7' x8' x9' x10' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 F fc c1 Hbcf Hblf Hinv1 FR1 HM' HFD HA1
               Hused' Hfrom' (HBS m1 MU1) Hlb Hfc).
    + assert (Eeq : g_skip g = x_have (g_x g)) by (clear - E0 Hge Hk1; lia).
      assert (Hr1 : 0 < x_have (g_x g) < 2 ^ 31) by (clear - Hh0 Nh0 Hh31; lia).
      assert (Ek : sk_k g = x_have (g_x g)) by (clear - E0 Eeq; lia).
      rewrite Eeq in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (ggA_wl_done RT AF) with (Bf := Bf);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
                | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
                | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
      destruct HK as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x5' & x6' & x7' &
                      x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR1 &
                      ST1 & GH1 & MU1 & WM1 & MI1).
      assert (Esk0 : g_skip g - x_have (g_x g) = 0) by (clear - Eeq; lia).
      pose proof (HMV m1 (x_have (g_x g)) 0 0 Ek (Z.sub_diag _) Esk0 MU1 WM1 MI1 GH1) as Hinv1.
      exact (gA_m0 crs lvs Σ' PM' mo' st m1 (gz_skip_have g) bs0 xra' t0' t1' t2' x0' x1' a0' a1' a2' a3' a4' a5' a6' a7'
               x5' x6' x7' x8' x9' x10' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 F fc c1 Hbcf Hblf Hinv1 FR1 HM' HFD HA1
               Hused' Hfrom' (HBS m1 MU1) Hlb Hfc).
  - (* some left: all of out skipped, L again with nothing in out *)
    intros N0. change (g_skip g - sk_k g <> 0) in N0.
    assert (Ek : sk_k g = x_have (g_x g)).
    { unfold sk_k in *. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    assert (Hr1 : 0 < x_have (g_x g) < g_skip g) by (clear - N0 Ek Hk1 Hk2; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (ggA_wl_more RT AF) with (Bf := Bf);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
              | exact Hh31 | exact Hs63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    j0' & w8' & w16' & w24' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    pose proof (HMV m1 (x_have (g_x g)) 0 (g_skip g - x_have (g_x g)) Ek (Z.sub_diag _) eq_refl MU1 WM1 MI1 GH1) as Hinv1.
    assert (Eh1 : x_have (g_x (gz_skip_have g)) = 0)
      by (change (x_have (g_x g) - sk_k g = 0); clear - Ek; lia).
    exact (gA_loop0 n crs lvs Σ' PM' mo' (gz_skip_have g) st m1 bs0 j0' w8' w16' w24' xra' t0' t1' t2' a0' a1' a2' a3' a4'
             a5' a6' a7' t3' t4' t5' t6' F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Eh1 N0 Hused' Hfrom' (HBS m1 MU1) Hlb
             Hfc).
Qed.

(** At the entry, after writes inside gzgets' own frame only: the invariant, nothing spent (PGzungetcOkA's
    [uA_entry_inv], with the caller's buffer its own). *)
Lemma gA_entry_inv : forall m1, munch [(usp - 176, usp)] mE m1 -> wmono asegs mE m1 -> mem_inv asegs m1 ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  gA_inv 0 0 Σ sE m1 g0.
Proof.
  intros m1 MU WM MI1 Hgf Her Hrok.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hbelow.
  assert (Henv1 : env c sE m1 (owned (Some g0)) (wz (usp + -176)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -176)) tp lo HenvE0); [rewrite gA_sp'; lia| | exact WM| exact MI1].
    eapply munch_weaken; [| exact MU]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (Lloc c sE mE m1 sp [] (usp - 176) MU WM ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps asegs _ _ mE m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hbelow).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 Hgf
                (proj1 (pf_api_read g0 Her Hm0 g0 eq_refl)) KEEP) as Hgf1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  refine (conj _ (conj (Lmono c sE sE mE m1 sp sp [] XB Fr1 ltac:(lia) (fun x _ => I))
            (conj Hgf1 (conj Her (conj Hm0 (conj Hrok (conj HclE (conj ART1 (conj eq_refl (conj eq_refl (conj eq_refl
            (conj _ (conj _ (live_keep_refl _ _ _)))))))))))))).
  - split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
  - lia.
  - lia.
Qed.

(** From gzgets' entry, a read handle that goes on (no stall: [gz_er]), len >= 1: no skip pending, the copy
    loop's set-up ([gA_m0]); a skip pending, gz_skip's loop ([gA_loop]). *)
Lemma gA_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config) (bs : list byte),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> not_reading g0 = false ->
  Z.of_nat (length bs) = len0 -> u8arr asegs mE Bf bs ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                              s9 s10 s11 t3 t4 t5 t6 F fc GGA mE)) cf ->
  implMA (gbind gops (read_unstall gops g0)
            (fun g' => gbind gops (gz_skip_pending gops gfuel g') (gs_ks gops gfuel len0))) sE gA_Q cf.
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf bs Hfd Hms Hfc Hgf Her Hrok Enr Hbl Hbu HA.
  pose proof gA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HcallE as (ST0 & _).
  pose proof Hlaws as (Lmi & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  destruct (gA_rel sE mE g0 Hgf Hm0) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst &
    ao & pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hgok & _ & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  pose proof Hgok as (Ok1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _).
  unfold in_int in Ok18.
  destruct (Her g0 eq_refl Hm0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eag).
  destruct (sk_reading_er g0 Her Enr) as [_ Herr0].
  assert (Herr1 : g_err g0 = -5 \/ g_err g0 = 0 \/ x_have (g_x g0) <> 0)
    by (destruct Herr0 as [E|[E|E]]; [right; left; exact E| left; exact E| right; right; exact E]).
  assert (Hh31 : - 2 ^ 31 <= x_have (g_x g0) < 2 ^ 31) by (clear - Ok1; lia).
  assert (INA : In (A, 248) (rt_live RT Σ)).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (af_client_consts RT AF Σ mE HartE) as CC.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE (proj2 HbsE)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  assert (HBfh : Bf < 2 ^ 47) by (clear - HBtop Hlen0; lia).
  assert (BFD : Bf + len0 <= usp - 176 \/ usp <= Bf).
  { destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2)|Hs].
    - pose proof (af_live_range RT AF Σ mE p k HartE (Hcl _ Hin)) as (_ & H3 & _). left. first [lia | ul].
    - right. lia. }
  assert (Hb0c : 0 + cr_of FGz_fetch <= cr_of FGzgets) by (clear - Hc0 Hc1 Hc2; lia).
  assert (Hb0l : (0 + lv_of FGz_fetch <= lv_of FGzgets)%nat) by (clear - Hl2; lia).
  assert (HbLc : 0 + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_fetch <= cr_of FGzgets) by (clear - Hc2; lia).
  assert (HbLl : (0 + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_fetch <= lv_of FGzgets)%nat) by (clear - Hl2; lia).
  rewrite Eag in GH.
  rewrite (gs_unstall0 gops g0 Eag).
  eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  eapply sk_gret; try exact gret_mret. cbv beta.
  eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  destruct (Z.eq_dec (g_skip g0) 0) as [Es0|Es].
  - (* no skip pending: the copy loop's set-up *)
    eapply skA_pending0; try first [exact gret_mret | exact Es0]. cbv beta.
    rewrite Es0 in GH.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (ggA_wnoskip RT AF) with (Bf := Bf);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact HBfh | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI
              | exact Herr1 | exact Hlen0 | exact Ok18 | exact Hh31 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
    destruct HK as (xra' & t0' & t1' & t2' & x0' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x5' & x6' & x7' &
                    x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & -> & FR1 &
                    ST1 & _ & MU1 & WM1 & MI1).
    pose proof (gA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    assert (Hbs1 : u8arr asegs m1 Bf bs).
    { eapply u8arr_transport; [exact Hbu| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
      rewrite Hbl. clear - BFD. lia. }
    exact (gA_m0 0 0%nat Σ PMc mo0 sE m1 g0 bs xra' t0' t1' t2' x0' x1' a0' a1' a2' a3' a4' a5' a6' a7' x5' x6' x7' x8'
             x9' x10' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 F fc c1 Hb0c Hb0l Hinv1 FR1 Hms Hfd HA1 (Z.le_refl _)
             (conj eq_refl (Z.le_refl _)) Hbs1 Hbl Hfc).
  - (* a skip pending: gz_skip's loop *)
    eapply skA_pending; try first [exact gret_mret | exact gbind_mbind | exact Es].
    assert (Hsk63 : 0 < g_skip g0 < 2 ^ 63) by (clear - Ok16 Es; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (ggA_wskip RT AF) with (Bf := Bf);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HBf
              | exact HBfh | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI
              | exact Herr1 | exact Hlen0 | exact Ok18 | exact Hh31 | exact Hsk63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    j0' & w8' & w16' & w24' & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (gA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    assert (Hbs1 : u8arr asegs m1 Bf bs).
    { eapply u8arr_transport; [exact Hbu| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
      rewrite Hbl. clear - BFD. lia. }
    exact (gA_loop gfuel 0 0%nat Σ PMc mo0 g0 sE m1 bs j0' w8' w16' w24' xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
             t3' t4' t5' t6' F fc c1 HbLc HbLl Hinv1 FR1 Hms Hfd HA1 Es (Z.le_refl _) (conj eq_refl (Z.le_refl _)) Hbs1
             Hbl Hfc).
Qed.


End Paths.

(** gzgets(file, buf, len) on gzio's ASan image (zlib 1.4). *)
Theorem gzgets_okA :
  gzgets_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzgets_stmtA, gz_contract_A, call_contract_A. intros f file Bf len Hlen Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Ha1 & Ha2 & Hbuf & Hrok & Hhome & _). subst a0 a1 a2. rewrite ?gzw_wz in HA.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  (* 1.4: errno's cell at any env at tp (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hstk as (Hstk1 & _).
  pose proof Hres as (_ & _ & Hc0 & Hc1 & Hc2 & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO176 : lo <= usp - 176) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  unfold in_int in Hlen.
  destruct Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbu).
  (* the frame push's writes: the runtime, the env, the owned blocks and the caller's buffer after them *)
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (ENV : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
                  env c s m' (owned f) sp tp lo /\ frame c s s m m' sp []).
  { intros m' MU' WM' MI'. apply (Lown c s m m' (owned f) sp tp lo Henv0); [| exact WM'| exact MI'].
    eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  assert (KEEP : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> keeps asegs (fp_of addr (owned f)) m m').
  { intros m' MU' WM'. apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (BFD : 0 < Z.max len 0 -> Bf + Z.max len 0 <= usp - 176 \/ usp <= Bf).
  { intros Hp. destruct (Hhome Hp) as [(p & k & Hin & H1 & H2)|Hs].
    - pose proof (af_live_range RT AF Σ m p k HART (Hcl1 _ Hin)) as (_ & H3 & _). left. first [lia | ul].
    - right. lia. }
  assert (HRA : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' ->
                  GzReadContracts.rd_arr asegs m' Bf (Z.max len 0)).
  { intros m' MU' WM'. exists bs. split; [exact Hbl|].
    destruct (Z_lt_le_dec 0 (Z.max len 0)) as [Hp|Hp].
    - eapply u8arr_transport; [exact Hbu| exact MU'| exact WM'|]. cbn [disjoint_from]. split; [| exact I].
      rewrite Hbl. exact (BFD Hp).
    - apply (gA_u8arr_len0 m m' Bf bs Hbu). lia. }
  (* a return of NULL from the entry: the frame pushed and popped, the handle as it was *)
  match goal with |- implMA _ _ ?Q _ => match type of HAp with ASTA _ _ _ ?Pm _ =>
    assert (EARLY : (forall ms, Pm ms -> evt asegs (ggA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc 0
                                                  [(usp - 176, usp)] (fun _ => True) m) ms) ->
                    implMA (mret (f, @None (list Z))) s Q cf) end end.
  { intros Hw.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp); [exact Hw|].
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    destruct (ENV m' MU' WM' MI') as [Henv' Hfr'].
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf|
        exact Hbd]]]]]|].
      split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|]. split; [apply keeps_nil|].
      cbn [fst snd].
      split; [destruct f as [g|];
              [destruct (Hapi g eq_refl) as (Hsrc & _ & _);
               exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf Hsrc
                        (KEEP m' MU' WM'))
              | exact I]|].
      split; [exact (gz_step_same f (Z.max len 0) ltac:(lia))|]. split; [exact Hapi|]. split; [exact Hrok|].
      split; [reflexivity| split; [exact (HRA m' MU' WM')| split; [exact (pot_keep_refl _)| exact (ECA _ _ _ _ _ _ Henv')]]].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    change (gzgets gops gfuel None len) with (gret gops (@None G, @None (list Z))). rewrite gret_mret.
    apply EARLY. intros ms <-.
    first [eapply (ggA_wnull RT AF) with (A := 8) | eapply (ggA_wnull RT AF) | eapply ggA_wnull with (A := 8)
          | eapply ggA_wnull];
      first [exact ST0 | exact MI | exact LO176 | exact USPH | exact LOS | exact HBf0 | reflexivity | lia | ul]. }
  (* a handle: its head cells, its block live, 8-aligned and below the stack *)
  pose proof Hf as Hf'. destruct Hf' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof Hgok as (_ & _ & _ & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  unfold in_int in Ok4, Ok18.
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (af_client_consts RT AF Σ m HART) as CC.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by ul.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (gA_hd_any g m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead) as (jk & GHj).
  rewrite gs_unfold.
  destruct (Z.ltb_spec len 1) as [Hl1|Hl1]; cbv iota.
  - (* len < 1: NULL *)
    rewrite gret_mret. apply EARLY. intros ms <-.
    assert (Hlr : - 2 ^ 31 <= len <= 0) by (clear - Hlen Hl1; lia).
    assert (HB63 : Bf < 2 ^ 63) by (clear - HBf63; lia).
    first [eapply (ggA_wlen RT AF) with (lo := lo) | eapply ggA_wlen with (lo := lo)];
      first [exact ST0 | exact MI | exact LO176 | exact USPH | exact LOS | exact HBf0 | exact HAp0 | exact HA8
            | exact HAh | exact HAlo' | exact Hlr | exact HB63 | lia | ul].
  - assert (Hlr : 1 <= len < 2 ^ 31) by (clear - Hlen Hl1; lia).
    assert (HBfh : Bf < 2 ^ 47).
    { assert (HBsE0 : acc asegs m Bf (Z.max len 0) /\ rng_class RT Σ Bf (Z.max len 0))
        by (inversion HBs as [|? ? HBs1 _]; apply HBs1; lia).
      pose proof (rng_top RT AF Σ m Bf (Z.max len 0) HART (proj2 HBsE0)) as (_ & HBtop). unfold USTACK_TOP in HBtop.
      lia. }
    destruct (not_reading g) eqn:Enr; cbv iota.
    + (* not a read handle, or a fatal error: NULL *)
      rewrite gret_mret. apply EARLY. intros ms <-.
      destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
      * destruct (sk_not_reading g Enr) as [Hc|(E1 & E2 & E3 & E4)]; [contradiction|].
        rewrite Hm, E3, E4 in GHj.
        eapply (ggA_wbad RT AF) with (lo := lo) (Bf := Bf);
          first [exact HAp0 | exact HA8 | exact HAh | exact HAlo' | exact USPH | exact LOS | exact LO176 | exact HART
                | exact LOW | exact INA | exact ST0 | exact CC | exact GHj | exact MI | exact HBf0 | exact HBfh
                | exact Hlr | exact E1 | exact E2 | exact Ok18 | lia | ul].
      * eapply (ggA_wnotread RT AF) with (lo := lo) (Bf := Bf);
          first [exact HAp0 | exact HA8 | exact HAh | exact HAlo' | exact USPH | exact LOS | exact LO176 | exact HART
                | exact LOW | exact INA | exact ST0 | exact CC | exact GHj | exact MI | exact HBf0 | exact HBfh
                | exact Hlr | exact Ok4 | exact Hm | lia | ul].
    + (* a read handle that goes on *)
      destruct (sk_reading g Enr) as [Hm _].
      replace (Z.max len 0) with len in * by lia.
      assert (HU : gz_used g + len <= POS_MAX) by (pose proof (Hroom g eq_refl) as R; unfold gz_used; lia).
      assert (HBsE : acc asegs m Bf len /\ rng_class RT Σ Bf len) by (inversion HBs as [|? ? HBs1 _]; apply HBs1; lia).
      eapply (gA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Bf len Σ) with (bs := bs);
        first [exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
              | exact HU | exact Hm | exact HAp0 | exact HA8 | exact HAlo | exact HBf0 | exact HBf63 | exact Hlr
              | exact Hcl | exact Hhome | exact HBsE | exact Hfd | exact Hms | exact Hfc | exact Hf | exact Her
              | exact Hrok | exact Enr | exact Hbl | exact Hbu | exact HA | lia].
Qed.

End Main.

