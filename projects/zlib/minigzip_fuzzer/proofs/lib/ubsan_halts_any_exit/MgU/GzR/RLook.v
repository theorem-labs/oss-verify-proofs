(** * MgU.GzR.RLook — gz_look (zlib 1.4 gzread.c l.93-177) on minigzip_fuzzer's UBSan image MU: the machine segments
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    of the empty-file paths (      , 2026-11-12: made from the plain 1.4 GzR/RLook (1.4 re-cut by        ,
    2026-11-07) with MU's pcs and UBSan's checks; on these paths only the entry's `andi a0,a0,7; bnez` (the state
    8-aligned, [HAal]) runs, and the direct / junk test is laid out in another order)

    gz_look at 0x20c5c.  The segments run between its calls (malloc, malloc, inflateInit2_, gz_avail, inflateReset,
    free, free, gz_error); each one starts at the entry, at a return address or at the direct / junk test
    ([PC_GLK_TST], which the entry with size <> 0 and inflateInit2's Z_OK return both reach), and stops at the next
    call's entry, at the test or at gz_look's return:
    - [glk_to_malloc_in]: entry, size = 0: malloc(want);
    - [glk_after_malloc_in]: in = the result; malloc(want << 1);
    - [glk_after_malloc_out]: out = the result, both non-NULL: next_in = NULL, avail_in = 0, zalloc / zfree /
      opaque = NULL, size = want; inflateInit2_(&strm, 31, "1.4", 112);
    - [glk_after_init_ok]: inflateInit2 returned Z_OK: to the test;
    - [glk_nz_to_tst]: entry, size <> 0: to the test;
    - [glk_tst_avail]: direct <> -1 and junk <> 0 (auto-detect at the start): gz_avail(state);
    - [glk_tst_reset]: direct = -1 and junk <> 0 (a 'G' handle's first look): inflateReset(&strm);
    - [glk_tst_avail2]: junk = 0 and avail_in = 0 (waiting for a later member): gz_avail(state), the second site;
    - [glk_after_avail] / [glk_after_avail2]: gz_avail returned [r] (0 or -1) and avail_in = 0: gz_look returns [r];
    - [glk_after_reset]: inflateReset returned: direct = 0, junk = (junk != -1), how = GZIP; gz_look returns 0;
    - the failure arms: [glk_fail_to_free_out] (in or out NULL), [glk_fail_to_free_in], [glk_fail_to_error]
      (gz_error(state, Z_MEM_ERROR, "out of memory")), [glk_init_fail_to_free_out] (inflateInit2 failed),
      [glk_init_fail_to_free_in], [glk_init_fail_to_error] (size = 0 first), [glk_after_error] (return -1).
    The state is the 136-byte head at [A] ([glk_hd]: [GzRel.gz_head] with pad0's junk and again words as word cells;
    [glk_hd_of] / [glk_hd_to] convert), the z_stream's public part ([GzRel.zs_head]) at [A + 136] and its private 64
    bytes at [A + 184].  Each segment names what it may write ([W]): the free stack for the two that start at the
    entry (they push the frame), the head or the whole state block only where it stores there, nothing otherwise. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit GiInit2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvail RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_LOOK : Z := (symaddr Symbols.Ubsan.s_gz_look).
Definition PC_GLK_TST : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x28)%Z).     (* the direct / junk test *)
Definition PC_GLK_MIN : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0xd0)%Z).     (* return from malloc(want) *)
Definition PC_GLK_MOUT : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0xe4)%Z).    (* return from malloc(want << 1) *)
Definition PC_GLK_INIT : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x128)%Z).    (* return from inflateInit2_ *)
Definition PC_GLK_AVAIL : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x44)%Z).   (* return from gz_avail, auto-detect *)
Definition PC_GLK_AVAIL2 : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x1a4)%Z).  (* return from gz_avail, junk = 0 *)
Definition PC_GLK_GRESET : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x98)%Z).  (* return from inflateReset, direct = -1 or junk = 0 *)
Definition PC_GLK_FOUT : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x150)%Z).    (* return from free(out), allocation failed *)
Definition PC_GLK_FIN : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x158)%Z).     (* return from free(in), allocation failed *)
Definition PC_GLK_IOUT : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x134)%Z).    (* return from free(out), inflateInit2 failed *)
Definition PC_GLK_IIN : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x13c)%Z).     (* return from free(in), inflateInit2 failed *)
Definition PC_GLK_ERR : Z := (symaddr (Symbols.Ubsan.s_gz_look + 0x16c)%Z).     (* return from gz_error *)
Definition GI_FREE : Z := (symaddr Symbols.Ubsan.s_free).
Definition GZ_ERROR_FN : Z := (symaddr Symbols.Ubsan.s_gz_error).
Definition GLK_IRESET : Z := (symaddr Symbols.Ubsan.s_inflateReset).     (* inflateReset *)
Definition A_MSG_OOM : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z).      (* "out of memory" *)
(** GzI.GiInit2's malloc / inflateInit2_ are the plain build's: MU's. *)
Definition GI_MALLOC : Z := (symaddr Symbols.Ubsan.s_default_malloc).
Definition GI_INFLATEINIT2_ : Z := (symaddr Symbols.Ubsan.s_inflateInit2_).

(** [slli 33; srli 32]: [want << 1] as a 32-bit unsigned value. *)
Lemma shl33_shr32 : forall w, 0 <= w < 2^30 -> Z.shiftr (Z.shiftl w 33 mod 18446744073709551616) 32 = 2 * w.
Proof.
  intros w H. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace (w * 2 ^ 33) with (2 * w * 2 ^ 32) by lia. apply Z.div_mul. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The 1.4 head with junk and again as word cells                            *)
(* ------------------------------------------------------------------------- *)

(** [GzRel.gz_head] with pad0's four runs given as: the first ([pa]), junk (68) and again (76) as words, the last
    ([pd]).  gz_look reads junk and stores it, so it is a word cell here. *)
Definition glk_hd (have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
                   reset skip err msg : Z) (pa pd pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 pa; C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); C4 (wz jk); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 pd; C8 (wz msg)].

Lemma glk_hd_size : forall have nxt pos mode fd path size want inp outp direct jk how ag start eof past level
                           strategy reset skip err msg pa pd pad1,
  length pa = 4%nat -> length pd = 4%nat -> length pad1 = 4%nat ->
  cells_size (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
                     reset skip err msg pa pd pad1) = 136%nat.
Proof. intros. unfold glk_hd. cbn [cells_size csize]. lia. Qed.

(** pad0's model runs depend on its first 16 bytes only, cut in four. *)
Lemma glk_pad0_split : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  pad0_14 g p = pad0_14 g (firstn 4 p ++ firstn 4 (skipn 4 p) ++ firstn 4 (skipn 8 p) ++ firstn 4 (skipn 12 p)).
Proof.
  intros ptr DS IS g p L.
  do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  reflexivity.
Qed.

Lemma glk_pad0_4444 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (wz (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  intros ptr DS IS g A B C D LA LB LC LD.
  destruct A as [|a0 [|a1 [|a2 [|a3 [|]]]]]; try discriminate LA.
  destruct B as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate LB.
  destruct C as [|c0 [|c1 [|c2 [|c3 [|]]]]]; try discriminate LC.
  destruct D as [|d0 [|d1 [|d2 [|d3 [|]]]]]; try discriminate LD.
  unfold pad0_14. destruct (g_mode g =? GZ_READ); cbn; repeat split; reflexivity.
Qed.

(** The four runs of a pad0 of 16 bytes or more, by their lengths. *)
Lemma glk_runs_len : forall p : list byte, (16 <= length p)%nat ->
  length (firstn 4 p) = 4%nat /\ length (firstn 4 (skipn 4 p)) = 4%nat
  /\ length (firstn 4 (skipn 8 p)) = 4%nat /\ length (firstn 4 (skipn 12 p)) = 4%nat.
Proof. intros p L. rewrite !length_firstn, !length_skipn. lia. Qed.

(** Cells recast by their bytes, at MU's segments (GzI.GiKit's [gi_cells_recast] is the plain image's). *)
Lemma glk_cells_recast_u : forall m A cs cs',
  rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** A read handle's model head as [glk_hd]. *)
Lemma glk_hd_of : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ ->
  rw_cells usegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells usegs m A (glk_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  destruct (glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (glk_pad0_split g p L) in H, W.
  destruct (glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  unfold gz_head in H, W. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl in H, W.
  eapply glk_cells_recast_u; [exact H| |].
  - unfold glk_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold glk_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

(** Back: a [glk_hd] whose junk / again words are a read handle's is that handle's model head. *)
Lemma glk_hd_to : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ -> (16 <= length p)%nat ->
  rw_cells usegs m A (glk_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1) ->
  rw_cells usegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm L H.
  destruct (glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (glk_pad0_split g p L).
  destruct (glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  eapply glk_cells_recast_u; [exact H| |].
  - unfold gz_head. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. unfold glk_hd in W. cbn [cells_wf cell_wf] in W |- *.
    rewrite le4_length14. tauto.
  - unfold gz_head, glk_hd. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. cbn [cells_bytes cbytes]. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The segments                                                              *)
(* ------------------------------------------------------------------------- *)

Section Look.
Variables (A lo : Z).
Variables (have nxt pos mode fd path want start eof past level strategy reset skip err msg ag : Z).
Variables (pa pd pad1 : list byte) (ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head size inp outp direct jk how :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
          msg pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis Hwant : 0 < want < 2^30.
Hypothesis HAal : A mod 8 = 0.

(** gz_look's frame: s1, s0, ra saved (the low 8 bytes unused). *)
Definition glk_frame (m : mem) (sp ra s0 s1 : word) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra].

(** At a callee's entry from gz_look: return address [ret], arguments in a0..a3 as [args] says, memory
    written only inside [W]. *)
Definition glk_at (W : list (Z * Z)) (ret pc : Z) (args : word -> word -> word -> word -> Prop) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom usegs)
    /\ args a0 a1 a2 a3
    /\ glk_frame m' sp ra s0 s1 /\ stk usegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** At the direct / junk test: the frame pushed, s0 = the state, s1 = its z_stream, memory written only inside
    [W]; every caller-saved register free. *)
Definition glk_tst (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GLK_TST) fc None m' (seg_rom usegs)
    /\ glk_frame m' sp ra s0 s1 /\ stk usegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** gz_look's return with result [r]. *)
Definition glk_ret (W : list (Z * Z)) (r : Z) (P : mem -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ P m'.

Ltac glk_start W :=
  let MU := fresh "MU" in let WM := fresh "WM" in
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MU; pose proof (wmono_refl usegs m) as WM
  end.

Ltac glk_done :=
  apply evt_done; unfold glk_at; do 16 eexists; split; [reflexivity|];
  split; [repeat split; reflexivity|]; split; [eexists; eassumption|]; split; [eassumption|].

Ltac glk_tst_done :=
  apply evt_done; unfold glk_tst; do 17 eexists; split; [reflexivity|];
  split; [eexists; eassumption|]; split; [eassumption|].

Lemma glk_to_malloc_in : forall (inp outp direct jk how : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 inp outp direct jk how) ->
  mem_inv usegs m ->
  evt usegs (glk_at [(lo, bv_unsigned sp)] PC_GLK_MIN GI_MALLOC (fun a0 _ _ _ => a0 = wz want)
               (fun m' => rw_cells usegs m' A (head 0 inp outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH MI. glk_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GZ_LOOK. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 3 zs. br_true. do 2 zs.
  apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_after_malloc_in : forall (pin inp outp direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 inp outp direct jk how) -> 0 <= pin < 2^64 ->
  mem_inv usegs m ->
  evt usegs (glk_at [(A, A + GZ_OFF_STRM)] PC_GLK_MOUT GI_MALLOC (fun a0 _ _ _ => a0 = wz (2 * want))
               (fun m' => rw_cells usegs m' A (head 0 pin outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pin) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HPIN MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_MIN. do 5 zs. rewrite shl33_shr32 by lia.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_after_malloc_out : forall (pin pout outp ni ai direct jk how : Z) (zm zst za zf zo : word) (zr j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 pin outp direct jk how) ->
  rw_cells usegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  rw_cells usegs m (A + 184) [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] ->
  0 < pin < 2^64 -> 0 < pout < 2^64 ->
  mem_inv usegs m ->
  evt usegs (glk_at [(A, A + GZ_STATE_SIZE)] PC_GLK_INIT GI_INFLATEINIT2_
               (fun a0 a1 a2 a3 => a0 = wz (A + 136) /\ a1 = wz 31 /\ a2 = wz A_ZVERSION_GZ /\ a3 = wz 112)
               (fun m' => rw_cells usegs m' A (head want pin pout direct jk how)
                          /\ rw_cells usegs m' (A + 136) (zs_head 0 0 ti no ao to zp1 zp2)
                          /\ rw_cells usegs m' (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pout) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP ZQ HPIN HPOUT MI. glk_start [(A, A + GZ_STATE_SIZE)].
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, MU.
  unfold PC_GLK_MOUT. do 3 zs. br_false. zs. br_false. do 13 zs.
  glk_done. split; [unfold glk_hd, zs_head; split; [exact GH| split; [exact ZP| exact ZQ]]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** inflateInit2 returned Z_OK: to the test. *)
Lemma glk_after_init_ok : forall (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (glk_tst [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. glk_start (@nil (Z * Z)). unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_INIT. zs. br_true.
  glk_tst_done. split; [exact I|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Entry, size <> 0: the frame pushed, to the test. *)
Lemma glk_nz_to_tst : forall (size inp outp direct jk how : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size inp outp direct jk how) -> 0 < size < 2^30 ->
  mem_inv usegs m ->
  evt usegs (glk_tst [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (head size inp outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI. glk_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GZ_LOOK. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 3 zs. br_false.
  apply evt_done. unfold glk_tst. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At the test, direct <> -1 and junk <> 0: gz_avail(state). *)
Lemma glk_tst_avail : forall (size inp outp direct jk how : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size inp outp direct jk how) ->
  - 2^31 <= direct < 2^31 -> direct <> -1 -> - 2^31 <= jk < 2^31 -> jk <> 0 ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_AVAIL GZ_AVAIL (fun a0 _ _ _ => a0 = wz A)
               (fun m' => rw_cells usegs m' A (head size inp outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HD HDn HJ HJn MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 3 zs. br_false. do 2 zs. br_false. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At the test, direct = -1 and junk <> 0: inflateReset(&strm). *)
Lemma glk_tst_reset : forall (size inp outp jk how : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size inp outp (-1) jk how) ->
  - 2^31 <= jk < 2^31 -> jk <> 0 ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_GRESET GLK_IRESET (fun a0 _ _ _ => a0 = wz (A + 136))
               (fun m' => rw_cells usegs m' A (head size inp outp (-1) jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HJ HJn MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 3 zs. br_true. do 2 zs. br_true. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At the test, junk = 0 and avail_in = 0: gz_avail(state), the second call site. *)
Lemma glk_tst_avail2 : forall (size inp outp direct how ni : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size inp outp direct 0 how) ->
  rw_cells usegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  - 2^31 <= direct < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_AVAIL2 GZ_AVAIL (fun a0 _ _ _ => a0 = wz A)
               (fun m' => rw_cells usegs m' A (head size inp outp direct 0 how)
                          /\ rw_cells usegs m' (A + 136) (zs_head ni 0 ti no ao to zp1 zp2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HD MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 3 zs.
  destruct (Z.eq_dec direct (-1)) as [Ed|Ed].
  - subst direct. br_true. do 2 zs. br_false. do 2 zs. br_true. do 2 zs.
    glk_done. split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 2 zs.
    glk_done. split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_avail returned [r] (0 or -1) with avail_in = 0: gz_look returns [r]. *)
Lemma glk_after_avail : forall (r ni : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  (r = 0 \/ r = -1) ->
  mem_inv usegs m ->
  evt usegs (glk_ret [] r (fun m' => rw_cells usegs m' (A + 136) (zs_head ni 0 ti no ao to zp1 zp2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 ZP HR MI. glk_start (@nil (Z * Z)).
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL. destruct HR as [HR|HR]; subst r.
  - do 3 zs. br_false. do 2 zs. br_true. do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
  - do 3 zs. br_true. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
Qed.

(** The same at the second call site. *)
Lemma glk_after_avail2 : forall (r ni : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  (r = 0 \/ r = -1) ->
  mem_inv usegs m ->
  evt usegs (glk_ret [] r (fun m' => rw_cells usegs m' (A + 136) (zs_head ni 0 ti no ao to zp1 zp2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL2) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 ZP HR MI. glk_start (@nil (Z * Z)).
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL2. destruct HR as [HR|HR]; subst r.
  - do 3 zs. br_false. do 2 zs. br_false. zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
  - do 3 zs. br_true. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
Qed.

(** inflateReset returned: direct = 0, junk = (junk != -1), how = GZIP; gz_look returns 0. *)
Lemma glk_after_reset : forall (size inp outp direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size inp outp direct jk how) ->
  - 2^31 <= jk < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_ret [(A, A + GZ_OFF_STRM)] 0
               (fun m' => rw_cells usegs m' A (head size inp outp 0 (if jk =? -1 then 0 else 1) GZIP))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_GRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_GRESET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HJ MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_GRESET, GZIP. do 4 zs.
  destruct (Z.eq_dec jk (-1)) as [Ej|Ej].
  - subst jk. replace ((-1) mod 18446744073709551616 <? 18446744073709551615) with false by reflexivity.
    cbn [Z.b2z]. do 3 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    unfold glk_hd. exact GH.
  - replace (jk mod 18446744073709551616 <? 18446744073709551615) with true
      by (symmetry; apply Z.ltb_lt; Z.div_mod_to_equations; lia).
    cbn [Z.b2z]. do 3 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    replace (jk =? -1) with false by (symmetry; apply Z.eqb_neq; exact Ej).
    unfold glk_hd. exact GH.
Qed.

(** The failure arms. *)
Lemma glk_fail_to_free_out : forall (pin pout outp direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 pin outp direct jk how) ->
  0 <= pin < 2^64 -> 0 <= pout < 2^64 -> (pin = 0 \/ pout = 0) ->
  mem_inv usegs m ->
  evt usegs (glk_at [(A, A + GZ_OFF_STRM)] PC_GLK_FOUT GI_FREE (fun a0 _ _ _ => a0 = wz pout)
               (fun m' => rw_cells usegs m' A (head 0 pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pout) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HPIN HPOUT HNULL MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_MOUT. destruct (Z.eq_dec pin 0) as [E|E].
  - subst pin. do 3 zs. br_true. zs.
    glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - assert (pout = 0) by (destruct HNULL; [contradiction| assumption]). subst pout.
    do 3 zs. br_false. zs. br_true. zs.
    glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_fail_to_free_in : forall (size pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size pin pout direct jk how) ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_FIN GI_FREE (fun a0 _ _ _ => a0 = wz pin)
               (fun m' => rw_cells usegs m' A (head size pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FOUT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_FOUT. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_fail_to_error : forall (size pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head size pin pout direct jk how) ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_ERR GZ_ERROR_FN (fun a0 a1 a2 _ => a0 = wz A /\ a1 = wz (-4) /\ a2 = wz A_MSG_OOM)
               (fun m' => rw_cells usegs m' A (head size pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_FIN. do 5 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_init_fail_to_free_out : forall (r pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head want pin pout direct jk how) ->
  r <> 0 -> - 2^31 <= r < 2^31 ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_IOUT GI_FREE (fun a0 _ _ _ => a0 = wz pout)
               (fun m' => rw_cells usegs m' A (head want pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HR HRr MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_INIT. zs. br_false. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_init_fail_to_free_in : forall (pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head want pin pout direct jk how) ->
  mem_inv usegs m ->
  evt usegs (glk_at [] PC_GLK_IIN GI_FREE (fun a0 _ _ _ => a0 = wz pin)
               (fun m' => rw_cells usegs m' A (head want pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_IOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_IOUT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_IOUT. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_init_fail_to_error : forall (pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head want pin pout direct jk how) ->
  mem_inv usegs m ->
  evt usegs (glk_at [(A, A + GZ_OFF_STRM)] PC_GLK_ERR GZ_ERROR_FN
               (fun a0 a1 a2 _ => a0 = wz A /\ a1 = wz (-4) /\ a2 = wz A_MSG_OOM)
               (fun m' => rw_cells usegs m' A (head 0 pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_IIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_IIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_IIN. do 7 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_after_error : forall (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (glk_ret [] (-1) (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_ERR) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. glk_start (@nil (Z * Z)). unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_ERR. do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

End Look.
