(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.
(* a shadow check: addi / srli / add / lb(u), then bne (not taken) *)
Local Ltac ir_chk := zstep; zstep; zstep; zstep; zstep; bf.

Local Ltac show_regs tag :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) =>
      idtac "ISY-REGS" tag "pc=" pc "x8=" x8 "x10=" x10 "x11=" x11 "x12=" x12 "x13=" x13 "x16=" x16 "x18=" x18 "x19=" x19 "x20=" x20 "x22=" x22 end).
Local Ltac show_hyp tag H := let T := type of H in idtac "ISY-HYP" tag T.

Definition IRG_ENTRY : Z := 0x9b494.        (* inflateReset; prologue addi sp,-144 + 13 saves at 40..136 *)
Definition IRG_MSET_RA : Z := 0x9b788.      (* the return site of `jal ra, e_asan_memset` at 0x9b784 *)

(** the 13 saves of inflateReset's frame, at sp - 144 + 40 .. sp - 144 + 136 *)
Definition irg_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the state at the memset call: wrap := reqwrap; wsize = whave = wnext = 0; total = 0 *)
Definition irg_s1 (s : inflate_state) : inflate_state :=
  iset_total (iset_wnext (iset_whave (iset_wsize (iset_wrap s (is_reqwrap s)) 0) 0) 0) 0.

(** inflateResetKeep's writes after the memset *)
Definition irg_keep (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax
    (iset_flags (iset_havedict (iset_last (iset_mode s HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

(** the private half of the z_stream (strm + 48 ..) with msg = NULL and data_type = 0 *)
Definition irg_priv0 (L : ilay) (adler : Z) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz 0); C8 (wz (il_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 p3; C8 (wz adler); C8 resv].

(** the write set of both legs *)
Definition irg_W (L : ilay) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)].

Section IRG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** ART across the write set (ZA_kit.ART_of_munch with a wclient over it: a stack write is the stack, a stream write
    is the caller's frame (f, k), a state write is the live chunk) *)
Lemma irg_AM : forall (Σ : rts RT) (f : Z) (k : nat) (L : ilay) (lo sp : Z) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> sp + 16 <= 2^47 -> In (il_As L, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= il_S L -> il_S L + 112 <= f + fs_size k - 8 ->
  forall m', munch (irg_W L lo sp) m m' -> wmono asegs m m' -> ART RT Σ m'.
Proof using AF.
  intros Σ f k L lo sp m HA LOW SPH IN INf fS Sf m' MU' WM'. unfold irg_W in MU'.
  apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact IN| lia].
Qed.

(** leg 1: inflateReset's entry to its memset call *)
Lemma iresetG_w1 : forall (lo f : Z) (k : nat) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 pad : list byte) (dt resv : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> is_wbits s = is_reqbits s -> 0 <= is_reqbits s < 2^31 -> 0 <= is_reqwrap s < 2^31 ->
  stk asegs m lo (bv_unsigned sp) -> lo + 144 + 64 <= bv_unsigned sp -> 0x7fff7f800000 <= lo -> bv_unsigned sp + 16 <= 2^47 ->
  client_consts m -> mem_inv asegs m -> S + 112 <= lo -> As + 7176 <= lo ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) -> rw_cells asegs m (As + 7160) (isT_cells s pad) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte) (x5 x6 x7 x9 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      ms = MS (mkR (wz IRG_MSET_RA) (wz (bv_unsigned sp - 144)) gp tp x5 x6 x7 (wz As) x9 (wz (S + 40)) (wz 0) (wz 16) x13 x14 x15 x16 x17
                   (wz (As + 16)) (wz (Z.shiftr (As + 8) 3 + SHB)) (wz S) x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ munch (irg_W L lo (bv_unsigned sp)) m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ stk asegs m1 lo (bv_unsigned sp - 144)
      /\ rw_cells asegs m1 (bv_unsigned sp - 144) (CB 40 j :: irg_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_pub ni ai 0 no ao to p1 p2 ++ izs_priv_cells haII L msg adler (wz 0) p3 resv)
      /\ zsh asegs m1 S 14
      /\ rw_cells asegs m1 As (isA_cells haII L (irg_s1 s)) /\ rw_cells asegs m1 (As + 7160) (isT_cells s pad))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IRG_ENTRY) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LAY MR WB RBR RWR ST LOSP LOS SPH CC MI SLO AsLO HA LOW IN INf fS Sf CELLS ZS GA GT.
  unfold IRG_ENTRY, IRG_MSET_RA, e_asan_memset, irg_W, irg_saved in *. unfold HEAD, SYNC in MR.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (irg_AM Σ f k L lo (bv_unsigned sp) m HA LOW SPH IN INf fS Sf) as AM. unfold irg_W in AM.
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT_cells in GT.
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame and the 13 saves *)
  zstep. do 13 lstep.
  (* li a2,-2; strm == NULL? *)
  zstep. zstep. bf.
  (* the shadow base (GOT) *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state, state->strm, mode *)
  ir_chk. zstep. zstep. bf.
  ir_chk. zstep. zstep. bf.
  ir_chk. zstep. zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  ir_chk. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_false.
  (* inflateReset: the window bits compare (wbits == reqbits: no free) *)
  zstep. zstep. bf. zstep.
  ir_chk. zstep. zstep. zstep. zstep. zstep. rewrite (sx32_wz (is_wbits s)) by lia. zstep. bf.
  zstep. rewrite (sx32_wz (is_reqbits s)) by lia. zstep. br_true.
  (* wrap = reqwrap; wsize = whave = wnext = 0 *)
  ir_chk. zstep. zstep. zstep. zstep. zstep. rewrite (sx32_wz (is_reqwrap s)) by lia. zstep. bf. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  ir_chk. zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_false.
  (* state->total = 0; strm->total_in = 0; strm->data_type = 0 *)
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. zstep. zstep. lstep.
  (* the memset call *)
  zstep. zstep. zstep. zstep.
  apply evt_done. do 21 eexists. split; [first [reflexivity | zreg_eq]|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact FR|].
  split; [unfold zs_pub, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
  split; [exact ZS|].
  split; [unfold isA_cells, irg_s1; exact GA| unfold isT_cells; exact GT].
Qed.

(** leg 1's facts across the memset: the interceptor contract (RT_iface.icpt_post: rt_pres_ex over aclient) promises
    agreement only on CLIENT addresses outside [S + 40, S + 56), so the caller hands in that agreement on the regions
    below (the frame, the stream around the hole, the state, the stream's shadow); the hole is zero. *)
Lemma irg_mid_agree : forall (L : ilay) (s : inflate_state) (ni ai no ao to msg adler : Z) (p1 p2 p3 pad j : list byte) (resv : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (spf : Z) (m1 m2 : mem),
  let S := il_S L in let As := il_As L in
  (forall a, (spf <= a < spf + 144) \/ (S <= a < S + 40) \/ (S + 56 <= a < S + 112)
             \/ (As <= a < As + 7176) \/ (shad S <= a < shad S + 14) -> m2 (wa a) = m1 (wa a)) ->
  wmono asegs m1 m2 -> bytes_at asegs m2 (S + 40) (repeat z8 16) ->
  rw_cells asegs m1 spf (CB 40 j :: irg_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs m1 S (zs_pub ni ai 0 no ao to p1 p2 ++ izs_priv_cells haII L msg adler (wz 0) p3 resv) -> zsh asegs m1 S 14 ->
  rw_cells asegs m1 As (isA_cells haII L s) -> rw_cells asegs m1 (As + 7160) (isT_cells s pad) ->
  rw_cells asegs m2 spf (CB 40 j :: irg_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
  /\ rw_cells asegs m2 S (zs_pub ni ai 0 no ao 0 p1 p2 ++ irg_priv0 L adler p3 resv) /\ zsh asegs m2 S 14
  /\ rw_cells asegs m2 As (isA_cells haII L s) /\ rw_cells asegs m2 (As + 7160) (isT_cells s pad).
Proof.
  intros until m2. cbv zeta. intros AG WM2 BZ FR1 CELLS1 ZS1 GA1 GT1.
  split.
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ FR1). intros a Ha. apply AG. left. cbn [irg_saved cells_size csize] in Ha. lia. }
  split.
  { unfold zs_pub, izs_priv_cells, irg_priv0 in *. cbn [app ii_zcalloc ii_zcfree haII] in *.
    apply (proj1 (rw_cells_app m1 (il_S L) [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz 0); C8 (wz no); C4 (wz ao); CB 4 p2] _)) in CELLS1.
    destruct CELLS1 as [C1a C1b]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C1b.
    apply (proj1 (rw_cells_app m1 (il_S L + 40) [C8 (wz to); C8 (wz (imsg_ptr haII msg))] _)) in C1b.
    destruct C1b as [C1m C1c]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C1c.
    replace (il_S L + 40 + 16) with (il_S L + 56) in C1c by lia.
    apply (proj2 (rw_cells_app _ (il_S L) [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz 0); C8 (wz no); C4 (wz ao); CB 4 p2] _)). split.
    { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ C1a). intros a Ha. apply AG. right; left. cbn [cells_size csize] in Ha. lia. }
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    apply (proj2 (rw_cells_app _ (il_S L + 40) [C8 (wz 0); C8 (wz 0)] _)). split.
    { destruct C1m as [_ (W1 & W2 & W3)]. split; [split; [cbn; tauto| exact BZ]|].
      split; [exact W1|]. split; [exact W2|]. intros i Hi. apply WM2. apply W3. exact Hi. }
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (il_S L + 40 + 16) with (il_S L + 56) by lia.
    apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ C1c). intros a Ha. apply AG. right; right; left. cbn [cells_size csize] in Ha. lia. }
  split.
  { apply (zsh_agree asegs m1 m2 (il_S L) 14 ZS1). intros a Ha. apply AG. right; right; right; right. lia. }
  split.
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ GA1). intros a Ha. apply AG. right; right; right; left. cbn [isA_cells cells_size csize] in Ha. lia. }
  apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ GT1). intros a Ha. apply AG. right; right; right; left. cbn [isT_cells cells_size csize] in Ha. lia.
Qed.

(* inflateResetKeep's tail, from 0x9b7bc (the shadow check of &state->mode) to inflateReset's `ret`: the same text
   for both arms of `if (state->wrap)` *)
Local Ltac irg_tail FR ST sp :=
  (* lb a0,0(s3) ; bnez *)
  zstep; zstep; bf;
  (* mode = HEAD; last = 0; havedict = 0; flags = -1; dmax = 32768; head = NULL; hold = 0; bits = 0 *)
  zstep; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; lstep;
  ir_chk; lstep;
  ir_chk; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; lstep;
  ir_chk; lstep;
  ir_chk; lstep;
  (* lencode = distcode = next = codes *)
  ir_chk; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; lstep;
  ir_chk; zstep; zstep; zstep; lstep;
  (* sane = 1; back = -1 *)
  zstep; zstep; zstep; zstep; bf; zstep; lstep;
  ir_chk; zstep; zstep; lstep;
  (* return Z_OK: a0 = 0, the 13 restores, the frame, ret *)
  zstep;
  do 13 zstep;
  zstep;
  release_frame FR ST (bv_unsigned sp);
  zstep;
  replace (bv_unsigned sp - 144 + 144) with (bv_unsigned sp) by lia; rewrite Z_to_bv_bv_unsigned.

(** leg 2: from the memset's return to inflateReset's return.  The memset kept every callee-saved register and
    returned a0 = S + 40; the other caller-saved registers are free.  Stated on the memory after the memset. *)
Lemma iresetG_w2 : forall (lo f : Z) (k : nat) (L : ilay) (s : inflate_state) (ni ai no ao adler : Z) (p1 p2 p3 pad j : list byte) (resv : word)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (x9 x21 x23 x24 x25 x26 x27 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Σ : rts RT) F fc (m2 : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s -> 0 <= is_wrap s < 2^31 ->
  stk asegs m2 lo (bv_unsigned sp - 144) -> lo + 144 + 64 <= bv_unsigned sp -> 0x7fff7f800000 <= lo -> bv_unsigned sp + 16 <= 2^47 ->
  mem_inv asegs m2 -> S + 112 <= lo -> As + 7176 <= lo ->
  ART RT Σ m2 -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  rw_cells asegs m2 (bv_unsigned sp - 144) (CB 40 j :: irg_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs m2 S (zs_pub ni ai 0 no ao 0 p1 p2 ++ irg_priv0 L adler p3 resv) -> zsh asegs m2 S 14 ->
  rw_cells asegs m2 As (isA_cells haII L s) -> rw_cells asegs m2 (As + 7160) (isT_cells s pad) ->
  evt asegs (fun ms => exists (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (wz 0) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
              F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch (irg_W L lo (bv_unsigned sp)) m2 m' /\ wmono asegs m2 m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ irg_priv0 L (if is_wrap s =? 0 then adler else Z.land (is_wrap s) 1) p3 resv)
      /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (irg_keep s)) /\ rw_cells asegs m' (As + 7160) (isT_cells (irg_keep s) pad))
    (MS (mkR (wz IRG_MSET_RA) (wz (bv_unsigned sp - 144)) gp tp t0 t1 t2 (wz As) x9 (wz (S + 40)) a1 a2 a3 a4 a5 a6 a7
             (wz (As + 16)) (wz (Z.shiftr (As + 8) 3 + SHB)) (wz S) x21 (wz SHB) x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz IRG_MSET_RA) fc None m2 (seg_rom asegs)).
Proof using AF.
  intros until m2. cbv zeta. intros LAY WR ST LOSP LOS SPH MI SLO AsLO HA LOW IN INf fS Sf FR CELLS ZS GA GT.
  unfold IRG_MSET_RA, irg_W, irg_saved in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)] m2) as MU.
  pose proof (wmono_refl asegs m2) as WM.
  pose proof (irg_AM Σ f k L lo (bv_unsigned sp) m2 HA LOW SPH IN INf fS Sf) as AM. unfold irg_W in AM.
  unfold zs_pub, irg_priv0 in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT_cells in GT.
  zhide.
  (* if (state->wrap) strm->adler = state->wrap & 1 *)
  zstep. zstep. zstep. zstep. bf.
  zstep. rewrite (zx32_wz (is_wrap s)) by lia. zstep. br_cases K.
  - (* wrap = 0: no adler store *)
    irg_tail FR ST sp.
    replace (il_As L + 1384) with (il_As L + 1384 + 4 * 0) in GA by lia.
    apply evt_done. do 15 eexists. split; [first [reflexivity | zreg_eq]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split.
    { unfold zs_pub, irg_priv0. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE.
      replace (is_wrap s =? 0) with true by (symmetry; apply Z.eqb_eq; lia). exact CELLS. }
    split; [exact ZS|].
    split; [unfold isA_cells, irg_keep; exact GA| unfold isT_cells, irg_keep; exact GT].
  - (* wrap <> 0: add a0,s4,96 ; srl ; add ; lbu ; bnez ; and a1,a1,1 ; sd a1,0(a0) (adler := wrap & 1) *)
    ir_chk. zstep. rewrite ?unsigned_lit by lia. lstep.
    irg_tail FR ST sp.
    replace (il_As L + 1384) with (il_As L + 1384 + 4 * 0) in GA by lia.
    apply evt_done. do 15 eexists. split; [first [reflexivity | zreg_eq]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split.
    { unfold zs_pub, irg_priv0. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE.
      replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). exact CELLS. }
    split; [exact ZS|].
    split; [unfold isA_cells, irg_keep; exact GA| unfold isT_cells, irg_keep; exact GT].
Qed.

End IRG.
