(* ZL2W/UB_rt_entry_mem.v: LLVMFuzzerTestOneInput.mem's statements for zlib-compress_roundtrip_full_fuzzer-repro-asanubsan, written by a STATEMENT unit from the frozen plain file U_rt_entry_mem.v (md5                                 ).
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file.
   Owner's review (          ,           ): Theorem stubs added for the two release-return statements (w14f, w14r),
   which the draft stated without one.
           (        G3,           ): PORTED to the v6 harness (the release build; LLVMFuzzerTestOneInput changed).
   Every program point is symbol + offset of the v6 asan-ubsan build (ZL2W/RtSymsB; [symaddr] elaborates to the
   number).  What the v6 code forces, and nothing else: the ASan frame is 1568 bytes (196 shadow bytes), the plan at
   F0 + 1072 (d[] at F0 + 1120), the registers (s7 = SHB, s8 = len, s9 = data, s10 = F0 + 448 and s11 = F0 until the
   loop; in the loop s11 = off, s10 = k, s5 = finished, s6 = (data <> 0), s4 = 4, s2 = flush, F0 kept in slot 48),
   the compressed buffer kept in slot 32 (was 56), the fake-stack frame read back from slot 56 at the release, and
   the release re-poisons the plan's 54 shadow bytes at shad F0 + 134 (was + 112). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA RtKitA2 U_rt_u16 U_rt_u16c U_rt_piece U_run_init U_inflate_call U_cells_conv U_deflate_step U_rt_entry_plan U_rt_entry_mem UU_rt_cur UA_rt_u16 UB_rt_cur UB_rt_alloc UB_run_init UB_inflate_call UB_deflate_step UB_stream_done UB_run_end.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtSymsB.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].
Lemma le1_m8 : le1 (Z_to_bv 64 (-8)) = [Z_to_bv 8 (-8)].
Proof.
  unfold le1. cbn. f_equal. apply Z_to_bv8_mod.
  rewrite Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.

Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz 0))) _) =>
      change (le1 (wz 0)) with [Z_to_bv 8 0]; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz (-8)))) _) =>
      rewrite le1_m8; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Local Ltac zsl := zstep; try fix_lit_store.

Definition lmb_compressBound : Z := symaddr (RtSymsB.s_compressBound + 0x0).
Definition lmb_compress2 : Z := symaddr (RtSymsB.s_compress2 + 0x0).
Definition lmb_uncompress2 : Z := symaddr (RtSymsB.s_uncompress2 + 0x0).
Definition lmb_memcmp : Z := symaddr (RtSymsB.s___wrap_bcmp + 0x0).
Definition lmb_ret_cb : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x74c).   (* after jal compressBound *)
Definition lmb_ret_x1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x754).   (* after the first jal rt_xmalloc *)
Definition lmb_ret_c2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x780).   (* after jal compress2 *)
Definition lmb_ret_x2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x78c).   (* after the second jal rt_xmalloc *)
Definition lmb_ret_u2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x7c0).   (* after jal uncompress2 *)
Definition lmb_ret_mc : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x7ec).   (* after jal memcmp (bcmp) *)
Definition lmb_ret_f1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x7f8).   (* after the first jal free *)
Definition lmb_ret_f2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x800).   (* after the second jal free *)
Definition lmb_ret_ri : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x8c4).   (* after jal run_init *)
Definition lmb_ret_ds : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x9b4).   (* after the loop's jal deflate_step *)
Definition lmb_ret_dsf : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xa5c).  (* after the closing jal deflate_step *)
Definition lmb_ret_sd : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xa68).   (* after jal stream_done *)
Definition lmb_ret_re : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xa7c).   (* after jal run_end *)
Definition lmb_ret_ff : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc1c).   (* after jal __asan_stack_free_5 *)
Definition lmb_ret_rf : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc2c).   (* after jal __asan_set_shadow_00 *)
Definition lmb_fake_free : Z := symaddr (RtSymsB.s___asan_stack_free_5 + 0x0).
Definition lmb_real_free : Z := symaddr (RtSymsB.s___asan_set_shadow_00 + 0x0).
Definition lmb_chk0 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x95c).     (* the flush-field check *)
Definition lmb_chk1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x96c).

(** The frame: s1 = the aligned sp (slots at s1 + 24 .. s1 + 136), F0 = the 1568-byte ASan frame (fake stack or
    carved on the stack), s3 = its shadow base (shad F0), s7 = SHB.  Inside the frame: destLen at F0 + 416, dlen at
    F0 + 448, slen at F0 + 480, the run record r at F0 + 32 (320 bytes), the plan at F0 + 1072 (d[] at F0 + 1120).
    The slots, the frame and its shadow bytes are pairwise disjoint. *)
Definition lmb_geom (S1 F0 : Z) : Prop :=
  0 <= F0 /\ F0 mod 32 = 0 /\ F0 + 1568 <= 2 ^ 64 /\ 0 <= S1 /\ S1 + 136 <= 2 ^ 64 /\
  (F0 + 1568 <= S1 \/ S1 + 136 <= F0) /\ (shad F0 + 196 <= S1 \/ S1 + 136 <= shad F0) /\
  (shad F0 + 196 <= F0 \/ F0 + 1568 <= shad F0).

(** the data: len N, pointer P *)
Definition lmb_np (N P : Z) : Prop := 0 <= N < 2 ^ 63 /\ 0 <= P /\ P + N < 2 ^ 64.

(** ASan's partial-granule test of a 4-byte access at A: the shadow byte is 0, or (signed) positive and above A mod 8 + 3 *)
Definition lmb_chk4 (b : byte) (A : Z) : Prop := bv_unsigned b = 0 \/ (bv_unsigned b < 128 /\ A mod 8 + 3 < bv_unsigned b).

Definition lmb_fb (k : nat) : list byte := repeat (Z_to_bv 8 (-8)) k.

(** the saves frame's 13 saved registers, from sp + 152 up *)
Definition lmb_saved (rax s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 rax].

(** the streaming loop's step: the piece is min(len - off, d.in); flush is Z_FINISH on the piece that ends the
    data when finish_last, else d.flush *)
Definition lmb_piece (N OFF DIN : Z) : Z := Z.min (N - OFF) DIN.
Definition lmb_flush (FLAST N OFF DIN DFL : Z) : Z :=
  if negb (FLAST =? 0) && (lmb_piece N OFF DIN + OFF =? N) then 4 else DFL.
Definition lmb_s6 (FLUSH S6 : Z) : Z := if FLUSH =? 4 then 1 else S6.
Lemma lmb_zx32_wz : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma lmb_nd_ne : forall ND : Z, 1 <= ND <= 8 -> bv_eqb (zx32 (Z_to_bv 64 ND)) (Z_to_bv 64 0) = false.
Proof.
  intros ND H. rewrite lmb_zx32_wz by lia. apply bv_eqb_neq. intro E.
  apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
Qed.

Definition lmb_keep (P : Prop) : Prop := P.
Lemma lmb_zs_munch : forall (m m1 : mem) lo hi A (b : byte), munch [(lo, hi)] m m1 -> (A < lo \/ hi <= A) -> 0 <= A -> A < 2 ^ 64 ->
  ro_cells psegs m A [C1 b] -> ro_cells psegs m1 A [C1 b].
Proof.
  intros m m1 lo hi A b MU D H0 H1 [W B]. split; [exact W|].
  destruct B as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  assert (E : m1 (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply MU. cbn in Hi. assert (i = 0)%nat by lia. subst. rewrite Z.add_0_r, wa_unsigned by lia. cbn. split; [lia|exact I]. }
  rewrite E. exact B2.
Qed.
Lemma lmb_ltu_remu9 : forall X ND : Z, 0 <= X < 2 ^ 64 -> 1 <= ND <= 8 ->
  bv_ltu (mul_div M_REMU (Z_to_bv 64 X) (zx32 (Z_to_bv 64 ND))) (Z_to_bv 64 9) = true.
Proof.
  intros X ND HX H. unfold bv_ltu. apply Z.ltb_lt. rewrite (unsigned_lit 9) by lia.
  rewrite (U_inflate_call.ic_remu_zx32 X ND) by lia.
  pose proof (Z.mod_pos_bound X ND ltac:(lia)). lia.
Qed.
Lemma lmb_remu0 : forall ND : Z, 1 <= ND <= 8 ->
  bv_unsigned (mul_div M_REMU (Z_to_bv 64 0) (zx32 (Z_to_bv 64 ND))) = 0.
Proof. intros ND H. rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia. rewrite Z.mod_0_l by lia. reflexivity. Qed.

Lemma lmb_ltu_zero : forall x : word, bv_ltu x (Z_to_bv 64 (0 mod 18446744073709551616)) = false.
Proof. intros x. unfold bv_ltu. apply Z.ltb_nlt. rewrite Z.mod_0_l by lia. rewrite unsigned_lit by lia.
  pose proof (bv_unsigned_in_range 64 x). lia. Qed.
Lemma lmb_zs_conv : forall (m m1 : mem) lo hi A (b : byte) E, munch [(lo, hi)] m m1 ->
  (shad A < lo \/ hi <= shad A) -> 0 <= shad A -> shad A < 2 ^ 64 -> E = A ->
  ro_cells psegs m (shad A) [C1 b] -> ro_cells psegs m1 (Z.shiftr E 3 + SHB) [C1 b].
Proof.
  intros m m1 lo hi A b E MU D H0 H1 HE R.
  assert (X : Z.shiftr E 3 + SHB = shad A).
  { rewrite Z.shiftr_div_pow2 by lia. unfold shad. change (2 ^ 3) with 8. rewrite HE. reflexivity. }
  rewrite X. eapply lmb_zs_munch; eauto.
Qed.
Lemma lmb_bvz_ne : forall P : Z, 0 <= P -> bv_eqb (Z_to_bv 64 (Z.lxor (Z.b2z (0 <? P)) (Z.b2z (P <? 1)))) (Z_to_bv 64 0) = false.
Proof.
  intros P HP.
  assert (X : Z.lxor (Z.b2z (0 <? P)) (Z.b2z (P <? 1)) = 1).
  { destruct (Z.ltb_spec 0 P); destruct (Z.ltb_spec P 1); cbn; try reflexivity; lia. }
  rewrite X. vm_compute. reflexivity.
Qed.

Lemma lmb_ltu_add : forall P N : Z, 0 <= P -> 0 <= N -> P + N < 2 ^ 64 -> bv_ltu (wz (P + N)) (wz P) = false.
Proof. intros P N H1 H2 H3. unfold bv_ltu. apply Z.ltb_nlt. rewrite !unsigned_lit by lia. lia. Qed.
Lemma lmb_bvz_ne2 : forall P Q : Z, 1 <= P -> 1 <= Q -> bv_eqb (Z_to_bv 64 (Z.lxor (Z.b2z (0 <? P)) (Z.b2z (Q <? 1)))) (Z_to_bv 64 0) = false.
Proof.
  intros P Q HP HQ.
  assert (X : Z.lxor (Z.b2z (0 <? P)) (Z.b2z (Q <? 1)) = 1).
  { destruct (Z.ltb_spec 0 P); destruct (Z.ltb_spec Q 1); cbn; try reflexivity; lia. }
  rewrite X. vm_compute. reflexivity.
Qed.
Lemma lmb_ltu_remuK : forall X ND : Z, 0 <= X < 2 ^ 64 -> 1 <= ND <= 8 ->
  bv_ltu (Z_to_bv 64 7) (mul_div M_REMU (Z_to_bv 64 X) (zx32 (Z_to_bv 64 ND))) = false.
Proof.
  intros X ND HX H. unfold bv_ltu. apply Z.ltb_nlt. rewrite unsigned_lit by lia.
  rewrite (U_inflate_call.ic_remu_zx32 X ND) by lia.
  pose proof (Z.mod_pos_bound X ND ltac:(lia)). lia.
Qed.
Lemma lmb_ltu_self : forall x : word, bv_ltu x x = false.
Proof. intros x. unfold bv_ltu. apply Z.ltb_irrefl. Qed.

(** Segment W1: compressBound returned (a0 = the bound B): s2 = B; on to rt_xmalloc(B), which gives malloc(B + (B = 0)). *)
Definition lmb_w1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_x1) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 a0 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_xmalloc_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_cb)) fc None m (seg_rom psegs)).

Theorem lmb_w1_proof : lmb_w1_stmt.
Proof.
  unfold lmb_w1_stmt, lmb_ret_cb, lmb_ret_x1, rtb_xmalloc_entry. intros until P.
  intros _ _.
  zsl. zsl.
  apply evt_done. reflexivity.
Qed.

(** Segment W2: rt_xmalloc returned the compressed buffer C (a0): s4 = C, the shadow byte of destLen (frame + 416)
    cleared, destLen = B stored (s5 = &destLen, from slot 48), level LV read from the plan; on to compress2(C,
    &destLen, data, len, level). *)
Definition lmb_w2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 s11 t3 t4 t5 t6 xd : word) (x52 : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P B C LV : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    0 <= B < 2 ^ 64 ->
    0 < C < 2 ^ 64 ->
    - 2 ^ 31 <= LV < 2 ^ 31 ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz ((F0 + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz (F0 + 416))] ->
    ro_cells psegs m ((F0 + 1072)) [C4 (wz LV)] ->
    rw_cells psegs m (F0 + 416) [C8 xd] ->
    rw_cells psegs m (shad F0 + 52) [C1 x52] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem), ms' = (MS (mkR (wz lmb_ret_c2) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz (F0 + 416)) (wz P) (wz N) (wz LV) a5 a6 a7 (wz B) (wz (shad F0)) (wz C) (wz (F0 + 416)) s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_compress2)) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' (F0 + 416) [C8 (wz B)]
                 /\ rw_cells psegs m' (shad F0 + 52) [C1 (Z_to_bv 8 0)]
                 /\ munch [(F0 + 416, F0 + 424); ((shad F0 + 52), (shad F0 + 53))] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 (wz B) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_x1)) fc None m (seg_rom psegs)).

Theorem lmb_w2_proof : lmb_w2_stmt.
Proof.
  unfold lmb_w2_stmt, lmb_ret_x1, lmb_ret_c2, lmb_compress2. intros until F0. intros until LV.
  intros G NP HB HC HLV C88 C48 CLV CD CSH MI.
  pose proof (munch_refl [(F0 + 416, F0 + 424); ((shad F0 + 52), (shad F0 + 53))]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zsl. zsl.
  zsl. zsl. zsl. zsl. zsl. zsl. zsl. zsl. zsl.
  rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W3: compress2 returned Z_OK (a0 = 0): on to rt_xmalloc(len) for the uncompressed copy. *)
Definition lmb_w3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_x2) sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_xmalloc_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_c2)) fc None m (seg_rom psegs)).

Theorem lmb_w3_proof : lmb_w3_stmt.
Proof.
  unfold lmb_w3_stmt, lmb_ret_c2, lmb_ret_x2, rtb_xmalloc_entry. intros until P. intros G NP.
  zsl. if_cases KA; zify_cond KA; [exfalso; lia|].
  zsl. zsl.
  apply evt_done. reflexivity.
Qed.

(** Segment W4: rt_xmalloc returned the uncompressed buffer U (a0): s2 = U, the shadow bytes of dlen (frame + 448, s10)
    and slen (frame + 480, from slot 40) cleared, dlen = len, slen = the compressed length CL (read from destLen at
    frame + 416), slot 32 := C; on to uncompress2(U, &dlen, C, &slen). *)
Definition lmb_w4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s6 s11 t3 t4 t5 t6 x448 x480 xs : word) (x56 x60 : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P C U CL : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    0 < U < 2 ^ 64 ->
    0 <= C < 2 ^ 64 ->
    0 <= CL < 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned s1 + 40) [C8 (wz (F0 + 480))] ->
    ro_cells psegs m (F0 + 416) [C8 (wz CL)] ->
    rw_cells psegs m (F0 + 448) [C8 x448] ->
    rw_cells psegs m (F0 + 480) [C8 x480] ->
    rw_cells psegs m (bv_unsigned s1 + 32) [C8 xs] ->
    rw_cells psegs m (shad F0 + 56) [C1 x56] ->
    rw_cells psegs m (shad F0 + 60) [C1 x60] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem), ms' = (MS (mkR (wz lmb_ret_u2) sp gp tp t0 t1 t2 s0 s1 (wz U) (wz (F0 + 448)) (wz C) (wz (F0 + 480)) a4 a5 a6 a7 (wz U) (wz (shad F0)) (wz C) (wz (F0 + 416)) (wz (F0 + 480)) (wz SHB) (wz N) (wz P) (wz (F0 + 448)) s11 t3 t4 t5 t6)
          F (wz (lmb_uncompress2)) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' (F0 + 448) [C8 (wz N)]
                 /\ rw_cells psegs m' (F0 + 480) [C8 (wz CL)]
                 /\ rw_cells psegs m' (bv_unsigned s1 + 32) [C8 (wz C)]
                 /\ rw_cells psegs m' (shad F0 + 56) [C1 (Z_to_bv 8 0)]
                 /\ rw_cells psegs m' (shad F0 + 60) [C1 (Z_to_bv 8 0)]
                 /\ munch [(F0 + 448, F0 + 456); (F0 + 480, F0 + 488); (bv_unsigned s1 + 32, bv_unsigned s1 + 40); ((shad F0 + 56), (shad F0 + 57)); ((shad F0 + 60), (shad F0 + 61))] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz U) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) (wz C) (wz (F0 + 416)) s6 (wz SHB) (wz N) (wz P) (wz (F0 + 448)) s11 t3 t4 t5 t6)
          F (wz (lmb_ret_x2)) fc None m (seg_rom psegs)).

Theorem lmb_w4_proof : lmb_w4_stmt.
Proof.
  unfold lmb_w4_stmt, lmb_ret_x2, lmb_ret_u2, lmb_uncompress2. intros until CL.
  intros G NP HU HC HCL R40 R416 W448 W480 W32 S56 S60 MI.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(F0 + 448, F0 + 456); (F0 + 480, F0 + 488); (bv_unsigned s1 + 32, bv_unsigned s1 + 40); ((shad F0 + 56), (shad F0 + 57)); ((shad F0 + 60), (shad F0 + 61))]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 13 zsl.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|].
  split; [first [eassumption | (repeat match goal with L := zhandle _ |- _ => unfold L in * end; cbv [cell_upd csize Nat.eqb Nat.sub] in *; eassumption)]|].
  split; [first [eassumption | (repeat match goal with L := zhandle _ |- _ => unfold L in * end; cbv [cell_upd csize Nat.eqb Nat.sub] in *; eassumption)]|].
  split; [first [eassumption | (repeat match goal with L := zhandle _ |- _ => unfold L in * end; cbv [cell_upd csize Nat.eqb Nat.sub] in *; eassumption)]|].
  split; [first [eassumption | (repeat match goal with L := zhandle _ |- _ => unfold L in * end; cbv [cell_upd csize Nat.eqb Nat.sub] in *; eassumption)]|].
  split; [first [eassumption | (repeat match goal with L := zhandle _ |- _ => unfold L in * end; cbv [cell_upd csize Nat.eqb Nat.sub] in *; eassumption)]|].
  split; [first [eassumption | (repeat match goal with L := zhandle _ |- _ => unfold L in * end; cbv [cell_upd csize Nat.eqb Nat.sub] in *; eassumption)]|].
  eassumption.
Qed.

(** Segment W5c: uncompress2 returned Z_OK with dlen = len and slen = CL, len > 0: on to memcmp(U, data, len). *)
Definition lmb_w5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P U CL : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    1 <= N ->
    0 <= CL < 2 ^ 64 ->
    ro_cells psegs m (F0 + 448) [C8 (wz N)] ->
    ro_cells psegs m (F0 + 480) [C8 (wz CL)] ->
    ro_cells psegs m (F0 + 416) [C8 (wz CL)] ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_mc) sp gp tp t0 t1 t2 s0 s1 (wz U) (wz P) (wz N) a3 a4 a5 a6 a7 (wz U) (wz (shad F0)) s4 (wz (F0 + 416)) (wz (F0 + 480)) (wz SHB) (wz N) (wz P) (wz (F0 + 448)) s11 t3 t4 t5 t6)
          F (wz (lmb_memcmp)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) (wz (shad F0)) s4 (wz (F0 + 416)) (wz (F0 + 480)) (wz SHB) (wz N) (wz P) (wz (F0 + 448)) s11 t3 t4 t5 t6)
          F (wz (lmb_ret_u2)) fc None m (seg_rom psegs)).

Theorem lmb_w5c_proof : lmb_w5c_stmt.
Proof.
  unfold lmb_w5c_stmt, lmb_ret_u2, lmb_ret_mc, lmb_memcmp. intros until CL.
  intros G NP HN HCL R448 R480 R416. unfold lmb_np in NP. destruct NP as (NP1 & NP2 & NP3).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zsl. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zsl. zsl. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zsl. zsl. zsl. zsl.
  apply evt_done. reflexivity.
Qed.

(** Segment W5z: as W5c with len = 0: no bytes to compare; on to free(U). *)
Definition lmb_w5z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 P U CL : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    0 <= P < 2 ^ 64 ->
    0 <= CL < 2 ^ 64 ->
    ro_cells psegs m (F0 + 448) [C8 (wz 0)] ->
    ro_cells psegs m (F0 + 480) [C8 (wz CL)] ->
    ro_cells psegs m (F0 + 416) [C8 (wz CL)] ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_f1) sp gp tp t0 t1 t2 s0 s1 (wz U) (wz CL) a2 a3 a4 a5 a6 a7 (wz U) (wz (shad F0)) s4 (wz (F0 + 416)) (wz (F0 + 480)) (wz SHB) (wz 0) (wz P) (wz (F0 + 448)) s11 t3 t4 t5 t6)
          F (wz (rtb_free)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) (wz (shad F0)) s4 (wz (F0 + 416)) (wz (F0 + 480)) (wz SHB) (wz 0) (wz P) (wz (F0 + 448)) s11 t3 t4 t5 t6)
          F (wz (lmb_ret_u2)) fc None m (seg_rom psegs)).

Theorem lmb_w5z_proof : lmb_w5z_stmt.
Proof.
  unfold lmb_w5z_stmt, lmb_ret_u2, lmb_ret_f1, rtb_free. intros until CL.
  intros G HP HCL R448 R480 R416. unfold lmb_np in *.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zsl. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zsl. zsl. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [ | exfalso; lia ].
  zsl. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W6: memcmp returned 0 (the round trip is exact): on to free(U). *)
Definition lmb_w6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P U : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_f1) sp gp tp t0 t1 t2 s0 s1 (wz U) a1 a2 a3 a4 a5 a6 a7 (wz U) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_free)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_mc)) fc None m (seg_rom psegs)).

Theorem lmb_w6_proof : lmb_w6_stmt.
Proof.
  unfold lmb_w6_stmt, lmb_ret_f1, lmb_ret_mc, rtb_free. intros until U.
  intros G NP. unfold lmb_np in NP.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zsl. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W7: the first free returned: on to free(C), C read from slot 32. *)
Definition lmb_w7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P C : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    ro_cells psegs m (bv_unsigned s1 + 32) [C8 (wz C)] ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_f2) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_free)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_f1)) fc None m (seg_rom psegs)).

Theorem lmb_w7_proof : lmb_w7_stmt.
Proof.
  unfold lmb_w7_stmt, lmb_ret_f1, lmb_ret_f2, rtb_free. intros until C.
  intros G NP R32. unfold lmb_np in NP.
  zsl. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W8: the second free returned: the shadow of the three call cells (frame + 416 / 448 / 480) poisoned, s2 =
    the run (frame + 32, slot 80), s9 = data (slot 128), the shadow of the run record (frame + 32 .. + 352) cleared;
    on to run_init(r, plan) with r = frame + 32, plan = frame + 1072. *)
Definition lmb_w8_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word) (x52 x56 x60 : byte) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    ro_cells psegs m (bv_unsigned s1 + 128) [C8 (wz P)] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz ((F0 + 32)))] ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz ((F0 + 1072)))] ->
    rw_cells psegs m (shad F0 + 52) [C1 x52] ->
    rw_cells psegs m (shad F0 + 56) [C1 x56] ->
    rw_cells psegs m (shad F0 + 60) [C1 x60] ->
    rw_cells psegs m (shad F0 + 4) [CB 40 jk] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem), ms' = (MS (mkR (wz lmb_ret_ri) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz ((F0 + 1072))) a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_run_init_entry)) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' (shad F0 + 52) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 56) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 60) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 4) [CB 40 (U_run_init.zb 40)]
                 /\ munch [((shad F0 + 52), (shad F0 + 53)); ((shad F0 + 56), (shad F0 + 57)); ((shad F0 + 60), (shad F0 + 61)); ((shad F0 + 4), (shad F0 + 44))] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) s9 s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_f2)) fc None m (seg_rom psegs)).

Theorem lmb_w8_proof : lmb_w8_stmt.
Proof.
  unfold lmb_w8_stmt, lmb_ret_f2, rtb_run_init_entry, lmb_ret_ri. intros until P.
  intros G NP C128 C80 C88 W52 X56 X60 JK MI.
  unfold lmb_np in NP. destruct NP as (NP1 & NP2 & NP3).
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [((shad F0 + 52), (shad F0 + 53)); ((shad F0 + 56), (shad F0 + 57)); ((shad F0 + 60), (shad F0 + 61)); ((shad F0 + 4), (shad F0 + 44))]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct G7 as [G7 | G7].
  all: do 6 zsl.
  all: do 40 zsl.
  all: zsl; zsl; zsl.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: repeat match goal with |- _ /\ _ => split; [eassumption|] end.
  all: split; [ match goal with H : rw_cells psegs ?mm ?a (C1 _ :: _) |- rw_cells psegs ?mm ?a [CB 40 _] =>
           let HM := fresh "HM" in
           pose proof (rw_cells_merge psegs mm a [] _ [] ltac:(rewrite app_nil_r; exact H)) as HM; exact HM end | ].
  all: repeat match goal with |- _ /\ _ => split; [eassumption|] end.
  all: first [ eassumption | match goal with |- ?g => fail 0 "W8REM" end ].
Qed.

(** [lmb_zs_munch] / [lmb_zs_conv] over any munch list (the v6 loop's first segment writes two ranges) *)
Lemma lmb_zs_munchW : forall (m m1 : mem) W A (b : byte), munch W m m1 -> outside W A -> 0 <= A -> A < 2 ^ 64 ->
  ro_cells psegs m A [C1 b] -> ro_cells psegs m1 A [C1 b].
Proof.
  intros m m1 W A b MU D H0 H1 [Wf B]. split; [exact Wf|].
  destruct B as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  assert (E : m1 (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply MU. cbn in Hi. assert (i = 0)%nat by lia. subst. rewrite Z.add_0_r, wa_unsigned by lia. exact D. }
  rewrite E. exact B2.
Qed.
Lemma lmb_zs_convW : forall (m m1 : mem) W A (b : byte) E, munch W m m1 ->
  outside W (shad A) -> 0 <= shad A -> shad A < 2 ^ 64 -> E = A ->
  ro_cells psegs m (shad A) [C1 b] -> ro_cells psegs m1 (Z.shiftr E 3 + SHB) [C1 b].
Proof.
  intros m m1 W A b E MU D H0 H1 HE R.
  assert (X : Z.shiftr E 3 + SHB = shad A).
  { rewrite Z.shiftr_div_pow2 by lia. unfold shad. change (2 ^ 3) with 8. rewrite HE. reflexivity. }
  rewrite X. eapply lmb_zs_munchW; eauto.
Qed.
Ltac lmb_out := cbn [outside]; repeat (split; [intros ?; unfold shad, SHB in *; lia|]); exact I.

(** Segment W9l: run_init returned, len > 0: r.exp = data, r.exp_n = len; slot 48 takes the frame, the loop starts
    (k = s10 = 0, off = s11 = 0, finished = s5 = 0, s6 = (data <> 0), s4 = 4); its first step reads d[0] (checked
    against its shadow), on to deflate_step(r, data, piece, flush, d[0].out). *)
Definition lmb_w9l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 xe xn x48 : word) (b5 : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P ND FLAST DIN DOUT DFL : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    1 <= N ->
    1 <= ND <= 8 ->
    0 <= FLAST <= 1 ->
    rw_cells psegs m (F0 + 296) [C8 xe; C8 xn] ->
    rw_cells psegs m (bv_unsigned s1 + 48) [C8 x48] ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz ((F0 + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz ((F0 + 32)))] ->
    ro_cells psegs m (bv_unsigned s1 + 72) [C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 64) [C8 (wz (2 ^ 64 - 1 - (F0 + 1120)))] ->
    ro_cells psegs m ((F0 + 1072) + 32) [C4 (wz FLAST); C4 (wz ND)] ->
    ro_cells psegs m (F0 + 1120) [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    zshR psegs m (F0 + 1120) 1 ->
    zshR psegs m ((F0 + 1120) + 8) 1 ->
    ro_cells psegs m (shad ((F0 + 1120) + 16)) [C1 b5] ->
    lmb_chk4 b5 ((F0 + 1120) + 16) ->
    0 <= DIN < 2 ^ 64 ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a5' a6' : word) (m' : mem), ms' = (MS (mkR (wz lmb_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz (P + 0)) (wz (lmb_piece N 0 DIN)) (wz (lmb_flush FLAST N 0 DIN DFL)) (wz DOUT) a5' a6' a7 (wz (lmb_flush FLAST N 0 DIN DFL)) (wz (shad F0)) (wz 4) (wz 0) (wz (Z.b2z (negb (P =? 0)))) (wz SHB) (wz N) (wz P) (wz 0) (wz (lmb_piece N 0 DIN + 0)) t3 t4 t5 t6)
          F (wz (rtb_deflate_step_entry)) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' (F0 + 296) [C8 (wz P); C8 (wz N)]
                 /\ rw_cells psegs m' (bv_unsigned s1 + 48) [C8 (wz F0)]
                 /\ munch [(F0 + 296, F0 + 312); (bv_unsigned s1 + 48, bv_unsigned s1 + 56)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz F0) t3 t4 t5 t6)
          F (wz (lmb_ret_ri)) fc None m (seg_rom psegs)).

Definition lmb_chkf_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p X FL Y : Z) (b : byte),
    0 <= p -> p + 1 < 2 ^ 64 -> p mod 8 = 0 -> 0 <= X -> X + 36 < 2 ^ 64 ->
    ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> lmb_chk4 b p ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz X)] -> ro_cells psegs m (X + 32) [C4 (wz FL); C4 (wz Y)] ->
    evt psegs (fun ms' => exists a5' a6' : word, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz p) (sx32 (wz FL)) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz lmb_chk1) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz p) (wz (Z.shiftr p 3 + SHB)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz lmb_chk0) fc None m (seg_rom psegs)).

Local Ltac lmb_lit_if :=
  match goal with |- context [if ?c then _ else _] => let v := eval vm_compute in c in change c with v end; cbv iota.

Local Ltac lmb_nzcase b Ek KK KH Hp8 :=
  lazymatch type of KK with _ = ?n =>
    assert (b = Z_to_bv 8 n) by (apply bv_eq; rewrite <- Ek, KK; reflexivity); subst b end;
  zsl; zstep; zstep; zstep; lmb_lit_if;
  zstep; zstep; zstep; if_cases KH; zify_cond KH;
  [ apply evt_done; do 2 eexists; reflexivity
  | exfalso; rewrite ?UU_rt_cur.land7_mod8 in KH by lia; rewrite ?Hp8 in KH; rewrite ?signed_small in KH by lia; lia ].

Lemma lmb_chkf : lmb_chkf_stmt.
Proof.
  unfold lmb_chkf_stmt, lmb_chk0, lmb_chk1. intros until b. intros Hp Hp1 Hp8 HX HX1 SB CHK C88 CFL.
  unfold lmb_chk4 in CHK. destruct CHK as [B0 | (B1 & B2)].
  - assert (EB : b = Z_to_bv 8 0) by (apply bv_eq; rewrite B0; reflexivity). subst b.
    zsl. zstep. zstep. zstep. lmb_lit_if.
    apply evt_done. do 2 eexists. reflexivity.
  - rewrite Hp8 in B2. remember (bv_unsigned b) as k eqn:Ek.
    assert (KK : k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31 \/ k = 32 \/ k = 33 \/ k = 34 \/ k = 35 \/ k = 36 \/ k = 37 \/ k = 38 \/ k = 39 \/ k = 40 \/ k = 41 \/ k = 42 \/ k = 43 \/ k = 44 \/ k = 45 \/ k = 46 \/ k = 47 \/ k = 48 \/ k = 49 \/ k = 50 \/ k = 51 \/ k = 52 \/ k = 53 \/ k = 54 \/ k = 55 \/ k = 56 \/ k = 57 \/ k = 58 \/ k = 59 \/ k = 60 \/ k = 61 \/ k = 62 \/ k = 63 \/ k = 64 \/ k = 65 \/ k = 66 \/ k = 67 \/ k = 68 \/ k = 69 \/ k = 70 \/ k = 71 \/ k = 72 \/ k = 73 \/ k = 74 \/ k = 75 \/ k = 76 \/ k = 77 \/ k = 78 \/ k = 79 \/ k = 80 \/ k = 81 \/ k = 82 \/ k = 83 \/ k = 84 \/ k = 85 \/ k = 86 \/ k = 87 \/ k = 88 \/ k = 89 \/ k = 90 \/ k = 91 \/ k = 92 \/ k = 93 \/ k = 94 \/ k = 95 \/ k = 96 \/ k = 97 \/ k = 98 \/ k = 99 \/ k = 100 \/ k = 101 \/ k = 102 \/ k = 103 \/ k = 104 \/ k = 105 \/ k = 106 \/ k = 107 \/ k = 108 \/ k = 109 \/ k = 110 \/ k = 111 \/ k = 112 \/ k = 113 \/ k = 114 \/ k = 115 \/ k = 116 \/ k = 117 \/ k = 118 \/ k = 119 \/ k = 120 \/ k = 121 \/ k = 122 \/ k = 123 \/ k = 124 \/ k = 125 \/ k = 126 \/ k = 127) by lia. clear B1 B2.
    repeat (destruct KK as [KK | KK]; [ lmb_nzcase b Ek KK KH Hp8 | ]); lmb_nzcase b Ek KK KH Hp8.
Qed.

Lemma lmb_snezP : forall P : Z, 0 <= P -> (0 <? P) = negb (P =? 0).
Proof. intros P H. destruct (Z.eqb_spec P 0); [subst; reflexivity|]. apply Z.ltb_lt. lia. Qed.

Local Ltac lmb_if9 :=
  repeat match goal with
         | |- context [if true then ?a else ?b] => change (if true then a else b) with a
         | |- context [if false then ?a else ?b] => change (if false then a else b) with b
         end.

Theorem lmb_w9l_proof : lmb_w9l_stmt.
Proof.
  unfold lmb_w9l_stmt, lmb_ret_ri, lmb_ret_ds, rtb_deflate_step_entry. intros until DFL.
  intros G NP RN RND RFL CEX C48 C88 C80 C72 C64 CFD CD ZA ZB SB5 CHK RDI RDO RDF MI.
  unfold lmb_np in NP. destruct NP as (NP1 & NP2 & NP3).
  pose proof (munch_refl [(F0 + 296, F0 + 312); (bv_unsigned s1 + 48, bv_unsigned s1 + 56)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (ZA2 : lmb_keep (ro_cells psegs m (shad (F0 + 1120)) [C1 z8])).
  { split; [ first [ reflexivity | easy | (cbn; tauto) | repeat constructor ] | exact ZA ]. }
  assert (ZB2 : lmb_keep (ro_cells psegs m (shad (F0 + 1120 + 8)) [C1 z8])).
  { split; [ first [ reflexivity | easy | (cbn; tauto) | repeat constructor ] | exact ZB ]. }
  clear ZA ZB.
  assert (SB5k : lmb_keep (ro_cells psegs m (shad (F0 + 1120 + 16)) [C1 b5])) by exact SB5.
  clear SB5.
  replace (F0 + 1072 + 32) with (F0 + 1104) in CFD by lia.
  zsl. zsl. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zsl.
  do 5 zstep.
  do 3 zstep. rewrite (lmb_nd_ne ND) by lia. cbv iota.
  do 3 zstep. rewrite (lmb_ltu_remu9 0 ND) by lia. cbn [negb]. cbv iota.
  do 5 zstep.
  rewrite (lmb_remu0 ND) by lia.
  rewrite ?Z.shiftl_0_l, ?Z.add_0_r, ?Z.sub_0_r, ?Z.add_0_l, ?Z.sub_0_l.
  rewrite lmb_ltu_zero. cbv iota.
  zstep. zstep.
  rewrite ?Z.add_0_l, ?Z.add_0_r, lmb_ltu_self. cbv iota.
  do 3 zstep.
  rewrite (lmb_bvz_ne P) by lia. cbv iota.
  do 4 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ZA3 : ro_cells psegs mm (Z.shiftr ((F0 + 1120) mod 18446744073709551616) 3 + SHB) [C1 z8])
      by (eapply lmb_zs_convW; [exact MU | | | | | exact ZA2 ]; [lmb_out | ..]; unfold shad, SHB in *; try rewrite Z.mod_small; lia);
    assert (ZA4 : ro_cells psegs mm (Z.shiftr (F0 + 1120) 3 + SHB) [C1 z8])
      by (eapply lmb_zs_convW; [exact MU | | | | | exact ZA2 ]; [lmb_out | ..]; unfold shad, SHB in *; lia)
  end.
  zsl. zstep.
  change (negb (bv_eqb (wz 0) (wz 0))) with false. cbv iota.
  zstep. zstep. zstep.
  if_cases KM; zify_cond KM; [|zstep].
  all: do 3 zstep.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (CFD0 : ro_cells psegs mm (F0 + 1072 + 32) [C4 (wz FLAST); C4 (wz ND)]) by (replace (F0 + 1072 + 32) with (F0 + 1104) by lia; eassumption) end.
  all: pose proof lmb_chkf as CF; unfold lmb_chkf_stmt, lmb_chk0, lmb_chk1 in CF.
  all: assert (HD8 : (F0 + 1136) mod 8 = 0) by
         (assert (EF : F0 = 32 * (F0 / 32)) by (pose proof (Z.div_mod F0 32 ltac:(lia)); lia);
          replace (F0 + 1136) with ((4 * (F0 / 32) + 142) * 8) by lia; apply Z.mod_mul; lia).
  all: assert (CHK' : lmb_chk4 b5 (F0 + 1136)) by (replace (F0 + 1136) with (F0 + 1120 + 16) by lia; exact CHK).
  all: eapply evt_cut; [ eapply CF with (X := F0 + 1072) (FL := FLAST) (Y := ND);
         [ lia | lia | exact HD8 | lia | lia
         | (eapply (lmb_zs_convW _ _ _ (F0 + 1120 + 16)); [exact MU | lmb_out | | | lia | exact SB5k]; unfold shad, SHB in *; lia)
         | exact CHK' | eassumption | exact CFD0 ] | ].
  all: intros ms' (a5' & a6' & ->).
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (ZB3 : ro_cells psegs mm (Z.shiftr (F0 + 1128) 3 + SHB) [C1 z8])
           by (eapply (lmb_zs_convW _ _ _ (F0 + 1120 + 8)); [exact MU | lmb_out | | | lia | exact ZB2]; unfold shad, SHB in *; lia);
         assert (ZB4 : ro_cells psegs mm (Z.shiftr (F0 + 1120 + 8) 3 + SHB) [C1 z8])
           by (eapply (lmb_zs_convW _ _ _ (F0 + 1120 + 8)); [exact MU | lmb_out | | | lia | exact ZB2]; unfold shad, SHB in *; lia) end.
  all: zstep; zstep; zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia; rewrite ?unsigned_lit by lia.
  all: rewrite ?(lm_snez FLAST RFL).
  all: match goal with |- context [Z.lxor ?X ?Y <? 1] => rewrite (lm_seqz_xor X Y) by lia end.
  all: zstep; rewrite ?lm_land_b2z.
  all: match goal with |- context [Z.b2z (?c1 && ?c2)] => destruct (c1 && c2) eqn:EC end; cbn [Z.b2z].
  all: zstep; if_cases KG; zify_cond KG; try (exfalso; lia).
  all: match type of EC with _ = true => zstep | _ = false => zstep; zstep end.
  all: zstep; zstep; zstep.
  all: zsl.
  all: zstep; change (negb (bv_eqb (wz 0) (wz 0))) with false; cbv iota.
  all: zsl.
  all: zstep; zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: unfold lmb_flush, lmb_piece.
  all: first [ rewrite (Z.min_r (N - 0) DIN) by lia | rewrite (Z.min_l (N - 0) DIN) by lia ].
  all: rewrite ?(lm_snez FLAST RFL).
  all: match type of EC with negb (?f =? 0) && ?c3 = _ => match goal with |- context [negb (f =? 0) && ?c2] => replace c2 with c3 by (f_equal; lia) end end; rewrite EC; lmb_if9.
  all: rewrite (lmb_snezP P) by lia.
  all: apply evt_done; do 3 eexists; split; [ first [ reflexivity | (rewrite ?Z.add_0_r, ?Z.sub_0_r; reflexivity) | match goal with |- ?g => fail 0 "FIN" end ] | ].
  all: split; [eassumption|]. all: split; [eassumption|]. all: split; [eassumption|]. all: split; eassumption.
Qed.

(** Segment W10l: the loop's deflate_step returned (its answer is not looked at in whole-file mode): finished |=
    (flush = Z_FINISH), k + 1, off = the new offset OFF; data remains (OFF < len): the next step reads
    d[(k + 1) mod nd] (= D, checked against its shadow), on to deflate_step(r, data + OFF, piece, flush, d.out). *)
Definition lmb_w10l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (b5 : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P K S6 FLUSH OFF ND FLAST D DIN DOUT DFL : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    1 <= P ->
    1 <= ND <= 8 ->
    0 <= FLAST <= 1 ->
    0 <= K < 2 ^ 62 ->
    0 <= S6 <= 1 ->
    0 <= FLUSH < 2 ^ 31 ->
    0 < OFF < N ->
    D = F0 + 1120 + 24 * ((K + 1) mod ND) ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz ((F0 + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz ((F0 + 32)))] ->
    ro_cells psegs m (bv_unsigned s1 + 72) [C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 64) [C8 (wz (2 ^ 64 - 1 - (F0 + 1120)))] ->
    ro_cells psegs m ((F0 + 1072) + 32) [C4 (wz FLAST); C4 (wz ND)] ->
    ro_cells psegs m (D) [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    zshR psegs m (D) 1 ->
    zshR psegs m ((D) + 8) 1 ->
    ro_cells psegs m (shad ((D) + 16)) [C1 b5] ->
    lmb_chk4 b5 ((D) + 16) ->
    0 <= DIN < 2 ^ 64 ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    evt psegs (fun ms' => exists (a5' a6' : word), ms' = (MS (mkR (wz lmb_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz (P + OFF)) (wz (lmb_piece N OFF DIN)) (wz (lmb_flush FLAST N OFF DIN DFL)) (wz DOUT) a5' a6' a7 (wz (lmb_flush FLAST N OFF DIN DFL)) (wz (shad F0)) (wz 4) (wz (lmb_s6 FLUSH S6)) (wz 1) (wz SHB) (wz N) (wz P) (wz (K + 1)) (wz ((lmb_piece N OFF DIN) + OFF)) t3 t4 t5 t6)
          F (wz (rtb_deflate_step_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (shad F0)) (wz 4) (wz S6) (wz 1) (wz SHB) (wz N) (wz P) (wz K) (wz OFF) t3 t4 t5 t6)
          F (wz (lmb_ret_ds)) fc None m (seg_rom psegs)).

Lemma lmb_ltu_lt : forall X Y : Z, 0 <= X -> X < Y -> Y < 2 ^ 64 -> bv_ltu (wz X) (wz Y) = true.
Proof. intros X Y H1 H2 H3. unfold bv_ltu. apply Z.ltb_lt. rewrite !unsigned_lit by lia. lia. Qed.

Lemma lmb_bvz_ne1 : forall X : Z, 1 <= X -> bv_eqb (Z_to_bv 64 (Z.lxor 1 (Z.b2z (X <? 1)))) (Z_to_bv 64 0) = false.
Proof.
  intros X HX. destruct (Z.ltb_spec X 1); [lia|]. vm_compute. reflexivity.
Qed.

Local Ltac lmb_if :=
  repeat match goal with
         | |- context [if true then ?a else ?b] => change (if true then a else b) with a
         | |- context [if false then ?a else ?b] => change (if false then a else b) with b
         end.

Theorem lmb_w10l_proof : lmb_w10l_stmt.
Proof.
  unfold lmb_w10l_stmt, lmb_ret_ds, rtb_deflate_step_entry, lmb_s6. intros until DFL.
  intros G NP RP RND RFL RK RS6 RFU ROFF HD C88 C80 C72 C64 CFD CD ZA ZB SB5 CHK RDI RDO RDF.
  unfold lmb_np in NP. destruct NP as (NP1 & NP2 & NP3).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  replace (F0 + 1072 + 32) with (F0 + 1104) in CFD by lia.
  zstep. if_cases KA; zify_cond KA; [| zstep].
  all: zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 3 zstep; rewrite (lmb_nd_ne ND) by lia; cbv iota.
  all: do 3 zstep; rewrite (lmb_ltu_remu9 (K + 1) ND) by lia; cbn [negb]; cbv iota.
  all: do 5 zstep.
  all: rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  all: rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  all: if_cases KC; zify_cond KC; [exfalso; lia|].
  all: zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; zstep; zstep.
  all: rewrite (lmb_bvz_ne1 (OFF + P)) by lia; cbv iota.
  all: zstep; zstep; rewrite <- HD.
  all: zstep; zstep.
  all: zsl.
  all: zstep; change (negb (bv_eqb (wz 0) (wz 0))) with false; cbv iota.
  all: zsl. all: zstep. all: zstep.
  all: if_cases KF; zify_cond KF; [| zstep].
  all: zstep; zstep; zstep.
  all: assert (SB5c : ro_cells psegs m (Z.shiftr (D + 16) 3 + SHB) [C1 b5])
         by (rewrite Z.shiftr_div_pow2 by lia; exact SB5).
  all: assert (HD8 : (D + 16) mod 8 = 0) by
         (assert (EF : F0 = 32 * (F0 / 32)) by (pose proof (Z.div_mod F0 32 ltac:(lia)); lia);
          replace (D + 16) with ((4 * (F0 / 32) + 142 + 3 * ((K + 1) mod ND)) * 8) by lia; apply Z.mod_mul; lia).
  all: assert (CFD0 : ro_cells psegs m (F0 + 1072 + 32) [C4 (wz FLAST); C4 (wz ND)]) by (replace (F0 + 1072 + 32) with (F0 + 1104) by lia; exact CFD).
  all: pose proof lmb_chkf as CF; unfold lmb_chkf_stmt, lmb_chk0, lmb_chk1 in CF.
  all: eapply evt_cut; [ eapply CF with (X := F0 + 1072) (FL := FLAST) (Y := ND); [lia | lia | exact HD8 | lia | lia | exact SB5c | exact CHK | exact C88 | exact CFD0] | ].
  all: intros ms' (a5' & a6' & ->).
  all: zstep; zstep; zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia; rewrite ?unsigned_lit by lia.
  all: rewrite ?(lm_snez FLAST RFL).
  all: match goal with |- context [Z.lxor ?X ?Y <? 1] => rewrite (lm_seqz_xor X Y) by lia end.
  all: zstep; rewrite ?lm_land_b2z.
  all: match goal with |- context [Z.b2z (?c1 && ?c2)] => destruct (c1 && c2) eqn:EC end; cbn [Z.b2z].
  all: zstep; if_cases KG; zify_cond KG; try (exfalso; lia).
  all: match type of EC with _ = true => zstep | _ = false => zstep; zstep end.
  all: zstep; zstep; zstep.
  all: zsl.
  all: zstep; change (negb (bv_eqb (wz 0) (wz 0))) with false; cbv iota.
  all: zsl.
  all: zstep; zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: unfold lmb_flush, lmb_piece.
  all: try rewrite (Z.min_r (N - OFF) DIN) by lia; try rewrite (Z.min_l (N - OFF) DIN) by lia.
  all: rewrite ?(lm_snez FLAST RFL).
  all: rewrite EC; lmb_if.
  all: destruct (Z.eqb_spec FLUSH 4); try (exfalso; lia); lmb_if.
  all: apply evt_done; do 2 eexists; first [ reflexivity | (replace (OFF + P) with (P + OFF) by lia; reflexivity) ].
Qed.

(** Segment W10f: as W10l with the data used up (OFF = len) and no Z_FINISH sent yet: s11 / s2 reloaded (the frame,
    the run); the closing step reads d[(k + 1) mod nd].out (checked against its shadow), on to deflate_step(r,
    data + len, 0, Z_FINISH, d.out). *)
Definition lmb_w10f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P K FLUSH ND DOUT : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    1 <= N ->
    1 <= P ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 62 ->
    0 <= FLUSH < 2 ^ 31 ->
    FLUSH <> 4 ->
    0 <= DOUT < 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz ((F0 + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz ((F0 + 32)))] ->
    ro_cells psegs m (bv_unsigned s1 + 72) [C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz F0)] ->
    ro_cells psegs m ((F0 + 1072) + 36) [C4 (wz ND)] ->
    ro_cells psegs m (F0 + 24 * ((K + 1) mod ND) + 1128) [C8 (wz DOUT)] ->
    zshR psegs m (F0 + 24 * ((K + 1) mod ND) + 1128) 1 ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_dsf) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz (P + N)) (wz 0) (wz 4) (wz DOUT) a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) (wz 4) (wz 0) (wz 1) (wz SHB) (wz N) (wz P) (wz (K + 1)) (wz F0) t3 t4 t5 t6)
          F (wz (rtb_deflate_step_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (shad F0)) (wz 4) (wz 0) (wz 1) (wz SHB) (wz N) (wz P) (wz K) (wz N) t3 t4 t5 t6)
          F (wz (lmb_ret_ds)) fc None m (seg_rom psegs)).

Theorem lmb_w10f_proof : lmb_w10f_stmt.
Proof.
  unfold lmb_w10f_stmt, lmb_ret_ds, lmb_ret_dsf, rtb_deflate_step_entry. intros until DOUT.
  intros G NP RN RP RND RK RFU RF4 RDO C88 C80 C72 C48 C36 C952 ZS.
  unfold lmb_np in NP. destruct NP as (NP1 & NP2 & NP3).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zsl. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. rewrite lmb_ltu_self. cbv iota.
  zstep. zstep. zstep. zstep.
  change (bv_eqb (wz 0) (wz 0)) with true. cbv iota.
  zstep. zstep.
  rewrite (lmb_ltu_add P N) by lia. cbv iota.
  do 4 zstep.
  rewrite (lmb_bvz_ne2 P (P + N)) by lia. cbv iota.
  replace (F0 + 1072 + 36) with (F0 + 1108) in C36 by lia.
  do 3 zstep. rewrite (lmb_nd_ne ND) by lia. cbv iota.
  do 3 zstep. rewrite (lmb_ltu_remuK (K + 1) ND) by lia. cbv iota.
  do 8 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  zsl. zstep.
  change (negb (bv_eqb (wz 0) (wz 0))) with false. cbv iota.
  replace (F0 + 1120 + 24 * ((K + 1) mod ND) + 8) with (F0 + 24 * ((K + 1) mod ND) + 1128) by lia.
  do 5 zstep.
  rewrite ?Z.add_0_r.
  apply evt_done. reflexivity.
Qed.


(** Segment W10s: as W10l with the data used up and Z_FINISH already sent: s11 / s2 reloaded; on to stream_done(r, len). *)
Definition lmb_w10s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s6 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P K S6 FLUSH : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    1 <= N ->
    0 <= K < 2 ^ 62 ->
    0 <= S6 <= 1 ->
    0 <= FLUSH < 2 ^ 31 ->
    lmb_s6 FLUSH S6 = 1 ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz ((F0 + 32)))] ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz F0)] ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_sd) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz N) a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) (wz 4) (wz 1) s6 (wz SHB) (wz N) (wz P) (wz (K + 1)) (wz F0) t3 t4 t5 t6)
          F (wz (rtb_stream_done_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (shad F0)) (wz 4) (wz S6) s6 (wz SHB) (wz N) (wz P) (wz K) (wz N) t3 t4 t5 t6)
          F (wz (lmb_ret_ds)) fc None m (seg_rom psegs)).

Lemma lmb_s6_neq : forall F S, F <> 4 -> lmb_s6 F S = 1 -> S = 1.
Proof. intros F S H E. unfold lmb_s6 in E. destruct (Z.eqb_spec F 4); [exfalso; lia | exact E]. Qed.

Theorem lmb_w10s_proof : lmb_w10s_stmt.
Proof.
  unfold lmb_w10s_stmt, lmb_ret_ds, lmb_ret_sd, rtb_stream_done_entry, lmb_s6. intros until FLUSH.
  intros G NP RN RK RS6 RFU E6 C80 C48.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [| zstep].
  all: zstep; zstep; rewrite lmb_ltu_self; cbv iota; zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [exfalso; first [lia | (destruct (Z.eqb_spec FLUSH 4); lia)] |].
  1: destruct (Z.eqb_spec FLUSH 4); [exfalso; lia|]; subst S6.
  all: do 4 zstep.
  all: apply evt_done; reflexivity.
Qed.

(** Segment W9z: run_init returned, len = 0: r.exp = data, r.exp_n = 0; no loop step (k = s10 = 0); the closing step
    reads d[0].out (checked against its shadow), on to deflate_step(r, data, 0, Z_FINISH, d[0].out). *)
Definition lmb_w9z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 P ND DOUT : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    0 <= P < 2 ^ 64 ->
    1 <= ND <= 8 ->
    0 <= DOUT < 2 ^ 64 ->
    rw_cells psegs m (F0 + 296) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz ((F0 + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz ((F0 + 32)))] ->
    ro_cells psegs m (bv_unsigned s1 + 72) [C8 (wz (F0 + 1120))] ->
    ro_cells psegs m ((F0 + 1072) + 36) [C4 (wz ND)] ->
    ro_cells psegs m (F0 + 1128) [C8 (wz DOUT)] ->
    zshR psegs m (F0 + 1128) 1 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem), ms' = (MS (mkR (wz lmb_ret_dsf) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz P) (wz 0) (wz 4) (wz DOUT) a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz 0) (wz P) (wz 0) s11 t3 t4 t5 t6)
          F (wz (rtb_deflate_step_entry)) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' (F0 + 296) [C8 (wz P); C8 (wz 0)]
                 /\ munch [(F0 + 296, F0 + 312)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz 0) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_ri)) fc None m (seg_rom psegs)).

Lemma lmb_if_f : forall (A : Type) (a b : A), (if false then a else b) = b.
Proof. reflexivity. Qed.

Lemma lmb_ltu_remu : forall ND : Z, 1 <= ND <= 8 ->
  bv_ltu (Z_to_bv 64 7) (mul_div M_REMU (Z_to_bv 64 0) (zx32 (Z_to_bv 64 ND))) = false.
Proof.
  intros ND H. unfold bv_ltu. apply Z.ltb_nlt. rewrite unsigned_lit by lia.
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia. rewrite Z.mod_0_l by lia. lia.
Qed.

Theorem lmb_w9z_proof : lmb_w9z_stmt.
Proof.
  unfold lmb_w9z_stmt, lmb_ret_ri, lmb_ret_dsf, rtb_deflate_step_entry. intros until DOUT.
  intros G RP RND RDO CEX C88 C80 C72 C36 C952 ZS MI.
  pose proof (munch_refl [(F0 + 296, F0 + 312)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (ZS2 : lmb_keep (ro_cells psegs m (shad (F0 + 1128)) [C1 z8])).
  { split; [ first [ reflexivity | easy | (cbn; tauto) | repeat constructor ] | exact ZS ]. }
  clear ZS.
  zsl. zsl. zstep. if_cases KA; zify_cond KA; [| exfalso; lia].
  zstep. zstep. zstep.
  rewrite ?Z.add_0_r, lmb_ltu_self. cbv iota.
  do 4 zstep.
  rewrite (lmb_bvz_ne P) by lia. cbv iota.
  replace (F0 + 1072 + 36) with (F0 + 1108) in C36 by lia.
  do 3 zstep.
  rewrite (lmb_nd_ne ND) by lia. cbv iota.
  do 3 zstep.
  rewrite (lmb_ltu_remu ND) by lia. cbv iota.
  do 8 zstep.
  rewrite (lmb_remu0 ND) by lia.
  rewrite ?Z.shiftl_0_l, ?Z.add_0_r, ?Z.sub_0_r, ?Z.add_0_l, ?Z.sub_0_l.
  assert (ZS3 : ro_cells psegs m1 (Z.shiftr ((F0 + 1128) mod 18446744073709551616) 3 + SHB) [C1 z8]).
  { rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    apply (lmb_zs_munch m m1 (F0 + 296) (F0 + 312)); [exact MU | | | | exact ZS2 ]; unfold shad, SHB in *; lia. }
  zsl. zstep.
  change (negb (bv_eqb (wz 0) (wz 0))) with false. cbv iota.
  try replace (F0 + 1120 + 8) with (F0 + 1128) by lia.
  do 5 zstep.
  rewrite ?Z.add_0_r.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W11: the closing deflate_step returned: on to stream_done(r, len). *)
Definition lmb_w11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_sd) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz N) a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_stream_done_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_dsf)) fc None m (seg_rom psegs)).

Theorem lmb_w11_proof : lmb_w11_stmt.
Proof.
  unfold lmb_w11_stmt, lmb_ret_dsf, lmb_ret_sd, rtb_stream_done_entry. intros until P.
  intros G NP.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W12: stream_done returned, and r.exp_off = len (every expected byte was compared): on to run_end(r, 1). *)
Definition lmb_w12_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    ro_cells psegs m (F0 + 312) [C8 (wz N)] ->
    evt psegs (fun ms' => ms' = (MS (mkR (wz lmb_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz ((F0 + 32))) (wz 1) a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (rtb_run_end_entry)) fc None m (seg_rom psegs)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ((F0 + 32))) (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 s11 t3 t4 t5 t6)
          F (wz (lmb_ret_sd)) fc None m (seg_rom psegs)).

Theorem lmb_w12_proof : lmb_w12_stmt.
Proof.
  unfold lmb_w12_stmt, lmb_ret_sd, lmb_ret_re, rtb_run_end_entry. intros until P.
  intros G NP CEO.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W13: run_end returned: the run record's shadow (frame + 32 .. + 352) and the plan's shadow (frame + 1072
    .. + 1504) poisoned, the frame's sentinel word stored, s10 = the fake-stack frame read back from slot 56; on to
    the frame's release: __asan_set_shadow_00 (196 bytes from s3) when that word is 0, else __asan_stack_free_5
    (1568 bytes at it). *)
Definition lmb_w13_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10 t3 t4 t5 t6 FKw x0 : word) (jk1 jk2 : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N P : Z),
    lmb_geom (bv_unsigned s1) F0 ->
    lmb_np N P ->
    bv_unsigned FKw = 0 \/ FKw = wz F0 ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 FKw] ->
    rw_cells psegs m (shad F0 + 4) [CB 40 jk1] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem), ms' = (MS (mkR (wz (if bv_unsigned FKw =? 0 then lmb_ret_rf else lmb_ret_ff)) sp gp tp t0 t1 t2 s0 s1 (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw) (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) FKw (wz F0) t3 t4 t5 t6)
          F (wz (if bv_unsigned FKw =? 0 then lmb_real_free else lmb_fake_free)) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' (shad F0 + 4) [CB 40 (lmb_fb 40)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lmb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 0x45e0360e)]
                 /\ munch [((shad F0 + 4), (shad F0 + 44)); ((shad F0 + 134), (shad F0 + 188)); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz F0) t3 t4 t5 t6)
          F (wz (lmb_ret_re)) fc None m (seg_rom psegs)).

Local Ltac lmb_cbm :=
  match goal with H : rw_cells psegs ?mm ?a (C1 _ :: _) |- rw_cells psegs ?mm ?a [CB _ _] =>
    let HM := fresh "HM" in
    pose proof (rw_cells_merge psegs mm a [] _ [] ltac:(rewrite app_nil_r; exact H)) as HM; exact HM end.

Theorem lmb_w13_proof : lmb_w13_stmt.
Proof.
  unfold lmb_w13_stmt, lmb_ret_re, lmb_fb, lmb_ret_rf, lmb_ret_ff, lmb_real_free, lmb_fake_free. intros until P.
  intros G NP S9 C56 J1 J2 X0 MI.
  unfold lmb_np in NP. destruct NP as (NP1 & NP2 & NP3).
  unfold lmb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [((shad F0 + 4), (shad F0 + 44)); ((shad F0 + 134), (shad F0 + 188)); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct G7 as [G7 | G7]; destruct G8 as [G8 | G8].
  all: do 41 zsl.
  all: zsl; zsl.
  all: do 54 zsl.
  all: zsl; zsl; zsl.
  all: zstep; if_cases KA; zify_cond KA.
  all: first [ rewrite (proj2 (Z.eqb_eq _ _) KA) | rewrite (proj2 (Z.eqb_neq _ _) KA) | match goal with |- ?g => fail 0 "W13KA" end ].
  all: zstep; zstep; zstep.
  all: apply evt_done; eexists; split; [ first [ reflexivity | match goal with |- ?g => fail 0 "W13EQ" end ] |].
  all: repeat (split; [ first [ eassumption | lmb_cbm ] |]).
  all: first [ eassumption | match goal with |- ?g => fail 0 "W13REM" end ].
Qed.

(** EXTRA (statement only, no Theorem): the return after W13's fake arm. Segment W14f: the fake-stack release returned
    (LLVMFuzzerTestOneInput + 0xc1c): return 0, the saves frame (sp = s0 - 256) released. *)
Definition lmb_w14f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte) (z0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned s0 - 256) -> lo <= bv_unsigned s0 - 256 ->
    rw_cells psegs m (bv_unsigned s0 - 256)
      ([C8 z0; CB 144 jk] ++ lmb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax s0 gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned s0))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmb_ret_ff) fc None m (seg_rom psegs)).

(** EXTRA (statement only): the return after W13's real arm. Segment W14r: the real-stack release (shadow memset)
    returned (LLVMFuzzerTestOneInput + 0xc2c): return 0, the saves frame released. *)
Definition lmb_w14r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte) (z0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned s0 - 256) -> lo <= bv_unsigned s0 - 256 ->
    rw_cells psegs m (bv_unsigned s0 - 256)
      ([C8 z0; CB 144 jk] ++ lmb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax s0 gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned s0))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmb_ret_rf) fc None m (seg_rom psegs)).

Theorem lmb_w14f_proof : lmb_w14f_stmt.
Proof.
  unfold lmb_w14f_stmt, ret_pc, lmb_ret_ff. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  unfold lmb_saved in FR.
  replace (bv_unsigned s0 - 256) with (bv_unsigned s0 + -256) in FR, ST by lia.
  zstep. do 17 zstep.
  release_frame FR ST (bv_unsigned s0).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

Theorem lmb_w14r_proof : lmb_w14r_stmt.
Proof.
  unfold lmb_w14r_stmt, ret_pc, lmb_ret_rf. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  unfold lmb_saved in FR.
  replace (bv_unsigned s0 - 256) with (bv_unsigned s0 + -256) in FR, ST by lia.
  do 17 zstep.
  release_frame FR ST (bv_unsigned s0).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
