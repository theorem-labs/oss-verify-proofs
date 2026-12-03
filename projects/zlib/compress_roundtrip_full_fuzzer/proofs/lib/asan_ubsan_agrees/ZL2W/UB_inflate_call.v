(* ZL2W/UB_inflate_call.v: inflate_call's statements for zlib-compress_roundtrip_full_fuzzer-repro-asanubsan, written by a STATEMENT unit from the frozen plain file U_inflate_call.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file.
   Owner's review (          ,           ): icb_s2fc's post names s6 as the chunk min(e_have - e_off, got) the
   image computes at         (the draft had the shadow offset there, which the image overwrites).
   Restatement r2 (          ,           ): a 4-byte access whose shadow byte is 4 .. 7 (allowed by acc) takes the
   partial-granule check, which leaves (address & 7) + 3 in a scratch register: a6 (pl->ni,        ) and a2 (the
   step's flush,        ) in icb_s1, a4 (the moved flag,        ) in icb_s2m1 / s2fr / s2fc.  Those posts now leave
   that register existential. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA RtKitA2 U_rt_u16 U_rt_piece U_run_init U_inflate_call UU_rt_cur UA_rt_u16 UB_rt_cur UB_run_init.


Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].
Lemma ib_shad : forall a, shad a = Z.shiftr a 3 + SHB.
Proof. intros a. unfold shad. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma ib_land3 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof. intros x Hx. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
(* unit-d (by-hand finish): UBSan's pointer-overflow check `~p < off` (w/I_qck.lxor_ones64's text) *)
Lemma ib_lxor_ones : forall s, 0 <= s < 2^64 -> Z.lxor s 18446744073709551615 = 18446744073709551615 - s.
Proof.
  intros s Hs. change 18446744073709551615 with (Z.ones 64).
  assert (H : Z.land s (Z.lxor s (Z.ones 64)) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.lxor_spec, Z.bits_0.
    destruct (Z.ltb_spec i 64) as [L|L].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit s i); reflexivity.
    - rewrite Z.ones_spec_high by lia. replace (Z.testbit s i) with false; [reflexivity|].
      symmetry. apply Z.bits_above_log2; [lia|]. destruct (Z.eq_dec s 0) as [->|NZ]; [cbn; lia|].
      apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Hs)| apply Z.pow_le_mono_r; lia]. }
  pose proof (Z.add_nocarry_lxor s (Z.lxor s (Z.ones 64)) H) as E.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l in E. rewrite Z.ones_equiv in E |- *. change (2^64) with 18446744073709551616 in *. lia.
Qed.
(* unit-d (by-hand finish): the frame slot sp+0's carved CB 8 as a C8 word; ZL2W/U_cells_conv's cc_cb8 and its three
   byte lemmas, copied here because this file does not load U_cells_conv (and its import block stays as frozen) *)
Lemma ib_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.
Lemma ib_Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (ib_bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.
Lemma ib_le8_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (ib_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8)) with (2^64) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply ib_Z_to_le_bytes_to_Z.
Qed.
Lemma ib_cb8 : forall segs m A pre post bs, rw_cells segs m A (pre ++ CB 8 bs :: post) ->
  rw_cells segs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros segs m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite ib_le8_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Lemma ib_acc8 : forall segs (m : mem) a, 0 <= a -> acc segs m a 8 -> ro_cells segs m (Z.shiftr a 3 + SHB) [C1 z8].
Proof.
  intros segs m a Ha H.
  pose proof (Z.div_mod a 8 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as MB.
  destruct (acc_cell segs m a 8 (7 - a mod 8) H ltac:(lia) ltac:(lia)) as (b & Hb & Hok).
  assert (E : Z.shiftr (a + (7 - a mod 8)) 3 = Z.shiftr a 3).
  { rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace (a + (7 - a mod 8)) with (7 + a / 8 * 8) by lia. rewrite Z.div_add by lia. reflexivity. }
  assert (E7 : (a + (7 - a mod 8)) mod 8 = 7).
  { replace (a + (7 - a mod 8)) with (7 + a / 8 * 8) by lia. rewrite Z.mod_add by lia. reflexivity. }
  rewrite E in Hb. unfold sh_ok in Hok. rewrite E7 in Hok.
  destruct Hok as [H0 | [H1 H2]]; [| lia].
  replace z8 with b; [exact Hb|]. apply bv_eq. rewrite H0. reflexivity.
Qed.
Lemma ib_accmv : forall segs (m : mem) a, 0 <= a -> a mod 4 = 0 -> acc segs m a 4 ->
  exists b, ro_cells segs m (a / 8 + 2147450880) [C1 b] /\
            (b = z8 \/ (0 < bv_unsigned b < 8 /\ a mod 8 + 3 < bv_unsigned b)).
Proof.
  intros segs m a Ha HA H.
  destruct (acc_cell segs m a 4 3 H ltac:(lia) ltac:(lia)) as (b & Hb & Hok). exists b.
  assert (E : Z.shiftr (a + 3) 3 + SHB = a / 8 + 2147450880).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. f_equal. Z.div_mod_to_equations; lia. }
  rewrite E in Hb. split; [exact Hb|]. unfold sh_ok in Hok.
  replace ((a + 3) mod 8) with (a mod 8 + 3) in Hok by (Z.div_mod_to_equations; lia).
  destruct Hok as [H0 | H1]; [left | right; exact H1].
  apply bv_eq. rewrite H0. reflexivity.
Qed.
Ltac kill_ltb K := repeat match type of K with
  | context [?a <? ?b] => first [ replace (a <? b) with true in K by (symmetry; apply Z.ltb_lt; lia)
                                | replace (a <? b) with false in K by (symmetry; apply Z.ltb_ge; lia) ] end;
  cbn in K.
Ltac bbr :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (rewrite UU_rt_cur.land7_mod8 in K by lia; exfalso; lia)
          | (rewrite ib_land3 in K by lia; exfalso; lia)
          | (rewrite ic_zx32_small in K by lia; exfalso; lia)
          | (kill_ltb K; exfalso; first [ discriminate | lia ])
          | (rewrite ib_lxor_ones in K by lia; exfalso; lia)
          | (let T := type of K in idtac "BADBR:" T; fail) ] | ].
(* the walk from inflate's return to the EFD test at        ; SOUT = AOUT decided by [eqcase] *)
Ltac ib_pre :=
  idtac.

(** * inflate_call at         (112-byte frame: slot sp+0, then s11 .. s0, ra), ASan + UBSan build.  Same 11 segments as
    the plain file, cut at the same calls: inflate        , read        , memcmp        .  Sanitizer premises as in
    UB_rt_cur / UB_run_init: UBSan's trapping arms ([unimp] at        ) are excluded by alignment / null / overflow
    premises; ASan's reports (        /         /         /        ) by [zshR] (rt_run's 320 bytes unpoisoned) and
    [acc] on every other cell read, and the shadow bytes read are kept away from the stack and from rt_run.  The slot
    sp+0 is written (with ((r+288) & 7) + 3) only on the streaming paths that go on to read / memcmp. *)

Definition ib_ret1 : Z := 0x8796c.   (* after jal inflate *)
Definition ib_inflate : Z := 0xa0d08.
Definition ib_ret2 : Z := 0x87bcc.   (* after jal memcmp, whole-file mode *)
Definition ib_ret3 : Z := 0x87a94.   (* after jal read *)
Definition ib_ret4 : Z := 0x87b00.   (* after jal memcmp, streaming-file mode *)
Definition ib_read : Z := 0x468f8.
Definition ib_memcmp : Z := 0x468ec.

Definition ib_frame (x0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 x0; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** rt_run's 320 bytes unpoisoned, and their 40 shadow bytes outside the stack and rt_run *)
Definition ib_shR (m : mem) (lo R : Z) : Prop :=
  R mod 8 = 0 /\ zshR psegs m R 40 /\ shad R + 40 <= lo /\ (shad R + 40 <= R \/ R + 320 <= shad R).

(** [nb] shadow bytes of the cell at [a], outside the stack and rt_run *)
Definition ib_shx (lo R a nb : Z) : Prop :=
  shad a + nb <= lo /\ (shad a + nb <= R \/ R + 320 <= shad a).

Definition ib_common (m : mem) (R MV S3 SOUT AOUT AIN2 EFD OB : Z) (xie xmv : word) : Prop :=
  ro_cells psegs m (S3 + 248) [C8 (wz SOUT)] /\ ro_cells psegs m (R + 152) [C4 (wz AOUT)]
  /\ ro_cells psegs m (R + 128) [C4 (wz AIN2)] /\ rw_cells psegs m (R + 256) [C4 xie]
  /\ rw_cells psegs m MV [C4 xmv] /\ ro_cells psegs m (R + 288) [C4 (wz EFD)]
  /\ ro_cells psegs m (R + 240) [C8 (wz OB)].

(** the sanitizer premises every post-inflate path needs: rt_run, the step's out cell, the moved cell *)
Definition ib_chk (m : mem) (lo R MV S3 : Z) : Prop :=
  ib_shR m lo R /\ MV mod 4 = 0 /\ acc psegs m (S3 + 248) 8 /\ ib_shx lo R (S3 + 248) 1
  /\ acc psegs m MV 4 /\ ib_shx lo R MV 1 /\ (shad R + 40 <= MV \/ MV + 4 <= shad R).

Definition ib_a4 (RET : Z) (a4 : word) : word := if RET =? 1 then wz 1 else a4.

(** Segment 1: entry to inflate's entry. *)
Definition icb_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL MV OB IK NI AIN SIN SOUT SFL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 ->
    rtb_shadow_dyn + 8 <= lo -> UB_rt_cur.rtb_shadow_cells m ->
    ib_shR m lo R -> 0 < PL -> PL mod 8 = 0 ->
    0 <= R -> R + 320 <= 2 ^ 64 -> PL + 432 <= 2 ^ 64 ->
    ro_cells psegs m R [C8 (wz PL)] ->
    ro_cells psegs m (R + 128) [C4 (wz AIN)] -> 0 <= AIN < 2 ^ 31 ->
    rw_cells psegs m (R + 144) [C8 x1; C4 x2] ->
    ro_cells psegs m (R + 240) [C8 (wz OB)] ->
    rw_cells psegs m (R + 248) [C8 (wz IK)] -> 0 <= IK < 2 ^ 64 - 1 ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> 1 <= NI <= 8 ->
    acc psegs m (PL + 40) 4 -> ib_shx lo R (PL + 40) 1 ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 248) [C8 (wz SOUT)] ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 256) [C4 (wz SFL)] ->
    acc psegs m (PL + 24 * (IK mod NI) + 248) 8 -> ib_shx lo R (PL + 24 * (IK mod NI) + 248) 1 ->
    acc psegs m (PL + 24 * (IK mod NI) + 256) 4 -> ib_shx lo R (PL + 24 * (IK mod NI) + 256) 1 ->
    0 <= SOUT < 2 ^ 64 -> 0 <= SFL < 2 ^ 31 ->
    (R + 320 <= PL \/ PL + 432 <= R) ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) -> (bv_unsigned sp <= PL \/ PL + 432 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a5' a6' : word) (x0 : word) (m' : mem),
                 ms' = MS (mkR (wz ib_ret1) (wz (bv_unsigned sp - 112)) gp tp t0 t1 t2 (wz R) (wz MV) (wz (R + 120))
                               (wz SFL) a2' (wz OB) (wz (IK + 1)) a5' a6' a7 (wz (R + 240)) (wz (R + 128))
                               (wz (R + 152)) (wz (PL + 24 * (IK mod NI) + 248)) (wz SHB) (wz (shad (R + 240)))
                               (wz (shad (R + 128))) (wz AIN) (wz (shad (PL + 24 * (IK mod NI) + 248)))
                               (wz (shad (R + 152))) t3 t4 t5 t6)
                          F (wz ib_inflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 112) (ib_frame x0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo (bv_unsigned sp - 112)
                 /\ rw_cells psegs m' (R + 144) [C8 (wz OB); C4 (wz SOUT)]
                 /\ rw_cells psegs m' (R + 248) [C8 (wz (IK + 1))]
                 /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz MV) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rtb_inflate_call_entry) fc None m (seg_rom psegs)).


(** whole-file mode, got = 0: expect returns 0 at once; inflate_call returns 0. *)
Definition icb_s2m0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ib_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ib_chk m lo R MV S3 ->
    EFD < 0 -> SOUT = AOUT ->
    ro_cells psegs m (R + 272) [C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] -> 0 <= EO <= EN -> EN < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4' a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz (ic_moved 0 AIN2 AIN))]
                 /\ rw_cells psegs m' (R + 280) [C8 (wz EO)]
                 /\ stk psegs m' lo (bv_unsigned sp + 112)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ib_ret1) fc None m (seg_rom psegs)).

Theorem icb_s2m0_proof : icb_s2m0_stmt.
Proof.
  unfold icb_s2m0_stmt, ib_ret1, ib_frame. intros until EO.
  intros ST LO FR CM RG CK HEFD HSA HEN HEO HEOR HENB D1 D2 MI.
  destruct CM as (CSO & CAO & CAI & CIE & CMV & CFD & COB).
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & HRET & HAO & HSO & HAI2 & HAI & HFD & DJ1 & DJ2 & DJ3).
  destruct CK as ((RA & ZR & SH1 & SH2) & MA & AS3 & XS3 & AMV & XMV & DMV).
  pose proof (ib_acc8 psegs m (S3 + 248) ltac:(lia) AS3) as SS3.
  destruct (ib_accmv psegs m MV ltac:(lia) MA AMV) as (bm & SMV & HBM).
  clear AS3 AMV.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold ib_shx in XS3, XMV. unfold zshR, shad, SHB in ZR, SH1, SH2, XS3, XMV, DMV. cbn [repeat] in ZR.
  subst SOUT.
  destruct HRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  all: zstep; zstep; if_cases KR; zify_cond KR; try (exfalso; lia).
  3: zstep; bbr.
  all: zstep; bbr. 
  all: zstep; zstep; bbr.
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; try (exfalso; lia).
  2: zstep; zstep; zstep; zstep; bbr; zstep; U_run_init.zsl.
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: bbr.
  all: zstep; bbr. all: do 3 zstep.
  all: zstep; bbr.
  all: zstep; zstep.
  all: match goal with H : ro_cells _ _ (?X / 8 + 2147450880) [C1 _] |- _ =>
         replace (X / 8 + 2147450880) with (Z.shiftr X 3 + SHB) in H by (rewrite Z.shiftr_div_pow2 by lia; reflexivity) end.
  all: destruct HBM as [HZ | (B1 & B2)]; [ subst bm; zstep; bbr | (match type of B2 with context [Z.modulo ?MV 8] => match type of B1 with context [bv_unsigned ?bm] =>
     assert (HB : bm = Z_to_bv 8 4 \/ bm = Z_to_bv 8 5 \/ bm = Z_to_bv 8 6 \/ bm = Z_to_bv 8 7) by
      (assert (HH : bv_unsigned bm = 4 \/ bv_unsigned bm = 5 \/ bv_unsigned bm = 6 \/ bv_unsigned bm = 7) by
         (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
       destruct HH as [H|[H|[H|H]]]; [left|right;left|right;right;left|right;right;right];
       apply bv_eq; rewrite H; reflexivity);
    assert (M8 : MV mod 8 = 0) by (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
    destruct HB as [ -> | [ -> | [ -> | -> ] ] ];
    (zstep; zstep; if_cases KM; zify_cond KM; [ | exfalso; lia ]);
    (zstep; zstep; zstep; if_cases KN; zify_cond KN;
       [ | first [ exfalso; rewrite UU_rt_cur.land7_mod8 in KN by lia; rewrite M8 in KN; vm_compute in KN; first [ discriminate | lia | congruence ] | let T := type of KN in idtac "KN:" T; fail ] ]) end end) ].
  all: U_run_init.zsl.
  all: zstep; bbr.
  all: do 5 zstep; bbr.
  all: zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: zstep; if_cases KS; zify_cond KS; [ | exfalso; lia ].
  all: do 4 zstep; bbr.
  all: do 4 zstep; bbr.
  all: do 3 zstep; bbr.
  all: zstep; if_cases KB; zify_cond KB; [ | exfalso; lia ].
  all: zstep; bbr.
  all: do 3 zstep.
  all: do 15 zstep.
  all: release_frame FR ST (bv_unsigned sp + 112).
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: try rewrite (U_run_init.ri_sx32_small AIN2) in CMV by lia.
  all: try rewrite (unsigned_lit AIN2) in CMV by lia.
  all: try rewrite (Z.mod_small AIN2) in CMV by lia.
  all: try rewrite ic_moved0 in CMV by lia.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|].
  all: split; [first [ eassumption | (match goal with H : rw_cells psegs ?M ?a [C8 ?v] |- rw_cells psegs ?M2 ?a [C8 ?w] => replace v with w in H by (f_equal; lia); exact H end) ] |].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; eassumption.
Qed.

(** whole-file mode, got > 0 and room in the expected bytes: on to memcmp(obuf, exp + exp_off, got). *)
Definition icb_s2m1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EXP EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ib_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ib_chk m lo R MV S3 ->
    EFD < 0 -> AOUT < SOUT ->
    ro_cells psegs m (R + 264) [C8 (wz EXP); C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] ->
    0 <= EO <= EN -> 0 < EXP -> EXP + EN < 2 ^ 64 -> SOUT - AOUT <= EN - EO -> 0 <= OB < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a4' : word) (m' : mem),
                 ms' = MS (mkR (wz ib_ret2) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz OB) (wz (EXP + EO))
                               (wz (SOUT - AOUT)) (wz 1) a4' a5 a6 a7 (wz OB) (wz (R + 280))
                               (wz (shad (R + 280))) (wz EO) (wz SHB) (wz (shad (R + 288))) (wz (shad (R + 128)))
                               (wz AIN) (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
                          F (wz ib_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ib_ret1) fc None m (seg_rom psegs)).

Theorem icb_s2m1_proof : icb_s2m1_stmt.
Proof.
  unfold icb_s2m1_stmt, ib_ret1, ib_frame. intros until EO.
  intros ST LO FR CM RG CK HEFD HAS HEX HEO HEOR HE1 HE2 HE3 HOB D1 D2 MI.
  destruct CM as (CSO & CAO & CAI & CIE & CMV & CFD & COB).
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & HRET & HAO & HSO & HAI2 & HAI & HFD & DJ1 & DJ2 & DJ3).
  destruct CK as ((RA & ZR & SH1 & SH2) & MA & AS3 & XS3 & AMV & XMV & DMV).
  pose proof (ib_acc8 psegs m (S3 + 248) ltac:(lia) AS3) as SS3.
  destruct (ib_accmv psegs m MV ltac:(lia) MA AMV) as (bm & SMV & HBM).
  clear AS3 AMV.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold ib_shx in XS3, XMV. unfold zshR, shad, SHB in ZR, SH1, SH2, XS3, XMV, DMV. cbn [repeat] in ZR.
  destruct HRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  all: zstep; zstep; if_cases KR; zify_cond KR; try (exfalso; lia).
  3: zstep; bbr.
  all: zstep; bbr. 
  all: zstep; zstep; bbr.
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; try (exfalso; lia).
  2: zstep; zstep; zstep; zstep; bbr; zstep; U_run_init.zsl.
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KD; zify_cond KD; [ | exfalso; lia ].
  all: zstep; bbr.
  all: zstep; zstep.
  all: match goal with H : ro_cells _ _ (?X / 8 + 2147450880) [C1 _] |- _ =>
         replace (X / 8 + 2147450880) with (Z.shiftr X 3 + SHB) in H by (rewrite Z.shiftr_div_pow2 by lia; reflexivity) end.
  all: destruct HBM as [HZ | (B1 & B2)]; [ subst bm; zstep; bbr | (match type of B2 with context [Z.modulo ?MV 8] => match type of B1 with context [bv_unsigned ?bm] =>
     assert (HB : bm = Z_to_bv 8 4 \/ bm = Z_to_bv 8 5 \/ bm = Z_to_bv 8 6 \/ bm = Z_to_bv 8 7) by
      (assert (HH : bv_unsigned bm = 4 \/ bv_unsigned bm = 5 \/ bv_unsigned bm = 6 \/ bv_unsigned bm = 7) by
         (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
       destruct HH as [H|[H|[H|H]]]; [left|right;left|right;right;left|right;right;right];
       apply bv_eq; rewrite H; reflexivity);
    assert (M8 : MV mod 8 = 0) by (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
    destruct HB as [ -> | [ -> | [ -> | -> ] ] ];
    (zstep; zstep; if_cases KM; zify_cond KM; [ | exfalso; lia ]);
    (zstep; zstep; zstep; if_cases KN; zify_cond KN;
       [ | first [ exfalso; rewrite UU_rt_cur.land7_mod8 in KN by lia; rewrite M8 in KN; vm_compute in KN; first [ discriminate | lia | congruence ] | let T := type of KN in idtac "KN:" T; fail ] ]) end end) ].
  all: U_run_init.zsl.
  all: zstep; bbr.
  all: do 5 zstep; bbr.
  all: zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: zstep; if_cases KS; zify_cond KS; [ | exfalso; lia ].
  all: do 4 zstep; bbr.
  all: do 4 zstep; bbr.
  all: do 3 zstep; bbr.
  all: zstep; if_cases KB; zify_cond KB; [ exfalso; lia | ].
  all: do 4 zstep; bbr.
  all: do 2 zstep; bbr.
  all: do 3 zstep; bbr.
  all: do 3 zstep.
  all: apply evt_done; do 2 eexists; split; [ try rewrite (Z.add_comm EO EXP); reflexivity | ].
  all: repeat (split; [eassumption|]); eassumption.
Qed.

(** streaming-file mode, got = 0: expect returns 0 at once; inflate_call returns 0. *)
Definition icb_s2f0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ib_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ib_chk m lo R MV S3 ->
    0 <= EFD -> SOUT = AOUT -> 0 <= OB < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4' a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz (ic_moved 0 AIN2 AIN))]
                 /\ stk psegs m' lo (bv_unsigned sp + 112)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ib_ret1) fc None m (seg_rom psegs)).

Theorem icb_s2f0_proof : icb_s2f0_stmt.
Proof.
  unfold icb_s2f0_stmt, ib_ret1, ib_frame. intros until OB.
  intros ST LO FR CM RG CK HEFD HSA ROB D1 D2 MI.
  destruct CM as (CSO & CAO & CAI & CIE & CMV & CFD & COB).
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & HRET & HAO & HSO & HAI2 & HAI & HFD & DJ1 & DJ2 & DJ3).
  destruct CK as ((RA & ZR & SH1 & SH2) & MA & AS3 & XS3 & AMV & XMV & DMV).
  pose proof (ib_acc8 psegs m (S3 + 248) ltac:(lia) AS3) as SS3.
  destruct (ib_accmv psegs m MV ltac:(lia) MA AMV) as (bm & SMV & HBM).
  clear AS3 AMV.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold ib_shx in XS3, XMV. unfold zshR, shad, SHB in ZR, SH1, SH2, XS3, XMV, DMV. cbn [repeat] in ZR.
  subst SOUT.
  destruct HRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  all: zstep; zstep; if_cases KR; zify_cond KR; try (exfalso; lia).
  3: zstep; bbr.
  all: zstep; bbr. 
  all: zstep; zstep; bbr.
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; try (exfalso; lia).
  2: zstep; zstep; zstep; zstep; bbr; zstep; U_run_init.zsl.
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: bbr.
  all: zstep; bbr. all: do 3 zstep.
  all: zstep; bbr.
  all: zstep; zstep.
  all: match goal with H : ro_cells _ _ (?X / 8 + 2147450880) [C1 _] |- _ =>
         replace (X / 8 + 2147450880) with (Z.shiftr X 3 + SHB) in H by (rewrite Z.shiftr_div_pow2 by lia; reflexivity) end.
  all: destruct HBM as [HZ | (B1 & B2)]; [ subst bm; zstep; bbr | (match type of B2 with context [Z.modulo ?MV 8] => match type of B1 with context [bv_unsigned ?bm] =>
     assert (HB : bm = Z_to_bv 8 4 \/ bm = Z_to_bv 8 5 \/ bm = Z_to_bv 8 6 \/ bm = Z_to_bv 8 7) by
      (assert (HH : bv_unsigned bm = 4 \/ bv_unsigned bm = 5 \/ bv_unsigned bm = 6 \/ bv_unsigned bm = 7) by
         (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
       destruct HH as [H|[H|[H|H]]]; [left|right;left|right;right;left|right;right;right];
       apply bv_eq; rewrite H; reflexivity);
    assert (M8 : MV mod 8 = 0) by (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
    destruct HB as [ -> | [ -> | [ -> | -> ] ] ];
    (zstep; zstep; if_cases KM; zify_cond KM; [ | exfalso; lia ]);
    (zstep; zstep; zstep; if_cases KN; zify_cond KN;
       [ | first [ exfalso; rewrite UU_rt_cur.land7_mod8 in KN by lia; rewrite M8 in KN; vm_compute in KN; first [ discriminate | lia | congruence ] | let T := type of KN in idtac "KN:" T; fail ] ]) end end) ].
  all: U_run_init.zsl.
  all: zstep; bbr.
  all: do 5 zstep; bbr.
  all: zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: bbr.
  all: zstep; if_cases KZ; zify_cond KZ; [|exfalso; lia].
  all: do 17 zstep.
  all: release_frame FR ST (bv_unsigned sp + 112).
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: try rewrite (U_run_init.ri_sx32_small AIN2) in CMV by lia.
  all: try rewrite (unsigned_lit AIN2) in CMV by lia.
  all: try rewrite (Z.mod_small AIN2) in CMV by lia.
  all: try rewrite ic_moved0 in CMV by lia.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; eassumption.
Qed.

(** streaming-file mode, got > 0, the buffered expected bytes used up (e_off = e_have):
    on to read(efd, ebuf, min(got, 65536)); the slot sp+0 now holds ((r+288) & 7) + 3. *)
Definition icb_s2fr_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EBUF EH : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ib_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ib_chk m lo R MV S3 ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] -> 0 <= EBUF < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a4' : word) (m' : mem),
                 ms' = MS (mkR (wz ib_ret3) sp gp tp t0 t1 t2 (wz (R + 296)) (wz (SOUT - AOUT)) (wz EFD) (wz EBUF)
                               (wz (Z.min (SOUT - AOUT) 65536)) (wz 1) a4' a5 a6 a7 (wz OB)
                               (wz (R + 288)) (wz (R + 312)) (wz (R + 304)) (wz SHB) (wz (shad (R + 288))) (wz EH)
                               (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ib_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (ib_frame (wz ((R + 288) mod 8 + 3)) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp, bv_unsigned sp + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ib_ret1) fc None m (seg_rom psegs)).

Theorem icb_s2fr_proof : icb_s2fr_stmt.
Proof.
  unfold icb_s2fr_stmt, ib_ret1, ib_ret3, ib_read, ib_frame. intros until EH.
  intros ST LO FR CM RG CK HEFD HAS HOB CEB REB REH D1 D2 MI.
  destruct CM as (CSO & CAO & CAI & CIE & CMV & CFD & COB).
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & HRET & HAO & HSO & HAI2 & HAI & HFD & DJ1 & DJ2 & DJ3).
  destruct CK as ((RA & ZR & SH1 & SH2) & MA & AS3 & XS3 & AMV & XMV & DMV).
  pose proof (ib_acc8 psegs m (S3 + 248) ltac:(lia) AS3) as SS3.
  destruct (ib_accmv psegs m MV ltac:(lia) MA AMV) as (bm & SMV & HBM).
  clear AS3 AMV.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp, bv_unsigned sp + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold ib_shx in XS3, XMV. unfold zshR, shad, SHB in ZR, SH1, SH2, XS3, XMV, DMV. cbn [repeat] in ZR.
  destruct HRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  all: zstep; zstep; if_cases KR; zify_cond KR; try (exfalso; lia).
  3: zstep; bbr.
  all: zstep; bbr. 
  all: zstep; zstep; bbr.
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; try (exfalso; lia).
  2: zstep; zstep; zstep; zstep; bbr; zstep; U_run_init.zsl.
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KD; zify_cond KD; [ | exfalso; lia ].
  all: zstep; bbr.
  all: zstep; zstep.
  all: match goal with H : ro_cells _ _ (?X / 8 + 2147450880) [C1 _] |- _ =>
         replace (X / 8 + 2147450880) with (Z.shiftr X 3 + SHB) in H by (rewrite Z.shiftr_div_pow2 by lia; reflexivity) end.
  all: destruct HBM as [HZ | (B1 & B2)]; [ subst bm; zstep; bbr | (match type of B2 with context [Z.modulo ?MV 8] => match type of B1 with context [bv_unsigned ?bm] =>
     assert (HB : bm = Z_to_bv 8 4 \/ bm = Z_to_bv 8 5 \/ bm = Z_to_bv 8 6 \/ bm = Z_to_bv 8 7) by
      (assert (HH : bv_unsigned bm = 4 \/ bv_unsigned bm = 5 \/ bv_unsigned bm = 6 \/ bv_unsigned bm = 7) by
         (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
       destruct HH as [H|[H|[H|H]]]; [left|right;left|right;right;left|right;right;right];
       apply bv_eq; rewrite H; reflexivity);
    assert (M8 : MV mod 8 = 0) by (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
    destruct HB as [ -> | [ -> | [ -> | -> ] ] ];
    (zstep; zstep; if_cases KM; zify_cond KM; [ | exfalso; lia ]);
    (zstep; zstep; zstep; if_cases KN; zify_cond KN;
       [ | first [ exfalso; rewrite UU_rt_cur.land7_mod8 in KN by lia; rewrite M8 in KN; vm_compute in KN; first [ discriminate | lia | congruence ] | let T := type of KN in idtac "KN:" T; fail ] ]) end end) ].
  all: U_run_init.zsl.
  all: zstep; bbr.
  all: do 5 zstep; bbr.
  all: zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: idtac "FR at 8706c".
  all: bbr.
  all: bbr.
  all: idtac "FR at 87074".
  all: pose proof (bv_unsigned_in_range _ sp) as SPR; unfold bv_modulus in SPR.
  all: set (SPZ := bv_unsigned sp) in *.
  all: assert (ESP : sp = wz SPZ) by (subst SPZ; symmetry; apply Z_to_bv_bv_unsigned).
  all: clearbody SPZ; subst sp.
  all: do 7 zstep; U_run_init.zsl; do 4 zstep.
  all: idtac "FR at 870a4".
  all: zstep; bbr.
  all: zstep; bbr.
  all: do 2 zstep; bbr.
  all: idtac "FR at 870c0".
  all: zstep; bbr.
  all: do 2 zstep.
  all: zstep; if_cases KH; zify_cond KH;
    [ rewrite (Z.min_l (SOUT - AOUT) 65536) by lia | zstep; rewrite (Z.min_r (SOUT - AOUT) 65536) by lia ].
  all: idtac "FR at 870d8".
  all: zstep; bbr.
  all: do 3 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: rewrite ?UU_rt_cur.land7_mod8 in * by lia.
  all: idtac "FR at end".
  all: apply evt_done; do 2 eexists; split;
     [ first [ reflexivity | (unfold mkR; f_equal; match goal with |- ?g => idtac "FREQ" g end; fail 0 "freq") ] | ].
  all: repeat (split; [first [ eassumption | (match goal with |- ?g => idtac "FRCJ" g end; fail 0) ]|]).
  all: eassumption.
Qed.

(** streaming-file mode, got > 0, buffered expected bytes left (e_off < e_have):
    on to memcmp(obuf, ebuf + e_off, min(e_have - e_off, got)). *)
Definition icb_s2fc_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EBUF EH EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ib_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ib_chk m lo R MV S3 ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EOFF)] ->
    0 < EBUF -> 0 <= EOFF < EH -> EBUF + EH < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a4' : word) (m' : mem),
                 ms' = MS (mkR (wz ib_ret4) sp gp tp t0 t1 t2 (wz (R + 296)) (wz (SOUT - AOUT)) (wz OB)
                               (wz (EBUF + EOFF)) (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz 1) a4'
                               a5 a6 a7 (wz OB) (wz (R + 288)) (wz (R + 312)) (wz (R + 304))
                               (wz (Z.min (EH - EOFF) (SOUT - AOUT)))
                               (wz (shad (R + 288))) (wz EOFF) (wz (shad (R + 312))) (wz (shad (R + 304)))
                               (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ib_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (ib_frame (wz ((R + 288) mod 8 + 3)) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp, bv_unsigned sp + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ib_ret1) fc None m (seg_rom psegs)).

Theorem icb_s2fc_proof : icb_s2fc_stmt.
Proof.
  unfold icb_s2fc_stmt, ib_ret1, ib_ret4, ib_memcmp, ib_frame. intros until EOFF.
  intros ST LO FR CM RG CK HEFD HAS HOB CEB HEB HEX HEH D1 D2 MI.
  destruct CM as (CSO & CAO & CAI & CIE & CMV & CFD & COB).
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & HRET & HAO & HSO & HAI2 & HAI & HFD & DJ1 & DJ2 & DJ3).
  destruct CK as ((RA & ZR & SH1 & SH2) & MA & AS3 & XS3 & AMV & XMV & DMV).
  pose proof (ib_acc8 psegs m (S3 + 248) ltac:(lia) AS3) as SS3.
  destruct (ib_accmv psegs m MV ltac:(lia) MA AMV) as (bm & SMV & HBM).
  clear AS3 AMV.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp, bv_unsigned sp + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold ib_shx in XS3, XMV. unfold zshR, shad, SHB in ZR, SH1, SH2, XS3, XMV, DMV. cbn [repeat] in ZR.
  destruct HRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  all: zstep; zstep; if_cases KR; zify_cond KR; try (exfalso; lia).
  3: zstep; bbr.
  all: zstep; bbr. 
  all: zstep; zstep; bbr.
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; try (exfalso; lia).
  2: zstep; zstep; zstep; zstep; bbr; zstep; U_run_init.zsl.
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KD; zify_cond KD; [ | exfalso; lia ].
  all: zstep; bbr.
  all: zstep; zstep.
  all: match goal with H : ro_cells _ _ (?X / 8 + 2147450880) [C1 _] |- _ =>
         replace (X / 8 + 2147450880) with (Z.shiftr X 3 + SHB) in H by (rewrite Z.shiftr_div_pow2 by lia; reflexivity) end.
  all: destruct HBM as [HZ | (B1 & B2)]; [ subst bm; zstep; bbr | (match type of B2 with context [Z.modulo ?MV 8] => match type of B1 with context [bv_unsigned ?bm] =>
     assert (HB : bm = Z_to_bv 8 4 \/ bm = Z_to_bv 8 5 \/ bm = Z_to_bv 8 6 \/ bm = Z_to_bv 8 7) by
      (assert (HH : bv_unsigned bm = 4 \/ bv_unsigned bm = 5 \/ bv_unsigned bm = 6 \/ bv_unsigned bm = 7) by
         (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
       destruct HH as [H|[H|[H|H]]]; [left|right;left|right;right;left|right;right;right];
       apply bv_eq; rewrite H; reflexivity);
    assert (M8 : MV mod 8 = 0) by (pose proof (Z.mod_pos_bound MV 8 ltac:(lia)); lia);
    destruct HB as [ -> | [ -> | [ -> | -> ] ] ];
    (zstep; zstep; if_cases KM; zify_cond KM; [ | exfalso; lia ]);
    (zstep; zstep; zstep; if_cases KN; zify_cond KN;
       [ | first [ exfalso; rewrite UU_rt_cur.land7_mod8 in KN by lia; rewrite M8 in KN; vm_compute in KN; first [ discriminate | lia | congruence ] | let T := type of KN in idtac "KN:" T; fail ] ]) end end) ].
  all: U_run_init.zsl.
  all: zstep; bbr.
  all: do 5 zstep; bbr.
  all: zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: idtac "FC at 8706c".
  all: bbr.
  all: bbr.
  all: idtac "FC at 87074".
  all: pose proof (bv_unsigned_in_range _ sp) as SPR; unfold bv_modulus in SPR.
  all: set (SPZ := bv_unsigned sp) in *.
  all: assert (ESP : sp = wz SPZ) by (subst SPZ; symmetry; apply Z_to_bv_bv_unsigned).
  all: clearbody SPZ; subst sp.
  all: do 7 zstep; U_run_init.zsl; do 4 zstep.
  all: idtac "FC at 870a4".
  all: zstep; bbr.
  all: zstep; bbr.
  all: do 2 zstep.
  all: zstep; if_cases KQ; zify_cond KQ; [ | exfalso; lia ].
  all: idtac "FC at 8711c".
  all: zstep.
  all: zstep; if_cases KH; zify_cond KH;
    [ rewrite (Z.min_l (EH - EOFF) (SOUT - AOUT)) by lia | zstep; rewrite (Z.min_r (EH - EOFF) (SOUT - AOUT)) by lia ].
  all: idtac "FC at 87128".
  all: zstep; bbr.
  all: do 2 zstep; bbr.
  all: do 3 zstep; bbr.
  all: do 3 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: rewrite ?UU_rt_cur.land7_mod8 in * by lia.
  all: idtac "FC at end".
  all: apply evt_done; do 2 eexists; split;
     [ rewrite ?(Z.add_comm EBUF EOFF); first [ reflexivity | (unfold mkR; f_equal; match goal with |- ?g => idtac "FCEQ" g end; fail 0 "fceq") ] | ].
  all: repeat (split; [first [ eassumption | (match goal with |- ?g => idtac "FCCJ" g end; fail 0) ]|]).
  all: eassumption.
Qed.

(** whole-file mode, memcmp returned 0 (the bytes matched): exp_off += got; inflate_call returns 0. *)
Definition icb_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ib_shR m lo R ->
    rw_cells psegs m (R + 280) [C8 (wz EO)] -> 0 <= EO -> 0 <= K -> EO + K < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 280) [C8 (wz (EO + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 112)
                 /\ munch [(R + 280, R + 288)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (R + 280)) (wz (shad (R + 280)))
               (wz EO) (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ib_ret2) fc None m (seg_rom psegs)).

Theorem icb_s3_proof : icb_s3_stmt.
Proof.
  unfold icb_s3_stmt, ib_ret2, ib_frame. intros until EO.
  intros ST LO FR R0 R1 SHR CEO REO RK RKE D1 MI.
  destruct SHR as (RA & ZR & SH1 & SH2).
  pose proof (munch_refl [(R + 280, R + 288)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad.
  bbr.
  zstep. bbr.
  do 3 zstep.
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 112).
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** streaming-file mode, read returned [N] < 0: inflate_call returns 1. *)
Definition icb_s4n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo N : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    - 2 ^ 63 <= N < 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 112))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ib_ret3) fc None m (seg_rom psegs)).

Theorem icb_s4n_proof : icb_s4n_stmt.
Proof.
  unfold icb_s4n_stmt, ib_ret3, ib_frame. intros until N.
  intros ST LO FR RN MI.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 112).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** streaming-file mode, read returned [N] > 0 bytes into ebuf: e_have = N, e_off = 0; on to
    memcmp(q, ebuf, min(N, k)) with k the bytes still to check. *)
Definition icb_s4p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s7 s8 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xeh xeo : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K Q N EBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ib_shR m lo R ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF)] -> rw_cells psegs m (R + 304) [C8 xeh; C8 xeo] ->
    0 < EBUF < 2 ^ 64 -> 0 < N < 2 ^ 63 -> 1 <= K < 2 ^ 32 -> 0 <= Q < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ib_ret4) sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz Q) (wz EBUF)
                               (wz (Z.min N K)) a3 a4 a5 a6 a7 (wz Q) s3 (wz (R + 312)) (wz (R + 304))
                               (wz (Z.min N K)) s7 (wz 0) (wz (shad (R + 312))) (wz (shad (R + 304)))
                               (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ib_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 304) [C8 (wz N); C8 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 304, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz N) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 (wz (R + 312))
               (wz (R + 304)) s6 s7 s8 (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296)))
               t3 t4 t5 t6)
          F (wz ib_ret3) fc None m (seg_rom psegs)).

Theorem icb_s4p_proof : icb_s4p_stmt.
Proof.
  unfold icb_s4p_stmt, ib_ret3, ib_ret4, ib_memcmp, ib_frame. intros until EBUF.
  intros ST LO FR R0 R1 SHR CEB CEH REB RN RK RQ D1 MI.
  destruct SHR as (RA & ZR & SH1 & SH2).
  pose proof (munch_refl [(R + 304, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold zshR, shad, SHB in ZR, SH1, SH2. cbn [repeat] in ZR.
  bbr. zstep. bbr.
  zstep. bbr. zstep.
  zstep. bbr. zstep. U_run_init.zsl.
  zstep. if_cases KH; zify_cond KH;
    [ zstep; rewrite (Z.min_r N K) by lia
    | zstep; rewrite (Z.min_l N K) by lia ].
  all: zstep; bbr; zstep; zstep; bbr; do 3 zstep; bbr; do 3 zstep.
  all: try replace (0 + EBUF) with EBUF in * by lia.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; eassumption.
Qed.

(** streaming-file mode, memcmp returned 0 and the chunk [K] was the last one (k = chunk):
    e_off += K; inflate_call returns 0. *)
Definition icb_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s5 s7 s10 s11 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xeo : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K Q EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ib_shR m lo R ->
    rw_cells psegs m (R + 312) [C8 xeo] ->
    1 <= K < 2 ^ 32 -> 0 < Q -> Q + K < 2 ^ 64 -> 0 <= EOFF -> EOFF + K < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz (EOFF + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 112)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 (wz (R + 312)) s5
               (wz K) s7 (wz EOFF) (wz (shad (R + 312))) s10 s11 t3 t4 t5 t6)
          F (wz ib_ret4) fc None m (seg_rom psegs)).

Theorem icb_s5r_proof : icb_s5r_stmt.
Proof.
  unfold icb_s5r_stmt, ib_ret4, ib_frame. intros until EOFF.
  intros ST LO FR R0 R1 SHR CEO RK RQ RQK REO REK D1 MI.
  destruct SHR as (RA & ZR & SH1 & SH2).
  pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad.
  bbr.
  zstep. bbr.
  do 3 zstep. bbr.
  zstep. bbr.
  do 4 zstep.
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 18 zstep.
  release_frame FR ST (bv_unsigned sp + 112).
  replace (K + EOFF) with (EOFF + K) in * by lia.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** streaming-file mode, memcmp returned 0, more to check (S5 < k), and the chunk used up the buffered bytes
    (e_off + S5 = e_have): q += S5, k -= S5, e_off = e_have; round the loop to read(efd, ebuf, min(k, 65536)). *)
Definition icb_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xeo : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q EBUF EH EOFF S5 EFD : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ib_shR m lo R ->
    ro_cells psegs m (R + 288) [C4 (wz EFD)] -> ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH)] ->
    rw_cells psegs m (R + 312) [C8 xeo] ->
    0 <= EFD < 2 ^ 31 -> 1 <= S5 < K -> K < 2 ^ 32 -> 0 < Q -> Q + K < 2 ^ 64 ->
    0 <= EOFF -> EOFF + S5 = EH -> EH < 2 ^ 64 -> 0 <= EBUF < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ib_ret3) sp gp tp t0 t1 t2 (wz (R + 296)) (wz (K - S5)) (wz EFD) (wz EBUF)
                               (wz (Z.min (K - S5) 65536)) a3 a4 a5 a6 a7 (wz (Q + S5)) (wz (R + 288))
                               (wz (R + 312)) (wz (R + 304)) (wz EH) (wz (shad (R + 288))) (wz EH)
                               (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ib_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz EH)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ib_frame x0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) (wz (R + 288))
               (wz (R + 312)) (wz (R + 304)) (wz S5) (wz (shad (R + 288))) (wz EOFF) (wz (shad (R + 312)))
               (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
          F (wz ib_ret4) fc None m (seg_rom psegs)).

Theorem icb_s5c_proof : icb_s5c_stmt.
Proof.
  unfold icb_s5c_stmt, ib_ret3, ib_ret4, ib_read, ib_frame. intros until EFD.
  intros ST LO FR R0 R1 SHR CFD CEB CEO RFD RS5 RK RQ RQK REO REH REH2 REB D1 MI.
  destruct SHR as (RA & ZR & SH1 & SH2).
  pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite !ib_shad. unfold zshR, shad, SHB in ZR, SH1, SH2. cbn [repeat] in ZR.
  bbr.
  zstep. bbr.
  do 3 zstep. bbr.
  zstep. bbr.
  do 4 zstep.
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. bbr.
  zstep. bbr.
  zstep. zstep. bbr.
  zstep. bbr.
  zstep. zstep.
  zstep. if_cases KH; zify_cond KH;
    [ rewrite (Z.min_l (K - S5) 65536) by lia
    | zstep; rewrite (Z.min_r (K - S5) 65536) by lia ].
  all: zstep; bbr; do 3 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: replace (EOFF + S5) with EH in * by lia.
  all: try replace (S5 + Q) with (Q + S5) in * by lia.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; eassumption.
Qed.

(* unit-d (by-hand finish,           ): the shadow byte 4 .. 7 of a 4-byte load, and the slow check it takes. The
   two arithmetic side facts are proved in a cleared context: a `Z.div_mod_to_equations; lia` over the whole segment
   context (about ten disjunctions and the EN* division terms) ran coqc out of memory at 33 GB. *)
Ltac ib_lit4s bm X HP B1 B2 :=
  let HB := fresh "HB" in let M8 := fresh "M8" in let HH := fresh "HH" in
  assert (M8 : X mod 8 = 0) by (clear - HP; Z.div_mod_to_equations; lia);
  assert (HB : bm = Z_to_bv 8 4 \/ bm = Z_to_bv 8 5 \/ bm = Z_to_bv 8 6 \/ bm = Z_to_bv 8 7) by
    (assert (HH : bv_unsigned bm = 4 \/ bv_unsigned bm = 5 \/ bv_unsigned bm = 6 \/ bv_unsigned bm = 7)
       by (clear - B1 B2 M8; rewrite M8 in B2; lia);
     destruct HH as [HH|[HH|[HH|HH]]]; [left|right;left|right;right;left|right;right;right];
     apply bv_eq; rewrite HH; reflexivity);
  destruct HB as [ -> | [ -> | [ -> | -> ] ] ];
  (let KM := fresh "KM" in let KN := fresh "KN" in
   (zstep; zstep; zstep; if_cases KM; zify_cond KM; [ | exfalso; lia ]);
   (zstep; zstep; zstep; if_cases KN; zify_cond KN;
      [ | first [ exfalso; rewrite UU_rt_cur.land7_mod8 in KN by lia;
                  match type of KN with context [?Y mod 8] =>
                    replace (Y mod 8) with 0 in KN by (clear - HP; Z.div_mod_to_equations; lia) end;
                  vm_compute in KN; first [ discriminate | lia | congruence ]
                | let T := type of KN in idtac "KN1:" T; fail ] ])).

Theorem icb_s1_proof : icb_s1_stmt.
Proof.
  unfold icb_s1_stmt, rtb_inflate_call_entry, ib_ret1, ib_inflate, ib_frame. intros until SFL.
  intros ST LO LOG [G1 G2] SHR HP0 HP8 HR0 HR1 HP1 CPL CAIN RAIN COUT COB CIK RIK CNI RNI ANI XNI
         CSO CSF ASO XSO ASF XSF RSO RSFL DJ D1 D2 MI.
  unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  destruct SHR as (RA & ZR & SH1 & SH2).
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  set (k := IK mod NI) in *. assert (Ek : k = IK mod NI) by reflexivity. clearbody k.
  pose proof (ib_acc8 psegs m (PL + 24 * k + 248) ltac:(lia) ASO) as SSO.
  destruct (ib_accmv psegs m (PL + 40) ltac:(lia) ltac:(Z.div_mod_to_equations; lia) ANI) as (bn & SNI & HBN).
  destruct (ib_accmv psegs m (PL + 24 * k + 256) ltac:(lia)
              ltac:(Z.div_mod_to_equations; lia) ASF) as (bf & SFF & HBF).
  clear ASO ANI ASF.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  rewrite !ib_shad. unfold ib_shx in XNI, XSO, XSF. unfold zshR, shad, SHB in ZR, SH1, SH2, XNI, XSO, XSF. cbn [repeat] in ZR.
  repeat match goal with H : ro_cells _ _ (?X / 8 + 2147450880) [C1 _] |- _ =>
         replace (X / 8 + 2147450880) with (Z.shiftr X 3 + SHB) in H by (rewrite Z.shiftr_div_pow2 by lia; reflexivity) end.
  assert (EN1 : Z.shiftr (PL + 40) 3 + SHB = (PL + 40) / 8 + 2147450880) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EN2 : Z.shiftr (PL + 24 * k + 248) 3 + SHB = (PL + 24 * k + 248) / 8 + 2147450880) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EN3 : Z.shiftr (PL + 24 * k + 256) 3 + SHB = (PL + 24 * k + 256) / 8 + 2147450880) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EN4 : Z.shiftr (PL + 40) 3 + SHB + 1 <= lo) by lia.
  assert (EN5 : Z.shiftr (PL + 24 * k + 248) 3 + SHB + 1 <= lo) by lia.
  assert (EN6 : Z.shiftr (PL + 24 * k + 256) 3 + SHB + 1 <= lo) by lia.
  carve_frame 112%nat ST.
  do 14 zstep.
  zstep. zstep. bbr.
  do 3 zstep.
  do 3 zstep. bbr.
  zstep. bbr.
  zstep. bbr.
  zstep.
  do 4 zstep. bbr.
  do 3 zstep.
  (* unit-d: the five ways through pl->ni's shadow check (byte 0, or 4 .. 7 with the slow check) meet at         in
     one state but for a5 (the shadow byte) and a6 (the slow check's scratch), both dead after it. So the walk on is
     proved ONCE, for any a5 / a6 (JH), instead of five times. *)
  evar (JG : Prop).
  assert (JH : JG).
  2: {
    destruct HBN as [HZ | (B1 & B2)]; [ subst bn; zstep; zstep; bbr | ib_lit4s bn (PL + 40) HP8 B1 B2 ].
    all: first [ lazymatch goal with |- context [Some (wz (Z.land ?X 7 + 3))] =>
                   generalize (wz (Z.land X 7 + 3)) as v2 end
               | generalize a6 as v2 ].
    all: first [ lazymatch goal with |- context [Some (wz 0)] => generalize (wz 0) as v1 end
               | lazymatch goal with |- context [Some (wz 4)] => generalize (wz 4) as v1 end
               | lazymatch goal with |- context [Some (wz 5)] => generalize (wz 5) as v1 end
               | lazymatch goal with |- context [Some (wz 6)] => generalize (wz 6) as v1 end
               | lazymatch goal with |- context [Some (wz 7)] => generalize (wz 7) as v1 end ].
    all: exact JH. }
  subst JG. intros v1 v2.
  all: idtac "S1 at 86ef4".
  all: zstep.
  all: rewrite ?(ic_zx32_small NI) by lia.
  all: bbr.
  all: do 5 zstep.
  all: rewrite ?(ic_remu_zx32 IK NI) by lia.
  all: rewrite ?(U_rt_piece.remu_val IK NI) by lia.   (* unit-d: NI's zx32 is already gone here (ic_zx32_small) *)
  all: rewrite <- ?Ek.
  all: rewrite ?(ic_times24 k) by lia.
  all: idtac "S1 at 86f10".
  all: zstep. all: bbr.
  all: zstep; bbr.
  all: do 2 zstep; U_run_init.zsl; do 3 zstep; bbr.
  all: do 4 zstep; bbr.
  all: idtac "S1 at 86f50".
  all: do 4 zstep.
  all: U_run_init.zsl.
  (* unit-d: the image addresses the step's out cell as pl + 240 + 24 k + 8 (          's UA s1ro form) *)
  all: try replace (PL + 24 * k + 248) with (PL + 240 + 24 * k + 8) in SSO by lia.
  all: try replace (PL + 24 * k + 248) with (PL + 240 + 24 * k + 8) in CSO by lia.
  all: do 2 zstep; bbr.
  all: idtac "S1 at 86f70".
  all: do 5 zstep; bbr.
  all: U_run_init.zsl.
  all: do 4 zstep; bbr.
  all: idtac "S1 at 86fa0".
  (* unit-d: and the step's flush cell as pl + 240 + 24 k + 16 *)
  all: try replace (PL + 24 * k + 256) with (PL + 240 + 24 * k + 16) in SFF by lia.
  all: try replace (PL + 24 * k + 256) with (PL + 240 + 24 * k + 16) in CSF by lia.
  all: do 3 zstep.
  all: destruct HBF as [HZ' | (B1' & B2')]; [ subst bf; zstep; zstep; bbr | ib_lit4s bf (PL + 24 * k + 256) HP8 B1' B2' ].
  all: idtac "S1 at 86fb8".
  all: do 3 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: try match goal with H : rw_cells _ _ _ (CB 8 ?bs :: ?post) |- _ =>
         apply (ib_cb8 _ _ _ [] post bs) in H; cbn [app] in H end.
  all: idtac "S1 at end".
  all: try replace (PL + 240 + 24 * k + 8) with (PL + 24 * k + 248) by lia.
  all: apply evt_done; do 5 eexists; split;
     [ first [ reflexivity | (unfold mkR; f_equal; match goal with |- ?g => idtac "S1EQ" g end; fail 0 "s1eq") ] | ].
  all: repeat (split; [eassumption|]).
  all: eassumption.
Qed.
