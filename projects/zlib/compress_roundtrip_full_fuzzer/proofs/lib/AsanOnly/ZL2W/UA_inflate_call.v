(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UA_inflate_call.v: inflate_call's statements for zlib-compress_roundtrip_full_fuzzer-repro-asan, written by a STATEMENT unit from the frozen plain file U_inflate_call.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file.
   Owner's review (          ,           ): ica_s2fr / ica_s2fc write the frame slot sp+0 (       ), so their munch
   names [sp, sp + 8) too; ica_s4n / s4p / s5r / s5c take that slot as a word cell C8 x0 (the draft's generic cell
   let the slot have any size, under which s5r's register restore is false).
   Restatement r2 (          ,           ): the five post-inflate statements took the plain file's ic_common, whose
   cells read through the plain binary's segments; they now take ica_common, the same cells through this binary's. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Asan.ZL2W.UA_run_end Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanOnly.ZL2W.UA_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope. Ltac refold := match goal with | H : bytes_at psegs ?mm (shad ?R) (repeat z8 40) |- _ => change (zshR psegs mm R 40) in H end. Ltac nt_br := first [ if_false | (let K := fresh "K" in if_cases K; zify_cond K; [ exfalso; lia | ]) ].
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64). Local Ltac solve_load ::= first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ]. Local Ltac fix_lit_store := lazymatch goal with | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) => change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) => change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store end. Ltac zsl := zstep; try fix_lit_store.

(** inflate_call (ASan 1.3.1 image) at        , 321 instructions, frame 112 (ra, s0-s11 saved at sp+104 .. sp+8;
    sp+0 holds ((r+288) & 7) + 3 once the streaming loop is entered).  Segments as in U_inflate_call, cut at inflate
           , read        , memcmp        .  Every access to r, pl, the step, the moved flag is checked by ASan against
    zero shadow granules; the report calls and abort paths are excluded by the shadow premises. *)
Definition ica_ret1 : Z := 0x8794c.   (* after jal inflate *)
Definition ica_ret2 : Z := 0x87b6c.   (* after jal memcmp, whole-file mode *)
Definition ica_ret3 : Z := 0x87a6c.   (* after jal read *)
Definition ica_ret4 : Z := 0x87acc.   (* after jal memcmp, streaming-file mode *)
Definition ica_inflate : Z := 0x9f190.
Definition ica_read : Z := 0x466b8.
Definition ica_memcmp : Z := 0x466ac.
(** shad as the shift the image computes *)
Lemma ica_shad_shr : forall a, shad a = Z.shiftr a 3 + SHB.
Proof.
intro a.
unfold shad.
rewrite Z.shiftr_div_pow2 by lia.
reflexivity.
Qed.
(** the 40-granule shadow of r survives a write that munch W allows, when W is disjoint from it *)
Lemma ica_zshR_tr : forall W (m m' : mem) R, zshR psegs m R 40 -> munch W m m' -> disjoint_from W (shad R) 40 ->
  zshR psegs m' R 40.
Proof.
intros W m m' R Z Hm Hd.
unfold zshR in *.
apply (bytes_at_transport psegs W m m' (shad R) (repeat z8 40)); [exact Z | exact Hm | rewrite repeat_length; exact Hd].
Qed.
(** after a store covered by munch W: re-establish the shadow of r on the new memory *)
Ltac zs_tr := match goal with | Z0 : zshR psegs ?m1 ?R1 40, MU : munch ?W ?m1 ?m2 |- _ => let D := fresh "ZD" in
  assert (D : disjoint_from W (shad R1) 40) by (rewrite ica_shad_shr; cbn [disjoint_from]; repeat split;
  first [lia | exact I]); pose proof (ica_zshR_tr W m1 m2 R1 Z0 MU D) as ZSN end.
(** a ro_cells assertion survives a write that munch W allows, when W is disjoint from it *)
Lemma ica_ro_tr : forall W (m m' : mem) A cs, ro_cells psegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> ro_cells psegs m' A cs.
Proof.
intros W m m' A cs [WF BA] Hm Hd.
unfold ro_cells, cells_at.
split; [exact WF|].
apply (bytes_at_transport psegs W m m' A (cells_bytes cs) BA Hm).
rewrite (cells_bytes_length cs WF).
exact Hd.
Qed.
(** a shadow run of k granules survives a write that munch W allows, when W is disjoint from it *)
Lemma ica_zshK_tr : forall W (m m' : mem) S k, zshR psegs m S k -> munch W m m' -> disjoint_from W (shad S) (Z.of_nat k)
  -> zshR psegs m' S k.
Proof.
intros W m m' S k Z Hm Hd.
unfold zshR in *.
apply (bytes_at_transport psegs W m m' (shad S) (repeat z8 k)); [exact Z | exact Hm | rewrite repeat_length; exact Hd].
Qed.
Ltac zp_tr := match goal with | Z0 : zshR psegs ?m1 ?P1 54, MU : munch ?W ?m1 ?m2 |- _ => let D := fresh "ZPD" in
  assert (D : disjoint_from W (shad P1) (Z.of_nat 54)) by
  (rewrite ica_shad_shr; cbn [disjoint_from]; repeat split; first [lia | exact I]);
  pose proof (ica_zshK_tr W m1 m2 P1 54 Z0 MU D) as ZPN end.
Lemma ica_shz1 : forall segs (m : mem) S (a : word), zshR segs m S 1 -> a = wz (Z.shiftr S 3 + SHB) ->
  ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
intros segs m S a ZS ->.
unfold zshR, shad in ZS.
rewrite !Z.shiftr_div_pow2 by lia.
change (2 ^ 3) with 8.
apply (u8ro_read segs m (S / 8 + SHB) (repeat z8 1) 0 z8); [exact ZS | reflexivity | lia | unfold wa; f_equal; lia].
Qed.
Ltac solve_load_shz1 segs := match goal with | |- context [ov_read_bytes segs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1]
  => match goal with | ZS : zshR segs m ?E 1 |- _ => rewrite (ica_shz1 segs m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by
  reflexivity end end.
Local Ltac solve_load ::= first [ solve_load_shz1 psegs | solve_load_sh1 psegs | solve_load_shzR psegs
  | solve_load_shzL psegs | solve_load_base | solve_load_image ].
Definition ica_mb (W : list (Z * Z)) (m m' : mem) : Prop := munch W m m'.
Lemma ica_rw_tr : forall W (m m' : mem) A cs, rw_cells psegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> wmono psegs m m' -> rw_cells psegs m' A cs.
Proof.
intros W m m' A cs [CA WA] Hm Hd Hw.
split.
- unfold cells_at in *.
destruct CA as [WF BA].
split; [exact WF|].
apply (bytes_at_transport psegs W m m' A (cells_bytes cs) BA Hm).
rewrite (cells_bytes_length cs WF).
exact Hd.
- exact (wr_at_transport psegs m m' A _ WA Hw).
Qed.

Definition ica_frame (c0 : cell) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [c0; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** a4 after the post-inflate code: 1 when inflate returned Z_STREAM_END (the store of inf_end), else untouched *)
Definition ica_a4 (RET : Z) (a4 : word) : word := if RET =? 1 then wz 1 else a4.

(** [a, a+n) and [b, b+k) are disjoint *)
Definition ica_far (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.

(** the shadow of r: 40 zero granules, below the stack, off r *)
Definition ica_shR (m : mem) (lo R : Z) : Prop :=
  R mod 8 = 0 /\ zshR psegs m R 40 /\ shad R + 40 <= lo /\ ica_far (shad R) 40 R 320.

(** the shadow of r and of pl (54 granules) for segment 1 *)
Definition ica_shP (m : mem) (lo R PL : Z) : Prop :=
  ica_shR m lo R /\ PL mod 8 = 0 /\ zshR psegs m PL 54 /\ shad PL + 54 <= lo /\ ica_far (shad PL) 54 R 320.

(** after inflate: also the shadow of the step's out cell (S3 + 248) and of the moved flag *)
Definition ica_shM (m : mem) (lo R MV S3 : Z) : Prop :=
  ica_shR m lo R /\ S3 mod 8 = 0 /\ zshR psegs m (S3 + 248) 1 /\ zshR psegs m MV 1 /\
  shad (S3 + 248) + 1 <= lo /\ shad MV + 1 <= lo /\
  ica_far (shad (S3 + 248)) 1 R 320 /\ ica_far (shad (S3 + 248)) 1 MV 4 /\
  ica_far (shad MV) 1 R 320 /\ ica_far (shad MV) 1 MV 4 /\ ica_far (shad R) 40 MV 4.

(** the cells every post-inflate path reads or writes (U_inflate_call's ic_common, read through this binary) *)
Definition ica_common (m : mem) (R MV S3 SOUT AOUT AIN2 EFD OB : Z) (xie xmv : word) : Prop :=
  ro_cells psegs m (S3 + 248) [C8 (wz SOUT)] /\ ro_cells psegs m (R + 152) [C4 (wz AOUT)]
  /\ ro_cells psegs m (R + 128) [C4 (wz AIN2)] /\ rw_cells psegs m (R + 256) [C4 xie]
  /\ rw_cells psegs m MV [C4 xmv] /\ ro_cells psegs m (R + 288) [C4 (wz EFD)]
  /\ ro_cells psegs m (R + 240) [C8 (wz OB)].

(** Segment 1: entry to inflate's entry.  As ic_s1: the step is pl->i[ik % ni]; is.next_out / is.avail_out set,
    ik advanced.  s6 = the shadow offset, s7 / s8 / s10 / s11 the shadow addresses of r+240, r+128, the step's out
    cell, r+152; s2 = r+240, s3 = r+128, s4 = r+152, s5 = the step's out cell, s9 = is.avail_in. *)
Definition ica_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL MV OB IK NI AIN SIN SOUT SFL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> rta_shadow_dyn + 8 <= lo ->
    UA_run_end.rta_shadow_cells m ->
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 432 <= 2 ^ 64 ->
    ica_shP m lo R PL ->
    ro_cells psegs m R [C8 (wz PL)] ->
    ro_cells psegs m (R + 128) [C4 (wz AIN)] -> 0 <= AIN < 2 ^ 31 ->
    rw_cells psegs m (R + 144) [C8 x1; C4 x2] ->
    ro_cells psegs m (R + 240) [C8 (wz OB)] ->
    rw_cells psegs m (R + 248) [C8 (wz IK)] -> 0 <= IK < 2 ^ 64 - 1 ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> 1 <= NI <= 8 ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 248) [C8 (wz SOUT)] ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 256) [C4 (wz SFL)] ->
    0 <= SOUT < 2 ^ 64 -> 0 <= SFL < 2 ^ 31 ->
    (R + 320 <= PL \/ PL + 432 <= R) ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) -> (bv_unsigned sp <= PL \/ PL + 432 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk : list byte) (a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz ica_ret1) (wz (bv_unsigned sp - 112)) gp tp t0 t1 t2 (wz R) (wz MV) (wz (R + 120))
                               (wz SFL) a2' a3' a4' a5 a6 a7 (wz (R + 240)) (wz (R + 128)) (wz (R + 152))
                               (wz (PL + 24 * (IK mod NI) + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128)))
                               (wz AIN) (wz (shad (PL + 24 * (IK mod NI) + 248))) (wz (shad (R + 152)))
                               t3 t4 t5 t6)
                          F (wz ica_inflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 112) (ica_frame (CB 8 jk) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo (bv_unsigned sp - 112)
                 /\ rw_cells psegs m' (R + 144) [C8 (wz OB); C4 (wz SOUT)]
                 /\ rw_cells psegs m' (R + 248) [C8 (wz (IK + 1))]
                 /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz MV) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rta_inflate_call_entry) fc None m (seg_rom psegs)).
 Definition fz := ro_cells.
 Ltac s1ro W H MU PL IK NI := lazymatch type of H with | fz _ _ ?A ?cs => let D := fresh "D" in
   assert (D : disjoint_from W A (Z.of_nat (cells_size cs))) by (cbn; repeat split; first [lia | exact I]); let HN :=
   fresh "RT" in pose proof (ica_ro_tr W _ _ A cs H MU D) as HN;
   try (replace (PL + 24 * (IK mod NI) + 248) with (PL + 240 + 24 * (IK mod NI) + 8) in HN by lia);
   try (replace (PL + 24 * (IK mod NI) + 256) with (PL + 240 + 24 * (IK mod NI) + 16) in HN by lia) end.
 Ltac s1walk := let n := eval vm_compute in ica_inflate in
   repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 n) _ _ _ _) => fail | _ => idtac end; try if_false;
     first [zsl | zstep]).
   Ltac s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU := lazymatch type of MU with | munch ?W _ _ => let D1 := fresh "D" in
     let D2 := fresh "D" in assert (D1 : disjoint_from W (shad R) 40) by
     (rewrite ica_shad_shr; cbn [disjoint_from]; repeat split; first [lia | exact I]);
     assert (D2 : disjoint_from W (shad PL) 54) by
     (rewrite ica_shad_shr; cbn [disjoint_from]; repeat split; first [lia | exact I]);
     pose proof (ica_zshR_tr W _ _ R ZSRO MU D1); pose proof (ica_zshK_tr W _ _ PL 54 ZSPO MU D2);
     s1ro W CSOO MU PL IK NI; s1ro W CSFO MU PL IK NI end.
Theorem ica_s1_proof : ica_s1_stmt.
Proof. unfold ica_s1_stmt, rta_inflate_call_entry, ica_ret1, ica_inflate, ica_frame. intros until SFL. intros ST LO LO2 SC HR0 HR1 HP0 HP1 SHP CPL CAIN RAIN R144 COB CIK RIK CNI RNI CSO CSF RSO RSFL DJ D1 D2 MI. unfold UA_run_end.rta_shadow_cells in SC. destruct SC as [G1 G2]. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LO2. pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX. pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). destruct SHP as [SHR [PM [ZSP [SLP FAP]]]]. destruct SHR as [RM [ZSR [SLR FAR]]]. unfold ica_far in FAP, FAR. pose proof (CSO : fz psegs m _ _) as CSOO. pose proof (CSF : fz psegs m _ _) as CSFO. pose proof ZSR as ZSRO. pose proof ZSP as ZSPO. repeat rewrite ica_shad_shr in *. carve_frame 112%nat ST. s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU. s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU. s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU. s1walk. rewrite (U_inflate_call.ic_remu_zx32 IK NI) by lia. rewrite (U_inflate_call.ic_times24 (IK mod NI)) by lia. s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU. s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU. s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU. s1walk. rewrite !U_run_init.ri_sx32_small by lia. replace (PL + 240 + 24 * (IK mod NI) + 8) with (PL + 24 * (IK mod NI) + 248) by lia. rewrite (Z.mod_small (PL + 24 * (IK mod NI) + 248) 18446744073709551616) by lia. apply evt_done. do 5 eexists. split; [|repeat (first [eassumption | exact MI | exact WM | split])]. repeat rewrite ica_shad_shr. reflexivity. Qed.


Lemma ic_moved_pos : forall k a b, 0 < k -> ic_moved k a b = 1.
Proof. intros k a b H. unfold ic_moved. destruct (Z.eqb_spec k 0); [lia | reflexivity]. Qed.

(** one zero shadow byte, where the image reads it *)
Lemma ica_sh1 : forall (m : mem) a, zshR psegs m a 1 -> ro_cells psegs m (Z.shiftr a 3 + SHB) [C1 z8].
Proof. intros m a H. rewrite <- ica_shad_shr. split; [exact (conj I I) | exact H]. Qed.

(** one step and the branch it ends in; only the second side is possible *)
Local Ltac bbr :=
  let K := fresh "K" in zstep; if_cases K; zify_cond K;
  [ first [ exfalso; lia | rewrite UU_rt_cur.land7_mod8 in K by lia; exfalso; lia ] | clear K ].

(** From inflate's return (0x148) to the test of the descriptor (0x1e8): r->ie and *moved are written.  Inflate's three
    return values meet at 0x1ac, before *moved is written, and there the case "no bytes came" meets the other.  The five
    segments after inflate begin with this one. *)
Lemma ica_moved_step : forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (xie xmv : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB : Z),
  ica_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
  ica_shM m lo R MV S3 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m' : mem,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz EFD) (wz SOUT) (wz AOUT)
                             (wz (ic_moved (SOUT - AOUT) AIN2 AIN)) (ica_a4 RET a4) a5 a6 a7 (wz OB) (wz (R + 288))
                             (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 288))) (wz (shad (R + 128)))
                             (wz AIN) (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
                        F (wz (symaddr (Symbols.Asan.s_inflate_call + 0x1e8))) fc None m' (seg_rom psegs)
               /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
               /\ rw_cells psegs m' MV [C4 (wz (ic_moved (SOUT - AOUT) AIN2 AIN))])
    (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
             (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
             (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
        F (wz ica_ret1) fc None m (seg_rom psegs)).
Proof.
  unfold ica_ret1. intros until OB. intros CM RG CK MI.
  destruct CM as (CSO & CAO & CAI & CIE & CMV & CFD & COB).
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & HRET & HAO & HSO & HAI2 & HAI & HFD & DJ1 & DJ2 & DJ3).
  destruct CK as ((RA & ZR & SH1 & SH2) & AS3 & SS3 & SMV & _ & _ & XS1 & _ & XM1 & XM2 & DMV).
  apply ica_sh1 in SS3. apply ica_sh1 in SMV.
  rewrite !ica_shad_shr. unfold ica_far in *. rewrite ?ica_shad_shr in XS1, XM1, XM2.
  unfold zshR, shad, SHB in ZR, SH1, SH2, DMV. cbn [repeat] in ZR.
  pose proof (wmono_refl psegs m) as WM.
  apply (evt_cut psegs (fun ms => exists (x0 : word) (m' : mem),
     ms = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) x0 (wz SOUT) (wz AOUT)
               (wz (ic_moved (SOUT - AOUT) AIN2 AIN)) (ica_a4 RET a4) a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (Z.shiftr (R + 240) 3 + SHB))
               (wz (Z.shiftr (R + 128) 3 + SHB)) (wz AIN) (wz (Z.shiftr (S3 + 248) 3 + SHB))
               (wz (Z.shiftr (R + 152) 3 + SHB)) t3 t4 t5 t6)
             F (wz (symaddr (Symbols.Asan.s_inflate_call + 0x1ac))) fc None m' (seg_rom psegs)
     /\ munch [(R + 256, R + 260)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
     /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)])).
  - pose proof (munch_refl [(R + 256, R + 260)]%Z m) as MU. clear SMV CMV CFD COB.
    destruct HRET as [-> | [-> | ->]]; unfold ic_ie, ica_a4; cbn [Z.eqb Pos.eqb].
    all: zstep; zstep; if_cases KR; zify_cond KR; try (exfalso; lia); clear KR.
    3: zstep; bbr.
    all: zstep; bbr.
    all: do 2 zstep; bbr.
    all: do 3 zstep; if_cases KE; zify_cond KE; try (exfalso; lia); clear KE.
    2: do 4 zstep; bbr; zstep; U_run_init.zsl.
    all: rewrite (ic_zx32_small AOUT) by lia.
    all: zstep; if_cases KD; zify_cond KD.
    all: try (assert (SOUT = AOUT) by lia; subst SOUT; zstep; bbr; do 3 zstep; rewrite U_run_init.ri_sx32_small by lia;
              rewrite (unsigned_lit AIN2), ic_moved0, <- (Z.sub_diag AOUT) by lia).
    all: rewrite ?(ic_moved_pos (SOUT - AOUT)) by lia.
    all: apply evt_done; do 2 eexists; split; [reflexivity | repeat (split; [eassumption|]); eassumption].
  - pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU. clear CIE HRET SS3. post_call psegs m.
    do 3 zstep. bbr. U_run_init.zsl. zstep. bbr. do 5 zstep. bbr. do 2 zstep. rewrite U_run_init.ri_sx32_small by lia.
    apply evt_done. eexists. split; [reflexivity | repeat (split; [eassumption|]); eassumption].
Qed.

(** whole-file mode, got = 0: expect returns 0 at once; inflate_call returns 0. *)
Definition ica_s2m0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ica_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ica_shM m lo R MV S3 ->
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
          F (wz ica_ret1) fc None m (seg_rom psegs)).

Theorem ica_s2m0_proof : ica_s2m0_stmt.
Proof.
  unfold ica_s2m0_stmt, ica_frame. intros until EO.
  intros ST LO FR CM RG CK HEFD HSA HEN HEO HEOR HENB D1 D2 MI.
  eapply evt_cut; [eapply ica_moved_step; [exact CM | exact RG | exact CK | exact MI]|].
  destruct RG as (R0 & R1 & M0 & M1 & _ & _ & _ & HAO & HSO & _ & _ & HFD & DJ1 & _).
  destruct CM as (_ & _ & _ & _ & _ & CFD & _).
  destruct CK as ((RA & ZR & SH1 & SH2) & _ & _ & _ & _ & _ & _ & _ & _ & _ & DMV).
  rewrite !ica_shad_shr. unfold ica_far in *. unfold zshR, shad, SHB in ZR, SH1, SH2, DMV.
  cbn [repeat] in ZR. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)]%Z m) as MU.
  subst SOUT. rewrite Z.sub_diag. post_call psegs m.
  zstep. if_cases KS; zify_cond KS; [ | exfalso; lia ].
  do 4 zstep. bbr.
  do 4 zstep. bbr.
  do 3 zstep. bbr.
  zstep. if_cases KB; zify_cond KB; [ | exfalso; lia ].
  zstep. bbr.
  do 18 zstep.
  release_frame FR ST (bv_unsigned sp + 112).
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|].
  split; [first [ eassumption | match goal with
                                | H : rw_cells psegs ?M ?a [C8 ?v] |- rw_cells psegs ?M ?a [C8 ?w] =>
                                    replace w with v by (f_equal; lia); exact H
                                end ] |].
  repeat (split; [eassumption|]). eassumption.
Qed.


(** whole-file mode, got > 0 and room in the expected bytes: on to memcmp(obuf, exp + exp_off, got). *)
Definition ica_s2m1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EXP EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ica_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ica_shM m lo R MV S3 ->
    EFD < 0 -> AOUT < SOUT ->
    ro_cells psegs m (R + 264) [C8 (wz EXP); C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] ->
    0 <= EO <= EN -> 0 <= EXP -> EXP + EN < 2 ^ 64 -> SOUT - AOUT <= EN - EO -> 0 <= OB < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a4' : word) (m' : mem),
                 ms' = MS (mkR (wz ica_ret2) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz OB) (wz (EXP + EO))
                               (wz (SOUT - AOUT)) (wz 1) (ica_a4 RET a4) a5 a6 a7 (wz OB) (wz (R + 280))
                               (wz (shad (R + 280))) (wz EO) (wz SHB) (wz (shad (R + 288))) (wz (shad (R + 128)))
                               (wz AIN) (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
                          F (wz ica_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ica_ret1) fc None m (seg_rom psegs)).

Theorem ica_s2m1_proof : ica_s2m1_stmt.
Proof.
  unfold ica_s2m1_stmt, ica_ret2, ica_memcmp, ica_frame. intros until EO.
  intros ST LO FR CM RG CK HEFD HAS HEX HEO HEOR HE1 HE2 HE3 HOB D1 D2 MI.
  eapply evt_cut; [eapply ica_moved_step; [exact CM | exact RG | exact CK | exact MI]|].
  destruct RG as (R0 & R1 & M0 & M1 & _ & _ & _ & HAO & HSO & _ & _ & HFD & DJ1 & _).
  destruct CM as (_ & _ & _ & _ & _ & CFD & _).
  destruct CK as ((RA & ZR & SH1 & SH2) & _ & _ & _ & _ & _ & _ & _ & _ & _ & DMV).
  rewrite !ica_shad_shr. unfold ica_far in *. unfold zshR, shad, SHB in ZR, SH1, SH2, DMV.
  cbn [repeat] in ZR. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  rewrite ic_moved_pos by lia. post_call psegs m.
  zstep. if_cases KS; zify_cond KS; [ | exfalso; lia ].
  do 4 zstep. bbr.
  do 4 zstep. bbr.
  do 3 zstep. bbr.
  zstep. if_cases KB; zify_cond KB; [ exfalso; lia | ].
  do 4 zstep. bbr.
  do 5 zstep.
  apply evt_done. exists (wz 0). eexists. split; [ rewrite (Z.add_comm EXP EO); reflexivity | ].
  repeat (split; [eassumption|]). eassumption.
Qed.

(** streaming-file mode, got = 0: expect returns 0 at once; inflate_call returns 0. *)
Definition ica_s2f0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ica_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ica_shM m lo R MV S3 ->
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
          F (wz ica_ret1) fc None m (seg_rom psegs)).

Theorem ica_s2f0_proof : ica_s2f0_stmt.
Proof.
  unfold ica_s2f0_stmt, ica_frame. intros until OB.
  intros ST LO FR CM RG CK HEFD HSA ROB D1 D2 MI.
  eapply evt_cut; [eapply ica_moved_step; [exact CM | exact RG | exact CK | exact MI]|].
  destruct RG as (R0 & R1 & M0 & M1 & _ & _ & _ & HAO & HSO & _ & _ & HFD & DJ1 & _).
  destruct CM as (_ & _ & _ & _ & _ & CFD & _).
  destruct CK as ((RA & ZR & SH1 & SH2) & _ & _ & _ & _ & _ & _ & _ & _ & _ & DMV).
  rewrite !ica_shad_shr. unfold ica_far in *. unfold zshR, shad, SHB in ZR, SH1, SH2, DMV.
  cbn [repeat] in ZR. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  subst SOUT. rewrite Z.sub_diag. post_call psegs m.
  bbr.
  zstep. if_cases KZ; zify_cond KZ; [ | exfalso; lia ].
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 112).
  apply evt_done. do 5 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.


(** streaming-file mode, got > 0, the buffered expected bytes used up (e_off = e_have): on to read(efd, ebuf, min(got, 65536)); sp+0 is set to ((r+288) & 7) + 3. *)
Definition ica_s2fr_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EBUF EH : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ica_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ica_shM m lo R MV S3 ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] -> 0 <= EBUF < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ica_ret3) sp gp tp t0 t1 t2 (wz (R + 296)) (wz (SOUT - AOUT)) (wz EFD) (wz EBUF)
                               (wz (Z.min (SOUT - AOUT) 65536)) (wz 1) (ica_a4 RET a4) a5 a6 a7 (wz OB) (wz (R + 288))
                               (wz (R + 312)) (wz (R + 304)) (wz SHB) (wz (shad (R + 288))) (wz (shad (R + 128)))
                               (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ica_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ica_frame (C8 (wz (((R + 288) mod 8) + 3))) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp, bv_unsigned sp + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ica_ret1) fc None m (seg_rom psegs)).

Theorem ica_s2fr_proof : ica_s2fr_stmt.
Proof.
  unfold ica_s2fr_stmt, ica_ret3, ica_read, ica_frame. intros until EH.
  intros ST LO FR CM RG CK HEFD HAS HOB CEB REB REH D1 D2 MI.
  eapply evt_cut; [eapply ica_moved_step; [exact CM | exact RG | exact CK | exact MI]|].
  destruct RG as (R0 & R1 & M0 & M1 & _ & _ & _ & HAO & HSO & _ & _ & HFD & DJ1 & _).
  destruct CM as (_ & _ & _ & _ & _ & CFD & _).
  destruct CK as ((RA & ZR & SH1 & SH2) & _ & _ & _ & _ & _ & _ & _ & _ & _ & DMV).
  rewrite !ica_shad_shr. unfold ica_far in *. unfold zshR, shad, SHB in ZR, SH1, SH2, DMV.
  cbn [repeat] in ZR. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
  set (SPZ := bv_unsigned sp) in *.
  assert (ESP : sp = wz SPZ) by (subst SPZ; symmetry; apply Z_to_bv_bv_unsigned).
  clearbody SPZ. subst sp.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (SPZ, SPZ + 8)]%Z m) as MU.
  rewrite ic_moved_pos by lia. post_call psegs m.
  bbr. bbr.
  do 7 zstep. U_run_init.zsl. do 4 zstep.
  zstep. bbr.
  zstep. bbr.
  do 2 zstep. bbr.
  do 2 zstep.
  zstep. if_cases KH; zify_cond KH;
    [ rewrite (Z.min_l (SOUT - AOUT) 65536) by lia | zstep; rewrite (Z.min_r (SOUT - AOUT) 65536) by lia ].
  all: zstep; bbr.
  all: zstep; bbr.
  all: do 3 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: rewrite ?UU_rt_cur.land7_mod8 in * by lia.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: repeat (split; [eassumption|]); eassumption.
Qed.

(** streaming-file mode, got > 0, buffered expected bytes left (e_off < e_have): on to memcmp(obuf, ebuf + e_off, min(e_have - e_off, got)); sp+0 is set to ((r+288) & 7) + 3. *)
Definition ica_s2fc_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xie xmv : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EBUF EH EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    ica_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    ica_shM m lo R MV S3 ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EOFF)] ->
    0 <= EBUF -> 0 <= EOFF < EH -> EBUF + EH < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 112 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ica_ret4) sp gp tp t0 t1 t2 (wz (R + 296)) (wz (SOUT - AOUT)) (wz OB)
                               (wz (EBUF + EOFF)) (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz 1) (ica_a4 RET a4) a5 a6 a7
                               (wz OB) (wz (R + 288)) (wz (R + 312)) (wz (R + 304))
                               (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz (shad (R + 288))) (wz EOFF)
                               (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ica_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ica_frame (C8 (wz (((R + 288) mod 8) + 3))) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp, bv_unsigned sp + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz (R + 240)) (wz (R + 128))
               (wz (R + 152)) (wz (S3 + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128))) (wz AIN)
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3 t4 t5 t6)
          F (wz ica_ret1) fc None m (seg_rom psegs)).

Theorem ica_s2fc_proof : ica_s2fc_stmt.
Proof.
  unfold ica_s2fc_stmt, ica_ret4, ica_memcmp, ica_frame. intros until EOFF.
  intros ST LO FR CM RG CK HEFD HAS HOB CEB HEB HEX HEH D1 D2 MI.
  eapply evt_cut; [eapply ica_moved_step; [exact CM | exact RG | exact CK | exact MI]|].
  destruct RG as (R0 & R1 & M0 & M1 & _ & _ & _ & HAO & HSO & _ & _ & HFD & DJ1 & _).
  destruct CM as (_ & _ & _ & _ & _ & CFD & _).
  destruct CK as ((RA & ZR & SH1 & SH2) & _ & _ & _ & _ & _ & _ & _ & _ & _ & DMV).
  rewrite !ica_shad_shr. unfold ica_far in *. unfold zshR, shad, SHB in ZR, SH1, SH2, DMV.
  cbn [repeat] in ZR. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
  set (SPZ := bv_unsigned sp) in *.
  assert (ESP : sp = wz SPZ) by (subst SPZ; symmetry; apply Z_to_bv_bv_unsigned).
  clearbody SPZ. subst sp.
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (SPZ, SPZ + 8)]%Z m) as MU.
  rewrite ic_moved_pos by lia. post_call psegs m.
  bbr. bbr.
  do 7 zstep. U_run_init.zsl. do 4 zstep.
  zstep. bbr.
  zstep. bbr.
  do 2 zstep.
  zstep. if_cases KQ; zify_cond KQ; [ | exfalso; lia ].
  zstep. bbr.
  zstep. bbr.
  do 3 zstep.
  zstep. if_cases KH; zify_cond KH;
    [ rewrite (Z.min_l (EH - EOFF) (SOUT - AOUT)) by lia | zstep; rewrite (Z.min_r (EH - EOFF) (SOUT - AOUT)) by lia ].
  all: zstep; bbr.
  all: do 5 zstep.
  all: rewrite ?UU_rt_cur.land7_mod8 in * by lia.
  all: apply evt_done; eexists; split; [rewrite ?(Z.add_comm EBUF EOFF); reflexivity|].
  all: repeat (split; [eassumption|]); eassumption.
Qed.

(** whole-file mode, memcmp returned 0 (the bytes matched): exp_off += got; inflate_call returns 0. *)
Definition ica_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (CB 8 jk) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ica_shR m lo R ->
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
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (R + 280)) (wz (shad (R + 280)))
               (wz EO) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ica_ret2) fc None m (seg_rom psegs)).

Theorem ica_s3_proof : ica_s3_stmt.
Proof. unfold ica_s3_stmt, ica_ret2, ica_frame. intros until EO. intros ST LO FR HR0 HR1 SHR EOR EON KN EOK DJ MI. pose proof (munch_refl [(R + 280, R + 288)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). destruct SHR as [RM [ZS [SL FA]]]. repeat rewrite ica_shad_shr in *. zstep. if_false. zstep. zstep. if_false. zstep. zsl. zstep. do 15 zstep. release_frame FR ST (bv_unsigned sp + 112). finish. Qed.


(** streaming-file mode, read returned [N] < 0: inflate_call returns 1. *)
Definition ica_s4n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (x0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo N : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (C8 x0) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    - 2 ^ 63 <= N < 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 112))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ica_ret3) fc None m (seg_rom psegs)).

Theorem ica_s4n_proof : ica_s4n_stmt.
Proof. unfold ica_s4n_stmt, ica_ret3, ica_frame. intros until N. intros ST LO FR NEG MI. zstep. if_cases KA; zify_cond KA; [|exfalso; lia]. do 16 zstep. release_frame FR ST (bv_unsigned sp + 112). apply evt_done. split; [reflexivity | exact ST]. Qed.


(** streaming-file mode, read returned [N] > 0 bytes into ebuf: e_have = N, e_off = 0; on to
    memcmp(q, ebuf, min(N, k)) with k the bytes still to check. *)
Definition ica_s4p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s7 s8 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xeh xeo : word) (x0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K Q N EBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (C8 x0) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ica_shR m lo R ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF)] -> rw_cells psegs m (R + 304) [C8 xeh; C8 xeo] ->
    0 <= EBUF < 2 ^ 64 -> 0 < N < 2 ^ 63 -> 1 <= K < 2 ^ 32 -> 0 <= Q < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ica_ret4) sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz Q) (wz EBUF)
                               (wz (Z.min N K)) a3 a4 a5 a6 a7 (wz Q) s3 (wz (R + 312)) (wz (R + 304))
                               (wz (Z.min N K)) s7 (wz 0) (wz (shad (R + 312))) (wz (shad (R + 304)))
                               (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ica_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 304) [C8 (wz N); C8 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ica_frame (C8 x0) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 304, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz N) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 (wz (R + 312))
               (wz (R + 304)) s6 s7 s8 (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296)))
               t3 t4 t5 t6)
          F (wz ica_ret3) fc None m (seg_rom psegs)).

Theorem ica_s4p_proof : ica_s4p_stmt.
Proof. unfold ica_s4p_stmt, ica_ret3, ica_memcmp, ica_ret4, ica_frame. intros until EBUF. intros ST LO FR HR0 HR1 SHR RO RW EBR NR KR QR DJ MI. pose proof (munch_refl [(R + 304, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). destruct SHR as [RM [ZS [SL FA]]]. unfold ica_far in FA. pose proof ZS as ZSO. repeat rewrite ica_shad_shr in *. zstep. if_cases KN1; zify_cond KN1; [exfalso; lia|]. zstep. if_cases KN2; zify_cond KN2; [exfalso; lia|]. zstep. zstep. if_false. zsl. assert (ZD1 : disjoint_from [(R + 304, R + 320)]%Z (shad R) 40) by (rewrite ica_shad_shr; cbn [disjoint_from]; repeat split; lia). pose proof (ica_zshR_tr [(R + 304, R + 320)]%Z m m0 R ZSO MU ZD1) as ZSN. zstep. zstep. if_false. zsl. pose proof (ica_zshR_tr [(R + 304, R + 320)]%Z m m1 R ZSO MU ZD1) as ZSN2. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. zstep. zstep. if_cases KB. - zify_cond KB. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. rewrite Z.min_l by lia. try rewrite Z.sub_0_r. try rewrite Z.add_0_r. apply evt_done. exists m1. split; [reflexivity|]. split; [exact RW | split; [exact FR | split; [exact ST | split; [exact MU | split; [exact WM | exact MI]]]]]. - zify_cond KB. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. rewrite Z.min_r by lia. try rewrite Z.add_0_r. apply evt_done. exists m1. split; [reflexivity|]. split; [exact RW | split; [exact FR | split; [exact ST | split; [exact MU | split; [exact WM | exact MI]]]]]. Qed.


(** streaming-file mode, memcmp returned 0 and the chunk [K] was the last one (k = chunk):
    e_off += K; inflate_call returns 0. *)
Definition ica_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s3 s5 s7 s10 s11 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xeo : word) (x0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K Q EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (C8 x0) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ica_shR m lo R ->
    rw_cells psegs m (R + 312) [C8 xeo] ->
    1 <= K < 2 ^ 32 -> 0 <= Q -> Q + K < 2 ^ 64 -> 0 <= EOFF -> EOFF + K < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz (EOFF + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 112)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 (wz (R + 312)) s5 (wz K) s7
               (wz EOFF) (wz (shad (R + 312))) s10 s11 t3 t4 t5 t6)
          F (wz ica_ret4) fc None m (seg_rom psegs)).

Theorem ica_s5r_proof : ica_s5r_stmt.
Proof. unfold ica_s5r_stmt, ica_ret4, ica_frame. intros until EOFF. intros ST LO FR HR0 HR1 SHR XEO KR QN QK EON EOK DJ MI. pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). destruct SHR as [RM [ZS [SL FA]]]. repeat rewrite ica_shad_shr in *. zstep. if_false. zstep. zstep. if_false. zstep. zstep. zstep. zsl. zstep. nt_br. do 18 zstep. release_frame FR ST (bv_unsigned sp + 112). replace (EOFF + K) with (K + EOFF) by lia. finish. Qed.


(** streaming-file mode, memcmp returned 0, more to check (S5 < k), and the chunk used up the buffered bytes
    (e_off + S5 = e_have): q += S5, k -= S5, e_off = e_have; round the loop to read(efd, ebuf, min(k, 65536)). *)
Definition ica_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xeo : word) (x0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q EBUF EH EOFF S5 EFD : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ica_frame (C8 x0) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> ica_shR m lo R ->
    ro_cells psegs m (R + 288) [C4 (wz EFD)] -> rw_cells psegs m (R + 312) [C8 xeo] ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH)] ->
    0 <= EFD < 2 ^ 31 -> 1 <= S5 < K -> K < 2 ^ 32 -> 0 <= Q -> Q + K < 2 ^ 64 ->
    0 <= EOFF -> EOFF + S5 = EH -> EH < 2 ^ 64 -> 0 <= EBUF < 2 ^ 64 ->
    (bv_unsigned sp + 112 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ica_ret3) sp gp tp t0 t1 t2 (wz (R + 296)) (wz (K - S5)) (wz EFD) (wz EBUF)
                               (wz (Z.min (K - S5) 65536)) a3 a4 a5 a6 a7 (wz (Q + S5)) (wz (R + 288))
                               (wz (R + 312)) (wz (R + 304)) (wz EH) (wz (shad (R + 288))) (wz EOFF)
                               (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
                          F (wz ica_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz EH)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ica_frame (C8 x0) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (R + 296)) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) (wz (R + 288))
               (wz (R + 312)) (wz (R + 304)) (wz S5) (wz (shad (R + 288))) (wz EOFF) (wz (shad (R + 312)))
               (wz (shad (R + 304))) (wz (shad (R + 296))) t3 t4 t5 t6)
          F (wz ica_ret4) fc None m (seg_rom psegs)).

Theorem ica_s5c_proof : ica_s5c_stmt.
Proof. unfold ica_s5c_stmt, ica_read, ica_ret4, ica_frame. intros until EFD. intros ST LO FR HR0 HR1 SHR RO RW ROE EFB SK KB QB QK EO0 EQ EHB EBB DJ MI. pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). destruct SHR as [RM [ZS [SL FA]]]. unfold ica_far in FA. pose proof ZS as ZSO. repeat rewrite ica_shad_shr in *. zstep. if_false. zstep. zstep. if_false. zstep. zstep. zstep. zsl. assert (ZD : disjoint_from [(R + 312, R + 320)]%Z (shad R) 40) by (rewrite ica_shad_shr; cbn [disjoint_from]; repeat split; lia). pose proof (ica_zshR_tr [(R + 312, R + 320)]%Z m m0 R ZSO MU ZD) as ZSN. zstep. if_cases KL; zify_cond KL; [|exfalso; lia]. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. zstep. if_cases KQ; zify_cond KQ; [exfalso; lia|]. assert (EHQ : S5 + EOFF = EH) by lia. zstep. zstep. zstep. if_cases KM. - zify_cond KM. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. zstep. rewrite Z.min_l by lia. rewrite EHQ in *. rewrite U_run_init.ri_sx32_small by lia. apply evt_done. exists m0. split; [repeat f_equal; (try reflexivity); (match goal with |- ?G => fail 0 G end) |]. split; [exact RW | split; [exact FR | split; [exact ST | split; [exact MU | split; [exact WM | exact MI]]]]]. - zify_cond KM. zstep. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. zstep. rewrite Z.min_r by lia. rewrite EHQ in *. rewrite U_run_init.ri_sx32_small by lia. apply evt_done. exists m0. split; [repeat f_equal; (try reflexivity); (match goal with |- ?G => fail 0 G end) |]. split; [exact RW | split; [exact FR | split; [exact ST | split; [exact MU | split; [exact WM | exact MI]]]]]. Qed.

