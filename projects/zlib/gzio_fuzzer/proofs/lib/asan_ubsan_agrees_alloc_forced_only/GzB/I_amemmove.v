(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/bzip2/bzip2_compress_target/lib/K/A/I_memcpyw.v, with its module paths, module names, addresses and numbers changed; 251 of its 508 lines of code are new or changed and 282 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_pcap/lib/A/Bz/A/I_amemmovew.v
   (a working branch), the __asan_memmove walk, with its module paths changed and its code
   addresses moved from fuzz_pcap.asan's __asan_memmove (0x51c50) to fuzz_reply.asan's (0x52e04): the 220 words differ
   only in auipc/ld/jal relocations, so each pc keeps its offset (+0x11b4).  pcap's I_memcpyw.icells and
   I_amemcpy.stk_after_copy are restated here (amm_cells at fuzz_reply's cells; stk_after_copy unchanged) instead of
   importing the two memcpy walks. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/plugin-hostd/fuzz_reply/proofs/lib/A/Bz/A/I_amemmovew.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 72 of its 139 lines of code are new or changed and 436 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/I_amemmove.v of this fuzz target, with its module paths changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import R_imemmove I_amemmovew.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
Local Ltac zidle_nspz H A SP := lazymatch A with context [SP] => fail | _ => zidle1 H end.
Local Ltac zidle_beginz SP n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(SP - n, SP)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : ro_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u32arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u64arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : bytes_at segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8ro segs m ?A _ |- _ => zidle_nspz H A SP
    end
  end.

Definition amemmove_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (d : Z) (src : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(d, d + Z.of_nat (length src)); (bv_unsigned sp - 2224, bv_unsigned sp)] m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp) /\ bytes_at bsegs m' d src.

Lemma munch_merge_m : forall (W1 W2 W : list (Z * Z)) m1 m2 m3, munch W1 m1 m2 -> munch W2 m2 m3 ->
  (forall x, outside W x -> outside W1 x /\ outside W2 x) -> munch W m1 m3.
Proof. intros W1 W2 W m1 m2 m3 H1 H2 HW x Hx. destruct (HW _ Hx) as [A B]. rewrite (H2 x B). exact (H1 x A). Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Theorem amemmove_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (d s : Z) (src junk : list byte) (lo : Z),
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 s -> a2 = Z_to_bv 64 (Z.of_nat (length src)) ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 2224 -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp < 2^63 ->
  0 <= d <= s -> s + Z.of_nat (length src) <= 2^47 ->
  (Z.of_nat (length src) = 0 \/ s + Z.of_nat (length src) <= lo \/ bv_unsigned sp <= s) ->
  (Z.of_nat (length src) = 0 \/ d + Z.of_nat (length src) <= lo \/ bv_unsigned sp <= d) ->
  bytes_at bsegs m s src -> rw_cells bsegs m d [CB (length src) junk] ->
  chk_ok m s (Z.of_nat (length src)) -> chk_ok m d (Z.of_nat (length src)) -> m2s_cells m -> amm_inited m -> mem_inv bsegs m ->
  evt bsegs (amemmove_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc d src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x575c8) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros -> -> -> ST LO LOLO SPH DS SH SEPS SEPD SRC DST CS CD M2S (G2 & G1) MI.
  unfold kHighShadowEnd in *.
  set (n := Z.of_nat (length src)) in *.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (munch_refl [(d, d + n); (usp - 2224, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(usp - 2224, usp)] m) as MUf.
  assert (SRC0 : keep (bytes_at bsegs m s src)) by exact SRC. clear SRC.
  assert (DST0 : keep (rw_cells bsegs m d [CB (length src) junk])) by exact DST. clear DST.
  assert (N0 : 0 <= n) by lia.
  assert (RD : n = 0 \/ d + n <= 0x7fff8000 \/ 0x10007fff8007 <= d).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right]. destruct CD as (_ & _ & RO). destruct (RO ltac:(lia)) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (OFF : forall p, chk_ok m p n -> 0 <= p -> p + n <= 2^47 ->
            forall m', munch [(d, d + n); (usp - 2224, usp)] m m' -> chk_ok m' p n).
  { intros p CP P0 P1 m' MU'. apply (chk_ok_agree m m' p n CP P0 P1). apply (agree_of_munch _ _ _ _ MU'). intros x Hx.
    cbn [outside]. split; [lia| split; [lia| exact I]]. }
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  (* the prologue: frame, then asan_inited *)
  carve_frame 64%nat ST. rename FR into FRs. carve_frame 2080%nat ST.
  zidle_beginz usp 2144%Z MUz1 WMz1.
  do 10 step.
  zidle_end MUz1 WMz1.
  do 4 step. step. if_false.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (OFF s CS ltac:(lia) ltac:(lia) mm MU) as CS1;
    pose proof (OFF d CD ltac:(lia) ltac:(lia) mm MU) as CD1;
    assert (M2S1 : m2s_cells mm) by (destruct M2S as (M1 & M2 & M3); split; [| split];
      [ apply (rw_cells_agree bsegs m mm _ _ M1); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M2); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M3); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy; cbn in Hy |- *; lia ])
  end.
  call (amm_src RIP usp d s n); [exact ST| lia| unfold kHighShadowEnd; lia| lia| lia| lia| lia| lia| lia| exact CS1| exact M2S1| assumption|].
  lazymatch goal with H : stk bsegs _ lo (usp + -2144) |- _ => rename H into ST2 end.
  clear CS1 CD1 M2S1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (OFF d CD ltac:(lia) ltac:(lia) mm MU) as CD2;
    assert (M2S2 : m2s_cells mm) by (destruct M2S as (M1 & M2 & M3); split; [| split];
      [ apply (rw_cells_agree bsegs m mm _ _ M1); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M2); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M3); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy; cbn in Hy |- *; lia ])
  end.
  call (amm_dst RIP usp d s n); [exact ST2| lia| unfold kHighShadowEnd; lia| lia| lia| lia| lia| lia| lia| exact CD2| exact M2S2| assumption|].
  lazymatch goal with H : stk bsegs _ lo (usp + -2144) |- _ => rename H into ST3 end.
  clear CD2 M2S2.
  (* the source and destination, untouched so far: only the frame below the interceptor's sp moved *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SRC : bytes_at bsegs mm s src)
      by (unfold keep in SRC0; apply (bytes_at_agree bsegs m mm _ _ SRC0); apply (agree_of_munch _ _ _ _ MUf); intros y Hy;
          cbn [outside]; fold n in Hy; (split; [lia| exact I]));
    assert (DST : rw_cells bsegs mm d [CB (length src) junk])
      by (unfold keep in DST0; apply (rw_cells_agree bsegs m mm _ _ DST0); [| exact WM]; apply (agree_of_munch _ _ _ _ MUf); intros y Hy;
          cbn [outside]; cbn [cells_size csize] in Hy; rewrite Nat.add_0_r in Hy; fold n in Hy; (split; [lia| exact I]))
  end.
  clear MUf SRC0 DST0.
  step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m2 end.
  lazymatch goal with H : mem_inv bsegs m2 |- _ => rename H into MI2 end.
  eapply evt_cut.
  { eapply imemmove_spec; [lia| unfold n in SH; lia| exact DST| exact SRC| exact MI2]. }
  intros ms' (a1' & a2' & a3' & a4' & m3 & -> & MUc & WMc & MI3 & DB).
  fold n in MUc.
  (* the frame and the stack below lie off [d, d + n): SEPD *)
  assert (OUTD : forall z, usp - 2224 <= z < usp -> outside [(d, d + n)] z).
  { intros z Hz. cbn [outside]. split; [| exact I]. destruct SEPD as [E0|[E1|E2]]; lia. }
  pose proof (rw_cells_agree bsegs m2 m3 _ _ FRs ltac:(apply (agree_of_munch _ _ _ _ MUc); intros y Hy; cbn in Hy; apply OUTD; lia) WMc) as FRs3.
  pose proof (rw_cells_agree bsegs m2 m3 _ _ FR ltac:(apply (agree_of_munch _ _ _ _ MUc); intros y Hy; cbn in Hy; apply OUTD; lia) WMc) as FR3.
  assert (ST4 : stk bsegs m3 lo (usp + -2144)).
  { apply (stk_transport bsegs [(d, d + n)] m2 m3 lo (usp + -2144) ST3 MUc WMc). intros z Hz. left.
    cbn [outside]. split; [| exact I]. destruct SEPD as [E0|[E1|E2]]; lia. }
  assert (MU3 : munch [(d, d + n); (usp - 2224, usp)] m m3).
  { apply (munch_merge_m [(d, d + n); (usp - 2224, usp)] [(d, d + n)] _ m m2 m3 MU MUc). intros z Hz. cbn in Hz |- *. intuition lia. }
  pose proof (wmono_trans bsegs m m2 m3 WM WMc) as WM3.
  clear FRs FR ST3 MUc WMc MU WM.
  replace (ret_pc (Z_to_bv 64 0x576ac)) with (Z_to_bv 64 0x576ac) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  pose proof (munch_refl [] m3) as MU0. pose proof (wmono_refl bsegs m3) as WM0.
  do 10 step.
  release_frame FR3 ST4 (usp + -64). release_frame FRs3 ST4 usp.
  step.
  apply evt_done. unfold amemmove_post. do 15 eexists. split; [reflexivity|].
  rewrite EU. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact ST4| exact DB].
Qed.

End WithRIP.
