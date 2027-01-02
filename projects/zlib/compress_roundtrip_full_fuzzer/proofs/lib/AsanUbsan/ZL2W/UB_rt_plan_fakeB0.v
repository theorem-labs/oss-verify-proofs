(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_fakeB0 — NEW (       ,           ; the RT-both harness chain merge,           s1): the machine
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
      walk of the FAKE arm's segment 2b, split off UB_rt_plan_fakeB so the law part rebuilds without the walk.
    - [lfb_s2b_proofT]: segment 2b.  UB_rt_entry_plan's segment 1 ends at the entry of __asan_stack_malloc_5
      ([lfb_fake_alloc]); this one starts where that call has returned a frame ([lfb_ret_f]).  The frame interval of its write
      footprint is the three header words (FK, FK + 24), not the whole frame: the env step needs it (LF2 makes only
      FF .. FF + 1400 client memory, so the whole-frame footprint is no client write).
    - [pcf_stk_utop]: UA_rt_plan_fakeA's, at the both image's top         . *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_rt_piece Asan.ZL2W.Byte_stores AsanUbsan.ZL2W.UB_rt_entry_plan
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.UB_rt_plan_chainB0
  AsanUbsan.ZL2W.UB_rt_plan_chainB1 AsanUbsan.ZL2W.UB_rt_plan_chainB2 AsanUbsan.ZL2W.UB_rt_plan_chainB3
  AsanUbsan.ZL2W.UB_rt_plan_chainB4 AsanUbsan.ZL2W.UB_rt_plan_chainB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain
  AsanUbsan.ZL2W.UB_rt_settings_decode.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** Segment 2b (fake-stack arm): jal __asan_stack_malloc_5 returned a frame FK <> 0 (a0 = FK: 32-aligned, 1568 writable
    bytes), so s11 = FK, and segment 2a's loop, which carves a frame on the
    stack, does not run.  The frame's redzones are poisoned through the shadow (its 196 shadow bytes become
    [lfb_sh1]), the magic / description / function words are stored at its base, the spill slots at s1 + 24 .. 152 are
    filled (slot 56 takes FK) and the cursor is set to (data, size) with data = NULL read as the empty static; on to
    rt_settings_decode(&cur, &plan), the plan at FK + 1072. *)
Definition lfb_s2b_stmtT : Prop :=
  forall (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FK D SZ : Z) (js jl jf : list byte),
    0 < FK < 2 ^ 64 ->
    FK mod 32 = 0 ->
    FK + 1568 <= lo \/ SP0 <= FK ->
    lo <= S1 - 64 ->
    shad FK + 196 <= FK \/ FK + 1568 <= shad FK ->
    rw_cells psegs m FK [CB 1568 jf] ->
    SP0 mod 16 = 0 ->
    S1 = Z.land (SP0 - 256) (-32) ->
    272 <= SP0 ->
    SP0 <= 2 ^ 64 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    stk psegs m lo S1 ->
    rtb_shadow_dyn + 8 <= lo ->
    shad FK + 196 <= lo ->
    rw_cells psegs m (shad FK) [CB 196 js] ->
    rw_cells psegs m (S1 + 24) [CB 128 jl] ->
    UB_rt_cur.rtb_shadow_cells m -> mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk j64 j96 j128 : list byte) (a2' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_sd) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (FK + 1072))
                               a2' (wz rtb_entry_entry) a4' (wz FK) a6 a7 (wz (FK + 512)) (wz (shad FK)) s4 s5 s6 (wz SHB)
                               (wz SZ) (wz (lfb_p0 D)) (wz (FK + 448)) (wz FK) t3 t4 t5 t6)
                          F (wz rtb_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' FK [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
                 /\ rw_cells psegs m' (shad FK) [CB 196 lfb_sh1]
                 /\ rw_cells psegs m' (S1 + 24) (lfb_loc FK FK (lfb_p0 D) (lfb_n0 D SZ) j64 j96 j128)
                 /\ stk psegs m' lo S1
                 /\ munch [(FK, FK + 24); (S1 + 24, S1 + 152); (shad FK, shad FK + 196)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR (wz lfb_ret_f) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz FK) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D) s10 s11 t3 t4 t5 t6)
          F (wz lfb_ret_f) fc None m (seg_rom psegs)).

Theorem lfb_s2b_proofT : lfb_s2b_stmtT.
Proof.
  unfold lfb_s2b_stmtT, lfb_ret_f, lfb_ret_sd, rtb_settings_decode_entry, lfb_p0, lfb_n0, lfb_loc, lfb_desc, rtb_entry_entry.
  intros until jf.
  intros FK0 FK32 FKD LOS1 SHD FR SP16 ES1 SP272 SP2 RD RSZ ST LOG SHL SHC SPL CS MI.
  assert (S1A : S1 + 256 <= SP0 /\ 0 <= S1) by (rewrite lfb_land32 in ES1; destruct ST as (? & ? & _); Z.div_mod_to_equations; lia).
  assert (DJF : FK + 1568 <= S1 \/ S1 + 256 <= FK) by lia.
  pose proof (munch_refl [(FK, FK + 24); (S1 + 24, S1 + 152); (shad FK, shad FK + 196)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LJ : length js = 196%nat).
  { destruct SHC as [[W _] _]. cbn in W. lia. }
  rewrite (bytes_as_numbers js _ LJ) in SHC. clear LJ.
  do 4 zstep. if_cases KA; zify_cond KA; [|rewrite ?unsigned_lit in KA by lia; exfalso; lia].
  unfold shad in *.
  assert (ESH : Z.shiftr FK 3 = FK / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  try rewrite ESH in *. unfold SHB in *.
  do 17 UB_rt_cur.zsl.
  rewrite ESH.
  (* the 196 shadow bytes; one other instruction stands between them *)
  sb_steps (Z_to_bv 5 19) 4%nat SHC.
  zstep.
  sb_steps (Z_to_bv 5 19) 192%nat SHC.
  do 3 UB_rt_cur.zsl.
  if_cases KB; zify_cond KB; [|do 2 zstep].
  all: do 16 UB_rt_cur.zsl.
  all: sb_steps (Z_to_bv 5 19) 54%nat SHC.
  all: do 3 zstep.
  all: lfb_dz D KB.
  all: first [rewrite (proj2 (Z.eqb_eq D 0) DZ) | rewrite (proj2 (Z.eqb_neq D 0) DZ)].
  all: first [ assert (EN : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = SZ)
                  by (assert (D <> 0) by exact DZ; replace ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) with (Z.ones 64)
                        by (rewrite (proj2 (Z.ltb_ge D 1)) by lia; reflexivity);
                      rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia)
              | assert (EN : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = 0)
                  by (replace ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) with 0
                        by (rewrite (proj2 (Z.ltb_lt D 1)) by lia; reflexivity); apply Z.land_0_l) ].
  all: rewrite EN in *; try unfold lfb_empty.
  all: apply evt_done; do 7 eexists.
  all: split; [first [reflexivity | match goal with |- ?G => fail 1 "REFL" end]|].
  all: split; [lfb_need|].
  all: split; [exact SHC|].
  all: split; [lfb_need|].
  all: split; [lfb_need|].
  all: split; [first [ eassumption | (replace (FK / 8 + 2147451076) with (FK / 8 + 2147450880 + 196) by lia; eassumption)
                       | (match goal with H : munch ?l ?m00 ?mm |- munch ?l2 ?m00 ?mm => replace l2 with l; [exact H|]; cbn; repeat f_equal; lia end)
                       | lfb_need ]|].
  all: split; [lfb_need|lfb_need].
Qed.

(* UA_rt_plan_fakeA.v (md5         ) l.1285-1294, image top          ->          *)
Lemma pcf_stk_utop : forall (m : mem) lo hi, stk psegs m lo hi -> mem_inv psegs m -> lo < hi -> hi <= UTOP.
Proof.
  intros m lo hi (H0 & H1 & H) MI Hlt.
  destruct (H (hi - 1) ltac:(lia)) as [W _].
  destruct (Z_lt_le_dec (hi - 1) 0x5ff000) as [L|L]; [unfold UTOP; lia|].
  destruct (m (wa (hi - 1))) as [b|] eqn:E.
  - assert (U : bv_unsigned (wa (hi - 1)) < UTOP) by (eapply mem_inv_ov_below; [exact MI| exact E]).
    rewrite wa_unsigned in U by lia. lia.
  - exfalso. apply W. unfold wview. rewrite E. rewrite wa_unsigned by lia. rewrite (pca_find_none _ L). reflexivity.
Qed.

(* end of UB_rt_plan_fakeB0: the fake arm's law part is UB_rt_plan_fakeB *)
