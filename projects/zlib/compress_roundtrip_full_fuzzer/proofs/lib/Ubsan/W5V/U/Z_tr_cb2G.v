(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_cb2G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_cb2G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_cb2G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_cb2G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_cb2G.v, source md5                                  *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc-w5rtu fae62411f58233270cb1892c8a112fae *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition cb_S2_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV BV0 : Z) (dist lc code : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s6 s7 s8 s9 s10 w m',
    ms' = MS (ucbRG L LT DT sx ra sp gp tp (wz dist) w (wz lc) (wz BV) (wz (code * 4)) (wz code) s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x328)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

(* [comment removed for export] *)
Lemma cb_S2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl : arr) (LT DT sx lc dist code V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  code = arr_get length_code_a lc -> V = arr_get lfc (code + 257) -> l = arr_get ldl (code + 257) ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> 0 <= lc < 256 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  0 <= V < 32768 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (cb_S2_postG L WS HS LB s LT DT sx (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) BV dist lc code
                ra sp gp tp s11 F fc m)
      (MS (ucbRG L LT DT sx ra sp gp tp (wz dist) s1 (wz lc) s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x118)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Ecode EV El EMH HBB MI LAY RDL Rlc RLT1 RLT2 ALT RV Rl RBV RPD ROOM. unfold ucbRG.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI (code + 257) ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  pose proof (u8ro_read usegs m Z_LENGTH_CODE (av8 length_code_a 256) lc _ (wa (Z_LENGTH_CODE + lc)) (rod_length_code m MI)
                (av8_nth length_code_a 256 lc ltac:(lia)) ltac:(lia) eq_refl) as RDlc. rewrite <- Ecode in RDlc.
  unfold Z_LENGTH_CODE in *.
  ustep CB_TRAPG. zs2. zsb. rewrite (bv8_small code) by lia.
  zs2. shl_norm.
  uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x144)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x144)%Z).
  zs. rewrite (zx16_small l) by lia. zs2. zs. rewrite (zx16_small V) by lia.
  clear Ecode EV El.
  do 4 zs2. shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep CB_TRAPG. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs2.
      reg_as (BV + l) (BV + l).
    apply evt_done. unfold cb_S2_postG, ucbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 7 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| exact LO].
  - (* [comment removed for export] *)
    ustep CB_TRAPG. zs. zs. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x1ac)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x1ac)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x1e0)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x1e0)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x1fc)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x1fc)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs2. zs2. zstep.
      zstep. br_true.
    reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cb_S2_postG, ucbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 7 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.

(* [comment removed for export] *)
Lemma unsigned_wz_negG : forall z, - 2^63 <= z < 0 -> bv_unsigned (wz z) = z + 2^64.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z.mod_add z 1 (2^64)) by lia. apply Z.mod_small. lia.
Qed.
Lemma cb_range_testG : forall code, 0 <= code < 29 -> bv_ltu (wz (code + -28)) (wz (-20)) = negb ((8 <=? code) && (code <=? 27)).
Proof.
  intros code H. unfold bv_ltu. rewrite (unsigned_wz_negG (-20)) by lia.
  destruct (Z.eq_dec code 28) as [->|NE].
  - change (28 + -28) with 0. rewrite unsigned_lit by lia. reflexivity.
  - rewrite unsigned_wz_negG by lia.
    destruct (Z.leb_spec 8 code), (Z.leb_spec code 27); cbn [andb negb]; [apply Z.ltb_ge| | apply Z.ltb_lt| apply Z.ltb_lt]; lia.
Qed.

(* [comment removed for export] *)
Definition cb_S3_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (dist : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s2 s4 s5 s6 s7 s8 s9 s10 w m',
    ms' = MS (ucbRG L LT DT sx ra sp gp tp (wz dist) w s2 (wz BV) s4 s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x46c)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

(* [comment removed for export] *)
Lemma cb_S3G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (LT DT sx lc dist code V l : Z) (X : bool) (PB : arr) (PD BB BV BV0 : Z) (w : word)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  code = arr_get length_code_a lc -> V = lc - arr_get base_length_a code -> l = arr_get extra_lbits_a code -> X = (8 <=? code) && (code <=? 27) ->
  EMG LB m L s PB PD w (wz BV0) -> bv_unsigned w mod 2^16 = BB mod 2^16 ->
  mem_inv usegs m -> dlayR L WS HS LB -> 0 <= lc < 256 -> 0 <= BV0 < 2^32 ->
  0 <= BV <= 16 -> 0 <= PD -> (X = true -> 16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (cb_S3_postG L WS HS LB s LT DT sx (if X then sbF_PB PB PD BB BV V l else PB) (if X then sbF_PD PD BV l else PD)
                (if X then sbF_BB BB BV V l else BB) (if X then sbF_BV BV l else BV) dist ra sp gp tp s11 F fc m)
      (MS (ucbRG L LT DT sx ra sp gp tp (wz dist) w (wz lc) (wz BV) (wz (code * 4)) (wz code) s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x328)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Ecode EV El EX EMH HW MI LAY Rlc RBV0 RBV RPD ROOM. unfold ucbRG.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  pose proof (extra_lbits_facts code Rcode) as (Rex & Rbase & _). rewrite <- El in Rex.
  pose proof (length_base_le lc Rlc) as RVlo. rewrite <- Ecode in RVlo.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. zstep.
  (* [comment removed for export] *)
  lazymatch goal with H : mem_inv usegs ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (u32ro_read mc Z_BASE_LENGTH (av32 base_length_a 29) code _ (wa (Z_BASE_LENGTH + 4 * code)) (rod_base_length mc H)
                (av32_nth base_length_a 29 code ltac:(lia)) ltac:(lia) eq_refl) as RDb;
    pose proof (u32ro_read mc Z_EXTRA_LBITS (av32 extra_lbits_a 29) code _ (wa (Z_EXTRA_LBITS + 4 * code)) (rod_extra_lbits mc H)
                (av32_nth extra_lbits_a 29 code ltac:(lia)) ltac:(lia) eq_refl) as RDe end.
  rewrite <- El in RDe. unfold Z_BASE_LENGTH, Z_EXTRA_LBITS in *.
  ustep CB_TRAPG. zs2. zstep. rewrite cb_range_testG by lia. rewrite <- EX.
  destruct X.
  - (* [comment removed for export] *)
    cbn [negb].
    assert (CX : 8 <= code <= 27) by (symmetry in EX; apply andb_true_iff in EX; rewrite !Z.leb_le in EX; lia).
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x358)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x358)%Z).
    zs2. zs2. zs2.
    ustep CB_TRAPG. zs2. zs2.
    rewrite <- EV. zs2. zs2. ustep CB_TRAPG. zs2. zs2.
    assert (RV : 0 <= V < 256) by lia.
    zs2. rewrite (land16_small V) by lia.
    zs2. zs2. zs2. shl_g0. zs2. zs2. shl_g1.
    clear Ecode EV El.
    zstep. br_cases K.
    + (* [comment removed for export] *)
      ustep CB_TRAPG. zs2. zs2. zs2.
      sb_or w1 LO BB ltac:(exact HW).
      zs2. zstep. ustep CB_TRAPG. zstep.
      reg_as (BV + l) (BV + l).
      apply evt_done. unfold cb_S3_postG, ucbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 10 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend| exact LO].
    + (* [comment removed for export] *)
      ustep CB_TRAPG. zs. zs. zs. zs.
      sb_or w1 LO BB ltac:(exact HW).
      zs. zs. zstep. zs.
      uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x3dc)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x3dc)%Z).
      pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
      zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
      uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x410)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x410)%Z).
      pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
      uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x42c)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x42c)%Z).
      zs2. rewrite srlw_val16 by lia.
      pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
      zs2. zstep. ustep CB_TRAPG. zs2. zs2.
      rewrite swrap32_add_mod64, ?wz_add_mod64. strip32.
      zstep. br_true. zstep.
      reg_as (BV + (l + -16)) (BV + l - 16).
      apply evt_done. unfold cb_S3_postG, ucbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 10 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
  - (* [comment removed for export] *)
    cbn [negb].
    apply evt_done. unfold cb_S3_postG, ucbRG. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| exact HW].
Qed.
