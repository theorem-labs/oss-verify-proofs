(** * W5R.P.Z_tr_fb4G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_fb4.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 9f92e4ec1209aa0c7437e2de86a87efe *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_tr_rod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_emitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_cb3G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_st4G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.SendModel asan_agrees.Z.BitsModel asan_agrees.Z.BitsModel2 asan_agrees.Z.FillWinModel asan_agrees.Z.TrSmallModel asan_agrees.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition tfb_d1_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp mb : Z) (PB : arr) (PD BB BV0 BV : Z)
    (ra gp tp t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a2 a4 a6 wcell w m',
    ms' = MS (tfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz 65535) a2 w a4 (wz BV) a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x660)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wcell (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma tfb_d1G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * LB) ->
  evt psegs (tfb_d1_postG L WS HS LB s sp last len bufp mb (sbF_PB PB PD BB BV (4 + last) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (4 + last) 3) BV (sbF_BV BV 3)
                ra gp tp t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) a1 (wz BV) a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x59c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HBB MI LAY Rl RBV RPD ROOM. unfold tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. zs2. reg_as (last + 4) (4 + last). zstep. br_cases K.
  -
    zs2. zs2. zs2. sb_or w LO BB (rewrite lo16_sx16; exact HBB). zs2.
    apply evt_done. unfold tfb_d1_postG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 6 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| exact LO].
  -
    zs2. zs2. zs2. zs2. zs2. sb_or w LO BB (rewrite lo16_sx16; exact HBB).
    sbf_b0G L LB Gpend PB PD (nbv BB BV (4 + last)) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV (4 + last)) LO.
    zs2. zs2. zs2. zs2. zs2. rewrite srlw_val by lia.
    zs2. zs2. reg_as (BV + -13) (BV + 3 - 16).
    apply evt_done. unfold tfb_d1_postG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 6 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d2_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a4 a6 a7 wcell w pcx m',
    ms' = MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz 65535) (wz (ds_l_max_code s)) w a4 (wz BV) a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wcell (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x6e0)%Z) /\ BV < 12) \/ (pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x72c)%Z) /\ 12 <= BV)).

Lemma lmax_eqmG : forall lmax, (65535 + lmax - 255) mod 2^16 = (lmax - 256) mod 2^16.
Proof. intros. replace (65535 + lmax - 255) with (lmax - 256 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.

Ltac d2_finG MU WM GA GD Gpend LOW SIDE RW :=
  apply evt_done; unfold tfb_d2_postG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV; RW; do 7 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EMG GA GD Gpend|]; split; [LOW|];
  SIDE; split; [reflexivity| lia].

Lemma tfb_d2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp mb : Z) (PB : arr) (PD BB BV0 BV : Z) (wcell w : word) (hB1 hB2 hB3 : list byte)
    (ra gp tp t0 t1 t2 a2 a4 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wcell (wz BV0) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  rw_cells psegs m (dl_As L + 2904) (dsB_cells L s hB1 hB2 hB3) ->
  0 <= ds_l_max_code s < 2^31 -> 0 <= ds_d_max_code s < 2^31 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= 4 * LB) ->
  evt psegs (tfb_d2_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (ds_l_max_code s - 256) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_l_max_code s - 256) 5) (sbF_BV BV 5)
                ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz 65535) a2 w a4 (wz BV) a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x660)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY GB Rlm Rdm RBV RPD ROOM. unfold tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (lmax_eqmG (ds_l_max_code s)) as EQV.
  lay_openR LAY. open_EMG EMH. unfold dsB_cells in GB.
  zs2. zs2. zs2. clear GB. zs2. zs2. zs2. reg_as (65535 + ds_l_max_code s + -255) (65535 + ds_l_max_code s - 255).
  zstep. br_cases K.
  -
    zs2. zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV _ _ EQV) in LO.
    zs2. zs2. zs2.
    zstep. br_cases K2.
    + d2_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
    + d2_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
  -
    zs2. zs2. zs2. zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV _ _ EQV) in LO.
    sbf_b0G L LB Gpend PB PD (nbv BB BV (ds_l_max_code s - 256)) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV (ds_l_max_code s - 256)) LO.
    zs2. zs2. zs2. zs2. zs2. rewrite srlw_val by lia. rewrite (wrap16_eqm16G _ _ EQV).
    zs2. zs2. zs2. reg_as (BV + -11) (BV + 5 - 16).
    zstep. br_cases K2.
    + d2_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
    + d2_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
Qed.

Definition tfb_d3_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a4 a6 wcell w pcx m',
    ms' = MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz (65535 + mb - 2)) (wz 65535) (wz (ds_l_max_code s)) w a4 (wz (mb + 1)) a6 (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wcell (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x704)%Z) /\ BV < 13) \/ (pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x79c)%Z) /\ 13 <= BV)).

Ltac d3_finG MU WM GA GD Gpend LOW SIDE RW :=
  apply evt_done; unfold tfb_d3_postG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV; RW; do 6 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EMG GA GD Gpend|]; split; [LOW|];
  SIDE; split; [reflexivity| lia].

Lemma tfb_d3kG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 a4 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wcell (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  0 <= ds_d_max_code s < 2^31 -> 0 <= BV < 12 -> 0 <= PD -> 0 <= mb <= 18 ->
  evt psegs (tfb_d3_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz 65535) (wz (ds_l_max_code s)) w a4 (wz BV) a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x6e0)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rdm RBV RPD Rmb. unfold tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. sb_or w1 LO BB (exact HW).
  zs2. zs2. zs2. zs2. zs2. zs2. reg_as (65535 + mb + -2) (65535 + mb - 2).
  zstep. br_cases K2.
  - d3_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
  - d3_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
Qed.

Lemma tfb_d3fG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 a4 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wcell (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  0 <= ds_d_max_code s < 2^31 -> 12 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 0 <= mb <= 18 ->
  evt psegs (tfb_d3_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz 65535) (wz (ds_l_max_code s)) w a4 (wz BV) a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x72c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rdm RBV RPD ROOM Rmb. unfold tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. zs2. sb_or w1 LO BB (exact HW).
  sbf_b0G L LB Gpend PB PD (nbv BB BV (ds_d_max_code s)) LO.
  sbf_b1G L LB Gpend GD PB PD (nbv BB BV (ds_d_max_code s)) LO.
  zs2. zs2. zs2. zs2. zs2. rewrite srlw_val by lia.
  zs2. zs2. zs2. zs2. zs2. zs2. reg_as (BV + -11) (BV + 5 - 16). reg_as (65535 + mb + -2) (65535 + mb - 2).
  zstep. br_cases K2.
  - d3_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
  - d3_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
Qed.

Definition tfb_d4_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV0 BV : Z)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a0 a3 a4 a6 wcell w m',
    ms' = MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 a0 w (wz (ds_l_max_code s)) a3 a4 (wz (mb + 1)) a6 (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x7f4)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wcell (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma mb_eqmG : forall mb, (65535 + mb - 2) mod 2^16 = (mb - 3) mod 2^16.
Proof. intros. replace (65535 + mb - 2) with (mb - 3 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.

Lemma tfb_d4kG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 a4 a6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wcell (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  0 <= BV < 13 -> 0 <= PD -> 0 <= mb <= 18 ->
  evt psegs (tfb_d4_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) BV (sbF_BV BV 4)
                ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz (65535 + mb - 2)) (wz 65535) (wz (ds_l_max_code s)) w a4 (wz (mb + 1)) a6 (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x704)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY RBV RPD Rmb. unfold tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (mb_eqmG mb) as EQV.
  zs2. zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV _ _ EQV) in LO.
  zs2. zs2.
  apply evt_done. unfold tfb_d4_postG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 7 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact EMH| exact LO].
Qed.

Lemma tfb_d4fG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 a4 a6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wcell (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  13 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 0 <= mb <= 18 ->
  evt psegs (tfb_d4_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) BV (sbF_BV BV 4)
                ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz (65535 + mb - 2)) (wz 65535) (wz (ds_l_max_code s)) w a4 (wz (mb + 1)) a6 (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x79c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY RBV RPD ROOM Rmb. unfold tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (mb_eqmG mb) as EQV.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV _ _ EQV) in LO.
  sbf_b0G L LB Gpend PB PD (nbv BB BV (mb - 3)) LO.
  sbf_b1G L LB Gpend GD PB PD (nbv BB BV (mb - 3)) LO.
  zs2. zs2. zs2. zs2. zs2. rewrite srlw_val by lia. rewrite (wrap16_eqm16G _ _ EQV).
  zs2. reg_as (BV + -12) (BV + 4 - 16).
  apply evt_done. unfold tfb_d4_postG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 7 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.
