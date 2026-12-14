(** * W5R.P.Z_tr_st7G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_st7.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt bdbffa10bfc56f30d2d9be61159e6ac0 *)
                                               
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_st1G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_st4G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_st5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.SendModel asan_agrees.Z.BitsModel asan_agrees.Z.BitsModel2 asan_agrees.Z.FillWinModel asan_agrees.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma st_x10_keepG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen V V' : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra sp gp tp s2 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  V' mod 2^16 = V mod 2^16 -> 0 <= BV <= 13 -> 0 <= PD -> 0 <= nextlen < 65536 ->
  evt psegs (st_tail_postG L WS HS LB s T mc1 n nextlen curlen (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) w s2 (wz BV) (wz (bv_swrap 32 (Z.shiftl V' (BV mod 32)))) s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x20c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY EQV RBV RPD Rnl. unfold stRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV V V' EQV) in LO.
  zs2. zs2. zs2. zs2. zstep. br_cases K.
  - apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [exact LO|].
    left. split; [reflexivity| lia].
  - zstep.
    apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [exact LO|].
    right. split; [reflexivity| lia].
Qed.

Lemma st_x10_flushG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen V V' : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra sp gp tp s3 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  V' mod 2^16 = V mod 2^16 -> 0 <= V' < 2^32 -> 14 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 0 <= nextlen < 65536 ->
  evt psegs (st_tail_postG L WS HS LB s T mc1 n nextlen curlen (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) w (wz V') s3 (wz (bv_swrap 32 (Z.shiftl V' (BV mod 32)))) s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x460)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY EQV RV' RBV RPD ROOM Rnl. unfold stRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV V V' EQV) in LO.
  sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
  sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
  zs2. zs2. zs2. zs2. rewrite srlw_val by lia. rewrite (wrap16_eqm16G V V' EQV).
  zs2. zs2. zs2. zs2. reg_as (BV + -13) (BV + 3 - 16).
  zstep. br_cases K.
  - apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|].
    left. split; [reflexivity| lia].
  - zstep.
    apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|].
    right. split; [reflexivity| lia].
Qed.
