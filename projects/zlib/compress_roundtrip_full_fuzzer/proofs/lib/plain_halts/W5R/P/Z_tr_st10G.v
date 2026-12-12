(** * W5R.P.Z_tr_st10G — generated G copy of rtws1                   at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                   md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_st10.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt b5f73856bbac40969d8c2bae9b5a0137 *)
                                               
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_st8G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.SendModel asan_agrees.Z.BitsModel asan_agrees.Z.BitsModel2 asan_agrees.Z.FillWinModel asan_agrees.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition st_c138_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen count : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists w s5 s6 s7 wbb pcx m',
    ms' = MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) w (wz (65535 + count - 9)) (wz BV) (wz (bv_swrap 32 (Z.shiftl (65535 + count - 9) (BV mod 32)))) s5 s6 s7 s8 s9 s10 s11)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Plain.s_send_tree + 0x314)%Z) /\ BV <= 9) \/ (pcx = (symaddr (Symbols.Plain.s_send_tree + 0x4d8)%Z) /\ 10 <= BV)).

Ltac c138_finG MU WM GA GD Gpend LO side EXT :=
  apply evt_done; unfold st_c138_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV;
  rewrite ?(proj2 (Z.ltb_ge _ _)), ?(proj2 (Z.ltb_lt _ _)) by lia; do 7 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
  split; [close_EMG GA GD Gpend|]; split; [LO|]; side; (split; [reflexivity| EXT]).

Lemma st_c138G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc1 n nextlen curlen count V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s1 s4 s5 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 18 -> l = arr_get bdl 18 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 65536 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) -> 0 <= count < 2^31 ->
  evt psegs (st_c138_postG L WS HS LB s T mc1 n nextlen curlen count (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) s1 (wz (65535 + count)) (wz BV) s4 s5 (zx16 wbb) s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x2a0)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB RV Rl RBV RPD ROOM Rcnt. unfold stRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI 18 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  clear EV El.
  zs2. rewrite (zx16_small l) by lia. zs2. rewrite (zx16_small V) by lia.
  zs2. zs2. zs2.
  sb_or w LO BB (rewrite lo16_zx16; exact HBB).
  zstep. br_cases K.
  -
    zs2. zs2. zs2. zs2. replace (65535 + count + -9) with (65535 + count - 9) by lia.
    zstep. br_cases K2.
    + c138_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(left) ltac:(lia).
    + c138_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(right) ltac:(lia).
  -
    sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
    zs2. zs2. zs2. zs2. rewrite srlw_val16 by lia.
    zs2. zs2. reg_as (l + BV + -16) (BV + l - 16).
    zs2. zs2. replace (65535 + count + -9) with (65535 + count - 9) by lia.
    zstep. br_cases K2.
    + c138_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(lia).
    + c138_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(lia).
Qed.
