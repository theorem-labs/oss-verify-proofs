(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W1 S_A27_W2 S_A27_W3.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma S27_RA_MEMCPY_ret : ret_pc (Z_to_bv 64 S27_RA_MEMCPY) = Z_to_bv 64 S27_RA_MEMCPY.
Proof. apply ret_pc_even; unfold S27_RA_MEMCPY; cbn; lia. Qed.

Lemma s27_m3 : forall (Q : machine_state -> Prop) (sp vA fv kind p sn mode mask off newn l16 q : Z) (v : vmc) (src junk : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x24 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 120 <= vA -> vA + 648 <= 2^64 -> VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m (sp + 112) [C8 (Z_to_bv 64 sn)] ->
  rw_cells psegsS m q [CB (Z.to_nat newn) junk] -> bytes_at psegsS m p src -> length src = Z.to_nat newn ->
  (p + newn <= q \/ q + newn <= p) ->
  0 < q -> (q + newn <= AddrPS.img_lo \/ AddrPS.img_hi <= q) -> q + newn <= sp -> 0 <= p < 2^64 -> p + newn <= sp ->
  0 <= fv < 2 -> 0 <= kind < 256 -> 0 < sn <= 65536 -> 0 <= mode < 3 -> 1 <= mask < 256 -> 0 <= off < sn ->
  0 <= newn <= 65536 -> 0 <= l16 < 2^64 -> (mode <> 1 -> newn = sn) ->
  let len := l16 mod sn + 1 in
  (forall (m' : word -> option byte) (t0 t1 t2 t3 t4 t5 t6 : word),
     let '(cp', x', lenr) := m5_out mode off mask len sn (mv_rng v) src in
     VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' q [CB (length src) cp'] -> rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 sn)] ->
     bytes_at psegsS m' p src ->
     munch [(q, q + newn); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_NOTE) (Z_to_bv 64 sp) x3 x4 t0 t1 t2 (Z_to_bv 64 vA) (Z_to_bv 64 lenr)
                          (Z_to_bv 64 vA) (Z_to_bv 64 S_FMT_MUTATE) (Z_to_bv 64 (str_of_kf fv)) (Z_to_bv 64 mode) (Z_to_bv 64 sn)
                          (Z_to_bv 64 off) (Z_to_bv 64 (if mode =? 2 then lenr else 0)) (Z_to_bv 64 mask)
                          (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                          (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 sn) t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                        x24 (Z_to_bv 64 p) (Z_to_bv 64 l16) (Z_to_bv 64 sn) x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_ZALLOC) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SVA VB V WF MI SN DST SRC SL SEP Q0 QI QS PR PS FVR KIR SNR MR MKR OFR NR L16R NSN. cbv zeta. intros K.
  pose proof (Z.mod_pos_bound l16 sn ltac:(lia)) as LMR.
   
  apply (s27_w5 Q q p newn l16 sn m F fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x11 x12 x13 x14 x15 x16 x17
           (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 mask) (Z_to_bv 64 off) x24 x28 x29 x30 x31);
    [lia| exact L16R| lia| intros Q00; lia|].
  intros _.
   
  pose proof (memcpy_spec (Z_to_bv 64 S27_RA_MEMCPY) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 (l16 mod sn + 1))
                (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 newn) x13 x14 x15 x16 x17
                (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (l16 mod sn)) (Z_to_bv 64 sn) x28 x29 x30 x31 F fc m src junk) as MC.
  rewrite !unsigned_lit in MC by lia.
  eapply evt_cut; [exact (MC SRC SL DST SEP MI)|]. clear MC.
  intros ms1 (u0 & u1 & u2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & CP1 & SRC1).
  rewrite unsigned_lit in MU1, CP1, SRC1 by lia. rewrite unsigned_lit in MU1, CP1 by lia.
  rewrite S27_RA_MEMCPY_ret.
  replace (Z_to_bv 64 (l16 mod sn)) with (Z_to_bv 64 (l16 mod sn + 1 - 1)) by (f_equal; lia).
   
  assert (V1 : VAT psegsS m1 vA v).
  { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
  assert (SN1 : rw_cells psegsS m1 (sp + 112) [C8 (Z_to_bv 64 sn)]) by (eapply rw_cells_transport; [exact SN| exact MU1| exact WM1| cbn; lia]).
  assert (CPL : rw_cells psegsS m1 q [CB (length src) src]) by (rewrite SL; exact CP1).
  eapply (s27_w6 Q sp vA fv kind p sn mode mask off newn (l16 mod sn + 1) q v src m1 F fc (Z_to_bv 64 S27_RA_MEMCPY) x3 x4 u0 u1 u2
            a1' a2' a3 a4 a5 a6 a7 u3 u4 u5 u6);
    [exact SP0| exact SVA| exact VB| exact V1| exact WF| exact MI1| exact SN1| exact CPL| rewrite SL; lia| exact Q0| exact QI| exact QS
    | exact FVR| exact KIR| exact PR| exact SNR| exact MR| exact MKR| exact OFR| exact NR| lia| exact NSN|].
  intros m2. specialize (K m2 u0 u1 u2 u3 u4 u5 u6).
  destruct (m5_out mode off mask (l16 mod sn + 1) sn (mv_rng v) src) as [[cp' x'] lenr].
  intros V2 CP2 SN2 MU2 WM2 MI2.
  apply K; [exact V2| exact CP2| exact SN2| | | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2].
  -  
    eapply bytes_at_transport; [exact SRC1| exact MU2| cbn; rewrite SL, Z2Nat.id by lia; lia].
  - eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2]. unfold sub_fp; cbn; intros x Hx; clear - Hx; tauto.
Qed.
