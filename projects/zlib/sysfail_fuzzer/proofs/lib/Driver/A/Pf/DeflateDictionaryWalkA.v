(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA6_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x1aac)).
Definition SA6_RET_WD : Z := (addr! (AddrAS.f_dsl_step + 0x1ab8)).       
Definition SA6_SDBASE : Z := (addr! (AddrAS.d_sc_dict + 2028)).          
Definition SA6_RET_STAGE : Z := (addr! (AddrAS.f_dsl_step + 0x1ae4)).    
Definition SA6_RET_DSD : Z := (addr! (AddrAS.f_dsl_step + 0x1af8)).      
Definition SA6_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x1b30)).     
Definition SA6_FMT : Z := AddrAS.d___str__47.                            

 
Lemma sa6_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegsAS RNG Q (MS (mkR (wz SA6_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz SA6_ENTRY) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros K. unfold SA6_ENTRY, SA6_RET_WD in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma sa6_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (pv sdict : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegsAS m ->
  rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz sdict)] ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
   
  (pv = 0 ->
     evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
   
  (pv <> 0 -> sdict = 0 ->
     evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz sdict) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SA6_SDBASE) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
   
  (pv <> 0 -> sdict <> 0 ->
     evtF psegsAS RNG Q (MS (mkR (wz SA6_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz sdict) (wz 32768) (wz 1) x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz pv) (wz SA6_SDBASE) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz SA6_RET_WD) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros PVR SDR MI SD IMG K0 K1 K2. unfold SA6_RET_WD, SA6_RET_STAGE, SA6_SDBASE in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. brF_f B0. zstep. exact (K0 eq_refl).
  - brF_t B0. zstep. zstep. zstep.
    destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
    + subst sdict. brF_f B1. zstep. exact (K1 PNZ eq_refl).
    + brF_t B1. zstep. zstep. zstep. zstep. zstep. exact (K2 PNZ DNZ).
Qed.



Lemma sa6_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (pv sdict n : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegsAS m ->
  rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz sdict)] ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  evtF psegsAS RNG Q (MS (mkR (wz SA6_RET_DSD) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz sdict) (wz n) x13 x14 x15 x16 x17
                              x18 x19 x20 (wz n) (wz pv) (wz SA6_SDBASE) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAS.f_deflateSetDictionary) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz pv) (wz SA6_SDBASE) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz SA6_RET_STAGE) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros PVR SDR NR MI SD IMG K. unfold SA6_RET_STAGE, SA6_RET_DSD, SA6_SDBASE in *.
  zstep. zstep. zstep.
   
  replace (bv_swrap 32 (n + 0)) with n by
    (rewrite Z.add_0_r; symmetry; apply bv_swrap_small; change (bv_half_modulus 32) with (2^31)%Z; lia).
  zstep. zstep. exact K.
Qed.



Lemma sa6_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (pv aw : Z) (r : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  0 < pv -> pv + 112 <= 2^47 -> mem_inv psegsAS m ->
  u8ro psegsAS m (shadow_of (pv + 96)) [Z_to_bv 8 0] -> rng RNG (shadow_of (pv + 96)) 1 ->
  rw_cells psegsAS m (pv + 96) [C8 (wz aw)] -> rng RNG (pv + 96) 8 -> 0 <= aw < 2^64 ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  evtF psegsAS RNG Q (MS (mkR (wz SA6_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA6_FMT) x21 r (wz aw) x15 x16 x17
                              x18 x19 x20 x21 r x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         F (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         F (wz SA6_RET_DSD) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros PV PVH MI SH SHF AD ADF AWR IMG K. unfold SA6_RET_DSD, SA6_RET_NOTE, SA6_FMT in *.
  pose proof (shr3_leA (pv + 96) ltac:(lia)) as AdlerShift.
  unfold shadow_of in SH, SHF. sh1 SH.
  zstep. zstep. zstep. zstep. zstep.
  brF_t0 B.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma sa6_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (rcz : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) (wz rcz) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz rcz) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz SA6_RET_NOTE) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros RC K. unfold SA6_RET_NOTE in *.
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [R0|R0].
  - subst rcz. zstep. exact K.
  - rewrite (snez_int_nzA rcz) by lia. zstep.
    replace (if rcz =? 0 then 0 else 1) with 1 in K by (destruct (Z.eqb_spec rcz 0); [lia | reflexivity]).
    exact K.
Qed.
