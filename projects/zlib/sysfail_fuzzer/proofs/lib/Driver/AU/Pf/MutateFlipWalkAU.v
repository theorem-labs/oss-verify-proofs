(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateCopyWalkAU MutateOutputWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Section Flip.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (R : footprint) (m : word -> option byte)
  (F : bvmap 5 word) (fc : bv 32).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.

Lemma flip (s1 dst size offset mask : Z) (bs : list byte) (vm kind : word) :
  0 <= offset < size -> 1 <= mask <= 255 -> length bs = Z.to_nat size ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m dst [CB (Z.to_nat size) bs] ->
  shz psegsAUS m dst size -> amem_rng dst size ->
  rw_cells psegsAUS m (s1 + 64) [C8 kind] -> rw_cells psegsAUS m (s1 + 88) [C8 vm] ->
  (s1 + 96 <= dst \/ dst + size <= s1 + 64) ->
  HIGHMEM_LO <= s1 -> s1 + 96 <= 2^64 -> rng R (s1 + 64) 32 ->
  rng R dst size -> rng R (shadow_of dst) (Z.of_nat (nshz dst size)) ->
  (forall m', rw_cells psegsAUS m' dst [CB (Z.to_nat size)
        (upd bs (Z.to_nat offset)
          (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat offset) bs (Z_to_bv 8 0))) mask)))] ->
     munch [(dst, dst + size)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     forall a0 a1 a2 : word,
     evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
             a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 (wz mask)
             kind vm x24 x25 (wz SHB) (wz offset) x28 x29 x30 x31)
        F (wz MutateOutputWalkAU.note_with_kind_entry) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz mask)
             (wz dst) x23 x24 x25 (wz SHB) (wz offset) x28 x29 x30 x31)
        F (wz MutateCopyWalkAU.flip_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros OFF MASK LEN MI BUFFER SHADOW ARENA KIND VM SEP HIGH TOP STACK DATA SHADOWFP K.
  pose proof (A_hgetA.amem_rng_bnd dst size ARENA) as [DST END].
  pose proof (A_hgetA.shadow_topA dst size ARENA ltac:(lia)) as [START STOP].
  destruct (shz_read psegsAUS m dst size (dst + offset) ltac:(lia) ltac:(lia)
    ltac:(lia) SHADOW ltac:(lia)) as (k & READ & OK).
  unfold shadow_of in READ, START, STOP, SHADOWFP.
  set (base := Z.shiftr dst 3 + SHB) in *.
  set (addr := Z.shiftr (dst + offset) 3 + SHB) in *.
  set (count := Z.of_nat (nshz dst size)) in *.
  assert (INSIDE : base <= addr /\ addr + 1 <= base + count).
  { unfold base, addr, count, nshz. rewrite !Z.shiftr_div_pow2 by lia.
    change (2^3) with 8.
    pose proof (Z.div_le_mono dst (dst + offset) 8 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_mono (dst + offset) (dst + size - 1) 8 ltac:(lia) ltac:(lia)).
    rewrite Z2Nat.id by lia. lia. }
  clearbody base count. assert (SHBPOS : 0 < SHB) by (unfold SHB; lia).
  assert (SHREAD : ov_read_bytes psegsAUS m (wa addr) 1 = Some [Z_to_bv 8 k])
    by (rewrite ov_rdn, rdn_unfold, READ; reflexivity).
  pose proof (u8arr_of_rw_cells _ _ _ _ _ BUFFER) as ARRAY.
  destruct (nth_error_in bs offset ltac:(lia) ltac:(lia)) as (b & NTH & VAL).
  pose proof (u8arr_read psegsAUS m dst bs offset b (wa (dst + offset))
    ARRAY NTH ltac:(lia) eq_refl) as READBYTE.
  pose proof (u8arr_store_ok psegsAUS m dst bs offset (wa (dst + offset))
    ARRAY ltac:(lia) eq_refl) as STORE.
  pose proof (bv_unsigned_in_range 8 b) as BRANGE. change (bv_modulus 8) with 256 in BRANGE.
  pose proof (lxor_byte (bv_unsigned b) mask ltac:(lia) ltac:(lia)) as RESULT.
  pose proof (u8arr_write psegsAUS m dst bs offset (Z_to_bv 8 (Z.lxor (bv_unsigned b) mask))
    ARRAY ltac:(lia)) as UPDATED.
  set (value := Z_to_bv 8 (Z.lxor (bv_unsigned b) mask)) in UPDATED.
  set (m' := write_to_mem m (wa (dst + offset)) [value]) in UPDATED.
  assert (KEEP : munch [(dst, dst + size)] m m').
  { unfold m'. apply munch_write; [apply munch_refl|lia|cbn; lia|cbn [inside]; left; cbn; lia]. }
  assert (MONO : wmono psegsAUS m m') by (apply wmono_write, wmono_refl).
  assert (VALID : mem_inv psegsAUS m') by (eapply mem_inv_store; [exact MI|exact STORE]).
  assert (VM' : rw_cells psegsAUS m' (s1 + 88) [C8 vm]).
  { unfold m'. eapply rw_cells_frame; [exact VM|lia|cbn; lia|cbn; lia]. }
  pose proof (rw_cells_of_u8arr _ _ _ _ UPDATED) as BUFFER'. rewrite upd_length, LEN in BUFFER'.
  unfold MutateCopyWalkAU.flip_entry. zstep. rewrite lxor_ones64 by lia. zstep. brF_f nowrap.
  do 3 zstep. fold addr. zstep. zstep.
  destruct (Z.eq_dec k 0) as [->|POS].
  1: zstep; if_false.
  2: destruct OK as [zero | [SMALL ADDRESS]]; [contradiction|];
     rewrite A_flag.sxb_small by lia; zstep; brF_t partial;
     do 2 zstep; rewrite A_flag.lts_land7 by lia; cbn [negb].
  all: zstep; cbn beta; zstep; zstep.
  all: unfold le1; rewrite unsigned_lit by lia;
       lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?out _) => change out with m' end;
       do 2 zstep;
       rewrite (nth_error_nth _ _ _ NTH) in K; eapply K; eassumption.
Qed.
End Flip.
