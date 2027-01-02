(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                  md5                                  *)
(* w5u-carry (       ): U/Z_putmsb.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Z_putmsb: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_PUTSHORTMSB : Z := (symaddr Symbols.Ubsan.s_putShortMSB).

Lemma srl8_rng : forall bb b, bb mod 2^32 = b -> 0 <= b < 2^32 ->
  bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bb mod 18446744073709551616)) 8))) mod 2^8 = wrap8 (Z.shiftr b 8) mod 2^8.
Proof.
  intros bb b H Hb.
  assert (E0 : bv_wrap 32 (bb mod 18446744073709551616) = b).
  { unfold bv_wrap, bv_modulus. cbn. rewrite <- H. Z.div_mod_to_equations. lia. }
  rewrite E0.
  assert (R : 0 <= Z.shiftr b 8 < 2^24) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  rewrite (bv_swrap32_id _) by lia.
  rewrite (unsigned_lit _) by lia.
  rewrite wrap8_mod, Z.mod_mod by lia. reflexivity.
Qed.

Lemma srl0_rng : forall bb b, bb mod 2^32 = b -> 0 <= b < 2^32 ->
  bv_unsigned (wz bb) mod 2^8 = wrap8 (Z.land b 255) mod 2^8.
Proof.
  intros bb b H Hb.
  rewrite unsigned_lit_wrap, wrap8_mod.
  assert (L255 : Z.land b 255 mod 2^8 = b mod 2^8).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia. reflexivity. }
  rewrite L255. rewrite <- H. Z.div_mod_to_equations. lia.
Qed.

Definition putmsb_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (X : deflate_state) (b : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + DS_PEND)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ DREP m' L (putShortMSB X b).





Lemma putShortMSB_spec : forall (L : dlay) (X : deflate_state) (b bb lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L X -> mem_inv usegs m -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
  0 <= ds_pending X -> ds_pending X + 2 <= 65536 -> 0 <= b < 2^32 -> bb mod 2^32 = b ->
  a0 = wz (dl_As L) -> a1 = wz bb ->
  evt usegs (putmsb_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X b m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_PUTSHORTMSB) fc None m (seg_rom usegs)).
Proof.
  intros L X b bb lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m DR MI DLB LOsp PN PB BR BBm E0 E1.
  subst a0 a1.
  destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MU.
  pose proof (wmono_refl usegs m) as WMo.
  lay_open LAY1. below_open DLB.
  assert (HAL7 : Z.land (dl_As L) 7 = 0) by (apply land7_al16; destruct (lo_s _ LAY1) as (_ & H & _); exact H).
  zs.
  rewrite HAL7.
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  zs. zs. zs. zs.
  zs.
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  zs. zs. zs.
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  zs.
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr b 8)) ltac:(exact (srl8_rng bb b BBm BR)).
  zs. zs. zs. zs.
  zs.
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  zs. zs. zs.
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  ustep (symaddr (Symbols.Ubsan.s_putShortMSB + 0x70)%Z).
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr b 8))) 65536 (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land b 255)) ltac:(exact (srl0_rng bb b BBm BR)).
  zs.
  apply evt_done. unfold putmsb_post. do 16 eexists.
  split; [unfold mkR; reflexivity|].
  tr_groups MU WMo.
  split; [exact MU|].
  split; [exact WMo|].
  split; [exact MI|].
  split.
  - unfold putShortMSB, put_byte. dsred. exact ZS.
  - constructor.
    + exists hA1, hA2, hA3, hA4, hA5. unfold dsA_cells. dsred.
      match goal with H : rw_cells usegs _ (dl_As L) _ |- _ => eapply rw_cells_sim; [exact H| cells_sim_tac] end.
      f_equal. unfold putShortMSB, put_byte. dsred. lia.
    + exact GB.
    + exact GC.
    + exact GD.
    + exact Glt.
    + exact Gdt.
    + exact Gbt.
    + exact Gblc.
    + exact Gheap.
    + exact Gdep.
    + exact Gwin.
    + exact Gprev.
    + exact Ghead.
    + unfold dpend. dsred. exact Gpend.
    + unfold putShortMSB, put_byte. dsred. close_lens_set LENS.
    + exact LAY1.
Qed.
