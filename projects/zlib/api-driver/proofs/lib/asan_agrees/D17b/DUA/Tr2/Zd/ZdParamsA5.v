(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsA5.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 e1ad3662deb3aed2a26f815e3a73882e *)
(*              (ASan deflateParams, the raw walks, part 5,           ): CLEAR_HASH and the matches store, A_drF's
   adr_lm1 recipe: [apa_clearA] + 0x2f4, head[hash_size - 1] = 0 then the call of __asan_memset(head, 0,
   2 * (hash_size - 1)) (back at + 0x360); [apa_m0A] + 0x360, s->matches = 0, on to + 0x374. U:
   DU/Zd/ZdParamsRawU.dp_sw. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA DeflPremA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_drF ZdParamsA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the (hash_size - 1) shifts as this image's step engine leaves them (Z.land with 2^64 - 1 in place of mod) *)
Lemma land_lsl32_srl31 : forall h, 1 <= h < 2 ^ 31 -> Z.land ((h + -1) ≪ 32) 18446744073709551615 ≫ 31 = 2 * (h - 1).
Proof.
  intros h Hh. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  exact (lsl32_mod_srl31 h Hh).
Qed.

Lemma land_lsl32_srl32 : forall h, 1 <= h < 2 ^ 31 -> Z.land ((h + -1) ≪ 32) 18446744073709551615 ≫ 32 = h - 1.
Proof.
  intros h Hh. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  exact (lsl32_mod_srl32 h Hh).
Qed.

Lemma land_m32_dbl : forall h, 1 <= h < 2 ^ 31 -> Z.land (h + -1) 4294967295 ≪ 1 = 2 * (h - 1).
Proof.
  intros h Hh. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. exact (m32_dbl h Hh).
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.

Section Walk.
Context {rc : runConstT}.

(** CLEAR_HASH: head[hash_size - 1] = 0, then __asan_memset(head, 0, 2 * (hash_size - 1)).
                     , zlib 1.4 image (deflateParams at [a1115]): the block is at [a1115] = + 0x2fc (1.3.1: + 0x2f4),
    the memset's return address is [a1115] = + 0x368 (1.3.1: + 0x360); the instructions are the same *)
Lemma apa_clearA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (S hd hs lvl strategy : Z)
    (Q : machine_state -> Prop) (m : mem) (jih jhl : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG hd (2 * hs) -> rng RNG (shadow_of hd) (Z.of_nat (nshz hd (2 * hs))) ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> 0 < hd -> hd mod 8 = 0 -> amem_rng hd (2 * hs) ->
  (hd + 2 * hs <= S \/ S + 5968 <= hd) -> mem_inv psegs m ->
  rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 hd); C4 jih; C4 (Z_to_bv 64 hs)] ->
  rw_cells psegs m (hd + 2 * (hs - 1)) [C2 jhl] ->
  shz0 psegs m S 5968 -> shz0 psegs m hd (2 * hs) -> 256 <= hs <= 65536 ->
  (forall (m1 : mem) (a3 a4 : word),
     munch [(hd + 2 * (hs - 1), hd + 2 * hs)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     rw_cells psegs m1 (hd + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 (AddrA.f_deflateParams + 0x368)) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 hd)
                (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23
                (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 Callee6a.A6A_ASAN_MEMSET) fc None m1 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x2fc)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc S hd hs lvl strategy Q m jih jhl x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23
    x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RH RHS S0 S8 SM H0 H8 HM HS MI CH CHL SZS SZH HSR K.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, HM.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < hd /\ hd + 2 * hs <= 2 ^ 47) by (clear - H0 HM; lia).
  unfold shz0 in SZS, SZH. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, SZH, RSS, RHS. unfold SHB in SZS, SZH, RSS, RHS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (NH := nshz hd (2 * hs)) in *.
  assert (HNH : Z.of_nat (length (repeat (Z_to_bv 8 0) NH)) = (2 * hs + 7) / 8).
  { rewrite repeat_length. subst NH. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVH := Z.shiftr hd 3 + 2147450880) in *.
  assert (ESVH : id (SVH = Z.shiftr hd 3 + 2147450880)) by reflexivity. clearbody SVH.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVHB : 2147450880 <= SVH /\ SVH + (2 * hs + 7) / 8 <= 17594333495296)
    by (unfold id in ESVH; rewrite ESVH, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  hide SM. hide HM. hide HS.
  pose proof (munch_refl [(hd + 2 * (hs - 1), hd + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add a0,s1,120 ; srl ; add ; lbu shadow(S + 120) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS 15. zstep. zstep. if_false.
  (* add a3,s1,132 ; srl a0 ; add ; lb shadow(S + 132) ; ld a0 = head ; bnez ; mv s8,a1 ; mv s9,a2 ;
     lw a1 = hash_size ; addi -1 ; slli 32 ; srli 31 ; add a1,a0,a1 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS 16. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep. zstep. zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep.
  first [rewrite (land_lsl32_srl31 hs) by lia | rewrite (lsl32_mod_srl31 hs) by lia].
  (* srl a3,a1,3 ; add a3,a3,s4 ; lb shadow(head + 2 (hs - 1)) ; bnez *)
  assert (HNH' : Z.of_nat NH = (2 * hs + 7) / 8) by (rewrite <- HNH, repeat_length; reflexivity).
  zstep. zstep.
  replace (Z.shiftr (hd + 2 * (hs - 1)) 3 + 2147450880) with (SVH + (2 * (hs - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg hd); [lia | lia | exact ESVH | lia]).
  assert (KH : (Z.to_nat ((2 * (hs - 1)) / 8) < NH)%nat) by (clear - HNH' HSR; Z.div_mod_to_equations; lia).
  pose proof (u8ro_read psegs m SVH (repeat (Z_to_bv 8 0) NH) ((2 * (hs - 1)) / 8) (Z_to_bv 8 0)
                (wa (SVH + (2 * (hs - 1)) / 8)) SZH (A_u16.zeros_nth NH _ KH)
                ltac:(clear - HSR; Z.div_mod_to_equations; lia) eq_refl) as RDH.
  zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* srl a2,a2,32 ; sh zero,0(a1) ; slli a2,a2,1 ; li a1,0 ; jal __asan_memset *)
  zstep. remember (hd + 2 * (hs - 1)) as ha eqn:Eha in *. unfold id in HS, HM, SM. zstep. subst ha.
  hide HS. hide HM. hide SM.
  zstep. zstep. zstep.
  first [rewrite (land_m32_dbl hs) by lia | rewrite (m32_dbl hs) by lia].
  eapply K; eassumption.
Qed.

(** + 0x368 (back from __asan_memset; zlib 1.4 only): CLEAR_HASH's last statement `s->slid = 0` (the 4-byte cell
    S + 5960 = &s->matches + 32), then level / strategy back into a1 / a2 (saved in s8 / s9 by the clear block).
                       read from the 1.4 image, [a1115] .. [a1115] (add a0,s3,32 ; srl ; add ; lb ; bnez ;
    sw zero,0(a0) ; mv a2,s9 ; mv a1,s8). 1.3.1 had no such store *)
Lemma apa_slid0A : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (jsl : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> mem_inv psegs m ->
  rw_cells psegs m (S + 5960) [C4 jsl] -> shz0 psegs m S 5968 ->
  (forall m1 : mem,
     munch [(S + 5960, S + 5964)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     rw_cells psegs m1 (S + 5960) [C4 (Z_to_bv 64 0)] ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (S + 5960)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13
                x14 x15 x16 x17 x18 (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 x22
                (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x388)) fc None m1 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (S + 5928))
             (Z_to_bv 64 2147450880) x21 x22 (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x368)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc S lvl strategy Q m jsl x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x26 x27 x28
    x29 x30 x31 RIMG RS RSS S0 S8 SM MI CM SZS K.
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS, K |- *. unfold SHB in SZS, RSS, K |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S) by (clear - SM SVSB; lia).
  assert (E5928 : Z.shiftr (S + 5928) 3 + 2147450880 = SVS + 741)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  assert (E5960 : Z.shiftr (S + 5960) 3 + 2147450880 = SVS + 745)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  rewrite E5928 in K |- *.
  pose proof (munch_refl [(S + 5960, S + 5964)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add a0,s3,32 ; srl ; add ; lb shadow(S + 5960) ; bnez ; sw zero,0(a0) ; mv a2,s9 ; mv a1,s8 *)
  zstep. try (replace (S + 5928 + 32) with (S + 5960) by lia). zstep. zstep. rewrite E5960. sh_rd SZS 745. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** + 0x388 (1.4; from apa_slid0A, or from slide_hash's return at + 0x23c `mv a1,s9 ; mv a2,s8 ; j`):
    s->matches = 0, on to the level row at + 0x394. 1.3.1 had this at + 0x360 with the two moves inside; at 1.4 a1 / a2
    already hold level / strategy and s8 / s9 are not read again *)
Lemma apa_m0A : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (jm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> mem_inv psegs m ->
  rw_cells psegs m (S + 5928) [C4 jm] -> shz0 psegs m S 5968 ->
  (forall m1 : mem,
     munch [(S + 5928, S + 5932)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     rw_cells psegs m1 (S + 5928) [C4 (Z_to_bv 64 0)] ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15
                x16 x17 x18 (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 x22 (Z_to_bv 64 (shadow_of (S + 5928)))
                x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x394)) fc None m1 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 x22 (Z_to_bv 64 (shadow_of (S + 5928))) x24 x25
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x388)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc S lvl strategy Q m jm x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x21 x22 x24 x25 x26 x27 x28 x29
    x30 x31 RIMG RS RSS S0 S8 SM MI CM SZS K.
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS, K |- *. unfold SHB in SZS, RSS, K |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S) by (clear - SM SVSB; lia).
  assert (E5928 : Z.shiftr (S + 5928) 3 + 2147450880 = SVS + 741)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  rewrite E5928 in K |- *.
  pose proof (munch_refl [(S + 5928, S + 5932)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lb shadow(S + 5928) ; bnez ; sw zero *)
  sh_rd SZS 741. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  eapply K; eassumption.
Qed.

End Walk.
