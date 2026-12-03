(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA5.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA5.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: FIXED the 11-15 image-range hex literals (           ). Hand edits after
   the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdParamsA5.v (template md5         ), on the both
   deflateParams (both listing l.99291-     ), after my both ZdParamsA2 (            S in s0). THE THREE HEADS ARE
   RE-STATED (whole paths):
   - [apa_clearA]: CLEAR_HASH at + 0x344 (ASan, zlib 1.4: + 0x2fc) with S in s0 (ASan s1). The head's last entry gets
     UBSan's pointer checks (`bltu ; snez ; seqz ; xor ; beqz ; beqz ; and 1 ; bnez`, each to unimp; they hold by
     hd > 0, hd 8-aligned and the head inside application memory: no premise added); level / strategy are saved in
     s10 / s11 (ASan s8 / s9); a5 / a6 are the walk's; `mv a2,a3` gives the memset's length; the memset's return is
     + 0x3cc (ASan + 0x368);
   - [apa_slid0A]: + 0x3cc .. + 0x3e4, `s->slid = 0` through s3 = S + 5928. The both block has NO moves after it
     (ASan: `mv a2,s9 ; mv a1,s8`): a1 is the walk's at its end, and level / strategy stay in s10 / s11;
   - [apa_m0A]: + 0x3e4 .. + 0x3f8 (ASan + 0x388 .. + 0x394), `s->matches = 0` through s3 and s9 = its shadow (ASan s7),
     and level / strategy back into a1 / a2 from s10 / s11 (`mv a2,s11 ; mv a1,s10`, the both code's: the slide_hash
     path `j + 0x3e4` meets it there too).
   S stays in s0 through the three (the set block at + 0x3f8, my ZdParamsA4.apa_setA, reads it there). The image's
   footprint is the both one (        ). The lemmas keep the template's names; the step comments are the both code's. *)
(* reloc14 e1ad3662deb3aed2a26f815e3a73882e *)
(*              (ASan deflateParams, the raw walks, part 5,           ): CLEAR_HASH and the matches store, A_drF's
   adr_lm1 recipe: [apa_clearA] + 0x2f4, head[hash_size - 1] = 0 then the call of __asan_memset(head, 0,
   2 * (hash_size - 1)) (back at + 0x360); [apa_m0A] + 0x360, s->matches = 0, on to + 0x374. U:
   DU/Zd/ZdParamsRawU.dp_sw. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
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
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.

Section Walk.
Context {rc : runConstT}.

(** BOTH image, + 0x344: CLEAR_HASH: UBSan's checks on &head[hash_size - 1], head[hash_size - 1] = 0, then
    __asan_memset(head, 0, 2 * (hash_size - 1)), back at + 0x3cc; level / strategy saved in s10 / s11 (ASan, zlib 1.4:
    + 0x2fc, S in s1, back at + 0x368, s8 / s9) *)
Lemma apa_clearA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (S hd hs lvl strategy : Z)
    (Q : machine_state -> Prop) (m : mem) (jih jhl : word)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hd (2 * hs) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hd) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz hd (2 * hs))) ->
  0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 -> 0 < hd -> hd mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng hd (2 * hs) ->
  (hd + 2 * hs <= S \/ S + 5968 <= hd) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 120) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 hd); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jih; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 hs)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (hd + 2 * (hs - 1)) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C2 jhl] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hd (2 * hs) -> 256 <= hs <= 65536 ->
  (forall (m1 : mem) (a3 a4 a5 a6 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hd + 2 * (hs - 1), hd + 2 * hs)] m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (hd + 2 * (hs - 1)) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C2 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3cc)) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 hd)
                (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5 a6 x17 x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25
                (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x28 x29 x30 x31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x344)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc S hd hs lvl strategy Q m jih jhl x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23
    x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RH RHS S0 S8 SM H0 H8 HM HS MI CH CHL SZS SZH HSR K.
  (* both: bit 0 of &head[hash_size - 1] (UBSan's alignment check of the u16 pointer) *)
  assert (HL1 : Z.land (hd + 2 * (hs - 1)) 1 = 0).
  { change (Z.land (hd + 2 * (hs - 1)) 1) with (Z.land (hd + 2 * (hs - 1)) (Z.ones 1)).
    rewrite Z.land_ones by lia. change (2 ^ 1) with 2. clear - H8. Z.div_mod_to_equations. lia. }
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
  assert (HNH' : Z.of_nat NH = (2 * hs + 7) / 8) by (rewrite <- HNH, repeat_length; reflexivity).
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
  (* + 0x344: add a0,s0,120 ; srl a3,a0,3 ; add a3,a3,s4 ; lbu a3 = shadow(S + 120) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS 15. zstep. zstep. if_false.
  (* + 0x358: add a3,s0,132 ; srl a0,a3,3 ; add a0,a0,s4 ; lb a4 = shadow(S + 132) ; ld a0 = head ; bnez a4 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS 16. zstep. sx0. zstep. zstep. if_false.
  (* + 0x370: lw a3 = hash_size ; addi -1 ; slli 32 ; srli 31 (a3 = 2 (hs - 1), the memset's length) ; add a4,a0,a3 *)
  zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep.
  first [rewrite (land_lsl32_srl31 hs) by lia | rewrite (lsl32_mod_srl31 hs) by lia]. zstep.
  (* + 0x384, UBSan's pointer checks: bltu a4,a0 ; snez a5,a0 ; seqz a6,a4 ; xor a5,a5,a6 ; beqz a5 ; beqz a0 ;
     and a5,a4,1 ; bnez a5 (each to unimp) *)
  zstep. brF_f KTe. clear KTe.
  zstep. zstep. zstep.
  replace (0 <? hd) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (hd + 2 * (hs - 1) <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  zstep. brF_f KTf. clear KTf.
  zstep. brF_f KTg. clear KTg.
  zstep. rewrite HL1. zstep. brF_f KTh. clear KTh.
  (* + 0x3a4: mv s10,a1 ; mv s11,a2 ; srl a1,a4,3 ; add a1,a1,s4 ; lb a1 = shadow(head + 2 (hs - 1)) ; bnez *)
  zstep. zstep. zstep. zstep.
  replace (Z.shiftr (hd + 2 * (hs - 1)) 3 + 2147450880) with (SVH + (2 * (hs - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg hd); [lia | lia | exact ESVH | lia]).
  assert (KH : (Z.to_nat ((2 * (hs - 1)) / 8) < NH)%nat) by (clear - HNH' HSR; Z.div_mod_to_equations; lia).
  pose proof (u8ro_read psegs m SVH (repeat (Z_to_bv 8 0) NH) ((2 * (hs - 1)) / 8) (Z_to_bv 8 0)
                (wa (SVH + (2 * (hs - 1)) / 8)) SZH (A_u16.zeros_nth NH _ KH)
                ltac:(clear - HSR; Z.div_mod_to_equations; lia) eq_refl) as RDH.
  zstep. sx0. zstep. if_false.
  (* + 0x3bc: sh zero,0(a4) (the address as one atom) ; li a1,0 ; mv a2,a3 ; jal __asan_memset *)
  remember (hd + 2 * (hs - 1)) as ha eqn:Eha in *. unfold id in HS, HM, SM. zstep. subst ha.
  hide HS. hide HM. hide SM.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** BOTH image, + 0x3cc (back from __asan_memset): CLEAR_HASH's last statement `s->slid = 0` (the 4-byte cell
    S + 5960 = &s->matches + 32, through s3 = S + 5928), on to + 0x3e4. The both block has no moves after the store:
    a1 is the walk's at its end (ASan, zlib 1.4: + 0x368 .. + 0x388 with `mv a2,s9 ; mv a1,s8`) *)
Lemma apa_slid0A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (S : Z) (Q : machine_state -> Prop)
    (m : mem) (jsl : word)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 5960) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jsl] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 ->
  (forall (m1 : mem) (y11 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 5960, S + 5964)] m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (S + 5960) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 (S + 5960)) y11 x12 x13
                x14 x15 x16 x17 x18 (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3e4)) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (S + 5928))
             (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3cc)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc S Q m jsl x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 RIMG RS RSS S0 S8 SM MI CM SZS K.
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S) by (clear - SM SVSB; lia).
  assert (E5960 : Z.shiftr (S + 5960) 3 + 2147450880 = SVS + 745)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(S + 5960, S + 5964)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x3cc: add a0,s3,32 ; srl a1,a0,3 ; add a1,a1,s4 ; lb a1 = shadow(S + 5960) ; bnez ; sw zero,0(a0) -> slid *)
  zstep. try (replace (S + 5928 + 32) with (S + 5960) by lia). zstep. zstep. rewrite E5960. sh_rd SZS 745. zstep. sx0.
  zstep. if_false. zstep.
  eapply K; eassumption.
Qed.

(** BOTH image, + 0x3e4 (from apa_slid0A, or from slide_hash's return `j + 0x3e4`): s->matches = 0 through s3 and its
    shadow in s9, with level / strategy back into a1 / a2 from s10 / s11 (`mv a2,s11 ; mv a1,s10`), on to the level row
    at + 0x3f8 (ASan, zlib 1.4: + 0x388 .. + 0x394, the shadow in s7, no moves) *)
Lemma apa_m0A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (jm : word)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 5928) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jm] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 ->
  (forall m1 : mem,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 5928, S + 5932)] m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (S + 5928) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 0) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15
                x16 x17 x18 (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 x22 x23 x24
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928))) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3f8)) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 x22 x23 x24 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928)))
             (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3e4)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc S lvl strategy Q m jm x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x28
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
  rewrite E5928 in K |- *.
  pose proof (munch_refl [(S + 5928, S + 5932)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x3e4: lb a0,0(s9) = shadow(S + 5928) ; mv a2,s11 ; mv a1,s10 ; bnez a0 ; sw zero,0(s3) -> matches *)
  sh_rd SZS 741. zstep. sx0. zstep. zstep. zstep. if_false. zstep.
  eapply K; eassumption.
Qed.

End Walk.
