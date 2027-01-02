(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsA3.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 506a72976f6fe8384b41a7f8952e8d9a *)
(*              (ASan deflateParams, the raw walks, part 3,           ): the level switch, ZdPrimeA1's recipe over
   ZdParamsA1's frame: [apa_levA] + 0x1e8, s->level == level (on to + 0x44c), s->level <> 0 or matches == 0 (on to
   + 0x374), matches == 1 (the call of slide_hash, back at + 0x23c), else CLEAR_HASH (+ 0x2f4). U:
   DU/Zd/ZdParamsRawU.dp_sw0 / dp_sw. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_drStmt ZdParamsA1 ZdParamsA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

(** + 0x1e8: the level switch's tests.
                     , zlib 1.4 image (deflateParams at [a1115]): the strategy store is at + 0x46c (1.3.1: + 0x44c),
    the level row at + 0x394 (+ 0x374), CLEAR_HASH at + 0x2fc (+ 0x2f4); the slide_hash call saves strategy in s8 and
    level in s9 (`mv s8,a2 ; mv s9,a1` at [a1115]; 1.3.1 had them the other way round) *)
Lemma apa_levA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy lv1 mt : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz st gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  rw_cells psegs m (S + 152) (A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv1) st gm nm) ->
  rw_cells psegs m (S + 5928) [C4 (Z_to_bv 64 mt)] ->
  shz0 psegs m S 5968 -> -2 ^ 31 <= lv1 < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 -> 0 <= lvl <= 9 ->
  (* s->level == level: on to the strategy store *)
  (lv1 = lvl ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 lv1) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14
                x15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x46c)) fc None m (seg_rom psegs))) ->
  (* the level row: s->level <> 0, or matches == 0 *)
  (forall y10 y19 y23 : word, lv1 <> lvl -> (lv1 <> 0 \/ mt = 0) ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14
                x15 x16 x17 (Z_to_bv 64 (S + 196)) y19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
                y23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x394)) fc None m (seg_rom psegs))) ->
  (* matches == 1: slide_hash(s), back at + 0x23c *)
  (lv1 <> lvl -> lv1 = 0 -> mt = 1 ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 (AddrA.f_deflateParams + 0x23c)) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 S)
                (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) (Z_to_bv 64 1) x14 x15 x16 x17 (Z_to_bv 64 (S + 196))
                (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
                (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 strategy) (Z_to_bv 64 lvl) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrA.f_slide_hash) fc None m (seg_rom psegs))) ->
  (* else CLEAR_HASH *)
  (lv1 <> lvl -> lv1 = 0 -> mt <> 0 -> mt <> 1 ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 mt) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                (Z_to_bv 64 1) x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 (shadow_of (S + 5928))) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x2fc)) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (Z.shiftr (S + 196) 3))
             x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1e8)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc S lvl strategy lv1 mt Q m bs ml pm ma ss msx la pl mc mlz st gm nm x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27
    x28 x29 x30 x31 RIMG RS RSS S0 S8 S47 CLV CMT SZS LV1 MTR LVL KS KL KH KC.
  unfold A_drStmt.drA_ms in CLV.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS |- *. unfold SHB in SZS, RSS |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (E196 : Z.shiftr (S + 196) 3 + 2147450880 = SVS + 24)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  assert (E5928 : Z.shiftr (S + 5928) 3 + 2147450880 = SVS + 741)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  unfold shadow_of, SHB in KS, KL, KH, KC. rewrite ?E196, ?E5928 in KS, KL, KH, KC.
  (* add s6,s6,s4 ; lb shadow(S + 196) ; bnez ; lw s->level ; beq a0,a1 *)
  zstep. rewrite E196. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small lv1) by lia. zstep.
  destruct (Z.eq_dec lv1 lvl) as [EL|EL].
  { subst lv1. rewrite ZdParamsA2.eqb_lit_eqA. apply KS. reflexivity. }
  rewrite (ZdParamsA1.eqb_lit_neqA lv1 lvl) by lia.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec lv1 0) as [E0|E0].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA lv1 0) by lia. cbn [negb]. apply KL; [exact EL | left; exact E0]. }
  subst lv1. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  (* lui a0,1 ; addw s3,a0,1832 ; add s3,s1,s3 ; srl s7 ; add s7 ; lb shadow(S + 5928) ; bnez ; lw matches ; beqz *)
  zstep. zstep. zstep. zstep. zstep. rewrite E5928. sh_rd SZS 741. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small mt) by lia. zstep.
  destruct (Z.eq_dec mt 0) as [M0|M0].
  { subst mt. rewrite ZdParamsA2.eqb_lit_eqA. apply KL; [exact EL | right; reflexivity]. }
  rewrite (ZdParamsA1.eqb_lit_neqA mt 0) by lia.
  (* li a3,1 ; bne a0,a3 *)
  zstep. zstep.
  destruct (Z.eq_dec mt 1) as [M1|M1].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA mt 1) by lia. cbn [negb]. first [apply KC; [exact EL | reflexivity | exact M0 | exact M1] | rewrite <- E5928; apply KC; [exact EL | reflexivity | exact M0 | exact M1]]. }
  subst mt. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  (* mv a0,s1 ; mv s8,a2 ; mv s9,a1 ; jal slide_hash *)
  zstep. zstep. zstep. zstep. first [apply KH; [exact EL | reflexivity | reflexivity] | rewrite <- E5928; apply KH; [exact EL | reflexivity | reflexivity]].
Qed.

End Walk.
