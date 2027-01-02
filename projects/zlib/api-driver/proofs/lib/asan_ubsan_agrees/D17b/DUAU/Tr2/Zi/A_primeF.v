(*                      (                     ; the             /       ,                     the Both route): D17b/DUAU/Tr2/Zi/
   A_primeF.v = the AU walk of D17b/DUAU/Tr2/Zi/A_primeStmt.aprA (the AU inflatePrime, 151 instructions, = the Both body).
   Base: the 11-15 Both text D17b/Both/DUA/Zi/A_primeF.v (           , unreplayed, replay check 0, md5         ) by the
   shared bundle                                      (3ceb6036) with                 (d420cb18), then               
   (48f63fe4) with                 (2cd803a4): 0 REVIEW lines,            (fea33865) 0, retarget changed 0 lines. The
   walk's zstep decodes the AU image, so a build is the check of the image values.
   Changes to the base, proof only (names and the statement kept): the ASan r2 edition's      speed edits (D17b/DUA/Tr2/Zi/
   A_primeF.v,              ) carried over, the Both-only steps kept where they are: A_ir2F no longer imported (nothing
   of it is used); the two nia calls of VS32 (5.8 s and 93.6 s user here) as Z.mul_nonneg_nonneg / Z.mul_lt_mono_pos_r;
   value mod 2 ^ bits out of lia's sight after VS32; the disjunctive geometry facts hidden per stretch (local hide /
   unhide); leaf_check0 in three parts (leaf_check0f / 0a / 0b, three sentences; the Both strm & 7 check in 0f, the
   Both state & 7 check in 0b); the bits < 0 branch as sentences; live_refold's nshz_al side goals by assumption (lia
   as the fallback); before the two stores into the state the spent ov_read_bytes facts and the GOT / SHB cells are
   cleared. Absolute addresses of the base's comments dropped (symbol plus offset only). *)
(* BOTH-image text Both/DUA/Zi/A_primeF.v (unit-d (               ),           ;             's cut
                                     ): the both re-walk of DUA/Zi/A_primeF.v against       's Both/DUA/Zi/A_primeStmt.
   The both inflatePrime (151 instructions) is the ASan body plus UBSan's checks to `unimp`: strm & 7 and
   state & 7 in the state check; state == 0 and state & 7 again before each path writes the state; and the shift
   exponent `li a0,63 ; bltu a0,t0` (state->bits <= 63) before the shift. All close on the statement's premises.
   Steps marked "both" differ from the template; the other comments are the template's. *)
(* pc-inflate (ASan inflate API ring,           item 2): the walk of DUA/Zi/A_primeStmt.aprA, inflatePrime on the set-16
   dsl ASan image in the footprint form (A_leafF's state check; its bits = 0 return comes before the second read of
   strm->state, so the check here stops at the mode test). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Znumtheory.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_leafStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_primeStmt.
(*           (as the ASan r2 edition): A_ir2F no longer imported: nothing of it is used here *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
(*      (as the ASan r2 edition): the stores' side conditions are lia over every disjunctive geometry fact in context
   (2^k case splits); the walk hides the ones a stretch does not use *)
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(** A_leafF.leaf_check without its last line (the second read of strm->state).       in three parts, called as three
    sentences *)
Local Ltac leaf_check0f ST p b :=
  let K0 := fresh "K" in let KTa := fresh "KT" in
  let PV7 := fresh "PV7" in let S7 := fresh "S7" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 p ltac:(lia) ltac:(assumption)) as PV7;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 b ltac:(lia) ltac:(assumption)) as S7;
  zstep; carve_frame 16%nat ST; zstep; zstep; zstep; zstep; brF_f K0; clear K0;
  (* both: and ,p,7 ; bnez -> unimp *)
  zstep; zstep; brF_f KTa; clear KTa.
Local Ltac leaf_check0a E X Z0 p :=
  let K1 := fresh "K" in let K2 := fresh "K" in
  zstep; zstep; zstep; zstep; zstep; zstep; sh_atx E X p (p + 64) 8; sh_rd Z0 8;
  zstep; zstep; if_false; zstep; zstep; brF_f K1; clear K1;
  zstep; zstep; zstep; sh_atx E X p (p + 72) 9; sh_rd Z0 9; zstep; zstep; if_false; zstep; zstep; brF_f K2; clear K2.
Local Ltac leaf_check0b E X Z0 E2 X2 Z2 p b md :=
  let K3 := fresh "K" in let K4 := fresh "K" in let K5 := fresh "K" in let KTb := fresh "KT" in
  zstep; zstep; zstep; sh_atx E X p (p + 56) 7; sh_rd Z0 7; zstep; zstep; if_false; zstep; zstep; brF_f K3; clear K3;
  (* both: and ,b,7 ; bnez -> unimp *)
  zstep; zstep; brF_f KTb; clear KTb;
  zstep; zstep; replace (Z.shiftr b 3 + 2147450880) with (X2 + 0) by (unfold id in E2; rewrite E2; lia);
  sh_rd Z2 0; zstep; zstep; if_false; zstep; zstep; brF_t K4; clear K4;
  zstep; zstep; zstep; sh_atx E2 X2 b (b + 8) 1; sh_rd Z2 1; zstep;
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep; zstep; zstep; zstep; zstep; zstep;
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendF.mode_chk md) by lia; brF_f K5; clear K5.

(** the live stream handed back: the cells, and the two shadow facts re-folded from the preamble's atoms *)
Local Ltac live_refold ZS SC ZA ZF MR E1 Z1 p E2 Z2 b :=
  refine (conj ZS (conj SC (conj _ (conj _ (conj ZA (conj ZF MR))))));
  (*       nshz_al's side goals by the alignment / sign facts in context, lia only as the fallback *)
  [ unfold shz0;
    rewrite (nshz_al p 112) by (first [assumption | reflexivity | (apply Z.lt_le_incl; assumption) | (Z.div_mod_to_equations; lia)]);
    change (Z.to_nat (112 / 8)) with 14%nat;
    unfold shadow_of, SHB; unfold id in E1; rewrite <- E1; exact Z1
  | unfold shz0;
    rewrite (nshz_al b 7176) by (first [assumption | reflexivity | (apply Z.lt_le_incl; assumption) | (Z.div_mod_to_equations; lia)]);
    change (Z.to_nat (7176 / 8)) with 897%nat;
    unfold shadow_of, SHB; unfold id in E2; rewrite <- E2; exact Z2 ].

Lemma swrap32_small : forall x, 0 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. Z.div_mod_to_equations. lia.
Qed.
Lemma sx32_lit : forall x, 0 <= x < 2 ^ 31 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x H. unfold sx32. rewrite unsigned_lit by lia. rewrite swrap32_small by lia. reflexivity. Qed.
(** li a5,-1 ; sll a1,a5,a1 ; not a1 ; and a1,a2,a1: value's low bits *)
Lemma prime_mask : forall bits value, 0 < bits <= 16 ->
  Z.land (value mod 18446744073709551616)
    (Z.lxor (Z.shiftl 18446744073709551615 (bits mod 64) mod 18446744073709551616) 18446744073709551615)
  = value mod 2 ^ bits.
Proof.
  intros bits value H.
  assert (M : Z.lxor (Z.shiftl 18446744073709551615 (bits mod 64) mod 18446744073709551616) 18446744073709551615
              = Z.ones bits).
  { assert (HB : bits = 1 \/ bits = 2 \/ bits = 3 \/ bits = 4 \/ bits = 5 \/ bits = 6 \/ bits = 7 \/ bits = 8 \/
                 bits = 9 \/ bits = 10 \/ bits = 11 \/ bits = 12 \/ bits = 13 \/ bits = 14 \/ bits = 15 \/ bits = 16)
      by lia.
    repeat (destruct HB as [HB|HB]; [subst bits; vm_compute; reflexivity|]). subst bits. vm_compute. reflexivity. }
  rewrite M, Z.land_ones by lia.
  symmetry. apply Znumtheory.Zmod_div_mod; [apply Z.pow_pos_nonneg; lia | lia | ].
  exists (2 ^ (64 - bits)). rewrite <- Z.pow_add_r by lia. replace (64 - bits + bits) with 64 by lia. reflexivity.
Qed.
(** sllw a1,a1,t0 ; sll a1,a1,32 ; srl a1,a1,32: the 32-bit shift, zero-extended *)
Lemma prime_shift : forall v s, 0 <= v < 2 ^ 16 -> 0 <= s < 32 ->
  (bv_swrap 32 (Z.shiftl v (s mod 32)) mod 18446744073709551616) mod 4294967296 = (v * 2 ^ s) mod 2 ^ 32.
Proof.
  intros v s HV HS. rewrite (Z.mod_small s 32) by lia. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  set (X := v * 2 ^ s). assert (X0 : 0 <= X) by (subst X; nia). clearbody X.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. Z.div_mod_to_equations. lia.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma aprA_ok : aprA.
Proof.
  unfold aprA.
  intros RNG F fc sp lo pv S bits value Q m zah zfh mode hold sb
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT LIVE HB HR SBR BR VR KB KG.
  destruct LIVE as (ZS & SC & SZP & SZS & ZA & ZF & MR).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IPR in *. unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 16, sp)] m) as MU1.
  pose proof (munch_refl [(sp - 16, sp); (S + 96, S + 108)] m) as MU2.
  pose proof (wmono_refl psegs m) as WM.
  (*       the frame store keeps the pv / S cells by PVA / SST; then the stores to S keep the frame, pv and shadow
     cells by SST / SPV / SM (PVR / SR carry the plain ranges) *)
  hide PVM. hide SM. hide SPV.
  leaf_check0f ST pv S.
  leaf_check0a ESVP SVP SZP pv.
  leaf_check0b ESVP SVP SZP ESVS SVS SZS pv S mode.
  unhide SM. unhide SPV. hide PVA.
  (* beqz a1 (bits) *)
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K0; zify_cond K0 end.
  (* bits = 0: li a0,0 ; ld ra ; add sp ; ret *)
  1: (assert (B0 : bits = 0) by (clear - K0 BR; Z.div_mod_to_equations; lia); subst bits;
      zstep; zstep; zstep; release_frame FR ST sp; zstep; apply evtF_done;
      lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
        apply KG; [ left; lia | exact MU2 | exact WM | exact MI
                  | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; repeat split; try exact I; lia
                  | exact ST
                  | live_refold ZS SC ZA ZF MR ESVP SZP pv ESVS SZS S
                  | exact HB ] end).
  assert (BN : bits <> 0) by (clear - K0 BR; Z.div_mod_to_equations; lia). clear K0.
  (* bits <> 0: lbu shadow(pv + 56) ; bnez ; ld a5 = state ; bltz a1 *)
  sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K1; zify_cond K1 end.
  (* bits < 0: hold := 0 ; bits := 0 *)
  (*       the branch as sentences *)
  { assert (BL : bits < 0) by (clear - K1 BR; Z.div_mod_to_equations; lia). clear K1.
    clear MU1.
    (* both: beqz a4 -> unimp ; and a0,a4,7 ; bnez -> unimp *)
    zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13. sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. if_false. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
      lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
        apply KG; [ left; lia | exact MU2 | exact WM | exact MI
                  | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; repeat split; try exact I; lia
                  | exact ST
                  | live_refold ZS SC ZA ZF MR ESVP SZP pv ESVS SZS S
                  | unfold apr_hold, apr_bits; rewrite (proj2 (Z.eqb_neq bits 0) BN), (proj2 (Z.ltb_lt bits 0) BL);
                    exact HB ] end. }
  assert (BP : 0 < bits) by (clear - K1 BR BN; Z.div_mod_to_equations; lia). clear K1.
  (* bits > 0: li a3,16 ; bltu a3,a1 *)
  zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K2; zify_cond K2 end.
  (* bits > 16: Z_STREAM_ERROR *)
  1: (zstep; zstep; release_frame FR ST sp; zstep; apply evtF_done;
      lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
        apply KB; [ intros [H|[H _]]; lia | exact MU1 | exact WM | exact MI
                  | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU1; cbn [outside]; repeat split; try exact I; lia
                  | exact ST ] end).
  (* both: beqz a4 -> unimp ; and a3,a4,7 ; bnez -> unimp *)
  zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.
  (* add a3,a5,88 ; srl a4 ; add a4 ; lb a7 = shadow(S + 104) ; bnez ; lw t0 = bits ; addw a7,t0,a1 ; li t1,32 ; bltu t1,a7 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13. sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. rewrite (sx32_lit sb) by lia. zstep. rewrite ?(unsigned_lit sb) by lia.
  rewrite ?(swrap32_small (sb + bits)) by lia. zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K3; zify_cond K3 end.
  (* sb + bits > 32: Z_STREAM_ERROR *)
  1: (zstep; zstep; release_frame FR ST sp; zstep; apply evtF_done;
      lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
        apply KB; [ intros [H|[_ H]]; [lia | clear - H K3 SBR BP K2; Z.div_mod_to_equations; lia]
                  | exact MU1 | exact WM | exact MI
                  | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU1; cbn [outside]; repeat split; try exact I; lia
                  | exact ST ] end).
  assert (BS : sb + bits <= 32) by (clear - K3 SBR BP K2; Z.div_mod_to_equations; lia). clear K3.
  (* both: li a0,63 ; bltu a0,t0 -> unimp (the shift exponent state->bits) *)
  zstep. zstep. brF_f KTg. clear KTg.
  (* add a0,a5,80 ; srl ; add ; lbu shadow(S + 96) ; bnez *)
  clear MU1. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
  (* zlib 1.4 (                 ): li a4,-1 ; sll a1,a4,a1 ; not ; ld a4 = hold ; and a1,a2,a1 =
     value mod 2^bits, then an opaque atom vm *)
  zstep. zstep. zstep. zstep. zstep. rewrite (prime_mask bits value) by lia.
  pose proof (Z.mod_pos_bound value (2 ^ bits) ltac:(lia)) as VMB.
  remember (value mod 2 ^ bits) as vm eqn:EVM.
  assert (VM16 : 0 <= vm < 2 ^ 16) by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
  (* the shifted value fits 32 bits (bits + state->bits <= 32), so 1.4's 64-bit shift (`(unsigned long)value <<
     state->bits`: sext.w ; sll) adds what 1.3.1's 32-bit one did *)
  assert (VS32 : 0 <= vm * 2 ^ sb < 2 ^ 32).
  { assert (P0 : 0 < 2 ^ sb) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.mul_nonneg_nonneg; [exact (proj1 VM16)| lia]|].
    (*       the two nia calls over the whole walk context (5.8 s and 93.6 s user) as the monotonicity lemmas *)
    apply (Z.lt_le_trans _ (2 ^ bits * 2 ^ sb));
      [apply (proj1 (Z.mul_lt_mono_pos_r (2 ^ sb) vm (2 ^ bits) P0)); clear - VMB EVM; lia|].
    rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  (*       value mod 2 ^ bits out of lia's sight for the stores below (VM16 / VS32 carry what they need) *)
  clear VMB. change (id (vm = value mod 2 ^ bits)) in EVM.
  (* sext.w a1,a1 ; sll a1,a1,t0 ; add a1,a4,a1 ; sd -> hold ; lb shadow(S + 104) again ; bnez ; li a0,0 ;
     sw a7 -> bits ; ld ra ; add sp ; ret *)
  (*       the two stores re-prove every memory fact in context across the store; the shadow reads' spent
     ov_read_bytes facts are cleared first, and the GOT / SHB cells (read only inside leaf_check0a) *)
  zstep. zstep. zstep.
  repeat match goal with H : ov_read_bytes _ _ _ _ = _ |- _ => clear H end.
  clear GOT SHV.
  zstep.
  sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
  repeat match goal with H : ov_read_bytes _ _ _ _ = _ |- _ => clear H end.
  zstep.
  zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    apply KG; [ right; lia | exact MU2 | exact WM | exact MI
              | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; repeat split; try exact I; lia
              | exact ST
              | live_refold ZS SC ZA ZF MR ESVP SZP pv ESVS SZS S
              | ] end.
  (* the hold and bits cells as the statement has them *)
  replace (apr_hold hold sb bits value) with ((hold + (value mod 2 ^ bits * 2 ^ sb) mod 2 ^ 32) mod 2 ^ 64)
    by (unfold apr_hold; rewrite (proj2 (Z.eqb_neq bits 0) BN), (proj2 (Z.ltb_ge bits 0)) by lia;
        replace (2 ^ bits - 1) with (Z.ones bits) by (rewrite Z.ones_equiv; lia); rewrite Z.land_ones by lia;
        reflexivity).
  replace (apr_bits sb bits) with (sb + bits)
    by (unfold apr_bits; rewrite (proj2 (Z.eqb_neq bits 0) BN), (proj2 (Z.ltb_ge bits 0)) by lia; reflexivity).
  unfold id in EVM. rewrite <- EVM. rewrite (Z.mod_small (vm * 2 ^ sb) (2 ^ 32)) by exact VS32.
  rewrite ?(unsigned_lit vm), ?(unsigned_lit sb), ?(unsigned_lit hold) in HB by lia.
  rewrite ?Z.add_0_r in HB. rewrite ?(swrap32_small vm) in HB by lia.
  rewrite ?(Z.mod_small sb 64) in HB by lia. rewrite ?Z.shiftl_mul_pow2 in HB by lia.
  rewrite ?(Z.mod_small vm 18446744073709551616) in HB by lia.
  rewrite ?(Z.mod_small (vm * 2 ^ sb) 18446744073709551616) in HB by lia.
  rewrite Z_to_bv_mod64. exact HB.
Qed.
End Walk.
