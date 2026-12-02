(*            (shared C5               , rules               ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                 /       ): r2 ASan edition. retarget_r5 (         , ASan
   AddrA pair): no literal to relabel; namecheck / decscan clean. Nothing changed but the module paths. *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the input search of inflateSync on the dsl ASan image,
   A_INFLATESYNC + 0x37c .. + 0x49c / + 0x61c (zlib 1.4; 1.3.1 + 0x38c .. + 0x4a8 / + 0x878), the ASan twin of U's
   +0x1cc .. +0x24c and its tail (DU/Zi/ZiSyncU): next_in, avail_in and have read; when there is input and got < 4,
   the search loop (A_isyncLoopA.isearch_loopA); then have := got, the state pointer spilled at SB + 88 (NEW in 1.4),
   avail_in -= n, next_in += n, total_in += n, and on got <> 4 the -3 exit to the epilogue at + 0x61c, on got = 4
   the found path at + 0x49c. The z_stream need not be 8-aligned: its shadow bytes are found by
   (pv + 8 k) >> 3 = (pv >> 3) + k. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iendF.   (* shb_off *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* the shadow address of a = B + 8 k, for any B >= 0 (no alignment) *)
Local Ltac sh_atu E X a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; subst X; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

(** the first k shadow bytes of a zero-shadowed range *)
Lemma shz0_prefixI : forall segs (m : mem) P len k, 0 <= P -> 8 * Z.of_nat k <= len -> shz0 segs m P len ->
  u8ro segs m (Z.shiftr P 3 + 2147450880) (repeat (Z_to_bv 8 0) k).
Proof.
  intros segs m P len k HP HK H. unfold shz0, u8ro, shadow_of, SHB in *.
  assert (NK : (k <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  replace (nshz P len) with (k + (nshz P len - k))%nat in H by lia.
  rewrite repeat_app in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma nshz_alI : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_litI : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** a 4-byte cell keeps its bytes under a value with the same low 32 bits *)
Lemma le4_recastI : forall (x : word) v, bv_unsigned x mod 2^32 = v mod 2^32 -> le4 x = le4 (Z_to_bv 64 v).
Proof.
  intros x v E. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by lia. rewrite E.
  rewrite (Z_to_le_bytes_mod 4 v 32) by lia. symmetry. apply (Z_to_le_bytes_mod 4 v 64). lia.
Qed.

Lemma rw_C4_recastI : forall segs (m : mem) a (x : word) v, bv_unsigned x mod 2^32 = v mod 2^32 ->
  rw_cells segs m a [C4 x] -> rw_cells segs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros segs m a x v E H. unfold rw_cells, cells_at in *. cbn [cells_bytes cbytes] in *.
  rewrite <- (le4_recastI x v E). exact H.
Qed.

(** have's word, loaded with lw, keeps its low 32 bits *)
Lemma sx32_modI : forall G, 0 <= G < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 G)) mod 2^32 = G mod 2^32.
Proof.
  intros G HG. pose proof (ZiSyncLemP.zext_sx32 G HG) as E. change 4294967295 with (Z.ones 32) in E.
  rewrite Z.land_ones in E by lia. rewrite E. rewrite (Z.mod_small G) by lia. reflexivity.
Qed.

(** the resumed count's `got > 3` test (lw, then bltu against 3): the sign extension does not matter *)
Lemma sx32_ge4I : forall g, 0 <= g < 2^32 -> (4 <= bv_unsigned (sx32 (Z_to_bv 64 g)) <-> 4 <= g).
Proof.
  intros g Hg. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; split; intros H; Z.div_mod_to_equations; lia.
Qed.

Section SearchA.
  Context {rc : runConstT}.

  (** + 0x37c with the state S (have at S + 156), the z_stream pv (next_in / avail_in / total_in), the input
      inp .. inp + |input|, the spill base SB = s1; a1 = &avail_in, a6 = its shadow address (the entry's), a2 = &have
      (the drain's). zlib 1.4 (mmap-port           , a14.dis         + 0x37c .. + 0x498; 1.3.1 + 0x38c .. + 0x4a4): the
      same blocks at other registers (s10 = the shadow base), and ONE new store, `sd s5,88(s1)` at + 0x448 (the state
      pointer spilled for the found path, on both exits). Two continuations: got <> 4 at + 0x61c with a1 = -3, got = 4
      at + 0x49c *)
  Definition isync_searchA : Prop :=
    forall (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S pv inp tin g SB : Z) (input : list Z) (j88 : word)
           (x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      mem_inv psegs m ->
      (* placement *)
      S mod 16 = 0 -> amem_rng S 7176 -> 0 < S -> amem_rng pv 112 -> 0 < pv -> (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 32 = 0 -> amem_rng SB 120 -> 0 < SB -> (S + 7176 <= SB \/ SB + 120 <= S) ->
      (pv + 112 <= SB \/ SB + 120 <= pv) ->
      (* the cells *)
      rw_cells psegs m pv [C8 (wz inp)] -> rw_cells psegs m (pv + 8) [C4 (wz (ZIface.zlength input))] ->
      rw_cells psegs m (pv + 16) [C8 (wz tin)] -> rw_cells psegs m (S + 156) [C4 (wz g)] ->
      rw_cells psegs m (SB + 88) [C8 j88] ->
      0 <= g < 2 ^ 32 -> 0 <= tin < 2 ^ 64 ->
      (* the shadow *)
      shz0 psegs m S 7176 -> shz0 psegs m pv 112 ->
      (* the input *)
      bytes_at psegs m inp (to_bytes input) -> Forall (fun b => 0 <= b < 256) input -> ZIface.zlength input < 2 ^ 32 ->
      0 <= inp /\ inp + ZIface.zlength input <= 2 ^ 47 ->
      (0 < ZIface.zlength input -> shz psegs m inp (ZIface.zlength input)) ->
      (* the footprint *)
      rng RNG S 7176 -> rng RNG (shadow_of S) 897 -> rng RNG pv 24 -> rng RNG (shadow_of pv) 3 -> rng RNG SB 120 ->
      (0 < ZIface.zlength input -> rng RNG inp (ZIface.zlength input)) ->
      (0 < ZIface.zlength input -> rng RNG (shadow_of inp) (Z.of_nat (nshz inp (ZIface.zlength input)))) ->
      (* the continuations *)
      (forall (mX : mem) (G N : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y20 y21 y22 y28 y29 y30 y31 : word),
         munch [(S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] m mX -> wmono psegs m mX -> mem_inv psegs mX ->
         InflateSync.syncsearch_loop input g 0 = (G, N) -> 0 <= N <= ZIface.zlength input -> G <> 4 ->
         rw_cells psegs mX (S + 156) [C4 (wz G)] -> rw_cells psegs mX pv [C8 (wz (inp + N))] ->
         rw_cells psegs mX (pv + 8) [C4 (wz (ZIface.zlength input - N))] -> rw_cells psegs mX (pv + 16) [C8 (wz (tin + N))] ->
         rw_cells psegs mX (SB + 88) [C8 (wz S)] ->
         Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 (wz SB) x10 (wz (-3)) y12 y13 y14 y15 y16 y17 (wz pv) x19 y20
                    y21 y22 x23 x24 x25 (wz 2147450880) x27 y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x61c))) fc None mX (seg_rom psegs))) ->
      (forall (mX : mem) (N : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         munch [(S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] m mX -> wmono psegs m mX -> mem_inv psegs mX ->
         InflateSync.syncsearch_loop input g 0 = (4, N) -> 0 <= N <= ZIface.zlength input ->
         rw_cells psegs mX (S + 156) [C4 (wz 4)] -> rw_cells psegs mX pv [C8 (wz (inp + N))] ->
         rw_cells psegs mX (pv + 8) [C4 (wz (ZIface.zlength input - N))] -> rw_cells psegs mX (pv + 16) [C8 (wz (tin + N))] ->
         rw_cells psegs mX (SB + 88) [C8 (wz S)] ->
         (* the found path reads these three: s6 = the new total_in, s5 = its address, s4 = its shadow address *)
         Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 (wz SB) x10 (wz 4) y12 y13 y14 y15 y16 y17 (wz pv) x19
                    (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz (pv + 16)) (wz (tin + N)) x23 x24 x25 (wz 2147450880) x27
                    y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x49c))) fc None mX (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 (wz (pv + 8)) (wz (S + 156)) x13 x14 x15
                 (wz (Z.shiftr (pv + 8) 3 + 2147450880)) x17 (wz pv) x19 x20 (wz S) x22 x23 x24 x25 (wz 2147450880) x27
                 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x37c))) fc None m (seg_rom psegs)).

  Lemma isync_searchA_ok : isync_searchA.
  Proof.
    unfold isync_searchA.
    intros RNG FR fc Q m S pv inp tin g SB input j88
      x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 APS SB32 SBM SB0 ASB APB CNI CAI CTI CHV CSB RG RT SZS PZS INB INR INL INA INSH
      RS RSS RP RPS RSB RIN RINS K3 K4.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM, SBM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    apply (shz0_prefixI psegs m pv 112 3) in PZS; [| lia| cbn; lia].
    unfold shadow_of, SHB in SZS, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 3 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    pose proof (munch_refl [(S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a5,s2,3 ; add a5,a5,s10 ; lbu a3,0(a5) (next_in's shadow) ; bnez *)
    zstep. zstep. sh_atu ESVP SVP pv 0. sh_rd PZS 0. zstep. zstep. if_false.
    (* lb a3,0(a6) (avail_in's shadow) ; ld a4,0(s2) next_in ; bnez *)
    sh_atu ESVP SVP (pv + 8) 1. sh_rd PZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false.
    (* srl t1,a2,3 ; add t1,t1,s10 ; lb a3,0(t1) (have's shadow) ; lwu t2,0(a1) avail_in ; bnez *)
    zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep.
    if_false.
    (* lw a7,0(a2) have ; li t0,0 ; beqz t2 *)
    zstep. zstep. zstep. rewrite (zx32_litI (ZIface.zlength input)) by lia.
    (* + 0x434, where the three paths meet: (G, N) = the search from g *)
    assert (TAIL : forall (G N : Z) (y5 y13 y17 y28 y29 y30 y31 : word),
      InflateSync.syncsearch_loop input g 0 = (G, N) -> 0 <= N <= ZIface.zlength input -> 0 <= G < 2 ^ 32 ->
      y17 = sx32 (wz G) -> y5 = wz N ->
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 y5 (wz (SVS + 19)) (wz (ZIface.zlength input)) x8 (wz SB) x10 (wz (pv + 8)) (wz (S + 156))
                 y13 (wz inp) (wz SVP) (wz (SVP + 1)) y17 (wz pv) x19 x20 (wz S) x22 x23 x24 x25 (wz 2147450880) x27
                 y28 y29 y30 y31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x434))) fc None m (seg_rom psegs))).
    { intros G N y5 y13 y17 y28 y29 y30 y31 ESS RN RGG E17 E5. subst y17 y5.
      (* lb a3,0(t1) ; bnez ; sw a7,0(a2) (have := got) *)
      sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
      (* lb a2,0(a6) ; bnez *)
      sh_rd PZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      (* sd s5,88(s1) (zlib 1.4: the state pointer spilled for the found path) *)
      zstep.
      (* lw a1,8(s2) ; subw a1,a1,t0 ; sw a1,8(s2) (avail_in -= n) *)
      zstep. zstep. zstep.
      (* lbu a1,0(a5) ; bnez *)
      sh_rd PZS 0. zstep. zstep. if_false.
      (* sll t0,t0,32 ; add s5,s2,16 ; srl s6,t0,32 ; srl s4,s5,3 ; add a4,a4,s6 ; sd a4,0(s2) (next_in += n) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      (* add s4,s4,s10 ; lbu a1,0(s4) (total_in's shadow) ; bnez *)
      zstep. sh_atu ESVP SVP (pv + 16) 2. sh_rd PZS 2. zstep. zstep. if_false.
      (* ld a1,0(s5) ; sext.w a7,a7 ; add s6,a1,s6 ; li a1,4 ; sd s6,0(s5) (total_in += n) ; bne a7,a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (ZiSyncLemP.land32_small N) in CNI, CTI by lia.
      apply (rw_C4_recastI _ _ _ _ (ZIface.zlength input - N) (ZiSyncLemP.avail_sub_mod _ _ RN INL)) in CAI.
      apply (rw_C4_recastI _ _ _ _ G (sx32_modI G RGG)) in CHV.
      if_cases KG4; zify_cond KG4.
      - (* got <> 4 (bne taken): li a1,-3 ; j + 0x61c *)
        assert (G4 : G <> 4) by (intros E; apply KG4; rewrite E; reflexivity).
        zstep. zstep. apply evtF_done.
        eapply K3; [exact MU| exact WM| exact MI| exact ESS| exact RN| exact G4| exact CHV| exact CNI| exact CAI| exact CTI
                   | exact CSB].
      - (* got = 4: on to the found path *)
        assert (EG4 : G = 4) by exact (ZiSyncLemP.got_eq4 G RGG KG4). subst G.
        apply evtF_done.
        rewrite (ZiSyncLemP.land32_small N) by lia.
        replace (SVP + 2) with (Z.shiftr (pv + 16) 3 + 2147450880)
          by (pose proof ESVP as E'; unfold id in E'; subst SVP; rewrite !Z.shiftr_div_pow2 by lia;
              change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        eapply K4; [exact MU| exact WM| exact MI| exact ESS| exact RN| exact CHV| exact CNI| exact CAI| exact CTI
                   | exact CSB]. }
    if_cases KL; zify_cond KL.
    { (* no input: straight to + 0x434 *)
      assert (EL : input = []) by (destruct input; [reflexivity| unfold ZIface.zlength in *; cbn [length] in *; lia]).
      eapply (TAIL g 0); [rewrite EL; reflexivity| lia| lia| reflexivity| reflexivity]. }
    (* li a3,3 ; bltu a3,a7 (got > 3: nothing to search) *)
    zstep. zstep. if_cases KG; zify_cond KG.
    { (* got >= 4: + 0x434, nothing read *)
      assert (G4 : 4 <= g) by (apply (proj1 (sx32_ge4I g RG)); lia).
      destruct input as [|b rest] eqn:EI; [exfalso; unfold ZIface.zlength in KL; cbn [length Z.of_nat] in KL; lia|].
      eapply (TAIL g 0); [cbn [InflateSync.syncsearch_loop]; rewrite (proj2 (Z.ltb_ge g 4)) by lia; reflexivity
                         | lia| lia| reflexivity| reflexivity]. }
    assert (G3 : g <= 3) by (destruct (Z_lt_le_dec g 4) as [Hl|Hl]; [lia| exfalso; apply (proj2 (sx32_ge4I g RG)) in Hl; lia]).
    rewrite (Stdio_pure.sx32_small g) by lia.
    (* li t0,0 ; li t3,0 ; li t4,4, then the search loop at + 0x3cc *)
    zstep. zstep. zstep.
    eapply (A_isyncLoopA.isearch_loopA) with (m := m) (inp := inp) (input := input) (j := 0) (g := g);
      [exact INB| exact INR| exact INL| exact INSH| exact INA| exact RIN| exact RINS| reflexivity| lia| lia| ].
    intros G N y14 y24 y25 ESS. change (skipn (Z.to_nat 0) input) with input in ESS.
    pose proof (ZiSyncLemP.ss_loop_range _ _ _ _ _ ESS ltac:(lia)) as (RGG & RNN).
    eapply (TAIL G N).
    - exact ESS.
    - clear - RNN. lia.
    - clear - RGG. lia.
    - rewrite (Stdio_pure.sx32_small G) by (clear - RGG; lia). reflexivity.
    - reflexivity.
  Qed.
End SearchA.


