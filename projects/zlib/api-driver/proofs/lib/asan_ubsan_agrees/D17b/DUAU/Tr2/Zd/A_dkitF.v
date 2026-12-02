(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 1,          ): retarget_r5 FIXED the image range (the 11-15 bounds as
   literals -> AddrAU.img_lo / (AddrAU.img_hi - AddrAU.img_lo), l.302 of the port). By hand: the bound of rt_cellsA_hi /
   rt_cellsA_hiW, 11-15's literal end of the image's runtime-data pages, is r2's AddrAU.d__ZN6__asan11kHighMemEndE + 24, the end of
   the window over which r2's D17b/DUAU/Tr2/Sp/A_hclearA.rt_cellsA_munch keeps rt_cellsA ([AddrAU.seg2_lo, that end)); the
   two proofs are unchanged. (The ASan port 75afa3f3 instead added rt_cellsA_munch_lo, because r2's ASan A_hclearA states its
   lemma over A_rt_pages; the AU A_hclearA already has the narrow window.) Also by hand (decscan,    ): the configuration
   table's address and shadow in cfg_sh_d / cfg_sh_dn / cfg_shc_d / cfg_shc_0 / cfg_sh_0m / cfg_sh_0, 11-15 decimal literals,
   are AddrAU.d_configuration_table / shadow_of AddrAU.d_configuration_table, the ASan port's form with its
   proofs (unfold shadow_of, SHB first). Comment reworded        (no literal addresses in my notes), text otherwise as           *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/A_dkitF.v (row owner        ; this edition is
   on             's word           relayed by            the board's class "half-moved pair", a numeral computed from a
   moved address is a hand's). BASE:        's r7 bytes in trial tree tdl, md5                                   ONLY
   CHANGE: the shadow of the configuration table in six lemma statements (cfg_sh_d, cfg_sh_dn, cfg_shc_d, cfg_shc_0, the
   mod form of cfg_sh_0, cfg_sh_0; l.208, 214, 220, 222, 225, 230 of the base):            (=         / 8 + 2147450880,
   the patched table) ->            (=        / 8 + 2147450880;        =         = AddrAU.d_configuration_table at
   17b, already r7's on the same lines). The comments at l.7 and l.206 of the base still name the patched numbers. *)
(* reloc17b 57473a01b89b1859541196e45586670e *)
(* reloc14 aff90734abae259c808011f9b8063351 *)
(*                    (      's cut, the Zd re-walks' kit): the BOTH twin of                  (template md5         ):
   the bound Requires and the image's own paths gain `Both`; DUA.Sp.FpKitA and E1.MemRel / MemFill are not bound and
   stay; four literals move to the both image: the runtime cells' hull end         ->         (b5's row,                 
   b607f80f), IMG6A_RLEN          ->          (b5's                  row 3), the configuration table         =        ->
           =        (Both.DUA.AddrA.d_configuration_table) and its shadow            ->            (       / 8 +
   2147450880). *)
(*              (ASan deflate,                      item 5): the shared kit of the ASan deflate API walks (DUA/Zd/A_*F) in
   the footprint form. The generic lemmas are copies of pc-inflate's (DUA/Zi/A_updwinF: nshz_al; A_iendF: shb_off;
   A_uwbodyF: shz_sub, stk_wmonoA, stk_mappedA, agree_munch3), so the deflate side does not depend on the inflate
   walks; [amsR] is the __asan_memset twin of A_uwbodyF's amcR over mmap-port's                                   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

(** the shadow bytes of an 8-aligned block [P, P + len): nshz = len / 8 *)
Lemma nshz_al : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

(** shadow(a) = the atom base X + k, for a in granule k of the 8-aligned base B; X = shadow(B) *)
Lemma shb_off : forall B X a k, B mod 8 = 0 -> 0 <= B -> X = Z.shiftr B 3 + 2147450880 -> 0 <= k ->
  B + 8 * k <= a < B + 8 * k + 8 -> Z.shiftr a 3 + 2147450880 = X + k.
Proof.
  intros B X a k HB B0 EX K0 HA. subst X. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** the runtime cells survive a write of one range above the image's runtime-data pages *)
Lemma rt_cellsA_hi : forall a b (m m' : mem),
  rt_cellsA m -> munch [(a, b)] m m' -> wmono psegs m m' -> (AddrAU.d__ZN6__asan11kHighMemEndE + 24) <= a -> rt_cellsA m'.
Proof.
  intros a b m m' RT MU WM HA.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|].
  intros x Hx. cbn [outside]. split; [lia| exact I].
Qed.

(** ... and any munch whose ranges all lie above those pages *)
Lemma rt_cellsA_hiW : forall W (m m' : mem),
  rt_cellsA m -> munch W m m' -> wmono psegs m m' -> Forall (fun r => (AddrAU.d__ZN6__asan11kHighMemEndE + 24) <= fst r) W -> rt_cellsA m'.
Proof.
  intros W m m' RT MU WM HW.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|].
  intros x Hx. clear RT MU WM. induction HW as [|[a b] W' HA HW' IH]; cbn [outside fst] in *; [exact I|].
  split; [lia| exact IH].
Qed.

Lemma shz_sub : forall m P len P' len', shz psegs m P len -> 0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
  shz psegs m P' len'.
Proof.
  intros m P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (nshz P len) = gl - g0 + 1) by (unfold nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (nshz P' len') = gl' - g0' + 1) by (unfold nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, shadow_of in *. destruct U as (UA & UL & UB).
    unfold shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SHB + Z.of_nat i) with (Z.shiftr P 3 + SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (nshz P len) = Z.to_nat (gl - g0))%nat) by lia.
    assert (HN' : (Nat.pred (nshz P' len') = Z.to_nat (gl' - g0'))%nat) by lia.
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite !nth_error_repeat by lia. reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by lia. subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by lia. reflexivity.
      * (*                speed, proof only (the ASan port         's fix): the strict bound once, then each side lia over
           three facts (2.20 s + 1.62 s u in one sentence before) *)
        assert (Lt : gl' < gl) by (clear - Eg M2; lia).
        rewrite nth_error_app1 by (rewrite repeat_length; clear - Lt M1 M3; lia).
        rewrite nth_error_repeat by (clear - Lt M1 M3; lia). reflexivity.
Qed.

(** a stack fact over ground above the image survives any run that keeps writability *)
Lemma stk_wmonoA : forall (m m' : mem) lo hi, stk psegs m lo hi -> AddrAU.img_hi <= lo -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as (W0 & _). pose proof (WM _ W0) as W1. split; [exact W1|].
  assert (A0 : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  rewrite ref_wview_overlay in W1 by lia. rewrite ref_mrd_overlay by lia.
  destruct (m' (wa a)) as [b|]; [exists b; reflexivity| contradiction].
Qed.

(** a stack fact's bytes above the image are the memory's own *)
Lemma stk_mappedA : forall (m : mem) lo hi a n,
  stk psegs m lo hi -> AddrAU.img_hi <= lo -> lo <= a -> a + n <= hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m a n.
Proof.
  intros m lo hi a n (S0 & S1 & S2) HI L1 L2 x Hx.
  destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
  unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
  rewrite ref_mrd_overlay in Hb by lia. rewrite Hb. discriminate.
Qed.

(** a call's agree_out as a munch over the destination, the stack window and its shadow *)
Lemma agree_munch3 : forall D n spc STK (m m' : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((D, n) :: stk_out spc STK) m m' ->
  munch [(D, D + n); (spc - STK, spc); (shadow_of (spc - STK), shadow_of (spc - STK) + Z.of_nat (nshz (spc - STK) STK))] m m'.
Proof.
  intros D n spc STK m m' H x Hx. apply H. unfold stk_out. cbn [outside] in Hx.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]. lia.
Qed.

(** asan_win's shadow words are writability facts: any run that keeps writability keeps them (A_uwbodyF) *)
Lemma asan_win_wmono : forall (m m' : mem) P n, asan_win m P n -> wmono psegs m m' -> asan_win m' P n.
Proof.
  intros m m' P n (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) WM. split; [exact AR|]. split; [exact NB|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(** the walker's forms of `negw` of a negative int (U: ZdResetRawU) *)
Lemma land_neg64 : forall w, -2^63 <= w < 0 -> Z.land w 18446744073709551615 = w + 2^64.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. Z.div_mod_to_equations. lia. Qed.

Lemma swrap_negw : forall w, -2^31 < w < 0 -> bv_swrap 32 (0 - (w + 2^64)) = - w.
Proof.
  intros w Hw. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** ... in the stepper's other rendering, 0 - w mod 2^64 *)
Lemma swrap_negw_mod : forall w, -2^31 < w < 0 -> bv_swrap 32 (0 - w mod 18446744073709551616) = - w.
Proof.
  intros w Hw. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** the walker's forms of 2 * w_size (lwu ; slli 1) and of 2 * (hash_size - 1) (slli 32 ; srli 31) (U: ZdReset2RawU) *)
Lemma zx32_dbl : forall w, 0 <= w < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 w)) ≪ 1 = 2 * w.
Proof.
  intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia.
  rewrite (unsigned_lit w) by lia. rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.

Lemma lsl32_srl31 : forall h, 1 <= h < 2^31 -> Z.land ((h + -1) ≪ 32) 18446744073709551615 ≫ 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. lia.
Qed.

(** ... and the ASan build's renderings, with the mod *)
Lemma lsl32_mod_srl31 : forall h, 1 <= h < 2^31 -> ((h + -1) ≪ 32 mod 18446744073709551616) ≫ 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. lia.
Qed.

Lemma lsl32_mod_srl32 : forall h, 1 <= h < 2^31 -> ((h + -1) ≪ 32 mod 18446744073709551616) ≫ 32 = h - 1.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.div_mul by lia. lia.
Qed.

Lemma m32_dbl : forall h, 1 <= h < 2^31 -> ((h + -1) mod 4294967296) ≪ 1 = 2 * (h - 1).
Proof. intros h Hh. rewrite Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma zx16_small : forall e, 0 <= e < 2^16 -> zx16 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e He. unfold zx16. rewrite (unsigned_lit e) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma shl4_mul : forall l, 0 <= l -> l ≪ 4 = 16 * l.
Proof. intros l Hl. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

(** the configuration table's shadow bytes (AddrAU.d_configuration_table, 8-aligned): row l, field offset d.
              C5 AU port: the 11-15 text wrote the table's address and its shadow as DECIMAL literals (of the 11-15
    image); here they are AddrAU.d_configuration_table and shadow_of AddrAU.d_configuration_table,
    as the ASan port D17b/DUA/Tr2/Zd/A_dkitF          (           ) writes them with AddrA (statements and proofs as there) *)
Lemma cfg_sh_d : forall l d, 0 <= l <= 9 -> 0 <= d < 8 ->
  ((AddrAU.d_configuration_table + 16 * l + d) mod 18446744073709551616) ≫ 3 + 2147450880
    = shadow_of AddrAU.d_configuration_table + 2 * l.
Proof.
  intros l d Hl Hd. unfold shadow_of, SHB. rewrite Z.mod_small by lia. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma cfg_sh_dn : forall l d, 0 <= l <= 9 -> 0 <= d < 8 ->
  (AddrAU.d_configuration_table + 16 * l + d) ≫ 3 + 2147450880 = shadow_of AddrAU.d_configuration_table + 2 * l.
Proof.
  intros l d Hl Hd. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.
(** ... with the row's base remembered as one atom cb *)
Lemma cfg_shc_d : forall cb l d, cb = AddrAU.d_configuration_table + 16 * l -> 0 <= l <= 9 -> 0 <= d < 8 ->
  (cb + d) ≫ 3 + 2147450880 = shadow_of AddrAU.d_configuration_table + 2 * l.
Proof. intros cb l d -> Hl Hd. apply cfg_sh_dn; lia. Qed.
Lemma cfg_shc_0 : forall cb l, cb = AddrAU.d_configuration_table + 16 * l -> 0 <= l <= 9 ->
  cb ≫ 3 + 2147450880 = shadow_of AddrAU.d_configuration_table + 2 * l.
Proof. intros cb l -> Hl. rewrite <- (Z.add_0_r (AddrAU.d_configuration_table + 16 * l)). apply cfg_sh_dn; lia. Qed.
Lemma cfg_sh_0m : forall l, 0 <= l <= 9 ->
  ((AddrAU.d_configuration_table + 16 * l) mod 18446744073709551616) ≫ 3 + 2147450880
    = shadow_of AddrAU.d_configuration_table + 2 * l.
Proof.
  intros l Hl. unfold shadow_of, SHB. rewrite Z.mod_small by lia. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma cfg_sh_0 : forall l, 0 <= l <= 9 ->
  (AddrAU.d_configuration_table + 16 * l) ≫ 3 + 2147450880 = shadow_of AddrAU.d_configuration_table + 2 * l.
Proof.
  intros l Hl. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** shadow(B + d) = shadow(B) + d / 8 for an 8-aligned B *)
Lemma shb_offg : forall B X d, B mod 8 = 0 -> 0 <= B -> X = Z.shiftr B 3 + 2147450880 -> 0 <= d ->
  Z.shiftr (B + d) 3 + 2147450880 = X + d / 8.
Proof.
  intros B X d HB B0 EX D0. subst X. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** a 4096-byte stack window below an 8-aligned b: 512 shadow bytes, ending at shadow_of b *)
Lemma win_nshzG : forall b, b mod 8 = 0 -> 0 <= b - 4096 ->
  Z.of_nat (nshz (b - 4096) 4096) = 512 /\ shadow_of b = shadow_of (b - 4096) + 512.
Proof.
  intros b H8 H0. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the shadow of an application range apart from an 8-aligned range [lo', lo' + len') is apart from its shadow *)
Lemma sh_apart_rng : forall P len lo' len', 0 <= P -> 0 < len -> 0 <= lo' -> lo' mod 8 = 0 -> len' mod 8 = 0 ->
  (P + len <= lo' \/ lo' + len' <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of lo' \/ shadow_of lo' + len' / 8 <= shadow_of P.
Proof.
  intros P len lo' len' P0 L L0 H8 HL H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** a zero-shadow fact across a run that leaves its shadow bytes alone *)
Lemma shz0_transport : forall W (m m' : mem) P len,
  shz0 psegs m P len -> munch W m m' -> disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)) -> shz0 psegs m' P len.
Proof.
  intros W m m' P len H MU D. unfold shz0, u8ro in *. eapply bytes_at_transport; [exact H| exact MU|].
  rewrite repeat_length. exact D.
Qed.

(** the shadow of [P, P + len) in application memory lies below every HighMem stack address *)
Lemma sh_below_high : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  shadow_of P + Z.of_nat (nshz P len) <= 17594333495296.
Proof.
  intros P len P0 L H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Section Calls.
Context {rc : runConstT}.
Hypothesis MSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR.

(** __asan_memset(D, c, n) at a call site, in the walk's memory terms *)
Lemma amsR : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra spw gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spc D c n : Z) (junk : list byte),
  spw = Z_to_bv 64 spc -> 0 <= spc < 2 ^ 64 ->
  0 <= D -> D + n < 2 ^ 64 -> 0 <= n -> 0 <= c < 2 ^ 64 ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] ->
  (0 < n -> shz psegs m D n /\ asan_win m D n) ->
  rt_cellsA m -> mem_inv psegs m ->
  HIGHMEM_LO <= spc - AM_STK -> spc <= 2 ^ 47 -> stk_shz0 psegs m spc AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (spc - AM_STK) AM_STK ->
  (D + n <= spc - AM_STK \/ spc <= D) ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (spc - AM_STK) AM_STK -> rng RNG D n -> (0 < n -> win_shad_rng RNG D n) ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     rw_cells psegs m' D [CB (Z.to_nat n) (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb c) (Z.to_nat n))] ->
     munch [(D, D + n); (spc - AM_STK, spc);
            (shadow_of (spc - AM_STK), shadow_of (spc - AM_STK) + Z.of_nat (nshz (spc - AM_STK) AM_STK))] m m' ->
     wmono psegs m m' -> stk_shz0 psegs m' spc AM_STK -> mem_inv psegs m' ->
     evtF psegs RNG Q (MS (mkR ra spw gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 c) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros ESP SPR D0 DH N0 C0 DST SHZ RT MI SPL SPH SZ0 MAP SEPD RIMG RSTK RD RWIN K.
  assert (BSP : bv_unsigned spw = spc) by (subst spw; apply unsigned_lit; lia).
  eapply evtF_cut.
  { change (seg_rom psegs) with (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change psegs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs at 1.
    eapply (MSR RNG ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 c) (Z_to_bv 64 n) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D c n junk);
      rewrite ?BSP;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *;
      first [ exact DST | exact RT | exact MI | exact SZ0 | exact MAP | exact RIMG | exact RSTK
            | exact RD | exact RWIN | exact SHZ | reflexivity | lia ]. }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & DC & AG & SZ & GR & MI').
  subst ms'. rewrite BSP in AG, SZ.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
  eapply K; [exact DC | exact (agree_munch3 _ _ _ _ _ _ AG) | exact (wmono_grow psegs m m' GR) | exact SZ | exact MI'].
Qed.

End Calls.
