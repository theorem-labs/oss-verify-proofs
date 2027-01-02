(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(*                             (      ): over                                                                1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* ZIB_A, arm group LEN (g-residue,           ): the code tables LEN reads, over IBMEM on the dsl ASan image (the twin
   of J6BP/IbA_LenTabp's ib_tab_cells, with P's ib_cofs and tab1_facts reused): where a table lies (the state's codes
   array, or infback.c's fixed tables, IbRomL6a), its entries' range and address range; and, for the walks' shadow
   checks, its amem range, its zero shadow, and its footprint and shadow footprint (IBFP). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenTabp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRomL6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** a sub-range of a zero-shadow range has zero shadow *)
Lemma shz0_sub : forall (M : word -> option byte) (P L P' L' : Z),
  0 <= P -> 0 < L' -> P <= P' -> P' + L' <= P + L -> shz0 s6a_segs M P L -> shz0 s6a_segs M P' L'.
Proof.
  intros M P L P' L' HP HL' H1 H2 H. unfold shz0, Arr.u8ro, Mem.bytes_at in *. destruct H as (H0 & Hn & H).
  rewrite repeat_length in *. unfold nshz in *. rewrite ShadowSym.shadow_of_div in *.
  rewrite !Z.shiftr_div_pow2 in * by lia.
  assert (D1 : P / 2 ^ 3 <= P' / 2 ^ 3) by (apply Z.div_le_mono; lia).
  assert (D2 : (P' + L' - 1) / 2 ^ 3 <= (P + L - 1) / 2 ^ 3) by (apply Z.div_le_mono; lia).
  assert (D3 : P' / 2 ^ 3 <= (P' + L' - 1) / 2 ^ 3) by (apply Z.div_le_mono; lia).
  split; [lia|]. split; [lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi.
  assert (Hj : (Z.to_nat (P' / 2 ^ 3 - P / 2 ^ 3) + i < Z.to_nat ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1))%nat) by lia.
  specialize (H _ Hj). rewrite nth_error_repeat in H by exact Hj.
  rewrite <- H. f_equal. f_equal. lia.
Qed.

Section Tab.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation S := (bc_S v).

  (** a table in memory: its cells, its entries' range, its address range *)
  Lemma iba_tab_cells : forall (s : inflate_state) (M : word -> option byte) (p : codeptr),
    roda_clear M -> ibarrs v s M -> ib_cofs p ->
    cells s6a_segs M (ib_codeptr v p) 4 4 (cext p) (cat (is_codes s) p)
    /\ (forall i, 0 <= i < cext p -> 0 <= cat (is_codes s) p i < 2 ^ 32)
    /\ 0 < ib_codeptr v p /\ ib_codeptr v p + 4 * cext p <= 2 ^ 47.
  Proof using C.
    intros s M p HR HA Hp. pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    destruct p as [o| |]; cbn [ib_codeptr cext cat ib_cofs] in *.
    - split; [|split; [intros i Hi; apply B3; lia | lia]].
      pose proof (cells_shift s6a_segs M (S + 1384) 4%nat 1444 (arr_get (is_codes s)) o Cc Hp) as X.
      intros i Hi. exact (X i Hi).
    - split; [exact (iba_lenfix_cells M HR)|]. split; [exact lenfix_rng|]. unfold IB_LENFIX. lia.
    - split; [exact (iba_distfix_cells M HR)|]. split; [exact distfix_rng|]. unfold IB_DISTFIX. lia.
  Qed.

  (** a table's place for the shadow checks: amem, zero shadow, footprint, shadow footprint *)
  Lemma iba_tab_sh : forall (RNG : footprint) (M : word -> option byte) (p : codeptr),
    IBFP v RNG -> ibshadow v M -> ib_cofs p -> 0 < cext p ->
    amem_rng (ib_codeptr v p) (4 * cext p) /\ shz0 s6a_segs M (ib_codeptr v p) (4 * cext p)
    /\ rng RNG (ib_codeptr v p) (4 * cext p)
    /\ rng RNG (ib_codeptr v p / 2 ^ 3 + 2147450880)
              ((ib_codeptr v p + 4 * cext p - 1) / 2 ^ 3 - ib_codeptr v p / 2 ^ 3 + 1).
  Proof using C.
    intros RNG M p FP HS Hp Hn. pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (_ & _ & _ & _ & Am_S & _ & _ & _ & _ & Am_lf & Am_df & _).
    destruct HS as (_ & _ & ZS & _ & _ & _ & _ & _ & Zlf & Zdf & _).
    destruct p as [o| |]; cbn [ib_codeptr cext ib_cofs] in *.
    - assert (Hsm : S = 16 * (S / 16)) by (pose proof (Z.div_mod S 16 ltac:(lia)); lia).
      split; [unfold amem_rng in *; lia|].
      split; [apply (shz0_sub M S 7176); [lia | lia | lia | lia | exact ZS]|].
      split; [apply (rng_sub RNG S 7176); [exact (fp_S v RNG FP) | lia | lia]|].
      apply (rng_sub RNG (S / 2 ^ 3 + 2147450880) 897); [exact (fp_shS v RNG FP C) | |].
      + assert (S / 2 ^ 3 <= (S + 1384 + 4 * o) / 2 ^ 3) by (apply Z.div_le_mono; lia). lia.
      + (* zlib 1.4 (                       ): the codes array at S + 1384 (1.3.1: S + 1368), so its last byte is
           S + 7159 and its shadow byte S / 8 + 894 (1.3.1: S + 7143, S / 8 + 892) *)
        assert (E2 : (S + 1384 + 4 * o + 4 * (1444 - o) - 1) / 2 ^ 3 = S / 2 ^ 3 + 894).
        { rewrite Hsm. change (2 ^ 3) with 8.
          replace (16 * (S / 16) + 1384 + 4 * o + 4 * (1444 - o) - 1) with (2 * (S / 16) * 8 + 7159) by lia.
          replace (16 * (S / 16)) with (2 * (S / 16) * 8) by lia.
          rewrite Z.div_add_l by lia. rewrite Z.div_mul by lia. reflexivity. }
        rewrite E2. lia.
    - split; [exact Am_lf|]. split; [exact Zlf|].
      split; [apply (rng_sub RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)); [exact (fp_img v RNG FP) | unfold IB_LENFIX; lia | unfold IB_LENFIX; lia]|].
      pose proof (sh_rng_div RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (fp_shimg v RNG FP)) as H. unfold shlo, shln in H.
      apply (rng_sub _ _ _ _ _ H); unfold IB_LENFIX; vm_compute; congruence.
    - split; [exact Am_df|]. split; [exact Zdf|].
      split; [apply (rng_sub RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)); [exact (fp_img v RNG FP) | unfold IB_DISTFIX; lia | unfold IB_DISTFIX; lia]|].
      pose proof (sh_rng_div RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (fp_shimg v RNG FP)) as H. unfold shlo, shln in H.
      apply (rng_sub _ _ _ _ _ H); unfold IB_DISTFIX; vm_compute; congruence.
  Qed.
End Tab.
End FXG.
