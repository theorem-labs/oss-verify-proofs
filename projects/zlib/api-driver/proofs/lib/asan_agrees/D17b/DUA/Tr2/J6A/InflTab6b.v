(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflTab6b.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): a code table's place for the walks' shadow checks, over LMEMA / IAFP
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   (the twin of                 's iba_tab_sh): its amem range, its zero shadow, its footprint and its shadow
   footprint, and its separation from the frame and from state->back; for the state's codes array or inflate.c's
   fixed tables (InflTab6a). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenTaba.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Tab.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation S := (ca_S v). Local Abbreviation sp := (ca_sp v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma ia_tab_sh : forall (RNG : footprint) (w : iw) (M : word -> option byte) (p : codeptr),
    IAFP v RNG -> LMEMA v w M -> InflDec6.cofs_ok p -> 0 < cext p ->
    0 < ctab6a v p /\ ctab6a v p + 4 * cext p <= 2 ^ 47
    /\ amem_rng (ctab6a v p) (4 * cext p) /\ shz0 s6a_segs M (ctab6a v p) (4 * cext p)
    /\ rng RNG (ctab6a v p) (4 * cext p)
    /\ rng RNG (ctab6a v p / 2 ^ 3 + 2147450880) ((ctab6a v p + 4 * cext p - 1) / 2 ^ 3 - ctab6a v p / 2 ^ 3 + 1)
    /\ (ctab6a v p + 4 * cext p <= FA \/ FA + 512 <= ctab6a v p)
    /\ (ctab6a v p + 4 * cext p <= S + 7164 \/ S + 7168 <= ctab6a v p).
  Proof using C.
    intros RNG w M p FP HM Hp Hn.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_am v C) as (_ & Am_F & _ & _ & Am_S & _ & _ & _ & Am_lf & Am_df & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & Zlf & Zdf & _).
    assert (DSf : S + 7176 <= FA \/ sp <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (Himg : AddrA.img_hi <= FA) by lia.
    destruct p as [o| |]; cbn [ctab6a codeptr_addr cext InflDec6.cofs_ok] in *.
    - assert (Hsm : S = 16 * (S / 16)) by (pose proof (Z.div_mod S 16 ltac:(lia)); lia).
      split; [lia|]. split; [lia|].
      split; [unfold amem_rng in *; lia|].
      split; [apply (shz0_sub M S 7176); [lia | lia | lia | lia | exact ZS]|].
      split; [apply (rng_sub RNG S 7176); [apply (fa_obj _ _ FP); cbn; tauto | lia | lia]|].
      split.
      + pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
        apply (rng_sub _ _ _ _ _ H).
        * assert (S / 2 ^ 3 <= (S + 1384 + 4 * o) / 2 ^ 3) by (apply Z.div_le_mono; lia). lia.
        * assert (E2 : (S + 1384 + 4 * o + 4 * (1444 - o) - 1) / 2 ^ 3 = S / 2 ^ 3 + 894).
          { rewrite Hsm. change (2 ^ 3) with 8.
            replace (16 * (S / 16) + 1384 + 4 * o + 4 * (1444 - o) - 1) with (2 * (S / 16) * 8 + 7159) by lia.
            replace (16 * (S / 16)) with (2 * (S / 16) * 8) by lia.
            rewrite Z.div_add_l by lia. rewrite Z.div_mul by lia. reflexivity. }
          assert (E3 : (S + 7176 - 1) / 2 ^ 3 = S / 2 ^ 3 + 896).
          { rewrite Hsm. change (2 ^ 3) with 8.
            replace (16 * (S / 16) + 7176 - 1) with (2 * (S / 16) * 8 + 7175) by lia.
            replace (16 * (S / 16)) with (2 * (S / 16) * 8) by lia.
            rewrite Z.div_add_l by lia. rewrite Z.div_mul by lia. reflexivity. }
          rewrite E2, E3. lia.
      + split; lia.
    - split; [unfold IA_LENFIX; lia|]. split; [unfold IA_LENFIX; lia|].
      split; [exact Am_lf|]. split; [exact Zlf|].
      split; [apply (rng_sub RNG (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo))); [exact (fa_img _ _ FP) | unfold IA_LENFIX; lia | unfold IA_LENFIX; lia]|].
      split.
      + pose proof (sh_rng_div RNG (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo)) (fa_shimg _ _ FP)) as H. unfold shlo, shln in H.
        apply (rng_sub _ _ _ _ _ H); unfold IA_LENFIX; vm_compute; congruence.
      + split; [left; unfold IA_LENFIX in *; lia|]. left. pose proof (ia_o_S v C). unfold IA_LENFIX in *. lia.
    - split; [unfold IA_DISTFIX; lia|]. split; [unfold IA_DISTFIX; lia|].
      split; [exact Am_df|]. split; [exact Zdf|].
      split; [apply (rng_sub RNG (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo))); [exact (fa_img _ _ FP) | unfold IA_DISTFIX; lia | unfold IA_DISTFIX; lia]|].
      split.
      + pose proof (sh_rng_div RNG (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo)) (fa_shimg _ _ FP)) as H. unfold shlo, shln in H.
        apply (rng_sub _ _ _ _ _ H); unfold IA_DISTFIX; vm_compute; congruence.
      + split; [left; unfold IA_DISTFIX in *; lia|]. left. pose proof (ia_o_S v C). unfold IA_DISTFIX in *. lia.
  Qed.
End Tab.
End FXG.
