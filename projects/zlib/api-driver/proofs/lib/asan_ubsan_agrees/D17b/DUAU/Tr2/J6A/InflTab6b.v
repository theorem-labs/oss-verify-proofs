                                                                                                                   
                                                                                                                                                                                                             
                                                                                                                   
                        
                                                                                                                                                                                                              
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             
                                                                                                                                                                                                  
                                                                                                                      
                                                         
                                                        
                                                                       
                                                                                                             
                                                                                                                
                               
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenTaba.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Tab.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Lemma ia_tab_sh : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codeptr),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.cofs_ok p -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p <= 2 ^ 47
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p) (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p) (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p) (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p / 2 ^ 3 + 2147450880) ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p - 1) / 2 ^ 3 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p / 2 ^ 3 + 1)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p <= FA \/ FA + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext p <= S + 7164 \/ S + 7168 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v p).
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
    assert (Himg : AddrAU.img_hi <= FA) by lia.
    destruct p as [o| |]; cbn [ctab6a codeptr_addr cext OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.cofs_ok] in *.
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
      split; [apply (rng_sub RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)); [exact (fa_img _ _ FP) | unfold IA_LENFIX; lia | unfold IA_LENFIX; lia]|].
      split.
      + pose proof (sh_rng_div RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (fa_shimg _ _ FP)) as H. unfold shlo, shln in H.
        apply (rng_sub _ _ _ _ _ H); unfold IA_LENFIX; vm_compute; congruence.
      + split; [left; unfold IA_LENFIX in *; lia|]. left. pose proof (ia_o_S v C). unfold IA_LENFIX in *. lia.
    - split; [unfold IA_DISTFIX; lia|]. split; [unfold IA_DISTFIX; lia|].
      split; [exact Am_df|]. split; [exact Zdf|].
      split; [apply (rng_sub RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)); [exact (fa_img _ _ FP) | unfold IA_DISTFIX; lia | unfold IA_DISTFIX; lia]|].
      split.
      + pose proof (sh_rng_div RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (fa_shimg _ _ FP)) as H. unfold shlo, shln in H.
        apply (rng_sub _ _ _ _ _ H); unfold IA_DISTFIX; vm_compute; congruence.
      + split; [left; unfold IA_DISTFIX in *; lia|]. left. pose proof (ia_o_S v C). unfold IA_DISTFIX in *. lia.
  Qed.
End Tab.
End FXG.
