(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 3 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*                          (                    , scope r2 = SER-ZS;                    /         dsl_ser_str, dsl_ser_u32
   and dsl_ser_bytes are BYTECMP EQUAL on the asan-ubsan pin, so the walk's code points are the 11-15 ones, as symbol +
   offset): the AU port of the 11-15 Both text above,                  (port_r4 +             + retarget_r5 +            ;
   TOOLS 3786b230): retarget_r5 FIXED the image range only (AddrAU.img_lo, AddrAU.img_hi - AddrAU.img_lo). By hand:
   (a) the Requires of Sp.A_tr_IA and Zd.A_dkitF DROPPED (A_tr_IA has no AU twin,                   ):
       strlen_okA is A_serStrA.strlen_okA, its one AU home (                  ), with the 11-15 body word for word, so
       ser_strA's statement changes in that module path only; A_dkitF.stk_wmonoA / A_dkitF.shz_sub are restated
       below under     as stk_wmonoS / shz_subS, from          's AU A_dkitF (published           the 11-15 text with
       AddrAU.img_hi; shz_sub's last bullet in          's      form); the new names keep them apart from A_dkitF's.
   (b) ser_strA's proof-internal IMGc: the 11-15 decimal bound (the end of the 11-15 image's shadow) is AddrAU.img_hi;
       its four uses are image cells (A_SHGOT, A_SHVAR, A_UAR, RtCellsA.A_UARGOT). No statement changes.
   (c) comment addresses written as symbol names. The two shadow decimals in OUTc are ShadowA.SHB and SHB + 512
       (the same value on AU), not image addresses.
   (d)      speed, proof only: str_tailA's MU3s / MU05 and ser_strA's SUBc close each range from the window conjunct
       that holds it, SZ2's tauto runs over its one hypothesis, and STRF's shadow rng_sub over the string's bounds; the
       11-15 tactic is the last fallback in each.
            's A_serCallA must not be Required here (the SERCALL cycle). Symbol plus offset only. *)
(*        (                ; seat S5 of             , lent to             's Both/ layer),             the WALK part
   of the both twin of                    (NEW SHAPE): dsl_ser_str(S, p) on the both image (dsl_ser_str, listing
                                            , the function's lines): a 32-byte frame (ra, s0, s1, s2); p = NULL: a tail jump
   into dsl_ser_u32(S, -1); else strlen(p) through the interceptor, dsl_ser_u32(S, min(len, 0xFFFFFFFE)) and a TAIL
   JUMP into dsl_ser_bytes(S, p, len). The ASan function has a 48-byte frame and the FNV loop inline. Written by
   hand after the template, on the kept kit A_serKeptA; the Require block and `str_shz0_back` are made by
                                   from my raw twin of A_serEntA. The non-walk part is A_serStrA.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serbytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_seru32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serstr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serBytesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serbytesF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serbytesFW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32AW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serStrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(**     (             ): A_dkitF.shz_sub and A_dkitF.stk_wmonoA, statements and proofs as in          's AU
    D17b/DUAU/Tr2/Zd/A_dkitF.v (published         ; the 11-15 Both Zd/A_dkitF.v with AddrAU.img_hi), under new names *)
Lemma shz_subS : forall m P len P' len', shz psegs m P len -> 0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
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
           three facts *)
        assert (Lt : gl' < gl) by (clear - Eg M2; lia).
        rewrite nth_error_app1 by (rewrite repeat_length; clear - Lt M1 M3; lia).
        rewrite nth_error_repeat by (clear - Lt M1 M3; lia). reflexivity.
Qed.

(** a stack fact over ground above the image survives any run that keeps writability *)
Lemma stk_wmonoS : forall (m m' : word -> option byte) lo hi, stk psegs m lo hi -> AddrAU.img_hi <= lo -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as (W0 & _). pose proof (WM _ W0) as W1. split; [exact W1|].
  assert (A0 : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  rewrite ref_wview_overlay in W1 by lia. rewrite ref_mrd_overlay by lia.
  destruct (m' (wa a)) as [b|]; [exists b; reflexivity| contradiction].
Qed.

Section StrShz.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the stack's zero shadow over [SP0 - W, SP0) after the entry (A_serEntA.ser_shz0_back's twin for a 32-byte frame) *)
  Lemma str_shz0_back : forall L (m m0 m' : word -> option byte) lo SP0 SPF W,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + W <= SP0 -> SP0 - W + 4096 < SPF -> (SP0 - W) mod 32 = 0 -> SP0 mod 16 = 0 -> SPF mod 32 = 0 ->
    SPF + 32 <= SP0 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP0 W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP0 + -32, SP0)] m m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) m0 m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' SP0 W.
  Proof.
    intros L m m0 m' lo SP0 SPF W LOA LOW WS W32 SP16 SF32 SFB SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    assert (PIECE : forall P len, SP0 - W <= P -> P + len <= SP0 -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF - 4096 \/ SPF <= P) ->
                      shz0 psegs m P len -> shz0 psegs m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W))).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegs m' SPF (SP0 - SPF)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF - 4096) with (SP0 - W + (SPF - 4096 - (SP0 - W))) in SZ' by lia.
    pose proof (shz0_app psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W)) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace SPF with (SP0 - W + (SPF - 4096 - (SP0 - W) + 4096)) in A3 at 1 by lia.
    pose proof (shz0_app psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W) + 4096) (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (SPF - 4096 - (SP0 - W) + 4096 + (SP0 - SPF)) with W in A123 by lia. exact A123.
  Qed.
End StrShz.

(** ---- the tail of dsl_ser_str: dsl_ser_u32(S, the clamped length), the frame's release, the tail call of
     dsl_ser_bytes(S, p, len) (written by hand) ---- *)

Section StrTailA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** dsl_ser_str + 0x40 -> ret (through dsl_ser_bytes' own return): the clamped length C in a0, the length n in s2,
      the string p in s1, S in s0, the caller's s2 / s1 / s0 / ra in the frame at sp - 32. The string lies below the
      stack's floor; its bytes are ones the call of dsl_ser_u32 leaves alone (A_serKeptA.ser_keptA: an image string, or
      a string inside a live block of LB); its shadow is given at every memory that call can leave (an image
      string's by its place, a heap string's by AI_block at the new heap) *)
  Lemma str_tailA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) st
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (S QS p n C sp lo W : Z) (s : list Z) (str : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB ->
    sp <= S -> sp mod 32 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + W <= sp -> 8352 <= W -> (sp - W) mod 32 = 0 -> sp <= 2^47 ->
    0 <= C <= 4294967294 -> Z.of_nat (length str) = n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m QS (repeat (Z_to_bv 8 0) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m S s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    0 < p -> p + n <= lo ->
    (forall x, p <= x < p + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keptA LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) x) ->
    (0 < n -> forall m' : word -> option byte, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' ->
       AHEAPa L RNG st LB m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' p n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p str ->
    (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG p n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz p n))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG QS 3 ->
    (forall (m' : word -> option byte) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
       AHEAPa L RNG st LB m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp W ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' QS (repeat (Z_to_bv 8 0) 3) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m' S ((s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (bv_swrap 32 C)) ++ map bv_unsigned str) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 x8 x9 z10 z11 z12 z13 z14 z15 z16 z17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
                            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 32)) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 S) (Z_to_bv 64 p)
                              (Z_to_bv 64 C) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 n) x19 x20 x21 x22 x23 x24 x25 x26 x27
                              y28 y29 y30 y31)
                         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serStrA.A_STR_CLAMP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until y31.
    intros S8 SH S47 EQS SPS SP32 LOI LOA LOW W0 W32 SPH CR LEN ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF SZS SC FR
           P0 PLO KP KS PB STRR RSTK RIMG RFK RS RQS K.
    unfold A_serStrA.A_STR_CLAMP in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m HA)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKRu.
    subst QS. change (Z.shiftr S 3 + SHB) with (shadow_of S) in *.
    assert (QSV : shadow_of S = S / 8 + SHB) by apply A_minvA.shadow_of_div.
    (* the stack's zero shadow under the frame, for the callee *)
    assert (SZc : stk_shz0 psegs m (sp - 32) (W - 32)).
    { unfold stk_shz0 in *. replace (sp - 32 - (W - 32)) with (sp - W) by lia.
      apply (shz0_sub psegs m (sp - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    (* sext.w a1,a0 ; mv a0,s0 ; jal dsl_ser_u32 *)
    zstep. replace (C + 0) with C by lia. zstep. zstep.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S (shadow_of S) (bv_swrap 32 C) (sp - 32) lo (W - 32) s m);
      try eassumption; try reflexivity; try lia.
    intros m3 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
           MU3 WM3 FK3 MI3 ST3 SHB3 UAR3 UG3 HA3 SZ3 SZS3 SC3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* what lies outside the callee's window: the frame, the string, the top of the stack's shadow *)
    assert (OUTF : forall x, sp - 32 <= x < sp -> outside (vnv_entW L lo (sp - 32) ++ [(S, S + 20)]) x).
    { intros x Hx. unfold vnv_entW. cbn [app outside]. rewrite !A_minvA.shadow_of_div. unfold SHB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* the callee's window is inside the window the string's premises speak of (the caller's sp) *)
    assert (MU3s : munch (vnv_entW L lo sp ++ [(S, S + 20)]) m m3).
    { eapply munch_weaken; [| exact MU3].
      (*                    speed, proof only: as MU05 below (2.3 s u as one lia over the whole context) *)
      unfold sub_fp; intros x O; apply vnv_outside_app in O; destruct O as [O1 O2];
        unfold vnv_entW in *; cbn [app outside] in *;
        destruct O1 as (OWa & OWb & OWc & OWd & _); destruct O2 as (OWs & _);
        repeat split; try exact I;
        first [ exact OWc | exact OWd | exact OWs | clear - OWa LOW W0; lia
              | (assert (SHM : shadow_of (sp - 32) <= shadow_of sp)
                   by (clear; rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia);
                 clear - OWb SHM; lia)
              | (rewrite !A_minvA.shadow_of_div in *; unfold SHB in *; Z.div_mod_to_equations; lia) ]. }
    assert (FR3 : rw_cells psegs m3 (sp - 32) [C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_munch; [exact FR| exact MU3|]. intros x Hx. apply OUTF.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
    assert (PB3 : bytes_at psegs m3 p str).
    { eapply A_serKeptA.ser_kept_bytes; [exact PB| exact MU3s| exact FK3|].
      intros j Hj. apply KP. lia. }
    (* mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; ld ra,24 ; ld s0,16 ; ld s1,8 ; ld s2,0 ; add sp,sp,32 ; j dsl_ser_bytes *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR3 ST3 sp.
    zstep. replace (sp - 32 + 32) with sp by lia. zstep.
    (* the context's cells, over an abstract accepted prefix *)
    unfold A_serU32A.scellsA in SC3.
    remember (firstn (Z.to_nat 4194304) (s ++ DslState.ser_u32 (bv_swrap 32 C))) as acc3 eqn:EACC.
    remember (if zlength (s ++ DslState.ser_u32 (bv_swrap 32 C)) <=? 4194304 then 0 else 1) as tr3 eqn:ETR.
    assert (ACL3 : 0 <= zlength acc3 <= 4194304) by (unfold zlength; subst acc3; rewrite length_firstn; lia).
    assert (RST3 : rng RNG lo (sp - lo))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
    assert (STR3 : 0 < n -> 0 < p /\ p + n <= 2^47 /\ shz psegs m3 p n).
    { intros NP. split; [exact P0|]. split; [lia|]. exact (KS NP m3 MU3s HA3). }
    eapply evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesFW.dsl_ser_bytes_specA RNG sp S p n acc3 tr3 str lo);
        try first [ eassumption | lia | exact RIMG ]. }
    intros ms' POST.
    destruct POST as (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m5
                      & EMS & MU5 & WM5 & MI5 & SC5 & PB5 & ST5 & SHB5 & SZS5 & SZP5).
    subst ms'.
    (* ---- the post ---- *)
    assert (WAX : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 x) = x) by (intros x Hx; apply wa_unsigned; lia).
    assert (MU05 : munch (vnv_entW L lo sp ++ [(S, S + 20)]) m m5).
    { (*                    speed, proof only: each range from the conjunct of the caller's window that holds it
         (3.1 s u as one lia over every range and the whole context); the 11-15 form last *)
      eapply munch_trans; [eapply munch_weaken; [| exact MU3]| eapply munch_weaken; [| exact MU5]];
        unfold sub_fp; intros x O; apply vnv_outside_app in O; destruct O as [O1 O2];
        unfold vnv_entW in *; cbn [app outside] in *;
        destruct O1 as (OWa & OWb & OWc & OWd & _); destruct O2 as (OWs & _);
        repeat split; try exact I;
        first [ exact OWc | exact OWd | exact OWs | clear - OWa LOW W0; lia
              | (assert (SHM : shadow_of (sp - 32) <= shadow_of sp)
                   by (clear; rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia);
                 clear - OWb SHM; lia)
              | (rewrite !A_minvA.shadow_of_div in *; unfold SHB in *; Z.div_mod_to_equations; lia) ]. }
    assert (WM05 : wmono psegs m m5) by (eapply wmono_trans; [exact WM3| exact WM5]).
    assert (FK05 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m5).
    { intros a Ha HB.
      assert (KO : outside [(S, S + 20); (sp - 16, sp)] a).
      { destruct HB as [(b & Hb & Hin)|(a' & (cls & A' & n' & Hb & Hin) & ->)].
        - pose proof (LK b Hb) as AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
          cbn [outside]. repeat split; try exact I; lia.
        - pose proof (LK _ Hb) as AB.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
          cbn [outside]. rewrite A_minvA.shadow_of_div. unfold SHB. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      rewrite (MU5 (Z_to_bv 64 a)) by (rewrite WAX by exact Ha; exact KO).
      exact (FK3 a Ha HB). }
    assert (IMG5 : forall x, 0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> outside [(S, S + 20); (sp - 16, sp)] x).
    { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    assert (UAR5 : uar_on psegs m5).
    { unfold uar_on, A_UAR in UAR3 |- *. eapply rw_cells_munch; [exact UAR3| exact MU5|].
      intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply IMG5. lia. }
    assert (UG5 : rw_cells psegs m5 RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)]).
    { unfold RtCellsA.A_UARGOT in UG3 |- *. eapply rw_cells_munch; [exact UG3| exact MU5|].
      intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply IMG5. lia. }
    assert (HA5 : AHEAPa L RNG st LB m5).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m3 m5 _ HA3 MU5 WM5 _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left. left. split; lia.
      - left. left. split; lia. }
    (* the stack's zero shadow: the callee's part, and the frame's own 32 bytes carried from the entry *)
    assert (SZ5 : stk_shz0 psegs m5 sp W).
    { unfold stk_shz0 in *.
      assert (TOP : shz0 psegs m (sp - 32) 32) by (apply (shz0_sub psegs m (sp - W) W); [lia|lia|lia|lia|lia|exact SZ]).
      assert (TOP3 : shz0 psegs m3 (sp - 32) 32).
      { eapply (A_serU32AW.u32_shz0_munch _ m m3); [exact TOP| exact MU3|].
        intros x Hx. rewrite A_minvA.nshz_val in Hx by lia. rewrite A_minvA.shadow_of_div in Hx.
        unfold vnv_entW. cbn [app outside]. rewrite !A_minvA.shadow_of_div. unfold SHB in *.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      replace (sp - 32 - (W - 32)) with (sp - W) in SZ3 by lia.
      replace (sp - 32) with (sp - W + (W - 32)) in TOP3 by lia.
      pose proof (shz0_app psegs m3 (sp - W) (W - 32) 32 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) SZ3 TOP3) as SZW3.
      replace (W - 32 + 32) with W in SZW3 by lia.
      eapply (A_serU32AW.u32_shz0_munch _ m3 m5); [exact SZW3| exact MU5|].
      intros x Hx. rewrite A_minvA.nshz_val in Hx by lia. rewrite A_minvA.shadow_of_div in Hx.
      cbn [outside]. unfold SHB in *. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    eapply K; [exact MU05| exact WM05| exact FK05| exact MI5| exact ST5| exact SHB5| exact UAR5| exact UG5| exact HA5
              | exact SZ5| exact SZS5|].
    unfold A_serU32A.scellsA. subst acc3 tr3.
    destruct (Z.eq_dec n 0) as [N0|NN].
    - (* the empty string: the cells are as dsl_ser_u32 left them *)
      destruct str; [| cbn [length] in LEN; lia]. cbn [map]. rewrite app_nil_r.
      destruct SC5 as [(R & CC)|(j & Hj & _)]; [| lia].
      cbn [map] in CC. rewrite app_nil_r in CC. rewrite N0, Z.add_0_r in CC. exact CC.
    - exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) m5 S (s ++ DslState.ser_u32 (bv_swrap 32 C))
               (map bv_unsigned str) n (Z2Nat.id 4194304 ltac:(lia)) ltac:(rewrite length_map; exact LEN) ltac:(lia) SC5).
  Qed.
End StrTailA.

(** ---- the contract of dsl_ser_str on the both image ---- *)

Section SerStrA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** dsl_ser_str(S, p) from its entry at sp (32-aligned, below the context S) to its return. A string (p <> 0) lies
      below the stack's floor, in LowMem or HighMem (the template's premises), and in the image or inside ONE live
      heap block of the callers' list (A_serKeptA.ser_inblkA; NEW: dsl_ser_u32 takes a fake frame, so the string's
      bytes are kept by fk_keep and its shadow comes from AI_block at the new heap; EDITION e3, row 11 r3: the block
      holds the string and its NUL, len + 1 bytes: a heap block is exact-size, so strlen's slack lies after it, and
      only strlen's premises name the slack's bytes); its facts for strlen are
      strlen's premises at the frame's memory (A_serStrA.strlen_okA). The call writes its frame, the interceptor's
      stack window and that window's shadow (back to zero), dsl_ser_u32's and dsl_ser_bytes' windows, and S *)
  Lemma ser_strA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) st
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (S QS p sp lo W : Z) (s : list Z) (str slack : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB ->
    sp <= S -> sp mod 32 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + W <= sp -> 8352 <= W -> (sp - W) mod 32 = 0 -> sp <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m QS (repeat (Z_to_bv 8 0) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m S s -> 0 <= p < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG QS 3 ->
    (p <> 0 -> p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= p)
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_inblkA LB p (Z.of_nat (length str) + 1)
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p (str ++ [Z_to_bv 8 0])) ->
    (p <> 0 -> forall m' : word -> option byte, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 32, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 32) -> AHEAPa L RNG st LB m' -> exists sl : list byte, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serStrA.strlen_okA RNG m' (sp - 32) p str sl) ->
    (forall (m' : word -> option byte) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
       AHEAPa L RNG st LB m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp W ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' QS (repeat (Z_to_bv 8 0) 3) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m' S (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 x8 x9 z10 z11 z12 z13 z14 z15 z16 z17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
                            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 S) (Z_to_bv 64 p)
                              x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serStrA.A_DSL_SER_STR) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31.
    intros S8 SH S47 EQS SPS SP32 LOI LOA LOW W0 W32 SPH ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF SZS SC P64
           RSTK RIMG RFK RS RQS STRL SOK K.
    unfold A_serStrA.A_DSL_SER_STR in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m HA)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKRu.
    subst QS. change (Z.shiftr S 3 + SHB) with (shadow_of S) in *.
    assert (QSV : shadow_of S = S / 8 + SHB) by apply A_minvA.shadow_of_div.
    assert (WAX : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 x) = x) by (intros x Hx; apply wa_unsigned; lia).
    (* the facts about the entry's memory are kept as they are (no step touches them); each is carried by hand *)
    change (id (rw_cells psegs m RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)])) in UGOT.
    assert (SZSh : id (bytes_at psegs m (shadow_of S) (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    (* the frame: s2 at +0, s1 at +8, s0 at +16, ra at +24 *)
    destruct (stk_carve psegs m lo sp 32 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 32) with 32 in ST1, FRj.
    pose proof (rw_cells_split_CB psegs m (sp - 32) [] 32 junk [] [8%nat; 8%nat; 8%nat; 8%nat] FRj eq_refl) as FR4.
    cbn [app mk_CB_cells] in FR4. clear FRj.
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,-32 ; sd ra,24 ; sd s0,16 ; sd s1,8 ; sd s2,0 ; mv s0,a0 ; beqz a1 *)
    zstep. replace (sp + -32) with (sp - 32) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold id in UGOT, SZSh.
    (* what the frame's four stores leave alone *)
    assert (OUT0 : forall x, (x < sp - 32 \/ sp <= x) -> outside [(sp - 32, sp)] x)
      by (intros x Hx; cbn [outside]; split; [lia| exact I]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => rename mc into mfr end.
    assert (SC0 : A_serU32A.scellsA mfr S s).
    { unfold A_serU32A.scellsA in *. eapply rw_cells_munch; [exact SC| exact MU|]. intros x Hx. apply OUT0.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
    assert (SZS0 : bytes_at psegs mfr (shadow_of S) (repeat (Z_to_bv 8 0) 3)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZSh| exact MU|].
      intros j Hj. rewrite repeat_length in Hj. apply OUT0. rewrite QSV. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SHB1 : shbase_ok psegs mfr).
    { destruct SHB0 as [GOT0 SHV0]. unfold A_SHGOT, A_SHVAR in GOT0, SHV0.
      split; unfold A_SHGOT, A_SHVAR; (eapply rw_cells_munch; [eassumption| exact MU|]);
        intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; apply OUT0; lia. }
    assert (UAR1 : uar_on psegs mfr).
    { unfold uar_on, A_UAR in UAR0 |- *. eapply rw_cells_munch; [exact UAR0| exact MU|].
      intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply OUT0. lia. }
    assert (UG1 : rw_cells psegs mfr RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)]).
    { unfold RtCellsA.A_UARGOT in UGOT |- *. eapply rw_cells_munch; [exact UGOT| exact MU|].
      intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply OUT0. lia. }
    assert (HA0 : AHEAPa L RNG st LB mfr).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m mfr [(sp - 32, sp)] HA MU WM _).
      constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (SZ0 : stk_shz0 psegs mfr sp W).
    { unfold stk_shz0 in *. eapply (A_serU32AW.u32_shz0_munch _ m mfr); [exact SZ| exact MU|].
      intros x Hx. rewrite A_minvA.nshz_val in Hx by lia. rewrite A_minvA.shadow_of_div in Hx.
      apply OUT0. unfold SHB in *. Z.div_mod_to_equations. lia. }
    assert (FK0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m mfr).
    { intros a Ha HB. apply MU. rewrite WAX by exact Ha. apply OUT0.
      destruct HB as [(b & Hb & Hin)|(a' & (cls & A' & n' & Hb & Hin) & ->)].
      - pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB. lia.
      - pose proof (LK _ Hb) as AB.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
        rewrite A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SUB0 : forall x, outside (vnv_entW L lo sp ++ [(S, S + 20)]) x -> outside [(sp - 32, sp)] x).
    { intros x O. apply vnv_outside_app in O. destruct O as [O1 _]. unfold vnv_entW in O1. cbn [outside] in O1 |- *.
      split; [| exact I]. destruct O1 as (O1 & _). lia. }
    destruct (Z.eq_dec p 0) as [P0|PN].
    - (* NULL: li a1,-1 ; mv a0,s0 ; ld ra ; ld s0 ; ld s1 ; ld s2 ; add sp,sp,32 ; j dsl_ser_u32 (the tail call) *)
      subst p. brF_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with F4 : rw_cells psegs _ (sp - 32) _ |- _ => release_frame F4 ST1 sp end.
      zstep. replace (sp - 32 + 32) with sp by lia. zstep.
      eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S (shadow_of S) (-1) sp lo W s mfr);
        try eassumption; try reflexivity; try lia.
      intros m3 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
             MU3 WM3 FK3 MI3 ST3 SHB3 UAR3 UG3 HA3 SZ3 SZS3 SC3.
      eapply K; [| eapply wmono_trans; [exact WM| exact WM3]| | exact MI3| exact ST3| exact SHB3| exact UAR3| exact UG3
                | exact HA3| exact SZ3| exact SZS3|].
      + eapply munch_trans; [eapply munch_weaken; [exact SUB0| exact MU]| exact MU3].
      + intros a Ha HB. rewrite (FK3 a Ha HB). exact (FK0 a Ha HB).
      + replace (DslState.ser_str (if 0 =? 0 then None else Some (map bv_unsigned str))) with (DslState.ser_u32 (-1));
          [exact SC3| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serstr.ser_u32_mod; reflexivity].
    - brF_f Br. clear Br.
      destruct (STRL PN) as (PLO & PLH & PBK & PB0).
      (* the string's bytes are ones a call leaves alone: an image string is outside every window, a heap string
         is inside a live block *)
      assert (KP : forall x, p <= x < p + Z.of_nat (length str) ->
                A_serKeptA.ser_keptA LB (vnv_entW L lo sp ++ [(S, S + 20)]) x).
      { intros x Hx.
        apply (A_serKeptA.ser_inblk_keptA L LB S lo sp p (Z.of_nat (length str) + 1) x);
          try assumption; lia. }
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serstr.ser_str_some p str _ eq_refl PN) in K.
      (* mv s1,a1 ; mv a0,a1 ; jal strlen *)
      zstep. zstep. zstep.
      (* strlen's premises at the frame's memory *)
      destruct (SOK PN mfr MU WM MI ST1 HA0) as (sl & SK).
      pose proof SK as (RD & NN & SL & S0 & SHh & SHZ & AW & RTC & RRS & MIk & HL0 & SP47' & SZk & MAP & SEP & FIMG
                        & FSTK & FSTR & FWIN).
      eapply evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.strlen_run6aF_ok RNG); rewrite ?unsigned_lit by lia;
          try eassumption; try reflexivity. }
      cbv beta. intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & AG & SZ' & WV & MI2).
      rewrite unsigned_lit in AG, SZ' by lia.
      rewrite (ret_pc_even (addr! (AddrAU.f_dsl_ser_str + 0x28))) by (cbn; lia).
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)
        with (seg_rom psegs).
      (* the interceptor wrote only its stack window below the frame and that window's shadow *)
      pose proof (A_zallocA.agree_out_munch _ mfr m2 AG) as MUs.
      assert (WMs : wmono psegs mfr m2) by (apply (ShadowKitA.wmono_grow psegs); exact WV).
      unfold StackA.stk_out, A_zallocA.fr_ivs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MUs.
      assert (NW : Z.of_nat (nshz (sp - 32 - 4096) 4096) = 512).
      { rewrite A_serBytesA.nshz_valB by lia. Z.div_mod_to_equations. lia. }
      rewrite NW in MUs.
      (* one window for the frame's stores and the interceptor's: the stack from sp - 4128 and its shadow *)
      assert (MUc : munch [(sp - 4128, sp); (shadow_of (sp - 4128), shadow_of (sp - 4128) + 512)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MUs]];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; rewrite ?A_minvA.shadow_of_div in *;
          unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (WMc : wmono psegs m m2) by (eapply wmono_trans; [exact WM| exact WMs]).
      assert (OUTc : forall x, (x < sp - 4128 \/ sp <= x) -> (x < (sp - 4128) / 8 + 2147450880 \/ (sp - 4128) / 8 + 2147451392 <= x) ->
                outside [(sp - 4128, sp); (shadow_of (sp - 4128), shadow_of (sp - 4128) + 512)] x).
      { intros x H1 H2. cbn [outside]. rewrite !A_minvA.shadow_of_div. unfold SHB. repeat split; try exact I; lia. }
      assert (SC2 : A_serU32A.scellsA m2 S s).
      { unfold A_serU32A.scellsA in *. eapply rw_cells_munch; [exact SC| exact MUc|]. intros x Hx.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply OUTc; Z.div_mod_to_equations; lia. }
      assert (SZS2 : bytes_at psegs m2 (shadow_of S) (repeat (Z_to_bv 8 0) 3)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZSh| exact MUc|].
        intros j Hj. rewrite repeat_length in Hj. apply OUTc; rewrite QSV; unfold SHB; Z.div_mod_to_equations; lia. }
      assert (IMGc : forall x, 0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi ->
                outside [(sp - 4128, sp); (shadow_of (sp - 4128), shadow_of (sp - 4128) + 512)] x).
      { intros x Hx. apply OUTc; Z.div_mod_to_equations; lia. }
      assert (SHB2 : shbase_ok psegs m2).
      { destruct SHB0 as [GOT0 SHV0]. unfold A_SHGOT, A_SHVAR in GOT0, SHV0.
        split; unfold A_SHGOT, A_SHVAR; (eapply rw_cells_munch; [eassumption| exact MUc|]);
          intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; apply IMGc; lia. }
      assert (UAR2 : uar_on psegs m2).
      { unfold uar_on, A_UAR in UAR0 |- *. eapply rw_cells_munch; [exact UAR0| exact MUc|].
        intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply IMGc. lia. }
      assert (UG2 : rw_cells psegs m2 RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)]).
      { unfold RtCellsA.A_UARGOT in UGOT |- *. eapply rw_cells_munch; [exact UGOT| exact MUc|].
        intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply IMGc. lia. }
      assert (HA2 : AHEAPa L RNG st LB m2).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m2 _ HA MUc WMc _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
        - left. left. split; lia.
        - right. right. left.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite A_minvA.shadow_of_div. unfold SHB.
          split; Z.div_mod_to_equations; lia. }
      assert (SZ2 : stk_shz0 psegs m2 sp W).
      { eapply (str_shz0_back L m mfr m2 lo sp (sp - 32) W); try eassumption; try lia;
          try (replace (sp + -32) with (sp - 32) by lia; exact MU);
          try (change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ'; exact SZ').
        intros x NI. apply AG. intro H. apply NI.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in H |- *.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
        (*                    speed, proof only: tauto over H alone (9.9 s u over the whole context); the 11-15 form last *)
        first [ (clear - H; tauto) | tauto ]. }
      assert (FK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m2).
      { intros a Ha HB. apply MUc. rewrite WAX by exact Ha.
        destruct HB as [(b & Hb & Hin)|(a' & (cls & A' & n' & Hb & Hin) & ->)].
        - pose proof (LK b Hb) as AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
          apply OUTc; Z.div_mod_to_equations; lia.
        - pose proof (LK _ Hb) as AB.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
          apply OUTc; rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia. }
      (* the frame's cells and the stack under it, after the interceptor *)
      lazymatch goal with F4 : rw_cells psegs mfr (sp - 32) ?cs |- _ =>
        assert (FR2 : rw_cells psegs m2 (sp - 32) cs);
        [ eapply rw_cells_transport; [exact F4| exact MUs| exact WMs|];
          cbn [cells_size csize Nat.add disjoint_from]; rewrite !A_minvA.shadow_of_div; unfold SHB in *;
          repeat split; try exact I; Z.div_mod_to_equations; lia |]
      end.
      assert (ST2 : stk psegs m2 lo (sp - 32))
        by (eapply stk_wmonoS; [exact ST1| lia| exact WMs]).
      (* the interceptor's window is inside this call's window; a kept address is outside the interceptor's *)
      assert (SUBc : forall x, outside (vnv_entW L lo sp ++ [(S, S + 20)]) x ->
                outside [(sp - 4128, sp); (shadow_of (sp - 4128), shadow_of (sp - 4128) + 512)] x).
      { intros x O. apply vnv_outside_app in O. destruct O as [O1 _]. unfold vnv_entW in O1. cbn [outside] in O1 |- *.
        (*                    speed, proof only: the two ranges from the window's stack / shadow conjuncts (2.3 s u as one
           lia over the whole context); the 11-15 form last *)
        destruct O1 as (OWa & OWb & _).
        assert (SHM : shadow_of lo <= shadow_of (sp - 4128) /\ shadow_of (sp - 4128) + 512 <= shadow_of sp)
          by (clear - LOW W0; rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia).
        repeat split; try exact I;
        first [ clear - OWa LOW W0; lia | clear - OWb SHM; lia
              | (rewrite !A_minvA.shadow_of_div in *; unfold SHB in *; Z.div_mod_to_equations; lia) ]. }
      assert (MUs2 : munch [(sp - 4128, sp); (shadow_of (sp - 4128), shadow_of (sp - 4128) + 512)] mfr m2).
      { eapply munch_weaken; [| exact MUs].
        unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; rewrite ?A_minvA.shadow_of_div in *;
          unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (KOUT : forall x, A_serKeptA.ser_keptA LB (vnv_entW L lo sp ++ [(S, S + 20)]) x ->
                outside [(sp - 4128, sp); (shadow_of (sp - 4128), shadow_of (sp - 4128) + 512)] x).
      { intros x [O|[(b & Hb & Hin)|(a' & (cls & A' & n' & Hb & Hin) & ->)]].
        - exact (SUBc x O).
        - pose proof (LK b Hb) as AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
          apply OUTc; Z.div_mod_to_equations; lia.
        - pose proof (LK _ Hb) as AB.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
          apply OUTc; rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia. }
      (* the string after the interceptor: its bytes, its shadow, its footprint *)
      assert (PB2 : bytes_at psegs m2 p str).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch;
          [exact (proj1 (proj1 (bytes_at_app psegs m p str _) PB0))| exact MUc|].
        intros j Hj. apply KOUT. apply KP. lia. }
      set (Ln := Z.of_nat (length str)) in *.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SHZ.
      assert (STRF : 0 < Ln -> shz psegs m2 p Ln /\ rng RNG p Ln /\ rng RNG (shadow_of p) (Z.of_nat (nshz p Ln))).
      { intros NP.
        pose proof (shz_subS mfr p (Ln + 1) p Ln SHZ ltac:(lia) ltac:(lia)
                      ltac:(lia) ltac:(lia)) as SHZs.
        split; [| split].
        - (* the string's shadow after the interceptor: the image's place, or AI_block at the heap of m2 *)
          apply (A_serKeptA.ser_inblk_shzA AI L RNG st LB LB S lo sp p Ln mfr m2); try assumption; try lia.
          + apply (A_serKeptA.ser_inblk_subA LB p (Ln + 1) p Ln PBK); lia.
          + eapply munch_weaken; [| exact MUs2]. exact SUBc.
          + intros b Hb. exact Hb.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTR| lia| lia].
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in FWIN.
          unfold shadow_of.
          (*                    speed, proof only: the side conditions over the string's bounds alone (2.1 s u over the
             whole context); the 11-15 form last *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FWIN| |];
            unfold nshz, SHB; rewrite !Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
            rewrite ?Z2Nat.id by (first [ (clear - NP S0; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]);
            first [ (clear - NP S0 SHh; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]. }
      (* the tail's premises on the string: its shadow at every memory the call of dsl_ser_u32 can leave, its footprint *)
      assert (KS2 : 0 < Ln -> forall m' : word -> option byte, munch (vnv_entW L lo sp ++ [(S, S + 20)]) m2 m' ->
                AHEAPa L RNG st LB m' -> shz psegs m' p Ln).
      { intros NP m' MU' HA'. destruct (STRF NP) as (SZ2p & _ & _).
        apply (A_serKeptA.ser_inblk_shzA AI L RNG st LB LB S lo sp p Ln m2 m'); try assumption; try lia.
        - apply (A_serKeptA.ser_inblk_subA LB p (Ln + 1) p Ln PBK); lia.
        - intros b Hb. exact Hb. }
      assert (STRR2 : 0 < Ln -> rng RNG p Ln /\ rng RNG (shadow_of p) (Z.of_nat (nshz p Ln))).
      { intros NP. destruct (STRF NP) as (_ & R1 & R2). split; [exact R1| exact R2]. }
      (* the composition of the tail's facts with what went before *)
      assert (KT : forall C, 0 <= C <= 4294967294 -> C = (if 4294967294 <? Ln then 4294967294 else Ln) ->
                forall (m' : word -> option byte) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
                  munch (vnv_entW L lo sp ++ [(S, S + 20)]) m2 m' -> wmono psegs m2 m' ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m2 m' ->
                  mem_inv psegs m' -> stk psegs m' lo sp -> shbase_ok psegs m' -> uar_on psegs m' ->
                  rw_cells psegs m' RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
                  AHEAPa L RNG st LB m' -> stk_shz0 psegs m' sp W ->
                  bytes_at psegs m' (shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
                  A_serU32A.scellsA m' S ((s ++ DslState.ser_u32 (bv_swrap 32 C)) ++ map bv_unsigned str) ->
                  evtF psegs RNG Q (MS (mkR z1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) z5 z6 z7 x8 x9 z10 z11 z12 z13 z14 z15
                                            z16 z17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
                                       F (ret_pc x1) fc None m' (seg_rom psegs))).
      { intros C CR CE m5 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
               MU5 WM5 FK5 MI5 ST5 SHB5 UAR5 UG5 HA5 SZ5 SZS5 SC5.
        eapply K; [| eapply wmono_trans; [exact WMc| exact WM5]| | exact MI5| exact ST5| exact SHB5| exact UAR5| exact UG5
                  | exact HA5| exact SZ5| exact SZS5|].
        - eapply munch_trans; [eapply munch_weaken; [exact SUBc| exact MUc]| exact MU5].
        - intros a Ha HB. rewrite (FK5 a Ha HB). exact (FK2 a Ha HB).
        - rewrite app_assoc. rewrite <- CE. exact SC5. }
      (* li a1,1 ; sll a1,a1,32 ; add a1,a1,-2 ; mv s2,a0 ; bltu a0,a1 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z_lt_dec Ln 4294967294) as [LT|GE].
      + (* the length is below the clamp 0xFFFFFFFE: taken, to the join *)
        brF_t Br. clear Br.
        eapply (str_tailA AI HSM0 FREL FFLAG Q RNG L st LB S (shadow_of S) p Ln Ln sp lo W s str m2);
          try eassumption; try reflexivity; try lia.
        apply KT; [lia|].
        replace (4294967294 <? Ln) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      + (* the clamp: mv a0,a1 *)
        brF_f Br. clear Br. zstep.
        eapply (str_tailA AI HSM0 FREL FFLAG Q RNG L st LB S (shadow_of S) p Ln 4294967294 sp lo W s str m2);
          try eassumption; try reflexivity; try lia.
        apply KT; [lia|].
        destruct (Z.ltb_spec 4294967294 Ln); [reflexivity| lia].
  Qed.
End SerStrA.
