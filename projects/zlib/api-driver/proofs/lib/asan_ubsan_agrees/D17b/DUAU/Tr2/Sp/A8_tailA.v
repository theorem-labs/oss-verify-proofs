(*                      (                      ;                   ): code-free cut; supersedes            's GONE
   A8_tailA (11-15's A8_tailA walked inside the out-of-line dsl_step; this cut walks no code). The r2 ASan+UBSan library
   module                            , the AU twin of               's ASan                            (md5
                                   , replay 0) by            's               (         ): module paths D17b.DUA.Tr2 ->
   D17b.DUAU.Tr2, AddrA -> AddrAU. Every name and statement kept, except (paths / names only):
   - ACI_BUFH / ACI_RSEG in the AU canonical spelling of the placed AU siblings (A_refileA, A_pendGLA): the bound
     `addr! (AddrAU.d_stdin__buf + 0x20)` and the range [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (REVIEW-RSEG);
   - arg_iA / arg_uA name the AU note site's arg_staticA (Sites.note_siteA_r2, the same definition word for word as
     the ASan Sp/A_nsiteS.arg_staticA; AU has no Sp/A_nsiteS);
   - arg_iA's proof cites mod64_mod32CT from the AU A_libfullA (restated there from the ASan A_copyTA, which has no AU
     twin); the Require of A_nsiteS / A_copyTA is dropped.
   ONE STATEMENT CHANGED (   , APPROVED by                   ; VOCAB-driven (frame way B), weaker premise): [a8A_callpreA]'s premise `sp <= ac_sp F - 32` (the ASan r3 contract:
   there the footprint's stack piece ends 32 below the frame's top) is `sp <= ac_sp F` again: on the AU every arm runs at
   s1 = sp (ArmStmtA ac_s1 F = ac_sp F) and calls at sp = ac_s1 F, and the AU fpA's stack piece reaches al_top (the
   AU deflateTune site proof's callpre5 has the same premise). A WEAKER premise: every ASan-form caller still fits.
   The proof is unchanged (the premise feeds `lia` and stk_split at sp <= ac_sp F only).
   THE ASAN TEXT's HEADER FOLLOWS (its AddrA names relabelled; its literals are the ASan image's history). *)
(*                                  (                      under                  ;                      /       , by
   agreement with          ): the r2 ASan library module D17b/DUA/Tr2/Sp/A8_tailA.v. Base:           's relabel e11
   D17b/DUA/Tr2/Sp/A8_tailA.v (md5                                 ; replay 0), the code-free cut below (it walks no code
   of dsl_step). Every name and statement kept (         's list: blk_ivlsA_forall, a8A_callpreA, call_frame_okA,
   call_heapA, arg_iA, arg_uA, refile_defA_zok; lr_frame_full / lr_vm_full re-exported from A_libfullA). No change to the
   base text: e11 already holds the r2 hand rows in ACI_BUFH ((AddrAU.d_stdin__buf + 0x20)) and ACI_RSEG
   ((AddrAU.seg1_lo + 0x1000));           's 2 rows for it are the arm stack size 131072. *)
(* r3 = r2 46ef4b91 OVER THE CONTRACT SET r4 (ArmStmtA r4 8a1e23ed: the frame's top 32 bytes are the caller's):
   ONE STATEMENT CHANGED: [a8A_callpreA]'s premise `sp <= ac_sp F` is `sp <= ac_sp F - 32` (the footprint's stack
   piece ends 32 below the frame's top). CALLERS OWE: that premise (at sp = ac_s1 F: one `lia` from the frame's
   equation). Nothing else changed.
   r2 = r1          + [refile_defA_zok] (see below). (      ,                 ,           ; G2, the ASan ORIGINAL
   image; MINE by             's board        and        (3b) of           ). UNREAD.
   Orig/DUA/Sp/A8_tailA.v: THE CODE-FREE NAMES OF THE PATCHED DUA/Sp/A8_tailA.v (        ) THAT ARM TOPS CITE, under
   the patched text's path so that the importers' Require lines stay.
   - IT BEGINS WITH `Require Export` OF       's Orig/DUA/Sp/A_libfullA.v (r0 f0654f12): the eight general names
     (mfA_tputA, mfA_hputA, mf_of_mfA8, mfA_of_mf8, tfp_full, lr_frame_full, lr_vm_full, lr_arena_full) are THERE and
     are stated here NOT AT ALL (eight abbreviations keep the importers' qualified names resolving).
   - VERBATIM RANGES of the patched text (made by                               every byte kept but the module paths
     that have an Orig twin, which gain the `Orig.` segment): l.456-534 ([blk_ivlsA_forall], [a8A_callpreA]),
     l.557-617 ([outside_appA], [call_frame_okA], [call_heapA]), l.833-836 ([arg_iA], [arg_uA]); AND, NEW IN r2,
     l.285-411 ([refile_defA_zok]: a K_DEF slot re-filed after a whole library call, the new entry's table facts as
     a premise), with ONE line changed: the patched tactic `fprf` is written out (fpk_refl).
   - NEW IN r2, NOT VERBATIM: eleven Section hypotheses that [refile_defA_zok] reads (GS_FRAME, ACI_FILE, ACI_BUF,
     ACI_DSLC, ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_SSP, ACI_BUFH, ACI_RSEG), in the patched Section's
     words BUT WITH THE ORIGINAL IMAGE's LITERALS in the last three ([a1115]; [a1115] .. [a1115]; [a1115] ..
     [a1115]: the literals of Orig/DUA/Sp/A_pendGLA.v, whose close the lemma cites). They stand AFTER the seven r1
     lemmas, so no r1 statement gains an argument.
   - NO r1 STATEMENT CHANGED.
   WHAT IS DEAD IN THE ORIGINAL: the patched tail itself (a8A_tailA, a8A_atZA: they walk dsl_step's frame and exit),
   [nvfA] (dsl_step's fake frame). Arm 8's tail on the original is a text of its own. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Export A_libfullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileS A_refileA A_ksiteA ArmKit25A ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.   (* AU: arg_staticA's home (ASan: Sp/A_nsiteS) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* r1: THE EIGHT GENERAL NAMES LIVE IN       's A_libfullA AND ARE NOT STATED HERE. These eight abbreviations only
   keep the importers' QUALIFIED names resolving (`A8_tailA.lr_frame_full` and the like: 19 Orig twins cite the first
   so): `Require Export` alone gives the short name and `A_libfullA.x`, not `A8_tailA.x` (found at the first build of
   my A4_hsetA: "The reference A8_tailA.lr_frame_full was not found") *)
Abbreviation mfA_tputA := A_libfullA.mfA_tputA.
Abbreviation mfA_hputA := A_libfullA.mfA_hputA.
Abbreviation mf_of_mfA8 := A_libfullA.mf_of_mfA8.
Abbreviation mfA_of_mf8 := A_libfullA.mfA_of_mf8.
Abbreviation tfp_full := A_libfullA.tfp_full.
Abbreviation lr_frame_full := A_libfullA.lr_frame_full.
Abbreviation lr_vm_full := A_libfullA.lr_vm_full.
Abbreviation lr_arena_full := A_libfullA.lr_arena_full.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

Section A8T.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

(* VERBATIM: the patched A8_tailA.v l.456-534 (module paths with an Orig twin gain `Orig.`) *)
  Lemma blk_ivlsA_forall : forall L ids (P : Z * Z -> Prop),
    (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
    Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
  Proof.
    intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
    induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
    apply Forall_app. split.
    - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
    - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
  Qed.

  (** a whole library call on a K_DEF slot from the arm's frame (ZdStmtA's form): the stream, the PRE, the stream apart
      from the free stack, the footprint; the call's stack [STK] inside the arm's zero-shadow window below sp *)
  Lemma a8A_callpreA : forall F RNG d s m c LA LBL errv HA (slot : N) z ds hn pv sp STK (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LIBX m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    16 <= STK -> ac_sp F - ARM_STACK_A + STK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    SD m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ds
    /\ ZdStmtA.zd_preA m (ac_lo F) (wz sp) ra fc STK
    /\ ZdStmtA.stk_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ds (ac_lo F) (wz sp)
    /\ ZdStmtA.zd_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp) STK.
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv sp STK ra fc AOK FP MO LX SLT NTH PWS S16 SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold LibRepA.slot_repA in SR. cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    destruct ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (LibRepA.def_blksA ds) -> LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP
               (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact SRD|].
    split.
    { unfold ZdStmtA.zd_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split; [exact (proj1 (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)))|].
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold ZdStmtA.stk_apartA, ZdStmtA.strm_ivlsA. rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    unfold ZdStmtA.zd_fpA. rewrite unsigned_lit by lia.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLO,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLEN; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
            rewrite !shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLO,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLEN, SHB; vm_compute; discriminate|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split.
    - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3).
  Qed.

(* VERBATIM: the patched A8_tailA.v l.557-617 (module paths with an Orig twin gain `Orig.`) *)
  Lemma outside_appA : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
  Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn [app outside] in *; [exact H2| split; [exact (proj1 H1)| exact (IH _ _ (proj2 H1) H2)]]. Qed.

  (** a whole call from the arm's frame wrote only inside [W] (the stream's footprint X) and the free stack below sp:
      every client address at sp outside X is kept (refile_defA's frame premise) *)
  Lemma call_frame_okA : forall F RNG s LA LBL m m' (X : Z -> Prop) (W : list (Z * Z)) sp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> sp <= ac_sp F ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W sp AOK HP MU WM FW SPS a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    split; [| intros Y; exact (WM _ Y)].
    apply MU. rewrite Mem.wa_unsigned by lia. apply outside_appA.
    - clear - FW NX. induction FW as [|[lo hi] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH].
    - cbn [outside]. split; [| exact I]. intros R.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr in HC.
      destruct HC as [H|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      + lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in *. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & X1).
        lia.
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X1|[(iv & Hiv & Hr)|(cls & FA & fn & Hin & Hr)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (X1 & _ & X2).
            cbn in X1, X2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
        rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold HIGHMEM_LO in *.
        clear - R A47 ALO AL. Z.div_mod_to_equations. lia.
  Qed.

  (** ... and the heap rides through it (AI_frame): the stream's blocks are library blocks, the stack is the client's *)
  Lemma call_heapA : forall F RNG s LA LBL m m' (W : list (Z * Z)) sp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv /\ snd iv <= ab3_addr b + ab3_size b) W ->
    ac_lo F <= sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m'.
  Proof.
    intros F RNG s LA LBL m m' W sp AOK HP MU WM FW SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
    apply Forall_app. split.
    - eapply Forall_impl; [| exact FW]. intros [lo hi] (b & Hb & B1 & B2). cbn [fst snd] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range. right; left.
      exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; right; exact Hb|].
      destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - constructor; [| constructor]. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range. left. left. unfold ARM_STACK_A in *. lia.
  Qed.

(* VERBATIM: the patched A8_tailA.v l.833-836 (module paths with an Orig twin gain `Orig.`) *)
  Lemma arg_iA : forall x i, -2^31 <= i < 2^31 -> x = i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA (wz x) (PA_i i).
  Proof. intros x i R ->. split; [exact R|]. rewrite unsigned_lit_wrap. apply A_libfullA.mod64_mod32CT. Qed.
  Lemma arg_uA : forall u, 0 <= u < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA (wz u) (PA_u u).
  Proof. intros u R. split; [exact R|]. rewrite unsigned_lit by lia. apply Z.mod_small. exact R. Qed.

  (* ---- r2: [refile_defA_zok] and the Section hypotheses it reads (the original image's literals) ---- *)
  (** the image ranges the close reads (Orig/DUA/Sp/A_pendGLA's words) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

(* VERBATIM: the patched A8_tailA.v l.285-411 (module paths with an Orig twin gain `Orig.`) *)
  (** refile_def with the gzhead moved (A_refileA.refile_defA's proof; in place of its premises
      [ds_gzhead ds' = ds_gzhead ds] and the DEF step, the new entry's table facts [zt_slot_okA]): deflateSetHeader
      sets the gzhead to the new header's id *)
  Lemma refile_defA_zok : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
         (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
         (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn hnL pv sp : Z),
      actx_siteA F -> MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA ->
      dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ A_refileS.strm_XA (LibRepA.bmapA (d_blocks d) LBL) pv ds a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      SD m' (LibRepA.bmapA (d_blocks d) LBL) HA pv z' ds' -> LibRepA.def_blksA ds' = LibRepA.def_blksA ds ->
      LibRepA.zt_slot_okA (d_t d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |} ->
      MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z' ds' hnL) ps0 LA0 LBL0)
               LibRepA.hpA AI glob_shzA F RNG (A_refileS.refile_dA d slot z' ds' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (A_refileS.refile_dA d slot z' ds' hn)
      /\ LIBX m' (A_refileS.refile_dA d slot z' ds' hnL) (pws c) LA LBL HA.
  Proof.
    intros F RNG d s m m' c LA LBL errv HA slot z z' ds ds' hn hnL pv sp AOK MO LX DI SLT NTH PWS SPL SPS ZP HP' AEF' MI'
           RT' ST' SR' EBLK ZOK.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTHi; reflexivity).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof (A_refileA.refile_agreeA SD SI ZtRepA.trepA ZtRepA.tfpA AI tfp_full ACI_DSLC F RNG s LA LBL sp m m' d
                  (pws c) HA (ac_L F) RNG (psa_m s) (LBa F LA LBL) i pv z ds
                  AOK HP SPL ZP HP' (incl_refl _) LX NDB HI EI PWi) as AG.
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold LibRepA.slot_repA in SRi. rewrite NTHi in SRi.
    cbn [h_kind h_p h_n LibRepA.kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    set (eN := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}).
    assert (LX' : LIBX m' (sd_h d (set_nth i (d_h d) eN)) (set_nth i (pws c) pv) LA LBL HA).
    { apply (LibRepAP.LU_SAME_A_ok SD SI ZtRepA.trepA ZtRepA.tfpA LibRepFullA.rep_lawsA_full
               m m' d (pws c) LA LBL HA i eN pv LX HI).
      - rewrite EI. unfold eN. cbn [h_p LibRepA.obj_blksA]. rewrite EBLK. apply Permutation_refl.
      - exact AG.
      - unfold LibRepA.slot_repA, eN. cbn [h_kind h_p h_n LibRepA.kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [rewrite EI; reflexivity| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj). rewrite EI. discriminate.
      - exact ZOK.
      - unfold LibRepA.bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    assert (EDN : sd_h d (set_nth i (d_h d) eN) = A_refileS.refile_dA d slot z' ds' hnL)
      by (unfold A_refileS.refile_dA, eN, i; rewrite set_nthN_set_nth; reflexivity).
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EDN, EPS in LX'.
    set (dV := A_refileS.refile_dA d slot z' ds' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact HI).
      pose proof (HW _ IN) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }
    assert (DIV : dinv dV).
    { unfold dV, A_refileS.refile_dA.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact HNR]. }
    assert (RELV : vm_rel LibRepA.hpA (ac_pay F) (ac_cfg F) dV c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                         & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold dV, A_refileS.refile_dA. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. fold i.
      assert (LC : length (mv_h c) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR); exact (vw_h_len _ WF)).
      assert (HR0 : h_rel LibRepA.hpA (nth i (d_h d) h_empty) (nth i (mv_h c) hzero)) by (apply hs_rel_nth; [exact HSR| lia]).
      destruct (nth i (mv_h c) hzero) as [[k p] n] eqn:EC.
      rewrite NTHi in HR0. cbn in HR0. destruct HR0 as (Ek & Hp & Pr & En).
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA (mv_h c) i (k, p, n))
        by (rewrite <- EC; apply nth_error_nth'; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.hs_rel_putA; [exact HSR| lia|].
      cbn. split; [exact Ek|]. split; [exact Hp|]. split; [lia| exact En]. }
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    assert (XOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.call_X_okLA LA LBL
                    (A_refileS.strm_XA (LibRepA.bmapA (d_blocks d) LBL) pv ds)).
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - left. exists bi. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold LibRepA.fp_strmA in Hs. lia.
      - right; right. exists blk'.
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'| exact Hr']. }
    assert (XIN : forall a, A_refileS.strm_XA (LibRepA.bmapA (d_blocks d) LBL) pv ds a ->
                  exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - exists bi. split; [apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi|].
        unfold LibRepA.fp_strmA in Hs. lia.
      - exists blk'. split; [| exact Hr']. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'. }
    assert (MOV : MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z' ds' hnL) ps0 LA0 LBL0)
                    LibRepA.hpA AI glob_shzA F RNG dV s m' c LA ([] ++ LBL) errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.minvc_close_callLA_fpk LIB LibRepA.hpA AI glob_shzA GS_FRAME
                ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
                (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z' ds' hnL) ps0 LA0 LBL0)
                F RNG RNG d dV s s m m' c LA LBL [] errv sp (A_refileS.strm_XA (LibRepA.bmapA (d_blocks d) LBL) pv ds)).
      - exact AOK.
      - exact MO.
      - exact SPL.
      - exact SPS.
      - first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl
              | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl ].
      - exact ZP.
      - exact XOK.
      - exact HP'.
      - reflexivity.
      - exact AEF'.
      - exact MI'.
      - exact RT'.
      - exact ST'.
      - exact RELV.
      - exact (di_wf _ DIV).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exists HA. exact LX'. }
    split; [exact MOV|].
    split; [exact (A_refileA.presFA_refileA AI F RNG s LA LBL sp m m' (ac_L F) RNG (psa_m s) _ AOK HP SPL SPS ZP HP' XIN)|].
    split; [exact DIV| exact LX'].
  Qed.
End A8T.
