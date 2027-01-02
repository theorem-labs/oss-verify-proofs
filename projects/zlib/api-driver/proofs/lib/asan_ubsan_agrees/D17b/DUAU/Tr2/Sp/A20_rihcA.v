(*                      (                 ;                   ; api r2         , lps         ): the AU KIT
                                = the RELABEL (                                      ) of          's placed ASan r2
   D17b/DUA/Tr2/Sp/A20_rihcA.v (0 replay lines, 0 walk references): rih_cells_ofA over my AU relabel A20_rihS. By hand:
      , the one lemma it used from the ASan            (a deflate-callee walk kit with no AU twin), shz_shz0D, restated
   below under its name (image-free: any segs); the Require of DKitDA dropped. The ASan header follows. *)
(*                    A RE-POINTED COPY of the mover twin                            its one Require of A_rihdrS (no Orig twin: report_ihdr is inlined on the no-patch image) is my A20_rihS, the same definitions word for word; every other line is the twin s. *)
(*         (r0           ): what report_ihdr reads (A_rihdrS r2's rih_cellsA), from the library's tables at a fixed
   header map (LibRepA.librepAx), for an arm that calls report_ihdr (arm 20's tail cites it):
   - dsl.c's ihdr record is ZtRepA.ihdr_repA's;
   - the header struct is head_repA's gzh_cellsA at HA id, inside a dsl_zalloc grant of LA (in_lib_arenaA);
   - the three buffers the model reads are the view ib_lookup at zt_ihdr. ztinv's IHDR_VIEW says that view exists, and
     trepA keeps it synced with the head, so the view the memory represents (ZtRepA.hviewA) is that view; each present
     buffer is head_repA's or view_repA's obuf_cellsA under the same key, inside a grant of LA;
   - the shadow and footprint come from the heap's block facts (A_ksiteA.blk_factsK) on the grant's block. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A20_rihS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_ksiteA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** a present key's lookup is its entry *)
Lemma ib_lookup_InA : forall (l : list (Z * ibufs)) id, In id (map fst l) -> In (id, ib_lookup l id) l.
Proof.
  induction l as [|[i b] r IH]; intros id H; [destruct H|]. cbn [ib_lookup map fst] in *.
  destruct (Z.eqb_spec i id) as [->|NE]; [left; reflexivity|].
  right. apply IH. destruct H as [E|H]; [congruence| exact H].
Qed.
Lemma hd_lookup_InA : forall (l : list (Z * gz_header)) id, In id (map fst l) -> In (id, hd_lookup l id) l.
Proof.
  induction l as [|[i g] r IH]; intros id H; [destruct H|]. cbn [hd_lookup map fst] in *.
  destruct (Z.eqb_spec i id) as [->|NE]; [left; reflexivity|].
  right. apply IH. destruct H as [E|H]; [congruence| exact H].
Qed.

(** a grant of LA's payload arena is a block of LA *)
Lemma lib_arena_blkA : forall LA p n, LibRepA.in_lib_arenaA LA p n ->
  exists blk, In blk LA /\ p = ab3_addr blk + 16 /\ 16 + n <= ab3_size blk.
Proof.
  intros LA p n (blk & IN & E & S). exists blk. split; [| split; assumption].
  unfold A_hsiteS.pay_arenaA in IN. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact IN.
Qed.

(**     (         ): the ASan D6A/DKitDA.shz_shz0D, under its name (a range ending on a granule boundary: shz is shz0) *)
Lemma shz_shz0D : forall segs m P len, (P + len) mod 8 = 0 -> 0 <= P -> 0 < len -> shz segs m P len -> shz0 segs m P len.
Proof.
  intros segs m P len H8 HP Hl (r & Hr & Hu). unfold shz0. unfold shz_bytes in Hu.
  destruct Hr as [->|(Hr1 & Hr2)].
  - pose proof (nshz_pos P len HP Hl) as Hn.
    replace (nshz P len) with (Datatypes.S (Nat.pred (nshz P len))) by lia.
    rewrite <- repeat_cons in Hu. cbn [repeat]. exact Hu.
  - exfalso. assert ((P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
Qed.

Section RihCells.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** a grant's facts at the heap: its block's range, footprint and shadow window *)
  Lemma grant_factsA : forall F LA LBL RNG st m p n,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> LibRepA.in_lib_arenaA LA p n -> 0 <= n ->
    exists A k, 16 <= k /\ A + 16 = p /\ p + n <= A + k /\ A + k <= ATOP
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + k)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A k
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG A k
      /\ (0 < n -> shz psegs m p n).
  Proof.
    intros F LA LBL RNG st m p n HP G N0.
    destruct (lib_arena_blkA LA p n G) as ([[pb A] k] & IN & E & S). unfold ab3_addr, ab3_size in E, S. cbn [fst snd] in E, S.
    assert (INL : In (pb, A, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INL) as (BK & B1 & BT).
    unfold ab3_addr, ab3_size in BK, B1, BT. cbn [fst snd] in BK, B1, BT.
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m pb A k A k HP (In_LBa_l _ _ _ _ INL) ltac:(lia) ltac:(lia) ltac:(lia))
      as (_ & _ & R & W).
    exists A, k. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact BT|]. split; [exact BK|].
    split; [exact R|]. split; [exact W|].
    intros NZ. exact (proj1 (A_ksiteA.blk_factsK AI _ _ _ _ m pb A k p n HP (In_LBa_l _ _ _ _ INL) ltac:(lia) ltac:(lia) NZ)).
  Qed.

  (** a buffer the driver sees, from its pointer and its grant *)
  Lemma rih_buf_ofA : forall F LA LBL RNG st m HA key (o : option (list Z)) p cap sp,
    actx_siteA F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    ZtRepA.obuf_ptrA HA key o p -> ZtRepA.obuf_cellsA m LA HA key o ->
    (forall l, o = Some l -> Z.of_nat (length l) = cap) ->
    rih_bufA m RNG LA (ac_lo F) sp o p cap.
  Proof.
    intros F LA LBL RNG st m HA key [l|] p cap sp AOK HP PT CL LEN; cbn [rih_bufA ZtRepA.obuf_ptrA ZtRepA.obuf_cellsA] in *;
      [| exact PT].
    pose proof AOK as (A32 & ALO & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct CL as (p' & HK & G & RC & P0 & PH & L16 & FB). rewrite HK in PT. injection PT as EP. subst p'.
    pose proof (LEN l eq_refl) as LC.
    assert (ZL : zlength l = Z.of_nat (length l)) by reflexivity.
    destruct (grant_factsA F LA LBL RNG st m p (Z.of_nat (length l)) HP G ltac:(lia))
      as (A & k & K16 & EA & PE & BT & BK & R & W & SZ).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in W.
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; lia).
    rewrite !SHD in W.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FB|].
    split.
    { unfold u8ro. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at psegs m p _ RC) as X.
      cbn [cells_bytes cbytes ZtRepA.zbytesA] in X. rewrite app_nil_r in X. exact X. }
    split; [rewrite ZL; exact SZ|].
    split; [lia|]. split; [left; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| lia| lia]|].
    split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact W| |].
      + rewrite shadow_of_div. clear - EA BK. unfold SHB. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        clear - EA PE BK K16 ZL. unfold SHB. Z.div_mod_to_equations. lia.
    - destruct (lib_arena_blkA LA p _ G) as (blk & IN & E & S). exists blk. split; [exact IN|]. lia.
  Qed.

  (** THE DERIVATION: rih_cellsA at the library's tables *)
  Lemma rih_cells_ofA : forall F LA LBL RNG st m (d : DS) ps HA sp,
    actx_siteA F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d ps LA LBL HA ->
    rih_cellsA m RNG LA (ac_lo F) sp (d_t d).
  Proof.
    intros F LA LBL RNG st m d ps HA sp AOK HP LX.
    pose proof AOK as (A32 & ALO & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as (_ & (TR & _) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    destruct ZTI as (_ & _ & _ & _ & IVIEW & _).
    destruct TR as (IHR & _ & HEADS & _ & _ & _ & VSYNC & VIEWS & _).
    destruct IHR as (h & e & n & c & emax & nmax & cmax & pad & IHC & _ & CASE).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [exact IHC|].
    destruct (zt_ihdr (d_t d) =? 0) eqn:IZ; [exact CASE|].
    cbv zeta in CASE |- *.
    assert (IDN : zt_ihdr (d_t d) <> 0) by (apply Z.eqb_neq; exact IZ).
    set (id := zt_ihdr (d_t d)) in *.
    set (g := hd_lookup (zt_heads (d_t d)) id) in *.
    set (b := ib_lookup (zt_ibufs (d_t d)) id) in *.
    destruct CASE as (INH & HAh & PE & PN & PC & EEM & ENM & ECM & LE & LN & LC).
    (* the head and its view *)
    assert (HR : ZtRepA.head_repA m LA HA (id, g))
      by (rewrite Forall_forall in HEADS; apply HEADS; apply hd_lookup_InA; exact INH).
    assert (INV : In (id, b) (zt_ibufs (d_t d))) by (apply ib_lookup_InA; apply IVIEW; exact IDN).
    assert (VR : ZtRepA.view_repA m LA HA (d_t d) (id, b)) by (rewrite Forall_forall in VIEWS; apply VIEWS; exact INV).
    destruct (VSYNC id b INV) as (SE & SN & SC).
    fold g in SE, SN, SC.
    assert (VE : ZtRepA.hviewA (d_t d) id = b).
    { unfold ZtRepA.hviewA. fold b g. unfold ib_sync. destruct b as [be bn bc]. cbn [ib_extra ib_name ib_comm] in *.
      f_equal; [destruct (gzh_extra g) eqn:X; [symmetry; apply SE; reflexivity| reflexivity]
               |destruct (gzh_name g) eqn:X; [symmetry; apply SN; reflexivity| reflexivity]
               |destruct (gzh_comment g) eqn:X; [symmetry; apply SC; reflexivity| reflexivity]]. }
    rewrite VE in PE, PN, PC, LE, LN, LC.
    destruct HR as (_ & (s0 & HAs & GS & GC) & HE & HN & HC).
    rewrite HAh in HAs. injection HAs as EH. subst s0.
    destruct VR as (VE' & VN' & VC'). fold g in VE', VN', VC'.
    (* each buffer: the head's cells when the head has one, else the view's *)
    assert (BE : ZtRepA.obuf_cellsA m LA HA (ZtRepA.hkeyA id 1) (ib_extra b)).
    { destruct (gzh_extra g) as [l|] eqn:X; [rewrite (SE l eq_refl) in *; exact HE| exact VE']. }
    assert (BN : ZtRepA.obuf_cellsA m LA HA (ZtRepA.hkeyA id 2) (ib_name b)).
    { destruct (gzh_name g) as [l|] eqn:X; [rewrite (SN l eq_refl) in *; exact HN| exact VN']. }
    assert (BC : ZtRepA.obuf_cellsA m LA HA (ZtRepA.hkeyA id 3) (ib_comm b)).
    { destruct (gzh_comment g) as [l|] eqn:X; [rewrite (SC l eq_refl) in *; exact HC| exact VC']. }
    (* the struct *)
    assert (SZH : Z.of_N SIZEOF_gz_header = 80) by reflexivity.
    rewrite SZH in GS.
    destruct (grant_factsA F LA LBL RNG st m h 80 HP GS ltac:(lia)) as (A & k & K16 & EA & PE' & BT & BK & R & W & SZ).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in W.
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; lia).
    rewrite !SHD in W.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    destruct GC as (H0 & H8 & _ & ex & nm & cm & _ & _ & _ & CT & CTI & CX & CO & _ & CXL & _ & _ & _ & _ & _ & CH & CD
                    & RTI & RXL & _ & _ & _ & RT & RX & RO & RH & RD).
    split; [exact H0|]. split; [exact H8|]. split; [lia|].
    split; [destruct (lib_arena_blkA LA h _ GS) as (blk & IN & E & S); exists blk; split; [exact IN| lia]|].
    split; [exact (shz_shz0D psegs m h 80
                     ltac:(clear - H8; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) (SZ ltac:(lia)))|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| lia| lia]|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact W| |];
        rewrite shadow_of_div; clear - EA BK H8 K16 PE'; unfold SHB; Z.div_mod_to_equations; lia. }
    split; [rewrite <- (Z.add_0_r h); exact CT|].
    split; [exact CTI|]. split; [exact CX|]. split; [exact CO|]. split; [exact CXL|]. split; [exact CH|].
    split; [exact CD|].
    split; [exact RT|]. split; [exact RTI|]. split; [exact RX|]. split; [exact RO|]. split; [exact RXL|].
    split; [exact RH|]. split; [exact RD|].
    split; [eapply (rih_buf_ofA F LA LBL RNG st m HA); [exact AOK| exact HP| exact PE| exact BE| intros l E; exact (LE l E)]|].
    split; [eapply (rih_buf_ofA F LA LBL RNG st m HA); [exact AOK| exact HP| exact PN| exact BN| intros l E; exact (LN l E)]|].
    eapply (rih_buf_ofA F LA LBL RNG st m HA); [exact AOK| exact HP| exact PC| exact BC| intros l E; exact (LC l E)].
  Qed.
End RihCells.
