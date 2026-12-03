(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2TopA0.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ZC on ASan, W1 top kit): the heap-interface facts compress2's top uses on the dsl ASan image.
   A client address of the caller that is application memory (not a shadow byte) is a one-byte client range at
   ATOP + 4096 (AI_frame's form); it is either above the caller's sp, in an image client range, or in a block of the
   caller's list; so a run that changes only the stack below sp, the fake region and its shadow, and the stack's shadow
   keeps it when it also keeps the caller's blocks (FrameA.fk_keep_out). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.

Section Kit.
  Context {rc : runConstT}.

  (** a shadow address of an address below 2^47 lies in the shadow band *)
  Lemma shad_band : forall a', 0 <= a' < 2 ^ 47 -> SHB <= AE.shad a' < HIGHMEM_LO.
  Proof.
    intros a' H. unfold AE.shad, AE.ASHOFF, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
  Qed.

  (** a caller's client address that is application memory: above sp, in an image client range, or in a block *)
  Lemma client_app_cases : forall (CI : list (Z * Z)) (LB : list AB.ablock) (SP x : Z),
    (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI) ->
    (forall b, In b LB -> AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP) ->
    AM.aclient_addr CI LB SP x -> (x < SHB \/ HIGHMEM_LO <= x) ->
    (SP <= x < 2 ^ 47) \/ (AB.in_ranges CI x /\ x < AB.AIMG_HI) \/ AB.in_block LB x.
  Proof.
    intros CI LB SP x HCI HB HC Hx. pose proof (@ATOP_hi rc) as AHi.
    destruct HC as [H|[H|[H|(a' & Ha' & ->)]]].
    - left; exact H.
    - right; left. split; [exact H|]. destruct H as (iv & Hin & H1 & H2). pose proof (HCI iv Hin). lia.
    - right; right; exact H.
    - exfalso. assert (B : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H|[(iv & Hin & H1 & H2)|(cls & A & n & Hin & H1 & H2)]].
        - pose proof (@ATOP_lo rc). lia.
        - pose proof (HCI iv Hin). unfold AB.AIMG_HI in *. lia.
        - pose proof (HB _ Hin) as (B1 & B2 & B3). cbn [AB.ab_addr AB.ab_size] in B1, B2, B3.
          unfold AB.AIMG_HI in B1. lia. }
      pose proof (shad_band a' B). lia.
  Qed.

  (** a client application byte as AI_frame's one-byte client range *)
  Lemma ac_byte : forall (CI : list (Z * Z)) (LB : list AB.ablock) (SP x : Z),
    (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI) ->
    (forall b, In b LB -> AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP) ->
    ATOP + 4096 <= SP -> AM.aclient_addr CI LB SP x -> (x < SHB \/ HIGHMEM_LO <= x) ->
    AM.aclient_range CI LB (ATOP + 4096) x 1.
  Proof.
    intros CI LB SP x HCI HB HSP HC Hx.
    destruct (client_app_cases CI LB SP x HCI HB HC Hx) as [H|[[(iv & Hin & H1 & H2) _]|(b & Hb & H1 & H2)]].
    - left. left. lia.
    - left. right. left. exists iv. split; [exact Hin| lia].
    - right. left. exists b. split; [exact Hb| lia].
  Qed.

  (** a run that writes only below the caller's sp (from [lo]), in the fake region and its shadow, and the stack's
      shadow, and keeps the caller's blocks outside [W], keeps every client application byte outside [W] *)
  Lemma client_app_keep : forall (CI : list (Z * Z)) (LB : list AB.ablock) (L : AB.alayout) (SP lo : Z) (W : list (Z * Z))
      (m m' : word -> option byte) (x : Z),
    (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI) ->
    (forall b, In b LB -> AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP) ->
    AB.AIMG_HI <= lo ->
    (forall y : word, ~ (lo <= bv_unsigned y < SP) -> ~ in_franges (FrameA.fake_out L) (bv_unsigned y) ->
       ~ (SHB <= bv_unsigned y < HIGHMEM_LO) -> ~ in_franges W (bv_unsigned y) -> m' y = m y) ->
    FrameA.fk_keep_out W LB m m' ->
    AB.AIMG_HI <= AB.al_fake L -> AB.al_fake L + AFake_iface.FAKESZ <= ATOP -> ATOP + 4096 <= lo -> lo <= SP ->
    0 <= x < 2 ^ 64 -> AM.aclient_addr CI LB SP x -> (x < SHB \/ HIGHMEM_LO <= x) -> ~ in_franges W x ->
    m' (Z_to_bv 64 x) = m (Z_to_bv 64 x).
  Proof.
    intros CI LB L SP lo W m m' x HCI HB HLO AG FK HF1 HF2 HAT HLS Hx HC Hap HW.
    assert (Ux : bv_unsigned (Z_to_bv 64 x) = x) by (change (Z_to_bv 64 x) with (zw x); apply u_zw_small; lia).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    destruct (client_app_cases CI LB SP x HCI HB HC Hap) as [H|[[_ H]|H]].
    - apply AG; rewrite Ux; [lia| | |exact HW].
      + cbn [FrameA.fake_out in_franges]. intros Hin. clear - Hin H HF1 HF2 HAT HLO HLS ALo AHi.
        unfold shadow_of, SHB, AFake_iface.FAKESZ, AB.AIMG_HI in *.
        rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        destruct Hin as [X|[X|[]]]; Z.div_mod_to_equations; lia.
      + unfold SHB, HIGHMEM_LO in *. lia.
    - apply AG; rewrite Ux; [lia| | |exact HW].
      + cbn [FrameA.fake_out in_franges]. intros Hin. clear - Hin H HF1 HF2 HAT HLO HLS ALo AHi.
        unfold shadow_of, SHB, AFake_iface.FAKESZ, AB.AIMG_HI in *.
        rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        destruct Hin as [X|[X|[]]]; Z.div_mod_to_equations; lia.
      + unfold SHB, HIGHMEM_LO, AB.AIMG_HI in *. lia.
    - apply FK; [exact Hx| exact HW| left; exact H].
  Qed.
End Kit.

Lemma in_franges_appZ : forall (F E : franges) x, in_franges (F ++ E) x <-> in_franges F x \/ in_franges E x.
Proof.
  induction F as [|[lo n] F IH]; intros E x; cbn [app in_franges]; [tauto|].
  rewrite IH. tauto.
Qed.

(** a mapped stack range stays mapped in a memory that only grew *)
Lemma stk_growZ : forall (m m' : word -> option byte) lo hi hi', stk psegs m lo hi ->
  (forall x : word, m x <> None -> m' x <> None) -> AddrAU.img_hi <= lo -> hi' <= hi -> stk psegs m' lo hi'.
Proof.
  intros m m' lo hi hi' (H0 & H1 & H) G Hlo Hh. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a ltac:(lia)) as (W & b & B).
  rewrite ref_wview_overlay in W by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_mrd_overlay in B by (rewrite Mem.wa_unsigned by lia; lia).
  assert (W' : m' (Mem.wa a) <> None) by (apply G; exact W).
  split; [rewrite ref_wview_overlay by (rewrite Mem.wa_unsigned by lia; lia); exact W'|].
  rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
  destruct (m' (Mem.wa a)) as [b'|]; [exists b'; reflexivity| contradiction].
Qed.

(** a zero byte above the image as a one-byte cell *)
Lemma cell1_0_of_byte : forall (m : word -> option byte) a, AddrAU.img_hi <= a < 2 ^ 64 ->
  m (Z_to_bv 64 a) = Some (Z_to_bv 8 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs m a 1 0.
Proof.
  intros m a Ha H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell. change (Z_to_le_bytes 1 0) with [Z_to_bv 8 0].
  rewrite Mem.rdn_unfold. change Segs6a.s6a_segs with psegs.
  rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
  match goal with |- context [m ?w] => replace (m w) with (Some (Z_to_bv 8 0)) by (rewrite <- H; reflexivity) end.
  rewrite Mem.rdn_unfold. reflexivity.
Qed.
