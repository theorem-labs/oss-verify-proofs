(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_25.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_25.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 25: the facts the assembly glues with:
   a zero shadow range byte by byte, BR6a over F widened by the frame's shadow and narrowed back, the heap predicate
   across writes to client ranges (FrameHeapA.aheap_frame_a), and which ranges build_tree writes are client
   ranges. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel DSLayout BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ---------------- a zero shadow range, byte by byte ---------------- *)
Lemma shz0_bytes : forall m P n, 0 <= P -> P + n <= 2 ^ 47 -> 0 < n -> shz0 s6a_segs m P n ->
  forall x : word, shadow_of P <= bv_unsigned x < shadow_of P + Z.of_nat (nshz P n) -> m x = Some (Z_to_bv 8 0).
Proof using.
  intros m P n HP HPn Hn H x Hx.
  unfold shz0, Arr.u8ro, Mem.bytes_at in H. destruct H as (_ & _ & H).
  assert (HS : SHB <= shadow_of P) by (unfold shadow_of; pose proof (Z.shiftr_nonneg P 3); lia). unfold SHB in HS.
  set (i := Z.to_nat (bv_unsigned x - shadow_of P)).
  assert (Hi : (i < length (repeat (Z_to_bv 8 0) (nshz P n)))%nat) by (rewrite repeat_length; subst i; lia).
  specialize (H i Hi). rewrite nth_error_repeat in H by (rewrite repeat_length in Hi; exact Hi).
  replace (Mem.wa (shadow_of P + Z.of_nat i)) with x in H.
  - change s6a_segs with DAUImg.psegs in H. rewrite DAUImg.ref_mrd_overlay in H; [exact H|].
    right. unfold SHB in HS. lia.
  - apply bv_eq. pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
    rewrite Mem.wa_unsigned by (subst i; lia). subst i. lia.
Qed.

Lemma shz0_of_bytes : forall m P n, 0 <= P -> P + n <= 2 ^ 47 -> 0 < n ->
  (forall x : word, shadow_of P <= bv_unsigned x < shadow_of P + Z.of_nat (nshz P n) -> m x = Some (Z_to_bv 8 0)) ->
  shz0 s6a_segs m P n.
Proof using.
  intros m P n HP HPn Hn H.
  assert (HS : SHB <= shadow_of P) by (unfold shadow_of; pose proof (Z.shiftr_nonneg P 3); lia). unfold SHB in HS.
  assert (NE : Z.of_nat (nshz P n) = Z.shiftr (P + n - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  assert (HE : shadow_of P + Z.of_nat (nshz P n) <= 2 ^ 47).
  { rewrite NE. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  unfold shz0, Arr.u8ro, Mem.bytes_at. rewrite repeat_length.
  split; [lia|]. split; [lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi.
  change s6a_segs with DAUImg.psegs. rewrite DAUImg.ref_mrd_overlay.
  - apply H. rewrite Mem.wa_unsigned by lia. lia.
  - right. rewrite Mem.wa_unsigned by lia. unfold SHB in HS. lia.
Qed.

(* ---------------- BR6a over F and over F widened by a range E ---------------- *)
Lemma in_franges_app : forall (F E : franges) x, in_franges (F ++ E) x <-> in_franges F x \/ in_franges E x.
Proof using.
  induction F as [|[lo n] F IH]; intros E x; cbn [app in_franges]; [tauto|].
  rewrite IH. tauto.
Qed.
Lemma in_franges_app_l : forall (F E : franges) x, in_franges F x -> in_franges (F ++ E) x.
Proof using. intros F E x H. apply in_franges_app. left. exact H. Qed.
Lemma in_franges_dec : forall (E : franges) x, {in_franges E x} + {~ in_franges E x}.
Proof using.
  induction E as [|[lo n] E IH]; intros x; cbn [in_franges]; [right; tauto|].
  destruct (Z_le_dec lo x); destruct (Z_lt_dec x (lo + n)); [left; left; lia | | |];
    (destruct (IH x); [left; right; assumption | right; intros [H|H]; [lia | contradiction]]).
Qed.
Lemma in_franges_app_dec : forall (F E : franges) x, ~ in_franges F x ->
  {in_franges E x} + {~ in_franges (F ++ E) x}.
Proof using.
  intros F E x HF. destruct (in_franges_dec E x) as [H|H]; [left; exact H|].
  right. rewrite in_franges_app. tauto.
Qed.

Section Widen.
Variables (F E : franges) (mem0 : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z).

Lemma BR_widen : forall m s, BR6a F mem0 S p PBL m s -> BR6a (F ++ E) mem0 S p PBL m s.
Proof using.
  intros m s (A & B & C & D & G & H & I & J & K).
  repeat (split; [assumption|]).
  split; [eapply agree_out_weaken; [exact H | intros x Hx; apply in_franges_app_l; exact Hx]|].
  repeat (split; [assumption|]). exact K.
Qed.

Lemma BR_narrow : forall m s, BR6a (F ++ E) mem0 S p PBL m s ->
  (forall x : word, in_franges E (bv_unsigned x) -> ~ in_franges F (bv_unsigned x) -> m x = mem0 x) ->
  BR6a F mem0 S p PBL m s.
Proof using.
  intros m s (A & B & C & D & G & H & I & J & K) HE.
  repeat (split; [assumption|]).
  split.
  { intros x Hx. destruct (in_franges_app_dec F E (bv_unsigned x) Hx) as [Hin|Hout].
    - apply HE; [exact Hin | exact Hx].
    - apply H. exact Hout. }
  repeat (split; [assumption|]). exact K.
Qed.

Lemma BRH_widen : BRH F S p PBL -> BRH (F ++ E) S p PBL.
Proof using.
  intros (A & B & C & D & G & H & I). repeat (split; [assumption|]).
  unfold sub_franges in *.
  split; [intros x Hx; apply in_franges_app_l; apply D; exact Hx|].
  split; [intros x Hx; apply in_franges_app_l; apply G; exact Hx|].
  split; [intros x Hx; apply in_franges_app_l; apply H; exact Hx|].
  intros x Hx; apply in_franges_app_l; apply I; exact Hx.
Qed.
End Widen.

End FXG.
