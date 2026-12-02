(*                      (                     ,                    /       ; api r2         , ASAN+UBSAN pin
              , lps         ): D17b/DUAU/Tr2/D6A/SmKit6a.v = relabel_au r14 (                 , TOOLS         ) of the
   placed ASan                            (        , replay 0), byte for byte the tool's output below this comment. A piece of SmOcc6a's AU closure
   (stack_malloc_occ6a at the AU instance: SpineA SMALLOC / HSM0 / HSM3, C-SER HSM1).
   REVIEW lines decided: none.
   Complement check (             ;                    over the ASan r2, 11-15 and AU images): 0 hits. LAYOUT-LIT
   (                     ,                 's logic over AddrA / AddrAU): 0 SUSPECT. *)
(*                      (claim                  , C5 group A05 row;           's grant       ,     ; api r2         , ASan pin
           , lps         ): D17b/DUA/Tr2/D6A/SmKit6a.v = THE r2 PORT of         D17b/D6A/SmKit6a.v (72 lines, replay count 0).
             's               (LAYOUT x3: the 11-15 image top in rwc_some6a / stk_some6a / c8s_of_dc6a -> AddrAU.img_hi) and
                (D17b.AsanW -> D17b.DUA.Tr2.AsanW); by hand: Require AddrA (the relabel's name needs it). STATEMENT CHANGE
   (   , to            before publish): the three premises "<11-15 image top> <= x / A" now read "AddrAU.img_hi <= x / A". *)
(* mmap-port (A-RT, ASan line,           ): small facts the __asan_stack_malloc_<c> proofs (classes 1 / 2 / 3 / 5) share
   over the kit's memory vocabulary (Lib.Step.rw_cells, Lib.Frame.stk / munch, AsanW/FsKit.dc_at). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABytes FsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* a byte is outside a footprint, or inside one of its intervals *)
Lemma outside_or_in6a : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & I & R)]; [|right; exists l, h; split; [right; exact I| exact R]].
  destruct (Z_lt_le_dec x lo) as [L|L]; [left; split; [lia| exact O]|].
  destruct (Z_lt_le_dec x hi) as [H|H]; [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
Qed.

(* a byte a cell fact reads above the image is a byte of the memory map itself *)
Lemma rwc_some6a : forall m A cs x, rw_cells asegs m A cs -> A <= x < A + Z.of_nat (cells_size cs) -> AddrAU.img_hi <= x ->
  m (wa x) <> None.
Proof.
  intros m A cs x [[WF [B0 [B1 BR]]] _] Hx Hh.
  assert (L : (Z.to_nat (x - A) < length (cells_bytes cs))%nat) by (rewrite cells_bytes_length by exact WF; lia).
  specialize (BR _ L). rewrite Z2Nat.id in BR by lia. replace (A + (x - A)) with x in BR by lia.
  rewrite mrd_high in BR by (rewrite cells_bytes_length in B1 by exact WF; lia).
  rewrite BR. intros E. apply nth_error_None in E. lia.
Qed.

Lemma stk_some6a : forall m lo hi x, stk asegs m lo hi -> lo <= x < hi -> AddrAU.img_hi <= x -> m (wa x) <> None.
Proof.
  intros m lo hi x (H0 & H1 & HS) Hx Hh. destruct (HS x Hx) as [_ [b Hb]].
  rewrite mrd_high in Hb by lia. rewrite Hb. discriminate.
Qed.

(* k writable words out of a don't-care region *)
Lemma c8s_of_dc6a : forall k m A, AddrAU.img_hi <= A -> dc_at m A (8 * Z.of_nat k) ->
  exists js : list word, length js = k /\ rw_cells asegs m A (map C8 js).
Proof.
  induction k as [|k IH]; intros m A HA D.
  - exists []. split; [reflexivity|]. destruct D as [bs [[WF [B0 [B1 _]]] [W0 [W1 _]]]].
    split; [split; [exact I| split; [exact B0| split; [cbn; lia| intros i Hi; cbn in Hi; lia]]]|].
    split; [exact W0| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
  - destruct (dc_take m A (8 * Z.of_nat (S k)) 8 D ltac:(lia)) as [D1 D2].
    replace (8 * Z.of_nat (S k) - 8) with (8 * Z.of_nat k) in D2 by lia.
    destruct (c8_of_dc m A D1) as [j J]. destruct (IH m (A + 8) ltac:(lia) D2) as (js & L & JS).
    exists (j :: js). split; [cbn; lia|]. cbn [map].
    apply (proj2 (rw_cells_app asegs m A [C8 j] (map C8 js))). split; [exact J|]. cbn [cells_size csize Nat.add].
    replace (A + Z.of_nat 8) with (A + 8) by lia. exact JS.
Qed.

(* a list of k zero words reads as 8k zero bytes *)
Lemma cells_bytes_zeros6a : forall k, cells_bytes (map C8 (repeat (Z_to_bv 64 0) k)) = repeat (Z_to_bv 8 0) (8 * k).
Proof.
  induction k as [|k IH]; [reflexivity|].
  cbn [repeat map cells_bytes]. rewrite IH. replace (8 * S k)%nat with (8 + 8 * k)%nat by lia.
  rewrite repeat_app. f_equal.
Qed.

(* the same for any repeated word whose bytes are one repeated byte (f5 for stack_free_5's poisoning) *)
Lemma cells_bytes_rep6a : forall (w : word) (b : byte) k, cbytes (C8 w) = repeat b 8 ->
  cells_bytes (map C8 (repeat w k)) = repeat b (8 * k).
Proof.
  intros w b k E. induction k as [|k IH]; [reflexivity|].
  cbn [repeat map cells_bytes]. rewrite IH, E. replace (8 * S k)%nat with (8 + 8 * k)%nat by lia.
  rewrite repeat_app. reflexivity.
Qed.

Lemma cells_size_c8s6a : forall js : list word, cells_size (map C8 js) = (8 * length js)%nat.
Proof. induction js as [|j js IH]; [reflexivity|]. cbn [map cells_size length csize]. rewrite IH. lia. Qed.
