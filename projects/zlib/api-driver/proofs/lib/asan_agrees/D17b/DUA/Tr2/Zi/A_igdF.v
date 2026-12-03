(*               SPEED EDITION            (                         ;                  ;          's written           in
                      ,           stays the text's owner) of          's D17b/DUA/Tr2/Zi/A_igdF.v           PROOF ONLY,
   every statement the same (         's                    against its tool output), 2 ADDED helper Section lemmas.
   agdA_ok's Qed (ENGINE-QED, 3.6 s user) is split: (1) the copy path (dictionary non-NULL, whave <> 0) cut into
   agdA_copy; (2) the walk after inflateStateCheck cut into agdA_tail (both statements generated from the walk's context
   at that point by                ; the spent shadow-read facts and the GOT / SHB cells left out); (3)      margin: at
   the copy path's *L store, the shadow facts SZ0 / SZP / SZS hidden too and re-carried once (bytes_at_transport).
            's hides and re-carries are kept as they are. Symbol plus offset only. *)
(*           EDITS (            ): r2 fix, proof only: rt_cellsA carried by the placed A_dkitF.rt_cellsA_munch_lo (r2 A_rt_pages holds common_flags_dont_use), and the post's rt_cellsA also over the munch facts without the length cell and over rt_cellsA_munch_img (A_dkitF's lemma restated with the kept range from AddrA.img_lo, for a NULL dictionary or length);      speed, proof only: the continuation premise K folded into the opaque agd_K during the walk, the 8 saves one per sentence with the cell facts they do not touch hidden and re-carried once (retr1), the two dictLength paths and posts one step per sentence (                    ), each *L store with the cell facts it does not touch hidden and re-carried once (                    ), nshz_al's side goals given directly, the three premises the walk destructs once (WGRP, DPRE, LPRE) hidden from lia, and at each *L store the placement facts only the re-carries need hidden across the store *)
(* pc-inflate (ASan inflate API ring,           item 2): the walk of DUA/Zi/A_igdStmt.agdA, inflateGetDictionary on the
   dsl ASan image in the footprint form (A_irF's state check; A_uwbodyF.amcR for the two __asan_memcpy calls).
   r1 (A_igdStmt r1): the dictLength store also takes ASan's slow path (a nonzero shadow byte past L + 3), and the
   runtime cells are carried by A_hclearA.rt_cellsA_munch (only the runtime-data pages need to be left alone). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_ir2F A_irStmt A_leafStmt A_igdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.
(*           r2 fix (            ), proof only: r2's A_hclearA.A_rt_pages also holds common_flags_dont_use, above the
   runtime-data floor A_igdStmt.AGD_RT_HI the dictionary / length cells are above, so its rt_cellsA_munch side goals fail
   on r2 (cz12). The five uses take the placed ASan A_dkitF 75afa3f3's rt_cellsA_munch_lo instead: the runtime cells kept
   over [0, the same floor). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsHeapA.   (* rw_cells_keep, cell_keep (rt_cellsA_munch_img) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(**                   (                   ; measured on DUA/Zi/A_i2wA, 415 s -> 143 s): before
    `Z.div_mod_to_equations; lia`, drop every hypothesis that is no arithmetic fact (cells, munches, the stepper's
    states ..). Z.div_mod_to_equations generalizes each quotient over the WHOLE context, and that, not lia, is the
    cost of such a step in a walk. lia never read those hypotheses. *)
Local Ltac arith_only :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | @eq Z _ _ => fail
             | @eq nat _ _ => fail
             | @eq N _ _ => fail
             | @eq positive _ _ => fail
             | @eq bool _ _ => fail
             | Z.le _ _ => fail
             | Z.lt _ _ => fail
             | Z.ge _ _ => fail
             | Z.gt _ _ => fail
             | le _ _ => fail
             | lt _ _ => fail
             | _ /\ _ => fail
             | _ \/ _ => fail
             | ~ _ => fail
             | _ => clear H
             end
         end.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
(** a disjoint_from side goal over literal-sized cells (A_uwbodyF's) *)
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac disj0 := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I.

(** a byte cell cut in two, and glued back *)
Lemma cb_split2 : forall (m : word -> option byte) A (bs : list byte) (k : nat), (k <= length bs)%nat ->
  rw_cells psegs m A [CB (length bs) bs] ->
  rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (length bs - k) (skipn k bs)].
Proof.
  intros m A bs k L H.
  assert (H2 : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (length bs - k) (skipn k bs)])).
  { eapply rw_cells_reshape; [exact H| | |].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r, firstn_skipn. reflexivity.
    - cbn [cells_size csize app]. lia.
    - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn. repeat split; lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in H2.
  destruct H2 as [H1 H3]. cbn [cells_size csize] in H3. rewrite Nat.add_0_r in H3. split; assumption.
Qed.
Lemma cb_merge2 : forall (m : word -> option byte) A (b1 b2 : list byte),
  rw_cells psegs m A [CB (length b1) b1] -> rw_cells psegs m (A + Z.of_nat (length b1)) [CB (length b2) b2] ->
  rw_cells psegs m A [CB (length (b1 ++ b2)) (b1 ++ b2)].
Proof.
  intros m A b1 b2 H1 H2.
  assert (H : rw_cells psegs m A ([CB (length b1) b1] ++ [CB (length b2) b2])).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)). split; [exact H1|].
    cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_reshape; [exact H| | |].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize app]. rewrite length_app. lia.
  - cbn [cells_wf cell_wf]. tauto.
Qed.

(** a partial-granule shadow fact survives a write confined away from its shadow bytes *)
Lemma shz_transport : forall Wl (m m' : word -> option byte) P n, 0 <= P -> 0 < n -> shz psegs m P n -> munch Wl m m' ->
  disjoint_from Wl (shadow_of P) (Z.of_nat (nshz P n)) -> shz psegs m' P n.
Proof.
  intros Wl m m' P n P0 N (r & RL & U) MU DJ. exists r. split; [exact RL|].
  unfold u8ro in *. eapply bytes_at_transport; [exact U| exact MU|].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  replace (Nat.pred (nshz P n) + 1)%nat with (nshz P n); [exact DJ|].
  unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.
(** the shadow of application memory below 2^47 lies in the shadow band *)
Lemma shadow_band : forall X n, 0 <= X -> 0 < n -> X + n <= 2 ^ 47 ->
  2147450880 <= shadow_of X /\ shadow_of X + Z.of_nat (nshz X n) <= 17594333495296.
Proof.
  intros X n X0 N XH. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (arith_only; Z.div_mod_to_equations; lia). arith_only. Z.div_mod_to_equations. lia.
Qed.

(** __asan_memcpy's stack-window shadow as the statement has it, from its 512 zero bytes at the atom *)
Lemma stk_shz0_u8ro : forall (m : word -> option byte) s X, s mod 16 = 0 -> 4096 <= s ->
  X = shadow_of (s - 4096) -> u8ro psegs m X (repeat (Z_to_bv 8 0) 512) -> stk_shz0 psegs m s 4096.
Proof.
  intros m s X S16 S0 EX U. unfold stk_shz0, shz0. replace (nshz (s - 4096) 4096) with 512%nat; [rewrite <- EX; exact U|].
  unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  apply Nat2Z.inj. rewrite Z2Nat.id by (arith_only; Z.div_mod_to_equations; lia). arith_only. Z.div_mod_to_equations. lia.
Qed.
Lemma sx32_lit' : forall x, 0 <= x < 2 ^ 31 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x H. unfold sx32. rewrite unsigned_lit by lia. rewrite swrap32_small by lia. reflexivity. Qed.

Lemma land7_mod : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the shadow byte a 4-byte access at L checks: zero, or a last-granule byte past L + 3 (it is then L's only one) *)
Lemma shz4_first : forall (m : word -> option byte) L, 0 <= L -> shz psegs m L 4 ->
  exists lk, u8ro psegs m (shadow_of L) [Z_to_bv 8 lk] /\ (lk = 0 \/ (1 <= lk <= 7 /\ L mod 8 + 3 < lk)).
Proof.
  intros m L L0 (r & OK & U). unfold shz_bytes in U. unfold shz_last_ok in OK.
  destruct (Z_le_gt_dec (L mod 8) 4) as [LE|GT].
  - assert (N1 : nshz L 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (L + 4 - 1) / 8 = L / 8) by (arith_only; Z.div_mod_to_equations; lia). rewrite E.
      replace (L / 8 - L / 8 + 1) with 1 by lia. reflexivity. }
    rewrite N1 in U. cbn [Nat.pred repeat app] in U. exists r. split; [exact U|].
    destruct OK as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    replace (L mod 8 + 3) with ((L + 4 - 1) mod 8) by (arith_only; Z.div_mod_to_equations; lia). exact R2.
  - assert (N2 : nshz L 4 = 2%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (L + 4 - 1) / 8 = L / 8 + 1) by (arith_only; Z.div_mod_to_equations; lia). rewrite E.
      replace (L / 8 + 1 - L / 8 + 1) with 2 by lia. reflexivity. }
    rewrite N2 in U. cbn [Nat.pred repeat app] in U. exists 0. split; [| left; reflexivity].
    unfold u8ro in *. change [Z_to_bv 8 0; Z_to_bv 8 r] with ([Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
    apply bytes_at_app in U. exact (proj1 U).
Qed.

(*           r2 fix (            ), proof only: the placed A_dkitF.rt_cellsA_munch_lo restated with the kept range
   [AddrA.img_lo, the runtime-data floor): the runtime cells are image cells, and a NULL dictionary or length leaves a
   munch range starting at 0, which the [0, floor) form cannot keep apart. The proof is A_dkitF's, with img_lo as the
   floor of the kept range. *)
Lemma rt_cellsA_munch_img : forall W (m m' : word -> option byte),
  rt_cellsA m -> munch W m m' -> wmono psegs m m' ->
  (forall x, AddrA.img_lo <= x < (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x6c0) -> outside W x) -> rt_cellsA m'.
Proof.
  intros W m m' RT MU WM OUT.
  assert (K : forall x, AddrA.img_lo <= x < (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x6c0) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
  { intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.rd_keep_eq.
    - apply MU. rewrite wa_unsigned by lia. apply OUT. exact Hx.
    - apply WM. }
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in RT |- *.
  destruct RT as ((SG & SV) & UO & UG & (C1 & C2 & C3 & C4) & (L1 & L2)).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in SG, SV.
  unfold uar_on, A_UAR in UO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT, A_UAR in UG.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
  split; [split|]; [| | split; [| split; [| split]]].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact SG|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact SV|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold uar_on, A_UAR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact UO|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT, A_UAR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact UG|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem in *. split; [| split; [| split]].
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C1| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C2| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C3| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C4| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA in *. split.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact L1|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact L2|]. intros x Hx. cbn in Hx. apply K. lia.
Qed.

(*                speed, proof only: carry a hidden cell fact across a run of stores once (Lib/Frame rw_cells_transport) *)
Local Ltac retr1 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | rw_cells ?segs m0 ?A ?cs =>
      let H2 := fresh "H" in
      pose proof (rw_cells_transport segs W m0 m1 A cs H MU WM
                    ltac:(cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia)) as H2;
      clear H; rename H2 into H
  end end.

Section Walk.
Context {rc : runConstT}.

(*                speed, proof only (            ): agdA's continuation premise K, in the form the proof gives it before
   the walk (AM_STK unfolded, the stack window's shadow as SSTK .. SSTK + 512), as one opaque constant: zstep walks the
   whole context on every store, and K is its biggest term (in A_i2Fc a store fell 4.3 -> 0.9 s u with the continuations
   out of sight; a let-bound fold does not help, zstep's remember walks let bodies). K is unfolded again at the posts. *)
Definition agd_K (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S D L whave wnext W zah zfh mode SSTK : Z)
    (m : word -> option byte) (wbs : list byte)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    munch [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave); (L, L + 4)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
    stk_shz0 psegs m' (sp - 64) 4096 -> alfA_live m' pv S zah zfh mode ->
    rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)] ->
    rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 W)] ->
    (D <> 0 -> 0 < whave -> rw_cells psegs m' D [CB (Z.to_nat whave) (agd_dict whave wnext wbs)]) ->
    (L <> 0 -> rw_cells psegs m' L [C4 (Z_to_bv 64 whave)]) ->
    Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs)).

(**               speed edition (                  ,     ENGINE-QED; proof only): agdA_ok's copy path (dictionary
    non-NULL and whave <> 0: the two __asan_memcpy calls, the dictLength store, the post), cut out of agdA_ok at that
    goal (statement generated from the walk's context there:                ) so that its kernel check is a Qed of its
    own; the spent shadow-read facts and the GOT / SHB cells (read only in the state check) are left out *)
Lemma agdA_copy : forall (MCR : CalleeR6a.asan_memcpy_run6aR)
    (RNG : footprint)
    (F : bvmap 5 word)
    (fc : bv 32)
    (sp lo pv S D L : Z)
    (Q : machine_state -> Prop)
    (m : word -> option byte)
    (zah zfh mode whave wnext W dl : Z)
    (wbs jd : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (LO : lo + 64 + 4096 <= sp)
    (SP16 : sp mod 16 = 0)
    (SPH : sp <= 2 ^ 47)
    (SPL : 17594333495296 <= sp + -64 - 4096)
    (PV0 : 0 < pv)
    (PV8 : pv mod 8 = 0)
    (PVM : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
    (PVA : id (pv + 112 <= lo \/ sp <= pv))
    (PI : AddrA.img_hi <= pv)
    (S0 : 0 < S)
    (S8 : S mod 8 = 0)
    (SM : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
    (SST : id (S + 7176 <= lo \/ sp <= S))
    (SI : AddrA.img_hi <= S)
    (SPV : id (pv + 112 <= S \/ S + 7176 <= pv))
    (LI : AddrA.img_hi <= lo)
    (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
    (RSTK : rng RNG (sp + -64 - 4096) (64 + 4096))
    (RPV : rng RNG pv 112)
    (SVP : Z)
    (RPVS : rng RNG SVP 14)
    (RS : rng RNG S 7176)
    (SVS : Z)
    (RSS : rng RNG SVS 897)
    (m1 : word -> option byte)
    (MI : mem_inv psegs m1)
    (RT : rt_cellsA m)
    (SSTK : Z)
    (SZ0 : u8ro psegs m1 SSTK (repeat (Z_to_bv 8 0) 512))
    (SZP : u8ro psegs m1 SVP (repeat (Z_to_bv 8 0) 14))
    (SZS : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 897))
    (ZA : 0 < zah < 2 ^ 64)
    (ZF : 0 < zfh < 2 ^ 64)
    (MR : 16180 <= mode <= 16211)
    (WR : 0 <= wnext <= whave)
    (WL : whave <= Z.of_nat (length wbs))
    (WLB : Z.of_nat (length wbs) <= 32768)
    (D0 : 0 <= D < 2 ^ 64)
    (L0 : 0 <= L < 2 ^ 64)
    (WGRP : id (0 < whave -> rw_cells psegs m W [CB (length wbs) wbs] /\ agd_apart sp pv S W (Z.of_nat (length wbs)) /\ shz0 psegs m W (Z.of_nat (length wbs)) /\ asan_win m W (Z.of_nat (length wbs)) /\ rng RNG W (Z.of_nat (length wbs)) /\ win_shad_rng RNG W (Z.of_nat (length wbs))))
    (DPRE : id (D <> 0 -> 0 < whave -> rw_cells psegs m D [CB (Z.to_nat whave) jd] /\ agd_apart sp pv S D whave /\ (D + whave <= W \/ W + Z.of_nat (length wbs) <= D) /\ shz psegs m D whave /\ asan_win m D whave /\ rng RNG D whave /\ win_shad_rng RNG D whave))
    (LPRE : id (L <> 0 -> rw_cells psegs m L [C4 (Z_to_bv 64 dl)] /\ shz psegs m L 4 /\ agd_apart sp pv S L 4 /\ (0 < whave -> L + 4 <= W \/ W + Z.of_nat (length wbs) <= L) /\ (L + 4 <= D \/ D + whave <= L) /\ rng RNG L 4 /\ rng RNG (shadow_of L) 1))
    (K : agd_K Q F fc sp lo pv S D L whave wnext W zah zfh mode SSTK m wbs x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
    (NSTK : Z.of_nat (nshz (sp + -64 - 4096) 4096) = 512)
    (ESTK : shadow_of (sp + -64) = SSTK + 512)
    (SKB1 : 2147450880 <= SSTK)
    (SKB2 : SSTK + 512 <= 17594333495296)
    (N512 : nshz (sp + -64 - 4096) 4096 = 512%nat)
    (SHPK : id (SVP + 14 <= SSTK \/ SSTK + 512 <= SVP))
    (SHSK : id (SVS + 897 <= SSTK \/ SSTK + 512 <= SVS))
    (ESSTK : id (SSTK = shadow_of (sp + -64 - 4096)))
    (LO0 : 0 <= lo)
    (SPR : 0 <= sp <= 2 ^ 47)
    (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
    (SR : 0 < S /\ S + 7176 <= 2 ^ 47)
    (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296)
    (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
    (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897)
    (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512)
    (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880))
    (ESVS : id (SVS = Z.shiftr S 3 + 2147450880))
    (MU : munch [(sp + -64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave); (L, L + 4)] m m1)
    (MUL : munch [(sp + -64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave)] m m1)
    (MU0 : munch [(sp + -64 - 4096, sp)] m m1)
    (MUX : munch [(sp + -64 - 4096, sp); (SSTK, SSTK + 512); (L, L + 4)] m m1)
    (WM : wmono psegs m m1)
    (ST : stk psegs m1 lo (sp + -64))
    (junk : list byte)
    (FR : rw_cells psegs m1 (sp + -64) [C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    (ZS : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh)])
    (SC : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)])
    (WG : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)])
    (WGW : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    (KD : D <> 0)
    (KW : bv_unsigned (sx32 (Z_to_bv 64 whave)) <> 0),
  evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 D)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty) (Some (Z_to_bv 64 (S + 76))) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVS + 9))) TEmpty) (Some (Z_to_bv 64 L)) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -64))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (sx32 (Z_to_bv 64 whave))) (TNode TEmpty (Some x30) TEmpty))))) F (Z_to_bv 64 (AddrA.f_inflateGetDictionary + 0x100)) fc None m1 (seg_rom psegs)).
Proof.
  intros MCR RNG F fc sp lo pv S D L Q m zah zfh mode whave wnext W dl wbs jd x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m1 MI RT SSTK SZ0 SZP SZS ZA ZF MR WR WL WLB D0 L0 WGRP DPRE LPRE K NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU MUL MU0 MUX WM ST junk FR ZS SC WG WGW KD KW.
  let p0 := eval vm_compute in (AddrA.f_inflateGetDictionary + 0x100) in change (AddrA.f_inflateGetDictionary + 0x100) with p0.
  rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2F.sx32_small whave) in KW by lia. clear MUX.
  assert (DN : D <> 0) by (clear - KD D0; arith_only; Z.div_mod_to_equations; lia).
  assert (WP : 0 < whave) by (clear - KW WR; arith_only; Z.div_mod_to_equations; lia).
  clear KD KW.
  destruct (DPRE DN WP) as (DC & (DA0 & DAM & DAI & DAS & DAPV & DASS) & DW & DSHZ & DAW & DRN & DWS).
  unfold amem_rng, HIGHMEM_LO, SHB in DAM. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in DAS.
  unfold AGD_RT_HI in DAI.
  (* the window: only here, where whave <> 0 *)
  destruct (WGRP WP) as (WC & WAP & WSZ & WAW & WRN & WWS).
  unfold agd_apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in WAP.
  destruct WAP as (WA0 & WAM & WAI & WAS & WAPV & WASS). unfold amem_rng, HIGHMEM_LO, SHB in WAM. unfold AGD_RT_HI in WAI.
  hide WAPV. hide WASS. hide WAS. hide WC.
  hide DAPV. hide DASS. hide DW.
  (* add s1,a0,72 ; srl ; add ; lbu shadow(S + 88) ; bnez ; mv s5,a2 ; add s2,a0,68 ; srl ; add ; lb a2 = shadow(S + 80) ;
     ld a3 = window ; bnez a2 ; lwu a0 = wnext ; add a3,a3,a0 ; subw a4,a4,a0 ; sll ; srl ; mv s6,a1 ; mv a0,a1 ;
     mv a1,a3 ; jal __asan_memcpy *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx32_lit wnext) by lia. rewrite (unsigned_lit wnext) by lia. rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2F.sx32_small whave) by lia.
  rewrite (swrap32_small (whave - wnext)) by lia.
  rewrite (Z.mod_small (whave - wnext) 18446744073709551616) by lia.
  rewrite (Z.mod_small (whave - wnext) 4294967296) by lia.
  (* __asan_memcpy(D, W + wnext, whave - wnext): the dictionary's first part *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => rename mc into mc1 end.
  assert (DC1 : rw_cells psegs mc1 D [CB (Z.to_nat whave) jd])
    by (eapply rw_cells_transport; [exact DC| exact MU0| exact WM| disj0; clear - DAS WR SPL; lia]).
  assert (LJD : length jd = Z.to_nat whave) by (destruct DC1 as ((WF & _) & _); cbn in WF; tauto).
  rewrite <- LJD in DC1.
  destruct (cb_split2 mc1 D jd (Z.to_nat (whave - wnext)) ltac:(lia) DC1) as [DA DB].
  rewrite LJD in DB. replace (Z.to_nat whave - Z.to_nat (whave - wnext))%nat with (Z.to_nat wnext) in DB by lia.
  rewrite Z2Nat.id in DB by lia. clear DC1.
  unhide WC. unhide WAS.
  assert (WC1 : rw_cells psegs mc1 W [CB (length wbs) wbs])
    by (eapply rw_cells_transport; [exact WC| exact MU0| exact WM| disj0; clear - WAS WAM SPL; lia]).
  destruct (A_uwbodyF.cb_split3 mc1 W wbs (Z.to_nat wnext) (Z.to_nat (whave - wnext)) WC1 ltac:(lia)) as (WA & WMID & WCC).
  rewrite Z2Nat.id in WMID by lia. clear WCC WC1.
  assert (SRC1 : bytes_at psegs mc1 (W + wnext) (firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs)))
    by (destruct WMID as ((_ & B) & _); cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B; exact B).
  clear WMID.
  pose proof (proj2 (stk_split psegs mc1 lo (sp + -64 - 4096) (sp + -64) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mc1 (sp + -64 - 4096) 4096)
    by (eapply A_uwbodyF.stk_mappedA; [exact STW| lia| lia| lia]).
  clear STW.
  assert (E64 : sp + -64 - 4096 = sp - 64 - 4096) by lia.
  rewrite ?E64 in N512. rewrite ?E64 in ESSTK.
  assert (SZ0c : stk_shz0 psegs mc1 (sp + -64) 4096)
    by (unfold stk_shz0, shz0; replace (sp + -64 - 4096) with (sp - 64 - 4096) by lia; rewrite N512;
        unfold id in ESSTK; rewrite <- ESSTK; exact SZ0).
  idtac.
  pose proof (sh_apart_stkF 64 W (Z.of_nat (length wbs)) sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(lia)) as SHWK.
  pose proof (sh_apart_stkF 64 D whave sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia) ltac:(lia)) as SHDK.
  pose proof ESSTK as ES'. unfold id in ES'. rewrite <- ES' in SHWK, SHDK.
  pose proof (shadow_band W (Z.of_nat (length wbs)) ltac:(lia) ltac:(lia) ltac:(lia)) as SBW.
  pose proof (shadow_band D whave ltac:(lia) ltac:(lia) ltac:(lia)) as SBD.
  (* the window's and the dictionary's shadow at the call *)
  assert (WSZ1 : shz0 psegs mc1 W (Z.of_nat (length wbs)))
    by (unfold shz0, u8ro in *; eapply bytes_at_transport; [exact WSZ| exact MU0| disj0; clear - SBW SPL; lia]).
  assert (DSHZ1 : shz psegs mc1 D whave) by (eapply shz_transport; [lia| lia| exact DSHZ| exact MU0| disj0; clear - SBD SPL; lia]).
  assert (SHZ1 : 0 < whave - wnext -> shz psegs mc1 (W + wnext) (whave - wnext) /\ shz psegs mc1 D (whave - wnext)
                 /\ asan_win mc1 (W + wnext) (whave - wnext) /\ asan_win mc1 D (whave - wnext)).
  { intros C0. split; [|split; [|split]].
    - eapply (A_uwbodyF.shz_sub mc1 W (Z.of_nat (length wbs))); [apply shz0_shz; [lia| lia| exact WSZ1]| lia| lia| lia| lia].
    - eapply (A_uwbodyF.shz_sub mc1 D whave); [exact DSHZ1| lia| lia| lia| lia].
    - eapply A_uwbodyF.asan_win_sub; [exact (A_uwbodyF.asan_win_wmono m mc1 _ _ WAW WM)| lia| lia| lia].
    - eapply A_uwbodyF.asan_win_sub; [exact (A_uwbodyF.asan_win_wmono m mc1 _ _ DAW WM)| lia| lia| lia]. }
  assert (RWS1 : 0 < whave - wnext -> win_shad_rng RNG (W + wnext) (whave - wnext) /\ win_shad_rng RNG D (whave - wnext)).
  { intros C0. split.
    - eapply A_uwbodyF.win_shad_rng_sub; [exact WWS| lia| lia| lia| lia].
    - eapply A_uwbodyF.win_shad_rng_sub; [exact DWS| lia| lia| lia| lia]. }
  assert (RDD1 : rng RNG D (whave - wnext)) by (eapply rng_sub; [exact DRN| lia| lia]).
  assert (RSR1 : rng RNG (W + wnext) (whave - wnext)) by (eapply rng_sub; [exact WRN| lia| lia]).
  assert (RSTKW : rng RNG (sp + -64 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  assert (RTc : rt_cellsA mc1)
    by (apply (rt_cellsA_eq_on m mc1 RT); intros xx Hxx; apply MU0; cbn [outside]; repeat split; try exact I; clear - Hxx LI LO; lia).
  unhide DW.
  eapply (A_uwbodyF.amcR MCR RNG Q mc1 F fc) with (spc := sp + -64) (D := D) (Sr := W + wnext) (n := whave - wnext)
    (src := firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs))
    (junk := firstn (Z.to_nat (whave - wnext)) jd);
    [ reflexivity | clear - SPR SPL; lia | clear - D0; lia | clear - DAM WR; lia | clear - WA0 WR; lia
    | clear - WAM WR WL; lia | clear - WR; lia | exact SRC1
    | rewrite length_firstn, length_skipn; clear - WR WL; lia | exact DA | clear - DW WR WL; lia
    | exact SHZ1 | exact RTc
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - SPL; lia
    | clear - SPH; lia | exact SZ0c
    | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - DAS WR; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - WAS WR WL; lia
    | exact RIMG | exact RSTKW | exact RSR1 | exact RDD1 | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DA1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1.
  rewrite ?E64 in MU1. rewrite N512 in MU1. rewrite <- ES' in MU1. change (Z.of_nat 512) with 512 in MU1.
  rewrite ret_pc_even by lia.
  (* carry the walk's facts across the call *)
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs) by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| disj0; clear - DAS WR SKB1 SKB2 SPL; lia]) end.
  assert (WG1 : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)])
    by (eapply rw_cells_transport; [exact WG| exact MU1| exact WM1| unhide SST; unhide SM; unhide DASS; disj0; clear - DASS WR SST LO SM SKB1 SKB2 SPL; lia]).
  assert (WGW1 : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WGW| exact MU1| exact WM1| unhide SST; unhide SM; unhide DASS; disj0; clear - DASS WR SST LO SM SKB1 SKB2 SPL; lia]).
  assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh)])
    by (eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| unhide PVA; unhide PVM; unhide DAPV; disj0; clear - DAPV WR PVA LO PVM SKB1 SKB2 SPL; lia]).
  assert (SC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)])
    by (eapply rw_cells_transport; [exact SC| exact MU1| exact WM1| unhide SST; unhide SM; unhide DASS; disj0; clear - DASS WR SST LO SM SKB1 SKB2 SPL; lia]).
  assert (SZP1 : u8ro psegs m1 SVP (repeat (Z_to_bv 8 0) 14))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZP| exact MU1| unhide SHPK; unhide PVM; disj0; clear - SVPB DAM WR SPL SHPK SKB1 SKB2; lia]).
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 897))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unhide SHSK; unhide PVM; disj0; clear - SVSB DAM WR SPL SHSK SKB1 SKB2; lia]).
  assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wnext) (firstn (Z.to_nat wnext) wbs)])
    by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| disj0; clear - DW WAS WAM WR WL SKB1 SKB2 SPL; lia]).
  assert (DB1 : rw_cells psegs m1 (D + (whave - wnext)) [CB (Z.to_nat wnext) (skipn (Z.to_nat (whave - wnext)) jd)])
    by (eapply rw_cells_transport; [exact DB| exact MU1| exact WM1| disj0; clear - DAS DAM WR SKB1 SKB2 SPL; lia]).
  assert (WSZ2 : shz0 psegs m1 W (Z.of_nat (length wbs)))
    by (unfold shz0, u8ro in *; eapply bytes_at_transport; [exact WSZ1| exact MU1| disj0; clear - SBW SHWK DAM WR SPL; lia]).
  assert (DSHZ2 : shz psegs m1 D whave) by (eapply shz_transport; [lia| lia| exact DSHZ1| exact MU1| disj0; clear - SBD SHDK DAM WR SPL; lia]).
  assert (ST1 : stk psegs m1 lo (sp + -64)) by (eapply A_uwbodyF.stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1)
    by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ mc1 m1 RTc MU1 WM1); intros xx Hxx; cbn [outside]; repeat split; try exact I;
        clear - Hxx LI LO DAI SKB1 WR; lia).
  pose proof (wmono_trans psegs _ _ _ WM WM1) as WM1'.
  assert (MU' : munch [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave); (L, L + 4)] m m1).
  { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU1]].
    unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & H4 & _).
    repeat split; try exact I; clear - H1 H2 H3 WR; lia. }
  assert (MUL' : munch [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave)] m m1).
  { eapply munch_trans; [exact MUL| eapply munch_weaken; [| exact MU1]].
    unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & _).
    repeat split; try exact I; clear - H1 H2 H3 WR; lia. }
  clear FR WG WGW ZS SC SZP SZS WA DB WSZ1 DSHZ1 ST RTc MU MUL MU0 WM WM1 MU1 DA MAPW SZ0c SRC1.
  rename FR1 into FR, WG1 into WG, WGW1 into WGW,ZS1 into ZS, SC1 into SC, SZP1 into SZP, SZS1 into SZS, ST1 into ST, RT1 into RTm,
    MU' into MU, MUL' into MUL, WM1' into WM.
  (* lb shadow(S + 76) via s4 ; bnez ; lwu a0 = whave ; lwu a2 = wnext ; ld a1 = window ; add a0,s6,a0 ; sub a0,a0,a2 ;
     jal __asan_memcpy *)
  sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  zstep. rewrite (zx32_lit whave) by lia. zstep. rewrite (zx32_lit wnext) by lia. zstep. zstep. zstep. zstep.
  rewrite ?(unsigned_lit whave) by lia. rewrite ?(unsigned_lit wnext) by lia.
  replace (D + whave - wnext) with (D + (whave - wnext)) by lia.
  (* __asan_memcpy(D + whave - wnext, W, wnext): the dictionary's second part *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => rename mc into mc2 end.
  assert (SRC2 : bytes_at psegs mc2 W (firstn (Z.to_nat wnext) wbs))
    by (destruct WA1 as ((_ & B) & _); cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B; exact B).
  pose proof (proj2 (stk_split psegs mc2 lo (sp + -64 - 4096) (sp + -64) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mc2 (sp + -64 - 4096) 4096)
    by (eapply A_uwbodyF.stk_mappedA; [exact STW| lia| lia| lia]).
  clear STW.
  assert (SHZ2 : 0 < wnext -> shz psegs mc2 W wnext /\ shz psegs mc2 (D + (whave - wnext)) wnext
                 /\ asan_win mc2 W wnext /\ asan_win mc2 (D + (whave - wnext)) wnext).
  { intros C0. split; [|split; [|split]].
    - eapply (A_uwbodyF.shz_sub mc2 W (Z.of_nat (length wbs))); [apply shz0_shz; [lia| lia| exact WSZ2]| lia| lia| lia| lia].
    - eapply (A_uwbodyF.shz_sub mc2 D whave); [exact DSHZ2| lia| lia| lia| lia].
    - eapply A_uwbodyF.asan_win_sub; [exact (A_uwbodyF.asan_win_wmono m mc2 _ _ WAW WM)| lia| lia| lia].
    - eapply A_uwbodyF.asan_win_sub; [exact (A_uwbodyF.asan_win_wmono m mc2 _ _ DAW WM)| lia| lia| lia]. }
  assert (RWS2 : 0 < wnext -> win_shad_rng RNG W wnext /\ win_shad_rng RNG (D + (whave - wnext)) wnext).
  { intros C0. split.
    - eapply A_uwbodyF.win_shad_rng_sub; [exact WWS| lia| lia| lia| lia].
    - eapply A_uwbodyF.win_shad_rng_sub; [exact DWS| lia| lia| lia| lia]. }
  assert (RDD2 : rng RNG (D + (whave - wnext)) wnext) by (eapply rng_sub; [exact DRN| lia| lia]).
  assert (RSR2 : rng RNG W wnext) by (eapply rng_sub; [exact WRN| lia| lia]).
  eapply (A_uwbodyF.amcR MCR RNG Q mc2 F fc) with (spc := sp + -64) (D := D + (whave - wnext)) (Sr := W) (n := wnext)
    (src := firstn (Z.to_nat wnext) wbs) (junk := skipn (Z.to_nat (whave - wnext)) jd);
    [ reflexivity | clear - SPR SPL; lia | clear - D0 WR; lia | clear - DAM WR; lia | clear - WA0; lia
    | clear - WAM WR WL; lia | clear - WR; lia | exact SRC2
    | rewrite length_firstn; clear - WR WL; lia | exact DB1 | clear - DW WR WL; lia
    | exact SHZ2 | exact RTm
    | exact MI1 | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - SPL; lia
    | clear - SPH; lia | exact SZ1
    | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - DAS WR; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - WAS WR WL; lia
    | exact RIMG | exact RSTKW | exact RSR2 | exact RDD2 | exact RWS2 | ].
  intros t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m2 DB2 MU2 WM2 SZ2 MI2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU2, SZ2.
  rewrite ?E64 in MU2. rewrite N512 in MU2. rewrite <- ES' in MU2. change (Z.of_nat 512) with 512 in MU2.
  rewrite ret_pc_even by lia.
  (* carry the walk's facts across the second call *)
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR2 : rw_cells psegs m2 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU2| exact WM2| disj0; clear - DAS WR SKB1 SKB2 SPL; lia]) end.
  assert (WG2 : rw_cells psegs m2 (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)])
    by (eapply rw_cells_transport; [exact WG| exact MU2| exact WM2|
          unhide SST; unhide SM; unhide DASS; disj0; clear - DASS WR SST LO SM SKB1 SKB2 SPL; lia]).
  assert (WGW2 : rw_cells psegs m2 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WGW| exact MU2| exact WM2|
          unhide SST; unhide SM; unhide DASS; disj0; clear - DASS WR SST LO SM SKB1 SKB2 SPL; lia]).
  assert (ZS2 : rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh)])
    by (eapply rw_cells_transport; [exact ZS| exact MU2| exact WM2|
          unhide PVA; unhide PVM; unhide DAPV; disj0; clear - DAPV WR PVA LO PVM SKB1 SKB2 SPL; lia]).
  assert (SC2 : rw_cells psegs m2 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)])
    by (eapply rw_cells_transport; [exact SC| exact MU2| exact WM2|
          unhide SST; unhide SM; unhide DASS; disj0; clear - DASS WR SST LO SM SKB1 SKB2 SPL; lia]).
  assert (SZP2 : u8ro psegs m2 SVP (repeat (Z_to_bv 8 0) 14))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZP| exact MU2|
          unhide SHPK; unhide PVM; disj0; clear - SVPB DAM WR SPL SHPK SKB1 SKB2; lia]).
  assert (SZS2 : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU2|
          unhide SHSK; unhide PVM; disj0; clear - SVSB DAM WR SPL SHSK SKB1 SKB2; lia]).
  assert (DA2 : rw_cells psegs m2 D [CB (Z.to_nat (whave - wnext)) (firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs))])
    by (eapply rw_cells_transport; [exact DA1| exact MU2| exact WM2| disj0; clear - DAS DAM WR SKB1 SKB2 SPL; lia]).
  assert (ST2 : stk psegs m2 lo (sp + -64)) by (eapply A_uwbodyF.stk_wmonoA; [exact ST| lia| exact WM2]).
  assert (SZ0' : u8ro psegs m2 SSTK (repeat (Z_to_bv 8 0) 512))
    by (unfold stk_shz0, shz0 in SZ2; rewrite ?E64 in SZ2; rewrite N512 in SZ2; rewrite <- ES' in SZ2; exact SZ2).
  pose proof (wmono_trans psegs _ _ _ WM WM2) as WM2'.
  assert (MU' : munch [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave); (L, L + 4)] m m2).
  { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]].
    unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & H4 & _).
    repeat split; try exact I; clear - H1 H2 H3 WR; lia. }
  assert (MUL' : munch [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave)] m m2).
  { eapply munch_trans; [exact MUL| eapply munch_weaken; [| exact MU2]].
    unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & _).
    repeat split; try exact I; clear - H1 H2 H3 WR; lia. }
  (* the dictionary after both copies *)
  assert (DD : rw_cells psegs m2 D [CB (Z.to_nat whave) (agd_dict whave wnext wbs)]).
  { unfold agd_dict.
    set (s1 := firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs)) in *.
    set (s2 := firstn (Z.to_nat wnext) wbs) in *.
    assert (L1 : length s1 = Z.to_nat (whave - wnext)) by (subst s1; rewrite length_firstn, length_skipn; lia).
    assert (L2 : length s2 = Z.to_nat wnext) by (subst s2; rewrite length_firstn; lia).
    replace (Z.to_nat whave) with (length (s1 ++ s2)) by (rewrite length_app; lia).
    apply cb_merge2.
    - rewrite L1. exact DA2.
    - rewrite L1, L2. rewrite Z2Nat.id by lia. exact DB2. }
  clear FR WG WGW ZS SC SZP SZS DA1 DB1 DA2 DB2 ST WSZ2 DSHZ2 RTm MU MUL WM WM2 MU2 MAPW SZ1 SZ2 SRC2 WA1 SHZ2 RWS2 MI MI1 SZ0.
  rename FR2 into FR, WG2 into WG, WGW2 into WGW,ZS2 into ZS, SC2 into SC, SZP2 into SZP, SZS2 into SZS, ST2 into ST,
    MU' into MU, MUL' into MUL, WM2' into WM, MI2 into MI, SZ0' into SZ0.
  (* mv a2,s5 : at A_IGD + 0x178 with a2 = dictLength *)
  zstep.
  assert (DSB : D + whave <= 2147450880 \/ 17594333495296 <= D \/ whave = 0) by (clear - DAM; lia).
  (* AT A_IGD + 0x178: beqz a2 (dictLength). lia splits every visible disjunction: hide those the tail does not need *)
  hide DAS. hide DW. hide WAS. hide SHWK. hide SHDK. hide DSB.
  all: (zstep; lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL; zify_cond KL end).
  all: try clear MU0.
  (*                speed, proof only: the dictLength path one step per sentence on its own goal (one 63 s u sentence
     before), the tails split, the post per premise shape *)
  2: assert (LN : L <> 0) by (clear - KL L0; arith_only; Z.div_mod_to_equations; lia).
  2: destruct (LPRE LN) as (LC & LSH & (LA0 & LAM & LAI & LAS & LAPV & LASS) & LW & LD & LRN & LRS).
  2: destruct (shz4_first m L ltac:(clear - LA0; lia) LSH) as (lk & LSHk & LKOK).
  2: clear LSH.
  2: rename LSHk into LSH.
  2: unfold AGD_RT_HI in LAI.
  2: unfold amem_rng, HIGHMEM_LO, SHB in LAM.
  2: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in LAS.
  2: pose proof (shadow_band L 4 ltac:(clear - LA0; lia) ltac:(lia) ltac:(clear - LAM; lia)) as SBL.
  2: assert (NL1 : 1 <= Z.of_nat (nshz L 4)) by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; assert (L / 8 <= (L + 4 - 1) / 8) by (apply Z.div_le_mono; lia); clear - LA0 H; lia).
  2: pose proof (sh_apart_stkF 64 L 4 sp ltac:(lia) ltac:(lia) ltac:(clear - LA0; lia) ltac:(lia) SP16 ltac:(clear - SPL; lia) ltac:(clear - LAS; lia)) as SHLK.
  2: replace (shadow_of (sp - 64 - 4096)) with SSTK in SHLK by (pose proof ESSTK as ES2; unfold id in ES2; rewrite ES2; f_equal; clear - SPR; lia).
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => assert (LC1 : rw_cells psegs mf L [C4 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact LC| exact MUL| exact WM| disj0; clear - LAS LD LAM SKB1 SKB2 SPL WR; lia]); assert (LSH1 : u8ro psegs mf (shadow_of L) [Z_to_bv 8 lk]) by (unfold u8ro in *; eapply bytes_at_transport; [exact LSH| exact MUL| unfold id in DSB; disj0; clear - SBL SHLK DSB SPL SKB1 SKB2 NL1; lia]) end.
  2: clear LC LSH SHLK.
  2: hide LAS.
  2: hide LAPV.
  2: hide LASS.
  2: hide LW.
  2: hide LD.
  2: hide LAM.
  2: sh_rd SZS 9.
  2: zstep.
  2: rewrite ?(sxb_small 0) by lia.
  2: zstep.
  2: if_false.
  2: zstep.
  2: zstep.
  2: rewrite ?(Z.mod_small L 18446744073709551616) by (unfold id in LAM; clear - LA0 LAM; lia).
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (RDL : ov_read_bytes psegs mm (wa (Z.shiftr L 3 + 2147450880)) 1 = Some [Z_to_bv 8 lk]) by (unfold u8ro, shadow_of, SHB in LSH1; pose proof (bytes_at_read psegs mm _ _ 0 1 LSH1 ltac:(lia) ltac:(cbn; lia)) as R; rewrite Z.add_0_r in R; exact R) end.
  2: unfold shadow_of, SHB in LRS.
  2: zstep.
  2: rewrite ?(sxb_small lk) by lia.
  2: zstep.
  2: rewrite ?(sx32_lit' whave) by lia.
  2: zstep.
  2: destruct LKOK as [LK0|(LK1 & LK2)].
  2: subst lk.
  2: if_false.
  3: brF_t K9.
  3: clear K9.
  3: zstep.
  3: zstep.
  3: zstep.
  3: rewrite ?land7_mod.
  3: pose proof (Z.mod_pos_bound L 8 ltac:(lia)) as LM8.
  3: brF_t_by K9 ltac:(rewrite !signed_small64 in K9 by lia; lia).
  3: clear K9.
  2: zstep.
  3: zstep.
  2: clear MUL.
  3: clear MUL.
  2: unhide LAS.
  3: unhide LAS.
  2: unhide LAPV.
  3: unhide LAPV.
  2: unhide LASS.
  3: unhide LASS.
  2: unhide LD.
  3: unhide LD.
  (*                speed: the *L store with the cell facts it does not touch hidden, carried across once *)
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(L, L + 4)] mc) as MUL4; pose proof (wmono_refl psegs mc) as WML4 end.
  2: hide FR. 2: hide WG. 2: hide WGW. 2: hide ZS. 2: hide SC. 2: try hide DA2. 2: try hide DD. 2: try hide SRC2.
  3: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(L, L + 4)] mc) as MUL4; pose proof (wmono_refl psegs mc) as WML4 end.
  3: hide FR. 3: hide WG. 3: hide WGW. 3: hide ZS. 3: hide SC. 3: try hide DA2. 3: try hide DD. 3: try hide SRC2.
  2: unhide LAM.
  3: unhide LAM.
  (*                speed: the placement facts only the re-carries need, hidden across the store *)
  2: hide LAS. 2: hide LAPV. 2: hide LASS. 2: hide LD. 2: try hide WAM. 2: try hide DAM.
  3: hide LAS. 3: hide LAPV. 3: hide LASS. 3: hide LD. 3: try hide WAM. 3: try hide DAM.
  (*               (     margin): the shadow facts the *L store does not touch, hidden across it and re-carried once
     below (bytes_at_transport over MUL4) *)
  2: hide SZ0. 2: hide SZP. 2: hide SZS.
  3: hide SZ0. 3: hide SZP. 3: hide SZS.
  2: zstep.
  3: zstep.
  2: unhide LAS. 2: unhide LAPV. 2: unhide LASS. 2: unhide LD. 2: try unhide WAM. 2: try unhide DAM.
  3: unhide LAS. 3: unhide LAPV. 3: unhide LASS. 3: unhide LD. 3: try unhide WAM. 3: try unhide DAM.
  2: retr1 FR MUL4 WML4. 2: retr1 WG MUL4 WML4. 2: retr1 WGW MUL4 WML4. 2: retr1 ZS MUL4 WML4. 2: retr1 SC MUL4 WML4. 2: try retr1 DA2 MUL4 WML4. 2: try retr1 DD MUL4 WML4.
  2: unhide SZ0. 2: unfold u8ro in SZ0. 2: eapply bytes_at_transport in SZ0; [| exact MUL4 | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
  2: unhide SZP. 2: unfold u8ro in SZP. 2: eapply bytes_at_transport in SZP; [| exact MUL4 | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
  2: unhide SZS. 2: unfold u8ro in SZS. 2: eapply bytes_at_transport in SZS; [| exact MUL4 | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
  2: clear MUL4 WML4.
  3: retr1 FR MUL4 WML4. 3: retr1 WG MUL4 WML4. 3: retr1 WGW MUL4 WML4. 3: retr1 ZS MUL4 WML4. 3: retr1 SC MUL4 WML4. 3: try retr1 DA2 MUL4 WML4. 3: try retr1 DD MUL4 WML4.
  3: unhide SZ0. 3: unfold u8ro in SZ0. 3: eapply bytes_at_transport in SZ0; [| exact MUL4 | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
  3: unhide SZP. 3: unfold u8ro in SZP. 3: eapply bytes_at_transport in SZP; [| exact MUL4 | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
  3: unhide SZS. 3: unfold u8ro in SZS. 3: eapply bytes_at_transport in SZS; [| exact MUL4 | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
  3: clear MUL4 WML4.
  2: hide LAS.
  3: hide LAS.
  2: hide LAPV.
  3: hide LAPV.
  2: hide LASS.
  3: hide LASS.
  2: hide LD.
  3: hide LD.
  2: hide LAM.
  3: hide LAM.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: release_frame FR ST sp.
  3: release_frame FR ST sp.
  2: zstep.
  3: zstep.
  2: apply evtF_done.
  3: apply evtF_done.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: release_frame FR ST sp.
  1: zstep.
  1: apply evtF_done.
  (*                 the post, one sentence per premise shape of K (the alternatives are the 11-15 ones) *)
  all: unfold agd_K in K.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) => eapply K end.
  all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.munch _ _ _ => exact MU | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.wmono _ _ _ => exact WM | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv _ _ => exact MI end).
  all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.stk _ _ _ _ => exact ST | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells _ _ (_ + 76) _ => exact WG | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells _ _ (_ + 88) _ => exact WGW end).
  all: try (lazymatch goal with |- rt_cellsA ?mf => first [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MUX WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 LAI; lia | clear - Hxx LI LO SKB1 KL L0; arith_only; Z.div_mod_to_equations; lia ] | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MU WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 DAI WR LAI; lia | clear - Hxx LI LO SKB1 DAI WR KL L0; arith_only; Z.div_mod_to_equations; lia ] | (*           r2 fix: the paths that leave the length cell alone (munch_lo keeps [0, floor), which a NULL L would overlap): the munch facts without L *) apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MUL WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 DAI WR; lia | clear - Hxx LI LO SKB1 DAI WR KD D0; arith_only; Z.div_mod_to_equations; lia ] | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MU0 WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; clear - Hxx LI LO SKB1; lia | apply (rt_cellsA_munch_img _ m mf RT MUX WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 LAI; lia | clear - Hxx LI LO SKB1 KL L0; arith_only; Z.div_mod_to_equations; lia ] | apply (rt_cellsA_munch_img _ m mf RT MU WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 WR WL WLB DAI LAI; lia | clear - Hxx LI LO SKB1 WR WL WLB DAI KL L0; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KD D0 LAI; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KD D0 KL L0; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KW KL L0; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KW LAI; arith_only; Z.div_mod_to_equations; lia ] ] end).
  all: try (lazymatch goal with |- stk_shz0 _ _ _ _ => eapply (stk_shz0_u8ro _ _ SSTK); [ clear - SP16; arith_only; Z.div_mod_to_equations; lia | clear - SPL; lia | pose proof ESSTK as ES2; unfold id in ES2; rewrite ES2; f_equal; clear - SPR; lia | exact SZ0 ] end).
  all: try (lazymatch goal with |- alfA_live _ _ _ _ _ _ => refine (conj ZS (conj SC (conj _ (conj _ (conj ZA (conj ZF MR)))))); [ unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP | unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS ] end).
  all: try (lazymatch goal with |- _ <> 0 -> 0 < _ -> _ => first [ intros _ _; exact DD | intros HD _; exfalso; apply HD; clear - KD D0; arith_only; Z.div_mod_to_equations; lia | intros _ HW; exfalso; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2F.sx32_small whave) in KW by lia; clear - KW HW WR; arith_only; Z.div_mod_to_equations; lia ] end).
  all: try (lazymatch goal with |- _ <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells _ _ _ _ => first [ intros _; exact LC1 | intros HL; exfalso; apply HL; clear - KL L0; arith_only; Z.div_mod_to_equations; lia ] end).
Qed.

(**               speed edition (                  ,     ENGINE-QED; proof only): agdA_ok's walk after
    inflateStateCheck (the dictionary / whave split, the NULL-dictionary and whave = 0 paths, the copy path by agdA_copy,
    the dictLength paths and the posts), cut out of agdA_ok at that point (statement generated from the walk's context
    there:                ) so that its kernel check is a Qed of its own; the spent shadow-read facts and the GOT / SHB
    cells are left out *)
Lemma agdA_tail : forall (MCR : CalleeR6a.asan_memcpy_run6aR)
    (RNG : footprint)
    (F : bvmap 5 word)
    (fc : bv 32)
    (sp lo pv S D L : Z)
    (Q : machine_state -> Prop)
    (m : word -> option byte)
    (zah zfh mode whave wnext W dl : Z)
    (wbs jd : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (LO : lo + 64 + 4096 <= sp)
    (SP16 : sp mod 16 = 0)
    (SPH : sp <= 2 ^ 47)
    (SPL : 17594333495296 <= sp + -64 - 4096)
    (PV0 : 0 < pv)
    (PV8 : pv mod 8 = 0)
    (PVM : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
    (PVA : id (pv + 112 <= lo \/ sp <= pv))
    (PI : AddrA.img_hi <= pv)
    (S0 : 0 < S)
    (S8 : S mod 8 = 0)
    (SM : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
    (SST : id (S + 7176 <= lo \/ sp <= S))
    (SI : AddrA.img_hi <= S)
    (SPV : id (pv + 112 <= S \/ S + 7176 <= pv))
    (LI : AddrA.img_hi <= lo)
    (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
    (RSTK : rng RNG (sp + -64 - 4096) (64 + 4096))
    (RPV : rng RNG pv 112)
    (SVP : Z)
    (RPVS : rng RNG SVP 14)
    (RS : rng RNG S 7176)
    (SVS : Z)
    (RSS : rng RNG SVS 897)
    (m1 : word -> option byte)
    (MI : mem_inv psegs m1)
    (RT : rt_cellsA m)
    (SSTK : Z)
    (SZ0 : u8ro psegs m1 SSTK (repeat (Z_to_bv 8 0) 512))
    (SZP : u8ro psegs m1 SVP (repeat (Z_to_bv 8 0) 14))
    (SZS : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 897))
    (ZA : 0 < zah < 2 ^ 64)
    (ZF : 0 < zfh < 2 ^ 64)
    (MR : 16180 <= mode <= 16211)
    (WR : 0 <= wnext <= whave)
    (WL : whave <= Z.of_nat (length wbs))
    (WLB : Z.of_nat (length wbs) <= 32768)
    (D0 : 0 <= D < 2 ^ 64)
    (L0 : 0 <= L < 2 ^ 64)
    (WGRP : id (0 < whave -> rw_cells psegs m W [CB (length wbs) wbs] /\ agd_apart sp pv S W (Z.of_nat (length wbs)) /\ shz0 psegs m W (Z.of_nat (length wbs)) /\ asan_win m W (Z.of_nat (length wbs)) /\ rng RNG W (Z.of_nat (length wbs)) /\ win_shad_rng RNG W (Z.of_nat (length wbs))))
    (DPRE : id (D <> 0 -> 0 < whave -> rw_cells psegs m D [CB (Z.to_nat whave) jd] /\ agd_apart sp pv S D whave /\ (D + whave <= W \/ W + Z.of_nat (length wbs) <= D) /\ shz psegs m D whave /\ asan_win m D whave /\ rng RNG D whave /\ win_shad_rng RNG D whave))
    (LPRE : id (L <> 0 -> rw_cells psegs m L [C4 (Z_to_bv 64 dl)] /\ shz psegs m L 4 /\ agd_apart sp pv S L 4 /\ (0 < whave -> L + 4 <= W \/ W + Z.of_nat (length wbs) <= L) /\ (L + 4 <= D \/ D + whave <= L) /\ rng RNG L 4 /\ rng RNG (shadow_of L) 1))
    (K : agd_K Q F fc sp lo pv S D L whave wnext W zah zfh mode SSTK m wbs x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
    (NSTK : Z.of_nat (nshz (sp + -64 - 4096) 4096) = 512)
    (ESTK : shadow_of (sp + -64) = SSTK + 512)
    (SKB1 : 2147450880 <= SSTK)
    (SKB2 : SSTK + 512 <= 17594333495296)
    (N512 : nshz (sp + -64 - 4096) 4096 = 512%nat)
    (SHPK : id (SVP + 14 <= SSTK \/ SSTK + 512 <= SVP))
    (SHSK : id (SVS + 897 <= SSTK \/ SSTK + 512 <= SVS))
    (ESSTK : id (SSTK = shadow_of (sp + -64 - 4096)))
    (LO0 : 0 <= lo)
    (SPR : 0 <= sp <= 2 ^ 47)
    (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
    (SR : 0 < S /\ S + 7176 <= 2 ^ 47)
    (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296)
    (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
    (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897)
    (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512)
    (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880))
    (ESVS : id (SVS = Z.shiftr S 3 + 2147450880))
    (MU : munch [(sp + -64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave); (L, L + 4)] m m1)
    (MUL : munch [(sp + -64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave)] m m1)
    (MU0 : munch [(sp + -64 - 4096, sp)] m m1)
    (MUX : munch [(sp + -64 - 4096, sp); (SSTK, SSTK + 512); (L, L + 4)] m m1)
    (WM : wmono psegs m m1)
    (ST : stk psegs m1 lo (sp + -64))
    (junk : list byte)
    (FR : rw_cells psegs m1 (sp + -64) [C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    (ZS : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh)])
    (SC : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)])
    (WG : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)])
    (WGW : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]),
  evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 D)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty) (Some (Z_to_bv 64 (S + 76))) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVS + 9))) TEmpty) (Some (Z_to_bv 64 L)) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -64))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some x30) TEmpty))))) F (if bv_eqb (Z_to_bv 64 D) (Z_to_bv 64 0) then Z_to_bv 64 (AddrA.f_inflateGetDictionary + 0x178) else Z_to_bv 64 (AddrA.f_inflateGetDictionary + 0xf8)) fc None m1 (seg_rom psegs)).
Proof.
  intros MCR RNG F fc sp lo pv S D L Q m zah zfh mode whave wnext W dl wbs jd x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m1 MI RT SSTK SZ0 SZP SZS ZA ZF MR WR WL WLB D0 L0 WGRP DPRE LPRE K NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU MUL MU0 MUX WM ST junk FR ZS SC WG WGW.
  let p0 := eval vm_compute in (AddrA.f_inflateGetDictionary + 0x178) in change (AddrA.f_inflateGetDictionary + 0x178) with p0.
  let p1 := eval vm_compute in (AddrA.f_inflateGetDictionary + 0xf8) in change (AddrA.f_inflateGetDictionary + 0xf8) with p1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KD; zify_cond KD end.
  (* dictionary non-NULL: lw a4 = whave ; beqz a4 *)
  2: (zstep; zstep; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2F.sx32_small whave) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KW; zify_cond KW end).
  (* goals: dictionary NULL ; whave = 0 ; both nonzero (the copies). *)
  3: {
  exact (agdA_copy MCR RNG F fc sp lo pv S D L Q m zah zfh mode whave wnext W dl wbs jd x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m1 MI RT SSTK SZ0 SZP SZS ZA ZF MR WR WL WLB D0 L0 WGRP DPRE LPRE K NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU MUL MU0 MUX WM ST junk FR ZS SC WG WGW KD KW).
  }
  (* the two paths without copies, at A_IGD + 0x178 too *)
  all: first
    [ assert (DSB : D + whave <= 2147450880 \/ 17594333495296 <= D \/ whave = 0)
        by (clear - KD D0 WR WL WLB; arith_only; Z.div_mod_to_equations; lia)
    | assert (DSB : D + whave <= 2147450880 \/ 17594333495296 <= D \/ whave = 0)
        by (rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2F.sx32_small whave) in KW by lia; clear - KW WR; arith_only; Z.div_mod_to_equations; lia) ].
  all: hide DSB.
  all: (zstep; lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL; zify_cond KL end).
  all: try clear MU0.
  (*                speed, proof only: as block 1. Goals here: 1 SMALL, 2 BIG, 3 SMALL, 4 BIG (beqz dictLength taken
     first); BIG on 4 first, then on 2, then SMALL on 1 and on 4 (the second SMALL after the splits) *)
  4: assert (LN : L <> 0) by (clear - KL L0; arith_only; Z.div_mod_to_equations; lia).
  4: destruct (LPRE LN) as (LC & LSH & (LA0 & LAM & LAI & LAS & LAPV & LASS) & LW & LD & LRN & LRS).
  4: destruct (shz4_first m L ltac:(clear - LA0; lia) LSH) as (lk & LSHk & LKOK).
  4: clear LSH.
  4: rename LSHk into LSH.
  4: unfold AGD_RT_HI in LAI.
  4: unfold amem_rng, HIGHMEM_LO, SHB in LAM.
  4: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in LAS.
  4: pose proof (shadow_band L 4 ltac:(clear - LA0; lia) ltac:(lia) ltac:(clear - LAM; lia)) as SBL.
  4: assert (NL1 : 1 <= Z.of_nat (nshz L 4)) by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; assert (L / 8 <= (L + 4 - 1) / 8) by (apply Z.div_le_mono; lia); clear - LA0 H; lia).
  4: pose proof (sh_apart_stkF 64 L 4 sp ltac:(lia) ltac:(lia) ltac:(clear - LA0; lia) ltac:(lia) SP16 ltac:(clear - SPL; lia) ltac:(clear - LAS; lia)) as SHLK.
  4: replace (shadow_of (sp - 64 - 4096)) with SSTK in SHLK by (pose proof ESSTK as ES2; unfold id in ES2; rewrite ES2; f_equal; clear - SPR; lia).
  4: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => assert (LC1 : rw_cells psegs mf L [C4 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact LC| exact MUL| exact WM| disj0; clear - LAS LD LAM SKB1 SKB2 SPL WR; lia]); assert (LSH1 : u8ro psegs mf (shadow_of L) [Z_to_bv 8 lk]) by (unfold u8ro in *; eapply bytes_at_transport; [exact LSH| exact MUL| unfold id in DSB; disj0; clear - SBL SHLK DSB SPL SKB1 SKB2 NL1; lia]) end.
  4: clear LC LSH SHLK.
  4: hide LAS.
  4: hide LAPV.
  4: hide LASS.
  4: hide LW.
  4: hide LD.
  4: hide LAM.
  4: sh_rd SZS 9.
  4: zstep.
  4: rewrite ?(sxb_small 0) by lia.
  4: zstep.
  4: if_false.
  4: zstep.
  4: zstep.
  4: rewrite ?(Z.mod_small L 18446744073709551616) by (unfold id in LAM; clear - LA0 LAM; lia).
  4: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (RDL : ov_read_bytes psegs mm (wa (Z.shiftr L 3 + 2147450880)) 1 = Some [Z_to_bv 8 lk]) by (unfold u8ro, shadow_of, SHB in LSH1; pose proof (bytes_at_read psegs mm _ _ 0 1 LSH1 ltac:(lia) ltac:(cbn; lia)) as R; rewrite Z.add_0_r in R; exact R) end.
  4: unfold shadow_of, SHB in LRS.
  4: zstep.
  4: rewrite ?(sxb_small lk) by lia.
  4: zstep.
  4: rewrite ?(sx32_lit' whave) by lia.
  4: zstep.
  4: destruct LKOK as [LK0|(LK1 & LK2)].
  4: subst lk.
  4: if_false.
  5: brF_t K9.
  5: clear K9.
  5: zstep.
  5: zstep.
  5: zstep.
  5: rewrite ?land7_mod.
  5: pose proof (Z.mod_pos_bound L 8 ltac:(lia)) as LM8.
  5: brF_t_by K9 ltac:(rewrite !signed_small64 in K9 by lia; lia).
  5: clear K9.
  4: zstep.
  5: zstep.
  4: clear MUL.
  5: clear MUL.
  4: unhide LAS.
  5: unhide LAS.
  4: unhide LAPV.
  5: unhide LAPV.
  4: unhide LASS.
  5: unhide LASS.
  4: unhide LD.
  5: unhide LD.
  (*                speed: the *L store with the cell facts it does not touch hidden, carried across once *)
  4: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(L, L + 4)] mc) as MUL4; pose proof (wmono_refl psegs mc) as WML4 end.
  4: hide FR. 4: hide WG. 4: hide WGW. 4: hide ZS. 4: hide SC. 4: try hide DA2. 4: try hide DD. 4: try hide SRC2.
  5: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(L, L + 4)] mc) as MUL4; pose proof (wmono_refl psegs mc) as WML4 end.
  5: hide FR. 5: hide WG. 5: hide WGW. 5: hide ZS. 5: hide SC. 5: try hide DA2. 5: try hide DD. 5: try hide SRC2.
  4: unhide LAM.
  5: unhide LAM.
  (*                speed: the placement facts only the re-carries need, hidden across the store *)
  4: hide LAS. 4: hide LAPV. 4: hide LASS. 4: hide LD. 4: try hide WAM. 4: try hide DAM.
  5: hide LAS. 5: hide LAPV. 5: hide LASS. 5: hide LD. 5: try hide WAM. 5: try hide DAM.
  4: zstep.
  5: zstep.
  4: unhide LAS. 4: unhide LAPV. 4: unhide LASS. 4: unhide LD. 4: try unhide WAM. 4: try unhide DAM.
  5: unhide LAS. 5: unhide LAPV. 5: unhide LASS. 5: unhide LD. 5: try unhide WAM. 5: try unhide DAM.
  4: retr1 FR MUL4 WML4. 4: retr1 WG MUL4 WML4. 4: retr1 WGW MUL4 WML4. 4: retr1 ZS MUL4 WML4. 4: retr1 SC MUL4 WML4. 4: try retr1 DA2 MUL4 WML4. 4: try retr1 DD MUL4 WML4.
  4: clear MUL4 WML4.
  5: retr1 FR MUL4 WML4. 5: retr1 WG MUL4 WML4. 5: retr1 WGW MUL4 WML4. 5: retr1 ZS MUL4 WML4. 5: retr1 SC MUL4 WML4. 5: try retr1 DA2 MUL4 WML4. 5: try retr1 DD MUL4 WML4.
  5: clear MUL4 WML4.
  4: hide LAS.
  5: hide LAS.
  4: hide LAPV.
  5: hide LAPV.
  4: hide LASS.
  5: hide LASS.
  4: hide LD.
  5: hide LD.
  4: hide LAM.
  5: hide LAM.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: zstep.
  5: zstep.
  4: release_frame FR ST sp.
  5: release_frame FR ST sp.
  4: zstep.
  5: zstep.
  4: apply evtF_done.
  5: apply evtF_done.
  2: assert (LN : L <> 0) by (clear - KL L0; arith_only; Z.div_mod_to_equations; lia).
  2: destruct (LPRE LN) as (LC & LSH & (LA0 & LAM & LAI & LAS & LAPV & LASS) & LW & LD & LRN & LRS).
  2: destruct (shz4_first m L ltac:(clear - LA0; lia) LSH) as (lk & LSHk & LKOK).
  2: clear LSH.
  2: rename LSHk into LSH.
  2: unfold AGD_RT_HI in LAI.
  2: unfold amem_rng, HIGHMEM_LO, SHB in LAM.
  2: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in LAS.
  2: pose proof (shadow_band L 4 ltac:(clear - LA0; lia) ltac:(lia) ltac:(clear - LAM; lia)) as SBL.
  2: assert (NL1 : 1 <= Z.of_nat (nshz L 4)) by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; assert (L / 8 <= (L + 4 - 1) / 8) by (apply Z.div_le_mono; lia); clear - LA0 H; lia).
  2: pose proof (sh_apart_stkF 64 L 4 sp ltac:(lia) ltac:(lia) ltac:(clear - LA0; lia) ltac:(lia) SP16 ltac:(clear - SPL; lia) ltac:(clear - LAS; lia)) as SHLK.
  2: replace (shadow_of (sp - 64 - 4096)) with SSTK in SHLK by (pose proof ESSTK as ES2; unfold id in ES2; rewrite ES2; f_equal; clear - SPR; lia).
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => assert (LC1 : rw_cells psegs mf L [C4 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact LC| exact MUL| exact WM| disj0; clear - LAS LD LAM SKB1 SKB2 SPL WR; lia]); assert (LSH1 : u8ro psegs mf (shadow_of L) [Z_to_bv 8 lk]) by (unfold u8ro in *; eapply bytes_at_transport; [exact LSH| exact MUL| unfold id in DSB; disj0; clear - SBL SHLK DSB SPL SKB1 SKB2 NL1; lia]) end.
  2: clear LC LSH SHLK.
  2: hide LAS.
  2: hide LAPV.
  2: hide LASS.
  2: hide LW.
  2: hide LD.
  2: hide LAM.
  2: sh_rd SZS 9.
  2: zstep.
  2: rewrite ?(sxb_small 0) by lia.
  2: zstep.
  2: if_false.
  2: zstep.
  2: zstep.
  2: rewrite ?(Z.mod_small L 18446744073709551616) by (unfold id in LAM; clear - LA0 LAM; lia).
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (RDL : ov_read_bytes psegs mm (wa (Z.shiftr L 3 + 2147450880)) 1 = Some [Z_to_bv 8 lk]) by (unfold u8ro, shadow_of, SHB in LSH1; pose proof (bytes_at_read psegs mm _ _ 0 1 LSH1 ltac:(lia) ltac:(cbn; lia)) as R; rewrite Z.add_0_r in R; exact R) end.
  2: unfold shadow_of, SHB in LRS.
  2: zstep.
  2: rewrite ?(sxb_small lk) by lia.
  2: zstep.
  2: rewrite ?(sx32_lit' whave) by lia.
  2: zstep.
  2: destruct LKOK as [LK0|(LK1 & LK2)].
  2: subst lk.
  2: if_false.
  3: brF_t K9.
  3: clear K9.
  3: zstep.
  3: zstep.
  3: zstep.
  3: rewrite ?land7_mod.
  3: pose proof (Z.mod_pos_bound L 8 ltac:(lia)) as LM8.
  3: brF_t_by K9 ltac:(rewrite !signed_small64 in K9 by lia; lia).
  3: clear K9.
  2: zstep.
  3: zstep.
  2: clear MUL.
  3: clear MUL.
  2: unhide LAS.
  3: unhide LAS.
  2: unhide LAPV.
  3: unhide LAPV.
  2: unhide LASS.
  3: unhide LASS.
  2: unhide LD.
  3: unhide LD.
  (*                speed: the *L store with the cell facts it does not touch hidden, carried across once *)
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(L, L + 4)] mc) as MUL4; pose proof (wmono_refl psegs mc) as WML4 end.
  2: hide FR. 2: hide WG. 2: hide WGW. 2: hide ZS. 2: hide SC. 2: try hide DA2. 2: try hide DD. 2: try hide SRC2.
  3: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(L, L + 4)] mc) as MUL4; pose proof (wmono_refl psegs mc) as WML4 end.
  3: hide FR. 3: hide WG. 3: hide WGW. 3: hide ZS. 3: hide SC. 3: try hide DA2. 3: try hide DD. 3: try hide SRC2.
  2: unhide LAM.
  3: unhide LAM.
  (*                speed: the placement facts only the re-carries need, hidden across the store *)
  2: hide LAS. 2: hide LAPV. 2: hide LASS. 2: hide LD. 2: try hide WAM. 2: try hide DAM.
  3: hide LAS. 3: hide LAPV. 3: hide LASS. 3: hide LD. 3: try hide WAM. 3: try hide DAM.
  2: zstep.
  3: zstep.
  2: unhide LAS. 2: unhide LAPV. 2: unhide LASS. 2: unhide LD. 2: try unhide WAM. 2: try unhide DAM.
  3: unhide LAS. 3: unhide LAPV. 3: unhide LASS. 3: unhide LD. 3: try unhide WAM. 3: try unhide DAM.
  2: retr1 FR MUL4 WML4. 2: retr1 WG MUL4 WML4. 2: retr1 WGW MUL4 WML4. 2: retr1 ZS MUL4 WML4. 2: retr1 SC MUL4 WML4. 2: try retr1 DA2 MUL4 WML4. 2: try retr1 DD MUL4 WML4.
  2: clear MUL4 WML4.
  3: retr1 FR MUL4 WML4. 3: retr1 WG MUL4 WML4. 3: retr1 WGW MUL4 WML4. 3: retr1 ZS MUL4 WML4. 3: retr1 SC MUL4 WML4. 3: try retr1 DA2 MUL4 WML4. 3: try retr1 DD MUL4 WML4.
  3: clear MUL4 WML4.
  2: hide LAS.
  3: hide LAS.
  2: hide LAPV.
  3: hide LAPV.
  2: hide LASS.
  3: hide LASS.
  2: hide LD.
  3: hide LD.
  2: hide LAM.
  3: hide LAM.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: zstep.
  3: zstep.
  2: release_frame FR ST sp.
  3: release_frame FR ST sp.
  2: zstep.
  3: zstep.
  2: apply evtF_done.
  3: apply evtF_done.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: release_frame FR ST sp.
  1: zstep.
  1: apply evtF_done.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: zstep.
  4: release_frame FR ST sp.
  4: zstep.
  4: apply evtF_done.
  (*                 the post, one sentence per premise shape of K (the alternatives are the 11-15 ones) *)
  all: unfold agd_K in K.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) => eapply K end.
  all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.munch _ _ _ => exact MU | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.wmono _ _ _ => exact WM | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv _ _ => exact MI end).
  all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.stk _ _ _ _ => exact ST | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells _ _ (_ + 76) _ => exact WG | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells _ _ (_ + 88) _ => exact WGW end).
  all: try (lazymatch goal with |- rt_cellsA ?mf => first [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MUX WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 LAI; lia | clear - Hxx LI LO SKB1 KL L0; arith_only; Z.div_mod_to_equations; lia ] | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MU WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 DAI WR LAI; lia | clear - Hxx LI LO SKB1 DAI WR KL L0; arith_only; Z.div_mod_to_equations; lia ] | (*           r2 fix: the paths that leave the length cell alone (munch_lo keeps [0, floor), which a NULL L would overlap): the munch facts without L *) apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MUL WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 DAI WR; lia | clear - Hxx LI LO SKB1 DAI WR KD D0; arith_only; Z.div_mod_to_equations; lia ] | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.rt_cellsA_munch_lo _ m mf RT MU0 WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; clear - Hxx LI LO SKB1; lia | apply (rt_cellsA_munch_img _ m mf RT MUX WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 LAI; lia | clear - Hxx LI LO SKB1 KL L0; arith_only; Z.div_mod_to_equations; lia ] | apply (rt_cellsA_munch_img _ m mf RT MU WM); intros xx Hxx; cbn [outside]; repeat split; try exact I; first [ clear - Hxx LI LO SKB1 WR WL WLB DAI LAI; lia | clear - Hxx LI LO SKB1 WR WL WLB DAI KL L0; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KD D0 LAI; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KD D0 KL L0; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KW KL L0; arith_only; Z.div_mod_to_equations; lia | clear - Hxx LI LO SKB1 WR WL WLB KW LAI; arith_only; Z.div_mod_to_equations; lia ] ] end).
  all: try (lazymatch goal with |- stk_shz0 _ _ _ _ => eapply (stk_shz0_u8ro _ _ SSTK); [ clear - SP16; arith_only; Z.div_mod_to_equations; lia | clear - SPL; lia | pose proof ESSTK as ES2; unfold id in ES2; rewrite ES2; f_equal; clear - SPR; lia | exact SZ0 ] end).
  all: try (lazymatch goal with |- alfA_live _ _ _ _ _ _ => refine (conj ZS (conj SC (conj _ (conj _ (conj ZA (conj ZF MR)))))); [ unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP | unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS ] end).
  all: try (lazymatch goal with |- _ <> 0 -> 0 < _ -> _ => first [ intros _ _; exact DD | intros HD _; exfalso; apply HD; clear - KD D0; arith_only; Z.div_mod_to_equations; lia | intros _ HW; exfalso; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2F.sx32_small whave) in KW by lia; clear - KW HW WR; arith_only; Z.div_mod_to_equations; lia ] end).
  all: try (lazymatch goal with |- _ <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells _ _ _ _ => first [ intros _; exact LC1 | intros HL; exfalso; apply HL; clear - KL L0; arith_only; Z.div_mod_to_equations; lia ] end).
Qed.

Lemma agdA_ok : agdA.
Proof.
  unfold agdA.
  intros MCR RNG F fc sp lo pv S D L Q m zah zfh mode whave wnext W dl wbs jd
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT SZ0 LIVE WG WGW WR WL WLB D0 L0 WGRP DPRE LPRE K.
  hide WGRP. hide DPRE. hide LPRE.   (*                speed: lia never case-splits on them *)
  destruct LIVE as (ZS & SC & SZP & SZS & ZA & ZF & MR).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IGD in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  (* the memcpy stack window's shadow, as an atom SSTK with its 512 bytes *)
  destruct (shStkF 64 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 64 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 64 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 64 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 64 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 64 - 4096))) by reflexivity. clearbody SSTK.
  rewrite ESTK in K.
  change (agd_K Q F fc sp lo pv S D L whave wnext W zah zfh mode SSTK m wbs
            x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) in K.   (*            K out of zstep's sight *)
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; arith_only; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; arith_only; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave); (L, L + 4)] m) as MU.
  pose proof (munch_refl [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (D, D + whave)] m) as MUL.
  pose proof (munch_refl [(sp - 64 - 4096, sp)] m) as MU0.
  pose proof (munch_refl [(sp - 64 - 4096, sp); (SSTK, SSTK + 512); (L, L + 4)] m) as MUX.
  pose proof (wmono_refl psegs m) as WM.
  hide SHPK. hide SHSK.
  (* PROLOGUE: the frame, the 7 saves, mv a4,a0 ; li a0,-2 ; beqz a4 *)
  zstep. carve_frame 64%nat ST.
  (*                speed, proof only: the 8 saves write only the frame: the other cell facts hidden across them and
     carried across once (retr1) over a fresh munch / wmono pair of just the frame *)
  pose proof (munch_refl [(sp + -64, sp)] m) as MUF. pose proof (wmono_refl psegs m) as WMF.
  hide ZS. hide SC. hide WG. hide WGW.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  retr1 ZS MUF WMF. retr1 SC MUF WMF. retr1 WG MUF WMF. retr1 WGW MUF WMF. clear MUF WMF.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* inflateStateCheck (A_irF's) *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  (* lbu shadow(pv + 56) again ; bnez ; ld a0 = state *)
  zstep. zstep. if_false. zstep.
  (* add s0,a0,76 ; srl s4 ; add s4 ; lb shadow(S + 76) ; bnez ; beqz a1 (dictionary) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  exact (agdA_tail MCR RNG F fc sp lo pv S D L Q m zah zfh mode whave wnext W dl wbs jd x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m1 MI RT SSTK SZ0 SZP SZS ZA ZF MR WR WL WLB D0 L0 WGRP DPRE LPRE K NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU MUL MU0 MUX WM ST junk FR ZS SC WG WGW).
Qed.
End Walk.
