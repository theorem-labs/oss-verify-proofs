(*                      (                 ;            's YES          , the     's word           /          ; api r2         ,
   ASAN+UBSAN pin             82286177, lps         ):                           , the AU twin of the 11-15 Both text below, by the shared
                  (                               +                , then               ).
   RETARGET r1: none.                wrote a .rt identical to the port: the text names no image value. 
   Its imports are all placed in       (no PROVISIONAL). *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate (the ASan librep instance, ZtRepA's laws r0,           ): the six LibRepA laws for the concrete trepA /
   tfpA (DUA/ZtRepA): TREP_FRAME_A, TREP_FP_A, TREP_ARENA_A, TREP_CELLS_A, TREP_BEGIN_A (at any header map: route 1
   leaves out the only conjunct that read HA with no header) and TREP_T_A. The port of unit-d's DU/ZtRepLawsU, with the
   client-wise frame (the agreement is promised below 2^64; every cell's own bounds put its bytes there). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Notation in_ablk3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3.
#[local] Notation lib_arenaA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA.

(** *** small facts *)
Lemma zof_ntonatA n : Z.of_nat (N.to_nat n) = Z.of_N n.
Proof. lia. Qed.
Lemma nth_error_firstn_inA {A} : forall (l : list A) n k x, nth_error l k = Some x -> (k < n)%nat -> In x (firstn n l).
Proof.
  induction l as [|y l IH]; intros n k x E L; [destruct k; discriminate E|].
  destruct n as [|n]; [lia|]. destruct k as [|k]; cbn in E |- *; [left; congruence| right; apply (IH n k x E); lia].
Qed.
Lemma sc_win_lib_arenaA : forall LA b, sc_win_blkA LA = Some b -> (4 <= length LA)%nat -> In b (lib_arenaA LA).
Proof.
  intros LA b E L. unfold sc_win_blkA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA in *.
  apply (nth_error_firstn_inA LA _ _ b E). lia.
Qed.
(** the same bytes in another cell split *)
Lemma rw_cells_resplitA : forall segs m A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  cells_size cs' = cells_size cs -> rw_cells segs m A cs'.
Proof. intros segs m A cs cs' [[WF BY] WR] WF' EB ES. split; [split; [exact WF'| rewrite EB; exact BY]| rewrite ES; exact WR]. Qed.
Lemma win_bytesA_length t : length (win_bytesA t) = N.to_nat DslZlib.SC_WIN.
Proof. unfold win_bytesA. rewrite length_map, length_seq. reflexivity. Qed.
Lemma zbytesA_size l : cells_size [zbytesA l] = length l.
Proof. unfold zbytesA. cbn [cells_size csize]. lia. Qed.

Lemma tfpA_of_range : forall t LA HA r x, In r (trep_rangesA t LA HA) -> fst r <= x < fst r + snd r -> tfpA t LA HA x.
Proof. intros t LA HA r x Hr Hx. right. exists r. auto. Qed.
Lemma head_rangeA_in : forall t LA HA e r, In e (DslZlib.zt_heads t) -> In r (head_rangesA HA e) -> In r (trep_rangesA t LA HA).
Proof.
  intros t LA HA e r He Hr. unfold trep_rangesA. apply in_or_app. right. apply in_or_app. right.
  apply in_flat_map. exists e. auto.
Qed.
Lemma view_rangeA_in : forall t LA HA e r, In e (DslZlib.zt_ibufs t) -> In r (view_rangesA HA t e) -> In r (trep_rangesA t LA HA).
Proof.
  intros t LA HA e r He Hr. unfold trep_rangesA. apply in_or_app. right. apply in_or_app. left.
  apply in_flat_map. exists e. auto.
Qed.

(** agreement on a set of ranges, below 2^64 *)
Definition agreeR (m m' : mem) (P : Z -> Prop) : Prop := forall x, 0 <= x < 2^64 -> P x -> m' (Mem.wa x) = m (Mem.wa x).

Ltac cleavesA tac := first [ assumption | lazymatch goal with |- _ /\ _ => split; [cleavesA tac| cleavesA tac] end | tac ].
Ltac cagreeA AG := eapply LibRepAP.rw_cells_keepA; [eassumption| intros ?x ?Hx0 ?Hx; apply AG; [exact Hx0|];
  cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia].
Ltac hsplitA H := repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.

(** *** one header: the frame and the arena step *)
Lemma obuf_cellsA_frame : forall m m' LA HA key o, obuf_cellsA m LA HA key o ->
  agreeR m m' (fun x => exists r, In r (obuf_rangeA HA key o) /\ fst r <= x < fst r + snd r) -> obuf_cellsA m' LA HA key o.
Proof.
  intros m m' LA HA key [l|] H AG; [| exact I].
  destruct H as (p & Hp & IA & RW & B). exists p. split; [exact Hp|]. split; [exact IA|]. split; [| exact B].
  eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx. rewrite zbytesA_size in Hx. apply AG; [exact Hx0|].
  exists (p, Z.of_nat (length l)). split; [unfold obuf_rangeA; rewrite Hp; left; reflexivity| cbn [fst snd]; lia].
Qed.

Lemma head_repA_frame : forall m m' LA HA e, head_repA m LA HA e ->
  agreeR m m' (fun x => exists r, In r (head_rangesA HA e) /\ fst r <= x < fst r + snd r) -> head_repA m' LA HA e.
Proof.
  intros m m' LA HA [id g] (Hid & (s & Hs & IA & GC) & OE & ON & OC) AG.
  assert (AGs : forall x, 0 <= x < 2^64 -> s <= x < s + 80 -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx0 Hx. apply AG; [exact Hx0|]. exists (s, Z.of_N SIZEOF_gz_header).
    unfold head_rangesA. rewrite Hs. split; [left; reflexivity| cbn [fst snd]; unfold SIZEOF_gz_header; lia]. }
  split; [exact Hid|]. split; [| split; [| split]].
  - exists s. split; [exact Hs|]. split; [exact IA|].
    destruct GC as (S0 & S8 & SB & ex & nm & cm & GC).
    split; [exact S0|]. split; [exact S8|]. split; [exact SB|]. exists ex, nm, cm.
    hsplitA GC. cleavesA ltac:(cagreeA AGs).
  - eapply obuf_cellsA_frame; [exact OE|]. intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. exists r. split; [| exact Hx].
    unfold head_rangesA. apply in_or_app; right. apply in_or_app; left. exact Hr.
  - eapply obuf_cellsA_frame; [exact ON|]. intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. exists r. split; [| exact Hx].
    unfold head_rangesA. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. exact Hr.
  - eapply obuf_cellsA_frame; [exact OC|]. intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. exists r. split; [| exact Hx].
    unfold head_rangesA. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hr.
Qed.

Lemma obuf_cellsA_cons : forall m LA HA key o blk, (3 <= length LA)%nat -> obuf_cellsA m LA HA key o ->
  obuf_cellsA m (blk :: LA) HA key o.
Proof.
  intros m LA HA key [l|] blk HL H; [| exact I].
  destruct H as (p & Hp & IA & RW). exists p. split; [exact Hp|]. split; [apply LibRepAP.in_lib_arenaA_cons; assumption| exact RW].
Qed.
Lemma head_repA_cons : forall m LA HA e blk, (3 <= length LA)%nat -> head_repA m LA HA e -> head_repA m (blk :: LA) HA e.
Proof.
  intros m LA HA [id g] blk HL (Hid & (s & Hs & IA & GC) & OE & ON & OC).
  split; [exact Hid|]. split; [exists s; split; [exact Hs| split; [apply LibRepAP.in_lib_arenaA_cons; assumption| exact GC]]|].
  split; [apply obuf_cellsA_cons; assumption|]. split; apply obuf_cellsA_cons; assumption.
Qed.

(** a header range lies in a library arena block *)
Lemma obuf_rangeA_arena : forall m LA HA key o r x, obuf_cellsA m LA HA key o -> In r (obuf_rangeA HA key o) ->
  fst r <= x < fst r + snd r -> in_ablk3 (lib_arenaA LA) x.
Proof.
  intros m LA HA key [l|] r x H Hr Hx; [| destruct Hr].
  destruct H as (p & Hp & IA & RW). unfold obuf_rangeA in Hr. rewrite Hp in Hr. destruct Hr as [<-|[]].
  eapply LibRepAP.in_lib_arenaA_bytes; [exact IA| cbn [fst snd] in Hx; exact Hx].
Qed.
Lemma head_rangeA_arena : forall m LA HA e r x, head_repA m LA HA e -> In r (head_rangesA HA e) ->
  fst r <= x < fst r + snd r -> in_ablk3 (lib_arenaA LA) x.
Proof.
  intros m LA HA [id g] r x (Hid & (s & Hs & IA & GC) & OE & ON & OC) Hr Hx.
  unfold head_rangesA in Hr. rewrite Hs in Hr.
  apply in_app_or in Hr. destruct Hr as [[<-|[]]|Hr].
  - eapply LibRepAP.in_lib_arenaA_bytes; [exact IA| cbn [fst snd] in Hx; exact Hx].
  - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_arena m LA HA _ _ r x OE Hr Hx)|].
    apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_arena m LA HA _ _ r x ON Hr Hx)|].
    exact (obuf_rangeA_arena m LA HA _ _ r x OC Hr Hx).
Qed.

(** *** one driver view *)
Lemma view_repA_frame : forall m m' LA HA t e, view_repA m LA HA t e ->
  agreeR m m' (fun x => exists r, In r (view_rangesA HA t e) /\ fst r <= x < fst r + snd r) -> view_repA m' LA HA t e.
Proof.
  intros m m' LA HA t [id b] (OE & ON & OC) AG.
  split; [| split].
  - eapply obuf_cellsA_frame; [exact OE|]. intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. exists r. split; [| exact Hx].
    unfold view_rangesA. apply in_or_app; left. exact Hr.
  - eapply obuf_cellsA_frame; [exact ON|]. intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. exists r. split; [| exact Hx].
    unfold view_rangesA. apply in_or_app; right. apply in_or_app; left. exact Hr.
  - eapply obuf_cellsA_frame; [exact OC|]. intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. exists r. split; [| exact Hx].
    unfold view_rangesA. apply in_or_app; right. apply in_or_app; right. exact Hr.
Qed.
Lemma view_repA_cons : forall m LA HA t e blk, (3 <= length LA)%nat -> view_repA m LA HA t e -> view_repA m (blk :: LA) HA t e.
Proof.
  intros m LA HA t [id b] blk HL (OE & ON & OC).
  split; [apply obuf_cellsA_cons; assumption|]. split; apply obuf_cellsA_cons; assumption.
Qed.
Lemma view_rangeA_arena : forall m LA HA t e r x, view_repA m LA HA t e -> In r (view_rangesA HA t e) ->
  fst r <= x < fst r + snd r -> in_ablk3 (lib_arenaA LA) x.
Proof.
  intros m LA HA t [id b] r x (OE & ON & OC) Hr Hx. unfold view_rangesA in Hr.
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_arena m LA HA _ _ r x OE Hr Hx)|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_arena m LA HA _ _ r x ON Hr Hx)|].
  exact (obuf_rangeA_arena m LA HA _ _ r x OC Hr Hx).
Qed.

(* ===================================================================== *)
(** ** The six laws                                                       *)
(* ===================================================================== *)
Theorem trepA_frame : LibRepA.TREP_FRAME_A trepA tfpA.
Proof.
  intros m m' t LA HA (IH & WR & HR & ND & VP & RA & IB & VR & NDV) KP.
  assert (AG : agreeR m m' (tfpA t LA HA)) by (intros x Hx0 Hx; exact (proj1 (KP x Hx0 Hx))).
  split; [| split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]]].
  - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL| exact REL]].
    eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx. apply AG; [exact Hx0|]. left. unfold LibRepA.ihdr_rangeA.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
  - destruct WR as (L4 & b & Eb & Sz & RW). split; [exact L4|]. exists b. split; [exact Eb|]. split; [exact Sz|].
    eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx. rewrite zbytesA_size, win_bytesA_length, zof_ntonatA in Hx.
    apply AG; [exact Hx0|]. apply (tfpA_of_range t LA HA (ArmStmtA.ab3_addr b + 16, Z.of_N DslZlib.SC_WIN));
      [unfold trep_rangesA; rewrite Eb; left; reflexivity| cbn [fst snd]; lia].
  - apply Forall_forall. intros e He. apply (head_repA_frame m m' LA HA e); [exact (proj1 (Forall_forall _ _) HR e He)|].
    intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. apply (tfpA_of_range t LA HA r x); [eapply head_rangeA_in; eassumption| exact Hx].
  - apply Forall_forall. intros e He. apply (view_repA_frame m m' LA HA t e); [exact (proj1 (Forall_forall _ _) VR e He)|].
    intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|]. apply (tfpA_of_range t LA HA r x); [eapply view_rangeA_in; eassumption| exact Hx].
Qed.

Theorem trepA_fp : LibRepA.TREP_FP_A trepA tfpA.
Proof.
  intros m t LA HA a (IH & WR & HR & ND & VP & RA & IB & VR & NDV) [Hi|(r & Hr & Ra)]; [left; exact Hi| right].
  unfold trep_rangesA in Hr. apply in_app_or in Hr. destruct Hr as [Hw|Hh].
  - destruct WR as (L4 & b & Eb & Sz & RW). rewrite Eb in Hw. destruct Hw as [<-|[]].
    exists b. split; [apply sc_win_lib_arenaA; assumption| cbn [fst snd] in Ra; lia].
  - apply in_app_or in Hh. destruct Hh as [Hv|Hh].
    + apply in_flat_map in Hv. destruct Hv as (e & He & Hr).
      eapply view_rangeA_arena; [exact (proj1 (Forall_forall _ _) VR e He)| exact Hr| exact Ra].
    + apply in_flat_map in Hh. destruct Hh as (e & He & Hr).
      eapply head_rangeA_arena; [exact (proj1 (Forall_forall _ _) HR e He)| exact Hr| exact Ra].
Qed.

Theorem trepA_cells : LibRepA.TREP_CELLS_A trepA.
Proof.
  intros m t LA HA (IH & _). destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
  eexists. split; [| exact RW]. reflexivity.
Qed.

Theorem trepA_t : LibRepA.TREP_T_A trepA.
Proof.
  intros m t t' LA HA (IH & WR & HR & ND & VP & RA & IB & VR & NDV) Ew Ei Eh Eb.
  assert (EWB : win_bytesA t' = win_bytesA t) by (unfold win_bytesA; rewrite Ew; reflexivity).
  assert (ER : trep_rangesA t' LA HA = trep_rangesA t LA HA) by (unfold trep_rangesA, view_rangesA; rewrite Eh, Eb; reflexivity).
  split; [| split; [| split; [rewrite Eh; exact HR| split; [rewrite Eh; exact ND| split; [rewrite Eb; exact VP|
    split; [rewrite ER; exact RA| split; [rewrite Eb, Eh; exact IB| split; [| rewrite Eb; exact NDV]]]]]]]].
  - unfold ihdr_repA, hviewA. rewrite Ei, Eh, Eb. exact IH.
  - unfold win_repA. rewrite EWB. exact WR.
  - unfold view_repA. rewrite Eb, Eh. exact VR.
Qed.

Theorem trepA_arena : LibRepA.TREP_ARENA_A trepA tfpA.
Proof.
  intros m t LA HA blk (IH & WR & HR & ND & VP & RA & IB & VR & NDV) HL.
  assert (L4 : (4 <= length LA)%nat) by exact (proj1 WR).
  assert (EW : sc_win_blkA (blk :: LA) = sc_win_blkA LA).
  { unfold sc_win_blkA. cbn [length]. replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. reflexivity. }
  assert (ER : trep_rangesA t (blk :: LA) HA = trep_rangesA t LA HA) by (unfold trep_rangesA; rewrite EW; reflexivity).
  split; [| intros a Ha; unfold tfpA in *; rewrite ER in Ha; exact Ha].
  unfold trepA. rewrite ER. split; [exact IH|].
  split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]].
  - destruct WR as (_ & b & Eb & Sz & RW). split; [cbn [length]; lia|]. exists b. rewrite EW. auto.
  - eapply Forall_impl; [| exact HR]. intros e He. apply head_repA_cons; assumption.
  - eapply Forall_impl; [| exact VR]. intros e He. apply view_repA_cons; assumption.
Qed.

(** at ANY header map: with no header and no view, nothing reads HA (route 1) *)
Theorem trepA_begin : LibRepA.TREP_BEGIN_A trepA.
Proof.
  intros m t p1 p2 p3 p4 A1 A2 A3 A4 HA Ei Eh Eb Ew IH WIN.
  split; [| split; [| split; [rewrite Eh; constructor| split; [rewrite Eh; constructor|
    split; [rewrite Eb; intros id b []| split]]]]].
  - exists 0, 0, 0, 0, 0, 0, 0, (repeat (Z_to_bv 8 0) 4). split; [| split; [reflexivity| rewrite Ei; reflexivity]].
    eapply rw_cells_resplitA; [exact IH| cbn; tauto| vm_compute; reflexivity| reflexivity].
  - split; [cbn [length]; lia|]. exists (p4, A4, 32784). split; [reflexivity|]. split; [reflexivity|].
    assert (WB : win_bytesA t = repeat 0 (Z.to_nat 32768)).
    { unfold win_bytesA. rewrite Ew.
      rewrite (map_ext _ (fun _ => 0) (fun i => arr_get_make (Z.of_N DslZlib.SC_WIN) 0 (Z.of_nat i))).
      rewrite map_const, length_seq. reflexivity. }
    unfold zbytesA. rewrite WB, repeat_length, map_repeat. exact WIN.
  - unfold trep_rangesA. rewrite Eh, Eb. cbn [flat_map app].
    intros i j a b NE Hi Hj. destruct i as [|i], j as [|j]; [lia| | |]; cbn in Hi, Hj;
      first [destruct j; discriminate Hj| destruct i; discriminate Hi].
  - split; [rewrite Eb; intros id b []|]. split; rewrite Eb; constructor.
Qed.
