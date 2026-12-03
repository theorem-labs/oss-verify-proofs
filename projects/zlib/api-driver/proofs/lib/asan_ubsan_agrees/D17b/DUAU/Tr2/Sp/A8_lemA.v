(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                      (                   ;                   ):                           , the AU twin of the 11-15
   code-free text Both/DUA/Sp/A8_lemA.v, as its own module under the 11-15 names (nkeepA, nkeep_*, librep_frameN and the
   TransportsNB section stay here, as in 11-15). The port_r2 copy compiles unchanged against      ; ONE     speed fix:
                   's CB 4096 size by vm_compute (cbn over the unary 4096 took 8.4 s u). addr-audit: 0x1000000 at dis_lowsh
   is a size (16 MiB of low shadow), one             row. *)
(* b6 DRAFT, UNBUILT: both twin of                  (template md5         ); made by                         *)
(* mmap-port (ASan arm 8 [def_header], r0 DRAFT           ): the allocation phase's helper layer, the ASan twin of
   DU/Sp/A8_lem (       ). Arm 8 writes into the arena blocks it granted itself (the header's fields, the extra
   buffer's bytes, the buffer pointers) between its reads and grants. Those blocks head the arena, inside lib_arenaA,
   so the librep over the grown arena cannot be framed across such a write; as on U, the arm carries the librep over
   the arena as it was before its first grant (A8_lem.lib_of_old) and regrows it by LR_ARENA / LR_VM:
   - [a8A_hcells]: the 80-byte gz_header struct field by field ([hcells_zeroA]: dsl_zalloc's zeroed 80 bytes);
     [cells_putA]: one field's store;
   - [nb_ivsA]: write intervals inside the payloads of the new blocks [pre];
   - the transports of A_minvA's Section Transports, for a footprint whose S pieces are new-block payloads instead of
     scratch payloads (A_minvA's lemmas read [scr_ivsA LA S], the three scratch blocks only);
   - [lib_of_oldA]: the librep over [pre ++ LA2] from the one over [LA2];
   - [minvo_close_nbA]: the opened invariant across a write into new blocks and the free stack. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** The gz_header struct (U's a8_hcells)                              *)
(* ===================================================================== *)
Definition z4bA : list byte := repeat (Z_to_bv 8 0) 4.
(** text, pad, time, xflags, os, extra, extra_len, extra_max, name, name_max, pad, comment, comm_max, hcrc, done, pad *)
Definition a8A_hcells (tx tm xf os ex el nz cz hc : Z) : list cell :=
  [C4 (wz tx); CB 4 z4bA; C8 (wz tm); C4 (wz xf); C4 (wz os); C8 (wz ex);
   C4 (wz el); C4 (wz 0); C8 (wz nz); C4 (wz 0); CB 4 z4bA; C8 (wz cz);
   C4 (wz 0); C4 (wz hc); C4 (wz 0); CB 4 z4bA].

Lemma a8A_hcells_size : forall tx tm xf os ex el nz cz hc, Z.of_nat (cells_size (a8A_hcells tx tm xf os ex el nz cz hc)) = 80.
Proof. intros. reflexivity. Qed.

Lemma le8_zeroA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8.
Proof. vm_compute. reflexivity. Qed.
Lemma le4_zeroA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4.
Proof. vm_compute. reflexivity. Qed.

Section Cells.
  Context {rc : runConstT}.

  (** dsl_zalloc's zeroed 80 bytes as the fields *)
  Lemma hcells_zeroA : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
    rw_cells psegs m p (a8A_hcells 0 0 0 0 0 0 0 0 0).
  Proof.
    intros m p H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | reflexivity].
    - unfold a8A_hcells, z4bA. cbn. repeat split; reflexivity.
    - unfold a8A_hcells, z4bA. cbn [cells_bytes cbytes]. rewrite !le8_zeroA, !le4_zeroA. cbn [repeat app]. reflexivity.
  Qed.

  (** one cell of a cell list, alone *)
  Lemma cells_getA : forall m A (pre : list cell) c post, rw_cells psegs m A (pre ++ c :: post) ->
    rw_cells psegs m (A + Z.of_nat (cells_size pre)) [c].
  Proof.
    intros m A pre c post H.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H) as [_ H2].
    change (c :: post) with ([c] ++ post) in H2.
    exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) H2)).
  Qed.

  (** one cell of a cell list rewritten in place: the rest rides through the write *)
  Lemma cells_putA : forall m m' A (pre : list cell) c c' post,
    rw_cells psegs m A (pre ++ c :: post) ->
    munch [(A + Z.of_nat (cells_size pre), A + Z.of_nat (cells_size pre) + Z.of_nat (csize c))] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells psegs m' A (pre ++ c' :: post).
  Proof.
    intros m m' A pre c c' post H MU WM HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) Hrest)
      as [_ Hpost].
    cbn [cells_size csize Nat.add] in Hpost. rewrite Nat.add_0_r in Hpost.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (c' :: post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [c'] post)).
      split; [exact HC|].
      cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, ES.
      eapply rw_cells_transport; [exact Hpost| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
  Qed.

  (** a run of cells of a list rewritten in place, the other pieces of the step missing the rest *)
  Lemma cells_putsWA : forall m m' A (pre mid mid' post : list cell) W,
    rw_cells psegs m A (pre ++ mid ++ post) -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W A (Z.of_nat (cells_size pre)) ->
    disjoint_from W (A + Z.of_nat (cells_size pre) + Z.of_nat (cells_size mid)) (Z.of_nat (cells_size post)) ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) mid' -> cells_size mid' = cells_size mid ->
    rw_cells psegs m' A (pre ++ mid' ++ post).
  Proof.
    intros m m' A pre mid mid' post W H MU WM D1 D2 HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (mid ++ post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ mid post) Hrest)
      as [_ Hpost].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (mid' ++ post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM| exact D1].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ mid' post)).
      split; [exact HC|]. rewrite ES.
      eapply rw_cells_transport; [exact Hpost| exact MU| exact WM| exact D2].
  Qed.

  (** the same across a step whose other pieces miss the rest of the list *)
  Lemma cells_putWA : forall m m' A (pre : list cell) c c' post W,
    rw_cells psegs m A (pre ++ c :: post) -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W A (Z.of_nat (cells_size pre)) ->
    disjoint_from W (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) (Z.of_nat (cells_size post)) ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells psegs m' A (pre ++ c' :: post).
  Proof.
    intros m m' A pre c c' post W H MU WM D1 D2 HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) Hrest)
      as [_ Hpost].
    cbn [cells_size csize Nat.add] in Hpost. rewrite Nat.add_0_r in Hpost.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (c' :: post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM| exact D1].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [c'] post)).
      split; [exact HC|].
      cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, ES.
      eapply rw_cells_transport; [exact Hpost| exact MU| exact WM| exact D2].
  Qed.
End Cells.

(** the last four blocks of a list are the last four of any suffix at least four long *)
Lemma last4_inA : forall {T} (LA0 pre LA2 : list T) a b c e, LA0 ++ [a; b; c; e] = pre ++ LA2 -> (4 <= length LA2)%nat ->
  In a LA2 /\ In b LA2 /\ In c LA2 /\ In e LA2.
Proof.
  intros T LA0 pre LA2 a b c e E L4.
  set (k := (length LA2 - 4)%nat).
  assert (S2 : skipn k LA2 = [a; b; c; e]).
  { assert (LE : length LA0 = (length pre + k)%nat).
    { pose proof (f_equal (@length T) E) as X. rewrite !length_app in X. cbn [length] in X. subst k. lia. }
    pose proof (f_equal (skipn (length LA0)) E) as X. rewrite skipn_app, Nat.sub_diag, skipn_all in X.
    cbn [skipn app] in X. rewrite LE, skipn_app in X. rewrite (skipn_all2 pre) in X by lia.
    replace (length pre + k - length pre)%nat with k in X by lia. cbn [app] in X. symmetry. exact X. }
  assert (IN : forall x, In x [a; b; c; e] -> In x LA2).
  { intros x Hx. rewrite <- S2 in Hx. rewrite <- (firstn_skipn k LA2). apply in_or_app. right. exact Hx. }
  repeat split; apply IN; cbn; tauto.
Qed.

(** the heap list of a grown arena is a permutation of the old one with the block in front *)
Lemma LBa_cons_permA : forall F (b : ablk3) L LBL, Permutation (LBa F (b :: L) LBL) (to_ablock b :: LBa F L LBL).
Proof.
  intros F b L LBL. unfold LBa. cbn [app]. rewrite !map_app. cbn [map]. rewrite !map_app.
  rewrite <- !app_assoc. rewrite <- !app_comm_cons. rewrite <- ?app_assoc.
  apply Permutation_sym. apply Permutation_middle.
Qed.

(** an element of the first half of a duplicate-free list is not in the second *)
Lemma nodup_app_apartA : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> List.In x l1 -> ~ List.In x l2.
Proof.
  intros T l1. induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND']. destruct H1 as [<-|H1].
  - apply NI. apply List.in_or_app. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.

(** the old arena's library footprint lies in the grown arena's *)
Lemma in_ablk3_old_libA : forall F (pre LA2 LBL : list ablk3) a,
  in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA2) a -> in_ablk3 (ac_lb F ++ (pre ++ LA2) ++ LBL) a.
Proof.
  intros F pre LA2 LBL a [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr;
    apply in_or_app; right; apply in_or_app.
  - right. exact Hb.
  - left. apply in_or_app. right. exact (In_lib_arenaA _ _ Hb).
Qed.

(** a step that keeps every byte of the arm's new blocks [pre], and their writability (U's nblk transport): what
    the arm's header cells ride through between its own stores *)
Section NKeep.
  Context {rc : runConstT}.
  Definition nkeepA (pre : list ablk3) (m m' : mem) : Prop :=
    forall a, in_ablk3 pre a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

  Lemma nkeep_reflA : forall pre m, nkeepA pre m m.
  Proof. intros pre m a _. split; [reflexivity| exact (fun H => H)]. Qed.

  Lemma nkeep_transA : forall pre m1 m2 m3, nkeepA pre m1 m2 -> nkeepA pre m2 m3 -> nkeepA pre m1 m3.
  Proof.
    intros pre m1 m2 m3 K1 K2 a Ha. destruct (K1 a Ha) as [E1 W1]. destruct (K2 a Ha) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; exact (W2 (W1 X))].
  Qed.

  Lemma nkeep_consA : forall b pre m m', nkeepA (b :: pre) m m' -> nkeepA pre m m'.
  Proof. intros b pre m m' K a (b' & Hb & Hr). apply K. exists b'. split; [right; exact Hb| exact Hr]. Qed.

  (** a munch whose intervals miss the new blocks *)
  Lemma nkeep_munchA : forall pre W m m', munch W m m' -> wmono psegs m m' ->
    (forall b, In b pre -> 0 <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2^64 /\ disjoint_from W (ab3_addr b) (ab3_size b)) ->
    nkeepA pre m m'.
  Proof.
    intros pre W m m' MU WM D a (b & Hb & Hr). destruct (D b Hb) as (R0 & R1 & Db). split.
    - apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
      eapply disjoint_outside; [exact Db| lia].
    - apply WM.
  Qed.

  (** cells inside one new block ride through a step that keeps the new blocks *)
  Lemma nkeep_rw_cellsA : forall pre m m' b A cs, nkeepA pre m m' -> In b pre ->
    ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros pre m m' b A cs K Hb L U RC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
    intros x Hx. destruct (K x ltac:(exists b; split; [exact Hb| lia])) as [E W].
    split; [unfold mrd; rewrite E; reflexivity| exact W].
  Qed.
End NKeep.

(** write intervals inside the payloads of the new blocks [pre] *)
Definition nb_ivsA (pre : list ablk3) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b pre /\ ab3_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= ab3_addr b + ab3_size b.

Section A8LA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** the librep over the grown arena [pre ++ LA2] from the one over [LA2] at a D-state with the same tables (U's
      lib_of_old; each new block by LR_ARENA at the D-state with the shorter arena) *)
  Lemma lib_of_oldA : forall m (pre : list ablk3) (d d2 : DS) ps (LA2 LBL : list ablk3), librep m d2 ps LA2 LBL ->
    d_h d = d_h d2 -> d_t d = d_t d2 -> d_blocks d = d_blocks d2 ->
    d_arena d = map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2 ->
    librep m d ps (pre ++ LA2) LBL.
  Proof.
    intros m pre. induction pre as [|[[p A] n] pre IH]; intros d d2 ps LA2 LBL LR Eh Et Eb Ea.
    - cbn in Ea |- *. exact (LR_VM m d2 d ps LA2 LBL LR Eh Et Eb Ea).
    - cbn [map app fst snd] in Ea |- *.
      apply (LR_ARENA m d ps (pre ++ LA2) LBL (sd_arena d (map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2))
               p A n); [rewrite Ea; reflexivity| reflexivity| reflexivity| reflexivity|].
      apply (IH _ d2 ps LA2 LBL LR); [exact Eh| exact Et| exact Eb| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** transports across a footprint into new blocks and the stack     *)
  (* ------------------------------------------------------------------ *)
  Section TransportsNB.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : PStateA)
      (pre LA2 LBL : list ablk3) (m m' : mem).
    Hypothesis WA : warmA F W S.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m.
    Hypothesis NI : nb_ivsA pre S.
    Hypothesis AOK : actx_siteA F.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegs m m'.

    #[local] Ltac afacts :=
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC;
      pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH; unfold ARM_STACK_A in ALS.
    #[local] Ltac nums :=
      unfold amem_rng, ablk, V_A in *;
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.

    Lemma In_pre_full : forall b, In b pre -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL).
    Proof. intros b Hb. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact Hb. Qed.

    (** a new block is apart, as a block of the heap list, from every old block and every fake frame *)
    Lemma nb_neq : forall b b', In b pre -> In b' (map to_ablock (ac_lb F ++ LA2 ++ LBL) ++ ac_fk F) -> to_ablock b <> b'.
    Proof.
      intros b b' Hb Hb'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (PERM : Permutation (LBa F (pre ++ LA2) LBL)
                       (map to_ablock pre ++ (map to_ablock (ac_lb F ++ LA2 ++ LBL) ++ ac_fk F))).
      { unfold LBa. rewrite !map_app.
        set (x1 := map to_ablock (ac_lb F)). set (x2 := map to_ablock pre). set (x3 := map to_ablock LA2).
        set (x4 := map to_ablock LBL). set (x5 := ac_fk F).
        transitivity ((x1 ++ x2) ++ (x3 ++ x4 ++ x5)); [rewrite <- !app_assoc; reflexivity|].
        transitivity ((x2 ++ x1) ++ (x3 ++ x4 ++ x5)); [apply Permutation_app_tail; apply Permutation_app_comm|].
        rewrite <- !app_assoc. reflexivity. }
      pose proof (Permutation_NoDup PERM ND) as ND'.
      eapply nodup_app_neq; [exact ND'| apply in_map; exact Hb| exact Hb'].
    Qed.

    Lemma nb_win : forall iv, In iv S -> ablk (fst iv) (snd iv) /\ fst iv <= snd iv /\ snd iv <= ATOP.
    Proof.
      intros iv Hiv. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP (In_pre_full _ Hb)) as (R1 & R2 & R3).
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
    Qed.

    Lemma nb_blk : forall iv b', In iv S -> In b' (ac_lb F ++ LA2 ++ LBL) ->
      snd iv <= ab3_addr b' \/ ab3_addr b' + ab3_size b' <= fst iv.
    Proof.
      intros iv b' Hiv Hb'. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> to_ablock b') by (apply nb_neq; [exact Hb| apply in_or_app; left; apply in_map; exact Hb']).
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA2) ++ LBL)).
      { apply in_app_or in Hb'. apply in_or_app. destruct Hb' as [X|X]; [left; exact X| right].
        apply in_app_or in X. apply in_or_app. destruct X as [X|X]; [left; apply in_or_app; right; exact X| right; exact X]. }
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (In_pre_full _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE) as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma nb_hdr : forall iv b', In iv S -> In b' (pre ++ LA2) -> 16 <= ab3_size b' ->
      snd iv <= ab3_addr b' \/ ab3_addr b' + 16 <= fst iv.
    Proof.
      intros iv b' Hiv Hb' S16. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (ablk3_eq_dec b b') as [<-|NE]; [lia|].
      assert (NE' : to_ablock b <> to_ablock b').
      { destruct b as [[p A] n], b' as [[p' A'] n']. unfold to_ablock. cbn. intros E. inversion E. subst. apply NE. reflexivity. }
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (In_pre_full _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE') as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma nb_fk : forall iv b', In iv S -> In b' (ac_fk F) -> snd iv <= ab_addr b' \/ ab_addr b' + ab_size b' <= fst iv.
    Proof.
      intros iv b' Hiv Hb'. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> b') by (apply nb_neq; [exact Hb| apply in_or_app; right; exact Hb']).
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (In_pre_full _ Hb)) (In_LBa_fk _ _ _ _ Hb') NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma stk_sh_boundsN : SHB + ATOP / 8 + 512 <= shadow_of (ac_lo F + 4096) /\ shadow_of (ac_sp F) <= HIGHMEM_LO.
    Proof.
      afacts. rewrite !shadow_of_div. pose proof (div8_bounds (ac_lo F + 4096)). pose proof (div8_bounds ATOP).
      pose proof (div8_bounds (ac_sp F)). nums. lia.
    Qed.

    Lemma S_winN : forall iv, In iv S -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv /\ snd iv <= ATOP)
      /\ fst iv <= snd iv.
    Proof. intros iv Hiv. destruct (nb_win iv Hiv) as (X1 & X2 & X3). unfold ablk in X1. unfold HIGHMEM_LO. lia. Qed.

    Lemma dis_img : forall A n, AddrAU.img_lo <= A -> A + n <= AddrAU.img_hi -> 0 <= n ->
      (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      eapply warmA_disjoint; [exact WA| left; lia| left| left; lia| exact H4| exact H5|].
      - pose proof (div8_bounds ATOP). unfold SHB in *. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    Lemma V_apart_blkN : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
      ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b.
    Proof.
      intros b Hb. afacts. pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
      destruct VLOC as [(cf & INF & VSZ) | VST].
      - assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf))
          by (destruct b as [[p A] n]; discriminate).
        pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) NE) as D.
        destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in D |- *. nums. lia.
      - nums. lia.
    Qed.

    Lemma In_old_full : forall b, In b (ac_lb F ++ LA2 ++ LBL) -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL).
    Proof.
      intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [X|X]; [left; exact X| right].
      apply in_app_or in X. apply in_or_app. destruct X as [X|X]; [left; apply in_or_app; right; exact X| right; exact X].
    Qed.

    (** a range inside an old block (the caller's, the old arena's, the library's): untouched *)
    Lemma dis_blk : forall b A n, In b (ac_lb F ++ LA2 ++ LBL) ->
      ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros b A n Hb H1 H2 H3. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      pose proof (In_old_full _ Hb) as HbL.
      pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (V_apart_blkN b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; lia| | lia| | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (nb_blk iv b Hiv Hb); lia.
    Qed.

    (** the 16-byte header of an arena block: untouched *)
    Lemma dis_hdr : forall b, In b (pre ++ LA2) -> 16 <= ab3_size b -> disjoint_from W (ab3_addr b) 16.
    Proof.
      intros b Hb B16. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      assert (HbL : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (V_apart_blkN b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; lia| | lia| | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (nb_hdr iv b Hiv Hb B16); lia.
    Qed.

    Lemma dis_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= ATOP ->
      disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      intros P len H1 H2 H3. afacts. pose proof stk_sh_boundsN as (SB1 & SB2). rewrite nshz_val by lia.
      pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
      pose proof (div8_bounds ATOP). pose proof (div8_bounds (ac_sp F)).
      eapply warmA_disjoint; [exact WA| left| left| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB, HIGHMEM_LO in *. lia.
      - unfold SHB in *. lia.
      - nums. lia.
      - right. unfold SHB. lia.
      - right. unfold SHB. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    Lemma dis_Vsh : disjoint_from W (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)).
    Proof.
      afacts. destruct VLOC as [(cf & INF & VSZ) | VST].
      - apply dis_shadow; [nums; lia| unfold A_V_SIZE; lia|].
        pose proof (FKA _ INF) as FK. cbn in FK. nums. lia.
      - pose proof stk_sh_boundsN as (SB1 & SB2). rewrite nshz_val by (nums; lia).
        pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + A_V_SIZE - 1)).
        pose proof (div8_bounds (ac_sp F)).
        eapply warmA_disjoint; [exact WA| left| right| | | |]; rewrite ?shadow_of_div in *.
        + nums. lia.
        + assert (ac_sp F / 8 <= V_A F / 8) by (apply Z.div_le_mono; nums; lia). lia.
        + nums. lia.
        + right. nums. lia.
        + right. nums. lia.
        + intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    Lemma dis_above : forall A n, ac_ab F <= A -> disjoint_from W A n.
    Proof.
      intros A n H1. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      eapply warmA_disjoint; [exact WA| right; lia| right| right; lia| right; lia| right; lia|].
      - unfold HIGHMEM_LO in SB2. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SW. lia.
    Qed.

    Lemma out_shadow : forall a, 0 <= a -> a + 1 <= ATOP -> outside W (shadow_of a).
    Proof.
      intros a H1 H2. eapply disjoint_outside; [apply (dis_shadow a 1); lia|].
      rewrite nshz_val by lia. replace (a + 1 - 1) with a by lia. lia.
    Qed.

    Lemma out_shadow_hi : forall a, ac_sp F <= a -> a < 2 ^ 47 -> outside W (shadow_of a).
    Proof.
      intros a H1 H2. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds ATOP).
      assert (SPA : ac_sp F / 8 <= a / 8) by (apply Z.div_le_mono; lia).
      eapply warmA_outside; [exact WA| left| right| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB in *. lia.
      - lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - unfold SHB. nums. lia.
      - unfold SHB. nums. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. unfold SHB. nums. lia.
    Qed.

    Lemma dis_lowsh : forall A n, SHB <= A -> A + n <= SHB + 0x1000000 -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3. afacts. pose proof stk_sh_boundsN as (SB1 & SB2). pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; nums; lia| left; nums; lia| | right; nums; lia| right; nums; lia|].
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + pose proof (FKA _ INF) as FK.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
          nums. lia.
        + nums. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    (* ---------------------------------------------------------------- *)
    (** the conjuncts of the invariant                                  *)
    (* ---------------------------------------------------------------- *)
    Lemma arena_chain_frameN : forall head ar LA',
      (forall b, In b LA' -> In b (pre ++ LA2)) -> arena_chain psegs m head ar LA' -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn.
        exact (dis_hdr (b', A, sz) (SUB _ (or_introl eq_refl)) ltac:(unfold ab3_size; cbn; lia)).
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma AHEAP_frameN : AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m'.
    Proof.
      afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [X|[X|[X|[X|[X|X]]]]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact (In_LBa_fk _ _ _ _ INF)|]. nums. lia.
        + left. left. unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - left. right. left. destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - left. right. left. destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - right. left. destruct (NI _ X) as (b & Hb & B1 & B2 & B3). exists (to_ablock b). split.
        + apply In_LBa_l. exact (In_pre_full _ Hb).
        + destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    (** the librep over the OLD arena: its footprint is outside the new blocks *)
    Lemma librep_frameN : forall d ps, librep m d ps LA2 LBL -> arena_blocks_ofA d LA2 -> librep m' d ps LA2 LBL.
    Proof.
      intros d ps LR ABO. apply (LR_FRAME m m' d ps LA2 LBL LR); [| exact ABO]. intros a Ha HA.
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia. afacts.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - eapply disjoint_outside; [eapply (dis_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. right. exact Hb.
      - eapply disjoint_outside; [eapply (dis_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. left. apply In_lib_arenaA. exact Hb.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. eapply disjoint_outside; [eapply (dis_img a 1)| ]; lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA2 ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app; right; apply in_or_app;
            [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP (In_old_full _ Hb)) as (R1 & R2 & R3).
        apply out_shadow;
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1; lia.
    Qed.

    Lemma glob_shz_frameN : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      assert (Ha : 0 <= a < AddrAU.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply out_shadow; lia.
    Qed.

    Lemma rt_cells_frameN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwtN H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply dis_img; cbn; lia].
      #[local] Ltac cltN H := eapply cell_munchA; [exact MU| apply dis_img; cbn; lia| lia| cbn; lia| exact H].
      split; [split; [rwtN S1| rwtN S2]|]. split; [rwtN U1|]. split; [rwtN U2|].
      split; [split; [cltN M1| split; [cltN M2| split; [cltN M3| cltN M4]]]|]. split; [rwtN L1| rwtN L2].
    Qed.

    Lemma aef_cells_frameN : forall (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply dis_img; cbn; lia].
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        (*                the CB 4096 size by vm_compute (cbn over the unary 4096 took 8.4 s) *)
        match goal with |- disjoint_from _ _ (Z.of_nat (cells_size ?cs)) =>
          replace (Z.of_nat (cells_size cs)) with 4096 by (vm_compute; reflexivity) end.
        apply dis_img; cbn; lia.
    Qed.

    Lemma astdout_ptr_cells_frameN : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply dis_img; cbn; lia].
    Qed.

    Lemma errno_frameN : forall errv, rw_cells psegs m RERRNO_A [C4 errv] -> rw_cells psegs m' RERRNO_A [C4 errv].
    Proof. intros errv ERR. unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply dis_img; cbn; lia]. Qed.

    Lemma rauxv_ok_frameN : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.
      intros (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply dis_above; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply dis_above; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_frameN : forall b A bs, In b (ac_lb F ++ LA2 ++ LBL) -> ab3_addr b <= A ->
      A + zlength bs <= ab3_addr b + ab3_size b -> bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply dis_blk; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma shz0_V_frameN : shz0 psegs m (V_A F) A_V_SIZE -> shz0 psegs m' (V_A F) A_V_SIZE.
    Proof.
      intros H. unfold shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length. exact dis_Vsh.
    Qed.

    Lemma penvA_m_frameN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply dis_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard];
          apply dis_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) with v.
        let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) with v.
        apply dis_lowsh; unfold SHB; lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FB & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply dis_img; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply dis_lowsh; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    (** the scratch layer: its four blocks are old ones (the old arena has at least four) *)
    Lemma scratch_okA_frameN : forall (d : DS), (4 <= length LA2)%nat ->
      scratch_okA m d (pre ++ LA2) -> scratch_okA m' d (pre ++ LA2).
    Proof.
      intros d L4 (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                   & P1 & P2 & P3).
      destruct (last4_inA LA0 pre LA2 _ _ _ _ (eq_sym ELA) L4) as (I4 & I3 & I2 & I1).
      assert (OLD : forall b, In b LA2 -> In b (ac_lb F ++ LA2 ++ LBL))
        by (intros b0 Hb0; apply in_or_app; right; apply in_or_app; left; exact Hb0).
      unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      assert (S8 : Z.of_nat (cells_size [CB 8192 j1]) = 8192) by (vm_compute; reflexivity).
      assert (S16 : Z.of_nat (cells_size [CB 16384 j2]) = 16384) by (vm_compute; reflexivity).
      assert (S32 : Z.of_nat (cells_size [CB 32768 j3]) = 32768) by (vm_compute; reflexivity).
      split; [eapply rw_cells_transport; [exact P1| exact MU| exact WM|]; rewrite S8;
              apply (dis_blk (p1, A1, 8208));
              [exact (OLD _ I1)| unfold ab3_addr; cbn [fst snd]; clear; lia
              | unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia| clear; lia]|].
      split; [eapply rw_cells_transport; [exact P2| exact MU| exact WM|]; rewrite S16;
              apply (dis_blk (p2, A2, 16400));
              [exact (OLD _ I2)| unfold ab3_addr; cbn [fst snd]; clear; lia
              | unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia| clear; lia]|].
      eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. rewrite S32.
      apply (dis_blk (p3, A3, 32784));
        [exact (OLD _ I3)| unfold ab3_addr; cbn [fst snd]; clear; lia
        | unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia| clear; lia].
    Qed.

    (** [presFA F (winVA F)]: the new blocks are no client of the action boundary (not ac_lb, not a fake frame) *)
    Lemma presF_N : presFA AI F (winVA F) m m'.
    Proof.
      intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      unfold aclientA, winVA, alib_w, GLOBALS_TOP, A_DSLC_LO, A_DSLC_HI in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - eapply warmA_outside; [exact WA| right; lia| right| exact H2| | |].
        + rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F)). unfold SHB. nums. lia.
        + lia.
        + lia.
        + intros iv Hiv. pose proof (S_winN iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SW. lia.
      - assert (HbL : In b (ac_lb F ++ LA2 ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP (In_old_full _ HbL)) as (R1 & R2 & R3).
        eapply disjoint_outside; [eapply (dis_blk b a 1)| ]; try lia. exact HbL.
      - pose proof (FKA _ Hb) as FK. pose proof (div8_bounds ATOP).
        eapply warmA_outside; [exact WA| left; unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK; lia| | exact NV| | |].
        + unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK. unfold SHB, HIGHMEM_LO in *. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia.
        + intros iv Hiv. destruct (nb_fk iv b Hiv Hb); lia.
      - destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
        pose proof (div8_bounds (ac_lo F + 4096)).
        eapply warmA_outside; [exact WA| left; nums; lia| left| | | | ]; rewrite ?shadow_of_div in *.
        + unfold SHB. nums. lia.
        + nums. lia.
        + intros HH. apply NA. right. left. exact HH.
        + intros HH. apply NA. right. right. left. exact HH.
        + intros iv' Hiv'. pose proof (S_winN iv' Hiv') as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SW. nums. lia.
      - destruct Ha' as [H1|(b & Hb & Hr)].
        + apply out_shadow_hi; lia.
        + pose proof (FKA _ Hb) as FK.
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
          apply out_shadow; lia.
    Qed.
  End TransportsNB.

  (** the opened invariant across a write into the new blocks [pre] (and the free stack): A_minvA.minvc_close_armA's
      shape with the witnesses kept, the librep regrown from the old arena's (U's minvo_close_supd + lib_of_old) *)
  Lemma minvo_close_nbA : forall F RNG (d d2 : DS) s m m' W S (c : vmc) pre LA2 LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA2) LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> nb_ivsA pre S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d (pre ++ LA2) -> VAT psegs m' (V_A F) c ->
    librep m d2 (pws c) LA2 LBL -> arena_blocks_ofA d2 LA2 ->
    d_h d = d_h d2 -> d_t d = d_t d2 -> d_blocks d = d_blocks d2 ->
    d_arena d = map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2 ->
    MemInvAo librep hp AI glob_shzA F RNG d s m' c (pre ++ LA2) LBL errv /\ librep m' d2 (pws c) LA2 LBL.
  Proof.
    intros F RNG d d2 s m m' W S c pre LA2 LBL errv MO AOK MU WM WA NI MI' ST' SO' SZ' SCR' V' LR2 ABO2 EH ET EB EA.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ LA2 ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (LR2' : librep m' d2 (pws c) LA2 LBL) by (eapply librep_frameN; eassumption).
    split; [| exact LR2'].
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply arena_chain_frameN; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F (pre ++ LA2) LBL). eapply AHEAP_frameN; eassumption. }
    split. { exact (lib_of_oldA m' pre d d2 (pws c) LA2 LBL LR2' EH ET EB EA). }
    split; [eapply aef_cells_frameN; eassumption|].
    split; [exact SO'|].
    split. { eapply bytes_at_blk_frameN; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply bytes_at_blk_frameN; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frameN; eassumption|].
    split; [eapply astdout_ptr_cells_frameN; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frameN; eassumption|].
    split; [eapply rt_cells_frameN; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frameN; eassumption|].
    split; [eapply glob_shz_frameN; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frameN; eassumption| exact PENr].
  Qed.
End A8LA.
